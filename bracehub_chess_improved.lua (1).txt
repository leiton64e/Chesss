--!nocheck
-- BraceHub-Inspired Improved Chess Controller for Delta (2D + 3D + Advice + AutoPlay + Full Legal Moves)

local function safeGetService(name)
    local ok, svc = pcall(function()
        return game:GetService(name)
    end)
    return ok and svc or nil
end

local Players = safeGetService("Players")
local ReplicatedStorage = safeGetService("ReplicatedStorage")
local UserInputService = safeGetService("UserInputService")
local CoreGui = safeGetService("CoreGui")

local LocalPlayer = Players and Players.LocalPlayer or nil

local CONFIG = {
    Enabled = true,
    AutoPlay = false, -- false = modo consejo, true = ejecuta jugadas automaticamente
    AutoPlayOpponent = false, -- opcional si quieres simular/jugar ambos lados
    ViewMode = "Auto", -- "Auto" | "2D" | "3D"
    MyColor = "Auto", -- "White" | "Black" | "Auto"
    CandidateRank = 1, -- 1 = mejor jugada, 2..N = alternativa legal
    MaxDepthPly = 2, -- profundidad de busqueda minimax en semipliegues
    MoveDelay = 0.45, -- pausa entre jugadas automaticas (segundos)
    ScanInterval = 0.25, -- intervalo de lectura del tablero (segundos)
    MaxSnapDistance3D = 32, -- distancia maxima pieza -> casilla 3D
    MaxSnapDistance2D = 130, -- distancia maxima pieza -> casilla 2D (px)
    BoardNameHints = { "Board", "ChessBoard", "GameBoard", "Squares", "Tiles", "Grid" },
    RemoteNameHints = { "Move", "MakeMove", "PlayMove", "Chess", "Piece", "Board", "Action" },
    -- Referencia del script base suministrado:
    UpstreamScriptUrl = "https://raw.githubusercontent.com/noicyreal/bracehub/refs/heads/main/chess.luau",
}

local STATE = {
    Running = true,
    DetectedSource = "Init", -- "2D" | "3D" | "Fallback"
    DetectedCount = 0,
    Turn = "White", -- "White" | "Black"
    BoardGrid = {}, -- [file 1..8][rank 1..8] -> { type, color, source, inst }
    Squares3D = {}, -- [file 1..8][rank 1..8] -> BasePart
    Squares2D = {}, -- [file 1..8][rank 1..8] -> GuiObject
    Candidates = {},
    SelectedMove = nil,
    LastSig = "",
    LastAutoTime = 0,
    StatusText = "Iniciando controlador mejorado...",
    LastError = "",
}

local PIECE_VALUES = {
    p = 100,
    n = 320,
    b = 330,
    r = 500,
    q = 900,
    k = 20000,
}

local PAWN_PST = {
    { 0,  0,  0,  0,  0,  0,  0,  0},
    {50, 50, 50, 50, 50, 50, 50, 50},
    {10, 10, 20, 30, 30, 20, 10, 10},
    { 5,  5, 10, 25, 25, 10,  5,  5},
    { 0,  0,  0, 20, 20,  0,  0,  0},
    { 5, -5,-10,  0,  0,-10, -5,  5},
    { 5, 10, 10,-20,-20, 10, 10,  5},
    { 0,  0,  0,  0,  0,  0,  0,  0},
}

local KNIGHT_PST = {
    {-50,-40,-30,-30,-30,-30,-40,-50},
    {-40,-20,  0,  0,  0,  0,-20,-40},
    {-30,  0, 10, 15, 15, 10,  0,-30},
    {-30,  5, 15, 20, 20, 15,  5,-30},
    {-30,  0, 15, 20, 20, 15,  0,-30},
    {-30,  5, 10, 15, 15, 10,  5,-30},
    {-40,-20,  0,  5,  5,  0,-20,-40},
    {-50,-40,-30,-30,-30,-30,-40,-50},
}

local FILES = { "a", "b", "c", "d", "e", "f", "g", "h" }
local FILE_MAP = { a = 1, b = 2, c = 3, d = 4, e = 5, f = 6, g = 7, h = 8 }

local function coordsToAlgebraic(fileIdx, rankIdx)
    return (FILES[fileIdx] or "?") .. tostring(rankIdx)
end

local function insideBoard(f, r)
    return f >= 1 and f <= 8 and r >= 1 and r <= 8
end

local function emptyGrid()
    local g = {}
    for f = 1, 8 do
        g[f] = {}
    end
    return g
end

local function cloneGrid(g)
    local copy = emptyGrid()
    for f = 1, 8 do
        for r = 1, 8 do
            local c = g[f][r]
            if c then
                copy[f][r] = { type = c.type, color = c.color, source = c.source, inst = c.inst }
            end
        end
    end
    return copy
end

local function initStandardPosition()
    local g = emptyGrid()
    local back = { "r", "n", "b", "q", "k", "b", "n", "r" }
    for f = 1, 8 do
        g[f][1] = { type = back[f], color = "w", source = "Fallback" }
        g[f][2] = { type = "p", color = "w", source = "Fallback" }
        g[f][7] = { type = "p", color = "b", source = "Fallback" }
        g[f][8] = { type = back[f], color = "b", source = "Fallback" }
    end
    return g
end

local function parseSquareName(name)
    if type(name) ~= "string" then
        return nil, nil
    end
    local lower = string.lower(name)
    local fChar, rChar = string.match(lower, "^([a-h])([1-8])$")
    if fChar and rChar then
        return FILE_MAP[fChar], tonumber(rChar)
    end
    local r1, c1 = string.match(lower, "^r?([1-8])[_%-c]?([1-8])$")
    if r1 and c1 then
        return tonumber(c1), tonumber(r1)
    end
    return nil, nil
end

local function parsePieceToken(rawName)
    if type(rawName) ~= "string" then
        return nil, nil
    end
    local s = string.lower(rawName)
    local color = nil
    if string.find(s, "white", 1, true) or string.match(s, "^w[_%-]") or string.sub(s, 1, 1) == "w" then
        color = "w"
    elseif string.find(s, "black", 1, true) or string.match(s, "^b[_%-]") or string.sub(s, 1, 1) == "b" then
        color = "b"
    end

    local pType = nil
    if string.find(s, "pawn", 1, true) then
        pType = "p"
    elseif string.find(s, "knight", 1, true) or string.find(s, "horse", 1, true) then
        pType = "n"
    elseif string.find(s, "bishop", 1, true) then
        pType = "b"
    elseif string.find(s, "rook", 1, true) or string.find(s, "castle", 1, true) then
        pType = "r"
    elseif string.find(s, "queen", 1, true) then
        pType = "q"
    elseif string.find(s, "king", 1, true) then
        pType = "k"
    end

    if pType and color then
        return pType, color
    end
    return nil, nil
end

local function findKing(grid, color)
    for f = 1, 8 do
        for r = 1, 8 do
            local c = grid[f][r]
            if c and c.color == color and c.type == "k" then
                return f, r
            end
        end
    end
    return nil, nil
end

local function isSquareAttacked(grid, targetF, targetR, byColor)
    local pawnDir = (byColor == "w") and 1 or -1
    local pRow = targetR - pawnDir
    for _, df in ipairs({ -1, 1 }) do
        local pf = targetF + df
        if insideBoard(pf, pRow) then
            local c = grid[pf][pRow]
            if c and c.color == byColor and c.type == "p" then
                return true
            end
        end
    end

    local knightJumps = {
        { 1, 2 }, { 2, 1 }, { 2, -1 }, { 1, -2 },
        { -1, -2 }, { -2, -1 }, { -2, 1 }, { -1, 2 },
    }
    for _, d in ipairs(knightJumps) do
        local nf, nr = targetF + d[1], targetR + d[2]
        if insideBoard(nf, nr) then
            local c = grid[nf][nr]
            if c and c.color == byColor and c.type == "n" then
                return true
            end
        end
    end

    for df = -1, 1 do
        for dr = -1, 1 do
            if not (df == 0 and dr == 0) then
                local kf, kr = targetF + df, targetR + dr
                if insideBoard(kf, kr) then
                    local c = grid[kf][kr]
                    if c and c.color == byColor and c.type == "k" then
                        return true
                    end
                end
            end
        end
    end

    local ortho = { { 1, 0 }, { -1, 0 }, { 0, 1 }, { 0, -1 } }
    for _, d in ipairs(ortho) do
        local cf, cr = targetF + d[1], targetR + d[2]
        while insideBoard(cf, cr) do
            local c = grid[cf][cr]
            if c then
                if c.color == byColor and (c.type == "r" or c.type == "q") then
                    return true
                end
                break
            end
            cf += d[1]
            cr += d[2]
        end
    end

    local diag = { { 1, 1 }, { 1, -1 }, { -1, 1 }, { -1, -1 } }
    for _, d in ipairs(diag) do
        local cf, cr = targetF + d[1], targetR + d[2]
        while insideBoard(cf, cr) do
            local c = grid[cf][cr]
            if c then
                if c.color == byColor and (c.type == "b" or c.type == "q") then
                    return true
                end
                break
            end
            cf += d[1]
            cr += d[2]
        end
    end

    return false
end

local function isInCheck(grid, color)
    local kf, kr = findKing(grid, color)
    if not kf or not kr then
        return false
    end
    return isSquareAttacked(grid, kf, kr, (color == "w") and "b" or "w")
end

local function applyMoveToGrid(grid, mv)
    local nextG = cloneGrid(grid)
    local moving = nextG[mv.fromF][mv.fromR]
    nextG[mv.fromF][mv.fromR] = nil
    if moving then
        nextG[mv.toF][mv.toR] = {
            type = mv.promo or moving.type,
            color = moving.color,
            source = moving.source,
            inst = moving.inst,
        }
    end
    return nextG
end

local function generatePseudoLegalMoves(grid, color)
    local moves = {}
    local enemy = (color == "w") and "b" or "w"

    for f = 1, 8 do
        for r = 1, 8 do
            local piece = grid[f][r]
            if piece and piece.color == color then
                local t = piece.type
                if t == "p" then
                    local dir = (color == "w") and 1 or -1
                    local startRank = (color == "w") and 2 or 7
                    local promoRank = (color == "w") and 8 or 1
                    local nr = r + dir
                    if insideBoard(f, nr) and not grid[f][nr] then
                        if nr == promoRank then
                            table.insert(moves, { fromF = f, fromR = r, toF = f, toR = nr, promo = "q" })
                        else
                            table.insert(moves, { fromF = f, fromR = r, toF = f, toR = nr })
                            local nr2 = r + dir * 2
                            if r == startRank and insideBoard(f, nr2) and not grid[f][nr2] then
                                table.insert(moves, { fromF = f, fromR = r, toF = f, toR = nr2 })
                            end
                        end
                    end
                    for _, df in ipairs({ -1, 1 }) do
                        local nf = f + df
                        if insideBoard(nf, nr) then
                            local target = grid[nf][nr]
                            if target and target.color == enemy then
                                table.insert(moves, {
                                    fromF = f, fromR = r, toF = nf, toR = nr,
                                    promo = (nr == promoRank) and "q" or nil,
                                })
                            end
                        end
                    end
                elseif t == "n" then
                    for _, d in ipairs({ {1,2},{2,1},{2,-1},{1,-2},{-1,-2},{-2,-1},{-2,1},{-1,2} }) do
                        local nf, nr = f + d[1], r + d[2]
                        if insideBoard(nf, nr) and (not grid[nf][nr] or grid[nf][nr].color == enemy) then
                            table.insert(moves, { fromF = f, fromR = r, toF = nf, toR = nr })
                        end
                    end
                elseif t == "b" or t == "r" or t == "q" then
                    local dirs = {}
                    if t == "b" or t == "q" then
                        for _, d in ipairs({ {1,1},{1,-1},{-1,1},{-1,-1} }) do table.insert(dirs, d) end
                    end
                    if t == "r" or t == "q" then
                        for _, d in ipairs({ {1,0},{-1,0},{0,1},{0,-1} }) do table.insert(dirs, d) end
                    end
                    for _, d in ipairs(dirs) do
                        local cf, cr = f + d[1], r + d[2]
                        while insideBoard(cf, cr) do
                            local target = grid[cf][cr]
                            if not target then
                                table.insert(moves, { fromF = f, fromR = r, toF = cf, toR = cr })
                            else
                                if target.color == enemy then
                                    table.insert(moves, { fromF = f, fromR = r, toF = cf, toR = cr })
                                end
                                break
                            end
                            cf += d[1]
                            cr += d[2]
                        end
                    end
                elseif t == "k" then
                    for df = -1, 1 do
                        for dr = -1, 1 do
                            if not (df == 0 and dr == 0) then
                                local nf, nr = f + df, r + dr
                                if insideBoard(nf, nr) and (not grid[nf][nr] or grid[nf][nr].color == enemy) then
                                    table.insert(moves, { fromF = f, fromR = r, toF = nf, toR = nr })
                                end
                            end
                        end
                    end
                end
            end
        end
    end

    return moves
end

local function generateLegalMoves(grid, color)
    local pseudo = generatePseudoLegalMoves(grid, color)
    local legal = {}
    for _, mv in ipairs(pseudo) do
        local after = applyMoveToGrid(grid, mv)
        if not isInCheck(after, color) then
            local fromAlg = coordsToAlgebraic(mv.fromF, mv.fromR)
            local toAlg = coordsToAlgebraic(mv.toF, mv.toR)
            local captured = grid[mv.toF][mv.toR]
            local piece = grid[mv.fromF][mv.fromR]
            local san = string.upper(piece.type == "p" and "" or piece.type)
                .. (captured and ("x" .. toAlg) or toAlg)
                .. (mv.promo and ("=" .. string.upper(mv.promo)) or "")

            table.insert(legal, {
                fromF = mv.fromF,
                fromR = mv.fromR,
                toF = mv.toF,
                toR = mv.toR,
                promo = mv.promo,
                uci = fromAlg .. toAlg .. (mv.promo or ""),
                san = san,
                capturedValue = captured and (PIECE_VALUES[captured.type] or 0) or 0,
            })
        end
    end
    return legal
end

local function evaluateStaticBoard(grid, perspectiveColor)
    local score = 0
    for f = 1, 8 do
        for r = 1, 8 do
            local cell = grid[f][r]
            if cell then
                local base = PIECE_VALUES[cell.type] or 0
                local pstRow = (cell.color == "w") and (9 - r) or r
                local pstBonus = 0
                if cell.type == "p" then
                    pstBonus = PAWN_PST[pstRow][f]
                elseif cell.type == "n" then
                    pstBonus = KNIGHT_PST[pstRow][f]
                end
                local total = base + pstBonus
                if cell.color == perspectiveColor then
                    score += total
                else
                    score -= total
                end
            end
        end
    end
    return score
end

local function minimax(grid, depth, alpha, beta, maximizing, rootColor, turnColor)
    if depth <= 0 then
        return evaluateStaticBoard(grid, rootColor)
    end
    local legal = generateLegalMoves(grid, turnColor)
    if #legal == 0 then
        if isInCheck(grid, turnColor) then
            return maximizing and (-99999 - depth * 100) or (99999 + depth * 100)
        end
        return 0
    end
    local nextTurn = (turnColor == "w") and "b" or "w"
    if maximizing then
        local best = -math.huge
        for _, mv in ipairs(legal) do
            local val = minimax(applyMoveToGrid(grid, mv), depth - 1, alpha, beta, false, rootColor, nextTurn)
            if val > best then best = val end
            if best > alpha then alpha = best end
            if beta <= alpha then break end
        end
        return best
    else
        local best = math.huge
        for _, mv in ipairs(legal) do
            local val = minimax(applyMoveToGrid(grid, mv), depth - 1, alpha, beta, true, rootColor, nextTurn)
            if val < best then best = val end
            if best < beta then beta = best end
            if beta <= alpha then break end
        end
        return best
    end
end

local function rankAllLegalMoves(grid, turnColor, maxDepth)
    local legal = generateLegalMoves(grid, turnColor)
    local nextTurn = (turnColor == "w") and "b" or "w"
    local scored = {}

    for _, mv in ipairs(legal) do
        local evalScore = minimax(
            applyMoveToGrid(grid, mv),
            math.max(0, maxDepth - 1),
            -math.huge,
            math.huge,
            false,
            turnColor,
            nextTurn
        )
        evalScore += math.floor(mv.capturedValue * 0.2)
        local centerDist = math.abs(mv.toF - 4.5) + math.abs(mv.toR - 4.5)
        evalScore += math.floor((5 - centerDist) * 3)

        table.insert(scored, {
            move = mv,
            score = evalScore,
            evalText = string.format("%+.2f", evalScore / 100),
        })
    end

    table.sort(scored, function(a, b)
        if a.score == b.score then
            return a.move.uci < b.move.uci
        end
        return a.score > b.score
    end)

    for idx, item in ipairs(scored) do
        item.rank = idx
    end
    return scored
end

local function scan2DBoard()
    local grid = emptyGrid()
    local sq2d = {}
    local pieces2d = {}

    local roots = {}
    if LocalPlayer then
        local pg = LocalPlayer:FindFirstChildOfClass("PlayerGui")
        if pg then table.insert(roots, pg) end
    end
    if CoreGui then table.insert(roots, CoreGui) end

    for _, root in ipairs(roots) do
        for _, desc in ipairs(root:GetDescendants()) do
            if desc:IsA("GuiObject") and desc.Visible and desc.Name ~= "BraceHubChessHUD" then
                local f, r = parseSquareName(desc.Name)
                if f and r then
                    sq2d[f] = sq2d[f] or {}
                    sq2d[f][r] = desc
                end
                local pt, pc = parsePieceToken(desc.Name)
                if not pt and (desc:IsA("TextLabel") or desc:IsA("TextButton")) then
                    pt, pc = parsePieceToken(desc.Text)
                end
                if pt and pc then
                    table.insert(pieces2d, { type = pt, color = pc, gui = desc, inst = desc })
                end
            end
        end
    end

    local mapped = 0
    for _, p2 in ipairs(pieces2d) do
        local bestDist, bf, br = math.huge, nil, nil
        local center2 = p2.gui.AbsolutePosition + (p2.gui.AbsoluteSize * 0.5)
        for f = 1, 8 do
            for r = 1, 8 do
                local sq = sq2d[f] and sq2d[f][r]
                if sq then
                    local sqCenter = sq.AbsolutePosition + (sq.AbsoluteSize * 0.5)
                    local d = (center2 - sqCenter).Magnitude
                    if d < bestDist then
                        bestDist = d
                        bf, br = f, r
                    end
                end
            end
        end
        if bf and br and bestDist <= CONFIG.MaxSnapDistance2D then
            grid[bf][br] = { type = p2.type, color = p2.color, source = "2D", inst = p2.inst }
            mapped += 1
        end
    end

    return grid, sq2d, mapped
end

local function scan3DBoard()
    local grid = emptyGrid()
    local sq3d = {}
    local pieces3d = {}

    if workspace then
        for _, obj in ipairs(workspace:GetDescendants()) do
            if obj:IsA("BasePart") then
                local f, r = parseSquareName(obj.Name)
                if f and r then
                    sq3d[f] = sq3d[f] or {}
                    sq3d[f][r] = obj
                end
            end
            if obj:IsA("BasePart") or obj:IsA("Model") then
                local pt, pc = parsePieceToken(obj.Name)
                if pt and pc then
                    local base = obj:IsA("Model") and (obj.PrimaryPart or obj:FindFirstChildWhichIsA("BasePart")) or obj
                    if base and base:IsA("BasePart") then
                        table.insert(pieces3d, { type = pt, color = pc, part = base, inst = obj })
                    end
                end
            end
        end
    end

    local mapped = 0
    for _, p in ipairs(pieces3d) do
        local bestDist, bf, br = math.huge, nil, nil
        for f = 1, 8 do
            for r = 1, 8 do
                local sq = sq3d[f] and sq3d[f][r]
                if sq then
                    local d = (p.part.Position - sq.Position).Magnitude
                    if d < bestDist then
                        bestDist = d
                        bf, br = f, r
                    end
                end
            end
        end
        if bf and br and bestDist <= CONFIG.MaxSnapDistance3D then
            grid[bf][br] = { type = p.type, color = p.color, source = "3D", inst = p.inst }
            mapped += 1
        end
    end

    return grid, sq3d, mapped
end

local function detectTurn()
    local containers = {}
    if workspace then table.insert(containers, workspace) end
    if ReplicatedStorage then table.insert(containers, ReplicatedStorage) end
    if LocalPlayer then
        local pg = LocalPlayer:FindFirstChildOfClass("PlayerGui")
        if pg then table.insert(containers, pg) end
    end

    for _, cont in ipairs(containers) do
        for _, inst in ipairs(cont:GetDescendants()) do
            if string.find(string.lower(inst.Name), "turn", 1, true) then
                if inst:IsA("StringValue") then
                    local v = string.lower(inst.Value)
                    if string.find(v, "white", 1, true) then return "White" end
                    if string.find(v, "black", 1, true) then return "Black" end
                elseif inst:IsA("TextLabel") and inst.Visible then
                    local t = string.lower(inst.Text)
                    if string.find(t, "white", 1, true) then return "White" end
                    if string.find(t, "black", 1, true) then return "Black" end
                end
            end
        end
    end
    return STATE.Turn
end

local function scanUniversal()
    local grid2d, sq2d, count2d = scan2DBoard()
    local grid3d, sq3d, count3d = scan3DBoard()
    STATE.Squares2D = sq2d
    STATE.Squares3D = sq3d
    STATE.Turn = detectTurn()

    local mode = CONFIG.ViewMode
    if mode == "2D" then
        STATE.BoardGrid = (count2d > 0) and grid2d or initStandardPosition()
        STATE.DetectedSource = (count2d > 0) and "2D" or "Fallback"
        STATE.DetectedCount = count2d
    elseif mode == "3D" then
        STATE.BoardGrid = (count3d > 0) and grid3d or initStandardPosition()
        STATE.DetectedSource = (count3d > 0) and "3D" or "Fallback"
        STATE.DetectedCount = count3d
    else
        if count2d > 0 and count2d >= count3d then
            STATE.BoardGrid = grid2d
            STATE.DetectedSource = "2D"
            STATE.DetectedCount = count2d
        elseif count3d > 0 then
            STATE.BoardGrid = grid3d
            STATE.DetectedSource = "3D"
            STATE.DetectedCount = count3d
        elseif #STATE.BoardGrid == 0 then
            STATE.BoardGrid = initStandardPosition()
            STATE.DetectedSource = "Fallback"
            STATE.DetectedCount = 0
        end
    end
end

local function clickAt(x, y)
    if typeof(mousemoverel) == "function" and typeof(mouse1click) == "function" and UserInputService then
        local cur = UserInputService:GetMouseLocation()
        mousemoverel(x - cur.X, y - cur.Y)
        task.wait(0.04)
        mouse1click()
        return true
    end
    return false
end

local function dispatchMove(cand)
    if not cand or not cand.move then
        return false, "Sin jugada seleccionada"
    end
    local mv = cand.move
    local fromAlg = coordsToAlgebraic(mv.fromF, mv.fromR)
    local toAlg = coordsToAlgebraic(mv.toF, mv.toR)

    local containers = {}
    if ReplicatedStorage then table.insert(containers, ReplicatedStorage) end
    if workspace then table.insert(containers, workspace) end

    for _, cont in ipairs(containers) do
        for _, rem in ipairs(cont:GetDescendants()) do
            if rem:IsA("RemoteEvent") or rem:IsA("RemoteFunction") then
                local lower = string.lower(rem.Name)
                for _, hint in ipairs(CONFIG.RemoteNameHints) do
                    if string.find(lower, string.lower(hint), 1, true) then
                        local ok = pcall(function()
                            if rem:IsA("RemoteEvent") then
                                rem:FireServer(mv.uci, fromAlg, toAlg, mv.promo)
                            else
                                rem:InvokeServer(mv.uci, fromAlg, toAlg, mv.promo)
                            end
                        end)
                        if ok then
                            return true, "Remote " .. rem.Name .. " -> " .. mv.uci
                        end
                    end
                end
            end
        end
    end

    local gFrom = STATE.Squares2D[mv.fromF] and STATE.Squares2D[mv.fromF][mv.fromR]
    local gTo = STATE.Squares2D[mv.toF] and STATE.Squares2D[mv.toF][mv.toR]
    if gFrom and gTo then
        local p1 = gFrom.AbsolutePosition + (gFrom.AbsoluteSize * 0.5)
        local p2 = gTo.AbsolutePosition + (gTo.AbsoluteSize * 0.5)
        if clickAt(p1.X, p1.Y) then
            task.wait(0.06)
            if clickAt(p2.X, p2.Y) then
                return true, "2D " .. fromAlg .. "->" .. toAlg
            end
        end
    end

    local pFrom = STATE.Squares3D[mv.fromF] and STATE.Squares3D[mv.fromF][mv.fromR]
    local pTo = STATE.Squares3D[mv.toF] and STATE.Squares3D[mv.toF][mv.toR]
    local cam = workspace and workspace.CurrentCamera
    if cam and pFrom and pTo then
        local s1, v1 = cam:WorldToViewportPoint(pFrom.Position)
        local s2, v2 = cam:WorldToViewportPoint(pTo.Position)
        if v1 and v2 and clickAt(s1.X, s1.Y) then
            task.wait(0.06)
            if clickAt(s2.X, s2.Y) then
                return true, "3D " .. fromAlg .. "->" .. toAlg
            end
        end
    end

    return false, "Consejo listo: " .. mv.uci
end

local function gridSignature(grid)
    local parts = {}
    for f = 1, 8 do
        for r = 1, 8 do
            local c = grid[f][r]
            if c then
                table.insert(parts, tostring(f) .. tostring(r) .. c.color .. c.type)
            end
        end
    end
    return table.concat(parts, "|")
end

local function isAllowedTurn()
    if CONFIG.AutoPlayOpponent or CONFIG.MyColor == "Auto" then
        return true
    end
    return string.lower(CONFIG.MyColor) == string.lower(STATE.Turn)
end

local function tickController()
    if not CONFIG.Enabled or not STATE.Running then
        return
    end

    local okScan, errScan = pcall(scanUniversal)
    if not okScan then
        STATE.LastError = tostring(errScan)
    end

    local turnChar = (string.lower(STATE.Turn) == "black") and "b" or "w"
    local sig = gridSignature(STATE.BoardGrid) .. ":" .. turnChar .. ":" .. STATE.DetectedSource

    if sig ~= STATE.LastSig or #STATE.Candidates == 0 then
        STATE.LastSig = sig
        local okRank, rankedOrErr = pcall(rankAllLegalMoves, STATE.BoardGrid, turnChar, CONFIG.MaxDepthPly)
        if okRank and type(rankedOrErr) == "table" then
            STATE.Candidates = rankedOrErr
            local idx = math.clamp(CONFIG.CandidateRank, 1, math.max(1, #STATE.Candidates))
            STATE.SelectedMove = STATE.Candidates[idx]
        else
            STATE.LastError = tostring(rankedOrErr)
        end
    end

    local chosen = STATE.SelectedMove
    if not chosen then
        STATE.StatusText = "[" .. STATE.DetectedSource .. "] Sin jugadas legales"
        return
    end

    STATE.StatusText = string.format(
        "[%s] #%d %s (%s) %s | P:%d | %s",
        STATE.DetectedSource,
        chosen.rank,
        chosen.move.san,
        chosen.move.uci,
        chosen.evalText,
        STATE.DetectedCount,
        CONFIG.AutoPlay and "AutoPlay" or "Consejo"
    )

    if CONFIG.AutoPlay and isAllowedTurn() then
        local now = os.clock()
        if (now - STATE.LastAutoTime) >= CONFIG.MoveDelay then
            STATE.LastAutoTime = now
            local okExec, msg = dispatchMove(chosen)
            STATE.StatusText = msg
            if okExec then
                STATE.BoardGrid = applyMoveToGrid(STATE.BoardGrid, chosen.move)
                STATE.Turn = (STATE.Turn == "White") and "Black" or "White"
                STATE.LastSig = ""
            end
        end
    end
end

local function createHUD()
    local parent = nil
    if LocalPlayer then
        local pg = LocalPlayer:FindFirstChildOfClass("PlayerGui")
        if pg then parent = pg end
    end
    if not parent then parent = CoreGui end
    if not parent then return end

    pcall(function()
        local prev = parent:FindFirstChild("BraceHubChessHUD")
        if prev then prev:Destroy() end
    end)

    local sg = Instance.new("ScreenGui")
    sg.Name = "BraceHubChessHUD"
    sg.ResetOnSpawn = false
    sg.DisplayOrder = 999999
    sg.Parent = parent

    local frame = Instance.new("Frame")
    frame.Size = UDim2.fromOffset(330, 228)
    frame.Position = UDim2.fromOffset(22, 84)
    frame.BackgroundColor3 = Color3.fromRGB(17, 19, 25)
    frame.BorderSizePixel = 0
    frame.Active = true
    frame.Draggable = true
    frame.Parent = sg

    local corner = Instance.new("UICorner")
    corner.CornerRadius = UDim.new(0, 8)
    corner.Parent = frame

    local title = Instance.new("TextLabel")
    title.Size = UDim2.new(1, -16, 0, 24)
    title.Position = UDim2.fromOffset(8, 6)
    title.BackgroundTransparency = 1
    title.Text = "BraceHub Chess Improved | Delta"
    title.TextColor3 = Color3.fromRGB(240, 244, 252)
    title.Font = Enum.Font.GothamBold
    title.TextSize = 14
    title.TextXAlignment = Enum.TextXAlignment.Left
    title.Parent = frame

    local status = Instance.new("TextLabel")
    status.Size = UDim2.new(1, -16, 0, 38)
    status.Position = UDim2.fromOffset(8, 32)
    status.BackgroundColor3 = Color3.fromRGB(28, 32, 42)
    status.Text = STATE.StatusText
    status.TextColor3 = Color3.fromRGB(140, 230, 175)
    status.Font = Enum.Font.Code
    status.TextSize = 11
    status.TextWrapped = true
    status.Parent = frame

    local list = Instance.new("TextLabel")
    list.Size = UDim2.new(1, -16, 0, 92)
    list.Position = UDim2.fromOffset(8, 76)
    list.BackgroundColor3 = Color3.fromRGB(23, 26, 35)
    list.Text = ""
    list.TextColor3 = Color3.fromRGB(215, 220, 232)
    list.Font = Enum.Font.Code
    list.TextSize = 11
    list.TextXAlignment = Enum.TextXAlignment.Left
    list.TextYAlignment = Enum.TextYAlignment.Top
    list.TextWrapped = true
    list.Parent = frame

    local modeBtn = Instance.new("TextButton")
    modeBtn.Size = UDim2.fromOffset(102, 34)
    modeBtn.Position = UDim2.fromOffset(8, 178)
    modeBtn.BackgroundColor3 = Color3.fromRGB(50, 95, 175)
    modeBtn.Text = "Consejo"
    modeBtn.TextColor3 = Color3.fromRGB(255, 255, 255)
    modeBtn.Font = Enum.Font.GothamBold
    modeBtn.TextSize = 12
    modeBtn.Parent = frame

    local viewBtn = Instance.new("TextButton")
    viewBtn.Size = UDim2.fromOffset(98, 34)
    viewBtn.Position = UDim2.fromOffset(116, 178)
    viewBtn.BackgroundColor3 = Color3.fromRGB(70, 75, 95)
    viewBtn.Text = "Vista: Auto"
    viewBtn.TextColor3 = Color3.fromRGB(255, 255, 255)
    viewBtn.Font = Enum.Font.GothamBold
    viewBtn.TextSize = 12
    viewBtn.Parent = frame

    local playBtn = Instance.new("TextButton")
    playBtn.Size = UDim2.fromOffset(102, 34)
    playBtn.Position = UDim2.fromOffset(220, 178)
    playBtn.BackgroundColor3 = Color3.fromRGB(45, 138, 92)
    playBtn.Text = "Jugar"
    playBtn.TextColor3 = Color3.fromRGB(255, 255, 255)
    playBtn.Font = Enum.Font.GothamBold
    playBtn.TextSize = 12
    playBtn.Parent = frame

    modeBtn.MouseButton1Click:Connect(function()
        CONFIG.AutoPlay = not CONFIG.AutoPlay
        modeBtn.Text = CONFIG.AutoPlay and "AutoPlay ON" or "Consejo"
        modeBtn.BackgroundColor3 = CONFIG.AutoPlay and Color3.fromRGB(175, 65, 65) or Color3.fromRGB(50, 95, 175)
    end)

    viewBtn.MouseButton1Click:Connect(function()
        if CONFIG.ViewMode == "Auto" then
            CONFIG.ViewMode = "2D"
        elseif CONFIG.ViewMode == "2D" then
            CONFIG.ViewMode = "3D"
        else
            CONFIG.ViewMode = "Auto"
        end
        viewBtn.Text = "Vista: " .. CONFIG.ViewMode
        STATE.LastSig = ""
    end)

    playBtn.MouseButton1Click:Connect(function()
        if STATE.SelectedMove then
            local okExec, msg = dispatchMove(STATE.SelectedMove)
            STATE.StatusText = msg
            if okExec then
                STATE.BoardGrid = applyMoveToGrid(STATE.BoardGrid, STATE.SelectedMove.move)
                STATE.Turn = (STATE.Turn == "White") and "Black" or "White"
                STATE.LastSig = ""
            end
        end
    end)

    task.spawn(function()
        while STATE.Running and sg.Parent do
            status.Text = STATE.StatusText
            local lines = {}
            for i = 1, math.min(5, #STATE.Candidates) do
                local c = STATE.Candidates[i]
                local mark = (STATE.SelectedMove and c.move.uci == STATE.SelectedMove.move.uci) and ">" or " "
                table.insert(lines, string.format("%s#%d %s (%s) %s", mark, c.rank, c.move.san, c.move.uci, c.evalText))
            end
            list.Text = (#lines > 0) and table.concat(lines, "
") or "Calculando jugadas..."
            task.wait(0.25)
        end
    end)
end

if type(getgenv) == "function" then
    getgenv().BraceHubChessImproved = {
        Config = CONFIG,
        State = STATE,
        SetAutoPlay = function(v) CONFIG.AutoPlay = not not v end,
        SetViewMode = function(m) CONFIG.ViewMode = tostring(m); STATE.LastSig = "" end,
        ForceTick = function() STATE.LastSig = ""; tickController() end,
        Stop = function() STATE.Running = false end,
    }
end

pcall(createHUD)
task.spawn(function()
    while STATE.Running do
        tickController()
        task.wait(CONFIG.ScanInterval)
    end
end)
print("[BraceHubChessImproved] Cargado correctamente.")
