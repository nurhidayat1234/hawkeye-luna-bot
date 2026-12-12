// hawkeye-luna — combined-arms controller for battle.training (Armor, Season 3 / Season 2)
// Original design: Dijkstra distance fields per objective (clearance-weighted so hulls
// stay off buildings), contact memory with velocity estimates, squad focus fire with
// target leading, range-band kiting with front-armor facing, halt-to-shoot accuracy,
// friendly-fire lane checks, artillery dodging, objective play with APC capture weight.
"use strict";

const FP = 65536;
const FULL = 4096;
const DRAFT = ["mbt", "mbt", "scout", "scout"];

let R = null;          // rules
let MAP = null;        // map
let SIDE = 0;
let W = 0, H = 0;
let passGrid = null;   // Uint8Array passable per tile
let costGrid = null;   // Float32Array enter cost per tile
let fields = [];       // per-objective Dijkstra fields
let spawnField = null; // field to own spawn
let foeSpawnField = null;
let objectives0 = [];  // objective list from hello
let mySpawn = [0, 0], foeSpawn = [0, 0];
let memory = new Map(); // enemy id -> {kind,x,y,vx,vy,hpFrac,last,seen}
let unitState = new Map(); // own id -> {blockedTicks, role}
let centreOpensAt = 0;

function t2f(v) { return v / FP; }
function distT(ax, ay, bx, by) { const dx = bx - ax, dy = by - ay; return Math.sqrt(dx * dx + dy * dy) / FP; }
function angTo(ax, ay, bx, by) { return Math.round(Math.atan2(by - ay, bx - ax) / (2 * Math.PI) * FULL) & (FULL - 1); }
function angDiff(a, b) { let d = (b - a) & (FULL - 1); return d > FULL / 2 ? d - FULL : d; }
function clamp(v, lo, hi) { return v < lo ? lo : v > hi ? hi : v; }
function tileAt(x, y) {
  const tx = Math.floor(x / FP), ty = Math.floor(y / FP);
  if (tx < 0 || ty < 0 || tx >= W || ty >= H) return -1;
  return ty * W + tx;
}
function passableXY(x, y) { const i = tileAt(x, y); return i >= 0 && passGrid[i] === 1; }
function groundH(i) { return MAP.ground ? MAP.ground[i] : MAP.heights[i]; }

// ---------- map analysis (hello) ----------
function buildGrids() {
  W = MAP.width; H = MAP.height;
  passGrid = new Uint8Array(W * H);
  costGrid = new Float32Array(W * H);
  for (let i = 0; i < W * H; i++) {
    const sp = R.terrainSpeed[MAP.terrain[i]] ?? 0;
    passGrid[i] = sp > 0 ? 1 : 0;
    costGrid[i] = sp > 0 ? FP / sp : 1e9;
  }
  // clearance penalty: prefer tiles away from walls so hulls do not scrape buildings
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const i = y * W + x;
    if (!passGrid[i]) continue;
    let pen = 0;
    const nb = [[1,0],[-1,0],[0,1],[0,-1],[1,1],[1,-1],[-1,1],[-1,-1]];
    for (let k = 0; k < 8; k++) {
      const nx = x + nb[k][0], ny = y + nb[k][1];
      if (nx < 0 || ny < 0 || nx >= W || ny >= H || !passGrid[ny * W + nx]) pen += k < 4 ? 0.55 : 0.22;
    }
    // forest hides us but slows shells/sensors; slight preference to stay out unless capturing
    if (MAP.terrain[i] === 1) pen += 0.15;
    costGrid[i] *= 1 + pen;
  }
}

function dijkstra(sx, sy) {
  // seed nearest passable tile if the seed itself is blocked
  let seed = -1;
  if (sx >= 0 && sy >= 0 && sx < W && sy < H && passGrid[sy * W + sx]) seed = sy * W + sx;
  else {
    outer: for (let r = 1; r < 12; r++) {
      for (let dy = -r; dy <= r; dy++) for (let dx = -r; dx <= r; dx++) {
        const nx = sx + dx, ny = sy + dy;
        if (nx >= 0 && ny >= 0 && nx < W && ny < H && passGrid[ny * W + nx]) { seed = ny * W + nx; break outer; }
      }
    }
  }
  const dist = new Float32Array(W * H).fill(Infinity);
  if (seed < 0) return dist;
  dist[seed] = 0;
  const done = new Uint8Array(W * H);
  const heap = [seed];
  const push = (v) => { heap.push(v); let i = heap.length - 1; while (i > 0) { const p = (i - 1) >> 1; if (dist[heap[p]] <= dist[heap[i]]) break; const t = heap[p]; heap[p] = heap[i]; heap[i] = t; i = p; } };
  const pop = () => { const top = heap[0], last = heap.pop(); if (heap.length) { heap[0] = last; let i = 0; for (;;) { let l = 2 * i + 1, r = l + 1, m = i; if (l < heap.length && dist[heap[l]] < dist[heap[m]]) m = l; if (r < heap.length && dist[heap[r]] < dist[heap[m]]) m = r; if (m === i) break; const t = heap[m]; heap[m] = heap[i]; heap[i] = t; i = m; } } return top; };
  while (heap.length) {
    const cur = pop();
    if (done[cur]) continue;
    done[cur] = 1;
    const cx = cur % W, cy = (cur / W) | 0, cd = dist[cur];
    const nb = [[1,0],[-1,0],[0,1],[0,-1]];
    for (let k = 0; k < 4; k++) {
      const nx = cx + nb[k][0], ny = cy + nb[k][1];
      if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
      const ni = ny * W + nx;
      if (!passGrid[ni] || done[ni]) continue;
      const nd = cd + costGrid[ni];
      if (nd < dist[ni] - 1e-6) { dist[ni] = nd; push(ni); }
    }
  }
  return dist;
}

function fieldDist(field, x, y) { const i = tileAt(x, y); return i < 0 ? Infinity : field[i]; }

// waypoint: walk the field gradient, then shortcut to the farthest point with a clear hull line
function fieldWaypoint(field, x, y, tx, ty) {
  let cx = Math.floor(x / FP), cy = Math.floor(y / FP);
  if (cx < 0 || cy < 0 || cx >= W || cy >= H) return [tx, ty];
  const pts = [];
  for (let step = 0; step < 26; step++) {
    const cur = field[cy * W + cx];
    if (!isFinite(cur) || cur < 1.2) { pts.push([tx, ty]); break; }
    let best = cur, bx = cx, by = cy;
    for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
      if (!dx && !dy) continue;
      const nx = cx + dx, ny = cy + dy;
      if (nx < 0 || ny < 0 || nx >= W || ny >= H || !passGrid[ny * W + nx]) continue;
      if (dx && dy && (!passGrid[cy * W + nx] || !passGrid[ny * W + cx])) continue; // corner rule
      const v = field[ny * W + nx] + 0.01 * Math.sqrt(dx * dx + dy * dy);
      if (v < best) { best = v; bx = nx; by = ny; }
    }
    if (bx === cx && by === cy) break;
    cx = bx; cy = by;
    pts.push([(cx + 0.5) * FP, (cy + 0.5) * FP]);
  }
  if (!pts.length) return [tx, ty];
  for (let i = pts.length - 1; i > 0; i--) {
    if (hullLineClear(x, y, pts[i][0], pts[i][1])) return pts[i];
  }
  return pts[0];
}

function hullLineClear(ax, ay, bx, by) {
  const d = distT(ax, ay, bx, by);
  const steps = Math.max(1, Math.ceil(d * 2.5));
  const px = d > 0 ? -(by - ay) / (d * FP) * 0.42 * FP : 0;
  const py = d > 0 ? (bx - ax) / (d * FP) * 0.42 * FP : 0;
  for (let s = 1; s <= steps; s++) {
    const x = ax + (bx - ax) * s / steps, y = ay + (by - ay) * s / steps;
    if (!passableXY(x, y) || !passableXY(x + px, y + py) || !passableXY(x - px, y - py)) return false;
  }
  return true;
}

// line of sight / direct-shell lane: sample heights, ruins and buildings block
function laneClear(ax, ay, bx, by, eyeA, eyeB) {
  const ia = tileAt(ax, ay), ib = tileAt(bx, by);
  if (ia < 0 || ib < 0) return { clear: false, forest: 99 };
  const ha = groundH(ia) + eyeA, hb = groundH(ib) + eyeB;
  const d = distT(ax, ay, bx, by);
  const steps = Math.max(2, Math.ceil(d * 2));
  let forest = 0, lastForestTile = -1;
  for (let s = 1; s < steps; s++) {
    const f = s / steps;
    const x = ax + (bx - ax) * f, y = ay + (by - ay) * f;
    const i = tileAt(x, y);
    if (i < 0) return { clear: false, forest };
    const cls = MAP.terrain[i];
    if (cls === 6) return { clear: false, forest };            // ruin blocks everything
    if (cls === 1 && i !== lastForestTile) { forest++; lastForestTile = i; }
    const lineH = ha + (hb - ha) * f;
    if (MAP.heights[i] > lineH + 2) return { clear: false, forest };
  }
  return { clear: true, forest };
}

// ---------- driving ----------
function driveOrder(u, tx, ty, opts) {
  opts = opts || {};
  const d = distT(u.x, u.y, tx, ty);
  const want = angTo(u.x, u.y, tx, ty);
  const err = angDiff(u.heading, want);
  const absErr = Math.abs(err);
  let throttle;
  if (opts.reverse) {
    // back towards the point while keeping the hull facing opts.faceAngle
    const faceErr = angDiff(u.heading, opts.faceAngle);
    const steer = clamp(Math.round(faceErr * 24), -FP, FP);
    throttle = absErr > 300 ? -FP : Math.round(-FP * Math.cos(err / FULL * 2 * Math.PI));
    if (d < (opts.stopDist || 0.8)) throttle = 0;
    return { throttle: clamp(throttle, -FP, FP), steer };
  }
  const steer = clamp(Math.round(err * 28), -FP, FP);
  const align = Math.cos(err / FULL * 2 * Math.PI);
  throttle = Math.round(FP * clamp(align, -0.35, 1) * (opts.speedFrac || 1));
  if (absErr > 420) throttle = Math.min(throttle, Math.round(FP * 0.12)); // turn first
  const stopD = opts.stopDist !== undefined ? opts.stopDist : 0.7;
  if (d < stopD) throttle = 0;
  else if (!opts.cruise && d < stopD + 2.5) throttle = Math.min(throttle, Math.round(FP * (0.25 + 0.3 * (d - stopD))));
  return { throttle: clamp(throttle, -FP, FP), steer };
}

function faceOrder(u, faceAngle, throttle) {
  const err = angDiff(u.heading, faceAngle);
  return { throttle: throttle || 0, steer: clamp(Math.round(err * 28), -FP, FP) };
}

// rotate a desired move direction until the hull probe ahead is passable
function avoidWalls(u, tx, ty) {
  if (u.kind === "drone") return [tx, ty];
  const base = Math.atan2(ty - u.y, tx - u.x);
  const probe = 1.7 * FP;
  for (const off of [0, 0.6, -0.6, 1.2, -1.2, 1.9, -1.9]) {
    const a = base + off;
    if (passableXY(u.x + Math.cos(a) * probe, u.y + Math.sin(a) * probe)) {
      if (off === 0) return [tx, ty];
      const d = Math.max(distT(u.x, u.y, tx, ty), 4) * FP;
      return [u.x + Math.cos(a) * d, u.y + Math.sin(a) * d];
    }
  }
  return [tx, ty];
}

// ---------- targeting ----------
const THREAT = { mbt: 100, missile: 90, artillery: 70, apc: 88, engineer: 35, scout: 45, drone: 20 };
function pickPrimary(units, tick) {
  let best = null, bestScore = -1;
  for (const [id, m] of memory) {
    const age = tick - m.last;
    if (age > 300) continue;
    const maxHp = (R.units[m.kind] && R.units[m.kind].maxHp) || 100;
    const hpLeft = Math.max(8, m.hpFrac / FP * maxHp);
    let nearest = Infinity;
    for (const u of units) if (u.alive) nearest = Math.min(nearest, distT(u.x, u.y, m.x, m.y));
    if (nearest > 46 && age > 40) continue;
    const score = (THREAT[m.kind] || 40) * 140 / hpLeft / (1 + nearest * 0.03) * (m.seen ? 1 : 0.55);
    if (score > bestScore) { bestScore = score; best = { id, ...m }; }
  }
  return best;
}

function predicted(m, ticksAhead) {
  return [m.x + m.vx * ticksAhead, m.y + m.vy * ticksAhead];
}

function laneFriendlyBlocked(u, tx, ty, units) {
  if (!R.friendlyFire) return false;
  const dx = tx - u.x, dy = ty - u.y;
  const len2 = dx * dx + dy * dy;
  if (len2 === 0) return false;
  for (const f of units) {
    if (!f.alive || f.id === u.id || f.kind === "drone") continue;
    const t = ((f.x - u.x) * dx + (f.y - u.y) * dy) / len2;
    if (t < 0.04 || t > 0.96) continue;
    const px = u.x + dx * t, py = u.y + dy * t;
    if (distT(f.x, f.y, px, py) < 1.15) return true;
  }
  return false;
}

// ---------- controller ----------
globalThis.controller = {
  draft(h) {
    const d = h.draft;
    if (!d) return undefined;
    const cost = DRAFT.reduce((c, k) => c + (d.costs[k] ?? 99), 0);
    return cost <= d.budget && DRAFT.every(k => d.roster.includes(k)) ? DRAFT.slice() : undefined;
  },

  hello(h) {
    R = h.rules; MAP = h.map; SIDE = h.side;
    objectives0 = h.objectives || [];
    centreOpensAt = (R.objectives && R.objectives.centreOpensAt) || 0;
    mySpawn = MAP.spawns[SIDE]; foeSpawn = MAP.spawns[1 - SIDE];
    buildGrids();
    fields = objectives0.map(o => dijkstra(Math.floor(o.x / FP), Math.floor(o.y / FP)));
    spawnField = dijkstra(mySpawn[0], mySpawn[1]);
    foeSpawnField = dijkstra(foeSpawn[0], foeSpawn[1]);
    memory = new Map(); unitState = new Map();
    let scoutN = 0;
    for (const u of h.units) {
      let role = u.kind;
      if (u.kind === "scout") role = scoutN++ === 0 ? "scoutA" : "scoutB";
      unitState.set(u.id, { role, blockedTicks: 0, recover: 0, mineTick: -999, smokeTick: -999 });
    }
  },

  tick(o) {
    const tick = o.tick;
    const units = o.units;
    const alive = units.filter(u => u.alive);
    // --- contact memory ---
    const seenNow = new Set();
    for (const c of o.contacts) {
      seenNow.add(c.id);
      const prev = memory.get(c.id);
      let vx = 0, vy = 0;
      if (prev && tick > prev.last) {
        const dt = tick - prev.last;
        vx = clamp((c.x - prev.x) / dt, -0.4 * FP, 0.4 * FP);
        vy = clamp((c.y - prev.y) / dt, -0.4 * FP, 0.4 * FP);
        vx = prev.vx * 0.5 + vx * 0.5; vy = prev.vy * 0.5 + vy * 0.5;
      }
      memory.set(c.id, { kind: c.kind, x: c.x, y: c.y, vx, vy, hpFrac: c.hpFrac, last: tick, seen: true });
    }
    for (const [id, m] of memory) {
      if (!seenNow.has(id)) {
        m.seen = false;
        const age = tick - m.last;
        if (age > 400) { memory.delete(id); continue; }
        // dead-reckon briefly, then freeze
        if (age < 60) { m.x += m.vx; m.y += m.vy; }
      }
    }

    const primary = pickPrimary(alive, tick);
    const myScore = o.score[SIDE], foeScore = o.score[1 - SIDE];
    const ticksLeft = R.maxTicks - tick;
    const totalWeight = objectives0.reduce((s, ob) => s + ob.weight, 0) || 1;
    const leadSafe = myScore - foeScore > ticksLeft * totalWeight * 0.55 && tick > 1500;
    const desperate = foeScore - myScore > ticksLeft * totalWeight * 0.45 && tick > 1500;

    // --- objective assignment ---
    const objs = o.objectives.map((ob, i) => ({ ...ob, idx: i }));
    const centreIdx = objs.reduce((bi, ob, i) => (ob.weight > objs[bi].weight ? i : bi), 0);
    const flankIdx = objs.map((ob, i) => i).filter(i => i !== centreIdx);
    // nearest flank to our spawn
    let nearFlank = flankIdx.length ? flankIdx[0] : centreIdx;
    for (const i of flankIdx) {
      if (fieldDist(fields[i], mySpawn[0] * FP, mySpawn[1] * FP) < fieldDist(fields[nearFlank], mySpawn[0] * FP, mySpawn[1] * FP)) nearFlank = i;
    }
    const centreOpen = tick >= centreOpensAt - 160; // stage early, arrive as it opens

    if (!o.canMove) return { units: alive.map(u => ({ id: u.id })) };
    const orders = [];
    for (const u of units) {
      if (!u.alive) continue;
      const st = unitState.get(u.id) || { role: u.kind, blockedTicks: 0, recover: 0, mineTick: -999, smokeTick: -999 };
      unitState.set(u.id, st);
      const spec = R.units[u.kind];
      const gun = spec.gun || {};
      const order = { id: u.id };

      // nearest visible enemy + primary distances
      let nearFoe = null, nearFoeD = Infinity;
      for (const c of o.contacts) {
        const d = distT(u.x, u.y, c.x, c.y);
        if (d < nearFoeD) { nearFoeD = d; nearFoe = c; }
      }
      const primD = primary ? distT(u.x, u.y, primary.x, primary.y) : Infinity;

      // ---------- goal point by role ----------
      let goal = null, goalField = null, holdRadius = 0, anchorObj = null;
      const centre = objs[centreIdx], flank = objs[nearFlank];
      if (st.role === "apc") {
        const target = centreOpen || !flankIdx.length ? centre : flank;
        goal = [target.x, target.y]; goalField = fields[target.idx]; holdRadius = t2f(target.radius) * 0.55; anchorObj = target;
      } else if (st.role === "mbt") {
        const target = centreOpen || !flankIdx.length ? centre : flank;
        // overwatch: inside the ring edge towards the enemy spawn
        const a = Math.atan2(foeSpawn[1] * FP - target.y, foeSpawn[0] * FP - target.x);
        const rr = t2f(target.radius) * 0.45 * FP;
        goal = [target.x + Math.cos(a) * rr, target.y + Math.sin(a) * rr];
        goalField = fields[target.idx]; holdRadius = 2.2; anchorObj = target;
      } else if (st.role === "scoutA") {
        const target = flankIdx.length ? flank : centre;
        goal = [target.x, target.y]; goalField = fields[target.idx]; holdRadius = t2f(target.radius) * 0.5; anchorObj = target;
      } else if (st.role === "scoutB") {
        if (primary && primD < 55) { goal = [primary.x, primary.y]; }
        else { const target = centre; goal = [target.x, target.y]; goalField = fields[target.idx]; }
        holdRadius = 8;
      } else if (u.kind === "drone") {
        if (primary) goal = [primary.x, primary.y];
        else { goal = [centre.x, centre.y]; }
        holdRadius = 17;
      } else if (u.kind === "missile" || u.kind === "artillery") {
        const target = centre;
        goal = [target.x, target.y]; goalField = fields[target.idx]; holdRadius = u.kind === "artillery" ? 34 : 26;
      } else if (u.kind === "engineer") {
        const target = centreOpen ? centre : flank;
        goal = [target.x, target.y]; goalField = fields[target.idx]; holdRadius = t2f(target.radius) * 0.7;
      } else {
        goal = [centre.x, centre.y]; goalField = fields[centre.idx]; holdRadius = 3;
      }

      // retreat when badly hurt and not safely holding a lead
      const hpFrac = u.hp / u.maxHp;
      let retreating = false;
      if (hpFrac < 0.32 && nearFoeD < 30 && !leadSafe && u.kind !== "drone") {
        goal = [mySpawn[0] * FP, mySpawn[1] * FP]; goalField = spawnField; holdRadius = 2; retreating = true;
      }
      // resupply finite-ammo guns when empty
      if ((u.kind === "artillery" || u.kind === "missile" || u.kind === "mbt") && u.ammo === 0) {
        goal = [mySpawn[0] * FP, mySpawn[1] * FP]; goalField = spawnField; holdRadius = 1.5; retreating = true;
      }

      // ---------- artillery dodge ----------
      let dodge = null;
      for (const inc of o.incoming || []) {
        const d = distT(u.x, u.y, inc.x, inc.y);
        if (d < 4.2 && u.kind !== "drone") {
          const a = Math.atan2(u.y - inc.y, u.x - inc.x) + 0.7;
          dodge = [u.x + Math.cos(a) * 7 * FP, u.y + Math.sin(a) * 7 * FP];
          break;
        }
      }

      // ---------- combat positioning ----------
      const rangeBand = { mbt: [19, 27], scout: [12.5, 16.5], apc: [9.5, 13], missile: [20, 34], artillery: [26, 48], engineer: [5.5, 8], drone: [15, 20] }[u.kind] || [10, 16];
      const combatFoe = primary && primD < 42 && (primary.seen || tick - primary.last < 80) ? primary : (nearFoe ? { ...nearFoe, vx: 0, vy: 0, seen: true } : null);
      const combatD = combatFoe ? distT(u.x, u.y, combatFoe.x, combatFoe.y) : Infinity;
      let move = null;

      const mustContest = anchorObj && !retreating
        && !(anchorObj.owner === SIDE && anchorObj.state === "held")
        && distT(u.x, u.y, anchorObj.x, anchorObj.y) > t2f(anchorObj.radius) * 0.85
        && tick >= centreOpensAt - 40;
      if (dodge) {
        const [dx2, dy2] = avoidWalls(u, dodge[0], dodge[1]);
        move = driveOrder(u, dx2, dy2, { stopDist: 0.5 });
      } else if (combatFoe && combatD < rangeBand[1] + 9 && !retreating && u.kind !== "drone" && !(mustContest && combatD >= rangeBand[0] - 3)) {
        const face = angTo(u.x, u.y, combatFoe.x, combatFoe.y);
        const gunReady = u.reload <= 3;
        if (combatD < rangeBand[0]) {
          // too close: reverse away, front armor to the threat
          const a = Math.atan2(u.y - combatFoe.y, u.x - combatFoe.x);
          const back = [u.x + Math.cos(a) * 9 * FP, u.y + Math.sin(a) * 9 * FP];
          const [bx, by] = avoidWalls(u, back[0], back[1]);
          move = driveOrder(u, bx, by, { reverse: true, faceAngle: face, stopDist: 0.4 });
        } else if (combatD > rangeBand[1]) {
          const [gx, gy] = avoidWalls(u, combatFoe.x, combatFoe.y);
          move = driveOrder(u, gx, gy, { stopDist: rangeBand[1] - 2 });
        } else if (gunReady && combatFoe.seen) {
          move = faceOrder(u, face, 0); // halt: zero dispersion, front armor
        } else {
          // in band, reloading: slow lateral drift to spoil enemy aim, keep facing
          const a = Math.atan2(combatFoe.y - u.y, combatFoe.x - u.x) + (u.id % 2 ? 1.35 : -1.35);
          const drift = [u.x + Math.cos(a) * 6 * FP, u.y + Math.sin(a) * 6 * FP];
          const [gx, gy] = avoidWalls(u, drift[0], drift[1]);
          move = driveOrder(u, gx, gy, { stopDist: 0.6, speedFrac: 0.55 });
          // keep hull roughly towards foe while drifting (armor facing)
          const faceErr = angDiff(u.heading, face);
          if (Math.abs(faceErr) > 700) move = faceOrder(u, face, Math.round(FP * 0.25));
        }
      } else {
        // travel to goal via field gradient (drones fly straight)
        let wp = goal;
        if (goalField && u.kind !== "drone") {
          if (!st.wp || tick - st.wpTick >= 8 || distT(u.x, u.y, st.wp[0], st.wp[1]) < 1.1
              || st.wpGoal !== goal[0] + "," + goal[1]) {
            st.wp = fieldWaypoint(goalField, u.x, u.y, goal[0], goal[1]);
            st.wpTick = tick; st.wpGoal = goal[0] + "," + goal[1];
          }
          wp = st.wp;
        }
        const goalD = distT(u.x, u.y, goal[0], goal[1]);
        if (goalD <= holdRadius && !retreating) {
          // arrived: face the likely threat direction, sit still (capture / accuracy)
          const face = primary ? angTo(u.x, u.y, primary.x, primary.y)
            : angTo(u.x, u.y, foeSpawn[0] * FP, foeSpawn[1] * FP);
          move = u.kind === "drone" ? driveOrder(u, goal[0], goal[1], { stopDist: holdRadius })
                                    : faceOrder(u, face, 0);
          if (u.kind === "drone" && nearFoeD < 15) {
            const a = Math.atan2(u.y - nearFoe.y, u.x - nearFoe.x);
            move = driveOrder(u, u.x + Math.cos(a) * 10 * FP, u.y + Math.sin(a) * 10 * FP, { stopDist: 0.5 });
          }
        } else {
          const [gx, gy] = avoidWalls(u, wp[0], wp[1]);
          const isGoal = wp[0] === goal[0] && wp[1] === goal[1];
          move = driveOrder(u, gx, gy, isGoal ? { stopDist: Math.min(holdRadius, 1.2) } : { stopDist: 0.25, cruise: true });
        }
      }

      // blocked recovery: reverse out with a turn
      if (u.blocked && u.kind !== "drone") { st.blockedTicks++; if (st.blockedTicks >= 3) { st.recover = 9; st.blockedTicks = 0; } }
      else st.blockedTicks = 0;
      if (st.recover > 0) {
        st.recover--;
        move = { throttle: -Math.round(FP * 0.8), steer: (u.id % 2 ? 1 : -1) * Math.round(FP * 0.7) };
      }
      order.throttle = clamp(Math.round(move.throttle), -FP, FP);
      order.steer = clamp(Math.round(move.steer), -FP, FP);

      // ---------- fire control ----------
      const eye = spec.eyeHeight || 5;
      if (u.kind === "missile") {
        // lock the primary (or nearest) every tick; fire when locked
        const tgt = primary && primary.seen ? primary : (nearFoe ? { id: nearFoe.id, x: nearFoe.x, y: nearFoe.y } : null);
        if (tgt) {
          order.target = tgt.id;
          order.aimAt = [Math.round(tgt.x), Math.round(tgt.y)];
          const d = distT(u.x, u.y, tgt.x, tgt.y);
          if (u.reload === 0 && u.ammo !== 0 && d * FP >= (gun.minRange || 0) && d * FP <= (gun.maxRange || 0)
              && u.lockTarget === tgt.id && u.lockTicks >= (gun.lockTicks || 40)) {
            order.fire = true;
          }
        }
      } else if (u.kind === "artillery") {
        const tgt = primary && primary.seen ? primary : null;
        if (tgt && u.reload === 0 && u.ammo !== 0) {
          const d = distT(u.x, u.y, tgt.x, tgt.y);
          const flight = 40 + d; // ~2s + 0.05s/tile in ticks
          const [px, py] = predicted(tgt, flight);
          const pd = distT(u.x, u.y, px, py);
          if (pd * FP >= (gun.minRange || 0) && pd * FP <= (gun.maxRange || 0)
              && !laneFriendlyBlocked(u, px, py, alive)) {
            order.fire = [Math.round(px), Math.round(py)];
          }
        }
        if (primary) order.aimAt = [Math.round(primary.x), Math.round(primary.y)];
      } else if (gun.mode === "direct") {
        // choose this unit's shot: primary if engageable, else best visible in range
        let shot = null;
        const candidates = [];
        if (primary && primary.seen) candidates.push(primary);
        for (const c of o.contacts) if (!primary || c.id !== primary.id) candidates.push({ ...c, vx: (memory.get(c.id) || {}).vx || 0, vy: (memory.get(c.id) || {}).vy || 0, seen: true });
        for (const cand of candidates) {
          if (cand.kind === "drone" && gun.antiAir === false) continue;
          const d = distT(u.x, u.y, cand.x, cand.y);
          if (d * FP > (gun.maxRange || 0) * 0.99) continue;
          const shellT = gun.shellSpeed ? d / (gun.shellSpeed / FP) : 0;
          const [px, py] = predicted(cand, shellT);
          const lane = laneClear(u.x, u.y, px, py, eye, (R.units[cand.kind] || {}).eyeHeight || 5);
          if (!lane.clear || lane.forest >= 7) continue;
          if (laneFriendlyBlocked(u, px, py, alive)) continue;
          shot = { cand, px, py, d };
          break;
        }
        if (shot) {
          order.aimAt = [Math.round(shot.px), Math.round(shot.py)];
          if (u.reload === 0 && u.ammo !== 0) order.fire = [Math.round(shot.px), Math.round(shot.py)];
        } else if (primary) {
          order.aimAt = [Math.round(primary.x), Math.round(primary.y)];
        }
      } else if (u.kind === "engineer") {
        const g2 = spec.gun2;
        if (nearFoe && nearFoeD * FP <= (g2 ? g2.maxRange : 0) && u.reload2 === 0) {
          // MG fires along hull; only when roughly facing
          const face = angTo(u.x, u.y, nearFoe.x, nearFoe.y);
          if (Math.abs(angDiff(u.heading, face)) < 160) order.fire = true;
        }
        if (nearFoeD < 17 && u.charges && u.charges.smoke > 0 && tick - st.smokeTick > 260 && hpFrac < 0.85) {
          order.ability = "smoke"; st.smokeTick = tick;
        } else if (u.charges && u.charges.mine > 0 && tick - st.mineTick > 200) {
          const ob = objs[centreIdx];
          if (distT(u.x, u.y, ob.x, ob.y) < t2f(ob.radius) + 2 && tick > 200) { order.ability = "mine"; st.mineTick = tick; }
        }
      }

      orders.push(order);
    }
    return { units: orders };
  },
};
