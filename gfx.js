/* Cosmic zoomies renderer: WebGL2, no libraries.
   Gfx.init(canvas, onProgress) builds everything; Gfx.render(state) draws one frame. */
const Gfx = (() => {
'use strict';
const PI = Math.PI, TAU = PI * 2, cl = (x, a = 0, b = 1) => Math.max(a, Math.min(b, x)), mix = (a, b, t) => a + (b - a) * t;
const ss = (a, b, x) => { x = cl((x - a) / (b - a)); return x * x * (3 - 2 * x); };
const hex = h => [1, 3, 5].map(i => parseInt(h.substr(i, 2), 16) / 255), lin = h => hex(h).map(v => v ** 2.2);
const mixc = (a, b, t) => a.map((v, i) => mix(v, b[i], t));

/* ---------- matrices (column major) ---------- */
const mul = (a, b) => { const o = new Float32Array(16); for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) o[c * 4 + r] = a[r] * b[c * 4] + a[r + 4] * b[c * 4 + 1] + a[r + 8] * b[c * 4 + 2] + a[r + 12] * b[c * 4 + 3]; return o; };
const M = (...m) => m.reduce(mul);
const T = (x, y, z) => [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, x, y, z, 1];
const S = (x, y = x, z = x) => [x, 0, 0, 0, 0, y, 0, 0, 0, 0, z, 0, 0, 0, 0, 1];
const RX = a => { const c = Math.cos(a), s = Math.sin(a); return [1, 0, 0, 0, 0, c, s, 0, 0, -s, c, 0, 0, 0, 0, 1]; };
const RY = a => { const c = Math.cos(a), s = Math.sin(a); return [c, 0, -s, 0, 0, 1, 0, 0, s, 0, c, 0, 0, 0, 0, 1]; };
const RZ = a => { const c = Math.cos(a), s = Math.sin(a); return [c, s, 0, 0, -s, c, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]; };
const I = S(1);
const xf = (m, p) => [0, 1, 2].map(i => m[i] * p[0] + m[i + 4] * p[1] + m[i + 8] * p[2] + m[i + 12]);
const sub = (a, b) => a.map((v, i) => v - b[i]), dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const nrm = a => { const l = Math.hypot(...a) || 1; return a.map(v => v / l); };
const crs = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const look = (e, t, u = [0, 1, 0]) => { const z = nrm(sub(e, t)), x = nrm(crs(u, z)), y = crs(z, x); return [x[0], y[0], z[0], 0, x[1], y[1], z[1], 0, x[2], y[2], z[2], 0, -dot(x, e), -dot(y, e), -dot(z, e), 1]; };
const persp = (f, a, n, r, sx, sy) => { const t = 1 / Math.tan(f / 2); return [t / a, 0, 0, 0, 0, t, 0, 0, -sx, -sy, (r + n) / (n - r), -1, 0, 0, 2 * r * n / (n - r), 0]; };
const ortho = (w, h, n, f) => [1 / w, 0, 0, 0, 0, 1 / h, 0, 0, 0, 0, 2 / (n - f), 0, 0, 0, (f + n) / (n - f), 1];

/* ---------- noise ---------- */
const P = new Uint8Array(512); { let s = 11; const a = [...Array(256).keys()]; for (let i = 255; i > 0; i--) { s = s * 16807 % 2147483647; const j = s % (i + 1);[a[i], a[j]] = [a[j], a[i]]; } for (let i = 0; i < 512; i++) P[i] = a[i & 255]; }
const gr = (h, x, y, z) => { h &= 15; const u = h < 8 ? x : y, v = h < 4 ? y : h === 12 || h === 14 ? x : z; return (h & 1 ? -u : u) + (h & 2 ? -v : v); };
function n3(x, y, z, per = 256) {          // gradient noise, periodic in x
  const X = Math.floor(x), Y = Math.floor(y), Z = Math.floor(z); x -= X; y -= Y; z -= Z;
  const x0 = ((X % per) + per) % per, x1 = (x0 + 1) % per, y0 = Y & 255, z0 = Z & 255, f = t => t * t * t * (t * (t * 6 - 15) + 10), u = f(x), v = f(y), w = f(z);
  const A = P[x0] + y0, B = P[x1] + y0, AA = P[A & 255] + z0, AB = P[A + 1 & 255] + z0, BA = P[B & 255] + z0, BB = P[B + 1 & 255] + z0;
  return mix(mix(mix(gr(P[AA], x, y, z), gr(P[BA], x - 1, y, z), u), mix(gr(P[AB], x, y - 1, z), gr(P[BB], x - 1, y - 1, z), u), v),
    mix(mix(gr(P[AA + 1], x, y, z - 1), gr(P[BA + 1], x - 1, y, z - 1), u), mix(gr(P[AB + 1], x, y - 1, z - 1), gr(P[BB + 1], x - 1, y - 1, z - 1), u), v), w);
}
let seed = 1; const rnd = () => (seed = seed * 16807 % 2147483647) / 2147483647;

/* ---------- geometry: {p,n,i} plain arrays ---------- */
function grid(nu, nv, f) { const g = { p: [], n: [], i: [] }; for (let v = 0; v <= nv; v++) for (let u = 0; u <= nu; u++) { const [p, n] = f(u / nu, v / nv); g.p.push(...p); g.n.push(...n); } for (let v = 0; v < nv; v++) for (let u = 0; u < nu; u++) { const a = v * (nu + 1) + u, b = a + nu + 1; g.i.push(a, b, a + 1, a + 1, b, b + 1); } return g; }
const ball = (r = 1, a = 24, b = 16) => grid(a, b, (u, v) => { const t = u * TAU, q = v * PI, n = [Math.sin(q) * Math.cos(t), Math.cos(q), Math.sin(q) * Math.sin(t)]; return [n.map(x => x * r), n]; });
const torus = (R, r, a = 32, b = 10) => grid(a, b, (u, v) => { const t = u * TAU, q = v * TAU, n = [Math.cos(q) * Math.cos(t), Math.sin(q), Math.cos(q) * Math.sin(t)]; return [[(R + r * Math.cos(q)) * Math.cos(t), r * Math.sin(q), (R + r * Math.cos(q)) * Math.sin(t)], n]; });
function lathe(pr, seg = 24) {             // profile [[r,y],...] spun round y; repeat a point for a hard edge
  const N = pr.map((p, i) => { let a = pr[Math.max(0, i - 1)], b = pr[Math.min(pr.length - 1, i + 1)]; if (i && a[0] === p[0] && a[1] === p[1]) a = p; if (b[0] === p[0] && b[1] === p[1]) b = p; const d = [b[0] - a[0], b[1] - a[1]], l = Math.hypot(...d) || 1; return [-d[1] / l, d[0] / l]; });
  const sg = pr[pr.length - 1][1] > pr[0][1] ? -1 : 1;
  return grid(seg, pr.length - 1, (u, v) => { const k = Math.round(v * (pr.length - 1)), t = u * TAU, c = Math.cos(t), s = Math.sin(t); return [[pr[k][0] * c, pr[k][1], pr[k][0] * s], [N[k][0] * c * sg, N[k][1] * sg, N[k][0] * s * sg]]; });
}
function tube(pts, r, seg = 8, sub_ = 6) {
  const c = [], cr = (a, b, d, e, t) => .5 * (2 * b + (d - a) * t + (2 * a - 5 * b + 4 * d - e) * t * t + (3 * b - a - 3 * d + e) * t * t * t);
  for (let i = 0; i < pts.length - 1; i++) for (let k = 0; k < sub_ + (i === pts.length - 2); k++) { const q = [pts[Math.max(0, i - 1)], pts[i], pts[i + 1], pts[Math.min(pts.length - 1, i + 2)]]; c.push([0, 1, 2].map(j => cr(q[0][j], q[1][j], q[2][j], q[3][j], k / sub_))); }
  let U = [0, 0, 1]; const F = c.map((p, i) => { const t = nrm(sub(c[Math.min(c.length - 1, i + 1)], c[Math.max(0, i - 1)])); let a = crs(t, U); if (Math.hypot(...a) < .01) a = crs(t, [1, 0, 0]); a = nrm(a); U = crs(a, t); return [a, U]; });
  return grid(seg, c.length - 1, (u, v) => { const k = Math.round(v * (c.length - 1)), a = u * TAU, n = [0, 1, 2].map(j => F[k][0][j] * Math.cos(a) + F[k][1][j] * Math.sin(a)), R = typeof r === 'function' ? r(v) : r; return [c[k].map((x, j) => x + n[j] * R), n]; });
}
function cube6(ax, f) { const g = { p: [], n: [], i: [] }; for (let d = 0; d < 3; d++) for (const s of [-1, 1]) { const A = ax[(d + 1) % 3], B = ax[(d + 2) % 3], b0 = g.p.length / 3; for (const b of B) for (const a of A) { const q = []; q[d] = s * ax[d][ax[d].length - 1]; q[(d + 1) % 3] = a; q[(d + 2) % 3] = b; const [p, n] = f(q); g.p.push(...p); g.n.push(...n); } for (let j = 0; j < B.length - 1; j++) for (let i = 0; i < A.length - 1; i++) { const k = b0 + j * A.length + i; g.i.push(k, k + 1, k + A.length, k + 1, k + A.length + 1, k + A.length); } } return g; }
function rbox(x, y, z, r, k = 3) {         // rounded box, half sizes
  const h = [x, y, z], ax = h.map(e => { const o = []; for (let i = k; i >= 0; i--) o.push(-(e - r) - r * Math.tan(i / k * PI / 4)); for (let i = 0; i <= k; i++) o.push(e - r + r * Math.tan(i / k * PI / 4)); return o; });
  return cube6(ax, q => { const c = q.map((v, i) => cl(v, -(h[i] - r), h[i] - r)), n = nrm(sub(q, c)); return [c.map((v, i) => v + n[i] * r), n]; });
}
function blob(R, k = 8) {                  // star-shaped lump from a radius function of direction
  const a = []; for (let i = -k; i <= k; i++) a.push(Math.tan(i / k * PI / 4)); const at = d => { const n = nrm(d), r = R(n); return n.map(v => v * r); };
  return cube6([a, a, a], q => { const n = nrm(q), t = nrm(crs(n, Math.abs(n[1]) < .9 ? [0, 1, 0] : [1, 0, 0])), b = crs(n, t), e = .03, p = at(n), pa = at(n.map((v, i) => v + t[i] * e)), pb = at(n.map((v, i) => v + b[i] * e)); let N = nrm(crs(sub(pa, p), sub(pb, p))); if (dot(N, n) < 0) N = N.map(v => -v); return [p, N]; });
}
function nets(f, lo, hi, h) {              // surface nets: turns a distance function into a smooth mesh
  const D = lo.map((l, i) => Math.ceil((hi[i] - l) / h) + 1), [X, Y, Z] = D, V = new Float32Array(X * Y * Z), id = (i, j, k) => i + X * (j + Y * k), at = (i, j, k) => [lo[0] + i * h, lo[1] + j * h, lo[2] + k * h];
  for (let k = 0; k < Z; k++) for (let j = 0; j < Y; j++) for (let i = 0; i < X; i++) V[id(i, j, k)] = f(...at(i, j, k));
  const vi = new Int32Array(X * Y * Z).fill(-1), g = { p: [], n: [], i: [] };
  for (let k = 0; k < Z - 1; k++) for (let j = 0; j < Y - 1; j++) for (let i = 0; i < X - 1; i++) {
    const c = []; let m = 0; for (let b = 0; b < 8; b++) { c[b] = V[id(i + (b & 1), j + (b >> 1 & 1), k + (b >> 2))]; if (c[b] < 0) m |= 1 << b; } if (!m || m === 255) continue;
    let q = [0, 0, 0], n = 0; for (let a = 0; a < 8; a++) for (const d of [1, 2, 4]) { const b = a | d; if (a & d || (c[a] < 0) === (c[b] < 0)) continue; const t = c[a] / (c[a] - c[b]); q[0] += (a & 1) + (d === 1 ? t : 0); q[1] += (a >> 1 & 1) + (d === 2 ? t : 0); q[2] += (a >> 2) + (d === 4 ? t : 0); n++; }
    const p = at(i + q[0] / n, j + q[1] / n, k + q[2] / n), e = h * .6; vi[id(i, j, k)] = g.p.length / 3; g.p.push(...p);
    g.n.push(...nrm([f(p[0] + e, p[1], p[2]) - f(p[0] - e, p[1], p[2]), f(p[0], p[1] + e, p[2]) - f(p[0], p[1] - e, p[2]), f(p[0], p[1], p[2] + e) - f(p[0], p[1], p[2] - e)]));
  }
  const Q = (a, b, c, d) => { if (a < 0 || b < 0 || c < 0 || d < 0) return; g.i.push(a, b, c, a, c, d); };
  for (let k = 1; k < Z - 1; k++) for (let j = 1; j < Y - 1; j++) for (let i = 1; i < X - 1; i++) { const s = V[id(i, j, k)] < 0; if (s !== V[id(i + 1, j, k)] < 0) Q(vi[id(i, j - 1, k - 1)], vi[id(i, j, k - 1)], vi[id(i, j, k)], vi[id(i, j - 1, k)]); if (s !== V[id(i, j + 1, k)] < 0) Q(vi[id(i - 1, j, k - 1)], vi[id(i, j, k - 1)], vi[id(i, j, k)], vi[id(i - 1, j, k)]); if (s !== V[id(i, j, k + 1)] < 0) Q(vi[id(i - 1, j - 1, k)], vi[id(i, j - 1, k)], vi[id(i, j, k)], vi[id(i - 1, j, k)]); }
  return g;
}
const sph = (x, y, z, a, b, c, r) => Math.hypot(x - a, y - b, z - c) - r;
const ellp = (x, y, z, a, b, c, p, q, r) => { x -= a; y -= b; z -= c; const k0 = Math.hypot(x / p, y / q, z / r), k1 = Math.hypot(x / p / p, y / q / q, z / r / r); return k1 < 1e-6 ? -Math.min(p, q, r) : k0 * (k0 - 1) / k1; };
const smin = (a, b, k) => { const h = Math.max(k - Math.abs(a - b), 0) / k; return Math.min(a, b) - h * h * k * .25; };
const cone = (x, y, z, a, b, r1, r2) => { const d = sub(b, a), t = cl(dot([x - a[0], y - a[1], z - a[2]], d) / dot(d, d)); return Math.hypot(x - a[0] - d[0] * t, y - a[1] - d[1] * t, z - a[2] - d[2] * t) - mix(r1, r2, t); };

/* ---------- mesh builder: position, normal, colour, (rough, metal, glow, kind) ----------
   kinds: 0 plain 1 fabric 2 terrain 3 enamel/metal 4 leaf 5 mirror 6 eye 7 ice/candy 8 fur 9 lava */
let gl;
class Mesh {
  constructor() { this.v = []; this.b = []; this.i = []; }
  add(g, mt, m = I, cf) {
    const o = this.v.length / 6, c0 = typeof mt.c === 'string' ? hex(mt.c) : mt.c; m = M(m);
    for (let k = 0; k < g.p.length; k += 3) {
      const p = [g.p[k], g.p[k + 1], g.p[k + 2]], n = [g.n[k], g.n[k + 1], g.n[k + 2]], q = xf(m, p), N = nrm([0, 1, 2].map(i => m[i] * n[0] + m[i + 4] * n[1] + m[i + 8] * n[2]));
      this.v.push(...q, ...N); let c = c0, e = mt; if (cf) { const r = cf(p, n, q, N); c = r.c || r; if (r.c) e = { ...mt, ...r }; }
      this.b.push(...c.map(x => cl(x) * 255), (e.ao ?? 1) * 255, cl(e.r ?? .6) * 255, (e.m || 0) * 255, (e.e || 0) * 255, (e.k || 0) * 25);
    }
    for (const x of g.i) this.i.push(x + o); return this;
  }
  shade(f) { for (let i = 0; i < this.v.length / 6; i++) { const o = i * 6, v = this.v; this.b[i * 8 + 3] *= cl(f(v[o], v[o + 1], v[o + 2], v[o + 4])); } return this; }
  done() {
    const d = new Float32Array(this.v.length / 6 * 8), u = new Uint8Array(d.buffer); for (let i = 0; i < this.v.length / 6; i++) { for (let j = 0; j < 6; j++) d[i * 8 + j] = this.v[i * 6 + j]; for (let j = 0; j < 8; j++) u[i * 32 + 24 + j] = this.b[i * 8 + j]; }
    const a = gl.createVertexArray(); gl.bindVertexArray(a); gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ARRAY_BUFFER, d, gl.STATIC_DRAW);
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, new Uint32Array(this.i), gl.STATIC_DRAW);
    for (const [l, n, t, z, o] of [[0, 3, gl.FLOAT, false, 0], [1, 3, gl.FLOAT, false, 12], [2, 4, gl.UNSIGNED_BYTE, true, 24], [3, 4, gl.UNSIGNED_BYTE, true, 28]]) { gl.enableVertexAttribArray(l); gl.vertexAttribPointer(l, n, t, z, 32, o); }
    gl.bindVertexArray(null); const n = this.i.length; this.v = this.b = this.i = null; return { a, n };
  }
}

/* ---------- shaders ---------- */
const COMMON = `
uniform vec3 uSunD,uSunC,uZen,uHor,uGnd,uGlowD,uGlowC,uEye;uniform float uFog,uT,uExp;uniform sampler2D uTex;
vec3 env(vec3 d,float r){vec3 c=mix(uHor,uZen,pow(clamp(d.y,0.,1.),.6));float w=mix(.04,.7,r);c=mix(uGnd,c,smoothstep(-w,w,d.y));
 c+=uGlowC*pow(max(dot(d,uGlowD),0.),mix(50.,3.,sqrt(r)))*mix(1.2,.22,r);return c;}
vec3 aces(vec3 x){x*=uExp;return pow(clamp(x*(2.51*x+.03)/(x*(2.43*x+.59)+.14),0.,1.),vec3(1./2.2));}
`;
const VS = `
layout(location=0) in vec3 aP;layout(location=1) in vec3 aN;layout(location=2) in vec4 aC;layout(location=3) in vec4 aM;
uniform mat4 uM,uVP,uSM;uniform float uShells;out vec3 vO,vW,vN,vON;out vec4 vC,vM,vS;out float vH;
void main(){vec3 p=aP;vO=aP;vON=aN;vC=vec4(pow(aC.rgb,vec3(2.2)),aC.a);vM=aM;vH=0.;
#ifdef FUR
 vH=float(gl_InstanceID+1)/uShells;p+=(aN+vec3(-.75,-.35,0)*vH)*vH*aM.x*.072;
#endif
 vec4 w=uM*vec4(p,1);vW=w.xyz;vN=mat3(uM)*aN;vS=uSM*w;gl_Position=uVP*w;}`;
const FS = COMMON + `
in vec3 vO,vW,vN,vON;in vec4 vC,vM,vS;in float vH;out vec4 o;
uniform highp sampler2DShadow uSh;uniform vec4 uOpt;uniform vec3 uCat,uTint;uniform float uBeat;uniform mat4 uVw;uniform vec3 uSuit;uniform vec4 uTintG;uniform vec3 uLavaC;
float shadow(vec3 N){vec3 s=vS.xyz*.5+.5;if(s.x<.01||s.x>.99||s.y<.01||s.y>.99)return 1.;s.z-=.0016+.002*(1.-max(dot(N,uSunD),0.));float a=0.;
 for(int i=-1;i<2;i++)for(int j=-1;j<2;j++)a+=texture(uSh,vec3(s.xy+vec2(i,j)*.0009,s.z));
 vec2 e=smoothstep(vec2(.5),vec2(.4),abs(s.xy-.5));return mix(1.,a/9.,e.x*e.y);}
vec4 tri(vec3 p,vec3 w,out vec3 g){vec4 a=texture(uTex,p.zy),b=texture(uTex,p.xz),c=texture(uTex,p.xy);vec2 x=a.rg-.5,y=b.rg-.5,z=c.rg-.5;
 g=vec3(0,x.y,x.x)*w.x+vec3(y.x,0,y.y)*w.y+vec3(z.x,z.y,0)*w.z;return a*w.x+b*w.y+c*w.z;}
void main(){
 vec3 N=normalize(vN),Vv=uEye-vW;float dist=length(Vv);vec3 V=Vv/dist;vec3 alb=vC.rgb*uTint;float rough=max(vM.x,.04),metal=vM.y,ao=vC.a,sss=0.;int k=int(vM.w*10.2+.5);vec3 emi=k==2?vec3(0):alb*vM.z*6.;
#ifdef FUR
 vec3 q=vO*175.;vec3 cell=floor(q);vec3 rr0=fract(sin(vec3(dot(cell,vec3(127.1,311.7,74.7)),dot(cell,vec3(269.5,183.3,246.1)),dot(cell,vec3(113.5,271.9,124.6))))*43758.5453);vec4 rn=rr0.xyzx;float clump=texture(uTex,vO.xy*3.1+vO.z*2.3).b;float hl=(.35+.65*rn.b)*(.7+.6*clump);vec3 f=fract(q)-.5-(rr0-.5)*.5;
 if(vH>hl||length(f)>.74*(1.05-.9*vH/hl))discard;
 alb*=mix(.70,1.24,vH)*(.84+.32*rn.a);rough=.75;metal=0.;emi=vec3(0);sss=.5;ao=mix(.72,1.,vH);k=8;
#endif
 if(k==8&&vH==0.){alb*=.68;rough=.9;metal=0.;emi=vec3(0);}
 if(k==1||k==10){float wh=smoothstep(.30,.55,min(alb.r,min(alb.g,alb.b)));alb=mix(alb,alb*uSuit,wh);}
 if(k==1){vec3 g,w=pow(abs(normalize(vON)),vec3(4));w/=w.x+w.y+w.z;vec4 a=tri(vO*1.3,w,g);vec3 g2;tri(vO*9.,w,g2);vec3 d=g*.42+g2*.42;N=normalize(N-(d-N*dot(d,N)));alb*=.93+.12*a.b;rough=clamp(rough+(a.a-.5)*.2,.2,1.);}
 if(k==10){vec3 B=normalize(vON),w=pow(abs(B),vec3(4));w/=w.x+w.y+w.z;vec3 g1,g2;vec4 a=tri(vO*1.1,w,g1);tri(vO*11.,w,g2);vec3 d=g1*.34+g2*.34;float side=smoothstep(.09,.13,abs(vO.z));
  float q1=vO.x-.19,q2=vO.x+.235,q3=mix(1.,vO.y-.075,side),q4=mix(1.,vO.y+.10,side);vec4 q=abs(vec4(q1,q2,q3,q4));float m=min(min(q.x,q.y),min(q.z,q.w));
  d+=vec3(-sign(q1)*smoothstep(.035,.0,q.x)-sign(q2)*smoothstep(.035,.0,q.y),-sign(q3)*smoothstep(.03,.0,q.z)*side-sign(q4)*smoothstep(.03,.0,q.w)*side,0)*.55;
  float run=(q.x<q.z&&q.x<q.w)||(q.y<q.z&&q.y<q.w)?atan(vO.y,vO.z)*.24:vO.x;float st=smoothstep(.0022,.0012,abs(m-.0115))*step(.38,fract(run*52.));
  float bx=abs(vO.x+.02),dark=smoothstep(.049,.047,bx),trim=smoothstep(.074,.072,bx)*(1.-dark);float web=.75+.25*sin(vO.x*900.);
  alb*=(.94+.1*a.b)*mix(.42,1.,smoothstep(.0008,.0042,m))*(1.-.38*st);alb=mix(alb,vec3(.66,.115,.012),trim);alb=mix(alb,vec3(.022,.024,.03)*web,dark);d*=1.-dark*.8;
  N=normalize(N-(d-N*dot(d,N)));rough=mix(rough,.5,dark+trim);}
 if(k==3){float n=texture(uTex,vO.xy*1.7+vO.z).b;rough=clamp(rough*(.6+.9*n),.05,1.);}
 if(k==2){vec3 B=normalize(vON),w=pow(abs(B),vec3(4));w/=w.x+w.y+w.z;vec3 g1,g2,g3;vec4 a=tri(vO*.05,w,g1),b=tri(vO*.25,w,g2);vec4 c=tri(vO,w,g3);float fade=exp(-dist*.035);
  float steep=smoothstep(.85,.55,B.y);vec3 d=g1*.9+g2*(1.1+steep)+g3*uOpt.w*fade;N=normalize(N-(d-N*dot(d,N)));
  float h=a.b*.5+b.b*.35+c.b*.15;alb*=mix(.62,1.38,h);ao*=mix(.72,1.,smoothstep(.25,.6,b.b));
  if(uOpt.x>0.){float y=vO.y+(a.b-.5)*2.5+(b.b-.5)*.5;float s=sin(y*5.)*.5+.5;s=s*.6+.4*fract(sin(floor(y*3.2)*91.7)*437.);alb*=mix(1.,mix(.58,1.25,s),steep*uOpt.x);}
  if(uOpt.y>0.){vec2 cc=floor(vO.xz*46.);float r=fract(sin(dot(cc,vec2(12.9,78.2)))*43758.5);float gl=step(.985,r)*pow(max(0.,sin(r*900.+dot(V,vec3(40,30,50)))),8.);emi+=vec3(1.4)*gl*fade*uOpt.y;}
  if(uOpt.z>0.&&vM.z>.01){float cr=abs(a.b-.5)*2.4+abs(b.b-.52)*1.1+(1.-c.b)*.10;float w0=mix(.10,.28,smoothstep(.93,.99,B.y)*smoothstep(3.5,.5,vO.y));float l=smoothstep(w0,w0*.25,cr)*vM.z;float ht=smoothstep(w0*3.2,0.,cr)*vM.z;float fl=.8+.2*sin(uT*1.1+vO.x*.7+b.b*9.);emi+=(uLavaC*l*l*(1.6+2.4*smoothstep(.35,.7,c.b))+vec3(.5,.06,.01)*ht*ht*.7)*fl;alb*=1.-.6*ht;rough=mix(rough,.35,l);}
 }
 if(k==4){sss=.9;rough=.55;}
 if(k==7){float n=texture(uTex,vO.xy*.6+vO.z*.3).b;alb*=.75+.5*n;sss=.8;rough=clamp(rough+(n-.5)*.25,.04,1.);}
 if(k==6){vec3 e=normalize(vO);float r=length(e.yz);float an=atan(e.y,e.z);float ir=texture(uTex,vec2(an*.95,r*.35)).b*.7+texture(uTex,vec2(an*2.5,.3)).a*.5;vec3 c=mix(vec3(.55,.62,.10),vec3(.95,.42,.03),smoothstep(.62,.12,r))*(.35+1.1*ir);
  c*=smoothstep(.88,.66,r)*(1.-.45*smoothstep(-.1,.6,e.y));c=mix(vec3(.02),c,smoothstep(.82,.76,r));float pu=length(vec2(e.z/.27,e.y/.56));c*=smoothstep(.92,1.06,pu);alb=c;emi=c*.55;rough=.05;
  vec3 R=reflect(-V,N);emi+=vec3(5)*smoothstep(.968,.98,dot(R,normalize(vec3(.35,.72,.75))))+vec3(1.2)*smoothstep(.985,.992,dot(R,normalize(vec3(.75,-.1,.65))));}
 alb*=mix(.72,1.,vC.a);float sh=shadow(N);float nl=dot(N,uSunD);float dif=max(nl,0.);
#ifndef FUR
 if(k==2||k==4){vec3 c=uCat-vW;float d2=dot(c,c);ao*=1.-.55*clamp(dot(N,c)/sqrt(d2)*.55/d2,0.,1.);}
#endif
 vec3 F0=mix(vec3(.045),alb,metal);vec3 H=normalize(V+uSunD);float nv=max(dot(N,V),.001),nh=max(dot(N,H),0.),a2=rough*rough;a2*=a2;float D=a2/(3.14159*pow(nh*nh*(a2-1.)+1.,2.));
 vec3 Fh=F0+(1.-F0)*pow(1.-max(dot(H,V),0.),5.);vec3 spec=Fh*min(D,60.)/(4.*mix(max(dif,.05)*nv,1.,rough*.5)+.15);
 float wrap=mix(dif,max(0.,(nl+sss)/(1.+sss)),step(.01,sss));
 vec3 c=alb*(1.-metal)*(uSunC*wrap*mix(sh,1.,sss*.25)+env(N,1.)*ao*.95);
 if(sss>0.)c+=alb*uSunC*.22*sss*pow(max(dot(-V,uSunD)*.5+.5,0.),2.);
 c+=spec*uSunC*dif*sh;
 vec3 R=reflect(-V,N);vec4 rr=rough*vec4(-1,-.0275,-.572,.022)+vec4(1,.0425,1.04,-.04);float a4=min(rr.x*rr.x,exp2(-9.28*nv))*rr.x+rr.y;vec2 ab=vec2(-1.04,1.04)*a4+rr.zw;
 c+=env(R,rough)*(F0*ab.x+ab.y)*mix(ao,1.,.3);
 c+=uGlowC*(k==8?.5:.28)*pow(1.-nv,3.)*max(dot(N,uGlowD)*.6+.4,0.)*(1.-.6*metal);
 if(k==5){vec3 q=floor(R*3.5+.5);float s=fract(sin(dot(q,vec3(12.9,78.2,37.7)))*43758.5);emi=mix(uGlowC,vec3(1.3),.6)*pow(s,5.)*4.*(.7+.3*uBeat);c*=.8;}
 c+=emi;
#ifdef GLASS
 float fr=pow(1.-nv,3.5);vec3 g=env(R,.08)*(.05+fr*.9)+spec*uSunC*.5;vec3 vn=normalize(mat3(uVw)*N);float an=atan(vn.y,vn.x),rd=length(vn.xy);float arc=smoothstep(.70,.735,rd)*smoothstep(.86,.825,rd);float h1=smoothstep(.62,.50,abs(an-2.25)),h2=smoothstep(.17,.11,abs(an-1.32)),h3=smoothstep(.30,.2,abs(an+.62))*.45;g+=vec3(1.2,1.25,1.35)*arc*(h1*.55+h2*.4+h3*.5);g+=uSunC*.10*smoothstep(.16,.05,abs(nv-.2))*smoothstep(-.1,.7,N.y);g=mix(g,g*uTintG.rgb*1.5+uTintG.rgb*.06,uTintG.a);o=vec4(aces(g),clamp(.03+fr*.4+uTintG.a*.10,0.,1.));return;
#endif
 float fg=1.-exp(-pow(dist*uFog,1.6));vec3 fd=normalize(vec3(-V.x,max(-V.y,0.)*.6+.02,-V.z));c=mix(c,env(fd,.35),fg);
 o=vec4(aces(c),clamp((max(c.r,max(c.g,c.b))-1.25)*.45,0.,1.)*(1.-fg*.6));}`;
const SKYV = `out vec3 vD;uniform mat4 uIV;void main(){vec2 p=vec2(gl_VertexID&1,gl_VertexID>>1)*4.-1.;gl_Position=vec4(p,.99999,1);vec4 a=uIV*vec4(p,1,1);vD=a.xyz/a.w;}`;
const SKYF = COMMON + `in vec3 vD;out vec4 o;uniform vec3 uPl,uPlC,uPlC2,uRidge;uniform float uStar,uCloud,uPlR,uSpace;
void main(){vec3 d=normalize(vD-uEye);vec3 c=env(d,.0);c+=uGlowC*pow(max(dot(d,uGlowD),0.),7.)*.35;
 vec2 sp=d.xy/(abs(d.z)+.35)*34.;vec2 ce=floor(sp);float r=fract(sin(dot(ce,vec2(127.1,311.7)))*43758.5);vec2 of=fract(vec2(r*17.,r*91.))*.7+.15;
 c+=vec3(1.1)*smoothstep(.09*r+.03,.0,length(fract(sp)-of))*step(.72,r)*uStar*mix(smoothstep(.02,.45,d.y),1.,uSpace);
 if(uSpace>.01){for(int i=0;i<2;i++){vec2 s2=d.xy/(abs(d.z)+.35)*(58.+float(i)*47.);vec2 c2=floor(s2);float r2=fract(sin(dot(c2,vec2(269.5,183.3)+float(i)*31.))*43758.5);c+=mix(vec3(.7,.82,1.),vec3(1.,.86,.7),fract(r2*57.))*smoothstep(.10*r2,.0,length(fract(s2)-.25-.5*vec2(fract(r2*13.),fract(r2*71.))))*step(.66,r2)*(.55+.45*sin(uT*2.+r2*90.))*uSpace;}
  float nb=texture(uTex,d.xy*.35+.1).b*texture(uTex,d.xy*.9).b;c+=mix(vec3(.10,.03,.16),vec3(.02,.07,.13),d.x+.5)*smoothstep(.18,.55,nb)*.8*uSpace;}
 vec3 X=normalize(cross(vec3(0,1,0),uPl)),Y=cross(uPl,X);vec2 q=vec2(dot(d,X),dot(d,Y))/uPlR;q.x=-q.x;float fr=dot(d,uPl);
 if(fr>0.){float ca=.93,sa=-.37;vec2 e=vec2(q.x*ca-q.y*sa,q.x*sa+q.y*ca);float rr=length(vec2(e.x,e.y/.24));float L=length(q);vec3 ls=normalize(vec3(-.65,.55,.45));
  float band=texture(uTex,vec2(rr*.55,.37)).b;float ring=smoothstep(1.32,1.38,rr)*smoothstep(2.2,2.12,rr)*(.25+.9*smoothstep(.35,.65,band))*(1.-.8*smoothstep(.03,.0,abs(rr-1.86)));
  float shd=1.-.85*smoothstep(1.02,.9,length(q-dot(q,ls.xy)*ls.xy*step(dot(q,ls.xy),0.)))*step(dot(q,ls.xy),0.);
  float front=step(e.y,0.);float pl=smoothstep(1.,.985,L);
  vec3 n=vec3(q,sqrt(max(0.,1.-L*L)));vec3 m=vec3(n.x*ca-n.y*sa,n.x*sa+n.y*ca,n.z);float w=texture(uTex,vec2(atan(m.x,m.z)*.16+uT*.002,m.y*.35)).b-.5;float b=texture(uTex,vec2(.13,m.y*.42+w*.1)).b;float b2=texture(uTex,vec2(atan(m.x,m.z)*.3,m.y*1.4+w*.2)).b;
  vec3 pc=mix(uPlC,uPlC2,smoothstep(.3,.7,b*.75+b2*.25));float li=smoothstep(-.12,.9,dot(n,ls));pc=pc*(li*1.5+.03);pc+=uHor*pow(1.-n.z,3.)*(.25+li)*.6;pc*=1.-.5*smoothstep(.0,.12,.12-abs(m.y-.16))*li;
  float haze=mix(.62,.16,smoothstep(.0,.55,d.y));vec3 rc=mix(uPlC2,vec3(1),.35)*1.1*shd;
  c=mix(c,mix(rc,c,haze),ring*.75*(1.-front));c=mix(c,mix(pc,c,haze),pl);c=mix(c,mix(rc,c,haze),ring*.75*front);}
 vec2 cu=d.xz/(d.y+.12);float cw=texture(uTex,cu*.05+uT*.0006).b*.6+texture(uTex,cu*vec2(.11,.19)+uT*.001).b*.4;c=mix(c,uHor*1.15+uGlowC*.12,smoothstep(.5,.78,cw)*uCloud*smoothstep(.0,.14,d.y));
 float az=atan(d.x,-d.z);for(int i=0;i<2;i++){float f=float(i);float h=(texture(uTex,vec2(az*(.32+f*.2)+f*.4,.2+f*.3)).b*.16+texture(uTex,vec2(az*1.5,.7)).b*.03)*uRidge.x-.03-f*.035;float m=smoothstep(.004,-.002,d.y-h);c=mix(c,mix(env(vec3(d.x,.03,d.z),.35),uZen*.35+uGnd*.3,.16+f*.14),m*(1.-uSpace));}
 o=vec4(aces(c),clamp((max(c.r,max(c.g,c.b))-1.4)*.35,0.,.6));}`;
const FXV = `layout(location=0) in vec3 aP;layout(location=1) in vec4 aC;layout(location=2) in float aS;uniform mat4 uVP;uniform float uPx;out vec4 vC;void main(){gl_Position=uVP*vec4(aP,1);gl_PointSize=min(160.,aS*uPx/gl_Position.w);vC=aC;}`;
const FXF = `in vec4 vC;out vec4 o;uniform float uPt;void main(){float a=1.;if(uPt>.5){float r=length(gl_PointCoord-.5)*2.;a=max(0.,1.-r);a=a*a*(3.-2.*a);}o=vec4(vC.rgb*a,vC.a*a);}`;
const PADV = `uniform mat4 uVP;uniform vec4 uPos;uniform float uLen;out vec2 vU;void main(){vU=vec2(gl_VertexID&1,gl_VertexID>>1)*2.-1.;vU.x*=1.+uLen;gl_Position=uVP*vec4(uPos.x+vU.x*uPos.w,uPos.y,uPos.z+vU.y*uPos.w*.8,1);}`;
const PADF = `in vec2 vU;out vec4 o;uniform vec4 uCol;uniform float uDir,uRing,uLen,uFill;void main(){float r=length(vec2(max(abs(vU.x)-uLen,0.),vU.y));float aa=fwidth(r)*1.2;float e=smoothstep(.97+aa,.97,r)*smoothstep(.86-aa,.86,r);if(uRing>.5){e*=uCol.a;o=vec4(uCol.rgb*e,e);return;}
 float f=smoothstep(.97,.9,r)*mix(.5,.78,r);vec2 p=vU;if(uLen>0.){p.x=mod(vU.x+uLen+1.,1.9)-.95;}p.y*=uDir;float c=0.;for(int i=0;i<2;i++){float y=p.y+abs(p.x)*.8-.12+float(i)*.34;c=max(c,smoothstep(.09,.05,abs(y))*step(abs(p.x),.42));}
 float a=clamp(e+f+c,0.,1.)*uCol.a;vec3 k=mix(uCol.rgb,vec3(1),max(c*.85,e*.35));if(uLen>0.&&vU.x+uLen+1.<uFill*(2.*uLen+2.))k=mix(k,vec3(1.,1.,1.),.65);o=vec4(k*a,a);}`;
const QV = `out vec2 vU;void main(){vU=vec2(gl_VertexID&1,gl_VertexID>>1)*2.;gl_Position=vec4(vU*2.-1.,0,1);}`;
const BRF = `in vec2 vU;out vec4 o;uniform sampler2D uA;uniform vec2 uD;void main(){vec4 s=vec4(0);for(int i=0;i<4;i++){vec4 c=texture(uA,vU+(vec2(i&1,i>>1)-.5)*uD);s+=vec4(c.rgb*c.a,1);}o=vec4(s.rgb/4.,1);}`;
const BLF = `in vec2 vU;out vec4 o;uniform sampler2D uA;uniform vec2 uD;void main(){vec3 c=texture(uA,vU).rgb*.227;c+=(texture(uA,vU+uD*1.385).rgb+texture(uA,vU-uD*1.385).rgb)*.316;c+=(texture(uA,vU+uD*3.23).rgb+texture(uA,vU-uD*3.23).rgb)*.0703;o=vec4(c,1);}`;
const CPF = `in vec2 vU;out vec4 o;uniform sampler2D uA,uB,uC;uniform vec3 uFade;uniform float uWarp,uHurt,uT;void main(){vec2 d=vU-.5;vec3 c;if(uWarp>.01){c=vec3(0);for(int i=0;i<8;i++)c+=texture(uA,vU-d*uWarp*.35*float(i)/8.).rgb;c/=8.;}else c=texture(uA,vU).rgb;
 vec3 b=texture(uB,vU).rgb*.9+texture(uC,vU).rgb*.8;c=1.-(1.-c)*(1.-min(b,1.)*.8);float v=dot(d,d);c*=1.-v*.5;c=mix(vec3(dot(c,vec3(.3,.59,.11))),c,.9);c=mix(c,c*c*(3.-2.*c),.3);c=mix(c,c*vec3(1.1,.45,.4),uHurt*smoothstep(.03,.45,v));c=mix(c,uFade,uWarp*uWarp);
 c+=(fract(sin(dot(gl_FragCoord.xy+uT,vec2(12.9898,78.233)))*43758.5)-.5)*.018;o=vec4(c,1);}`;
function prog(v, f, def = '') {
  const p = gl.createProgram(); for (const [t, s] of [[gl.VERTEX_SHADER, v], [gl.FRAGMENT_SHADER, f]]) { const h = gl.createShader(t); gl.shaderSource(h, '#version 300 es\nprecision highp float;precision highp int;\n' + def + s); gl.compileShader(h); if (!gl.getShaderParameter(h, gl.COMPILE_STATUS) && !gl.isContextLost()) throw Error(gl.getShaderInfoLog(h)); gl.attachShader(p, h); }
  gl.linkProgram(p); if (!gl.getProgramParameter(p, gl.LINK_STATUS) && !gl.isContextLost()) throw Error(gl.getProgramInfoLog(p));
  const u = {}; for (let i = 0, n = gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS); i < n; i++) { const a = gl.getActiveUniform(p, i); u[a.name] = [gl.getUniformLocation(p, a.name), a.type]; }
  return { p, u };
}
let cur; const use = q => { cur = q; gl.useProgram(q.p); };
function U(o) { for (const k in o) { const e = cur.u[k]; if (!e) continue; const v = o[k]; switch (e[1]) { case gl.FLOAT: gl.uniform1f(e[0], v); break; case gl.FLOAT_VEC2: gl.uniform2fv(e[0], v); break; case gl.FLOAT_VEC3: gl.uniform3fv(e[0], v); break; case gl.FLOAT_VEC4: gl.uniform4fv(e[0], v); break; case gl.FLOAT_MAT4: gl.uniformMatrix4fv(e[0], false, v); break; default: gl.uniform1i(e[0], v); } } }

/* ---------- planets ---------- */
const L = 80;                              // length of one repeating stretch of ground
const pn = (x, z, f, o = 0) => n3(x * f, o + 3.3, z * f + o * 7.7, Math.round(L * f));
const fb = (x, z, f, o, oct = 4) => { let a = 0, m = .5; for (let i = 0; i < oct; i++) { a += pn(x, z, f, o + i) * m; f *= 2; m *= .5; } return a; };
const ridge = (x, z, f, o, oct = 4) => { let a = 0, m = .5, w = 1; for (let i = 0; i < oct; i++) { let n = 1 - Math.abs(pn(x, z, f, o + i)) * 1.9; n = Math.max(0, n) ** 2 * w; w = cl(n * 1.6); a += n * m; f *= 2; m *= .5; } return a; };
const away = (z, a, b) => ss(a, b, -z);
const PL = [
  { zen: '#9c5b45', hor: '#e6b795', gnd: '#7d4b38', sun: [3.1, 2.6, 2.15], glow: [1.2, .72, .42], star: 0, cloud: .35, fog: .0125, pc: '#e9c9a0', pc2: '#a8623f', opt: [1, 0, 0, 1], ridge: 1.3,
    h: (x, z) => { const n = fb(x, z, .05, 1, 3) + .14 * fb(x, z, .2, 5, 3), m = away(z, 11, 17); return m * (ss(.02, .06, n) * 4.2 + ss(.13, .165, n) * 3.6 + ss(.24, .27, n) * 2.6) * (1 + away(z, 25, 60) * .9) + away(z, 2.4, 9) * (fb(x, z, .1, 9) * 1.5 + .35); },
    col: (p, n) => mixc(mixc(hex('#b98565'), hex('#a0654a'), cl(pn(p[0], p[2], .2, 4) + .5)), hex('#96503a'), ss(.9, .6, n[1])) },
  { zen: '#3f78ad', hor: '#d9e7ee', gnd: '#a9c2d2', sun: [3.1, 2.85, 2.6], glow: [1.0, .72, .62], star: 0, cloud: .55, fog: .0125, pc: '#dfe9f0', pc2: '#7fa4c4', opt: [.35, 1, 0, .45], ridge: 1.9,
    h: (x, z) => { const m = away(z, 12, 44); return m * ridge(x, z, .05, 2, 5) * 14 + away(z, 2, 8) * (fb(x, z, .1, 8, 3) * 2 + .5); },
    col: (p, n) => mixc(hex('#eef4f8'), hex('#5d6b7d'), ss(.74, .55, n[1] + pn(p[0], p[2], .4, 2) * .15)) },
  { zen: '#6f9fa6', hor: '#e6e2cc', gnd: '#4c5a2c', sun: [3.1, 2.8, 2.25], glow: [1.0, .8, .45], star: 0, cloud: .6, fog: .0115, pc: '#f0d9b0', pc2: '#c98a5e', opt: [.3, 0, 0, .8], ridge: 1.3,
    h: (x, z) => away(z, 5, 22) * (fb(x, z, .05, 3, 4) * 15 + 2.5) + away(z, 2, 7) * (fb(x, z, .1, 6, 3) * 1.6 + .25),
    col: (p, n) => mixc(mixc(hex('#3f5528'), hex('#626b36'), cl(pn(p[0], p[2], .2, 7) + .5)), hex('#6b5d48'), ss(.84, .62, n[1])) },
  { zen: '#a65c9c', hor: '#ffcdd2', gnd: '#b2607f', sun: [3.1, 2.5, 2.35], glow: [1.0, .62, .55], star: 0, cloud: .7, fog: .0115, pc: '#fbe3c8', pc2: '#e58fa6', opt: [.25, .55, 0, .55], ridge: 1,
    h: (x, z) => away(z, 6, 24) * (Math.abs(fb(x, z, .05, 4, 2)) * 24 + 1) + away(z, 2, 8) * (fb(x, z, .1, 3, 2) * 1.6 + .3),
    col: (p, n) => mixc(mixc(hex('#d392a6'), hex('#b96a88'), cl(pn(p[0], p[2], .15, 2) + .5)), hex('#9d4a74'), ss(.86, .6, n[1])) },
  { zen: '#2b1a24', hor: '#9a4630', gnd: '#2a1210', sun: [2.3, 1.45, .95], glow: [1.5, .5, .16], star: .6, cloud: .8, fog: .0125, pc: '#d88a58', pc2: '#5b2a24', opt: [.3, 0, 1, 1], ridge: 1.7,
    h: (x, z) => { const c = Math.hypot(((x - 30 + L * 1.5) % L) - L / 2, z + 38); return away(z, 9, 26) * (ridge(x, z, .05, 6, 5) * 9 + Math.max(0, 15 - c * .8 - Math.max(0, 3.2 - c) * 2.6)) + away(z, 2, 7) * (fb(x, z, .2, 5, 3) * 1.1 + .15); },
    col: (p, n) => mixc(hex('#40383a'), hex('#2b2528'), ss(.9, .6, n[1])) }];

function ground(pl, k) {
  const nx = 200, zs = []; for (let z = 9; z > -72;) { zs.push(z); z -= z > 3 ? .7 : z > -6 ? .4 : .4 + (-z - 6) * .03; } const nz = zs.length, H = new Float32Array(nx * nz), dx = L / nx;
  for (let j = 0; j < nz; j++) for (let i = 0; i < nx; i++) { const x = i * dx, z = zs[j]; H[j * nx + i] = pl.h(x, z) + pn(x, z, .4, 12) * .09 * ss(.9, 2.2, Math.abs(z)) - ss(3, 9, z) * .7; }
  const g = { p: [], n: [], i: [] }, at = (i, j) => H[cl(j, 0, nz - 1) * nx + (i + nx) % nx];
  for (let j = 0; j < nz; j++) for (let i = 0; i <= nx; i++) { const ja = Math.max(0, j - 1), jb = Math.min(nz - 1, j + 1); g.p.push(i * dx, at(i, j), zs[j]); g.n.push(...nrm([(at(i - 1, j) - at(i + 1, j)) / (2 * dx), 1, (at(i, ja) - at(i, jb)) / (zs[jb] - zs[ja]) * -1 * -1])); }
  for (let j = 0; j < nz - 1; j++) for (let i = 0; i < nx; i++) { const a = j * (nx + 1) + i; g.i.push(a, a + 1, a + nx + 1, a + 1, a + nx + 2, a + nx + 1); }
  const track = mixc(pl.col([0, 0, 0], [0, 1, 0]), k === 1 ? [.75, .82, .9] : [.25, .2, .2], k === 1 ? .6 : .22);
  const me = new Mesh().add(g, { c: [1, 1, 1], r: k === 1 ? .55 : k === 3 ? .5 : .88, k: 2 }, I, (p, n) => { const w = ss(1.05, .55, Math.abs(p[2]) + pn(p[0], p[2], .6, 20) * .7); return { c: mixc(pl.col(p, n), track, w * .8), e: k === 4 ? ss(1.7, 2.6, Math.abs(p[2] + .2)) : 0 }; });
  scatter(me, pl, k); return me.done();
}
function rock(s) { const o = rnd() * 90; return blob(d => 1 + n3(d[0] * 1.3 + o, d[1] * 1.3, d[2] * 1.3) * .75 + n3(d[0] * 3 + o, d[1] * 3, d[2] * 3 + 9) * .3 + Math.abs(n3(d[0] * 6 + o, d[1] * 6, d[2] * 6)) * .16, s); }
function crystal(h, r) { const g = { p: [], n: [], i: [] }, N = 6, pt = (a, R, y) => [Math.cos(a) * R, y, Math.sin(a) * R]; for (let i = 0; i < N; i++) { const a = i / N * TAU, b = (i + 1) / N * TAU, q = (a + b) / 2, k = g.p.length / 3; g.p.push(...pt(a, r, -1.5), ...pt(b, r, -1.5), ...pt(b, r * .82, h * .72), ...pt(a, r * .82, h * .72)); for (let j = 0; j < 4; j++)g.n.push(...nrm([Math.cos(q), .12, Math.sin(q)])); g.i.push(k, k + 1, k + 2, k, k + 2, k + 3); g.p.push(...pt(a, r * .82, h * .72), ...pt(b, r * .82, h * .72), r * .15, h, 0); for (let j = 0; j < 3; j++)g.n.push(...nrm([Math.cos(q), .7, Math.sin(q)])); g.i.push(k + 4, k + 5, k + 6); } return g; }
function scatter(me, pl, k) {
  seed = 99 + k * 7; const spot = (a, b) => { const x = rnd() * (L - 6) + 3, z = -mix(a, b, rnd() ** 1.4); return [x, pl.h(x, z), z]; };
  const rc = ['#9a5433', '#76879a', '#6c6a58', '#b06a88', '#2e2628'][k], rm = { c: rc, r: k === 1 ? .6 : .85, k: 2 };
  const rocks = [rock(9), rock(9), rock(9), rock(10)];
  for (let i = 0; i < 46; i++) { const [x, y, z] = spot(2.3, 14), s = .1 + rnd() ** 3 * .8; me.add(rocks[i & 3], rm, M(T(x, y + s * .15, z), RY(rnd() * 6), S(s * (1 + rnd() * .5), s * .8, s)), k === 1 ? (p, n, q, N) => mixc(hex(rc), [.95, .97, 1], ss(.3, .7, N[1])) : k === 2 ? (p, n, q, N) => mixc(hex(rc), hex('#5f7a30'), ss(.3, .8, N[1])) : 0); }
  for (let i = 0; i < 34; i++) { const x = rnd() * 74 + 3, z = (rnd() < .5 ? -1 : 1) * (1.25 + rnd() * 1.1), s = .04 + rnd() * .09; me.add(rocks[i & 3], rm, M(T(x, s * .2, z), RY(rnd() * 6), S(s * 1.3, s, s))); }
  if (k === 0) for (let i = 0; i < 9; i++) { const [x, y, z] = spot(7, 22), h = 2.2 + rnd() * 3.6, r = .45 + rnd() * .5, o = rnd() * 50, pr = []; for (let j = 0; j <= 44; j++) { const t = j / 44; pr.push([r * (1.15 - t * .5 + .28 * n3(o, t * 7, 1) + .34 * ss(.80, .90, t)) * Math.sqrt(Math.max(.02, 1 - ss(.93, 1.0, t) ** 2)), t * h]); } pr.push([0, h]); pr.unshift([r * 1.3, -1.6]); const g = lathe(pr, 30); for (let v = 0; v < g.p.length; v += 3) { const a = Math.atan2(g.p[v + 2], g.p[v]), q = 1 + .22 * n3(Math.cos(a) * 1.4 + o, g.p[v + 1] * .7, Math.sin(a) * 1.4); g.p[v] *= q; g.p[v + 2] *= q; } me.add(g, { c: '#a9552f', r: .88, k: 2 }, T(x, y - .2, z)); }
  if (k === 1) for (let i = 0; i < 20; i++) { const [x, y, z] = spot(3.2, 20); for (let j = 0; j < 5; j++) { const h = (.7 + rnd() * 2.1) * (j ? .6 : 1) * (1 - z / 30); me.add(crystal(h, h * .13), { c: '#8fc6e0', r: .12, k: 7 }, M(T(x + (rnd() - .5) * .7, y, z + (rnd() - .5) * .5), RY(rnd() * 6), RZ((rnd() - .5) * (j ? 1.1 : .3)))); } }
  if (k === 2) {
    for (let i = 0; i < 17; i++) { const [x, y, z] = spot(4, 24), s = (.8 + rnd() * 1.6) * (1 - z / 40), a = (rnd() - .5) * .25; const cp = [[0, 1.0], [.2, .98], [.48, .86], [.74, .62], [.92, .32], [1.0, .05], [.99, -.03], [.93, -.05], [.93, -.05], [.6, .1], [.16, .16]], cq = []; cp.forEach((p, n) => { if (n) for (let u = 1; u <= (n < 6 ? 9 : 1); u++) cq.push(p.map((v, e) => mix(cp[n - 1][e], v, u / (n < 6 ? 9 : 1)))); else cq.push(p); }); const cap = lathe(cq, 96);
      const dots = [...Array(22)].map((_, n) => { const a = n * 2.4 + i, h = .95 - n * .042; return [Math.cos(a) * Math.sqrt(1 - h * h), h, Math.sin(a) * Math.sqrt(1 - h * h), .09 + rnd() * .10]; }), red = i % 3 ? '#8c2f1c' : '#a8702a'; me.add(tube([[0, -1.4, 0], [.02, -.2, 0], [.06, .5, 0], [.02, 1.2, .03], [0, 1.9, 0]], v => .3 - .14 * ss(.35, .75, v), 24), { c: '#dccfae', r: .7, k: 7 }, M(T(x, y, z), RZ(a), S(s))); me.add(cap, { c: red, r: .38, k: 7 }, M(T(x, y, z), RZ(a), S(s), T(0, 1.75, 0), S(1.15, .95, 1.15)), (p, n) => n[1] < -.2 && p[1] < .2 ? { c: mixc([.80, .71, .54], [.95, .89, .76], .5 + .5 * Math.sin(Math.atan2(p[2], p[0]) * 32)), ao: .55 + .4 * Math.hypot(p[0], p[2]) } : mixc(hex(red), [.93, .88, .74], (u => Math.max(...dots.map(d => ss(d[3] + .025, d[3] - .015, Math.hypot(u[0] - d[0], u[1] - d[1], u[2] - d[2])))))(nrm(p)))); }
    const g = { p: [], n: [], i: [] }, C = []; for (let i = 0; i < 15000; i++) { const f = rnd() < .28, x = rnd() * L, z = f ? .95 + rnd() * 3.6 : -.95 - rnd() ** 1.5 * 13, y = pl.h(x, z) - ss(3, 9, z) * .7, h = (.12 + rnd() * .3) * (.5 + ss(.9, 2.2, Math.abs(z)) * .8), a = rnd() * 6, w = .016 + .012 * rnd() + Math.max(0, -z) * .003, lx = (rnd() - .5) * h, lz = (rnd() - .5) * h, b = i * 3; g.p.push(x - Math.cos(a) * w, y - .02, z - Math.sin(a) * w, x + Math.cos(a) * w, y - .02, z + Math.sin(a) * w, x + lx, y + h, z + lz); for (let j = 0; j < 3; j++) { g.n.push(...nrm([lx * .8, 1, lz * .8 + .25])); } g.i.push(b, b + 1, b + 2); C.push(rnd()); }
    let q = 0; me.add(g, { c: '#6d8a34', r: .6, k: 4 }, I, () => { const t = q % 3 === 2, c = C[q / 3 | 0]; q++; return mixc(mixc(hex('#3a5226'), hex('#737f3a'), c), t ? [.86, .84, .46] : [.1, .16, .06], t ? .4 : .5); });
  }
  if (k === 3) for (let i = 0; i < 24; i++) { const [x, y, z] = spot(3.6, 22), s = (.6 + rnd() * .9) * (1 - z / 30), h = (1.2 + rnd() * 1.6) * s, c = ['#d8326a', '#f2a13c', '#e9e0d8', '#7d4fb0'][i & 3];
    if (i % 4 === 3) { me.add(blob(d => 1 + .05 * n3(d[0] * 3, d[1] * 3, d[2] * 3), 8), { c, r: .12, k: 7 }, M(T(x, y + s * .35, z), S(s * .9, s * .7, s * .9))); continue; }
    me.add(tube([[0, -1.6, 0], [0, h * .5, 0], [0, h, 0]], .05 * s, 14), { c: '#f4ece6', r: .3, k: 3 }, T(x, y, z));
    me.add(ball(1, 84, 44), { c, r: .1, k: 7 }, M(T(x, y + h + .5 * s, z), RY((rnd() - .5) * .8), RX(rnd() * .3), S(.62 * s, .62 * s, .2 * s)), p => { const a = Math.atan2(p[1], p[0]), r = Math.hypot(p[0], p[1]); return mixc(hex(c), [.98, .93, .9], ss(-.15, .15, Math.sin(a * 3 + r * 9))); }); }
  if (k === 4) for (let i = 0; i < 15; i++) { const [x, y, z] = spot(4.5, 20), n = 5 + rnd() * 6 | 0; for (let j = 0; j < n; j++) { const h = (.5 + rnd() * 2.6) * (1 - z / 30), r = .26 + rnd() * .1, a = j * 2.4, q = .34 * Math.sqrt(j), g = lathe([[r, -2.6], [r, h], [r, h], [r * .93, h + .05], [r * .93, h + .05], [0, h + .05]], 6); me.add(g, { c: '#352b2e', r: .6, k: 2 }, T(x + Math.cos(a) * q, y, z + Math.sin(a) * q)); } }
}

/* ---------- the cat ---------- */
const CAT = {};
function makeCat() {
  const WH = '#d6d4cf', OR = '#d9641f', DK = '#2b2d33', fab = { c: WH, r: .62, k: 1 }, al = { c: '#d5d8dd', r: .3, m: .8, k: 3 }, dark = { c: DK, r: .55, k: 1 };
  const body = (x, y, z) => { const a = Math.abs(z); let d = smin(ellp(x, y, z, .28, .02, 0, .33, .255, .235), ellp(x, y, z, -.02, 0, 0, .42, .225, .205), .12); d = smin(d, ellp(x, y, z, -.34, .03, 0, .28, .255, .23), .12); d = smin(d, sph(x, y, a, .36, -.07, .15, .15), .08); d = smin(d, sph(x, y, a, -.37, -.04, .15, .165), .08); d = smin(d, cone(x, y, z, [.38, .1, 0], [.58, .27, 0], .2, .22), .1); return d + .004 * Math.sin(x * 60) * ss(.02, .1, .14 - Math.abs(x + .02)); };
  CAT.body = new Mesh().add(nets(body, [-.75, -.4, -.42], [.95, .6, .42], .027), { c: WH, r: .58, k: 10 }, I, p => mixc(hex('#b9babd'), hex(WH), ss(-.2, -.1, p[1]))).shade((x, y, z, ny) => mix(.7, 1, ss(-1, .35, ny)) * mix(.72, 1, ss(.60, .42, x)));
  const b = CAT.body, pk = M(T(-.14, .36, 0), RZ(.04));
  b.add(rbox(.25, .125, .185, .045), { c: '#dddcd8', r: .42, k: 3 }, pk); b.add(rbox(.17, .02, .12, .015), { c: '#3a3d45', r: .5, k: 3 }, M(pk, T(.0, .125, 0)));
  for (const s of [-1, 1]) {
    b.add(lathe([[0, -.21], [.05, -.2], [.075, -.16], [.075, .16], [.05, .2], [0, .21]], 20), { c: OR, r: .3, k: 3 }, M(pk, T(-.01, .05, s * .2), RZ(PI / 2)));
    for (const q of [-.1, .1]) b.add(torus(.078, .008, 20, 6), al, M(pk, T(q, .05, s * .2), RZ(PI / 2)));
    b.add(lathe([[.035, 0], [.045, .03], [.062, .1], [.066, .12], [.058, .12], [.04, .03]], 20), { c: '#6d6f76', r: .3, m: 1, k: 3 }, M(pk, T(-.24, -.02, s * .09), RZ(PI / 2)));
    b.add(tube([[.06, .42, s * .17], [.2, .44, s * .27], [.38, .28, s * .29], [.5, .22, s * .25]], .021, 8), dark);
    b.add(rbox(.045, .03, .012, .008), { c: '#1c1e24', r: .2, k: 3 }, M(T(.24, .16, s * .235), RX(s * .5)));
    for (let i = 0; i < 3; i++) b.add(ball(.0075, 8, 6), { c: ['#ff5a2a', '#ffc23c', '#48e0c8'][i], e: .9 }, T(.215 + i * .025, .168, s * .252));
  }
  const fz = (x, y) => { let z = .4; while (z > 0 && body(x, y, z) > 0) z -= .004; return z; };   // where the suit surface is
  for (const s of [-1, 1]) {
    b.add(rbox(.036, .05, .016, .01), al, T(-.02, .03, s * (fz(-.02, .03) + .006))).add(rbox(.018, .03, .008, .006), { c: OR, r: .35, k: 3 }, T(-.02, .03, s * (fz(-.02, .03) + .021)));           // belt buckle
    b.add(tube([[.06, .245, s * .12], [.085, .17, s * (fz(.085, .17) + .012)], [.07, .02, s * (fz(.07, .02) + .010)], [.05, -.12, s * (fz(.05, -.12) + .008)]], .017, 8), dark).add(tube([[-.27, .25, s * .12], [-.28, .18, s * (fz(-.28, .18) + .012)], [-.17, .05, s * (fz(-.17, .05) + .010)], [-.07, .03, s * (fz(-.07, .03) + .01)]], .017, 8), dark); // harness
    const pz = fz(-.41, .09) + .004, pm = M(T(-.41, .09, s * pz), RY(s > 0 ? -.3 : PI + .3), RX(PI / 2)); b.add(lathe([[.066, 0], [.066, .006], [.058, .009], [0, .009]], 32), { c: '#1f5f6b', r: .6, k: 1 }, pm).add(torus(.063, .006, 32, 6), { c: '#e9e4d8', r: .6 }, M(pm, T(0, .006, 0)));   // paw patch
    b.add(ball(1, 14, 8), { c: '#f2ede0', r: .6 }, M(pm, T(0, .009, .014), S(.021, .006, .017))); for (let i = 0; i < 4; i++) b.add(ball(1, 10, 6), { c: '#f2ede0', r: .6 }, M(pm, T(-.027 + i * .018, .009, -.012 - (i === 1 || i === 2 ? .012 : 0)), S(.008, .005, .010)));
    for (let i = 0; i < 4; i++) b.add(rbox(.05, .005, .006, .003), { c: '#24262b', r: .6 }, M(pk, T(.14, -.05 + i * .022, s * .186)));  // pack vents
    for (const q of [-.2, .2]) for (const w of [-.085, .085]) b.add(ball(.011, 8, 6), al, M(pk, T(q, w, s * .186)));
  }
  b.add(tube([[-.3, .46, -.12], [-.33, .62, -.13], [-.37, .74, -.14]], .006, 6), al).add(ball(.016, 10, 8), { c: '#ff6a2a', e: .6 }, T(-.37, .745, -.14)).add(rbox(.1, .012, .05, .006), { c: OR, r: .35, k: 3 }, M(pk, T(-.02, .15, 0)));
  b.add(rbox(.02, .06, .1, .008), { c: '#48e0c8', e: .75, r: .3 }, M(pk, T(.1, .148, 0), S(1, .12, 1)));
  const ax = nrm([.48, .88, 0]), hc = CAT.hc = [.70, .50, 0], rt = -Math.atan2(ax[0], ax[1]);
  b.add(torus(.325, .032, 48, 12), al, M(T(...hc.map((v, i) => v - ax[i] * .275)), RZ(rt))); b.add(torus(.335, .018, 48, 8), { c: OR, r: .35, k: 3 }, M(T(...hc.map((v, i) => v - ax[i] * .325)), RZ(rt)));
  b.add(lathe([[.24, -.14], [.30, -.05], [.32, .0]], 32), dark, M(T(...hc.map((v, i) => v - ax[i] * .31)), RZ(rt)));
  for (let i = 0; i < 12; i++) { const a = (i + .5) / 12 * TAU, p = M(T(...hc.map((v, i) => v - ax[i] * .275)), RZ(rt), T(Math.cos(a) * .352, 0, Math.sin(a) * .352)); b.add(ball(.0125, 8, 6), al, p); }
  for (const a of [.5, 2.64, 4.71]) b.add(rbox(.05, .03, .022, .008), { c: '#2b2d33', r: .4, k: 3 }, M(T(...hc.map((v, i) => v - ax[i] * .30)), RZ(rt), RY(-a), T(.355, 0, 0), RY(PI / 2)));
  CAT.body = b.done();
  CAT.glass = new Mesh().add(ball(.43, 72, 48), { c: [1, 1, 1], r: .05 }, T(...hc)).done();
  const limb = (r0, r1, len) => { const p = [[0, .09], [r0 * .7, .075], [r0, .01]]; for (let i = 1; i <= 60; i++) { const t = i / 60; p.push([mix(r0, r1, t) + (t > .64 ? .010 * Math.sin(t * 92) : .0035 * Math.sin(t * 15)) + .006 * ss(.03, 0, Math.abs(t - .6)), -len * t]); } p.push([0, -len - .05]); return lathe(p, 28); };
  CAT.upF = new Mesh().add(limb(.118, .088, .31), fab, I, p => p[1] < -.2 ? hex('#8e9096') : hex(WH)).done();
  CAT.upH = new Mesh().add(limb(.145, .09, .31), fab, I, p => p[1] < -.2 ? hex('#8e9096') : hex(WH)).done();
  CAT.low = new Mesh().add(limb(.09, .076, .3), fab, I, p => p[1] < -.2 ? hex('#8e9096') : p[1] < -.1 && p[1] > -.13 ? hex(OR) : hex(WH)).add(torus(.082, .016, 32, 10), al, T(0, -.285, 0)).add(torus(.086, .009, 32, 8), { c: OR, r: .35, k: 3 }, T(0, -.262, 0)).add(rbox(.03, .055, .05, .022), { c: '#54575f', r: .6, k: 1 }, T(.072, -.05, 0)).done();
  const boot = (x, y, z) => { let d = ellp(x, y, z, .03, .065, 0, .115, .085, .085); d = smin(d, sph(x, y, z, .115, .045, 0, .05), .03); d = smin(d, sph(x, y, Math.abs(z), .1, .042, .058, .044), .03); d = smin(d, cone(x, y, z, [0, .07, 0], [-.01, .15, 0], .08, .072), .04); return Math.max(d, -y); };
  CAT.boot = new Mesh().add(nets(boot, [-.14, -.04, -.14], [.22, .26, .14], .0115), { c: WH, r: .5, k: 1 }, T(0, -.07, 0), p => p[1] < .028 ? { c: Math.sin(p[0] * 150) > .2 ? [.05, .05, .055] : [.13, .13, .14], r: .8 } : p[1] < .05 ? hex(OR) : hex('#dcdad5')).done();
  CAT.tail = new Mesh().add(lathe([[.7, -.62], [1, -.5], [1.06, -.2], [1.06, .2], [1, .5], [.7, .62]], 20), fab, I, p => Math.abs(p[1]) > .45 ? hex('#7d8087') : hex(WH)).done();
  CAT.tip = new Mesh().add(ball(1, 14, 10), { c: '#ff6a2a', e: .55, r: .3 }).add(torus(1, .2, 16, 6), al).done();
  // head: fur over a sculpted skull
  const head = (x, y, z) => { const a = Math.abs(z); let d = ellp(x, y, z, -.03, .02, 0, .235, .205, .225); d = smin(d, sph(x, y, a, .055, -.06, .108, .132), .1); d = smin(d, sph(x, y, a, .185, -.062, .042, .062), .05); d = smin(d, sph(x, y, z, .165, -.118, 0, .05), .05); d = smin(d, ellp(x, y, z, .15, .02, 0, .085, .05, .038), .07); d = smin(d, sph(x, y, a, .1, .105, .075, .07), .06);
    const e = Math.max(cone(x * .62 + .38 * -.02, y, a, [-.012, .13, .125], [-.022, .305, .178], .088, .012), -cone(x, y, a, [.075, .15, .128], [.03, .275, .172], .062, .01)); d = smin(d, e, .035); return Math.max(d, -sph(x, y, a, .168, .035, .095, .056)); };
  const hg = nets(head, [-.32, -.24, -.3], [.3, .36, .3], .0135), GR = hex('#9a9da6'), DG = hex('#2f3138'), CR = [.95, .92, .87];
  CAT.head = new Mesh().add(hg, { c: GR, r: .5, k: 8 }, I, (p, n) => {
    const [x, y] = p, a = Math.abs(p[2]), w = n3(x * 7, y * 7, p[2] * 7); let c = mixc(GR, [.66, .63, .6], ss(-.1, .15, w));
    let st = y > .07 && y < .21 ? ss(.1, .75, Math.cos(p[2] * 78 + w * 1.5)) * ss(.03, .1, x + .04) : 0; st = Math.max(st, ss(.25, .8, Math.sin(x * 46 + y * 14 + w * 3)) * ss(.03, -.06, x)); st = Math.max(st, a > .11 && Math.abs(y - .035 + (.16 - x) * .25) < .1 ? ss(.5, .9, Math.cos((y - .035 + (.16 - x) * .3) * 95)) * ss(.11, .0, x) * ss(-.12, -.03, x) * .8 : 0); st = Math.max(st, a > .13 && y < .03 ? ss(.35, .85, Math.sin(y * 62 - x * 12)) * ss(.16, .06, x) * .85 : 0);
    c = mixc(c, DG, st * .9); const mz = Math.max(ss(.095, .06, Math.hypot(x - .2, (y + .085) * .9, a * .8)), ss(-.08, -.135, y) * ss(-.02, .08, x)); c = mixc(c, CR, mz); const er = Math.hypot(x - .168, y - .035, a - .095); c = mixc(c, CR, ss(.090, .074, er) * .7); c = mixc(c, [.07, .06, .07], ss(.068, .061, er));
    let l = .55 + .45 * ss(.16, 0, x) ; const ear = y > .17 && a > .07; if (ear) { l = .28; c = mixc(c, DG, .35); if (n[0] > .25 && head(x + .012, y, p[2]) < .03 && sph(x, y, a, .045, .21, .15, .075) < 0) { c = [.86, .6, .57]; l = .12; } } if (x > .19) l = .24; if (er < .066) l = .05; const cup = Math.hypot(x + .03, y); if (a > .15 && cup < .115) l *= ss(.075, .115, cup); if (x < .02 && x > -.09 && y > .1) l *= .55;
    return { c, r: l };
  }).done();
  CAT.face = new Mesh().add(nets((x, y, z) => smin(ellp(x, y, z, 0, .006, 0, .02, .014, .03), sph(x, y, z, .0, -.01, 0, .01), .02), [-.04, -.04, -.05], [.04, .04, .05], .006), { c: '#c97f7d', r: .3, k: 0 }, T(.252, -.028, 0));
  const ln = { c: '#3a2a2b', r: .7 }; CAT.face.add(tube([[.252, -.04, 0], [.25, -.056, 0], [.245, -.066, 0]], .0035, 6), ln);
  for (const s of [-1, 1]) { CAT.face.add(tube([[.245, -.066, 0], [.243, -.084, s * .020], [.232, -.085, s * .046], [.212, -.066, s * .076], [.196, -.046, s * .094]], .0042, 6), ln); for (let i = 0; i < 4; i++) CAT.face.add(tube([[.215, -.055 - i * .012, s * .07], [.24 - i * .012, -.04 - i * .022, s * .16], [.2 - i * .02, -.045 - i * .035, s * .255]], v => .0026 * (1 - v * .8), 5), { c: '#f4f2ec', r: .4 }); }
  // headset
  for (const s of [-1, 1]) { CAT.face.add(lathe([[0, .05], [.05, .048], [.07, .035], [.074, 0], [.06, -.02]], 32), { c: '#c9ccd2', r: .28, m: .7, k: 3 }, M(T(-.03, .0, s * .225), RX(s * PI / 2))); CAT.face.add(torus(.05, .006, 24, 6), { c: '#3fd0dc', e: .55, r: .3 }, M(T(-.03, 0, s * .274), RX(PI / 2))); }
  CAT.face.add(tube([...Array(9)].map((_, i) => { const a = (i / 8 - .5) * PI * .98; return [-.035, .0 + Math.cos(a) * .262, Math.sin(a) * .245]; }), .014, 8), { c: '#2a2c33', r: .4, k: 3 }); CAT.face.add(tube([[-.02, -.03, .27], [.1, -.13, .24], [.2, -.15, .12]], .006, 6), { c: '#2a2c33', r: .4 }).add(ball(.014, 10, 8), { c: '#17181c', r: .8 }, T(.2, -.15, .115));
  CAT.face = CAT.face.done();
  CAT.mouth = new Mesh().add(ball(1, 20, 14), { c: '#3a1114', r: .5 }, S(.022, .034, .034)).add(ball(1, 16, 12), { c: '#d9777c', r: .35 }, M(T(.012, -.014, 0), S(.016, .014, .023))).add(ball(1, 8, 6), { c: '#f6f2e8', r: .3 }, M(T(.016, .022, .016), S(.005, .011, .005))).add(ball(1, 8, 6), { c: '#f6f2e8', r: .3 }, M(T(.016, .022, -.016), S(.005, .011, .005))).done();
  CAT.eye = new Mesh().add(ball(.0615, 40, 28), { c: [1, 1, 1], r: .05, k: 6 }).done();
  CAT.lid = new Mesh().add(grid(20, 10, (u, v) => { const t = u * TAU, q = v * PI / 2, n = [Math.sin(q) * Math.cos(t), Math.cos(q), Math.sin(q) * Math.sin(t)]; return [n.map(x => x * .0645), n]; }), { c: '#6b6d76', r: .8 }).done();
}

const HATS = [];
function makeHats() {
  const GO = { c: '#f0b63c', r: .2, m: 1, k: 3, e: .05 }, mk = f => { const q = new Mesh(); f(q); HATS.push(q.done()); }; HATS.push(null);
  mk(q => { q.add(lathe([[.17, 0], [.165, .01], [.008, .40], [0, .405]], 40), { c: '#e0457a', r: .45, k: 1 }, I, p => Math.sin(p[1] * 46 + Math.atan2(p[2], p[0]) * 2) > .1 ? hex('#f6efe2') : hex('#e0457a')); for (let i = 0; i < 9; i++) { const a = i * 2.4, r = .045 * (1 - i / 14); q.add(ball(.032, 10, 8), { c: ['#ffd24a', '#4fdcf0', '#ff7a5a'][i % 3], r: .8 }, T(Math.cos(a) * r, .41 + (i % 3) * .018, Math.sin(a) * r)); } q.add(torus(.168, .014, 40, 8), GO); });
  mk(q => { q.add(torus(.24, .026, 56, 12), { c: '#ffe9a0', e: .8, r: .3 }, M(T(0, .17, 0), RX(.1))); });
  mk(q => { q.add(grid(40, 12, (u, v) => { const t = u * TAU, a = v * PI / 2, n = [Math.sin(a) * Math.cos(t), Math.cos(a), Math.sin(a) * Math.sin(t)]; return [[n[0] * .2, n[1] * .15, n[2] * .2], n]; }), { c: '#d33a2c', r: .6, k: 1 }, I, p => [hex('#d33a2c'), hex('#f2c23a'), hex('#2f7fd0')][Math.floor((Math.atan2(p[2], p[0]) / TAU + 1) * 6) % 3]).add(rbox(.1, .008, .07, .006), { c: '#2f7fd0', r: .5, k: 1 }, T(.25, .012, 0)).add(lathe([[.012, .14], [.012, .24], [0, .245]], 10), { c: '#c9ccd2', r: .3, m: 1, k: 3 }); });
  mk(q => { const pt = []; q.add(lathe([[.185, 0], [.19, .02], [.19, .07], [.18, .075], [.172, .07], [.172, 0]], 48), GO); for (let i = 0; i < 7; i++) { const a = i / 7 * TAU, m = M(RY(-a), T(.182, .06, 0), RZ(-.12)); q.add(lathe([[.052, 0], [.03, .07], [.008, .14], [0, .145]], 4), GO, M(m, S(.35, 1, 1.25))).add(ball(.02, 12, 8), { c: '#fff3d0', r: .15, k: 3 }, M(m, T(0, .15, 0))).add(ball(.017, 12, 8), { c: ['#e0305a', '#3fb6e0', '#48c070'][i % 3], r: .08, k: 7, e: .12 }, M(RY(-a), T(.196, .04, 0))); } });
  const pr = new Mesh(); for (const s of [0, PI]) pr.add(grid(12, 3, (u, v) => [[u * .26, .006 * Math.sin(u * 3), (v - .5) * .075 * Math.sin(Math.min(1, u * 3) * PI / 2)], [0, 1, 0]]), { c: '#f2c23a', r: .35, k: 3 }, M(RY(s), RX(.35))); pr.add(ball(.02, 10, 8), { c: '#d33a2c', r: .3 }); HATS.prop = pr.done();
}

/* ---------- obstacles and treats ---------- */
const OB = {};
function makeObjects() {
  const low = (x, y, z, ny) => mix(.45, 1, ss(-.02, .32, y)) * mix(.62, 1, ss(-1, -.1, ny));
  const m = new Mesh(), RED = { c: '#8e1c1a', r: .24, k: 3 }, CH = { c: '#d3d6db', r: .14, m: 1, k: 3 }, BK = { c: '#17181b', r: .5, k: 3 }, Y = .38;
  m.add(rbox(.6, .33, .17, .05, 4), RED, T(0, Y, 0)).add(rbox(.565, .285, .02, .015), { c: '#2a2c31', r: .38, m: .6, k: 3 }, T(0, Y, .165)).add(rbox(.605, .012, .175, .01), CH, T(0, Y + .2, 0)).add(rbox(.605, .012, .175, .01), CH, T(0, Y - .24, 0));
  for (const s of [-1, 1]) {
    const q = M(T(s * .345, Y - .03, .185), RX(PI / 2));
    m.add(torus(.178, .017, 40, 10), CH, q).add(lathe([[.17, .01], [.155, .012], [.14, .0], [.14, .0], [.06, -.055], [.055, -.05], [.045, -.03], [.0, -.02]], 36), { c: '#1b1c1f', r: .62 }, q).add(lathe([[.06, -.04], [.05, -.022], [.03, -.012], [0, -.008]], 20), { c: '#a9adb5', r: .2, m: 1, k: 3 }, q);
    for (let i = 0; i < 4; i++) { const a = i * PI / 2 + PI / 4; m.add(lathe([[0, .012], [.011, .01], [.013, 0]], 8), CH, M(T(s * .345 + Math.cos(a) * .2, Y - .03 + Math.sin(a) * .2, .186), RX(PI / 2))); }
    m.add(lathe([[.05, 0], [.05, .025], [.045, .03], [0, .03]], 20), CH, M(T(s * .1, Y + .245, .165), RX(PI / 2), S(.8)));
    m.add(rbox(.07, .03, .11, .02), BK, T(s * .42, .035, 0)).add(tube([[s * .5, Y + .3, 0], [s * .5, Y + .42, 0]], .022, 10), CH);
  }
  m.add(rbox(.125, .085, .012, .012), { c: '#0d0e10', r: .1, k: 3 }, T(0, Y - .005, .19)).add(rbox(.1, .035, .006, .004), { c: '#cfc6b4', r: .5 }, T(0, Y + .0, .2));
  for (const s of [-1, 1]) m.add(lathe([[.026, 0], [.026, .006], [.012, .006], [0, .006]], 12), { c: '#ece7db', r: .4 }, M(T(s * .05, Y, .205), RX(PI / 2)));
  for (let i = 0; i < 6; i++) m.add(rbox(.017, .018, .014, .005), i === 4 ? { c: '#c8331f', r: .3, k: 3 } : CH, T(-.1 + i * .04, Y - .145, .19));
  m.add(rbox(.3, .022, .008, .006), { c: '#ffb04a', e: .42, r: .2 }, T(0, Y + .158, .185)).add(rbox(.004, .024, .006, .002), { c: '#e03020', e: .6 }, T(.07, Y + .158, .192));
  for (let i = 0; i < 9; i++) m.add(rbox(.01, .006, .004, .002), { c: i < 5 ? '#4de07a' : i < 7 ? '#ffc23c' : '#ff4a2a', e: .8 }, T(-.048 + i * .012, Y - .112, .2));
  m.add(tube([[-.5, Y + .41, 0], [-.44, Y + .445, 0], [0, Y + .45, 0], [.44, Y + .445, 0], [.5, Y + .41, 0]], .03, 12), BK).add(tube([[.44, Y + .3, -.12], [.56, Y + .7, -.14], [.68, Y + 1.1, -.16]], v => .008 - .004 * v, 6), CH).add(ball(.013, 8, 6), CH, T(.68, Y + 1.1, -.16));
  for (const s of [-1, 1]) for (let i = 1; i < 5; i++) m.add(torus(.05 + i * .021, .0035, 32, 5), { c: '#303238', r: .5 }, M(T(s * .345, Y - .03, .18 - .012 * (5 - i)), RX(PI / 2)));
  for (const a of [-1, 1]) for (const c of [-1, 1]) m.add(ball(.012, 10, 8), CH, T(a * .535, Y + c * .255, .183)); m.add(rbox(.07, .014, .005, .004), CH, T(-.43, Y + .255, .184)); for (let i = 0; i < 13; i++) m.add(rbox(.0022, i % 3 ? .006 : .011, .003, .001), { c: '#3a2408', r: .6 }, T(-.26 + i * .0435, Y + .158, .193));
  OB.box = m.shade(low).done();
  const d = new Mesh(), R = .47, tiles = { p: [], n: [], i: [] }, N = 17; seed = 5;
  for (let j = 0; j < N; j++) { const a = (j + .5) / N * PI, c = Math.max(5, Math.round(TAU * Math.sin(a) * N / PI)); for (let i = 0; i < c; i++) { const t = (i + .5) / c * TAU, n = [Math.sin(a) * Math.cos(t), Math.cos(a), Math.sin(a) * Math.sin(t)], e1 = [-Math.sin(t), 0, Math.cos(t)], e2 = crs(n, e1), w = PI / N * .47 * R, ww = TAU * Math.sin(a) / c * .47 * R, jn = nrm(n.map(v => v + (rnd() - .5) * .07)), b = tiles.p.length / 3; for (const [u, v] of [[-1, -1], [1, -1], [1, 1], [-1, 1]]) { tiles.p.push(...n.map((x, k) => x * R + e1[k] * ww * u + e2[k] * w * v)); tiles.n.push(...jn); } tiles.i.push(b, b + 1, b + 2, b, b + 2, b + 3); } }
  d.add(ball(R * .985, 32, 24), { c: '#1a1c20', r: .7 }).add(tiles, { c: '#dfe5ec', r: .07, m: 1, k: 5 }).add(lathe([[.05, R - .03], [.11, R - .02], [.11, R + .03], [.05, R + .05], [.03, R + .12], [0, R + .12]], 20), CH);
  OB.ball = d.done(); OB.cable = new Mesh().add(lathe([[.016, 0], [.016, 14]], 8), { c: '#33353b', r: .4, m: .8 }).done();
  // ---- more things to jump: amp, turntable, drum, record crate, bongos, drum machine ----
  const GOLD = { c: '#d9a441', r: .25, m: 1, k: 3 }, WOOD = { c: '#8a5a33', r: .6, k: 3 }, SK = { c: '#e6ddc8', r: .6, k: 1 }, mk = (k, f) => { const q = new Mesh(); f(q); if (k !== 'disc' && !'mic phones gong lights saucer'.includes(k) && k !== 'roller' && k !== 'flyer' && k !== 'arch') q.shade(low); OB[k] = q.done(); }, sgn = [-1, 1];
  const knob = (q, x, y, z, t = 0, s = 1) => q.add(lathe([[.026, 0], [.024, .03], [.02, .034], [0, .034]], 14), CH, M(T(x, y, z), RX(PI / 2 + t), S(s)));
  mk('amp', q => {
    q.add(rbox(.52, .4, .22, .05, 4), { c: '#1d1e22', r: .75, k: 1 }, T(0, .46, 0)).add(rbox(.455, .235, .02, .015), { c: '#8d8676', r: .9, k: 1 }, T(0, .36, .212), (p) => { const t = Math.sin(p[0] * 2) * 0; return hex('#9a927f'); }).add(tube([[-.45, .125, .226], [.45, .125, .226]], .008, 6), GOLD).add(tube([[-.45, .595, .226], [.45, .595, .226]], .008, 6), GOLD).add(tube([[-.452, .125, .226], [-.452, .595, .226]], .008, 6), GOLD).add(tube([[.452, .125, .226], [.452, .595, .226]], .008, 6), GOLD).add(rbox(.465, .06, .016, .01), GOLD, T(0, .705, .212)).add(rbox(.46, .006, .012, .004), CH, T(0, .615, .224));
    for (let i = 0; i < 7; i++) knob(q, -.34 + i * .095, .705, .226); q.add(ball(.014, 10, 8), { c: '#ff3a20', e: .9 }, T(.39, .705, .232)).add(rbox(.09, .022, .006, .006), CH, T(-.3, .53, .234));
    for (const a of sgn) for (const b of sgn) for (const c of sgn) q.add(ball(.058, 14, 10), CH, T(a * .487, .46 + b * .367, c * .187));
    for (const a of sgn) q.add(rbox(.06, .03, .08, .02), BK, T(a * .38, .035, 0)); q.add(tube([[-.16, .86, 0], [-.13, .92, 0], [.13, .92, 0], [.16, .86, 0]], .022, 10), BK); });
  const tilt = OB.tilt = M(T(0, .62, .03), RX(.62));
  mk('deck', q => {
    q.add(rbox(.52, .2, .27, .03), { c: '#202126', r: .5, k: 3 }, T(0, .24, -.02)).add(rbox(.1, .16, .1, .03), BK, T(0, .48, -.08)); for (const y of [.06, .42]) q.add(rbox(.535, .016, .285, .012), CH, T(0, y, -.02)); for (const a of sgn) q.add(rbox(.05, .05, .012, .01), CH, T(a * .22, .25, .254)).add(rbox(.02, .2, .29, .012), CH, T(a * .515, .24, -.02));
    q.add(rbox(.5, .045, .34, .03), { c: '#b9bcc2', r: .32, m: .7, k: 3 }, tilt).add(lathe([[.3, 0], [.3, .02], [.285, .03], [0, .03]], 40), CH, M(tilt, T(-.1, .045, 0)));
    q.add(tube([[.33, .1, -.2], [.34, .1, .02], [.27, .095, .13], [.16, .088, .14]], .012, 8), CH, tilt).add(lathe([[.055, 0], [.055, .05], [.03, .07], [0, .07]], 20), CH, M(tilt, T(.33, .045, -.2))).add(rbox(.03, .014, .04, .008), BK, M(tilt, T(.15, .085, .14))).add(rbox(.02, .012, .12, .006), BK, M(tilt, T(.42, .05, .12))).add(ball(.012, 8, 6), { c: '#48e0c8', e: .9 }, M(tilt, T(-.43, .055, .27))); });
  mk('disc', q => { const pr = [[.285, 0], [.285, .008]]; for (let i = 0; i < 26; i++) pr.push([.28 - i * .0068, .009 + (i & 1) * .0022]); pr.push([.1, .009]); q.add(lathe(pr, 48), { c: '#0d0d0f', r: .22, k: 3 }).add(lathe([[.098, .012], [0, .012]], 32), { c: '#e0662a', r: .5 }, I, p => Math.atan2(p[2], p[0]) > 0 ? hex('#e0662a') : hex('#f0e3c6')).add(lathe([[.008, 0], [.008, .035], [0, .038]], 8), CH); });
  mk('drum', q => {
    const C0 = '#1c6b78'; q.add(lathe([[.4, .2], [.405, .22], [.405, .72], [.4, .74]], 48), { c: C0, r: .16, m: .35, k: 3 }).add(lathe([[.4, .765], [.3, .772], [0, .772]], 40), { c: '#ece8dd', r: .55, k: 1 }).add(lathe([[.4, .19], [0, .19]], 32), { c: '#d8d4ca', r: .6 });
    for (const y of [.215, .745]) q.add(torus(.415, .02, 48, 8), CH, T(0, y, 0)); for (let i = 0; i < 8; i++) { const a = (i + .5) / 8 * TAU, c = Math.cos(a), s = Math.sin(a); q.add(tube([[c * .435, .22, s * .435], [c * .435, .74, s * .435]], .009, 6), CH).add(rbox(.022, .05, .022, .012), CH, M(T(c * .425, .48, s * .425), RY(-a))); }
    for (let i = 0; i < 3; i++) { const a = i / 3 * TAU + .5, c = Math.cos(a), s = Math.sin(a); q.add(tube([[c * .43, .5, s * .43], [c * .45, .1, s * .45], [c * .5, .03, s * .5]], .016, 8), CH).add(ball(.032, 10, 8), BK, T(c * .5, .032, s * .5)); }
    for (const s of sgn) q.add(tube([[-.3, .8, s * .05], [.1, .8, s * .12], [.42, .81, s * .17]], v => v > .93 ? .02 : .014 - .004 * v, 8), { c: '#c9a06a', r: .45, k: 3 }); });
  mk('crate', q => {
    for (const a of sgn) for (const b of sgn) q.add(rbox(.035, .27, .035, .01), WOOD, T(a * .47, .28, b * .25)); for (let i = 0; i < 3; i++) for (const b of sgn) { const y = .09 + i * .185; q.add(rbox(.52, .068, .014, .008), { ...WOOD, c: ['#9a6a3e', '#85562f', '#a37447'][i] }, T(0, y, b * .295)).add(rbox(.014, .068, .28, .008), { ...WOOD, c: '#7d5230' }, T(b * .51, y, 0)); for (const a of sgn) q.add(ball(.011, 8, 6), CH, T(a * .47, y, b * .31)); }
    q.add(rbox(.48, .015, .27, .008), WOOD, T(0, .05, 0)); const cs = ['#c8452e', '#e7b23f', '#2f7f86', '#efe6d2', '#6b3f7c', '#d9783a', '#3b5d9a', '#25262b', '#b7c3a0', '#c04a72']; for (let i = 0; i < 22; i++) { const x = -.42 + i * .04, h = .265 + (i * 7 % 5) * .008; q.add(rbox(.009, h, h * .88, .004), { c: cs[i * 7 % 10], r: .55 }, M(T(x, .085 + h + (i === 13 ? .14 : 0), 0), RZ(-.1 - (i % 4) * .03))); }
    q.add(lathe([[.24, -.004], [.24, .004], [.08, .006]], 40), { c: '#0d0d0f', r: .2, k: 3 }, M(T(.13, .68, 0), RZ(PI / 2 - .2))); });
  mk('bongos', q => { for (const [x, R_, h] of [[-.27, .25, .68], [.27, .29, .74]]) { const p = []; for (let i = 0; i <= 14; i++) { const t = i / 14; p.push([R_ * (.7 + .3 * Math.sin(Math.min(1, t * 1.25) * PI / 2)), .04 + t * (h - .06)]); } q.add(lathe(p, 36), { c: '#a4552a', r: .28, k: 3 }, T(x, 0, 0), pt => { const a = Math.atan2(pt[2], pt[0]); return mixc(hex('#7c3a1a'), hex('#c47a3e'), ss(-.2, .2, Math.sin(a * 9))); }).add(lathe([[R_ * .99, h], [R_ * .8, h + .012], [0, h + .012]], 32), SK, T(x, 0, 0)); for (const [y, w] of [[h - .03, 1.05], [.1, .84]]) q.add(torus(R_ * w, .017, 40, 8), CH, T(x, y, 0)); for (let i = 0; i < 6; i++) { const a = (i + .25) / 6 * TAU; q.add(tube([[x + Math.cos(a) * R_ * 1.07, h - .03, Math.sin(a) * R_ * 1.07], [x + Math.cos(a) * R_ * .92, .14, Math.sin(a) * R_ * .92]], .009, 6), CH); } } q.add(rbox(.1, .07, .07, .02), WOOD, T(0, .46, 0)); });
  mk('machine', q => { const b = M(T(0, .5, .02), RX(.72)); q.add(rbox(.16, .2, .12, .03), BK, T(0, .22, -.08)).add(rbox(.4, .03, .22, .02), BK, T(0, .035, -.02)).add(rbox(.6, .07, .4, .035), { c: '#d6d4ce', r: .38, k: 3 }, b).add(rbox(.565, .012, .365, .01), { c: '#2b2d34', r: .45, k: 3 }, M(b, T(0, .066, 0))).add(rbox(.2, .01, .07, .008), { c: '#3fd6c2', e: .28, r: .15 }, M(b, T(-.32, .08, -.25)));
    for (let i = 0; i < 8; i++) q.add(lathe([[.03, 0], [.027, .04], [0, .042]], 14), CH, M(b, T(-.03 + (i % 4) * .15, .076, -.28 + (i >> 2) * .1))); const pc = ['#ff6a4a', '#ffb83c', '#4fdcf0', '#b98cff']; for (let i = 0; i < 16; i++) { const lit = [0, 3, 6, 9, 10, 15].includes(i); q.add(rbox(.058, .016, .04, .01), { c: lit ? pc[i & 3] : '#54575f', e: lit ? .42 : 0, r: .5 }, M(b, T(-.47 + (i % 8) * .134, .084, .02 + (i >> 3) * .13))); } q.add(rbox(.5, .008, .02, .006), { c: '#e9e7e0', r: .4 }, M(b, T(0, .08, .29))); });
  // ---- more things to slide under: microphone, headphones, gong, stage lights, saucer ----
  mk('mic', q => { q.add(lathe([[0, -.47], [.12, -.45], [.2, -.38], [.235, -.27], [.235, .02], [.22, .06]], 40), { c: '#3b3e45', r: .5, m: .6, k: 3 }); for (let i = 0; i < 16; i++) { const a = i / 16 * TAU, c = Math.cos(a), s = Math.sin(a); q.add(tube([[c * .1, -.462, s * .1], [c * .2, -.4, s * .2], [c * .25, -.27, s * .25], [c * .25, .05, s * .25]], .013, 6, 4), CH); } for (const [y, R_] of [[-.27, .25], [-.11, .25], [.06, .245]]) q.add(torus(R_, .022, 40, 8), CH, T(0, y, 0));
    q.add(lathe([[.235, .08], [.235, .1], [.2, .3], [.14, .38], [.06, .4], [.05, .56], [0, .56]], 36), CH).add(torus(.212, .012, 36, 8), { c: '#d9641f', r: .3, k: 3 }, T(0, .24, 0)); });
  mk('phones', q => { for (const s of sgn) { const c = M(T(s * .37, -.17, 0), RZ(-s * PI / 2)); q.add(lathe([[0, .1], [.17, .095], [.215, .06], [.225, 0], [.2, -.03]], 36), { c: '#23252b', r: .28, k: 3 }, c).add(torus(.14, .014, 36, 8), { c: '#ffb23c', e: .5, r: .3 }, M(c, T(0, .1, 0))).add(torus(.18, .075, 36, 12), { c: '#3a2f2c', r: .7, k: 1 }, M(c, T(0, -.07, 0))).add(tube([[s * .43, -.17, .24], [s * .47, .05, .1], [s * .45, .16, 0]], .016, 8), CH).add(tube([[s * .43, -.17, -.24], [s * .47, .05, -.1], [s * .45, .16, 0]], .016, 8), CH); } const arc = (R_, y) => [...Array(11)].map((_, i) => { const a = (i / 10 - .5) * PI * .96; return [Math.sin(a) * R_, y + Math.cos(a) * R_ * .86, 0]; }); q.add(tube(arc(.455, .13), .03, 10), { c: '#23252b', r: .35, k: 3 }).add(tube(arc(.41, .13).slice(2, 9), .042, 10), { c: '#5a3a2c', r: .65, k: 1 }); });
  mk('gong', q => { const p = [[0, .05], [.05, .05], [.08, .045], [.12, .02]]; for (let i = 1; i <= 28; i++) p.push([.12 + i * .011, .02 - i * .0007]); p.push([.455, -.02], [.45, -.06]); q.add(lathe(p, 56), { c: '#c98b34', r: .3, m: 1, k: 3, e: .025 }, RX(PI / 2), pt => { const R_ = Math.hypot(pt[0], pt[2]); return mixc(hex('#b57a33'), hex('#dba548'), ss(-.3, .5, Math.sin(R_ * 75) * .5 + n3(pt[0] * 9, 1, pt[2] * 9))); }); q.add(tube([[-.42, .56, 0], [.42, .56, 0]], .035, 12), { c: '#3a2016', r: .4, k: 3 }); for (const s of sgn) q.add(tube([[s * .27, .36, 0], [s * .3, .56, 0]], .01, 6), { c: '#c8b48a', r: .8 }).add(ball(.05, 14, 10), GOLD, T(s * .43, .56, 0)); });
  mk('lights', q => { for (const a of sgn) for (const b of sgn) q.add(tube([[-.72, .3 + a * .08, b * .08], [.72, .3 + a * .08, b * .08]], .016, 8), CH); for (let i = 0; i < 10; i++) { const x = -.72 + i * .144, s = i & 1 ? 1 : -1; for (const b of sgn) q.add(tube([[x, .3 - s * .08, b * .08], [x + .144, .3 + s * .08, b * .08]], .009, 6, 1), CH); } for (const s of sgn) q.add(tube([[s * .5, .38, 0], [0, .58, 0]], .009, 6, 1), BK);
    [-.48, 0, .48].forEach((x, i) => { q.add(lathe([[.08, .12], [.1, .08], [.11, -.12], [.15, -.3], [.15, -.3], [.135, -.3]], 28), { c: '#1b1c20', r: .42, k: 3 }, T(x, -.12, 0)).add(lathe([[.14, -.405], [0, -.39]], 24), { c: ['#ff6a3a', '#ffd27a', '#5ad8ff'][i], e: .95 }, T(x, 0, 0)).add(tube([[x - .13, -.1, 0], [x - .13, .12, 0], [x, .22, 0], [x + .13, .12, 0], [x + .13, -.1, 0]], .013, 6), BK); }); });
  mk('saucer', q => { q.add(lathe([[0, -.38], [.2, -.37], [.3, -.3], [.3, -.3], [.64, -.13], [.7, -.08], [.64, -.03], [.36, .1], [.27, .13]], 56), { c: '#aab0ba', r: .22, m: 1, k: 3 }).add(ball(.275, 32, 20), { c: '#2f5d66', r: .06, k: 7 }, M(T(0, .12, 0), S(1, .85, 1))).add(torus(.285, .02, 40, 8), CH, T(0, .135, 0)).add(lathe([[.19, -.385], [0, -.385]], 32), { c: '#7df0ff', e: .9 }).add(torus(.245, .016, 40, 8), { c: '#48e0c8', e: .7 }, T(0, -.355, 0)); for (let i = 0; i < 14; i++) { const a = i / 14 * TAU; q.add(ball(.03, 10, 8), { c: i % 2 ? '#ffb23c' : '#ff5a3a', e: .85 }, T(Math.cos(a) * .6, -.165, Math.sin(a) * .6)); } });
  mk('tower', q => { q.add(rbox(.44, 1.04, .34, .04, 4), { c: '#1b1c20', r: .7, k: 1 }, T(0, 1.07, 0)).add(rbox(.405, .99, .02, .015), { c: '#26282e', r: .45, m: .5, k: 3 }, T(0, 1.07, .33)); for (const [y, R_] of [[.48, .31], [1.2, .31], [1.78, .17]]) { const c = M(T(0, y, .345), RX(PI / 2)); q.add(torus(R_, .022, 48, 10), { c: '#ffb23c', r: .3, e: .32, k: 3 }, c).add(lathe([[R_ * .97, .01], [R_ * .88, .015], [R_ * .78, 0], [R_ * .78, 0], [R_ * .34, -.09], [R_ * .3, -.07], [R_ * .2, -.04], [0, -.03]], 40), { c: '#141518', r: .6 }, c).add(lathe([[R_ * .33, -.06], [R_ * .25, -.03], [0, -.015]], 24), CH, c); }
    for (const a of sgn) for (const y of [.06, 2.08]) q.add(rbox(.06, .05, .36, .02), CH, T(a * .4, y, 0)); q.add(rbox(.3, .02, .01, .008), { c: '#4fdcf0', e: .6 }, T(0, .84, .345)); });
  mk('arch', q => { for (const z of sgn) { q.add(rbox(.045, .6, .045, .02), { c: '#2a2d34', r: .35, m: .7, k: 3 }, T(0, .6, z * .74)).add(rbox(.012, .5, .012, .006), { c: '#35d8f0', e: .75 }, T(.05, .6, z * .71)); } q.add(rbox(.2, .075, .8, .04), { c: '#2a2d34', r: .35, m: .7, k: 3 }, T(0, 1.3, 0)).add(rbox(.03, .014, .66, .008), { c: '#35d8f0', e: .95 }, T(0, 1.222, 0)).add(rbox(.18, .03, .012, .008), { c: '#35d8f0', e: .8 }, T(0, 1.3, .8)); for (const a of sgn) q.add(rbox(.34, .03, .03, .015), CH, T(0, 1.36, a * .7)); });
  mk('roller', q => { const pr = [[.5, -.03], [.5, .03]]; q.add(lathe(pr, 56), { c: '#ff8a1e', e: .7, r: .3 }, RX(PI / 2)); for (const s of sgn) { const p = [[.495, .032]]; for (let i = 0; i < 24; i++) p.push([.47 - i * .0125, .034 + (i & 1) * .004]); p.push([.17, .034]); q.add(lathe(p, 56), { c: '#0e0e11', r: .2, k: 3 }, RX(s * PI / 2)).add(lathe([[.168, .038], [0, .038]], 32), { c: '#c33bd6', e: .3, r: .4 }, RX(s * PI / 2), p => Math.sin(Math.atan2(p[2], p[0]) * 3) > 0 ? hex('#c33bd6') : hex('#ffd24a')); } });
  mk('flyer', q => { q.add(blob(d => .27 + .03 * Math.sin(d[0] * 9) * Math.sin(d[1] * 9) * Math.sin(d[2] * 9), 12), { c: '#b02fd0', r: .15, k: 7, e: .12 }).add(torus(.4, .035, 56, 10), { c: '#ff5ad0', e: .75, r: .3 }); for (let i = 0; i < 10; i++) { const a = i / 10 * TAU; q.add(lathe([[.04, 0], [0, .14]], 8), { c: '#ffd24a', e: .35, r: .3 }, M(RY(a), T(.42, 0, 0), RZ(-PI / 2))); } });
  // DJ Blorp: a big friendly-looking menace behind his floating booth
  const skin = { c: '#5fbf7a', r: .22, k: 7 }, SK2 = hex('#3a8a66'), SP = hex('#9be06a');
  const bod = (x, y, z) => { let d = ellp(x, y, z, 0, 1.45, 0, 1.12, .86, .88); d = smin(d, ellp(x, y, z, 0, .55, 0, .78, .72, .62), .5); d = smin(d, sph(Math.abs(x), y, z, .58, 1.12, .5, .42), .25); d = Math.max(d, -ellp(x, y, z, 0, 1.0, .98, .46, .17, .3)); for (const [a, b, c, q] of [[0, 1.78, .74, .30], [-.56, 1.58, .66, .25], [.56, 1.58, .66, .25]]) d = Math.max(d, -sph(x, y, z, a, b, c, q * .96)); return d; };
  OB.boss = new Mesh().add(nets(bod, [-1.4, -.4, -1.1], [1.4, 2.5, 1.2], .068), skin, I, (p, n) => { const w = n3(p[0] * 2.6 + 4, p[1] * 2.6, p[2] * 2.6); const mouth = ellp(p[0], p[1], p[2], 0, 1.0, .98, .48, .19, .32) < .02; return mouth ? { c: hex('#3a0f2c'), r: .5, k: 0 } : mixc(mixc(hex('#5fbf7a'), SK2, ss(.1, -.5, n[1])), SP, ss(.12, .28, w) * ss(-.2, .6, n[1]) * .8); });
  for (const [x, y, z, q] of [[0, 1.78, .74, .30], [-.56, 1.58, .66, .25], [.56, 1.58, .66, .25]]) OB.boss.add(ball(q, 32, 22), { c: '#fff', r: .05 }, T(x, y, z), p => { const a = Math.hypot(p[0] + .0, p[1] + q * .1); return p[2] > 0 && a < q * .34 ? hex('#140a18') : p[2] > 0 && a < q * .66 ? mixc(hex('#ff5a2a'), hex('#ffc43a'), a / q / .66) : hex('#f6f2e6'); });
  for (let i = 0; i < 6; i++) OB.boss.add(lathe([[.05, 0], [0, .11]], 8), { c: '#fff6e0', r: .3 }, M(T(-.3 + i * .12, 1.13, .93 - Math.abs(i - 2.5) * .025), RX(PI))); 
  for (const s of sgn) { OB.boss.add(tube([[s * .4, 2.2, 0], [s * .62, 2.6, .05], [s * .72, 2.95, .1]], v => .055 - .02 * v, 10), skin).add(ball(.13, 18, 12), { c: '#ffb23c', e: .8 }, T(s * .74, 3.02, .1)); const c = M(T(s * 1.12, 1.5, .05), RZ(-s * PI / 2)); OB.boss.add(lathe([[0, .2], [.34, .19], [.42, .1], [.43, 0], [.38, -.06]], 36), { c: '#23252b', r: .25, k: 3 }, c).add(torus(.26, .03, 36, 8), { c: '#ff5ad0', e: .75 }, M(c, T(0, .2, 0))); }
  OB.boss.add(tube([...Array(11)].map((_, i) => { const a = (i / 10 - .5) * PI * .98; return [Math.sin(a) * 1.2, 1.5 + Math.cos(a) * .98, .05]; }), .07, 10), { c: '#23252b', r: .3, k: 3 }); OB.boss = OB.boss.done();
  OB.arm = new Mesh().add(tube([[0, 0, 0], [.18, -.38, .22], [.1, -.62, .62], [0, -.55, .95]], v => .17 - .05 * v, 14), skin).add(ball(.2, 20, 14), skin, T(0, -.53, 1.05)).done(); for (const _ of [0]) { const a = new Mesh(); a.add(tube([[0, 0, 0], [.18, -.38, .22], [.1, -.62, .62], [0, -.55, .95]], v => .17 - .05 * v, 14), skin).add(ball(.2, 20, 14), skin, T(0, -.53, 1.05)); for (let i = -1; i < 2; i++) a.add(ball(.085, 12, 10), skin, T(i * .13, -.5, 1.22)); OB.arm = a.done(); }
  OB.booth = new Mesh().add(rbox(1.9, .34, .55, .08, 4), { c: '#1f2127', r: .35, m: .5, k: 3 }, T(0, 0, 1.15)).add(rbox(1.92, .035, .57, .02), CH, T(0, .34, 1.15)).add(lathe([[0, -.95], [.5, -.9], [1.5, -.55], [2.15, -.36], [2.2, -.3], [1.9, -.22], [0, -.2]], 56), { c: '#8f95a2', r: .25, m: 1, k: 3 }, T(0, -.1, .55)).add(lathe([[.48, -.93], [0, -.96]], 32), { c: '#ff5ad0', e: .9 }, T(0, -.1, .55));
  for (const s of sgn) { OB.booth.add(lathe([[.36, 0], [.36, .03], [.34, .04], [.12, .035], [0, .05]], 40), { c: '#0e0e11', r: .2, k: 3 }, T(s * 1.15, .38, 1.15)).add(lathe([[.12, .055], [0, .055]], 24), { c: '#ffb23c', e: .3 }, T(s * 1.15, .38, 1.15)).add(rbox(.36, .74, .32, .05), { c: '#1b1c20', r: .7, k: 1 }, T(s * 2.15, .35, .5)); for (const y of [.05, .68]) OB.booth.add(torus(.24, .03, 36, 8), { c: '#4fdcf0', e: .6 }, M(T(s * 2.15, y, .83), RX(PI / 2))).add(lathe([[.22, .01], [.07, -.06], [0, -.03]], 24), { c: '#131417', r: .6 }, M(T(s * 2.15, y, .83), RX(PI / 2))); }
  for (let i = 0; i < 16; i++) for (let j = 0; j < 3; j++) OB.booth.add(rbox(.05, .04, .01, .008), { c: j === 2 ? '#ff4a2a' : j ? '#ffc23c' : '#48e07a', e: (i * 7 + j * 3) % 5 > j ? .8 : .08 }, T(-.94 + i * .125, -.14 + j * .12, 1.71)); OB.booth = OB.booth.done();
  // five little planets for the victory sky
  OB.worlds = [['#c97b4e', '#7d3c26', '#e8b686'], ['#eef4fa', '#7fa8cc', '#ffffff'], ['#6b8a38', '#2f4420', '#e0dcae'], ['#efa9be', '#b8558a', '#ffe6e0'], ['#3c2a2a', '#1a1316', '#ff7a1e']].map((c, k) => { const [a, b, d] = c.map(hex), f = (p, q) => n3(p[0] * q + k * 9, p[1] * q, p[2] * q) * .6 + n3(p[0] * q * 2.2, p[1] * q * 2.2 + 5, p[2] * q * 2.2) * .35; return new Mesh().add(ball(1, 72, 48), { c: a, r: .8 }, RZ(.35), p => { const n = f(p, 1.9); if (k === 4) { const l = Math.max(0, 1 - Math.abs(n) * 9); return { c: mixc(mixc(b, a, cl(.5 + n * 2)), d, l), e: l * .55 }; } return k === 0 || k === 3 ? mixc(mixc(a, b, cl(.5 + Math.sin(p[1] * 9 + n * 6) * .6)), d, cl(n * 1.6)) : mixc(mixc(a, b, cl(n * 2.4 + .3)), d, k === 1 ? ss(.55, .8, Math.abs(p[1])) : cl(f(p, 2.6) * 3 - .2)); }).add(grid(72, 2, (u, v) => { const t = u * TAU, q = 1.45 + v * .42; return [[Math.cos(t) * q, 0, Math.sin(t) * q], [0, 1, 0]]; }), { c: mixc(d, [1, 1, 1], .3), r: .6 }, M(RZ(.35), RX(.2), S(k === 1 || k === 3 ? 1 : 0))).done(); });
  const fish = (x, y, z) => { let f = ellp(x, y, z, .02, 0, 0, .12, .065, .035); f = smin(f, Math.max(ellp(x, y, z, -.15, 0, 0, .065, .085, .012), -sph(x, y, z, -.225, 0, 0, .05)), .02); return smin(f, ellp(x, y, z, .0, .06, 0, .05, .03, .009), .02); };
  OB.fish = new Mesh().add(nets(fish, [-.25, -.12, -.06], [.17, .12, .06], .0085), { c: '#f0b23c', r: .25, m: .85, e: .07, k: 3 }, I, p => { const tail = p[0] < -.1 || p[1] > .062, sc = tail ? .5 + .5 * Math.sin(Math.atan2(p[1], p[0] + .06) * 46) : .5 + .5 * Math.sin(p[0] * 190 + Math.cos(p[1] * 150) * 1.4); return mixc(mixc(hex('#ffd064'), hex('#c97a1e'), ss(.0, .055, p[1])), hex('#a85c12'), sc * (tail ? .55 : .32)); }).add(ball(.011, 8, 6), { c: '#101010', r: .1 }, M(T(.095, .012, 0), S(1, 1, 3.1))).done();
}

/* ---------- targets ---------- */
let cv, PR = {}, tex, shT, shF, FB = null, Wd = 1, Ht = 1, worlds = [], fxA, fxB, Q = 1.6, shells = 14, empty;
function texture(w, h, data, f = gl.LINEAR, wrap = gl.CLAMP_TO_EDGE) { const t = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, t); gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA8, w, h, 0, gl.RGBA, gl.UNSIGNED_BYTE, data); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, f); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, wrap); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, wrap); return t; }
function noiseTex() {
  const N = 256, h = new Float32Array(N * N), lat = (x, y, p, s) => { const X = Math.floor(x), Y = Math.floor(y), f = t => t * t * (3 - 2 * t), u = f(x - X), v = f(y - Y), g = (a, b) => P[P[(a % p + p) % p + s & 255] + (b % p + p) % p & 255] / 255; return mix(mix(g(X, Y), g(X + 1, Y), u), mix(g(X, Y + 1), g(X + 1, Y + 1), u), v); };
  let lo = 9, hi = -9; for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) { let a = 0, m = .5, p = 4; for (let o = 0; o < 6; o++) { a += m * lat(x / N * p, y / N * p, p, o * 31); m *= .54; p *= 2; } h[y * N + x] = a; lo = Math.min(lo, a); hi = Math.max(hi, a); }
  const d = new Uint8Array(N * N * 4), at = (x, y) => (h[(y + N) % N * N + (x + N) % N] - lo) / (hi - lo); for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) { const i = (y * N + x) * 4; d[i] = cl(.5 + (at(x + 1, y) - at(x - 1, y)) * 3.2) * 255; d[i + 1] = cl(.5 + (at(x, y + 1) - at(x, y - 1)) * 3.2) * 255; d[i + 2] = at(x, y) * 255; d[i + 3] = lat(x / 2, y / 2, 128, 77) * 255; }
  tex = texture(N, N, d, gl.LINEAR_MIPMAP_LINEAR, gl.REPEAT); gl.generateMipmap(gl.TEXTURE_2D); const e = gl.getExtension('EXT_texture_filter_anisotropic'); if (e) gl.texParameterf(gl.TEXTURE_2D, e.TEXTURE_MAX_ANISOTROPY_EXT, 4);
}
const target = (w, h) => { const t = texture(w, h, null), f = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, f); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, t, 0); return { t, f, w, h }; };
function resize(w, h) {
  const s = Math.min(Q, window.devicePixelRatio || 1); w = Math.max(2, Math.round(w * s)); h = Math.max(2, Math.round(h * s)); if (FB && w === Wd && h === Ht) return; Wd = cv.width = w; Ht = cv.height = h;
  if (FB) { gl.deleteFramebuffer(FB.ms); gl.deleteRenderbuffer(FB.c); gl.deleteRenderbuffer(FB.d); for (const k of ['a', 'b1', 'b2', 'c1', 'c2']) { gl.deleteTexture(FB[k].t); gl.deleteFramebuffer(FB[k].f); } }
  const sm = Math.min(4, gl.getParameter(gl.MAX_SAMPLES)), ms = gl.createFramebuffer(), c = gl.createRenderbuffer(), d = gl.createRenderbuffer(); gl.bindRenderbuffer(gl.RENDERBUFFER, c); gl.renderbufferStorageMultisample(gl.RENDERBUFFER, sm, gl.RGBA8, w, h); gl.bindRenderbuffer(gl.RENDERBUFFER, d); gl.renderbufferStorageMultisample(gl.RENDERBUFFER, sm, gl.DEPTH_COMPONENT24, w, h);
  gl.bindFramebuffer(gl.FRAMEBUFFER, ms); gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.RENDERBUFFER, c); gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.RENDERBUFFER, d);
  const q = n => Math.max(2, n | 0); FB = { ms, c, d, a: target(w, h), b1: target(q(w / 4), q(h / 4)), b2: target(q(w / 4), q(h / 4)), c1: target(q(w / 12), q(h / 12)), c2: target(q(w / 12), q(h / 12)) };
}
async function init(canvas, prog_) {
  cv = canvas; gl = cv.getContext('webgl2', { antialias: false, alpha: false, powerPreference: 'high-performance' }); if (!gl) throw Error('no webgl2');
  const tick = async v => { prog_(v); await new Promise(r => setTimeout(r, 0)); };
  await tick(.05); PR.main = prog(VS, FS); PR.fur = prog(VS, FS, '#define FUR\n'); PR.glass = prog(VS, FS, '#define GLASS\n'); PR.dep = prog(VS, 'void main(){}'); PR.sky = prog(SKYV, SKYF); PR.fx = prog(FXV, FXF); PR.pad = prog(PADV, PADF); PR.br = prog(QV, BRF); PR.bl = prog(QV, BLF); PR.cp = prog(QV, CPF);
  noiseTex(); empty = gl.createVertexArray(); await tick(.15); makeCat(); makeHats(); await tick(.3); makeObjects(); await tick(.4);
  for (let i = 0; i < 5; i++) { worlds[i] = ground(PL[i], i); await tick(.4 + .12 * (i + 1)); }
  shT = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, shT); gl.texImage2D(gl.TEXTURE_2D, 0, gl.DEPTH_COMPONENT24, 1536, 1536, 0, gl.DEPTH_COMPONENT, gl.UNSIGNED_INT, null); for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE], [gl.TEXTURE_COMPARE_MODE, gl.COMPARE_REF_TO_TEXTURE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
  shF = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, shF); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.TEXTURE_2D, shT, 0); gl.drawBuffers([gl.NONE]);
  fxA = gl.createVertexArray(); fxB = gl.createBuffer(); gl.bindVertexArray(fxA); gl.bindBuffer(gl.ARRAY_BUFFER, fxB); for (const [l, n, o] of [[0, 3, 0], [1, 4, 12], [2, 1, 28]]) { gl.enableVertexAttribArray(l); gl.vertexAttribPointer(l, n, gl.FLOAT, false, 32, o); } gl.bindVertexArray(null);
  for (const p of PL) { for (const k of ['zen', 'hor', 'gnd', 'pc', 'pc2']) p[k] = lin(p[k]); } prog_(1);
}

/* ---------- pose ---------- */
function catParts(s) {                     // returns [mesh, matrix] pairs plus head and glass matrices
  const ph = s.phase * TAU, air = s.air, sl = s.slide, out = [], run = s.lost || s.win > .7 ? 0 : 1 - Math.max(air > 0 ? 1 : 0, sl), sw = Math.sin;
  const by = .735 - sl * .36 + run * .035 * sw(ph * 2 + .6), pitch = run * .055 * sw(ph + .8) + (air > 0 ? .30 - air * .55 : 0) - sl * .03;
  const lz = s.lost || 0, root = s.LM ? s.LM : M(T(0, s.y, 0), s.hurt ? M(T(0, .8, 0), RZ(-s.hurt * TAU), T(0, -.8, 0)) : I), B = M(root, T(0, by, 0), RZ(pitch));
  out.push([CAT.body, B]);
  const leg = (hx, hy, z, off, hind) => {
    const h = xf(M(T(0, by, 0), RZ(pitch)), [hx, hy, 0]); let f = ph + off, tx = h[0] - .30 * Math.cos(f) + (hind ? -.02 : .05), ty = .07 + Math.max(0, sw(f)) * .25, toe = sw(f) > 0 ? -.7 * sw(f) : 0;
    if (air > 0) { const k = sw(Math.min(1, air * 4) * PI / 2) * sw(Math.min(1, (1 - air) * 5) * PI / 2); tx = mix(tx, h[0] + (hind ? -.38 : .40) + (z > 0 ? .06 : -.05), k); ty = mix(ty, h[1] - (hind ? .34 : .24), k); toe = mix(toe, hind ? -1.1 : -.1, k); }
    if (sl) { tx = mix(tx, h[0] + (hind ? -.44 : .52) + (z > 0 ? .05 : -.05), sl); ty = mix(ty, hind ? .1 : .09, sl); toe = mix(toe, hind ? -1.2 : .05, sl); }
    if (s.win > .7) { const k = ss(.7, .9, s.win), bt = (s.win - 1.5) / .536, up_ = s.win > 1.5 && !hind ? Math.max(0, sw(bt * PI + (z > 0 ? 0 : PI))) : 0, fly = s.win < 1.5 ? 1 : 0; tx = mix(tx, h[0] + (fly ? (hind ? -.25 : .3) : .02) + up_ * .34, k); ty = mix(ty, fly ? h[1] - .36 : .07 + up_ * .42, k); toe = mix(toe, fly ? -.5 : up_ * .5, k); }
    if (lz) { const k = ss(0, .5, lz), q = (1 - .75 * ss(1.8, 3.4, lz)), w = lz * 5.5 + off * 1.7; tx = mix(tx, h[0] + (hind ? -.20 : .22) + .26 * q * sw(w), k); ty = mix(ty, h[1] - .44 + .14 * q * Math.cos(w), k); toe = mix(toe, -.5 + .3 * sw(w), k); }
    let dx = tx - h[0], dy = ty - h[1], d = Math.hypot(dx, dy); const A = .31, C = .30, mx = A + C - .005; if (d > mx) { dx *= mx / d; dy *= mx / d; d = mx; } d = Math.max(.12, d);
    const th = Math.atan2(dx, -dy), a = Math.acos(cl((A * A + d * d - C * C) / (2 * A * d), -1, 1)) * (hind ? 1 : -1), kx = h[0] + sw(th + a) * A, ky = h[1] - Math.cos(th + a) * A, ex = h[0] + dx, ey = h[1] + dy, lo = Math.atan2(ex - kx, -(ey - ky));
    out.push([hind ? CAT.upH : CAT.upF, M(root, T(h[0], h[1], z), RZ(th + a))], [CAT.low, M(root, T(kx, ky, z * 1.03), RZ(lo))], [CAT.boot, M(root, T(ex, ey, z * 1.03), RZ(toe))]);
  };
  leg(.36, -.1, .165, 0, 0); leg(.36, -.1, -.165, .9, 0); leg(-.37, -.07, .17, 3.0, 1); leg(-.37, -.07, -.17, 3.8, 1);
  let px = -.56, py = .12, pz = 0, an = 2.5 + sl * .62 + (air > 0 ? .25 : 0), yw = 0; const N = 15;
  for (let i = 0; i < N; i++) { const t = i / N, r = mix(.072, .045, t), l = .066; an -= .135 * (1 - t * .4) * (1 - sl * .8) + .05 * sw(ph - i * .45); yw = .28 * sw(ph * .5 - i * .3) * t; const nx = px + Math.cos(an) * l, ny = py + sw(an) * l, nz = pz + yw * l; out.push([CAT.tail, M(B, T((px + nx) / 2, (py + ny) / 2, (pz + nz) / 2), RZ(an - PI / 2), RX(yw), S(r, l * .95, r))]); px = nx; py = ny; pz = nz; }
  out.push([CAT.tip, M(B, T(px, py, pz), RZ(an - PI / 2), S(.045))]);
  const H = M(B, T(...CAT.hc), T(-.02, -.045, 0), RZ(-pitch * .7 + run * .04 * sw(ph + 2) + .03), RZ((s.meow || 0) * .13), RZ(s.win > 1.5 ? Math.sin((s.win - 1.5) / .536 * PI * 2) * .12 : 0), RY(-.74 + s.hero * .04), RX(.03 * sw(s.time * .9)), S(1.16));
  out.push([CAT.head, H], [CAT.face, H]); if (s.meow > .02) out.push([CAT.mouth, M(H, T(.246, -.094 - .016 * s.meow, 0), S(1.25, .3 + s.meow * 1.0, .85 + s.meow * .25))]); const bl = lz ? ss(2.3, 3.1, lz) : s.hurt ? 1 : Math.max(0, 1 - Math.abs((s.time % 3.4) - 3.3) * 14);
  for (const z of [-1, 1]) { out.push([CAT.eye, M(H, T(.152, .035, z * .091), RY(-z * .36 - .0))]); out.push([CAT.lid, M(H, T(.152, .035, z * .091), RY(-z * .36), RZ(mix(.85, -1.35, bl)))]); }
  return { out, H, B };
}

/* ---------- frame ---------- */
const parts = [], conf = []; let warm = 2, trial = null, hold = 0;
let camH = 1, lastVP = I, slow = 0, frames = 0, tPrev = 0, wgtr = [...Array(150)].map(() => [rnd(), rnd(), rnd(), rnd()]);
const emit = o => { if (parts.length < 800) parts.push({ x: 0, y: 0, z: 0, vx: 0, vy: 0, vz: 0, g: 0, l: .5, L: .5, s: .1, c: [1, 1, 1], a: 1, grow: 0, ...o }); };
function burst(kind, big) { const c = kind === 'J' ? [1, .72, .2] : [.25, .85, .95]; for (let i = 0; i < (big ? 26 : 12); i++) { const a = Math.random() * TAU, v = 1 + Math.random() * 2.6; emit({ x: 0, y: .1, z: 0, vx: Math.cos(a) * v - 1, vy: 1 + Math.random() * 2.8, vz: Math.sin(a) * v, g: -7, l: .5 + Math.random() * .3, L: .8, s: .07 + Math.random() * .07, c, a: 0 }); } }
function drawFx(arr, mode, VP, pt) { if (!arr.length) return; use(PR.fx); U({ uVP: VP, uPx: Ht, uPt: pt ? 1 : 0 }); gl.bindVertexArray(fxA); gl.bindBuffer(gl.ARRAY_BUFFER, fxB); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(arr), gl.DYNAMIC_DRAW); gl.drawArrays(mode, 0, arr.length / 8); }
const draw = (m, mt) => { U({ uM: mt }); gl.bindVertexArray(m.a); gl.drawElements(gl.TRIANGLES, m.n, gl.UNSIGNED_INT, 0); };
/* state: time, dt, p (planet), dist, V (speed), beat (0..1 pulse), hero, notes [{x,ox,kind,st,age,fish:[x]}], cat {y,air,slide,phase,hurt,zoom}, warp, fade, shake, view {lift, side} */
function render(s) {
  const LK = s.look || { hat: 0, suit: [1, 1, 1], glass: [1, 1, 1, 0], trail: [[1, .42, .15], [1, .75, .25], [.25, .8, .9]], flame: [1, .5, .16] }, win = s.win || 0;
  const lost = s.lost || 0, spc = ss(.25, 2.5, lost), up = 9 * ss(.2, 2.2, lost) + 90 * ss(1.1, 3.9, lost), P0 = PL[s.p], pl = lost ? { ...P0, zen: mixc(P0.zen, [.0015, .002, .008], spc), hor: mixc(P0.hor, [.004, .004, .014], spc), gnd: mixc(P0.gnd, [.012, .012, .03], spc), glow: P0.glow.map(v => v * (1 - spc * .8)), fog: P0.fog * (1 + spc * 2) } : P0, asp = Wd / Ht, dt = s.dt, t = s.time;
  camH += (s.hero - camH) * (1 - Math.exp(-dt * 4.5)); const h = camH < .002 ? 0 : camH;
  // camera: side-on tracking shot in play, low three-quarter portrait on the menu
  const fov = asp < 1 ? .92 : .56, wid = s.width, dist = wid / 2 / (Math.tan(fov / 2) * asp), tx = wid * .27;
  const eP = [tx - dist * .30, 1.05 + dist * (asp < 1 ? .15 : .105), dist * .955], aP = [tx, asp < 1 ? 1.5 : 1.25, 0], hd = asp < 1 ? s.view.dist : 8.4;
  const eH = [hd * .60, .95 + Math.sin(t * .35) * .08, hd * .80], aH = [.12, .98, 0]; const e = eP.map((v, i) => mix(v, eH[i], h)), a = aP.map((v, i) => mix(v, aH[i], h)); e[1] += up; a[1] += up; if (s.shake) { e[1] += (Math.random() - .5) * .08 * s.shake; e[0] += (Math.random() - .5) * .08 * s.shake; }
  const sx = mix(asp < 1 ? 0 : 0, s.view.side, h), sy = mix(asp < 1 ? -.06 : -.24, s.view.lift, h), Vw = look(e, a), VP = M(persp(fov, asp, .2, lost ? 420 : 160, sx, sy), Vw); lastVP = VP;
  const iv = invert(VP), sunD = nrm(s.p === 4 ? [.25, .7, .62] : [.15, .78, .6]), SM = M(ortho(7.6, 4.6, .1, 40), look([2.6 + sunD[0] * 18, sunD[1] * 18, sunD[2] * 18], [2.6, 0, -.4]));
  if (win && conf.length < 170 && win < 7) for (let i = 0; i < (win < 1.7 && win > 1.45 ? 24 : 2); i++) conf.push({ x: (Math.random() - .5) * 7, y: win > 1.4 && win < 1.7 ? 1 + Math.random() : 5 + Math.random() * 2, z: (Math.random() - .6) * 5, vx: (Math.random() - .5) * 3, vy: win < 1.7 ? 2 + Math.random() * 5 : -.5, vz: (Math.random() - .5) * 3, a: Math.random() * 6, b: Math.random() * 6, s: .045 + Math.random() * .04, c: [[1, .72, .2], [.25, .85, .95], [1, .35, .55], [.55, .85, .35], [.95, .93, .9]][Math.random() * 5 | 0] }); if (!win) conf.length = 0;
  const away_ = Math.max(0, lost - 1.5), gone = 3.1 * away_ ** 2.6, vd = nrm(sub(a, e)), cp = [tx * .9 * ss(.2, 2.4, lost) + vd[0] * gone + gone * .075, s.cat.y + up + 1.1 * ss(0, 2.2, lost) + vd[1] * gone + gone * .085, vd[2] * gone];
  const LM = lost ? M(T(...cp), T(0, .8, 0), RZ(.55 * lost + .32 * lost * ss(.5, 2, lost)), RX(.5 * Math.sin(lost * .9) + .25 * lost * ss(1, 3, lost)), RY(.3 * lost), T(0, -.8, 0)) : null;
  let WM = null; if (win) { const fl = cl((win - .75) / .75), jy = Math.sin(fl * PI) * 2.1, spin = win > 2.6 ? ss(0, .5, (win - 2.6) % 2.144) * TAU * (Math.floor((win - 2.6) / 2.144) % 2 ? -1 : 1) : 0, hop = win > 1.5 ? Math.abs(Math.sin((win - 1.5) / .536 * PI)) * .2 : 0; WM = M(T(0, jy + hop, 0), T(0, .8, 0), RZ(ss(0, 1, fl) * TAU), T(0, -.8, 0), RY(spin)); }
  const C = catParts({ ...s.cat, hero: h, time: t, lost, win, LM: LM || WM }), ob = [], beams = [];
  for (const n of s.notes) { if (n.ox < -9 || n.ox > wid + 12) continue;
    const v = n.v; if (!v) continue;
    if (v === 'arch') { const c = Math.max(2, Math.round(n.len / .72)); for (let i = 0; i <= c; i++) { const x = n.x + .25 + (n.len + .1) * i / c; if (x > -8 && x < wid + 11) ob.push([OB.arch, M(T(x, 0, 0), S(1, 1 + s.beat * .012, 1))]); } for (const f of n.fish) ob.push([OB.fish, M(T(f[0], f[1], 0), RY(t * 2.2 + f[0] * 2), S(1.15))]); continue; }
    if (v === 'roller' || v === 'flyer') { const u = s.boss && s.boss.out < .5 ? ss(wid * .5, wid * 1.05, n.ox) : 0, z = -6.5 * u, y = 2.6 * u * (2 - u) * .8, q = n.st === 2 ? Math.max(0, n.age) : 0; ob.push([OB[v], v === 'roller' ? M(T(n.ox + q * 3, .5 + y + Math.max(0, q * 5 - q * q * 9), z - q * 2), RZ(n.ox * 2 + t * 2), RY(.25)) : M(T(n.ox, 1.68 + y * .6 + Math.sin(t * 5 + n.seed) * .03, z), RY(t * 4), RX(.25), S(1.05))]); for (const f of n.fish) ob.push([OB.fish, M(T(f[0], f[1], 0), RY(t * 2.2 + f[0] * 2), S(1.15))]); continue; }
    if (n.kind === 'J') { const q = n.st === 2 ? Math.max(0, n.age) : 0, by = q * 4 - q * q * 9, m = M(T(n.ox + q * 3, Math.max(0, by), -q * 2.4), RZ(-q * 6 * (by > 0 ? 1 : .4)), RY(v === 'tower' ? .2 : v === 'drum' ? n.seed : v === 'machine' || v === 'deck' ? .1 : .16), S(1, 1 + s.beat * .035, 1)); ob.push([OB[v], m]); if (v === 'deck') ob.push([OB.disc, M(m, OB.tilt, T(-.1, .078, 0), RY(-t * 3.5))]); }
    else { const fly = v === 'saucer', hit = n.st === 2 ? Math.sin(Math.max(0, n.age) * 9) * .5 * Math.exp(-Math.max(0, n.age) * 2) : 0, w = Math.sin(t * 1.4 + n.seed) * .015 + hit, r = M(T(n.ox, 9, 0), RZ(w));
      const turn = v === 'ball' ? t * .8 + n.seed : v === 'mic' ? t * .4 : fly ? t * 1.2 : v === 'phones' ? .35 * Math.sin(t * .7 + n.seed) : v === 'gong' ? .3 + .12 * Math.sin(t * 2 + n.seed) : .12;
      const m = fly ? M(T(n.ox, 1.7 + Math.sin(t * 2.4 + n.seed) * .05, 0), RZ(.06 * Math.sin(t * 1.7 + n.seed) + hit), RY(turn)) : M(r, T(0, -7.33, 0), RY(turn)); ob.push([OB[v], m]); if (!fly) ob.push([OB.cable, M(r, T(0, -6.8, 0), (q => S(q, lost ? 9 : 1, q))(1 - ss(.25, 1.1, lost)))]);
      const beam = (x, y, a, b, c, al) => { const A = xf(m, [x, y, 0]); for (const q of [[-a, 0, 1], [a, 0, 1], [b, 1, 0], [-a, 0, 1], [b, 1, 0], [-b, 1, 0]]) beams.push(A[0] + q[0], q[1] ? .04 : A[1], A[2], c[0] * al * q[2], c[1] * al * q[2], c[2] * al * q[2], 0, 0); };
      if (v === 'lights') { beam(-.48, -.4, .13, .3, [1, .4, .2], .5); beam(0, -.4, .13, .3, [1, .8, .45], .5); beam(.48, -.4, .13, .3, [.3, .8, 1], .5); } if (fly) beam(0, -.38, .18, .5, [.4, .9, 1], .4); }
    for (const f of n.fish) ob.push([OB.fish, M(T(f[0], f[1] + Math.sin(t * 3 + f[0]) * .03, 0), RY(t * 2.2 + f[0] * 2), S(1.15))]); }
  if (s.boss) { const b = s.boss, k = b.in, bx = wid * (asp < 1 ? .80 : .74), sw_ = Math.sin(t * 1.1) * .25, hitk = b.hit, by = 2.5 + (1 - k) * 12 + s.beat * .14 + Math.sin(t * 1.7) * .15 - b.out * b.out * 9, B0 = M(T(bx + sw_ + (hitk ? Math.sin(t * 60) * .12 * hitk : 0), by, -7.6), RY(-.28 + Math.sin(t * .8) * .08), RZ(b.out * 1.2 + hitk * .1), S(1.12));
    ob.push([OB.booth, B0], [OB.boss, M(B0, T(0, .05 + s.beat * .1, 0), RZ(Math.sin(t * 2.2) * .05), S(1 + s.beat * .02, 1 - s.beat * .03, 1))]);
    for (const q of [-1, 1]) { const th = q < 0 ? b.throwJ : b.throwS; ob.push([OB.arm, M(B0, T(q * .95, .95, .2), RY(q * .35), RX(-.25 - th * 1.5 + (1 - th) * .22 * Math.sin(t * 9 + q * 2)))]); }
    if (b.out > 0 && b.out < 1.2 && Math.random() < .8) for (let i = 0; i < 6; i++) emit({ x: bx + (Math.random() - .5) * 3, y: by + 1 + (Math.random() - .5) * 2.4, z: -6.4, vx: (Math.random() - .5) * 7, vy: Math.random() * 6, vz: 2, g: -6, l: .9, L: .9, s: .32, grow: .3, c: [[1, .5, .15], [1, .3, .8], [1, .85, .4]][i % 3], a: 0 });
    for (const z of b.bolts) { const u = z, p = [mix(.5, bx, u), mix(1, 3.2, u) + Math.sin(u * PI) * 1.6, mix(0, -6.2, u)]; for (let i = 0; i < 2; i++) emit({ x: p[0], y: p[1], z: p[2], vx: 0, vy: 0, vz: 0, l: .22, L: .22, s: .22, grow: -.4, c: i ? [1, 1, 1] : [.35, .9, 1], a: 0 }); } }
  const sh = { uSunD: sunD, uSunC: pl.sun, uZen: pl.zen, uHor: pl.hor, uGnd: pl.gnd, uGlowD: nrm([.55, .13, -.82]), uGlowC: pl.glow, uEye: e, uFog: pl.fog, uExp: [.64, .47, .68, .57, .9][s.p], uT: t, uTex: 0, uSh: 1, uVP: VP, uSM: SM, uOpt: pl.opt, uCat: [.05, s.cat.y + .6, 0], uTint: [1, 1, 1], uBeat: s.beat, uLavaC: [2.3, .50, .05], uShells: shells, uVw: Vw, uSuit: LK.suit, uTintG: LK.glass };
  const off = ((s.dist % L) + L) % L, tiles = []; for (let i = -1; i < 3; i++) { const x = i * L - off; if (x < 100 && x + L > -70) tiles.push(T(x, 0, 0)); }
  gl.disable(gl.BLEND); gl.enable(gl.DEPTH_TEST); gl.depthMask(true); gl.depthFunc(gl.LEQUAL);
  gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, null); gl.bindFramebuffer(gl.FRAMEBUFFER, shF); gl.viewport(0, 0, 1536, 1536); gl.clear(gl.DEPTH_BUFFER_BIT); use(PR.dep); U({ uVP: SM, uSM: SM });
  for (const [m, x] of C.out) draw(m, x); for (const [m, x] of ob) draw(m, x);
  gl.bindFramebuffer(gl.FRAMEBUFFER, FB.ms); gl.viewport(0, 0, Wd, Ht); gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
  gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, shT); gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, tex);
  use(PR.main); U(sh); if (lost) U({ uFog: .0006 }); for (const [m, x] of C.out) draw(m, x); if (lost) U({ uFog: pl.fog }); if (win > 1.6) { U({ uFog: .0008 }); for (let i = 0; i < 5; i++) { const k = ss(0, .7, win - 1.9 - i * .268), o = i - 2, D = 27, px = -.6 * D + .8 * o * 3.0, pz = -.8 * D - .6 * o * 3.0; if (k > 0) draw(OB.worlds[i], M(T(px, mix(-3, asp < 1 ? 17.2 - o * o * .45 : 9.2 - o * o * .2, k) + Math.sin(t * 1.3 + i) * .15, pz), RY(t * .5 + i), S((asp < 1 ? 1.15 : .95) * k))); } U({ uFog: pl.fog }); } for (const [m, x] of ob) draw(m, x); for (const x of tiles) draw(worlds[s.p], x);
  use(PR.sky); U({ ...sh, uIV: iv, uPl: nrm(asp < 1 ? [.50, .33, -1] : [.62, .245, -1]), uPlR: asp < 1 ? .125 : .088, uPlC: pl.pc, uPlC2: pl.pc2, uStar: mix(pl.star, 1, spc), uCloud: pl.cloud * (1 - spc), uSpace: spc, uRidge: [pl.ridge, 0, 0] }); gl.bindVertexArray(empty); gl.drawArrays(gl.TRIANGLES, 0, 3);
  use(PR.fur); U(sh); U({ uM: C.H }); if (lost) U({ uFog: .0006 }); gl.bindVertexArray(CAT.head.a); gl.drawElementsInstanced(gl.TRIANGLES, CAT.head.n, gl.UNSIGNED_INT, 0, shells);
  gl.enable(gl.BLEND); gl.depthMask(false); gl.blendFuncSeparate(gl.ONE, gl.ONE_MINUS_SRC_ALPHA, gl.ZERO, gl.ONE);
  if (h < .6 && !lost && !win) { use(PR.pad); U({ uVP: VP }); gl.bindVertexArray(empty); gl.disable(gl.DEPTH_TEST); const P_ = (x, r, c, al, ring, dir = 1) => { U({ uPos: [x, .03, 0, r], uCol: [...c, al], uRing: ring, uDir: dir, uLen: 0, uFill: 0 }); gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4); }, Yc = [1, .74, .16], Bc = [.2, .84, .95]; gl.enable(gl.DEPTH_TEST);
    for (const n of s.notes) { const c = n.kind === 'J' ? Yc : Bc; if (n.len && n.x + n.len > -3 && n.x < wid + 6 && (n.st === 0 || n.fill > 0 && n.fill < 1)) { const w = .46, L_ = n.len / 2 / w; U({ uPos: [n.x + n.len / 2, .03, 0, w], uCol: [...Bc, .95], uRing: 0, uDir: -1, uLen: L_, uFill: n.fill || 0 }); gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4); } else if (n.st === 0 && n.x > -3 && n.x < wid + 6) P_(n.x, .46, c, .95, 0, n.kind === 'J' ? 1 : -1); if (n.st === 1 && n.hit < .35) P_(0, .5 + n.hit * 3.4, c, 1 - n.hit / .35, 1); } P_(0, .6 * (1 + s.beat * .12), [1, 1, 1], .9 * (1 - h), 1); }
  use(PR.glass); U(sh); draw(CAT.glass, C.B);
  if (LK.hat) { const hm = M(C.B, T(CAT.hc[0] + .02, CAT.hc[1] + .405, 0), RZ(-.05), S(LK.hat === 1 ? 1.15 : 1.25)); gl.disable(gl.BLEND); gl.depthMask(true); use(PR.main); U(sh); if (lost) U({ uFog: .0006 }); draw(HATS[LK.hat], hm); if (LK.hat === 3) draw(HATS.prop, M(hm, T(0, .245, 0), RY(t * (lost ? 2 : 14)))); gl.enable(gl.BLEND); gl.depthMask(false); gl.blendFuncSeparate(gl.ONE, gl.ONE_MINUS_SRC_ALPHA, gl.ZERO, gl.ONE); }
  // particles
  const soft = [], add = [], K = s.cat, V = s.V, put = (A, x, y, z, c, al, z_) => A.push(x, y, z, c[0], c[1], c[2], al, z_), dust = [[.72, .46, .30], [.92, .95, .98], [.62, .58, .40], [.95, .68, .76], [.35, .24, .22]][s.p];
  if (!s.still) { const ph = (s.cat.phase * 2) % 1; if (!K.air && Math.random() < dt * (K.slide ? 90 : 34)) emit({ x: (K.slide ? -.1 : -.35) + Math.random() * .4, y: .05, z: (Math.random() - .5) * .35, vx: -V * .75 + Math.random() * .5, vy: .35 + Math.random() * .7, vz: (Math.random() - .5) * .7, l: .6, L: .6, s: .16, grow: .7, c: dust, a: .34 });
    if (K.air || K.zoom) for (const z of [-.09, .09]) for (let i = 0; i < 2; i++) { const q = xf(C.B, [-.5, .33, z]); emit({ x: q[0], y: q[1], z: q[2], vx: -3.2 - Math.random() * 2, vy: -.6 + Math.random() * .4, vz: (Math.random() - .5) * .3, l: .2, L: .2, s: .2, grow: -.4, c: LK.flame, a: 0 }); } }
  if (lost && lost < 2.6 && Math.random() < dt * 26) { const q = xf(C.B, [-.45, .36, (Math.random() - .5) * .2]); emit({ x: q[0], y: q[1], z: q[2], vx: (Math.random() - .5) * 1.2, vy: (Math.random() - .6) * 1.2, vz: (Math.random() - .5), l: 1, L: 1, s: .1, grow: .35, c: [.9, .95, 1], a: .3 }); }
  for (let i = parts.length; i--;) { const q = parts[i]; q.l -= dt; if (q.l <= 0) { parts.splice(i, 1); continue; } q.x += q.vx * dt; q.y += q.vy * dt; q.z += q.vz * dt; q.vy += q.g * dt; if (q.y < .03 && q.g) { q.y = .03; q.vy *= -.35; } const f = q.l / q.L, sz = q.s + q.grow * (q.L - q.l); if (q.a) put(soft, q.x, q.y, q.z, q.c.map(v => v * f * q.a), f * q.a, sz * 2.2); else put(add, q.x, q.y, q.z, q.c.map(v => v * f), 0, Math.max(.02, sz) * 1.6); }
  if (lost < 1.2) wgtr.forEach((w, i) => { const sp = [.5, 1, .25, .2, .6][s.p], z = 3.5 - w[2] * 11, fall = s.p === 1 ? t * .7 : s.p === 4 ? -t * .8 : Math.sin(t * .4 + i) * .15, x = ((w[0] * 22 - s.dist - t * sp + Math.sin(t + i) * .3) % 22 + 22) % 22 - 7, y = ((w[1] * 7 - fall) % 7 + 7) % 7; const c = [[1, .8, .6], [1, 1, 1], [1, .95, .6], [1, .85, .9], [1, .45, .12]][s.p], al = .16 + w[3] * .45; if (s.p === 4 || s.p === 2) put(add, x, y, z, c.map(v => v * al * (.6 + .4 * Math.sin(t * 3 + i * 2))), 0, .05 + w[3] * .05); else if (s.p !== 1 && i % 2) return; else put(soft, x, y, z, c.map(v => v * al), al, s.p === 1 ? .05 + w[3] * .05 : .03); });
  let glint = null; if (lost > 4.15 && lost < 5.1) { const k = Math.sin((lost - 4.15) / .95 * PI) ** 2, d = Math.hypot(cp[0] - e[0], cp[1] - e[1], cp[2] - e[2]); glint = [cp[0], cp[1] + .7, cp[2], k, d]; put(add, cp[0], cp[1] + .7, cp[2], [k * .9, k * .95, k], 0, d * .09 * k + .01); put(add, cp[0], cp[1] + .7, cp[2], [k, k, k], 0, d * .022 * k + .01); }
  drawFx(soft, gl.POINTS, VP, 1); gl.blendFuncSeparate(gl.ONE, gl.ONE, gl.ONE, gl.ONE);
  for (let i = 7; i < add.length; i += 8) add[i - 1] = .12; drawFx(add, gl.POINTS, VP, 1);
  if (glint) { const [X, Y, Z, k, d] = glint, L_ = d * .085 * k, w = d * .0022, tri3 = (ax, ay, bx, by, cx, cy) => { for (const [u, v, l] of [[ax, ay, 0], [bx, by, 1], [cx, cy, 1]]) beams.push(X + u, Y + v, Z, k * l, k * l, k * l, 0, 0); }; for (const [u, v] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) tri3(u * L_, v * L_, v * w, u * w, -v * w, -u * w); }
  if (win > 1.5 && win < 9 && Math.random() < dt * 2.2) { const o = (Math.random() - .5) * 12, x = -.6 * 24 + .8 * o, z = -.8 * 24 - .6 * o, y = 7 + Math.random() * 6, c = [[1, .7, .25], [.35, .85, 1], [1, .4, .7], [.6, 1, .5]][Math.random() * 4 | 0]; for (let i = 0; i < 46; i++) { const a = Math.random() * TAU, q = Math.acos(2 * Math.random() - 1), v = 4 + Math.random() * 1.5; emit({ x, y, z, vx: Math.cos(a) * Math.sin(q) * v, vy: Math.cos(q) * v, vz: Math.sin(a) * Math.sin(q) * v, g: -2.5, l: 1.1, L: 1.1, s: .3, grow: -.1, c, a: 0 }); } }
  if (conf.length) { const cf = []; for (let i = conf.length; i--;) { const q = conf[i]; q.vy += (-1.1 - q.vy) * dt * 1.8; q.vx *= 1 - dt; q.vz *= 1 - dt; q.x += (q.vx + Math.sin(q.a) * .5) * dt; q.y += q.vy * dt; q.z += q.vz * dt; q.a += dt * 3.2; q.b += dt * 5; if (q.y < .02) { conf.splice(i, 1); continue; } const ca = Math.cos(q.a) * q.s, sa = Math.sin(q.a) * q.s, cb = Math.cos(q.b) * q.s * 1.5, sb = Math.sin(q.b) * q.s * 1.5, l = .6 + .4 * Math.abs(Math.cos(q.b)), C4 = [[-ca, -cb, -sa - sb], [ca, -cb, sa - sb], [ca, cb, sa + sb], [-ca, cb, -sa + sb]]; for (const j of [0, 1, 2, 0, 2, 3]) cf.push(q.x + C4[j][0], q.y + C4[j][1], q.z + C4[j][2], q.c[0] * l, q.c[1] * l, q.c[2] * l, 1, 0); } gl.blendFuncSeparate(gl.ONE, gl.ONE_MINUS_SRC_ALPHA, gl.ZERO, gl.ONE); drawFx(cf, gl.TRIANGLES, VP, 0); gl.blendFuncSeparate(gl.ONE, gl.ONE, gl.ONE, gl.ONE); }
  drawFx(beams, gl.TRIANGLES, VP, 0);
  if (K.zoom) { const r = [], q0 = xf(C.B, [-.45, .3, 0]);LK.trail.forEach((c, k) => { let pv; for (let i = 0; i <= 26; i++) { const f = i / 26, x = q0[0] - f * 4.2, y = q0[1] + (1 - k) * .09 + Math.sin(f * 7 - t * 15 + k) * .05 * f, w = .032 * (1 - f * .5), A = (1 - f) ** 1.5 * .8 * K.zoom; if (pv) { const v = (X, Y, al) => r.push(X, Y, q0[2], c[0] * al, c[1] * al, c[2] * al, al * .25, 0); v(pv[0], pv[1] - pv[2], pv[3]); v(pv[0], pv[1] + pv[2], pv[3]); v(x, y - w, A); v(x, y - w, A); v(pv[0], pv[1] + pv[2], pv[3]); v(x, y + w, A); } pv = [x, y, w, A]; } }); drawFx(r, gl.TRIANGLES, VP, 0); }
  // resolve, bloom, composite
  gl.disable(gl.BLEND); gl.disable(gl.DEPTH_TEST); gl.depthMask(true); gl.bindFramebuffer(gl.READ_FRAMEBUFFER, FB.ms); gl.bindFramebuffer(gl.DRAW_FRAMEBUFFER, FB.a.f); gl.blitFramebuffer(0, 0, Wd, Ht, 0, 0, Wd, Ht, gl.COLOR_BUFFER_BIT, gl.NEAREST);
  gl.bindVertexArray(empty); const pass = (pr, src, dst, u) => { gl.bindFramebuffer(gl.FRAMEBUFFER, dst ? dst.f : null); gl.viewport(0, 0, dst ? dst.w : Wd, dst ? dst.h : Ht); use(pr); gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, src.t); U({ uA: 0, ...u }); gl.drawArrays(gl.TRIANGLES, 0, 3); };
  pass(PR.br, FB.a, FB.b1, { uD: [2 / Wd, 2 / Ht] }); for (let i = 0; i < 2; i++) { pass(PR.bl, FB.b1, FB.b2, { uD: [1 / FB.b1.w, 0] }); pass(PR.bl, FB.b2, FB.b1, { uD: [0, 1 / FB.b1.h] }); } pass(PR.bl, FB.b1, FB.c1, { uD: [1 / FB.c1.w, 0] }); pass(PR.bl, FB.c1, FB.c2, { uD: [0, 1 / FB.c1.h] }); pass(PR.bl, FB.c2, FB.c1, { uD: [1 / FB.c1.w, 0] }); pass(PR.bl, FB.c1, FB.c2, { uD: [0, 1 / FB.c1.h] });
  gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, FB.b1.t); gl.activeTexture(gl.TEXTURE2); gl.bindTexture(gl.TEXTURE_2D, FB.c2.t);
  pass(PR.cp, FB.a, null, { uB: 1, uC: 2, uWarp: s.warp, uFade: PL[s.p].hor.map(v => Math.min(1, v ** .4545 * 1.03)), uHurt: s.shake || 0, uT: t % 10 }); gl.activeTexture(gl.TEXTURE2); gl.bindTexture(gl.TEXTURE_2D, null);
  // keep it smooth: drop resolution and fur layers when frames run long
  const now = performance.now(), d = now - tPrev; tPrev = now; if (d < 500 && api.auto) { slow += d; if (++frames === 50) { const avg = slow / 50, top = Math.min(Q, window.devicePixelRatio || 1); slow = frames = 0;
    if (warm) warm--;                      // ignore the busy moments after loading or a change
    else if (trial) { if (avg > trial.avg * .9) { Q = trial.Q; shells = trial.shells; api.dirty = true; hold = avg * 1.35; } trial = null; warm = 1; } // it was a capped screen (battery saver), not a slow one: restore the detail
    else if (avg > 23 && avg > hold && Q > 1) { trial = { avg, Q, shells }; Q = Math.max(1, top * .8); shells = Math.max(8, shells - 3); warm = 1; api.dirty = true; } } }
}
function invert(m) { const o = new Float32Array(16), a = [...Array(4)].map((_, r) => [...Array(8)].map((_, c) => c < 4 ? m[c * 4 + r] : c - 4 === r ? 1 : 0)); for (let i = 0; i < 4; i++) { let p = i; for (let r = i; r < 4; r++) if (Math.abs(a[r][i]) > Math.abs(a[p][i])) p = r;[a[i], a[p]] = [a[p], a[i]]; const d = a[i][i]; for (let c = 0; c < 8; c++) a[i][c] /= d; for (let r = 0; r < 4; r++) if (r !== i) { const f = a[r][i]; for (let c = 0; c < 8; c++) a[r][c] -= f * a[i][c]; } } for (let r = 0; r < 4; r++) for (let c = 0; c < 4; c++) o[c * 4 + r] = a[r][c + 4]; return o; }
const project = p => { const m = lastVP, w = m[3] * p[0] + m[7] * p[1] + m[11] * p[2] + m[15], q = xf(m, p); return [q[0] / w * .5 + .5, .5 - q[1] / w * .5]; };
const api = { noise: n3, init, render, resize, burst, project, auto: true, dirty: false, setQ(q, s) { Q = q; shells = s; } };
return api;
})();
