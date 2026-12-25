module

public import MinimalityExtra
public import MinimalityExtra.RobustCriterion
public import MinimalityExtra.NearCover
public import MinimalityExtra.RigidAtView

/-!
# First-order rigidity of a polytope at the views of a triangle

`v` is a list of `nv` integer points, the vertices of a solid. A *row* is a direction `c` and a vertex `P`. At the view `u` it stands for the
screen direction `m = c × u`. If `P` is extreme in the direction `m`, and a second direction `e × u` separates `P` from all other extreme
vertices, then a motion `(ω, τ)` with `0 < m · (ω × P + τ)` moves all extreme vertices outward for a direction close to `m` (`exists_outward`).

A solid can have *side rows* `(n, P)` in addition (`sd`): a motion with `0 < n · (ω × P + τ)` counts as moving outward at each view orthogonal
to `n`, whatever the other vertices do. `Rigid v sd u` says that each nonzero motion moves outward at the view `u`, in one of the two ways.
Without side rows this is `RigidAt`. As `(c × u) × n = 0` if `c` and `u` are orthogonal to `n`, a side row is used as a row with a direction `c`
orthogonal to `n`.

A certificate has loads `≥ 0` on the rows for each corner `a_i` of a triangle of views, with `∑ load · c = κ a_i`. At `u = ∑ s_i a_i` the
loads are combined with the weights `s_i`. The sum of `load · m` is zero, so `τ` cancels, and the sum of `load · m · (ω × P)` is
`∑ s_i s_j F_ij · ω` over the pairs `i ≤ j`. The checker `certOK` tests that `F_ij · ω ≥ 0` for all axes `ω` of an octant, and `> 0` for
one pair of corners with positive weights. So some row has `0 < m · (ω × P + τ)`.

The support of `u`, that is the corners with positive weight, is part of the test: at a view on an edge or at a corner of the triangle a face can
be edge-on, and then the vertex of a row may be no end point of the shadow of this face. A side row is valid only at supports orthogonal to `n`.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace

namespace RigidCells

open Robust MinimalityExtra MinimalityExtra.NearCover

/-! ### Integer vectors -/

def toR (a : V3) : ℝ³ := !₂[(a.1 : ℝ), a.2.1, a.2.2]
/-- The product of an integer vector and a real vector. -/
def ip (f : V3) (u : ℝ³) : ℝ := f.1 * u 0 + f.2.1 * u 1 + f.2.2 * u 2

def cr (a b : V3) : V3 := (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)
def sub (a b : V3) : V3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
def add3 (a b : V3) : V3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def smul3 (k : ℤ) (a : V3) : V3 := (k * a.1, k * a.2.1, k * a.2.2)
def veq (a b : V3) : Bool := decide (a.1 = b.1) && decide (a.2.1 = b.2.1) && decide (a.2.2 = b.2.2)

theorem veq_eq {a b : V3} (h : veq a b = true) : a = b := by
  simp only [veq, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)

/-- The corners of a triangle of views. -/
abbrev Tri := V3 × V3 × V3
/-- The corners with positive weight. -/
abbrev Msk := Bool × Bool × Bool

noncomputable def pt (T : Tri) (p q r : ℝ) : ℝ³ := p • toR T.1 + q • toR T.2.1 + r • toR T.2.2

def Wt (b : Bool) (s : ℝ) : Prop := if b then 0 < s else s = 0

theorem ip_pt (f : V3) (T : Tri) (p q r : ℝ) :
    ip f (pt T p q r) = p * (dot T.1 f : ℤ) + q * (dot T.2.1 f : ℤ) + r * (dot T.2.2 f : ℤ) := by
  simp [ip, pt, toR, dot]; ring

theorem inner_cross_sub (c a b : V3) (u : ℝ³) : ⟪cross (toR c) u, toR a⟫ - ⟪cross (toR c) u, toR b⟫ = ip (cr (sub a b) c) u := by
  simp only [inner3]; simp [cross, toR, ip, cr, sub]; ring

theorem inner_cross_self (c u : ℝ³) : ⟪cross c u, u⟫ = 0 := by
  simp only [inner3]; simp [cross]; ring

/-! ### Signs of a linear form on the views with a given support -/

def ge0 (b : Bool) (a f : V3) : Bool := !b || decide (0 ≤ dot a f)
def gt0 (b : Bool) (a f : V3) : Bool := b && decide (0 < dot a f)
def nnOn (T : Tri) (m : Msk) (f : V3) : Bool := ge0 m.1 T.1 f && ge0 m.2.1 T.2.1 f && ge0 m.2.2 T.2.2 f
def posOn (T : Tri) (m : Msk) (f : V3) : Bool := nnOn T m f && (gt0 m.1 T.1 f || gt0 m.2.1 T.2.1 f || gt0 m.2.2 T.2.2 f)

theorem ge0_mul {b : Bool} {a f : V3} (h : ge0 b a f = true) {s : ℝ} (hs : Wt b s) : 0 ≤ s * (dot a f : ℤ) := by
  cases b
  · have : s = 0 := hs
    simp [this]
  · have h1 : 0 < s := hs
    have h2 : 0 ≤ dot a f := by simpa [ge0] using h
    have h3 : (0 : ℝ) ≤ (dot a f : ℤ) := by exact_mod_cast h2
    positivity

theorem gt0_mul {b : Bool} {a f : V3} (h : gt0 b a f = true) {s : ℝ} (hs : Wt b s) : 0 < s * (dot a f : ℤ) := by
  cases b
  · simp [gt0] at h
  · have h1 : 0 < s := hs
    have h2 : 0 < dot a f := by simpa [gt0] using h
    have h3 : (0 : ℝ) < (dot a f : ℤ) := by exact_mod_cast h2
    positivity

theorem nnOn_ip {T : Tri} {m : Msk} {f : V3} (h : nnOn T m f = true) {p q r : ℝ} (hp : Wt m.1 p) (hq : Wt m.2.1 q)
    (hr : Wt m.2.2 r) : 0 ≤ ip f (pt T p q r) := by
  simp only [nnOn, Bool.and_eq_true] at h
  rw [ip_pt]
  linarith [ge0_mul h.1.1 hp, ge0_mul h.1.2 hq, ge0_mul h.2 hr]

theorem posOn_ip {T : Tri} {m : Msk} {f : V3} (h : posOn T m f = true) {p q r : ℝ} (hp : Wt m.1 p) (hq : Wt m.2.1 q)
    (hr : Wt m.2.2 r) : 0 < ip f (pt T p q r) := by
  simp only [posOn, nnOn, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have k1 := ge0_mul h1 hp
  have k2 := ge0_mul h2 hq
  have k3 := ge0_mul h3 hr
  rw [ip_pt]
  rcases h4 with (h4 | h4) | h4
  · linarith [gt0_mul h4 hp]
  · linarith [gt0_mul h4 hq]
  · linarith [gt0_mul h4 hr]

/-! ### From one row to all extreme points -/

/-- If the vertex `p` moves outward in the direction `m`, and each other vertex moves outward too, or is lower than `p`, or has the same height
as `p` and is lower in the direction `m'`, then all extreme vertices move outward for a direction close to `m`. -/
theorem exists_outward {ι : Type*} [Finite ι] {v : ι → ℝ³} {u m m' ω τ : ℝ³} {p : ι} (hm : ⟪m, u⟫ = 0) (hm' : ⟪m', u⟫ = 0)
    (h : ∀ j, 0 < ⟪m, cross ω (v j) + τ⟫ ∨ ⟪m, v j⟫ < ⟪m, v p⟫ ∨ (⟪m, v j⟫ = ⟪m, v p⟫ ∧ ⟪m', v j⟫ < ⟪m', v p⟫)) :
    ∃ n : ℝ³, ⟪n, u⟫ = 0 ∧ ∀ i, (∀ j, ⟪n, v j⟫ ≤ ⟪n, v i⟫) → 0 < ⟪n, cross ω (v i) + τ⟫ := by
  have lim : ∀ x : ℝ³, Tendsto (fun ε : ℝ => ⟪m + ε • m', x⟫) (𝓝[>] 0) (𝓝 ⟪m, x⟫) := by
    intro x
    have h1 : Continuous fun ε : ℝ => ⟪m + ε • m', x⟫ := by fun_prop
    have h2 := h1.tendsto 0
    simp only [zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j, 0 < ⟪m + ε • m', cross ω (v j) + τ⟫ ∨ ⟪m + ε • m', v j⟫ < ⟪m + ε • m', v p⟫ := by
    rw [eventually_all]
    intro j
    rcases h j with h | h | ⟨h, h'⟩
    · exact ((lim _).eventually (lt_mem_nhds h)).mono fun _ h => Or.inl h
    · exact ((lim _).eventually_lt (lim _) h).mono fun _ h => Or.inr h
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      right
      have h1 : ε * ⟪m', v j⟫ < ε * ⟪m', v p⟫ := mul_lt_mul_of_pos_left h' hε
      simp only [inner_add_left, real_inner_smul_left]
      linarith
  obtain ⟨ε, hε⟩ := ev.exists
  refine ⟨m + ε • m', by simp [inner_add_left, real_inner_smul_left, hm, hm'], fun i hi => ?_⟩
  exact (hε i).resolve_right (not_lt.2 (hi p))

variable {nv : ℕ} {v : Fin nv → V3} {sd : List (V3 × Fin nv)}

/-- A row: the direction `c`, the number of the vertex, and candidates for the second direction `e`. The number of vertices is 7 if it is not given. -/
structure Rw (nv : ℕ := 7) where
  (c : V3)
  (p : Fin nv)
  (es : List V3)

/-- The vertex of the row is extreme alone, except for the vertices in `sk`. -/
def rowOK (v : Fin nv → V3) (sk : List (Fin nv)) (T : Tri) (m : Msk) (r : Rw nv) : Bool :=
  r.es.any fun e => (List.finRange nv).all fun j => decide (j = r.p) || sk.any (fun k => decide (j = k)) ||
    fv (sub (v r.p) (v j)) fun d => fv (cr d r.c) fun f =>
      posOn T m f || (nnOn T m f && nnOn T m (neg f) && posOn T m (cr d e))

/-- The motion `(ω, τ)` moves the vertex `P` outward. -/
noncomputable def val (c P : V3) (u ω τ : ℝ³) : ℝ := ⟪cross (toR c) u, cross ω (toR P) + τ⟫

def Out (v : Fin nv → V3) (u ω τ : ℝ³) : Prop :=
  ∃ n : ℝ³, ⟪n, u⟫ = 0 ∧ ∀ i, (∀ j, ⟪n, toR (v j)⟫ ≤ ⟪n, toR (v i)⟫) → 0 < ⟪n, cross ω (toR (v i)) + τ⟫

theorem ip_neg (f : V3) (u : ℝ³) : ip (neg f) u = - ip f u := by simp [ip, neg]; ring

theorem rowOK_out {sk : List (Fin nv)} {T : Tri} {m : Msk} {r : Rw nv} (h : rowOK v sk T m r = true) {p q s : ℝ} (hp : Wt m.1 p)
    (hq : Wt m.2.1 q) (hs : Wt m.2.2 s) {ω τ : ℝ³} (hv : 0 < val r.c (v r.p) (pt T p q s) ω τ)
    (hk : ∀ k ∈ sk, val r.c (v r.p) (pt T p q s) ω τ ≤ val r.c (v k) (pt T p q s) ω τ) : Out v (pt T p q s) ω τ := by
  simp only [rowOK, List.any_eq_true, List.all_eq_true, fv_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, -, he⟩ := h
  refine exists_outward (v := fun j => toR (v j)) (m := cross (toR r.c) (pt T p q s)) (m' := cross (toR e) (pt T p q s)) (p := r.p)
    (inner_cross_self _ _) (inner_cross_self _ _) fun j => ?_
  rcases he j (List.mem_finRange j) with (rfl | ⟨k, hk1, rfl⟩) | h1 | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl hv
  · exact Or.inl (hv.trans_le (hk _ hk1))
  · have := posOn_ip h1 hp hq hs
    rw [← inner_cross_sub] at this
    exact Or.inr (Or.inl (by linarith))
  · have k1 := nnOn_ip h1 hp hq hs
    have k2 := nnOn_ip h2 hp hq hs
    have k3 := posOn_ip h3 hp hq hs
    rw [ip_neg] at k2
    rw [← inner_cross_sub] at k1 k2 k3
    exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- The side `(n, P)` of the list has the vertex of the row, `n` is orthogonal to the views of the support, and `c × u` is a positive multiple
of `n` there. -/
def sideOK (sd : List (V3 × Fin nv)) (T : Tri) (m : Msk) (r : Rw nv) : Bool :=
  sd.any fun s => decide (r.p = s.2) && decide (dot s.1 r.c = 0) && nnOn T m s.1 && nnOn T m (neg s.1) && posOn T m (cr s.1 r.c)

/-- The motion moves all extreme vertices outward in some direction, or it moves the vertex of a side outward, at a view orthogonal to its normal. -/
def Moved (v : Fin nv → V3) (sd : List (V3 × Fin nv)) (u ω τ : ℝ³) : Prop :=
  Out v u ω τ ∨ ∃ s ∈ sd, ⟪toR s.1, u⟫ = 0 ∧ 0 < ⟪toR s.1, cross ω (toR (v s.2)) + τ⟫

/-- Rigidity to first order, with side rows. -/
def Rigid (v : Fin nv → V3) (sd : List (V3 × Fin nv)) (u : ℝ³) : Prop := ∀ ω τ : ℝ³, ω ≠ 0 → Moved v sd u ω τ

theorem Rigid.rigidAt {u : ℝ³} (h : Rigid v [] u) : RigidAt (fun i => toR (v i)) u := fun ω τ h0 =>
  (h ω τ h0).resolve_right (by simp)

theorem inner_toR (f : V3) (u : ℝ³) : ⟪toR f, u⟫ = ip f u := by simp only [inner3]; simp [toR, ip]

theorem sideOK_moved {T : Tri} {m : Msk} {r : Rw nv} (h : sideOK sd T m r = true) {p q s : ℝ} (hp : Wt m.1 p)
    (hq : Wt m.2.1 q) (hs : Wt m.2.2 s) {ω τ : ℝ³} (hv : 0 < val r.c (v r.p) (pt T p q s) ω τ) : Moved v sd (pt T p q s) ω τ := by
  simp only [sideOK, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨n, k⟩, hk, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have k3 := nnOn_ip h3 hp hq hs
  have k4 := nnOn_ip h4 hp hq hs
  have k5 := posOn_ip h5 hp hq hs
  rw [ip_neg] at k4
  have hu : ip n (pt T p q s) = 0 := le_antisymm (by linarith) k3
  refine Or.inr ⟨(n, k), hk, by rw [inner_toR]; exact hu, ?_⟩
  have hc : (n.1 : ℝ) * r.c.1 + n.2.1 * r.c.2.1 + n.2.2 * r.c.2.2 = 0 := by exact_mod_cast h2
  simp only at h1
  rw [val, h1] at hv
  generalize pt T p q s = u at *
  generalize cross ω (toR (v k)) + τ = w at *
  -- `|n|² (c × u) = ((n × c) · u) n`
  have e : ((n.1 : ℝ) ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2) * ⟪cross (toR r.c) u, w⟫ = ip (cr n r.c) u * ⟪toR n, w⟫ := by
    simp only [ip] at hu
    simp only [inner3, ip]
    simp only [cross, toR, cr, PiLp.toLp_apply, Matrix.cons_val]
    push_cast
    linear_combination ((r.c.2.1 * n.2.2 - r.c.2.2 * n.2.1) * w 0 + (r.c.2.2 * n.1 - r.c.1 * n.2.2) * w 1 + (r.c.1 * n.2.1 - r.c.2.1 * n.1) * w 2) * hu -
      ((u 1 * n.2.2 - u 2 * n.2.1) * w 0 + (u 2 * n.1 - u 0 * n.2.2) * w 1 + (u 0 * n.2.1 - u 1 * n.1) * w 2) * hc
  have hn : 0 ≤ (n.1 : ℝ) ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 := by positivity
  have h0 : 0 ≤ ip (cr n r.c) u * ⟪toR n, w⟫ := by rw [← e]; positivity
  rcases (nonneg_of_mul_nonneg_right h0 k5).eq_or_lt with h | h
  · -- then `n = 0`, but `n × c ≠ 0`
    exfalso
    rw [← h, mul_zero] at e
    have e := (mul_eq_zero.1 e).resolve_right hv.ne'
    have a1 : (n.1 : ℝ) = 0 := by nlinarith [sq_nonneg (n.1 : ℝ), sq_nonneg (n.2.1 : ℝ), sq_nonneg (n.2.2 : ℝ)]
    have a2 : (n.2.1 : ℝ) = 0 := by nlinarith [sq_nonneg (n.1 : ℝ), sq_nonneg (n.2.1 : ℝ), sq_nonneg (n.2.2 : ℝ)]
    have a3 : (n.2.2 : ℝ) = 0 := by nlinarith [sq_nonneg (n.1 : ℝ), sq_nonneg (n.2.1 : ℝ), sq_nonneg (n.2.2 : ℝ)]
    simp [ip, cr, a1, a2, a3] at k5
  · exact h

/-! ### Loads -/

/-- A load on a row: the number of the row, the load, and the vectors `c`, `P` of the row. -/
structure Ent where
  (r l : ℕ)
  (c P : V3)

def sm (f : Ent → ℤ) : List Ent → ℤ
  | [] => 0
  | e :: L => e.l * f e + sm f L

/-- `∑ load · c` -/
def sB (L : List Ent) : V3 := (sm (fun e => e.c.1) L, sm (fun e => e.c.2.1) L, sm (fun e => e.c.2.2) L)
/-- `∑ load · P cᵀ` -/
def sN (L : List Ent) : Mt ℤ :=
  ⟨sm (fun e => e.P.1 * e.c.1) L, sm (fun e => e.P.1 * e.c.2.1) L, sm (fun e => e.P.1 * e.c.2.2) L,
   sm (fun e => e.P.2.1 * e.c.1) L, sm (fun e => e.P.2.1 * e.c.2.1) L, sm (fun e => e.P.2.1 * e.c.2.2) L,
   sm (fun e => e.P.2.2 * e.c.1) L, sm (fun e => e.P.2.2 * e.c.2.1) L, sm (fun e => e.P.2.2 * e.c.2.2) L⟩

/-- `∑ load · P × (c × a)` for the matrix `N = ∑ load · P cᵀ`. -/
def gN (N : Mt ℤ) (a : V3) : V3 :=
  (a.2.1 * N.d + a.2.2 * N.g - a.1 * (N.e + N.i), a.1 * N.b + a.2.2 * N.h - a.2.1 * (N.a + N.i),
    a.1 * N.c + a.2.1 * N.f - a.2.2 * (N.a + N.e))

/-- `∑ load · m · (ω × P + τ)` -/
noncomputable def sV (u ω τ : ℝ³) : List Ent → ℝ
  | [] => 0
  | e :: L => e.l * val e.c e.P u ω τ + sV u ω τ L

/-- `ω · gN N u` for a real vector `u` -/
def gR (N : Mt ℤ) (u ω : ℝ³) : ℝ :=
  ω 0 * (u 1 * N.d + u 2 * N.g - u 0 * (N.e + N.i)) + ω 1 * (u 0 * N.b + u 2 * N.h - u 1 * (N.a + N.i)) +
    ω 2 * (u 0 * N.c + u 1 * N.f - u 2 * (N.a + N.e))

theorem val_eq (c P : V3) (u ω τ : ℝ³) : val c P u ω τ =
    (c.2.1 * u 2 - c.2.2 * u 1) * (ω 1 * P.2.2 - ω 2 * P.2.1 + τ 0) + (c.2.2 * u 0 - c.1 * u 2) * (ω 2 * P.1 - ω 0 * P.2.2 + τ 1) +
      (c.1 * u 1 - c.2.1 * u 0) * (ω 0 * P.2.1 - ω 1 * P.1 + τ 2) := by
  simp only [val, inner3]; simp [cross, toR]

theorem sV_eq (u ω τ : ℝ³) (L : List Ent) : sV u ω τ L = ⟪cross (toR (sB L)) u, τ⟫ + gR (sN L) u ω := by
  induction L with
  | nil => simp only [inner3]; simp [sV, sB, sN, sm, gR, cross, toR]
  | cons e L ih =>
    rw [sV, ih, val_eq]
    simp only [inner3]
    simp [sB, sN, sm, gR, cross, toR]
    ring

theorem sV_le {u ω τ : ℝ³} {L : List Ent} (h : ∀ e ∈ L, val e.c e.P u ω τ ≤ 0) : sV u ω τ L ≤ 0 := by
  induction L with
  | nil => exact le_rfl
  | cons e L ih =>
    rw [sV]
    have h1 := h e (List.mem_cons_self ..)
    have h2 := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have h3 : (e.l : ℝ) * val e.c e.P u ω τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h1
    linarith

theorem gR_pt (N : Mt ℤ) (T : Tri) (p q r : ℝ) (ω : ℝ³) :
    gR N (pt T p q r) ω = p * ip (gN N T.1) ω + q * ip (gN N T.2.1) ω + r * ip (gN N T.2.2) ω := by
  simp [gR, pt, toR, ip, gN]; ring

/-- The octant of axes with the signs `σ`. -/
def Oct (σ : V3) (ω : ℝ³) : Prop := 0 ≤ σ.1 * ω 0 ∧ 0 ≤ σ.2.1 * ω 1 ∧ 0 ≤ σ.2.2 * ω 2
def Sgn (σ : V3) : Prop := (σ.1 = 1 ∨ σ.1 = -1) ∧ (σ.2.1 = 1 ∨ σ.2.1 = -1) ∧ (σ.2.2 = 1 ∨ σ.2.2 = -1)
def tw (σ f : V3) : V3 := (σ.1 * f.1, σ.2.1 * f.2.1, σ.2.2 * f.2.2)
def nn (f : V3) : Bool := decide (0 ≤ f.1) && decide (0 ≤ f.2.1) && decide (0 ≤ f.2.2)
def ps (f : V3) : Bool := decide (0 < f.1) && decide (0 < f.2.1) && decide (0 < f.2.2)

theorem ip_tw {σ : V3} (hσ : Sgn σ) (f : V3) (ω : ℝ³) :
    ip f ω = (tw σ f).1 * (σ.1 * ω 0) + (tw σ f).2.1 * (σ.2.1 * ω 1) + (tw σ f).2.2 * (σ.2.2 * ω 2) := by
  obtain ⟨a, b, c⟩ := σ
  obtain ⟨h1, h2, h3⟩ := hσ
  simp only at h1 h2 h3
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> simp [ip, tw]

theorem nn_ip {σ f : V3} (hσ : Sgn σ) {ω : ℝ³} (ho : Oct σ ω) (h : nn (tw σ f) = true) : 0 ≤ ip f ω := by
  simp only [nn, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [ip_tw hσ]
  have k1 : (0 : ℝ) ≤ (tw σ f).1 := by exact_mod_cast h1
  have k2 : (0 : ℝ) ≤ (tw σ f).2.1 := by exact_mod_cast h2
  have k3 : (0 : ℝ) ≤ (tw σ f).2.2 := by exact_mod_cast h3
  linarith [mul_nonneg k1 ho.1, mul_nonneg k2 ho.2.1, mul_nonneg k3 ho.2.2]

theorem ps_ip {σ f : V3} (hσ : Sgn σ) {ω : ℝ³} (ho : Oct σ ω) (h0 : ω ≠ 0) (h : ps (tw σ f) = true) : 0 < ip f ω := by
  simp only [ps, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [ip_tw hσ]
  have k1 : (0 : ℝ) < (tw σ f).1 := by exact_mod_cast h1
  have k2 : (0 : ℝ) < (tw σ f).2.1 := by exact_mod_cast h2
  have k3 : (0 : ℝ) < (tw σ f).2.2 := by exact_mod_cast h3
  obtain ⟨o1, o2, o3⟩ := ho
  by_contra hc
  have e1 : σ.1 * ω 0 = 0 := by nlinarith [mul_nonneg k1.le o1, mul_nonneg k2.le o2, mul_nonneg k3.le o3]
  have e2 : σ.2.1 * ω 1 = 0 := by nlinarith [mul_nonneg k1.le o1, mul_nonneg k2.le o2, mul_nonneg k3.le o3]
  have e3 : σ.2.2 * ω 2 = 0 := by nlinarith [mul_nonneg k1.le o1, mul_nonneg k2.le o2, mul_nonneg k3.le o3]
  apply h0
  have n1 : (σ.1 : ℝ) ≠ 0 := by rcases hσ.1 with h | h <;> simp [h]
  have n2 : (σ.2.1 : ℝ) ≠ 0 := by rcases hσ.2.1 with h | h <;> simp [h]
  have n3 : (σ.2.2 : ℝ) ≠ 0 := by rcases hσ.2.2 with h | h <;> simp [h]
  ext i
  fin_cases i
  · simpa [n1] using e1
  · simpa [n2] using e2
  · simpa [n3] using e3

/-- One of the pairs of corners in the support has a form that is positive on the octant. -/
def strict (F00 F11 F22 F01 F02 F12 : V3) (m : Msk) : Bool :=
  (m.1 && ps F00) || (m.2.1 && ps F11) || (m.2.2 && ps F22) || (m.1 && m.2.1 && ps F01) || (m.1 && m.2.2 && ps F02) ||
    (m.2.1 && m.2.2 && ps F12)

/-- `fz` for the entries of a matrix. -/
def fm (N : Mt ℤ) (k : Mt ℤ → Bool) : Bool :=
  fz N.a fun a => fz N.b fun b => fz N.c fun c => fz N.d fun d => fz N.e fun e => fz N.f fun f => fz N.g fun g => fz N.h fun h =>
    fz N.i fun i => k ⟨a, b, c, d, e, f, g, h, i⟩
theorem fm_eq (N : Mt ℤ) (k : Mt ℤ → Bool) : fm N k = k N := by simp only [fm, fz_eq]

/-- The test of the loads `L₀`, `L₁`, `L₂` at the corners, for the octant `σ` and the supports `ms`. -/
def num (T : Tri) (σ : V3) (κ : ℤ) (ms : List Msk) (L₀ L₁ L₂ : List Ent) : Bool :=
  veq (sB L₀) (smul3 κ T.1) && veq (sB L₁) (smul3 κ T.2.1) && veq (sB L₂) (smul3 κ T.2.2) &&
  fm (sN L₀) fun N₀ => fm (sN L₁) fun N₁ => fm (sN L₂) fun N₂ =>
  fv (tw σ (gN N₀ T.1)) fun F00 => fv (tw σ (gN N₁ T.2.1)) fun F11 => fv (tw σ (gN N₂ T.2.2)) fun F22 =>
  fv (tw σ (add3 (gN N₀ T.2.1) (gN N₁ T.1))) fun F01 => fv (tw σ (add3 (gN N₀ T.2.2) (gN N₂ T.1))) fun F02 =>
  fv (tw σ (add3 (gN N₁ T.2.2) (gN N₂ T.2.1))) fun F12 =>
  nn F00 && nn F11 && nn F22 && nn F01 && nn F02 && nn F12 && ms.all (strict F00 F11 F22 F01 F02 F12)

theorem ip_add3 (f g : V3) (ω : ℝ³) : ip (add3 f g) ω = ip f ω + ip g ω := by simp [ip, add3]; ring

theorem Wt.nonneg {b : Bool} {s : ℝ} (h : Wt b s) : 0 ≤ s := by
  cases b
  · exact (show s = 0 from h).ge
  · exact (show 0 < s from h).le

/-- Some row with a load at a corner of positive weight moves outward. -/
theorem num_sound {T : Tri} {σ : V3} {κ : ℤ} {ms : List Msk} {L₀ L₁ L₂ : List Ent} (h : num T σ κ ms L₀ L₁ L₂ = true) (hσ : Sgn σ)
    {m : Msk} (hm : m ∈ ms) {p q r : ℝ} (hp : Wt m.1 p) (hq : Wt m.2.1 q) (hr : Wt m.2.2 r) {ω : ℝ³} (ho : Oct σ ω) (h0 : ω ≠ 0)
    (τ : ℝ³) : (m.1 = true ∧ ∃ e ∈ L₀, 0 < val e.c e.P (pt T p q r) ω τ) ∨ (m.2.1 = true ∧ ∃ e ∈ L₁, 0 < val e.c e.P (pt T p q r) ω τ) ∨
      (m.2.2 = true ∧ ∃ e ∈ L₂, 0 < val e.c e.P (pt T p q r) ω τ) := by
  simp only [num, fm_eq, fv_eq, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨b0, b1⟩, b2⟩, ⟨⟨⟨⟨⟨f00, f11⟩, f22⟩, f01⟩, f02⟩, f12⟩, hs⟩ := h
  have b0 := veq_eq b0
  have b1 := veq_eq b1
  have b2 := veq_eq b2
  have hs := hs m hm
  have p0 := hp.nonneg
  have q0 := hq.nonneg
  have r0 := hr.nonneg
  by_contra hcon
  push Not at hcon
  obtain ⟨c0, c1, c2⟩ := hcon
  have key : ∀ {b : Bool} {s : ℝ} {L : List Ent}, Wt b s → (b = true → ∀ e ∈ L, val e.c e.P (pt T p q r) ω τ ≤ 0) →
      s * sV (pt T p q r) ω τ L ≤ 0 := by
    intro b s L hw hc
    cases b
    · rw [show s = 0 from hw, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos hw.nonneg (sV_le (hc rfl))
  have k0 := key hp c0
  have k1 := key hq c1
  have k2 := key hr c2
  rw [sV_eq, gR_pt] at k0 k1 k2
  have bal : p * ⟪cross (toR (sB L₀)) (pt T p q r), τ⟫ + q * ⟪cross (toR (sB L₁)) (pt T p q r), τ⟫ +
      r * ⟪cross (toR (sB L₂)) (pt T p q r), τ⟫ = 0 := by
    rw [b0, b1, b2]
    simp only [inner3]
    simp [cross, toR, smul3, pt]
    ring
  have F00 := nn_ip hσ ho f00
  have F11 := nn_ip hσ ho f11
  have F22 := nn_ip hσ ho f22
  have F01 := nn_ip hσ ho f01
  have F02 := nn_ip hσ ho f02
  have F12 := nn_ip hσ ho f12
  have tot : p * p * ip (gN (sN L₀) T.1) ω + q * q * ip (gN (sN L₁) T.2.1) ω + r * r * ip (gN (sN L₂) T.2.2) ω +
      p * q * ip (add3 (gN (sN L₀) T.2.1) (gN (sN L₁) T.1)) ω + p * r * ip (add3 (gN (sN L₀) T.2.2) (gN (sN L₂) T.1)) ω +
      q * r * ip (add3 (gN (sN L₁) T.2.2) (gN (sN L₂) T.2.1)) ω ≤ 0 := by
    simp only [ip_add3]
    linarith
  have g00 := mul_nonneg (mul_nonneg p0 p0) F00
  have g11 := mul_nonneg (mul_nonneg q0 q0) F11
  have g22 := mul_nonneg (mul_nonneg r0 r0) F22
  have g01 := mul_nonneg (mul_nonneg p0 q0) F01
  have g02 := mul_nonneg (mul_nonneg p0 r0) F02
  have g12 := mul_nonneg (mul_nonneg q0 r0) F12
  have wp : m.1 = true → 0 < p := fun h => by rw [h] at hp; exact hp
  have wq : m.2.1 = true → 0 < q := fun h => by rw [h] at hq; exact hq
  have wr : m.2.2 = true → 0 < r := fun h => by rw [h] at hr; exact hr
  simp only [strict, Bool.or_eq_true, Bool.and_eq_true] at hs
  rcases hs with ((((⟨m1, s⟩ | ⟨m1, s⟩) | ⟨m1, s⟩) | ⟨⟨m1, m2⟩, s⟩) | ⟨⟨m1, m2⟩, s⟩) | ⟨⟨m1, m2⟩, s⟩
  · linarith [mul_pos (mul_pos (wp m1) (wp m1)) (ps_ip hσ ho h0 s)]
  · linarith [mul_pos (mul_pos (wq m1) (wq m1)) (ps_ip hσ ho h0 s)]
  · linarith [mul_pos (mul_pos (wr m1) (wr m1)) (ps_ip hσ ho h0 s)]
  · linarith [mul_pos (mul_pos (wp m1) (wq m2)) (ps_ip hσ ho h0 s)]
  · linarith [mul_pos (mul_pos (wp m1) (wr m2)) (ps_ip hσ ho h0 s)]
  · linarith [mul_pos (mul_pos (wq m1) (wr m2)) (ps_ip hσ ho h0 s)]

/-! ### Certificates that are packed into one number -/

variable [NeZero nv]

def nthRw : List (Rw nv) → ℕ → Rw nv
  | [], _ => ⟨(0, 0, 0), 0, []⟩
  | r :: _, 0 => r
  | _ :: l, n + 1 => nthRw l n

/-- Reads `n` loads of `w` bits, each after the number of its row (6 bits). -/
def dec (v : Fin nv → V3) (tab : List (Rw nv)) (w : ℕ) : ℕ → ℕ → List Ent → (List Ent → ℕ → Bool) → Bool
  | 0, x, L, k => k L x
  | n + 1, x, L, k => fn (x % 64) fun r => fn (x / 64 % 2 ^ w) fun l => fn (x / 2 ^ (6 + w)) fun y =>
      fv (nthRw tab r).c fun c => fv (v (nthRw tab r).p) fun P => dec v tab w n y (⟨r, l, c, P⟩ :: L) k

def IsRow (v : Fin nv → V3) (tab : List (Rw nv)) (e : Ent) : Prop := e.c = (nthRw tab e.r).c ∧ e.P = v (nthRw tab e.r).p

theorem dec_sound {tab : List (Rw nv)} {w n x : ℕ} {L : List Ent} {k : List Ent → ℕ → Bool} (h : dec v tab w n x L k = true)
    (hL : ∀ e ∈ L, IsRow v tab e) : ∃ L' y, (∀ e ∈ L', IsRow v tab e) ∧ k L' y = true := by
  induction n generalizing x L with
  | zero => exact ⟨L, x, hL, h⟩
  | succ n ih =>
    simp only [dec, fn_eq, fv_eq] at h
    refine ih h fun e he => ?_
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨rfl, rfl⟩
    · exact hL e he

/-- All rows of the list are in the set `U` of numbers, given by its bits. -/
def inSet (U : ℕ) (L : List Ent) : Bool := L.all fun e => Nat.testBit U e.r

/-- A cell: the corners, the supports for which it is used, the rows used at each corner, and the certificates of the eight octants. -/
structure Cell where
  (a b c : V3)
  (ms : List Msk)
  (U₀ U₁ U₂ : ℕ)
  (cs : List ℕ)

def Cell.T (C : Cell) : Tri := (C.a, C.b, C.c)

def certOK (v : Fin nv → V3) (tab : List (Rw nv)) (C : Cell) (σ : V3) (x : ℕ) : Bool :=
  fn (x % 4096) fun w => fn (x / 8192 % 2 ^ w) fun κ => fz (bif Nat.beq (x / 4096 % 2) 0 then (κ : ℤ) else -(κ : ℤ)) fun κ =>
  fn (x / 2 ^ (13 + w)) fun x => dec v tab w (x % 64) (x / 64) [] fun L₀ x => dec v tab w (x % 64) (x / 64) [] fun L₁ x =>
  dec v tab w (x % 64) (x / 64) [] fun L₂ _ =>
    inSet C.U₀ L₀ && inSet C.U₁ L₁ && inSet C.U₂ L₂ && num C.T σ κ C.ms L₀ L₁ L₂

def octs : List V3 := [(1, 1, 1), (-1, 1, 1), (1, -1, 1), (-1, -1, 1), (1, 1, -1), (-1, 1, -1), (1, -1, -1), (-1, -1, -1)]

def all2 (f : V3 → ℕ → Bool) : List V3 → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | σ :: l, x :: xs => f σ x && all2 f l xs

theorem all2_sound {f : V3 → ℕ → Bool} {l : List V3} {xs : List ℕ} (h : all2 f l xs = true) {σ : V3} (hσ : σ ∈ l) : ∃ x, f σ x = true := by
  induction l generalizing xs with
  | nil => cases hσ
  | cons a l ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      simp only [all2, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hσ with rfl | hσ
      · exact ⟨x, h.1⟩
      · exact ih h.2 hσ

def loadsOK (v : Fin nv → V3) (tab : List (Rw nv)) (C : Cell) : Bool := all2 (certOK v tab C) octs C.cs

def rng : ℕ → List ℕ
  | 0 => []
  | n + 1 => n :: rng n
theorem mem_rng {n k : ℕ} (h : k < n) : k ∈ rng n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_self ..

/-- The rows in the set `U` satisfy `f`. -/
def setOK (f : Rw nv → Bool) (tab : List (Rw nv)) (U : ℕ) : Bool := decide (U < 2 ^ 64) && (rng 64).all fun r => !Nat.testBit U r || f (nthRw tab r)

theorem setOK_sound {f : Rw nv → Bool} {tab : List (Rw nv)} {U : ℕ} (h : setOK f tab U = true) {r : ℕ} (hr : Nat.testBit U r = true) :
    f (nthRw tab r) = true := by
  simp only [setOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have h1 : r < 64 := by
    by_contra hc
    rw [Nat.testBit_lt_two_pow (h.1.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at hr
    cases hr
  exact (h.2 r (mem_rng h1)).resolve_left (by simp [hr])

def rowsOK (v : Fin nv → V3) (sd : List (V3 × Fin nv)) (tab : List (Rw nv)) (C : Cell) : Bool :=
  C.ms.all fun m => (!m.1 || setOK (fun r => rowOK v [] C.T m r || sideOK sd C.T m r) tab C.U₀) && (!m.2.1 || setOK (fun r => rowOK v [] C.T m r || sideOK sd C.T m r) tab C.U₁) &&
    (!m.2.2 || setOK (fun r => rowOK v [] C.T m r || sideOK sd C.T m r) tab C.U₂)

theorem exists_oct (ω : ℝ³) : ∃ σ ∈ octs, Sgn σ ∧ Oct σ ω := by
  rcases le_total 0 (ω 0) with h0 | h0 <;> rcases le_total 0 (ω 1) with h1 | h1 <;> rcases le_total 0 (ω 2) with h2 | h2
  · exact ⟨(1, 1, 1), by simp [octs], by simp [Sgn], by simp [Oct, *]⟩
  · exact ⟨(1, 1, -1), by simp [octs], by simp [Sgn], by simp [Oct, *]⟩
  · exact ⟨(1, -1, 1), by simp [octs], by simp [Sgn], by simp [Oct, *]⟩
  · exact ⟨(1, -1, -1), by simp [octs], by simp [Sgn], by simp [Oct, *]⟩
  · exact ⟨(-1, 1, 1), by simp [octs], by simp [Sgn], by simp [Oct, *]⟩
  · exact ⟨(-1, 1, -1), by simp [octs], by simp [Sgn], by simp [Oct, *]⟩
  · exact ⟨(-1, -1, 1), by simp [octs], by simp [Sgn], by simp [Oct, *]⟩
  · exact ⟨(-1, -1, -1), by simp [octs], by simp [Sgn], by simp [Oct, *]⟩

/-- Some row of the cell moves outward. -/
theorem loads_sound {tab : List (Rw nv)} {C : Cell} (h : loadsOK v tab C = true) {m : Msk} (hm : m ∈ C.ms) {p q r : ℝ} (hp : Wt m.1 p)
    (hq : Wt m.2.1 q) (hr : Wt m.2.2 r) {ω : ℝ³} (h0 : ω ≠ 0) (τ : ℝ³) :
    ∃ i, ((m.1 = true ∧ Nat.testBit C.U₀ i = true) ∨ (m.2.1 = true ∧ Nat.testBit C.U₁ i = true) ∨
      (m.2.2 = true ∧ Nat.testBit C.U₂ i = true)) ∧ 0 < val (nthRw tab i).c (v (nthRw tab i).p) (pt C.T p q r) ω τ := by
  obtain ⟨σ, h1, h2, h3⟩ := exists_oct ω
  obtain ⟨x, hx⟩ := all2_sound h h1
  simp only [certOK, fn_eq, fz_eq] at hx
  obtain ⟨L₀, y, l0, hx⟩ := dec_sound hx (by simp)
  obtain ⟨L₁, y, l1, hx⟩ := dec_sound hx (by simp)
  obtain ⟨L₂, y, l2, hx⟩ := dec_sound hx (by simp)
  simp only [Bool.and_eq_true, inSet, List.all_eq_true] at hx
  obtain ⟨⟨⟨i0, i1⟩, i2⟩, hx⟩ := hx
  rcases num_sound hx h2 hm hp hq hr h3 h0 τ with ⟨hb, e, he, hv⟩ | ⟨hb, e, he, hv⟩ | ⟨hb, e, he, hv⟩
  · exact ⟨e.r, Or.inl ⟨hb, i0 e he⟩, by rwa [(l0 e he).1, (l0 e he).2] at hv⟩
  · exact ⟨e.r, Or.inr (Or.inl ⟨hb, i1 e he⟩), by rwa [(l1 e he).1, (l1 e he).2] at hv⟩
  · exact ⟨e.r, Or.inr (Or.inr ⟨hb, i2 e he⟩), by rwa [(l2 e he).1, (l2 e he).2] at hv⟩

/-- **A cell that passes the test is rigid to first order** at all views whose support is in its list. -/
theorem cell_sound {tab : List (Rw nv)} {C : Cell} (h : loadsOK v tab C = true) (h' : rowsOK v sd tab C = true) {m : Msk} (hm : m ∈ C.ms) {p q r : ℝ}
    (hp : Wt m.1 p) (hq : Wt m.2.1 q) (hr : Wt m.2.2 r) : Rigid v sd (pt C.T p q r) := by
  intro ω τ h0
  obtain ⟨i, hi, hv⟩ := loads_sound h hm hp hq hr h0 τ
  simp only [rowsOK, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h'
  obtain ⟨⟨k0, k1⟩, k2⟩ := h' m hm
  have key : (rowOK v [] C.T m (nthRw tab i) || sideOK sd C.T m (nthRw tab i)) = true := by
    rcases hi with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact setOK_sound (f := fun r => rowOK v [] C.T m r || sideOK sd C.T m r) (k0.resolve_left (by simp [a])) b
    · exact setOK_sound (f := fun r => rowOK v [] C.T m r || sideOK sd C.T m r) (k1.resolve_left (by simp [a])) b
    · exact setOK_sound (f := fun r => rowOK v [] C.T m r || sideOK sd C.T m r) (k2.resolve_left (by simp [a])) b
  rcases (Bool.or_eq_true_iff ..).1 key with key | key
  · exact Or.inl (rowOK_out key hp hq hr hv (by simp))
  · exact sideOK_moved key hp hq hr hv

end RigidCells
