module

public import MinimalityExtra.BipyramidSweepRows
public import MinimalityExtra.QuadOutline
public import MinimalityExtra.StoppedWall
public import MinimalityExtra.PairOfOutlines
public import MinimalityExtra.PentagonalBipyramid.Statements4

/-!
# A bipyramid over a pentagon: its faces as linear functions of the view

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. A view `view x vp ve vg` has the coefficients `vp`, `ve`, `vg` in the vectors from `3` to `5`, `4`, `6`.

- `f0`, ..., `g4`: the ten faces, with the letters of `HasBipyramidFaceLetters`.
- `diff`, `turnOf`, `det_turn`: differences of vertices and turns of an outline, in coefficients.
- `below`: what convexity says about a face.
- `HasBipyramidFaceLetters.ring`, `exists_faceLetters`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra

namespace MinimalityExtra.RingAndQuadrilateral

open Minimality.TricappedViews (on off off')
open SweepThroughAFace

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k R H s0 s1 G N u v F I : ℝ}

/-- A side of the outline: the common edge of a visible and a hidden face. -/
theorem side {w A B : ℝ³} {s t : Finset (Fin 7)} {p q : Fin 7} (hA : IsOuterNormal x s A) (hB : IsOuterNormal x t B) (Aw : 0 < ⟪A, w⟫) (Bw : ⟪B, w⟫ < 0)
    (ps : p ∈ s := by decide) (qs : q ∈ s := by decide) (pt : p ∈ t := by decide) (qt : q ∈ t := by decide) (st : ∀ l, l ≠ p → l ≠ q → l ∉ s ∨ l ∉ t := by decide) :
    ∃ n : ℝ³, ⟪n, w⟫ = 0 ∧ ⟪n, x q - x p⟫ = 0 ∧ ∀ l, l ≠ p → l ≠ q → ⟪n, x l - x p⟫ < 0 := by
  have e : ∀ z, ⟪(-⟪B, w⟫) • A + ⟪A, w⟫ • B, z⟫ = -⟪B, w⟫ * ⟪A, z⟫ + ⟪A, w⟫ * ⟪B, z⟫ := fun z => by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  refine ⟨_, by rw [e]; ring, by rw [e, on hA q p qs ps, on hB q p qt pt]; ring, fun l lp lq => ?_⟩
  rw [e]
  have h1 := Minimality.TricappedViews.le hA l p ps
  have h2 := Minimality.TricappedViews.le hB l p pt
  rcases st l lp lq with h | h
  · have h3 := mul_neg_of_pos_of_neg (neg_pos.2 Bw) (off hA l p h ps)
    have h4 := mul_nonpos_of_nonneg_of_nonpos Aw.le h2
    linarith
  · have h3 := mul_neg_of_pos_of_neg Aw (off hB l p h pt)
    have h4 := mul_nonpos_of_nonneg_of_nonpos (neg_pos.2 Bw).le h1
    linarith

/-! ### The forms of the faces -/

/-- Each face is a positive multiple of a form in the coefficients of the view. -/
def Form (x : Fin 7 → ℝ³) (n : ℝ³) (q : ℝ → ℝ → ℝ → ℝ) : Prop := ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * q vp ve vg

theorem form_of {n : ℝ³} {t α β γ : ℝ} (t0 : 0 < t) (hp : ⟪n, x 5 - x 3⟫ = t * α) (he : ⟪n, x 4 - x 3⟫ = t * β) (hg : ⟪n, x 6 - x 3⟫ = t * γ) :
    Form x n fun vp ve vg => α * vp + β * ve + γ * vg :=
  ⟨t, t0, fun vp ve vg => by rw [inner_view, hp, he, hg]; ring⟩

/-- A face value: all corners of the face have the same value, and it is positive if the origin `x 3` is not on the face. -/
theorem val {s : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x s n) (p q : Fin 7) (hp : p ∈ s := by decide) (hq : q ∈ s := by decide) :
    ⟪n, x p - x 3⟫ = ⟪n, x q - x 3⟫ := by
  have := on h p q hp hq
  rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3)] at this; linarith

theorem f0 (W : StoppedWall.Ring x U V a b m i d f J c k) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : R * (1 - J) = c * s1 + k) :
    Form x (U 0) fun vp ve vg => R * vp + s1 * ve + 1 * vg := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have j0 : 0 < 1 - J := sub_pos.2 W.J1
  have i1 : 0 < 1 - i := sub_pos.2 (W.iJ.trans W.J1)
  have f0 : 0 < f := pos_of_mul_pos_right (a := b) (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  have P0 : 0 < ⟪U 0, x 5 - x 3⟫ := off' W.a0 5 3
  have A := (W.ev (U 0)).2.1
  have B := (W.ev (U 0)).2.2
  rw [val W.a0 0 5] at A
  rw [val W.a0 1 5] at B
  have D : 0 < c * f + d * k := add_pos (mul_pos c0 f0) (mul_pos d0 k0)
  have g : ⟪U 0, x 6 - x 3⟫ * (c * f + d * k) = ⟪U 0, x 5 - x 3⟫ * (c * (1 - i) + d * (1 - J)) := by
    linear_combination -c * B - d * A
  have g0 : 0 < ⟪U 0, x 6 - x 3⟫ := by
    refine pos_of_mul_pos_left (b := c * f + d * k) ?_ D.le
    rw [g]; exact mul_pos P0 (add_pos (mul_pos c0 i1) (mul_pos d0 j0))
  have e : ⟪U 0, x 4 - x 3⟫ = s1 * ⟪U 0, x 6 - x 3⟫ := by
    refine mul_right_cancel₀ D.ne' ?_
    linear_combination -f * A + k * B - s1 * g - ⟪U 0, x 5 - x 3⟫ * es
  have p : ⟪U 0, x 5 - x 3⟫ = ⟪U 0, x 6 - x 3⟫ * R := by
    refine mul_right_cancel₀ j0.ne' ?_
    linear_combination A + c * e - ⟪U 0, x 6 - x 3⟫ * hR
  exact form_of g0 p (by rw [e, mul_comm]) (mul_one _).symm

theorem f1 (W : StoppedWall.Ring x U V a b m i d f J c k) (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hu : u * b = m * G + 1 - a) :
    Form x (U 1) fun vp ve vg => 1 * vp + u * ve + G * vg := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have P0 : 0 < ⟪U 1, x 5 - x 3⟫ := off' W.a1 5 3
  have C := (W.ev (U 1)).1
  have B := (W.ev (U 1)).2.2
  rw [val W.a1 2 5] at C
  rw [val W.a1 1 5] at B
  have g : ⟪U 1, x 6 - x 3⟫ = ⟪U 1, x 5 - x 3⟫ * G := by
    refine mul_right_cancel₀ L0.ne' ?_
    linear_combination -b * B - d * C - ⟪U 1, x 5 - x 3⟫ * hG
  have e : ⟪U 1, x 4 - x 3⟫ = ⟪U 1, x 5 - x 3⟫ * u := by
    refine mul_right_cancel₀ b0.ne' ?_
    linear_combination -C + m * g - ⟪U 1, x 5 - x 3⟫ * hu
  exact form_of P0 (mul_one _).symm e g

theorem f2 (W : StoppedWall.Ring x U V a b m i d f J c k) : Form x (U 2) fun vp ve vg => 0 * vp + (-(m / b)) * ve + (-1) * vg := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have p : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
  have C : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
  have g : ⟪U 2, x 6 - x 3⟫ < 0 := off W.a2 6 3
  have e := (W.ev (U 2)).1
  rw [p, C] at e
  have e' : ⟪U 2, x 4 - x 3⟫ = -⟪U 2, x 6 - x 3⟫ * -(m / b) := by
    refine mul_left_cancel₀ b0.ne' ?_
    have : b * (-⟪U 2, x 6 - x 3⟫ * -(m / b)) = m * ⟪U 2, x 6 - x 3⟫ := by field_simp
    rw [this]; linarith
  exact form_of (neg_pos.2 g) (by rw [p, mul_zero]) e' (by ring)

theorem f3 (W : StoppedWall.Ring x U V a b m i d f J c k) : Form x (U 3) fun vp ve vg => 0 * vp + 0 * ve + (-1) * vg := by
  have p : ⟪U 3, x 5 - x 3⟫ = 0 := on W.a3 5 3
  have e : ⟪U 3, x 4 - x 3⟫ = 0 := on W.a3 4 3
  have g : ⟪U 3, x 6 - x 3⟫ < 0 := off W.a3 6 3
  exact form_of (neg_pos.2 g) (by rw [p, mul_zero]) (by rw [e, mul_zero]) (by ring)

theorem f4 (W : StoppedWall.Ring x U V a b m i d f J c k) (hF : F * k = 1 - J - c) : Form x (U 4) fun vp ve vg => 1 * vp + 1 * ve + F * vg := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have P0 : 0 < ⟪U 4, x 5 - x 3⟫ := off' W.a4 5 3
  have e : ⟪U 4, x 4 - x 3⟫ = ⟪U 4, x 5 - x 3⟫ := val W.a4 4 5
  have A := (W.ev (U 4)).2.1
  rw [val W.a4 0 5, e] at A
  have g : ⟪U 4, x 6 - x 3⟫ = ⟪U 4, x 5 - x 3⟫ * F := by
    refine mul_right_cancel₀ k0.ne' ?_
    linear_combination -A - ⟪U 4, x 5 - x 3⟫ * hF
  exact form_of P0 (mul_one _).symm (by rw [e, mul_one]) g

theorem g0 (W : StoppedWall.Ring x U V a b m i d f J c k) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) :
    Form x (V 0) fun vp ve vg => H * vp + s0 * ve + 1 * vg := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have q0 : 0 < ⟪V 0, x 6 - x 3⟫ := off' W.b0 6 3
  have A := (W.ev (V 0)).2.1
  have B := (W.ev (V 0)).2.2
  rw [val W.b0 0 6] at A
  rw [val W.b0 1 6] at B
  have D : J * d + c * i ≠ 0 := (add_pos (mul_pos (i0.trans W.iJ) W.d0) (mul_pos W.c0 i0)).ne'
  have e : ⟪V 0, x 4 - x 3⟫ = ⟪V 0, x 6 - x 3⟫ * s0 := mul_right_cancel₀ D (by
    linear_combination J * B - i * A + ⟪V 0, x 6 - x 3⟫ * (J * e2 - i * e1))
  have p : ⟪V 0, x 5 - x 3⟫ = ⟪V 0, x 6 - x 3⟫ * H := mul_right_cancel₀ D (by
    linear_combination -d * A - c * B - ⟪V 0, x 6 - x 3⟫ * (d * e1 + c * e2))
  exact form_of q0 p e (mul_one _).symm

theorem g1 (W : StoppedWall.Ring x U V a b m i d f J c k) (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (hv : v * b = N + m - a) :
    Form x (V 1) fun vp ve vg => N * vp + v * ve + 1 * vg := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have q0 : 0 < ⟪V 1, x 6 - x 3⟫ := off' W.b1 6 3
  have C := (W.ev (V 1)).1
  have B := (W.ev (V 1)).2.2
  rw [val W.b1 2 6] at C
  rw [val W.b1 1 6] at B
  have p : ⟪V 1, x 5 - x 3⟫ = ⟪V 1, x 6 - x 3⟫ * N := by
    refine mul_right_cancel₀ (sub_pos.2 di).ne' ?_
    linear_combination -b * B - d * C - ⟪V 1, x 6 - x 3⟫ * hN
  have e : ⟪V 1, x 4 - x 3⟫ = ⟪V 1, x 6 - x 3⟫ * v := by
    refine mul_right_cancel₀ b0.ne' ?_
    linear_combination -C + p - ⟪V 1, x 6 - x 3⟫ * hv
  exact form_of q0 p e (mul_one _).symm

theorem g2 (W : StoppedWall.Ring x U V a b m i d f J c k) : Form x (V 2) fun vp ve vg => (-1) * vp + (-(1 / b)) * ve + 0 * vg := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have g : ⟪V 2, x 6 - x 3⟫ = 0 := on W.b2 6 3
  have C : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
  have e : ⟪V 2, x 4 - x 3⟫ < 0 := off W.b2 4 3
  have p := (W.ev (V 2)).1
  rw [g, C] at p
  have t0 : 0 < b * -⟪V 2, x 4 - x 3⟫ := mul_pos b0 (neg_pos.2 e)
  exact form_of t0 (by rw [p]; ring) (by field_simp) (by rw [g, mul_zero])

theorem g3 (W : StoppedWall.Ring x U V a b m i d f J c k) : Form x (V 3) fun vp ve vg => (-1) * vp + 0 * ve + 0 * vg := by
  have g : ⟪V 3, x 6 - x 3⟫ = 0 := on W.b3 6 3
  have e : ⟪V 3, x 4 - x 3⟫ = 0 := on W.b3 4 3
  have p : ⟪V 3, x 5 - x 3⟫ < 0 := off W.b3 5 3
  exact form_of (neg_pos.2 p) (by ring) (by rw [e, mul_zero]) (by rw [g, mul_zero])

theorem g4 (W : StoppedWall.Ring x U V a b m i d f J c k) (hI : I * J = 1 - c - k) : Form x (V 4) fun vp ve vg => I * vp + 1 * ve + 1 * vg := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have q0 : 0 < ⟪V 4, x 6 - x 3⟫ := off' W.b4 6 3
  have e : ⟪V 4, x 4 - x 3⟫ = ⟪V 4, x 6 - x 3⟫ := val W.b4 4 6
  have A := (W.ev (V 4)).2.1
  rw [val W.b4 0 6, e] at A
  have p : ⟪V 4, x 5 - x 3⟫ = ⟪V 4, x 6 - x 3⟫ * I := by
    refine mul_right_cancel₀ (i0.trans W.iJ).ne' ?_
    linear_combination -A - ⟪V 4, x 6 - x 3⟫ * hI
  exact form_of q0 p (by rw [e, mul_one]) (mul_one _).symm

/-- The coefficients of the seven points, seen from `3`, in the basis `p`, `e`, `g`. -/
noncomputable def cp (a i J : ℝ) : Fin 7 → ℝ := ![J, i, 1 / a, 0, 0, 1, 0]
noncomputable def ce (a b d c : ℝ) : Fin 7 → ℝ := ![c, -d, -b / a, 0, 1, 0, 0]
noncomputable def cg (a m f k : ℝ) : Fin 7 → ℝ := ![k, f, m / a, 0, 0, 0, 1]

/-- The seven vertices, seen from `3`. -/
theorem from_three (W : StoppedWall.Ring x U V a b m i d f J c k) (s : Fin 7) :
    x s - x 3 = view x (cp a i J s) (ce a b d c s) (cg a m f k s) := by
  have a0 : a ≠ 0 := W.pos.1.ne'
  have h2 : x 2 - x 3 = view x (1 / a) (-b / a) (m / a) := by
    have e : view x (1 / a) (-b / a) (m / a) = (1 / a) • (x 5 - x 3 - b • (x 4 - x 3) + m • (x 6 - x 3)) := by unfold view; module
    have e2 : x 5 - x 3 - b • (x 4 - x 3) + m • (x 6 - x 3) = a • (x 2 - x 3) := by rw [W.hm]; module
    rw [e, e2, smul_smul, one_div_mul_cancel a0, one_smul]
  fin_cases s <;> simp only [cp, ce, cg, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [W.hA]; rfl
  · rw [W.hB]; unfold view; module
  · exact h2
  · unfold view; module
  · unfold view; module
  · unfold view; module
  · unfold view; module

theorem diff (W : StoppedWall.Ring x U V a b m i d f J c k) (p q : Fin 7) :
    x p - x q = view x (cp a i J p - cp a i J q) (ce a b d c p - ce a b d c q) (cg a m f k p - cg a m f k q) := by
  rw [← sub_sub_sub_cancel_right (x p) (x q) (x 3), from_three W p, from_three W q]; unfold view; module

theorem det_view (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) : det3 (view x a0 a1 a2) (view x b0 b1 b2) (view x c0 c1 c2) =
    det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) * (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) := by
  simp only [view, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- A turn, as a determinant of coefficients. -/
noncomputable def turnOf (a b m i d f J c k : ℝ) (s t l : Fin 7) (vp ve vg : ℝ) : ℝ :=
  let p0 := cp a i J t - cp a i J s
  let e0 := ce a b d c t - ce a b d c s
  let g0 := cg a m f k t - cg a m f k s
  let p1 := cp a i J l - cp a i J t
  let e1 := ce a b d c l - ce a b d c t
  let g1 := cg a m f k l - cg a m f k t
  p0 * (e1 * vg - g1 * ve) - e0 * (p1 * vg - g1 * vp) + g0 * (p1 * ve - e1 * vp)

theorem det_turn (W : StoppedWall.Ring x U V a b m i d f J c k) (s t l : Fin 7) (vp ve vg : ℝ) :
    det3 (x t - x s) (x l - x t) (view x vp ve vg) = det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) * turnOf a b m i d f J c k s t l vp ve vg := by
  rw [diff W t s, diff W l t, det_view]; rfl

/-- A face value from a vertex below the face. -/
theorem below (W : StoppedWall.Ring x U V a b m i d f J c k) {n : ℝ³} {Q : ℝ → ℝ → ℝ → ℝ} {p q : Fin 7} (h : Form x n Q) (l : ⟪n, x p - x q⟫ < 0) :
    Q (cp a i J p - cp a i J q) (ce a b d c p - ce a b d c q) (cg a m f k p - cg a m f k q) < 0 := by
  obtain ⟨τ, τ0, h⟩ := h
  rw [diff W p q, h] at l
  exact neg_of_mul_neg_right l τ0.le

/-- A linear function that is positive at `0` is positive next to `0`. -/
theorem small (α β : ℝ) (h : 0 < α) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < α + β * ε := by
  have : Tendsto (fun ε : ℝ => α + β * ε) (𝓝 0) (𝓝 α) := by
    have := (show Continuous fun ε : ℝ => α + β * ε by fun_prop).tendsto 0
    simpa using this
  exact (this.eventually_const_lt h).filter_mono nhdsWithin_le_nhds

theorem form_pos {n : ℝ³} {Q : ℝ → ℝ → ℝ → ℝ} (h : Form x n Q) {vp ve vg : ℝ} (s : 0 < Q vp ve vg) : 0 < ⟪n, view x vp ve vg⟫ := by
  obtain ⟨t, t0, h⟩ := h
  rw [h]; exact mul_pos t0 s

theorem form_neg {n : ℝ³} {Q : ℝ → ℝ → ℝ → ℝ} (h : Form x n Q) {vp ve vg : ℝ} (s : Q vp ve vg < 0) : ⟪n, view x vp ve vg⟫ < 0 := by
  obtain ⟨t, t0, h⟩ := h
  rw [h]; exact mul_neg_of_pos_of_neg t0 s

theorem form_nonpos {n : ℝ³} {Q : ℝ → ℝ → ℝ → ℝ} (h : Form x n Q) {vp ve vg : ℝ} (s : Q vp ve vg ≤ 0) : ⟪n, view x vp ve vg⟫ ≤ 0 := by
  obtain ⟨t, t0, h⟩ := h
  rw [h]; exact mul_nonpos_of_nonneg_of_nonpos t0.le s

/-- The faces and the equations of `HasBipyramidFaceLetters` are those of a ring. -/
theorem _root_.MinimalityExtra.HasBipyramidFaceLetters.ring (L : HasBipyramidFaceLetters x a b m i d f J c k R H s0 s1 G N u v F I) :
    ∃ U V : Fin 5 → ℝ³, StoppedWall.Ring x U V a b m i d f J c k := by
  choose U hU using fun j => (L.faces j).1
  choose V hV using fun j => (L.faces j).2
  have e : ({4, 0, 5} : Finset (Fin 7)) = {0, 4, 5} ∧ ({4, 0, 6} : Finset (Fin 7)) = {0, 4, 6} := by decide
  exact ⟨U, V, hU 0, hU 1, hU 2, hU 3, e.1 ▸ hU 4, hV 0, hV 1, hV 2, hV 3, e.2 ▸ hV 4, L.hm, L.hA, L.hB, L.c0, L.d0, L.iJ, L.J1⟩

/-- `HasBipyramidFaceLetters` does not restrict the solid: every ring has such letters. -/
theorem exists_faceLetters (W : StoppedWall.Ring x U V a b m i d f J c k) :
    ∃ R H s0 s1 G N u v F I, HasBipyramidFaceLetters x a b m i d f J c k R H s0 s1 G N u v F I := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, D0⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have j0 : 0 < 1 - J := sub_pos.2 W.J1
  have i1 : 0 < 1 - i := sub_pos.2 (W.iJ.trans W.J1)
  have Q : J * d + i * c ≠ 0 := (add_pos (mul_pos J0 W.d0) (mul_pos i0 W.c0)).ne'
  have Q' : c * (1 - i) + d * (1 - J) ≠ 0 := (add_pos (mul_pos W.c0 i1) (mul_pos W.d0 j0)).ne'
  obtain ⟨H, hH⟩ : ∃ H, H * (J * d + i * c) = d * (1 - k) + c * (1 - f) := ⟨_, div_mul_cancel₀ _ Q⟩
  obtain ⟨s0, hs⟩ : ∃ s0, s0 * (J * d + i * c) = i * (1 - k) - J * (1 - f) := ⟨_, div_mul_cancel₀ _ Q⟩
  have e1 : J * H + c * s0 + k = 1 := mul_right_cancel₀ Q (by linear_combination J * hH + c * hs)
  have e2 : i * H - d * s0 + f = 1 := mul_right_cancel₀ Q (by linear_combination i * hH - d * hs)
  obtain ⟨s1, es⟩ : ∃ s1, s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := ⟨_, div_mul_cancel₀ _ Q'⟩
  obtain ⟨R, hR⟩ : ∃ R, R * (1 - J) = c * s1 + k := ⟨_, div_mul_cancel₀ _ j0.ne'⟩
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u * b = m * G + 1 - a := ⟨_, div_mul_cancel₀ _ b0.ne'⟩
  obtain ⟨N, hN⟩ : ∃ N, N * (i * b - d) = b * (1 - f) + d * (m - a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 di).ne'⟩
  obtain ⟨v, hv⟩ : ∃ v, v * b = N + m - a := ⟨_, div_mul_cancel₀ _ b0.ne'⟩
  obtain ⟨F, hF⟩ : ∃ F, F * k = 1 - J - c := ⟨_, div_mul_cancel₀ _ k0.ne'⟩
  obtain ⟨I, hI⟩ : ∃ I, I * J = 1 - c - k := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
  have e4 : ({0, 4, 5} : Finset (Fin 7)) = {4, 0, 5} ∧ ({0, 4, 6} : Finset (Fin 7)) = {4, 0, 6} := by decide
  refine ⟨R, H, s0, s1, G, N, u, v, F, I, fun j => ?_, W.hm, W.hA, W.hB, W.c0, W.d0, W.iJ, W.J1, es, hR, e1, e2, hG, hu, hN, hv, hF, hI⟩
  fin_cases j
  exacts [⟨⟨_, W.a0⟩, _, W.b0⟩, ⟨⟨_, W.a1⟩, _, W.b1⟩, ⟨⟨_, W.a2⟩, _, W.b2⟩, ⟨⟨_, W.a3⟩, _, W.b3⟩, ⟨⟨_, e4.1 ▸ W.a4⟩, _, e4.2 ▸ W.b4⟩]

end MinimalityExtra.RingAndQuadrilateral
