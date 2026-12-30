module

public import MinimalityExtra.PentagonalBipyramid.Corner
public import MinimalityExtra.PerpendicularChords

@[expose] public section

/-!
# Thin solids in the corner case

The solids of the case that the outline `0 5 2 6` does not open are thin, and with the shape inequalities `NearWide` (or `Near'`) such a
solid is Rupert (`PerpendicularChordsAreRupert`): one chord is the edge `3 5`, the other one is level and joins the edges at `3` or their inner points,
from `5` to `6`, or from `2` to `0` if the angle between `w'` and `e'` is clearly obtuse.

Coordinates: the vertex `3` is the origin, `p`, `e`, `g` are the vectors to `5`, `4`, `6`.
-/

open Finset MinimalityExtra
open scoped RealInnerProductSpace

namespace MinimalityExtra.PentagonalBipyramid

namespace ThinCorner

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {p e g : ℝ³}

/-! ## Coordinates -/

/-- The vector with the coordinates `z` in the basis `p`, `e`, `g`. -/
def Φ (p e g z : ℝ³) : ℝ³ := z 0 • p + z 1 • e + z 2 • g

theorem det3_Φ (a b c : ℝ³) : det3 (Φ p e g a) (Φ p e g b) (Φ p e g c) = det3 a b c * det3 p e g := by
  simp only [det3, Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem Φ_sub (a b : ℝ³) : Φ p e g a - Φ p e g b = Φ p e g (a - b) := by
  simp only [Φ, PiLp.sub_apply]; module

theorem Φ_ne (D : det3 p e g ≠ 0) {z : ℝ³} (h : z 1 ≠ 0 ∨ z 2 ≠ 0 ∨ z 0 ≠ 0) : Φ p e g z ≠ 0 := by
  intro h0
  have k : ∀ a b : ℝ³, det3 z a b * det3 p e g = 0 := fun a b => by
    rw [← det3_Φ, h0]; simp [det3]
  have k0 : z 0 = 0 := by
    have := (mul_eq_zero.1 (k !₂[0, 1, 0] !₂[0, 0, 1])).resolve_right D
    simpa [det3] using this
  have k1 : z 1 = 0 := by
    have := (mul_eq_zero.1 (k !₂[0, 0, 1] !₂[1, 0, 0])).resolve_right D
    simpa [det3] using this
  have k2 : z 2 = 0 := by
    have := (mul_eq_zero.1 (k !₂[1, 0, 0] !₂[0, 1, 0])).resolve_right D
    simpa [det3] using this
  rcases h with h | h | h
  exacts [h k1, h k2, h k0]

/-- The coordinates of the seven vertices. -/
noncomputable def X (N : Nums) : Fin 7 → ℝ³ :=
  ![!₂[N.J, N.c, N.k], !₂[N.i, -N.d, N.f], !₂[1 / N.a, -N.b / N.a, N.m / N.a], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

theorem points {N : Nums} (R : N.Ring x U V) (a0 : N.a ≠ 0) (i : Fin 7) : x i - x 3 = Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) (X N i) := by
  fin_cases i
  · change x 0 - x 3 = _; rw [R.hA]; simp [Φ, X]
  · change x 1 - x 3 = _; rw [R.hB]; simp [Φ, X]; module
  · change x 2 - x 3 = _
    rw [R.hm]; simp [Φ, X]; match_scalars <;> field_simp
    all_goals ring
  · change x 3 - x 3 = _; simp [Φ, X]
  · change x 4 - x 3 = _; simp [Φ, X]
  · change x 5 - x 3 = _; simp [Φ, X]
  · change x 6 - x 3 = _; simp [Φ, X]

/-! ## The outline `0 5 2 6` -/

def cyc : Fin 4 → Fin 7 := ![0, 5, 2, 6]

theorem outline_of_rows {N : Nums} (D : det3 p e g ≠ 0) {o : ℝ³} (hx : ∀ i, x i - o = Φ p e g (X N i)) (U0 : ℝ³)
    (h : ∀ (s : Fin 4) (v : Fin 7), v ≠ cyc s → v ≠ cyc (s + 1) → det3 (X N (cyc (s + 1)) - X N (cyc s)) (X N v - X N (cyc s)) U0 < 0) :
    HasOutline x (Φ p e g U0) cyc := by
  have diff : ∀ i j, x i - x j = Φ p e g (X N i - X N j) := fun i j => by
    rw [← Φ_sub, ← hx, ← hx]; abel
  have key : ∀ s : Fin 4, ∃ m : ℝ³, ⟪m, Φ p e g U0⟫ = 0 ∧ ⟪m, x (cyc (s + 1)) - x (cyc s)⟫ = 0 ∧ ∀ j, j ≠ cyc s → j ≠ cyc (s + 1) → ⟪m, x j - x (cyc s)⟫ < 0 := by
    intro s
    set A := x (cyc (s + 1)) - x (cyc s) with hA
    set u := Φ p e g U0 with hu
    set δ := det3 p e g with hδ
    let n : ℝ³ := !₂[u 1 * A 2 - u 2 * A 1, u 2 * A 0 - u 0 * A 2, u 0 * A 1 - u 1 * A 0]
    have hn : ∀ w : ℝ³, ⟪n, w⟫ = det3 u A w := fun w => by
      simp [n, det3, PiLp.inner_apply, Fin.sum_univ_three]; ring
    refine ⟨δ • n, ?_, ?_, fun j h1 h2 => ?_⟩
    · rw [real_inner_smul_left, hn]; refine mul_eq_zero_of_right _ ?_; simp only [det3]; ring
    · rw [real_inner_smul_left, hn]; refine mul_eq_zero_of_right _ ?_; simp only [det3]; ring
    · rw [real_inner_smul_left, hn]
      have sw : det3 u A (x j - x (cyc s)) = det3 A (x j - x (cyc s)) u := by simp only [det3]; ring
      rw [sw, hA, diff, diff, hu, det3_Φ]
      have := h s j h1 h2
      have d2 : 0 < δ * δ := mul_self_pos.2 D
      linarith [mul_neg_of_pos_of_neg d2 this]
  refine ⟨fun h0 => ?_, key⟩
  have z : U0 = 0 := by
    by_contra hU
    refine Φ_ne D (z := U0) ?_ h0
    by_contra! c
    refine hU ?_
    ext i; fin_cases i
    exacts [c.2.2, c.1, c.2.1]
  have := h 0 1 (by decide) (by decide)
  simp [z, det3] at this

/-! ## The cone -/

/-- The three views, in coordinates. -/
def r2 (N : Nums) : ℝ³ := !₂[N.b * N.k + N.m * (N.J + N.c - 1), -(N.b * N.k), N.m * N.k]
def r3 (N : Nums) : ℝ³ := !₂[1, -N.b, N.m]
def r4 (N : Nums) : ℝ³ := !₂[N.J, -(N.J * N.b), N.J * N.b + N.c + N.k - 1]

/-- The rows of the outline, from the values at `r3`, at `p` and at `g`. -/
theorem row_neg {α β γ k J A1 z ρp ρ3 ρg D : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (eD : D = α * (k * ρ3 + A1 * ρp) + β * ρ3 + γ * (J * ρ3 + z * ρg)) (h3 : ρ3 ≤ 0) (h2 : k * ρ3 + A1 * ρp ≤ 0) (h4 : J * ρ3 + z * ρg ≤ 0)
    (s : ρ3 < 0 ∨ k * ρ3 + A1 * ρp < 0 ∨ J * ρ3 + z * ρg < 0) : D < 0 := by
  have a := mul_nonpos_of_nonneg_of_nonpos hα.le h2
  have b := mul_nonpos_of_nonneg_of_nonpos hβ.le h3
  have c := mul_nonpos_of_nonneg_of_nonpos hγ.le h4
  rcases s with s | s | s
  · linarith [mul_neg_of_pos_of_neg hβ s]
  · linarith [mul_neg_of_pos_of_neg hα s]
  · linarith [mul_neg_of_pos_of_neg hγ s]

/-- The signs of the case that the cone uses. -/
structure Signs (N : Nums) : Prop where
  A1 : 0 < (N.b - 1) * N.k - N.m * (1 - N.J - N.c)
  z : 0 < N.J * (N.b - N.m) + N.c + N.k - 1
  A3 : N.b * N.s0 ≤ N.H + N.m
  A4 : N.b * (N.J + N.c + N.k - 1) < N.c * (N.a - 1 + N.b - N.m)
  K : 0 < N.b * (1 - N.i) - N.d * (N.a - 1)
  Jk : N.J + N.k < 1
  ck : 1 < N.c + N.k
  Jc : 1 ≤ N.J + N.c
  am : N.m < N.a
  H0 : 0 < N.H
  wall : (N.d * (N.a - N.m) - N.b * (1 - N.f)) * ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)) < N.a * N.k * (N.i * N.b - N.d)
  P : N.b * (1 - N.f) + N.d * (N.m - N.a) ≤ 0

theorem signs {N : Nums} (L : N.Label) (h : N.LowFCorner) : Signs N := by
  obtain ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ := N
  obtain ⟨⟨A1, A2, A3, A4⟩, K0, _, _, Jc, _, Jk, _, bs, H0, ⟨ck, wall, _⟩, P⟩ := h
  have c0 : 0 < c := L.c0
  have b0 : 0 < b := L.b0
  have R1 : 1 - J < c * s1 + k := L.R1
  refine ⟨by dsimp only; linarith, by dsimp only; linarith, A3, A4, K0, Jk, ck, Jc, ?_, H0, wall, P⟩
  refine sub_pos.1 (pos_of_mul_pos_right (a := c) ?_ c0.le)
  have s : b * s1 < 1 := bs
  have q1 : 0 < b * (c * s1 + k - (1 - J)) := mul_pos b0 (by linarith)
  have q2 : 0 < c * (1 - b * s1) := mul_pos c0 (by linarith)
  have A4' : b * (J + c + k - 1) < c * (a - 1 + b - m) := A4
  show 0 < c * (a - m)
  linarith

/-- Signs that several rows use. -/
structure Facts (N : Nums) : Prop where
  a0 : 0 < N.a
  b0 : 0 < N.b
  m0 : 0 < N.m
  c0 : 0 < N.c
  d0 : 0 < N.d
  f0 : 0 < N.f
  i0 : 0 < N.i
  k0 : 0 < N.k
  J0 : 0 < N.J
  J1 : N.J < 1
  i1 : N.i < 1
  e1 : N.J * N.H + N.c * N.s0 + N.k = 1
  e2 : N.i * N.H - N.d * N.s0 + N.f = 1
  es : N.s1 * (N.c * (1 - N.i) + N.d * (1 - N.J)) = (1 - N.J) * N.f - (1 - N.i) * N.k
  mb : N.b * N.s1 < N.m
  di : N.d < N.i * N.b
  L0 : N.d * N.m < N.b * N.f
  ta : 0 < 1 / N.a
  rcm : N.b * (1 - N.J - N.k) < N.c * N.m
  ca : 0 < N.c * (N.a - 1) + N.b * (1 - N.J)
  ab : 0 < N.a + N.b - 1
  bk : 0 < N.b * N.k + N.c * N.m
  g2 : N.J * N.b * (1 / N.a) - N.b * (1 / N.a) - N.c + N.c * (1 / N.a) ≤ 0
  p2 : -(N.b * N.k * (1 / N.a)) - N.c * N.m * (1 / N.a) ≤ 0
  r56 : -(N.J * N.b) + N.b - N.b * N.k - N.c - N.c * N.m < 0
  p26 : N.b * N.k * (1 / N.a) - N.b * (1 / N.a) - N.c + N.c * N.m * (1 / N.a) ≤ 0
  g26 : -(N.J * N.b * (1 / N.a)) - N.c * (1 / N.a) ≤ 0
  h26 : -(N.J * N.b) - N.c < 0
  bt : 0 < N.b * (1 / N.a)

theorem facts {N : Nums} (L : N.Label) (S : Signs N) : Facts N := by
  obtain ⟨A1p, zp, A3, A4, K0, Jk, ck, Jc, am, H0, wall, P⟩ := S
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have c0 := L.c0
  have d0 := L.d0
  have f0 := L.f0
  have i0 := L.i0
  have k0 := L.k0
  have J0 := L.J0
  have J1 := L.J1
  have i1 := L.i1
  have e1 := L.e1
  have e2 := L.e2
  have es := L.es
  have R1 := L.R1
  have mb := L.mb
  have di := L.di
  have L0 := L.L0
  have s10 := L.s10
  have ta : 0 < 1 / N.a := by positivity
  have rcm : N.b * (1 - N.J - N.k) < N.c * N.m := by
    linarith [mul_lt_mul_of_pos_left (show 1 - N.J - N.k < N.c * N.s1 by linarith) b0, mul_lt_mul_of_pos_left mb c0]
  have ca : 0 < N.c * (N.a - 1) + N.b * (1 - N.J) := by
    linarith [mul_pos b0 k0, mul_pos c0 m0]
  have ab : 0 < N.a + N.b - 1 := by
    have : 0 < N.c * (N.a - 1 + N.b - N.m) := by
      linarith [mul_pos b0 (show 0 < N.J + N.c + N.k - 1 by linarith)]
    linarith [pos_of_mul_pos_right this c0.le]
  have bk : 0 < N.b * N.k + N.c * N.m := by positivity
  -- the rows
  have g2 : N.J * N.b * (1 / N.a) - N.b * (1 / N.a) - N.c + N.c * (1 / N.a) ≤ 0 := by
    have id : N.J * N.b * (1 / N.a) - N.b * (1 / N.a) - N.c + N.c * (1 / N.a) = -(N.c * (N.a - 1) + N.b * (1 - N.J)) / N.a := by
      field_simp; ring
    rw [id]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) a0.le
  have p2 : -(N.b * N.k * (1 / N.a)) - N.c * N.m * (1 / N.a) ≤ 0 := by
    linarith [mul_pos bk ta]
  have r56 : -(N.J * N.b) + N.b - N.b * N.k - N.c - N.c * N.m < 0 := by linarith
  have p26 : N.b * N.k * (1 / N.a) - N.b * (1 / N.a) - N.c + N.c * N.m * (1 / N.a) ≤ 0 := by
    have id : N.b * N.k * (1 / N.a) - N.b * (1 / N.a) - N.c + N.c * N.m * (1 / N.a) = -(N.b * (1 - N.k) + N.c * (N.a - N.m)) / N.a := by
      field_simp; ring
    rw [id]; refine div_nonpos_of_nonpos_of_nonneg ?_ a0.le
    linarith [mul_pos b0 (show 0 < 1 - N.k by linarith), mul_pos c0 (sub_pos.2 am)]
  have g26 : -(N.J * N.b * (1 / N.a)) - N.c * (1 / N.a) ≤ 0 := by
    linarith [mul_pos (mul_pos J0 b0) ta, mul_pos c0 ta]
  have h26 : -(N.J * N.b) - N.c < 0 := by linarith [mul_pos J0 b0]
  have bt : 0 < N.b * (1 / N.a) := mul_pos b0 ta
  exact ⟨a0, b0, m0, c0, d0, f0, i0, k0, J0, J1, i1, e1, e2, es, mb, di, L0, ta, rcm, ca, ab, bk, g2, p2, r56, p26, g26, h26, bt⟩

/-- A row with `ρ3 < 0`, `ρp ≤ 0` and `ρg ≤ 0`. -/
theorem row_simple {N : Nums} (S : Signs N) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (k0 : 0 < N.k) (J0 : 0 < N.J) {D ρp ρ3 ρg : ℝ}
    (eD : D = α * (N.k * ρ3 + ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)) * ρp) + β * ρ3 + γ * (N.J * ρ3 + (N.J * (N.b - N.m) + N.c + N.k - 1) * ρg))
    (h3 : ρ3 < 0) (hp : ρp ≤ 0) (hg : ρg ≤ 0) : D < 0 := by
  refine row_neg hα hβ hγ eD h3.le ?_ ?_ (Or.inl h3)
  · linarith [mul_neg_of_pos_of_neg k0 h3, mul_nonpos_of_nonneg_of_nonpos S.A1.le hp]
  · linarith [mul_neg_of_pos_of_neg J0 h3, mul_nonpos_of_nonneg_of_nonpos S.z.le hg]

theorem side05 {N : Nums} (L : N.Label) (S : Signs N) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (v : Fin 7)
    (h1 : v ≠ cyc 0) (h2 : v ≠ cyc (0 + 1)) : det3 (X N (cyc (0 + 1)) - X N (cyc 0)) (X N v - X N (cyc 0)) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
  obtain ⟨a0, b0, m0, c0, d0, f0, i0, k0, J0, J1, i1, e1, e2, es, mb, di, L0, ta, rcm, ca, ab, bk, g2, p2, r56, p26, g26, h26, bt⟩ := facts L S
  obtain ⟨A1p, zp, A3, A4, K0, Jk, ck, Jc, am, H0, wall, P⟩ := id S
  have v0 : det3 (X N 5 - X N 0) (X N 1 - X N 0) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
    refine row_simple S hα hβ hγ k0 J0 (ρp := -(N.c * N.f) - N.d * N.k) (ρg := N.J * N.d - N.c + N.c * N.i - N.d)
      (ρ3 := -(N.J * N.b * N.f) + N.J * N.d * N.m + N.b * N.f + N.b * N.i * N.k - N.b * N.k - N.c * N.f + N.c * N.i * N.m - N.c * N.m - N.d * N.k - N.d * N.m)
      (by simp [det3, X, r2, r3, r4]; ring) ?_ ?_ ?_
    · have id : -(N.J * N.b * N.f) + N.J * N.d * N.m + N.b * N.f + N.b * N.i * N.k - N.b * N.k - N.c * N.f + N.c * N.i * N.m - N.c * N.m - N.d * N.k - N.d * N.m =
          -((N.m - N.b * N.s1) * (N.c * (1 - N.i) + N.d * (1 - N.J))) - N.c * N.f - N.d * N.k := by
        linear_combination (-N.b) * es
      rw [id]
      have := mul_pos (sub_pos.2 mb) (add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1)))
      linarith [mul_pos c0 f0, mul_pos d0 k0]
    · linarith [mul_pos c0 f0, mul_pos d0 k0]
    · linarith [mul_pos c0 (sub_pos.2 i1), mul_pos d0 (sub_pos.2 J1)]
  have v1 : det3 (X N 5 - X N 0) (X N 2 - X N 0) (α • r2 N + β • r3 N + γ • r4 N) < 0 :=
    row_simple S hα hβ hγ k0 J0 (ρp := -(N.b * N.k * (1 / N.a)) - N.c * N.m * (1 / N.a)) (ρ3 := -(N.b * N.k) - N.c * N.m) (ρg := N.J * N.b * (1 / N.a) - N.b * (1 / N.a) - N.c + N.c * (1 / N.a))
      (by simp [det3, X, r2, r3, r4]; ring) (by linarith) p2 g2
  have v2 : det3 (X N 5 - X N 0) (X N 3 - X N 0) (α • r2 N + β • r3 N + γ • r4 N) < 0 :=
    row_simple S hα hβ hγ k0 J0 (ρp := 0) (ρ3 := -(N.b * N.k) - N.c * N.m) (ρg := -N.c) (by simp [det3, X, r2, r3, r4]; ring) (by linarith) le_rfl (by linarith)
  have v3 : det3 (X N 5 - X N 0) (X N 4 - X N 0) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
    have h3 : -(N.J * N.m) - N.b * N.k - N.c * N.m + N.k + N.m < 0 := by linarith
    refine row_neg (ρp := N.k) (ρ3 := -(N.J * N.m) - N.b * N.k - N.c * N.m + N.k + N.m) (ρg := 1 - N.J - N.c) (k := N.k) (J := N.J)
      (A1 := (N.b - 1) * N.k - N.m * (1 - N.J - N.c)) (z := N.J * (N.b - N.m) + N.c + N.k - 1) hα hβ hγ
      (by simp [det3, X, r2, r3, r4]; ring) h3.le (le_of_eq (by ring)) ?_ (Or.inl h3)
    linarith [mul_neg_of_pos_of_neg J0 h3, mul_nonpos_of_nonneg_of_nonpos zp.le (show 1 - N.J - N.c ≤ 0 by linarith)]
  have v4 : det3 (X N 5 - X N 0) (X N 6 - X N 0) (α • r2 N + β • r3 N + γ • r4 N) < 0 :=
    row_simple S hα hβ hγ k0 J0 (ρp := -N.c) (ρ3 := -(N.J * N.b) + N.b - N.b * N.k - N.c - N.c * N.m) (ρg := -N.c) (by simp [det3, X, r2, r3, r4]; ring) r56 (by linarith) (by linarith)
  fin_cases v <;> first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | assumption

theorem side52 {N : Nums} (L : N.Label) (S : Signs N) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (v : Fin 7)
    (h1 : v ≠ cyc 1) (h2 : v ≠ cyc (1 + 1)) : det3 (X N (cyc (1 + 1)) - X N (cyc 1)) (X N v - X N (cyc 1)) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
  obtain ⟨a0, b0, m0, c0, d0, f0, i0, k0, J0, J1, i1, e1, e2, es, mb, di, L0, ta, rcm, ca, ab, bk, g2, p2, r56, p26, g26, h26, bt⟩ := facts L S
  obtain ⟨A1p, zp, A3, A4, K0, Jk, ck, Jc, am, H0, wall, P⟩ := id S
  have w0 : det3 (X N 2 - X N 5) (X N 0 - X N 5) (α • r2 N + β • r3 N + γ • r4 N) < 0 :=
    row_simple S hα hβ hγ k0 J0 (ρp := -(N.b * N.k * (1 / N.a)) - N.c * N.m * (1 / N.a)) (ρ3 := -(N.b * N.k) - N.c * N.m) (ρg := N.J * N.b * (1 / N.a) - N.b * (1 / N.a) - N.c + N.c * (1 / N.a))
      (by simp [det3, X, r2, r3, r4]; ring) (by linarith) p2 g2
  have w1 : det3 (X N 2 - X N 5) (X N 1 - X N 5) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
    refine row_simple S hα hβ hγ k0 J0 (ρp := -(N.b * N.f * (1 / N.a)) + N.d * N.m * (1 / N.a)) (ρ3 := -(N.b * N.f) + N.d * N.m)
      (ρg := N.b * N.i * (1 / N.a) - N.b * (1 / N.a) + N.d - N.d * (1 / N.a)) (by simp [det3, X, r2, r3, r4]; ring) (by linarith) ?_ ?_
    · linarith [mul_pos (sub_pos.2 L0) ta]
    · have id : N.b * N.i * (1 / N.a) - N.b * (1 / N.a) + N.d - N.d * (1 / N.a) = -(N.b * (1 - N.i) - N.d * (N.a - 1)) / N.a := by
        field_simp; ring
      rw [id]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) a0.le
  have w2 : det3 (X N 2 - X N 5) (X N 3 - X N 5) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
    have h4 : N.J * 0 + (N.J * (N.b - N.m) + N.c + N.k - 1) * (-(N.b * (1 / N.a))) < 0 := by
      linarith [mul_pos zp (mul_pos b0 ta)]
    refine row_neg (ρp := 0) (ρ3 := 0) (ρg := -(N.b * (1 / N.a))) (k := N.k) (J := N.J) (A1 := (N.b - 1) * N.k - N.m * (1 - N.J - N.c))
      (z := N.J * (N.b - N.m) + N.c + N.k - 1) hα hβ hγ (by simp [det3, X, r2, r3, r4]; ring) le_rfl (le_of_eq (by ring)) h4.le (Or.inr (Or.inr h4))
  have w3 : det3 (X N 2 - X N 5) (X N 4 - X N 5) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
    refine row_simple S hα hβ hγ k0 J0 (ρp := -(N.m * (1 / N.a))) (ρ3 := -N.m) (ρg := -1 - N.b * (1 / N.a) + 1 / N.a)
      (by simp [det3, X, r2, r3, r4]; ring) (by linarith) (by linarith [mul_pos m0 ta]) ?_
    have id : -1 - N.b * (1 / N.a) + 1 / N.a = -(N.a + N.b - 1) / N.a := by field_simp; ring
    rw [id]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) a0.le
  have w4 : det3 (X N 2 - X N 5) (X N 6 - X N 5) (α • r2 N + β • r3 N + γ • r4 N) < 0 :=
    row_simple S hα hβ hγ k0 J0 (ρp := -(N.b * (1 / N.a))) (ρ3 := -N.b) (ρg := -(N.b * (1 / N.a))) (by simp [det3, X, r2, r3, r4]; ring) (by linarith) (by linarith) (by linarith)
  fin_cases v <;> first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | assumption

theorem side26 {N : Nums} (L : N.Label) (S : Signs N) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (v : Fin 7)
    (h1 : v ≠ cyc 2) (h2 : v ≠ cyc (2 + 1)) : det3 (X N (cyc (2 + 1)) - X N (cyc 2)) (X N v - X N (cyc 2)) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
  obtain ⟨a0, b0, m0, c0, d0, f0, i0, k0, J0, J1, i1, e1, e2, es, mb, di, L0, ta, rcm, ca, ab, bk, g2, p2, r56, p26, g26, h26, bt⟩ := facts L S
  obtain ⟨A1p, zp, A3, A4, K0, Jk, ck, Jc, am, H0, wall, P⟩ := id S
  have y0 : det3 (X N 6 - X N 2) (X N 0 - X N 2) (α • r2 N + β • r3 N + γ • r4 N) < 0 :=
    row_simple S hα hβ hγ k0 J0 (ρp := N.b * N.k * (1 / N.a) - N.b * (1 / N.a) - N.c + N.c * N.m * (1 / N.a)) (ρ3 := -(N.J * N.b) - N.c) (ρg := -(N.J * N.b * (1 / N.a)) - N.c * (1 / N.a))
      (by simp [det3, X, r2, r3, r4]; ring) h26 p26 g26
  have y1 : det3 (X N 6 - X N 2) (X N 1 - X N 2) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
    have h3 : -(N.b * N.i) + N.d < 0 := by linarith
    have gg : -(N.b * N.i * (1 / N.a)) + N.d * (1 / N.a) < 0 := by
      linarith [mul_pos (sub_pos.2 di) ta]
    have h4 : N.J * (-(N.b * N.i) + N.d) + (N.J * (N.b - N.m) + N.c + N.k - 1) * (-(N.b * N.i * (1 / N.a)) + N.d * (1 / N.a)) < 0 := by
      linarith [mul_neg_of_pos_of_neg J0 h3, mul_neg_of_pos_of_neg zp gg]
    have h2 : N.k * (-(N.b * N.i) + N.d) + ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)) * (N.b * N.f * (1 / N.a) - N.b * (1 / N.a) + N.d - N.d * N.m * (1 / N.a)) < 0 := by
      have id : N.k * (-(N.b * N.i) + N.d) + ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)) * (N.b * N.f * (1 / N.a) - N.b * (1 / N.a) + N.d - N.d * N.m * (1 / N.a)) =
          ((N.d * (N.a - N.m) - N.b * (1 - N.f)) * ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)) - N.a * N.k * (N.i * N.b - N.d)) / N.a := by
        field_simp; ring
      rw [id]; exact div_neg_of_neg_of_pos (by linarith) a0
    exact row_neg hα hβ hγ (by simp [det3, X, r2, r3, r4]; ring) h3.le h2.le h4.le (Or.inl h3)
  have y2 : det3 (X N 6 - X N 2) (X N 3 - X N 2) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
    have h2 : N.k * 0 + ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)) * (-(N.b * (1 / N.a))) < 0 := by
      linarith [mul_pos A1p bt]
    refine row_neg (ρp := -(N.b * (1 / N.a))) (ρ3 := 0) (ρg := 0) (k := N.k) (J := N.J) (A1 := (N.b - 1) * N.k - N.m * (1 - N.J - N.c))
      (z := N.J * (N.b - N.m) + N.c + N.k - 1) hα hβ hγ (by simp [det3, X, r2, r3, r4]; ring) le_rfl h2.le (le_of_eq (by ring)) (Or.inr (Or.inl h2))
  have y3 : det3 (X N 6 - X N 2) (X N 4 - X N 2) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
    refine row_simple S hα hβ hγ k0 J0 (ρp := -1 - N.b * (1 / N.a) + N.m * (1 / N.a)) (ρ3 := -1) (ρg := -(1 / N.a))
      (by simp [det3, X, r2, r3, r4]; ring) (by norm_num) ?_ (by linarith)
    have id : -1 - N.b * (1 / N.a) + N.m * (1 / N.a) = -(N.a + N.b - N.m) / N.a := by field_simp; ring
    rw [id]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) a0.le
  have y4 : det3 (X N 6 - X N 2) (X N 5 - X N 2) (α • r2 N + β • r3 N + γ • r4 N) < 0 :=
    row_simple S hα hβ hγ k0 J0 (ρp := -(N.b * (1 / N.a))) (ρ3 := -N.b) (ρg := -(N.b * (1 / N.a))) (by simp [det3, X, r2, r3, r4]; ring) (by linarith) (by linarith) (by linarith)
  fin_cases v <;> first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | assumption

theorem side60 {N : Nums} (L : N.Label) (S : Signs N) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (v : Fin 7)
    (h1 : v ≠ cyc 3) (h2 : v ≠ cyc (3 + 1)) : det3 (X N (cyc (3 + 1)) - X N (cyc 3)) (X N v - X N (cyc 3)) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
  obtain ⟨a0, b0, m0, c0, d0, f0, i0, k0, J0, J1, i1, e1, e2, es, mb, di, L0, ta, rcm, ca, ab, bk, g2, p2, r56, p26, g26, h26, bt⟩ := facts L S
  obtain ⟨A1p, zp, A3, A4, K0, Jk, ck, Jc, am, H0, wall, P⟩ := id S
  have z0 : det3 (X N 0 - X N 6) (X N 1 - X N 6) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
    have id3 : -(N.J * N.b) + N.J * N.b * N.f - N.J * N.d * N.m + N.b * N.i - N.b * N.i * N.k - N.c + N.c * N.f - N.c * N.i * N.m - N.d + N.d * N.k =
        -((N.i * N.c + N.J * N.d) * (N.m + N.H - N.b * N.s0)) := by
      have hk : N.k = 1 - N.J * N.H - N.c * N.s0 := by linarith
      have hf : N.f = 1 - N.i * N.H + N.d * N.s0 := by linarith
      rw [hk, hf]; ring
    have q : 0 < N.i * N.c + N.J * N.d := by positivity
    have h3 : -(N.J * N.b) + N.J * N.b * N.f - N.J * N.d * N.m + N.b * N.i - N.b * N.i * N.k - N.c + N.c * N.f - N.c * N.i * N.m - N.d + N.d * N.k ≤ 0 := by
      rw [id3]; exact neg_nonpos.2 (mul_nonneg q.le (by linarith))
    have hp : -N.c + N.c * N.f - N.d + N.d * N.k < 0 := by
      have id : -N.c + N.c * N.f - N.d + N.d * N.k = -(N.H * (N.c * N.i + N.d * N.J)) := by
        have hk : N.k = 1 - N.J * N.H - N.c * N.s0 := by linarith
        have hf : N.f = 1 - N.i * N.H + N.d * N.s0 := by linarith
        rw [hk, hf]; ring
      rw [id]; exact neg_neg_of_pos (mul_pos H0 (by positivity))
    have hg : -(N.J * N.d) - N.c * N.i < 0 := by linarith [mul_pos J0 d0, mul_pos c0 i0]
    have h2 : N.k * (-(N.J * N.b) + N.J * N.b * N.f - N.J * N.d * N.m + N.b * N.i - N.b * N.i * N.k - N.c + N.c * N.f - N.c * N.i * N.m - N.d + N.d * N.k) +
        ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)) * (-N.c + N.c * N.f - N.d + N.d * N.k) < 0 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos k0.le h3, mul_neg_of_pos_of_neg A1p hp]
    refine row_neg hα hβ hγ (ρp := -N.c + N.c * N.f - N.d + N.d * N.k)
      (ρ3 := -(N.J * N.b) + N.J * N.b * N.f - N.J * N.d * N.m + N.b * N.i - N.b * N.i * N.k - N.c + N.c * N.f - N.c * N.i * N.m - N.d + N.d * N.k)
      (ρg := -(N.J * N.d) - N.c * N.i) (k := N.k) (J := N.J) (A1 := (N.b - 1) * N.k - N.m * (1 - N.J - N.c))
      (z := N.J * (N.b - N.m) + N.c + N.k - 1) (by simp [det3, X, r2, r3, r4]; ring) h3 h2.le ?_ (Or.inr (Or.inl h2))
    linarith [mul_nonpos_of_nonneg_of_nonpos J0.le h3, mul_neg_of_pos_of_neg zp hg]
  have z1 : det3 (X N 0 - X N 6) (X N 2 - X N 6) (α • r2 N + β • r3 N + γ • r4 N) < 0 :=
    row_simple S hα hβ hγ k0 J0 (ρp := N.b * N.k * (1 / N.a) - N.b * (1 / N.a) - N.c + N.c * N.m * (1 / N.a)) (ρ3 := -(N.J * N.b) - N.c) (ρg := -(N.J * N.b * (1 / N.a)) - N.c * (1 / N.a))
      (by simp [det3, X, r2, r3, r4]; ring) h26 p26 g26
  have z2 : det3 (X N 0 - X N 6) (X N 3 - X N 6) (α • r2 N + β • r3 N + γ • r4 N) < 0 :=
    row_simple S hα hβ hγ k0 J0 (ρp := -N.c) (ρ3 := -(N.J * N.b) - N.c) (ρg := 0) (by simp [det3, X, r2, r3, r4]; ring) h26 (by linarith) le_rfl
  have z3 : det3 (X N 0 - X N 6) (X N 4 - X N 6) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
    have h3 : 1 - N.J * N.b + N.J * N.m - N.c - N.k < 0 := by
      linarith
    refine row_neg (ρp := 1 - N.c - N.k) (ρ3 := 1 - N.J * N.b + N.J * N.m - N.c - N.k) (ρg := N.J) (k := N.k) (J := N.J)
      (A1 := (N.b - 1) * N.k - N.m * (1 - N.J - N.c)) (z := N.J * (N.b - N.m) + N.c + N.k - 1) hα hβ hγ
      (by simp [det3, X, r2, r3, r4]; ring) h3.le ?_ (le_of_eq (by ring)) (Or.inl h3)
    linarith [mul_neg_of_pos_of_neg k0 h3, mul_nonpos_of_nonneg_of_nonpos A1p.le (show 1 - N.c - N.k ≤ 0 by linarith)]
  have z4 : det3 (X N 0 - X N 6) (X N 5 - X N 6) (α • r2 N + β • r3 N + γ • r4 N) < 0 :=
    row_simple S hα hβ hγ k0 J0 (ρp := -N.c) (ρ3 := -(N.J * N.b) + N.b - N.b * N.k - N.c - N.c * N.m) (ρg := -N.c) (by simp [det3, X, r2, r3, r4]; ring) r56 (by linarith) (by linarith)
  fin_cases v <;> first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | assumption

/-- All rows are negative inside the cone. -/
theorem cone_rows {N : Nums} (L : N.Label) (S : Signs N) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (s : Fin 4) (v : Fin 7)
    (h1 : v ≠ cyc s) (h2 : v ≠ cyc (s + 1)) : det3 (X N (cyc (s + 1)) - X N (cyc s)) (X N v - X N (cyc s)) (α • r2 N + β • r3 N + γ • r4 N) < 0 := by
  fin_cases s
  exacts [side05 L S hα hβ hγ v h1 h2, side52 L S hα hβ hγ v h1 h2, side26 L S hα hβ hγ v h1 h2, side60 L S hα hβ hγ v h1 h2]

/-- **The cone.** The views in the cone of `r2`, `r3`, `r4` have the outline `0 5 2 6`. -/
theorem cone {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.LowFCorner) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    HasOutline x (Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) (α • r2 N + β • r3 N + γ • r4 N)) cyc :=
  outline_of_rows R.pos.2.2.2.2.2.2.2 (points R L.a0.ne') _ fun s v h1 h2 => cone_rows L (signs L h) hα hβ hγ s v h1 h2

/-! ## The heights -/

theorem injective {N : Nums} (R : N.Ring x U V) : Function.Injective x := by
  have key : ∀ i j : Fin 7, i ≠ j → ∃ s : Finset (Fin 7), ∃ n : ℝ³, IsOuterNormal x s n ∧ ((i ∈ s ∧ j ∉ s) ∨ (j ∈ s ∧ i ∉ s)) := by
    intro i j hij
    have c : ∀ i j : Fin 7, i ≠ j →
        ¬(i ∈ ({0,1,5} : Finset (Fin 7)) ↔ j ∈ ({0,1,5} : Finset (Fin 7))) ∨ ¬(i ∈ ({1,2,5} : Finset (Fin 7)) ↔ j ∈ ({1,2,5} : Finset (Fin 7))) ∨
        ¬(i ∈ ({2,3,5} : Finset (Fin 7)) ↔ j ∈ ({2,3,5} : Finset (Fin 7))) ∨ ¬(i ∈ ({0,4,5} : Finset (Fin 7)) ↔ j ∈ ({0,4,5} : Finset (Fin 7))) ∨
        ¬(i ∈ ({0,1,6} : Finset (Fin 7)) ↔ j ∈ ({0,1,6} : Finset (Fin 7))) := by decide
    have d : ∀ {s : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x s n → ¬(i ∈ s ↔ j ∈ s) →
        ∃ s : Finset (Fin 7), ∃ n : ℝ³, IsOuterNormal x s n ∧ ((i ∈ s ∧ j ∉ s) ∨ (j ∈ s ∧ i ∉ s)) := fun {s n} hn h =>
      ⟨s, n, hn, by tauto⟩
    rcases c i j hij with h | h | h | h | h
    exacts [d R.a0 h, d R.a1 h, d R.a2 h, d R.a4 h, d R.b0 h]
  intro i j h
  by_contra hij
  obtain ⟨s, n, hn, q | q⟩ := key i j hij
  · have := (hn i q.1 j).2 q.2; rw [h] at this; exact lt_irrefl _ this
  · have := (hn j q.1 i).2 q.2; rw [h] at this; exact lt_irrefl _ this

/-- `5` and `6` are at least as high as `0` and `2`. -/
def High (x : Fin 7 → ℝ³) (u : ℝ³) : Prop := ⟪x 0, u⟫ ≤ ⟪x 5, u⟫ ∧ ⟪x 2, u⟫ ≤ ⟪x 5, u⟫ ∧ ⟪x 0, u⟫ ≤ ⟪x 6, u⟫ ∧ ⟪x 2, u⟫ ≤ ⟪x 6, u⟫

/-- `5` and `6` are at most as high as `0` and `2`. -/
def Low (x : Fin 7 → ℝ³) (u : ℝ³) : Prop := ⟪x 5, u⟫ ≤ ⟪x 0, u⟫ ∧ ⟪x 5, u⟫ ≤ ⟪x 2, u⟫ ∧ ⟪x 6, u⟫ ≤ ⟪x 0, u⟫ ∧ ⟪x 6, u⟫ ≤ ⟪x 2, u⟫

theorem high_or_low (hx : Function.Injective x) {u : ℝ³} (h : HasOutline x u cyc) (hL : ¬ IsLocallyRupert (univ.image x)) : High x u ∨ Low x u := by
  rcases quadrilateralOutlineAlternates x u cyc hx (by decide) h hL with h | h
  · change max ⟪x 5, u⟫ ⟪x 6, u⟫ ≤ min ⟪x 0, u⟫ ⟪x 2, u⟫ at h
    simp only [max_le_iff, le_min_iff] at h
    exact .inr ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩
  · change max ⟪x 0, u⟫ ⟪x 2, u⟫ ≤ min ⟪x 5, u⟫ ⟪x 6, u⟫ at h
    simp only [max_le_iff, le_min_iff] at h
    exact .inl ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- What holds at all views `u + t • w`, `t > 0`, holds at `u` too, if it is closed. -/
theorem limit {S : Set ℝ³} (hS : IsClosed S) {u w : ℝ³} (h : ∀ t : ℝ, 0 < t → u + t • w ∈ S) : u ∈ S := by
  have c : IsClosed ((fun t : ℝ => u + t • w) ⁻¹' S) := hS.preimage (by fun_prop)
  have : closure (Set.Ioi (0 : ℝ)) ⊆ (fun t : ℝ => u + t • w) ⁻¹' S := c.closure_subset_iff.2 h
  rw [closure_Ioi] at this
  simpa using this (Set.self_mem_Ici)

theorem closed_high (x : Fin 7 → ℝ³) : IsClosed {u | High x u ∨ Low x u} := by
  have c : ∀ i j : Fin 7, IsClosed {u : ℝ³ | ⟪x i, u⟫ ≤ ⟪x j, u⟫} := fun i j => isClosed_le (by fun_prop) (by fun_prop)
  exact ((c 0 5).inter ((c 2 5).inter ((c 0 6).inter (c 2 6)))).union ((c 5 0).inter ((c 5 2).inter ((c 6 0).inter (c 6 2))))

/-- **Each of the three views is high or low.** -/
theorem rays {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.LowFCorner) (hL : ¬ IsLocallyRupert (univ.image x)) (r : ℝ³)
    (hr : r = r2 N ∨ r = r3 N ∨ r = r4 N) :
    High x (Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) r) ∨ Low x (Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) r) := by
  refine limit (closed_high x) (w := Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) (r2 N + r3 N + r4 N)) fun t ht => ?_
  refine high_or_low (injective R) ?_ hL
  have key : ∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ → α • r2 N + β • r3 N + γ • r4 N = r + t • (r2 N + r3 N + r4 N) →
      HasOutline x (Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) r + t • Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) (r2 N + r3 N + r4 N)) cyc := by
    intro α β γ hα hβ hγ eq
    have : Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) r + t • Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) (r2 N + r3 N + r4 N) =
        Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) (α • r2 N + β • r3 N + γ • r4 N) := by
      rw [eq]; simp only [Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; module
    rw [this]; exact cone R L h hα hβ hγ
  rcases hr with rfl | rfl | rfl
  · exact key (1 + t) t t (by linarith) ht ht (by module)
  · exact key t (1 + t) t ht (by linarith) ht (by module)
  · exact key t t (1 + t) ht ht (by linarith) (by module)

/-! ## Theorem A -/

/-- The four heights in numbers, with `N = ⟪p, u⟫`, `E = ⟪e, u⟫`, `W = ⟪w, u⟫`. -/
theorem bounds {a b c k m J ω N W E : ℝ} (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (k0 : 0 < k) (m0 : 0 < m) (J0 : 0 < J) (Jk : J + k < 1)
    (η0 : a ≤ m + 1) (am : m ≤ a) (br : b * (J + c + k - 1) < c * (a - 1 + b - m)) (ω1 : (1 - J - k) * (b / m) / c ≤ ω) (ω2 : (1 - J - k) / (1 - k) ≤ ω)
    (h1 : m / a * W ≤ -((1 + m - a) / a * N)) (h2 : (1 + m - a) / a * N - (1 - m / a) * W ≤ b / m * E)
    (h3 : (c + k * (b / m)) * E ≤ (1 - J - k) * N - k * W) (h4 : -((1 - J - k) * N) ≤ (1 - k) * W + (b / m - c - k * (b / m)) * E) :
    0 ≤ N ∧ E ≤ (1 - J - k) / c * N ∧ (1 + m - a) / b * N ≤ E ∧ W ≤ -((1 + m - a) / m * N) ∧ -(ω * N) ≤ W := by
  have k1 : 0 < 1 - k := by linarith
  have W1 : W ≤ -((1 + m - a) / m * N) := by
    have : W = a / m * (m / a * W) := by field_simp
    have e : a / m * -((1 + m - a) / a * N) = -((1 + m - a) / m * N) := by field_simp
    rw [this, ← e]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have E0 : (1 + m - a) / b * N ≤ E := by
    have q : 0 ≤ 1 - m / a := by rw [sub_nonneg, div_le_one a0]; exact am
    have s := mul_le_mul_of_nonneg_left W1 q
    have e : (1 + m - a) / a * N - (1 - m / a) * -((1 + m - a) / m * N) = b / m * ((1 + m - a) / b * N) := by field_simp; ring
    have : b / m * ((1 + m - a) / b * N) ≤ b / m * E := by rw [← e]; linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have E1 : E ≤ (1 - J - k) / c * N := by
    have s3 := mul_le_mul_of_nonneg_left h3 k1.le
    have s4 := mul_le_mul_of_nonneg_left h4 k0.le
    have : c * E ≤ (1 - J - k) * N := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ c0]; linarith
  have N0 : 0 ≤ N := by
    have q : 0 < (1 - J - k) / c - (1 + m - a) / b := by
      rw [sub_pos, div_lt_div_iff₀ b0 c0]; linarith
    refine nonneg_of_mul_nonneg_right (a := (1 - J - k) / c - (1 + m - a) / b) ?_ q
    linarith
  have E00 : 0 ≤ E := le_trans (mul_nonneg (div_nonneg (by linarith) b0.le) N0) E0
  refine ⟨N0, E1, E0, W1, ?_⟩
  refine le_of_mul_le_mul_left ?_ k1
  rcases le_or_gt 0 (b / m - c - k * (b / m)) with G | G
  · have s := mul_le_mul_of_nonneg_left E1 G
    have e : (b / m - c - k * (b / m)) * ((1 - J - k) / c * N) = (1 - k) * ((1 - J - k) * (b / m) / c * N) - (1 - J - k) * N := by field_simp; ring
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ω1 N0) k1.le
    linarith
  · have s := mul_nonpos_of_nonpos_of_nonneg G.le E00
    have e : (1 - J - k) * N = (1 - k) * ((1 - J - k) / (1 - k) * N) := by field_simp
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ω2 N0) k1.le
    linarith

/-- The shape inequalities of the whole class that theorem A uses beyond the case: `a - 1 ≤ m ≤ b`. -/
structure Mid (N : Nums) : Prop where
  η0 : N.a ≤ N.m + 1
  mb : N.m ≤ N.b

noncomputable def q (N : Nums) : ℝ := N.b + (N.c + N.k - 1) / N.J
noncomputable def l2 (N : Nums) : ℝ := N.k / (N.k * (N.b / N.m) + N.J + N.c - 1 + N.k)
noncomputable def l3 (N : Nums) : ℝ := N.m / (1 + N.m)
noncomputable def l4 (N : Nums) : ℝ := q N / (1 + q N)
noncomputable def s4 (N : Nums) : ℝ := (N.b / N.m * q N - N.b) / (1 + q N)
noncomputable def ω (N : Nums) : ℝ := max ((1 - N.J - N.k) * (N.b / N.m) / N.c) ((1 - N.J - N.k) / (1 - N.k))

/-- The three views, scaled to `p + λ w (+ s e)`. -/
noncomputable def v2 (N : Nums) (p w : ℝ³) : ℝ³ := p + l2 N • w
noncomputable def v3 (N : Nums) (p w : ℝ³) : ℝ³ := p + l3 N • w
noncomputable def v4 (N : Nums) (p e w : ℝ³) : ℝ³ := p + l4 N • w + s4 N • e

structure Lam (N : Nums) : Prop where
  D2 : 0 < N.k * (N.b / N.m) + N.J + N.c - 1 + N.k
  q0 : 0 < q N
  qm : N.m < q N
  l20 : 0 ≤ l2 N
  l21 : l2 N < 1
  l30 : 0 ≤ l3 N
  l31 : l3 N < 1
  l40 : 0 ≤ l4 N
  l41 : l4 N < 1
  s40 : 0 < s4 N
  ω0 : 0 ≤ ω N
  ω1 : ω N < 1

theorem lam {N : Nums} (L : N.Label) (S : Signs N) (M : Mid N) : Lam N := by
  have b0 := L.b0
  have m0 := L.m0
  have k0 := L.k0
  have J0 := L.J0
  have c0 := L.c0
  have ck := S.ck
  have Jk := S.Jk
  have K1 : 1 ≤ N.b / N.m := by rw [one_le_div m0]; exact M.mb
  have kK : N.k ≤ N.k * (N.b / N.m) := le_mul_of_one_le_right k0.le K1
  have D2 : 0 < N.k * (N.b / N.m) + N.J + N.c - 1 + N.k := by linarith
  have qb : N.b < q N := by
    unfold q; linarith [div_pos (show 0 < N.c + N.k - 1 by linarith) J0]
  have q0 : 0 < q N := b0.trans qb
  have qm : N.m < q N := lt_of_le_of_lt M.mb qb
  have l21 : l2 N < 1 := by
    unfold l2; rw [div_lt_one D2]
    linarith [S.z, mul_pos J0 (sub_pos.2 (lt_of_le_of_lt M.mb (lt_add_one N.b))), S.Jc, mul_pos k0 (show 0 < N.b / N.m by positivity)]
  have s40 : 0 < s4 N := by
    unfold s4
    refine div_pos ?_ (by linarith)
    have : N.b / N.m * q N - N.b = N.b / N.m * (q N - N.m) := by field_simp
    rw [this]; exact mul_pos (by positivity) (sub_pos.2 qm)
  have rb : (1 - N.J - N.k) * N.b < N.c * N.m := by
    linarith [mul_lt_mul_of_pos_left (show 1 - N.J - N.k < N.c * N.s1 by linarith [L.R1]) b0, mul_lt_mul_of_pos_left L.mb c0]
  have ω1 : ω N < 1 := by
    refine max_lt ?_ ?_
    · rw [div_lt_one c0, mul_div_assoc', div_lt_iff₀ m0]; exact rb
    · rw [div_lt_one (by linarith)]; linarith
  have ω0 : 0 ≤ ω N := le_trans (div_nonneg (by linarith) (by linarith)) (le_max_right _ _)
  refine ⟨D2, q0, qm, div_nonneg k0.le D2.le, l21, div_nonneg m0.le (by linarith), ?_, div_nonneg q0.le (by linarith), ?_, s40, ω0, ω1⟩
  · unfold l3; rw [div_lt_one (by linarith)]; linarith
  · unfold l4; rw [div_lt_one (by linarith)]; linarith

/-- The bounds of theorem A at a view `u`. -/
def Box (N : Nums) (p e w u : ℝ³) : Prop :=
  0 ≤ ⟪p, u⟫ ∧ ⟪e, u⟫ ≤ (1 - N.J - N.k) / N.c * ⟪p, u⟫ ∧ (1 + N.m - N.a) / N.b * ⟪p, u⟫ ≤ ⟪e, u⟫ ∧
    ⟪w, u⟫ ≤ -((1 + N.m - N.a) / N.m * ⟪p, u⟫) ∧ -(ω N * ⟪p, u⟫) ≤ ⟪w, u⟫

theorem box_of_high {N : Nums} (R : N.Ring x U V) (L : N.Label) (S : Signs N) (M : Mid N) {u : ℝ³} (h : High x u) :
    Box N (x 5 - x 3) (x 4 - x 3) (x 6 - x 3 - (x 5 - x 3) - (N.b / N.m) • (x 4 - x 3)) u := by
  have a0 := L.a0
  have m0 := L.m0
  have pt := points R a0.ne'
  have v : ∀ i, ⟪x i, u⟫ = ⟪x 3, u⟫ + (X N i 0 * ⟪x 5 - x 3, u⟫ + X N i 1 * ⟪x 4 - x 3, u⟫ + X N i 2 * ⟪x 6 - x 3, u⟫) := fun i => by
    have e : x i = x 3 + Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) (X N i) := by rw [← pt i]; abel
    conv_lhs => rw [e]
    simp only [Φ, inner_add_left, real_inner_smul_left]
  obtain ⟨h50, h52, h60, h62⟩ := h
  rw [v 0, v 5] at h50
  rw [v 2, v 5] at h52
  rw [v 0, v 6] at h60
  rw [v 2, v 6] at h62
  simp [X] at h50 h52 h60 h62
  have ew : ⟪x 6 - x 3 - (x 5 - x 3) - (N.b / N.m) • (x 4 - x 3), u⟫ = ⟪x 6 - x 3, u⟫ - ⟪x 5 - x 3, u⟫ - N.b / N.m * ⟪x 4 - x 3, u⟫ := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
  unfold Box
  rw [ew]
  generalize ⟪x 5 - x 3, u⟫ = n at *
  generalize ⟪x 4 - x 3, u⟫ = E at *
  generalize ⟪x 6 - x 3, u⟫ = G at *
  obtain ⟨W, rfl⟩ : ∃ W, G = W + n + N.b / N.m * E := ⟨G - n - N.b / N.m * E, by ring⟩
  have s : W + n + N.b / N.m * E - n - N.b / N.m * E = W := by ring
  rw [s]
  have e2 : N.m / N.a * (W + n + N.b / N.m * E) = N.m / N.a * (W + n) + N.b / N.a * E := by field_simp
  rw [e2] at h52 h62
  refine bounds a0 L.b0 L.c0 L.k0 m0 L.J0 S.Jk M.η0 S.am.le S.A4 (le_max_left _ _) (le_max_right _ _) ?_ ?_ ?_ ?_
  · linear_combination h52 - n * mul_inv_cancel₀ a0.ne'
  · linear_combination h62 - n * mul_inv_cancel₀ a0.ne'
  · linear_combination h50
  · linear_combination h60

/-- **Theorem A.** If the solid is not locally Rupert, the bounds hold at the three views, and `⟪p, u⟫ ≥ 0` there. -/
theorem theoremA {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.LowFCorner) (M : Mid N) (hL : ¬ IsLocallyRupert (univ.image x))
    {p e w : ℝ³} (hp : p = x 5 - x 3) (he : e = x 4 - x 3) (hw : w = x 6 - x 3 - (x 5 - x 3) - (N.b / N.m) • (x 4 - x 3)) :
    Box N p e w (v2 N p w) ∧ Box N p e w (v3 N p w) ∧ Box N p e w (v4 N p e w) := by
  have S := signs L h
  have l := lam L S M
  have D : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := R.pos.2.2.2.2.2.2.2
  have p0 : p ≠ 0 := by
    intro c
    apply D; rw [← hp, c]; simp [det3]
  have m0 := L.m0
  have k0 := L.k0
  have J0 := L.J0
  have D2 := l.D2
  have q0 := l.q0
  -- a low view is impossible
  have key : ∀ (r u : ℝ³) (κ : ℝ), (r = r2 N ∨ r = r3 N ∨ r = r4 N) → 0 < κ → Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) r = κ • u →
      (Box N p e w (-u) → u = 0) → u ≠ 0 → Box N p e w u := by
    intro r u κ hr κ0 eq low u0
    have scale : ∀ i j : Fin 7, ⟪x i, Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) r⟫ ≤ ⟪x j, Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) r⟫ → ⟪x i, u⟫ ≤ ⟪x j, u⟫ := by
      intro i j c
      rw [eq, real_inner_smul_right, real_inner_smul_right] at c
      exact le_of_mul_le_mul_left c κ0
    rw [hp, he, hw]
    rcases rays R L h hL r hr with c | c
    · exact box_of_high R L S M ⟨scale _ _ c.1, scale _ _ c.2.1, scale _ _ c.2.2.1, scale _ _ c.2.2.2⟩
    · refine absurd (low ?_) u0
      rw [hp, he, hw]
      have neg : ∀ i j : Fin 7, ⟪x i, u⟫ ≤ ⟪x j, u⟫ → ⟪x j, -u⟫ ≤ ⟪x i, -u⟫ := fun i j c => by
        rw [inner_neg_right, inner_neg_right]; linarith
      exact box_of_high R L S M ⟨neg _ _ (scale _ _ c.1), neg _ _ (scale _ _ c.2.1), neg _ _ (scale _ _ c.2.2.1), neg _ _ (scale _ _ c.2.2.2)⟩
  have zero : ∀ u : ℝ³, ⟪u, u⟫ ≤ 0 → u = 0 := fun u c => inner_self_eq_zero.1 (le_antisymm c real_inner_self_nonneg)
  have eqΦ : ∀ z : ℝ³, Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) z = z 0 • p + z 1 • e + z 2 • (w + p + (N.b / N.m) • e) := fun z => by
    rw [hp, he, hw, Φ]; module
  -- on `p + λ w`
  have flat : ∀ lam : ℝ, 0 ≤ lam → lam < 1 → Box N p e w (-(p + lam • w)) → p + lam • w = 0 := by
    intro lam h0 h1 B
    obtain ⟨b1, _, _, _, b5⟩ := B
    simp only [inner_neg_right] at b1 b5
    refine zero _ ?_
    have : ⟪p + lam • w, p + lam • w⟫ = ⟪p, p + lam • w⟫ + lam * ⟪w, p + lam • w⟫ := by
      rw [inner_add_left, real_inner_smul_left]
    rw [this]
    have n0 : ⟪p, p + lam • w⟫ ≤ 0 := by linarith
    have s := mul_le_mul_of_nonneg_left (show ⟪w, p + lam • w⟫ ≤ ω N * -⟪p, p + lam • w⟫ by linarith) h0
    have t : lam * ω N ≤ 1 := (mul_le_mul h1.le l.ω1.le l.ω0 zero_le_one).trans (one_mul 1).le
    have := mul_le_mul_of_nonneg_right t (neg_nonneg.2 n0)
    linarith
  have ne : ∀ (lam σ : ℝ), 0 ≤ lam → lam < 1 → p + lam • w + σ • e ≠ 0 := by
    intro lam σ h0 h1 c
    have : Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) !₂[1 - lam, σ - lam * (N.b / N.m), lam] = 0 := by
      rw [eqΦ, ← c]; simp; module
    exact Φ_ne D (Or.inr (Or.inr (by simp; linarith))) this
  have ne' : ∀ (lam : ℝ), 0 ≤ lam → lam < 1 → p + lam • w ≠ 0 := fun lam h0 h1 => by
    simpa using ne lam 0 h0 h1
  refine ⟨?_, ?_, ?_⟩
  · refine key (r2 N) (v2 N p w) (N.m * (N.k * (N.b / N.m) + N.J + N.c - 1 + N.k)) (.inl rfl) (mul_pos m0 D2) ?_
      (flat _ l.l20 l.l21) (ne' _ l.l20 l.l21)
    rw [eqΦ, v2, l2]
    have a : N.m * (N.k * (N.b / N.m) + N.J + N.c - 1 + N.k) * (N.k / (N.k * (N.b / N.m) + N.J + N.c - 1 + N.k)) = N.m * N.k := by
      rw [mul_assoc, mul_div_cancel₀ _ D2.ne']
    have b : N.m * (N.k * (N.b / N.m) + N.J + N.c - 1 + N.k) = N.b * N.k + N.m * (N.J + N.c - 1) + N.m * N.k := by field_simp; ring
    have c : N.m * N.k * (N.b / N.m) = N.b * N.k := by field_simp
    conv_rhs => rw [smul_add, smul_smul, a, b]
    simp [r2]
    match_scalars
    · ring
    · linear_combination c
    · ring
  · refine key (r3 N) (v3 N p w) (1 + N.m) (.inr (.inl rfl)) (by linarith) ?_ (flat _ l.l30 l.l31) (ne' _ l.l30 l.l31)
    rw [eqΦ, v3, l3]
    have a : (1 + N.m) * (N.m / (1 + N.m)) = N.m := mul_div_cancel₀ _ (by linarith)
    have c : N.m * (N.b / N.m) = N.b := mul_div_cancel₀ _ m0.ne'
    conv_rhs => rw [smul_add, smul_smul, a]
    simp [r3]
    match_scalars
    · ring
    · linear_combination c
    · ring
  · refine key (r4 N) (v4 N p e w) (N.J * (1 + q N)) (.inr (.inr rfl)) (mul_pos J0 (by linarith)) ?_ ?_ (ne _ _ l.l40 l.l41)
    · have q1 : (1 + q N) ≠ 0 := by linarith
      have a : N.J * (1 + q N) * l4 N = N.J * q N := by unfold l4; field_simp
      have b : N.J * (1 + q N) * s4 N = N.J * (N.b / N.m * q N - N.b) := by unfold s4; field_simp
      have c : N.J * q N = N.J * N.b + N.c + N.k - 1 := by
        unfold q; rw [mul_add, mul_div_cancel₀ _ J0.ne']; ring
      rw [eqΦ, v4]
      conv_rhs => rw [smul_add, smul_add, smul_smul, smul_smul, a, b]
      simp [r4]
      rw [← c]
      module
    · intro B
      obtain ⟨b1, _, b3, _, b5⟩ := B
      simp only [inner_neg_right] at b1 b3 b5
      refine zero _ ?_
      have gen : ∀ z : ℝ³, ⟪v4 N p e w, z⟫ = ⟪p, z⟫ + l4 N * ⟪w, z⟫ + s4 N * ⟪e, z⟫ := fun z => by
        rw [v4, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have this := gen (v4 N p e w)
      rw [this]
      have n0 : ⟪p, v4 N p e w⟫ ≤ 0 := by linarith
      have η : 0 ≤ (1 + N.m - N.a) / N.b := div_nonneg (by linarith [M.η0]) L.b0.le
      have E0 : ⟪e, v4 N p e w⟫ ≤ 0 := by
        have := mul_nonneg η (neg_nonneg.2 n0)
        linarith
      have s := mul_le_mul_of_nonneg_left (show ⟪w, v4 N p e w⟫ ≤ ω N * -⟪p, v4 N p e w⟫ by linarith) l.l40
      have t : l4 N * ω N ≤ 1 := (mul_le_mul l.l41.le l.ω1.le l.ω0 zero_le_one).trans (one_mul 1).le
      have := mul_le_mul_of_nonneg_right t (neg_nonneg.2 n0)
      have := mul_nonpos_of_nonneg_of_nonpos l.s40.le E0
      linarith

/-! ## Theorem B -/

/-- The shape inequalities of theorem B, without the last one (`Tilt`). `K = b / m`, `r = 1 - J - k`; the inequality `r` is `K (r / c) ≤ 147/5000`. -/
structure Range (N : Nums) : Prop where
  J : 167 / 200 ≤ N.J
  c : 9 / 10 ≤ N.c
  a : 33 ≤ N.a
  η0 : N.a ≤ N.m + 1
  K : N.b ≤ 113 / 100 * N.m
  r : (1 - N.J - N.k) * N.b ≤ 147 / 5000 * (N.c * N.m)
  f : N.f ≤ 1

/-- The inequality that gives `|e|² ≤ β |p|²`. -/
def Tilt (N : Nums) (β : ℝ) : Prop :=
  (1 + s4 N * ((1 - N.J - N.k) / N.c) + (l4 N - l3 N) / (l3 N - l2 N)) * ((1 - N.J - N.k) / N.c) ≤
    β * s4 N + (1 - l3 N / (l3 N - l2 N) * (N.b / N.m * ((1 - N.J - N.k) / N.c))) * ((1 + N.m - N.a) / N.b)

/-- Theorem B in numbers: `P = |p|²`, `pw = ⟪p, w⟫` and so on; `ρ = r / c`. -/
theorem thin_numbers {l2 l3 l4 s ρ K W A β η0 ηm ω P pw ww pe we ee : ℝ} (P0 : 0 < P) (ww0 : 0 ≤ ww) (ee0 : 0 ≤ ee)
    (l20 : 0 ≤ l2) (l2b : l2 ≤ 31 / 200) (l3b : 32 / 33 ≤ l3) (l31 : l3 ≤ 1) (l34 : l3 ≤ l4) (l40 : 0 ≤ l4) (s0 : 0 < s) (s1 : s ≤ 3 / 20)
    (K1 : 1 ≤ K) (ρ0 : 0 ≤ ρ) (ρW : K * ρ ≤ W) (W1 : W ≤ 147 / 5000) (WA : W ≤ A * (32 / 33 - 31 / 200)) (η00 : 0 ≤ η0) (ηm0 : 0 ≤ ηm) (ωb : ω ≤ K * ρ)
    (S3 : (1 + s * ρ + (l4 - l3) / (l3 - l2)) * ρ ≤ β * s + (1 - l3 / (l3 - l2) * (K * ρ)) * η0)
    (n2 : 0 ≤ P + l2 * pw) (E2u : pe + l2 * we ≤ ρ * (P + l2 * pw)) (E2l : η0 * (P + l2 * pw) ≤ pe + l2 * we)
    (W2u : pw + l2 * ww ≤ -(ηm * (P + l2 * pw))) (W2l : -(ω * (P + l2 * pw)) ≤ pw + l2 * ww)
    (n3 : 0 ≤ P + l3 * pw) (E3l : η0 * (P + l3 * pw) ≤ pe + l3 * we) (W3u : pw + l3 * ww ≤ -(ηm * (P + l3 * pw)))
    (n4 : 0 ≤ P + l4 * pw + s * pe) (E4u : pe + l4 * we + s * ee ≤ ρ * (P + l4 * pw + s * pe))
    (W4u : pw + l4 * ww + s * we ≤ -(ηm * (P + l4 * pw + s * pe)))
    (C4 : (P + l4 * pw + s * pe) ^ 2 ≤ P * ((P + l4 * pw + s * pe) + l4 * (pw + l4 * ww + s * we) + s * (pe + l4 * we + s * ee))) :
    ww ≤ A * P ∧ ee ≤ β * P ∧ -(7 / 200 * P) ≤ pw ∧ pw ≤ 0 ∧ pw ≤ -(ηm * (193 / 200 * P)) ∧ -(57 / 10000 * P) ≤ K * pe ∧ K * (pe - ρ * P) ≤ 57 / 10000 * P := by
  have pw0 : pw ≤ 0 := by
    have := mul_nonneg l20 ww0
    have := mul_nonneg ηm0 n2
    linarith
  have N2 : P + l2 * pw ≤ P := by linarith [mul_nonpos_of_nonneg_of_nonpos l20 pw0]
  have W3 : pw + l3 * ww ≤ 0 := by linarith [mul_nonneg ηm0 n3]
  have Kρ0 : 0 ≤ K * ρ := mul_nonneg (by linarith) ρ0
  have wN : ω * (P + l2 * pw) ≤ K * ρ * P := mul_le_mul ωb N2 n2 Kρ0
  have l32 : 0 < l3 - l2 := by linarith
  have Kw : (l3 - l2) * ww ≤ K * ρ * P := by linarith
  have KP : K * ρ * P ≤ 147 / 5000 * P := mul_le_mul_of_nonneg_right (ρW.trans W1) P0.le
  have wd : (32 / 33 - 31 / 200) * ww ≤ (l3 - l2) * ww := mul_le_mul_of_nonneg_right (by linarith) ww0
  have Ww : ww ≤ A * P := by
    have h := mul_le_mul_of_nonneg_right (ρW.trans WA) P0.le
    refine le_of_mul_le_mul_left (a := 32 / 33 - 31 / 200) ?_ (by norm_num)
    linarith
  have pwl : -(7 / 200 * P) ≤ pw := by
    have := mul_le_mul_of_nonneg_right l2b ww0
    linarith
  -- the sharp lower bound of `pw`
  obtain ⟨z, hz⟩ : ∃ z, z = l3 / (l3 - l2) * (K * ρ) := ⟨_, rfl⟩
  have zd : (l3 - l2) * z = l3 * (K * ρ) := by rw [hz]; field_simp
  have pwz : -(z * P) ≤ pw := by
    refine le_of_mul_le_mul_left (a := l3 - l2) ?_ l32
    have a := mul_le_mul_of_nonneg_left Kw l20
    have b := mul_le_mul_of_nonneg_left (show -(K * ρ * P) - l2 * ww ≤ pw by linarith) l32.le
    have c : (l3 - l2) * -(z * P) = -(l3 * (K * ρ) * P) := by linear_combination (-P) * zd
    rw [c]; linarith
  rw [← hz] at S3
  have l3pw : pw ≤ l3 * pw := by linarith [mul_le_mul_of_nonpos_right l31 pw0]
  have N3 : (1 - z) * P ≤ P + l3 * pw := by linarith
  have pwη : pw ≤ -(ηm * (193 / 200 * P)) := by
    have := mul_le_mul_of_nonneg_left (show 193 / 200 * P ≤ P + l3 * pw by linarith) ηm0
    have := mul_nonneg (show 0 ≤ l3 by linarith) ww0
    linarith
  have N4 : P + l4 * pw + s * pe ≤ (1 + s * ρ) * P := by
    have a : l4 * (pw + l4 * ww + s * we) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos l40 (by linarith [mul_nonneg ηm0 n4])
    have b := mul_le_mul_of_nonneg_left E4u s0.le
    have d : (P + l4 * pw + s * pe) * (P + l4 * pw + s * pe) ≤ ((1 + s * ρ) * P) * (P + l4 * pw + s * pe) := by
      have := mul_le_mul_of_nonneg_left (show (P + l4 * pw + s * pe) + l4 * (pw + l4 * ww + s * we) + s * (pe + l4 * we + s * ee) ≤
        (1 + s * ρ) * (P + l4 * pw + s * pe) by linarith) P0.le
      linarith
    rcases n4.lt_or_eq with h | h
    · exact le_of_mul_le_mul_right d h
    · rw [← h]; positivity
  have ρN4 := mul_le_mul_of_nonneg_left N4 ρ0
  have Ee : ee ≤ β * P := by
    set th := (l4 - l3) / (l3 - l2) with hth
    have th0 : 0 ≤ th := div_nonneg (by linarith) l32.le
    have ex : pe + l4 * we = (1 + th) * (pe + l3 * we) - th * (pe + l2 * we) := by
      have : th * (l3 - l2) = l4 - l3 := div_mul_cancel₀ _ l32.ne'
      linear_combination (-we) * this
    have a := mul_le_mul_of_nonneg_left E3l (show 0 ≤ 1 + th by linarith)
    have b := mul_le_mul_of_nonneg_left (E2u.trans (mul_le_mul_of_nonneg_left N2 ρ0)) th0
    have d : η0 * ((1 - z) * P) ≤ (1 + th) * (η0 * (P + l3 * pw)) := by
      have := mul_le_mul_of_nonneg_left N3 η00
      have := mul_nonneg th0 (mul_nonneg η00 n3)
      linarith
    have e' := mul_le_mul_of_nonneg_right S3 P0.le
    have : s * ee ≤ s * (β * P) := by linarith
    exact le_of_mul_le_mul_left this s0
  -- `⟪w, e⟫` is small
  have K0 : 0 ≤ K := by linarith
  have Kl2 : 0 ≤ K * l2 := mul_nonneg K0 l20
  have up : K * (l2 * we) ≤ 57 / 10000 * P := by
    rcases le_or_gt we 0 with h | h
    · linarith [mul_nonpos_of_nonneg_of_nonpos Kl2 h]
    · have a : (l4 - l2) * we ≤ ρ * ((1 + s * ρ) * P) := by
        linarith [mul_nonneg s0.le ee0, mul_nonneg η00 n2]
      have b : (32 / 33 - 31 / 200) * we ≤ (l4 - l2) * we := mul_le_mul_of_nonneg_right (by linarith) h.le
      have ρ1 : ρ ≤ 147 / 5000 := by linarith [le_mul_of_one_le_left ρ0 K1]
      have sρ : s * ρ ≤ 3 / 20 * (147 / 5000) := mul_le_mul s1 ρ1 ρ0 (by norm_num)
      have c := mul_le_mul_of_nonneg_left (b.trans a) K0
      have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show 1 + s * ρ ≤ 1 + 3 / 20 * (147 / 5000) by linarith) P0.le) Kρ0
      have g := mul_le_mul_of_nonneg_right l2b (mul_nonneg K0 h.le)
      linarith
  have lo : -(57 / 10000 * P) ≤ K * (l2 * we) := by
    rcases le_or_gt 0 we with h | h
    · linarith [mul_nonneg Kl2 h]
    · have a : -(ρ * P) ≤ (l3 - l2) * we := by
        linarith [mul_nonneg η00 n3, E2u.trans (mul_le_mul_of_nonneg_left N2 ρ0)]
      have b : (l3 - l2) * we ≤ (32 / 33 - 31 / 200) * we := mul_le_mul_of_nonpos_right (by linarith) h.le
      have c := mul_le_mul_of_nonneg_left (a.trans b) K0
      have g := mul_le_mul_of_nonpos_right l2b (mul_nonpos_of_nonneg_of_nonpos K0 h.le)
      linarith
  refine ⟨Ww, Ee, pwl, pw0, pwη, ?_, ?_⟩
  · linarith [mul_nonneg K0 ((mul_nonneg η00 n2).trans E2l)]
  · linarith [mul_le_mul_of_nonneg_left (E2u.trans (mul_le_mul_of_nonneg_left N2 ρ0)) K0]

/-- What theorem B says about `w = g - p - K e` and `e`. -/
structure Thin (N : Nums) (A β : ℝ) (p e w : ℝ³) : Prop where
  ww : ⟪w, w⟫ ≤ A * ⟪p, p⟫
  ee : ⟪e, e⟫ ≤ β * ⟪p, p⟫
  pwl : -(7 / 200 * ⟪p, p⟫) ≤ ⟪p, w⟫
  pwu : ⟪p, w⟫ ≤ 0
  pwη : ⟪p, w⟫ ≤ -((1 + N.m - N.a) / N.m * (193 / 200 * ⟪p, p⟫))
  pel : -(57 / 10000 * ⟪p, p⟫) ≤ N.b / N.m * ⟪p, e⟫
  peu : N.b / N.m * (⟪p, e⟫ - (1 - N.J - N.k) / N.c * ⟪p, p⟫) ≤ 57 / 10000 * ⟪p, p⟫

/-- Consequences of the label and the case: `K' = c + k K ≤ K` and `1 ≤ K`, for `K = b / m`. -/
theorem Kbounds {N : Nums} (L : N.Label) (S : Signs N) (h : N.LowFCorner) : N.b * N.k + N.c * N.m < N.b ∧ N.m < N.b ∧ N.c < 1 := by
  obtain ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ := N
  obtain ⟨⟨_, _, _, A4⟩, K0, _, fd, _, _, _, c1, _⟩ := h
  have b0 : 0 < b := L.b0
  have c0 : 0 < c := L.c0
  have d0 : 0 < d := L.d0
  have m0 : 0 < m := L.m0
  have ck : 1 < c + k := S.ck
  have cd : c * (1 - i) < J * d := J_cd L fd
  have r1 : c * (a - 1) < b * J := by
    refine lt_of_mul_lt_mul_right (a := d) ?_ d0.le
    linarith [mul_lt_mul_of_pos_left K0 c0, mul_lt_mul_of_pos_left cd b0]
  have q : b * k + c * m < b := by linarith
  refine ⟨q, ?_, c1⟩
  show m < b
  refine lt_of_mul_lt_mul_left (a := c) ?_ c0.le
  linarith [mul_lt_mul_of_pos_left ck b0]

theorem Range.mid {N : Nums} (g : Range N) (L : N.Label) (h : N.LowFCorner) : Mid N := ⟨g.η0, (Kbounds L (signs L h) h).2.1.le⟩

/-- The numbers of the class that both later steps use. -/
structure Sizes (N : Nums) : Prop where
  K1 : 1 ≤ N.b / N.m
  K2 : N.b / N.m ≤ 113 / 100
  K' : N.c + N.k * (N.b / N.m) ≤ N.b / N.m
  k0 : 0 < N.k
  k1 : N.k ≤ 33 / 200
  r0 : 0 ≤ (1 - N.J - N.k) / N.c
  r1 : N.b / N.m * ((1 - N.J - N.k) / N.c) ≤ 147 / 5000

theorem Range.sizes {N : Nums} (g : Range N) (L : N.Label) (h : N.LowFCorner) : Sizes N := by
  have S := signs L h
  have m0 := L.m0
  have c0 := L.c0
  obtain ⟨q, mb, _⟩ := Kbounds L S h
  refine ⟨by rw [one_le_div m0]; exact mb.le, by rw [div_le_iff₀ m0]; exact g.K, ?_, L.k0, by linarith [g.J, S.Jk], div_nonneg (by linarith [S.Jk]) c0.le, ?_⟩
  · have e : N.c + N.k * (N.b / N.m) = (N.b * N.k + N.c * N.m) / N.m := by field_simp; ring
    rw [e]; exact div_le_div_of_nonneg_right q.le m0.le
  · rw [div_mul_div_comm, div_le_iff₀ (mul_pos m0 c0)]; linarith [g.r]

/-- `s4 ≤ 3/20`. -/
theorem Range.s4_le {N : Nums} (g : Range N) (L : N.Label) (h : N.LowFCorner) : s4 N ≤ 3 / 20 := by
  have S := signs L h
  have Z := g.sizes L h
  have l := lam L S (g.mid L h)
  have J0 := L.J0
  have q1 : (N.c + N.k - 1) / N.J ≤ 1 / 5 := by
    rw [div_le_iff₀ J0]; linarith [Z.k1, g.J, (Kbounds L S h).2.2]
  have q2 : N.b ≤ q N := by unfold q; linarith [div_pos (show 0 < N.c + N.k - 1 by linarith [S.ck]) J0]
  have q3 : q N ≤ N.b + 1 / 5 := by unfold q; linarith
  have b32 : 32 ≤ N.b := by linarith [g.a, g.η0, (g.mid L h).mb]
  unfold s4
  rw [div_le_iff₀ (by linarith [l.q0])]
  linarith [mul_le_mul_of_nonneg_right Z.K2 l.q0.le]

/-- **Thin.** -/
theorem thinBounds {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.LowFCorner) (g : Range N) {W A β : ℝ}
    (hW : N.b / N.m * ((1 - N.J - N.k) / N.c) ≤ W) (W1 : W ≤ 147 / 5000) (WA : W ≤ A * (32 / 33 - 31 / 200)) (S3 : Tilt N β)
    (hL : ¬ IsLocallyRupert (univ.image x))
    {p e w : ℝ³} (hp : p = x 5 - x 3) (he : e = x 4 - x 3) (hw : w = x 6 - x 3 - (x 5 - x 3) - (N.b / N.m) • (x 4 - x 3)) : Thin N A β p e w := by
  have S := signs L h
  have M := g.mid L h
  have l := lam L S M
  have Z := g.sizes L h
  obtain ⟨B2, B3, B4⟩ := theoremA R L h M hL hp he hw
  have D : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := R.pos.2.2.2.2.2.2.2
  have P0 : 0 < ⟪p, p⟫ := real_inner_self_pos.2 fun c => by
    apply D; rw [← hp, c]; simp [det3]
  have m0 := L.m0
  have k0 := L.k0
  have c0 := L.c0
  have m32 : 32 ≤ N.m := by linarith [g.a, g.η0]
  have l2b : l2 N ≤ 31 / 200 := by
    unfold l2; rw [div_le_iff₀ l.D2]
    have : N.k ≤ N.k * (N.b / N.m) := le_mul_of_one_le_right k0.le Z.K1
    linarith [g.J, g.c, Z.k1]
  have l3b : 32 / 33 ≤ l3 N := by
    unfold l3; rw [le_div_iff₀ (by linarith)]; linarith
  have l34 : l3 N ≤ l4 N := by
    unfold l3 l4; rw [div_le_div_iff₀ (by linarith) (by linarith [l.q0])]; linarith [l.qm]
  have r0 : 0 ≤ 1 - N.J - N.k := by linarith [S.Jk]
  have ωb : ω N ≤ N.b / N.m * ((1 - N.J - N.k) / N.c) := by
    refine max_le (le_of_eq (by ring)) ?_
    have k1 : 0 < 1 - N.k := by linarith [Z.k1]
    have e : N.b / N.m * ((1 - N.J - N.k) / N.c) = (1 - N.J - N.k) * (N.b / (N.m * N.c)) := by field_simp
    rw [e, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ r0
    rw [div_le_div_iff₀ k1 (mul_pos m0 c0)]; linarith [(Kbounds L S h).1]
  have η00 : 0 ≤ (1 + N.m - N.a) / N.b := div_nonneg (by linarith [g.η0]) L.b0.le
  have ηm0 : 0 ≤ (1 + N.m - N.a) / N.m := div_nonneg (by linarith [g.η0]) m0.le
  have f2 : ∀ (lam : ℝ) (z : ℝ³), ⟪z, p + lam • w⟫ = ⟪z, p⟫ + lam * ⟪z, w⟫ := fun lam z => by
    rw [inner_add_right, real_inner_smul_right]
  have f4 : ∀ z : ℝ³, ⟪z, v4 N p e w⟫ = ⟪z, p⟫ + l4 N * ⟪z, w⟫ + s4 N * ⟪z, e⟫ := fun z => by
    rw [v4, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have C4 : ⟪p, v4 N p e w⟫ ^ 2 ≤ ⟪p, p⟫ * ⟪v4 N p e w, v4 N p e w⟫ := by
    rw [sq]; exact real_inner_mul_inner_self_le p _
  have self : ⟪v4 N p e w, v4 N p e w⟫ = ⟪p, v4 N p e w⟫ + l4 N * ⟪w, v4 N p e w⟫ + s4 N * ⟪e, v4 N p e w⟫ := by
    conv_lhs => arg 2; unfold v4
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [self] at C4
  obtain ⟨a1, a2, a3, a4, a5⟩ := B2
  obtain ⟨b1, _, b3, b4, _⟩ := B3
  obtain ⟨c1, c2, _, c4, _⟩ := B4
  simp only [v2, v3, f2, f4, real_inner_comm p w, real_inner_comm p e, real_inner_comm w e] at a1 a2 a3 a4 a5 b1 b3 b4 c1 c2 c4 C4
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := thin_numbers P0 real_inner_self_nonneg real_inner_self_nonneg l.l20 l2b l3b l.l31.le l34 l.l40 l.s40 (g.s4_le L h)
    Z.K1 Z.r0 hW W1 WA η00 ηm0 ωb S3 a1 a2 a3 a4 a5 b1 b3 b4 c1 c2 c4 C4
  exact ⟨t1, t2, t3, t4, t5, t6, t7⟩

/-! ## The planar inequality -/

/-- One chord of length at least `P L + q x + r s`; `l`, with the parts `x`, `s`, is the shorter side of the parallelogram and `L` the longer one.
The right side is concave in `L`, so the ends `L = A0`, `L = T` suffice. -/
theorem planar {A0 T L l x s B P q r y0 y1 : ℝ} (l0 : 0 < l) (lL : l ≤ L) (lA : l ≤ A0) (LT : L ≤ T) (AT : A0 < T) (TA : T + A0 < 1) (x0 : 0 ≤ x) (s0 : 0 ≤ s)
    (xs : x ^ 2 + s ^ 2 = l ^ 2) (h0 : y0 * l ≤ x) (h1 : x ≤ y1 * l) (P0 : 0 ≤ P) (hB : P * L + q * x + r * s ≤ B)
    (e1 : ∀ y S : ℝ, 0 ≤ y → y ≤ 1 → y0 ≤ y → y ≤ y1 → 0 ≤ S → y ^ 2 + S ^ 2 = 1 → S < (P + q * y + r * S) * (1 - A0 - A0 * y))
    (e2 : A0 < L → ∀ y S : ℝ, 0 ≤ y → y ≤ 1 → y0 ≤ y → y ≤ y1 → 0 ≤ S → y ^ 2 + S ^ 2 = 1 → S < (P * (T / A0) + q * y + r * S) * (1 - T - A0 * y)) :
    (x + L) * B + s < B := by
  obtain ⟨y, rfl⟩ : ∃ y, x = l * y := ⟨x / l, by field_simp⟩
  obtain ⟨S, rfl⟩ : ∃ S, s = l * S := ⟨s / l, by field_simp⟩
  have A0' : 0 < A0 := l0.trans_le lA
  have y0' : 0 ≤ y := nonneg_of_mul_nonneg_right x0 l0
  have S0 : 0 ≤ S := nonneg_of_mul_nonneg_right s0 l0
  have yS : y ^ 2 + S ^ 2 = 1 := by
    refine mul_left_cancel₀ (pow_pos l0 2).ne' ?_; linear_combination xs
  have y1' : y ≤ 1 := by nlinarith [sq_nonneg S]
  have a : y0 ≤ y := le_of_mul_le_mul_left (by linarith) l0
  have b : y ≤ y1 := le_of_mul_le_mul_left (by linarith) l0
  have E1 := e1 y S y0' y1' a b S0 yS
  have Ay : A0 * y ≤ A0 := mul_le_of_le_one_right A0'.le y1'
  have ly : l * y ≤ A0 * y := mul_le_mul_of_nonneg_right lA y0'
  have pos : 0 < P + q * y + r * S := pos_of_mul_pos_left (S0.trans_lt E1) (by linarith)
  -- it suffices to have the inequality for one unit of `l`
  have fin : ∀ M : ℝ, 0 < M → l * M ≤ B → S < M * (1 - L - A0 * y) → (l * y + L) * B + l * S < B := by
    intro M M0 MB h
    have z : 0 < 1 - L - A0 * y := by linarith
    have h1 := mul_lt_mul_of_pos_left h l0
    have h2 := mul_le_mul_of_nonneg_right MB z.le
    have h3 := mul_le_mul_of_nonneg_left (show 1 - L - A0 * y ≤ 1 - L - l * y by linarith) ((mul_pos l0 M0).le.trans MB)
    linarith
  rcases le_or_gt L A0 with c | c
  · refine fin _ pos ?_ (E1.trans_le (mul_le_mul_of_nonneg_left (by linarith) pos.le))
    linarith [mul_le_mul_of_nonneg_left lL P0]
  · have r1 : 1 ≤ L / A0 := by rw [one_le_div A0']; exact c.le
    have pr := mul_le_mul_of_nonneg_left r1 P0
    refine fin (P * (L / A0) + q * y + r * S) (by linarith) ?_ ?_
    · have : l * (L / A0) ≤ L := by
        rw [mul_div_assoc', div_le_iff₀ A0']; linarith [mul_le_mul_of_nonneg_left lA (l0.le.trans lL)]
      linarith [mul_le_mul_of_nonneg_left this P0]
    · have E2 := e2 c y S y0' y1' a b S0 yS
      have k := mul_nonneg (div_nonneg P0 A0'.le) (mul_nonneg (mul_nonneg (sub_nonneg.2 c.le) (sub_nonneg.2 LT)) (sub_pos.2 AT).le)
      have k1 := mul_le_mul_of_nonneg_left E1.le (sub_nonneg.2 LT)
      have k2 := mul_lt_mul_of_pos_left E2 (sub_pos.2 c)
      refine lt_of_mul_lt_mul_left (a := T - A0) ?_ (sub_pos.2 AT).le
      have id : (T - A0) * ((P * (L / A0) + q * y + r * S) * (1 - L - A0 * y)) =
          (T - L) * ((P + q * y + r * S) * (1 - A0 - A0 * y)) + (L - A0) * ((P * (T / A0) + q * y + r * S) * (1 - T - A0 * y)) +
            P / A0 * ((L - A0) * (T - L) * (T - A0)) := by field_simp; ring
      rw [id]; linarith

/-- A point `(y, S)` of the unit circle, with `S` replaced by a parabola that touches the circle at `S = g`. -/
theorem arc {y S h A0 P q r g : ℝ} (g0 : 0 < g) (yS : y ^ 2 + S ^ 2 = 1) (pos : 0 ≤ 1 - r * (h - A0 * y))
    (key : (1 - y ^ 2 + g ^ 2) * (1 - r * (h - A0 * y)) < 2 * g * ((P + q * y) * (h - A0 * y))) : S < (P + q * y + r * S) * (h - A0 * y) := by
  have a : 2 * g * S ≤ 1 - y ^ 2 + g ^ 2 := by linarith [sq_nonneg (S - g)]
  have b := mul_le_mul_of_nonneg_right a pos
  have c : 0 < 2 * g := by linarith
  refine lt_of_mul_lt_mul_left (a := 2 * g) ?_ c.le
  linarith

/-- A vector of the plane is at least as long as its part in the direction `(C, S)`. -/
theorem tangent {C S a b B : ℝ} (h : C ^ 2 + S ^ 2 = 1) (B0 : 0 ≤ B) (hB : a ^ 2 + b ^ 2 ≤ B ^ 2) : C * a + S * b ≤ B := by
  refine abs_le_of_sq_le_sq' (le_trans ?_ hB) B0 |>.2
  have : (C ^ 2 + S ^ 2) * (a ^ 2 + b ^ 2) = a ^ 2 + b ^ 2 := by rw [h, one_mul]
  linarith [sq_nonneg (C * b - S * a)]

/-- What the chord needs from the plane: `l ≤ L` are the sides of the parallelogram, `c`, `s` the parts of the shorter side along and across the longer
one. The first chord has the direction of the diagonal. The second one is used if the angle is clearly obtuse; `79/100`, `β` are its coefficients. -/
structure Plan (A0 T β : ℝ) : Prop where
  AT : A0 < T
  one : ∀ {L l c s B : ℝ}, 0 < l → l ≤ L → l ≤ A0 → L ≤ T → 0 ≤ s → 0 ≤ B → c ^ 2 + s ^ 2 = l ^ 2 → -(l / 10) ≤ c →
    (959 / 1000) ^ 2 * (L ^ 2 + l ^ 2 + 2 * (L * c)) ≤ B ^ 2 → (|c| + L) * B + s < B
  two : ∀ {L l c s B : ℝ}, 0 < l → l ≤ L → l ≤ A0 → L ≤ T → 0 ≤ s → 0 ≤ B → c ^ 2 + s ^ 2 = l ^ 2 → c < -(l / 10) →
    (79 / 100) ^ 2 * l ^ 2 + β ^ 2 * L ^ 2 - 2 * (79 / 100 * β) * (L * c) ≤ B ^ 2 → (|c| + L) * B + s < B
  three : ∀ {L l c s B : ℝ}, 0 < l → l ≤ L → L ≤ A0 → 0 ≤ s → 0 ≤ B → c ^ 2 + s ^ 2 = l ^ 2 → c < -(l / 10) →
    β ^ 2 * l ^ 2 + (79 / 100) ^ 2 * L ^ 2 - 2 * (79 / 100 * β) * (L * c) ≤ B ^ 2 → (|c| + L) * B + s < B

theorem Plan.mk' {A0 T β : ℝ} (AT : A0 < T) (TA : T + A0 < 1) (β0 : 0 < β)
    (a1 : ∀ y S : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ S → y ^ 2 + S ^ 2 = 1 →
      S < (4 / 5 * (959 / 1000) + 4 / 5 * (959 / 1000) * y + 3 / 5 * (959 / 1000) * S) * (1 - A0 - A0 * y))
    (a2 : ∀ y S : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ S → y ^ 2 + S ^ 2 = 1 →
      S < (4 / 5 * (959 / 1000) * (T / A0) + 4 / 5 * (959 / 1000) * y + 3 / 5 * (959 / 1000) * S) * (1 - T - A0 * y))
    (b1 : ∀ y S : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ y → y ≤ 1 / 10 → 0 ≤ S → y ^ 2 + S ^ 2 = 1 →
      S < (20 / 29 * (959 / 1000) + -(20 / 29 * (959 / 1000)) * y + 21 / 29 * (959 / 1000) * S) * (1 - A0 - A0 * y))
    (b2 : ∀ y S : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ y → y ≤ 1 / 10 → 0 ≤ S → y ^ 2 + S ^ 2 = 1 →
      S < (20 / 29 * (959 / 1000) * (T / A0) + -(20 / 29 * (959 / 1000)) * y + 21 / 29 * (959 / 1000) * S) * (1 - T - A0 * y))
    (c1 : ∀ y S : ℝ, 0 ≤ y → y ≤ 1 → 1 / 10 ≤ y → y ≤ 1 → 0 ≤ S → y ^ 2 + S ^ 2 = 1 →
      S < (4 / 5 * β + 4 / 5 * (79 / 100) * y + 3 / 5 * (79 / 100) * S) * (1 - A0 - A0 * y))
    (c2 : ∀ y S : ℝ, 0 ≤ y → y ≤ 1 → 1 / 10 ≤ y → y ≤ 1 → 0 ≤ S → y ^ 2 + S ^ 2 = 1 →
      S < (4 / 5 * β * (T / A0) + 4 / 5 * (79 / 100) * y + 3 / 5 * (79 / 100) * S) * (1 - T - A0 * y))
    (d1 : ∀ y S : ℝ, 0 ≤ y → y ≤ 1 → 1 / 10 ≤ y → y ≤ 1 → 0 ≤ S → y ^ 2 + S ^ 2 = 1 →
      S < (20 / 29 * (79 / 100) + 20 / 29 * β * y + 21 / 29 * β * S) * (1 - A0 - A0 * y)) : Plan A0 T β := by
  have side : ∀ {l c s : ℝ}, 0 < l → c ^ 2 + s ^ 2 = l ^ 2 → |c| ≤ 1 * l := fun {l c s} l0 h => by
    rw [one_mul]; exact abs_le_of_sq_le_sq (by linarith [sq_nonneg s]) l0.le
  refine ⟨AT, fun {L l c s B} l0 lL lA LT s0 B0 cs hc hB => ?_, fun {L l c s B} l0 lL lA LT s0 B0 cs hc hB => ?_, fun {L l c s B} l0 lL LA s0 B0 cs hc hB => ?_⟩
  · have sB := side l0 cs
    rcases le_total 0 c with q | q
    · rw [abs_of_nonneg q] at sB ⊢
      refine planar (y0 := 0) (y1 := 1) l0 lL lA LT AT TA q s0 cs (by linarith) sB (by norm_num) ?_ a1 fun _ => a2
      have := tangent (C := 4 / 5) (S := 3 / 5) (a := 959 / 1000 * (L + c)) (b := 959 / 1000 * s) (by norm_num) B0 (by linear_combination hB + (959 / 1000) ^ 2 * cs)
      linarith
    · rw [abs_of_nonpos q] at sB ⊢
      refine planar (y0 := 0) (y1 := 1 / 10) l0 lL lA LT AT TA (by linarith) s0 (by rw [neg_sq, cs]) (by linarith) (by linarith) (by norm_num) ?_ b1 fun _ => b2
      have := tangent (C := 20 / 29) (S := 21 / 29) (a := 959 / 1000 * (L + c)) (b := 959 / 1000 * s) (by norm_num) B0 (by linear_combination hB + (959 / 1000) ^ 2 * cs)
      linarith
  · have sB := side l0 cs
    have q : c ≤ 0 := by linarith
    rw [abs_of_nonpos q] at sB ⊢
    refine planar (y0 := 1 / 10) (y1 := 1) l0 lL lA LT AT TA (by linarith) s0 (by rw [neg_sq, cs]) (by linarith) sB (by positivity) ?_ c1 fun _ => c2
    have := tangent (C := 4 / 5) (S := 3 / 5) (a := β * L - 79 / 100 * c) (b := 79 / 100 * s) (by norm_num) B0 (by linear_combination hB + (79 / 100) ^ 2 * cs)
    linarith
  · have sB := side l0 cs
    have q : c ≤ 0 := by linarith
    rw [abs_of_nonpos q] at sB ⊢
    refine planar (y0 := 1 / 10) (y1 := 1) l0 lL (lL.trans LA) (LA.trans AT.le) AT TA (by linarith) s0 (by rw [neg_sq, cs]) (by linarith) sB (by norm_num) ?_ d1 fun h => absurd LA (not_le.2 h)
    have := tangent (C := 20 / 29) (S := 21 / 29) (a := 79 / 100 * L - β * c) (b := β * s) (by norm_num) B0 (by linear_combination hB + β ^ 2 * cs)
    linarith

theorem Plan.one' {A0 T β : ℝ} (Pl : Plan A0 T β) {L l c s B : ℝ} (l0 : 0 < l) (lL : l ≤ L) (LA : L ≤ A0) (s0 : 0 ≤ s) (B0 : 0 ≤ B) (cs : c ^ 2 + s ^ 2 = l ^ 2)
    (hc : -(l / 10) ≤ c) (hB : (959 / 1000) ^ 2 * (L ^ 2 + l ^ 2 + 2 * (L * c)) ≤ B ^ 2) : (|c| + L) * B + s < B :=
  Pl.one l0 lL (lL.trans LA) (LA.trans Pl.AT.le) s0 B0 cs hc hB

/-- The numbers for `NearWide`. -/
theorem plan_wide : Plan (19 / 100) (619 / 1000) (935 / 1000) := by
  refine Plan.mk' (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro y S y0 y1 l u S0 yS
  · exact arc (g := 1) (by norm_num) yS (by linarith) (by nlinarith [mul_nonneg y0 (sub_nonneg.2 y1), mul_nonneg y0 (mul_nonneg y0 (sub_nonneg.2 y1))])
  · exact arc (g := 1) (by norm_num) yS (by linarith) (by nlinarith [mul_nonneg y0 (sub_nonneg.2 y1), mul_nonneg y0 (mul_nonneg y0 (sub_nonneg.2 y1))])
  · exact arc (g := 199 / 200) (by norm_num) yS (by linarith) (by nlinarith [mul_nonneg y0 (sub_nonneg.2 u), mul_nonneg y0 (mul_nonneg y0 (sub_nonneg.2 u))])
  · exact arc (g := 199 / 200) (by norm_num) yS (by linarith) (by nlinarith [mul_nonneg y0 (sub_nonneg.2 u), mul_nonneg y0 (mul_nonneg y0 (sub_nonneg.2 u))])
  · exact arc (g := 199 / 200) (by norm_num) yS (by linarith) (by nlinarith [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 y1), mul_nonneg y0 (mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 y1))])
  · exact arc (g := 199 / 200) (by norm_num) yS (by linarith) (by nlinarith [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 y1), mul_nonneg y0 (mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 y1))])
  · exact arc (g := 199 / 200) (by norm_num) yS (by linarith) (by nlinarith [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 y1), mul_nonneg y0 (mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 y1))])

/-- The frame of two vectors that are orthogonal to `p`. -/
theorem frame {p v1 v2 : ℝ³} (h1 : v1 ≠ 0) (pv1 : ⟪p, v1⟫ = 0) (pv2 : ⟪p, v2⟫ = 0) (h2 : ∀ a : ℝ, v2 - a • v1 ≠ 0) :
    ∃ t n : ℝ³, ‖t‖ = 1 ∧ ‖n‖ = 1 ∧ ⟪t, n⟫ = 0 ∧ ⟪t, p⟫ = 0 ∧ ⟪n, p⟫ = 0 ∧ ⟪t, v1⟫ = ‖v1‖ ∧ ⟪n, v1⟫ = 0 ∧ 0 ≤ ⟪n, v2⟫ ∧
      ⟪t, v2⟫ ^ 2 + ⟪n, v2⟫ ^ 2 = ‖v2‖ ^ 2 ∧ ‖v1‖ * ⟪t, v2⟫ = ⟪v1, v2⟫ := by
  have n1 : 0 < ‖v1‖ := norm_pos_iff.2 h1
  set t := ‖v1‖⁻¹ • v1 with ht
  have t1 : ‖t‖ = 1 := norm_smul_inv_norm h1
  have tt : ⟪t, t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, t1, one_pow]
  set d := v2 - ⟪t, v2⟫ • t with hd
  have d0 : d ≠ 0 := by
    rw [hd, ht, smul_smul]; exact h2 _
  have nd : 0 < ‖d‖ := norm_pos_iff.2 d0
  have td : ⟪t, d⟫ = 0 := by
    rw [hd, inner_sub_right, real_inner_smul_right, tt]; ring
  have dv2 : ⟪d, v2⟫ = ‖d‖ ^ 2 := by
    have : ⟪d, v2⟫ = ⟪d, d⟫ := by
      conv_rhs => arg 2; rw [hd]
      rw [inner_sub_right, real_inner_smul_right, real_inner_comm t d, td]; ring
    rw [this, real_inner_self_eq_norm_sq]
  have nv2 : ⟪‖d‖⁻¹ • d, v2⟫ = ‖d‖ := by
    rw [real_inner_smul_left, dv2]; field_simp
  have pt : ⟪t, p⟫ = 0 := by
    rw [ht, real_inner_smul_left, real_inner_comm, pv1, mul_zero]
  have dv1 : ⟪d, v1⟫ = 0 := by
    have e : ‖v1‖ • t = v1 := by rw [ht, smul_inv_smul₀ n1.ne']
    have : ⟪d, ‖v1‖ • t⟫ = 0 := by rw [real_inner_smul_right, real_inner_comm, td, mul_zero]
    rwa [e] at this
  refine ⟨t, ‖d‖⁻¹ • d, t1, norm_smul_inv_norm d0, ?_, pt, ?_, ?_, ?_, ?_, ?_, by rw [ht, real_inner_smul_left, mul_inv_cancel_left₀ n1.ne']⟩
  · rw [real_inner_smul_right, td, mul_zero]
  · have : ⟪d, p⟫ = 0 := by
      rw [hd, inner_sub_left, real_inner_smul_left, pt, real_inner_comm, pv2]; ring
    rw [real_inner_smul_left, this, mul_zero]
  · rw [ht, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
  · rw [real_inner_smul_left, dv1, mul_zero]
  · rw [nv2]; exact nd.le
  · rw [nv2]
    have : ‖d‖ ^ 2 = ‖v2‖ ^ 2 - ⟪t, v2⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hd]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, tt, real_inner_comm t v2]; ring
    linarith

/-- A level chord from two points of the hull, for two vertices whose heights over `o` have a ratio of at least `σ`. -/
theorem level {σ : ℝ} (σ1 : σ ≤ 1) {K : Set ℝ³} (hK : Convex ℝ K) {o A B p : ℝ³} (ho : o ∈ K) (hA : A ∈ K) (hB : B ∈ K) (a0 : 0 < ⟪p, A - o⟫) (b0 : 0 < ⟪p, B - o⟫)
    (ab : σ * ⟪p, B - o⟫ ≤ ⟪p, A - o⟫) (ba : σ * ⟪p, A - o⟫ ≤ ⟪p, B - o⟫) :
    ∃ y ∈ K, ∃ z ∈ K, ∃ s t : ℝ, σ ≤ s ∧ s ≤ 1 ∧ σ ≤ t ∧ t ≤ 1 ∧ (s = 1 ∨ t = 1) ∧ z - y = t • (B - o) - s • (A - o) ∧ ⟪p, z - y⟫ = 0 := by
  have shr : ∀ (C : ℝ³), C ∈ K → ∀ l : ℝ, 0 ≤ l → l ≤ 1 → o + l • (C - o) ∈ K := fun C hC l l0 l1 =>
    hK.add_smul_sub_mem ho hC ⟨l0, l1⟩
  rcases le_total ⟪p, A - o⟫ ⟪p, B - o⟫ with h | h
  · have l1 : ⟪p, A - o⟫ / ⟪p, B - o⟫ ≤ 1 := by rwa [div_le_one b0]
    have e : o + (⟪p, A - o⟫ / ⟪p, B - o⟫) • (B - o) - A = (⟪p, A - o⟫ / ⟪p, B - o⟫) • (B - o) - (1 : ℝ) • (A - o) := by module
    refine ⟨A, hA, _, shr B hB _ (div_nonneg a0.le b0.le) l1, 1, _, σ1, le_rfl, (le_div_iff₀ b0).2 ab, l1, .inl rfl, e, ?_⟩
    rw [e, inner_sub_right, real_inner_smul_right, real_inner_smul_right, div_mul_cancel₀ _ b0.ne']; ring
  · have l1 : ⟪p, B - o⟫ / ⟪p, A - o⟫ ≤ 1 := by rwa [div_le_one a0]
    have e : B - (o + (⟪p, B - o⟫ / ⟪p, A - o⟫) • (A - o)) = (1 : ℝ) • (B - o) - (⟪p, B - o⟫ / ⟪p, A - o⟫) • (A - o) := by module
    refine ⟨_, shr A hA _ (div_nonneg b0.le a0.le) l1, B, hB, _, 1, (le_div_iff₀ a0).2 ba, l1, σ1, le_rfl, .inr rfl, e, ?_⟩
    rw [e, inner_sub_right, real_inner_smul_right, real_inner_smul_right, div_mul_cancel₀ _ a0.ne']; ring

/-- The part of `v` orthogonal to `p`. -/
noncomputable def perp (p v : ℝ³) : ℝ³ := v - (⟪p, v⟫ / ⟪p, p⟫) • p

theorem inner_perp {p v : ℝ³} (p0 : p ≠ 0) : ⟪p, perp p v⟫ = 0 := by
  rw [perp, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.2 p0), sub_self]

theorem inner_perp_of {p v z : ℝ³} (h : ⟪z, p⟫ = 0) : ⟪z, perp p v⟫ = ⟪z, v⟫ := by
  rw [perp, inner_sub_right, real_inner_smul_right, h, mul_zero, sub_zero]

theorem perp_le {p v : ℝ³} (p0 : p ≠ 0) : ⟪perp p v, perp p v⟫ ≤ ⟪v, v⟫ := by
  have e : ⟪perp p v, perp p v⟫ = ⟪perp p v, v⟫ := inner_perp_of (by rw [real_inner_comm, inner_perp p0])
  have e2 : ⟪perp p v, v⟫ = ⟪v, v⟫ - ⟪p, v⟫ / ⟪p, p⟫ * ⟪p, v⟫ := by
    conv_lhs => arg 2; unfold perp
    rw [inner_sub_left, real_inner_smul_left]
  have : 0 ≤ ⟪p, v⟫ / ⟪p, p⟫ * ⟪p, v⟫ := by
    rw [div_mul_eq_mul_div]; exact div_nonneg (mul_self_nonneg _) real_inner_self_nonneg
  linarith

set_option linter.unusedTactic false in
/-- The level chord of the two vertices `5`, `6`. -/
theorem chord_one {S : Set ℝ³} (hS : Convex ℝ S) {N : Nums} (Z : Sizes N) (hx : ∀ i, x i ∈ S) {A β : ℝ}
    {p e w : ℝ³} (hp : p = x 5 - x 3) (he : e = x 4 - x 3) (hw : w = x 6 - x 3 - (x 5 - x 3) - (N.b / N.m) • (x 4 - x 3)) (T : Thin N A β p e w) (p0 : p ≠ 0) :
    ∃ y ∈ S, ∃ z ∈ S, ⟪p, z - y⟫ = 0 ∧
      (959 / 1000) ^ 2 * (‖perp p w‖ ^ 2 + (N.b / N.m * ‖perp p e‖) ^ 2 + 2 * (N.b / N.m * ⟪perp p w, perp p e⟫)) ≤ ‖z - y‖ ^ 2 := by
  have P0 : 0 < ⟪p, p⟫ := real_inner_self_pos.2 p0
  have d5 : x 5 - x 3 = p := hp.symm
  have d6 : x 6 - x 3 = w + p + (N.b / N.m) • e := by rw [hw, hp, he]; module
  have h5 : ⟪p, x 5 - x 3⟫ = ⟪p, p⟫ := by rw [d5]
  have h6 : ⟪p, x 6 - x 3⟫ = ⟪p, p⟫ + ⟪p, w⟫ + N.b / N.m * ⟪p, e⟫ := by
    rw [d6, inner_add_right, inner_add_right, real_inner_smul_right]; ring
  have u := T.peu
  have v := mul_le_mul_of_nonneg_right Z.r1 P0.le
  have Kpe : N.b / N.m * ⟪p, e⟫ ≤ (147 / 5000 + 57 / 10000) * ⟪p, p⟫ := by linarith
  have pel := T.pel
  have pwl := T.pwl
  have pwu := T.pwu
  obtain ⟨y, hy, z, hz, s, t, s0, s1, t0, t1, _, ez, pz⟩ := level (σ := 959 / 1000) (by norm_num) hS (p := p) (hx 3) (hx 5) (hx 6) (h5 ▸ P0) (by rw [h6]; linarith)
    (by rw [h5, h6]; linarith) (by rw [h5, h6]; linarith)
  refine ⟨y, hy, z, hz, pz, ?_⟩
  have zy : z - y = t • (perp p w + (N.b / N.m) • perp p e) := by
    have pp : perp p (z - y) = z - y := by rw [perp, pz, zero_div, zero_smul, sub_zero]
    rw [← pp, ez, d5, d6]
    simp only [perp, inner_sub_right, inner_add_right, real_inner_smul_right]
    match_scalars <;> field_simp
    all_goals ring
  have q : ‖perp p w + (N.b / N.m) • perp p e‖ ^ 2 = ‖perp p w‖ ^ 2 + (N.b / N.m * ‖perp p e‖) ^ 2 + 2 * (N.b / N.m * ⟪perp p w, perp p e⟫) := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_of_nonneg (by linarith [Z.K1])]; ring
  rw [← q, zy, norm_smul, mul_pow, Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) t0 2) (sq_nonneg _)

/-- The heights `h2`, `h0` of the vertices `2` and `0` over `3`, in numbers: they are almost equal, and `w'` keeps a coefficient `≥ 79/100` in the level chord. -/
theorem heights {K K' k J ρ η μ P pw pe h0 h2 : ℝ} (P0 : 0 < P) (e2 : h2 = (1 + η) * P + μ * pw) (e0 : h0 = (J + k) * P + k * pw + K' * pe)
    (hJ : 167 / 200 ≤ J) (k0 : 0 < k) (k1 : k ≤ 33 / 200) (K'0 : 0 < K') (K'K : K' ≤ K) (ρ0 : 0 ≤ ρ) (K0 : 0 < K) (Kρ : K * ρ ≤ 147 / 5000)
    (K'ρ : K' * ρ = (1 - J - k) + k * (K * ρ)) (r1 : 1 - J - k ≤ 147 / 5000) (η1 : 0 ≤ η) (η2 : η ≤ 1 / 33) (μ0 : 32 / 33 ≤ μ) (μ1 : μ ≤ 1)
    (pwl : -(7 / 200 * P) ≤ pw) (pwu : pw ≤ 0) (pwη : μ * pw ≤ -(η * (193 / 200 * P))) (pel : -(57 / 10000 * P) ≤ K * pe) (peu : K * (pe - ρ * P) ≤ 57 / 10000 * P) :
    0 < h2 ∧ 0 < h0 ∧ 9548 / 10000 * h0 ≤ h2 ∧ 9548 / 10000 * h2 ≤ h0 ∧
      ∀ s t : ℝ, 0 ≤ s → t ≤ 1 → s = 1 ∨ t = 1 → s * h2 = t * h0 → 79 / 100 ≤ s * μ - t * k := by
  have mw : -(7 / 200 * P) ≤ μ * pw := by linarith [mul_le_mul_of_nonpos_right μ1 pwu]
  have up2 : h2 ≤ 10011 / 10000 * P := by
    have c := mul_le_mul_of_nonneg_right η2 P0.le
    rw [e2]; linarith
  have low2 : 193 / 200 * P ≤ h2 := by
    rw [e2]; linarith [mul_nonneg η1 P0.le]
  have kw1 : -(33 / 200 * (7 / 200 * P)) ≤ k * pw := by
    have a := mul_le_mul_of_nonneg_left pwl k0.le
    have b := mul_le_mul_of_nonneg_right k1 (show 0 ≤ 7 / 200 * P by positivity)
    linarith
  have kw2 : k * pw ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k0.le pwu
  -- `K' ≤ K` for one-sided bounds
  have part : ∀ X D : ℝ, 0 ≤ D → K * X ≤ D → K' * X ≤ D := fun X D D0 hX => by
    rcases le_or_gt X 0 with q | q
    · linarith [mul_nonpos_of_nonneg_of_nonpos K'0.le q]
    · linarith [mul_le_mul_of_nonneg_right K'K q.le]
  have K'el := part (-pe) (57 / 10000 * P) (by positivity) (by linarith)
  have K'eu := part _ _ (by positivity) peu
  have low0 : (J + k - 23 / 2000) * P ≤ h0 := by rw [e0]; linarith
  have up0 : h0 ≤ 10106 / 10000 * P := by
    have b : k * (K * ρ) ≤ 33 / 200 * (147 / 5000) := mul_le_mul k1 Kρ (mul_nonneg K0.le ρ0) (by norm_num)
    have c := mul_le_mul_of_nonneg_right b P0.le
    have d : K' * (pe - ρ * P) = K' * pe - ((1 - J - k) * P + k * (K * ρ) * P) := by linear_combination (-P) * K'ρ
    rw [e0]; linarith
  have low0' : 959 / 1000 * P ≤ h0 := (mul_le_mul_of_nonneg_right (by linarith) P0.le).trans low0
  refine ⟨by linarith, by linarith, by linarith, by linarith, fun s t s0 t1 one e => ?_⟩
  rcases one with q | q
  · rw [q]; linarith [mul_le_mul_of_nonneg_right t1 k0.le]
  · rw [q] at e
    have f := mul_le_mul_of_nonneg_left up2 s0
    have g' : J + k - 23 / 2000 ≤ s * (10011 / 10000) := by
      refine le_of_mul_le_mul_right ?_ P0
      linarith
    rw [q]; linarith [mul_le_mul_of_nonneg_left μ0 s0]

set_option linter.unusedTactic false in
/-- The level chord of the two vertices `2`, `0`, for an obtuse angle between `w'` and `e'`. -/
theorem chord_two {S : Set ℝ³} (hS : Convex ℝ S) {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.LowFCorner) (g : Range N) (hx : ∀ i, x i ∈ S) {A β γ : ℝ}
    {p e w : ℝ³} (hp : p = x 5 - x 3) (he : e = x 4 - x 3) (hw : w = x 6 - x 3 - (x 5 - x 3) - (N.b / N.m) • (x 4 - x 3)) (T : Thin N A γ p e w) (p0 : p ≠ 0)
    (β0 : 0 ≤ β) (hβ : β * (N.b / N.m) ≤ 9548 / 10000 * (N.c + N.k * (N.b / N.m))) (obt : ⟪perp p w, perp p e⟫ ≤ 0) :
    ∃ y ∈ S, ∃ z ∈ S, ⟪p, z - y⟫ = 0 ∧
      (79 / 100) ^ 2 * ‖perp p w‖ ^ 2 + β ^ 2 * (N.b / N.m * ‖perp p e‖) ^ 2 - 2 * (79 / 100 * β) * (N.b / N.m * ⟪perp p w, perp p e⟫) ≤ ‖z - y‖ ^ 2 := by
  have Z := g.sizes L h
  have Sg := signs L h
  have P0 : 0 < ⟪p, p⟫ := real_inner_self_pos.2 p0
  have a0 := L.a0
  have m0 := L.m0
  have k0 := L.k0
  have c0 := L.c0
  have pt := points R a0.ne'
  have d0 : x 0 - x 3 = (1 - (1 - N.J - N.k)) • p + N.k • w + (N.c + N.k * (N.b / N.m)) • e := by
    rw [pt 0, hw, he, hp]; simp [Φ, X]; module
  have d2 : x 2 - x 3 = (1 + (1 + N.m - N.a) / N.a) • p + (N.m / N.a) • w := by
    rw [pt 2, hw, hp]; simp [Φ, X]; match_scalars <;> field_simp
    all_goals ring
  have K0 : 0 < N.b / N.m := by linarith [Z.K1]
  have K'0 : 0 < N.c + N.k * (N.b / N.m) := add_pos c0 (mul_pos k0 K0)
  have μ1 : N.m / N.a ≤ 1 := by rw [div_le_one a0]; exact Sg.am.le
  have μ0 : 32 / 33 ≤ N.m / N.a := by rw [le_div_iff₀ a0]; linarith [g.a, g.η0]
  have h2 : ⟪p, x 2 - x 3⟫ = (1 + (1 + N.m - N.a) / N.a) * ⟪p, p⟫ + N.m / N.a * ⟪p, w⟫ := by
    rw [d2, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h0 : ⟪p, x 0 - x 3⟫ = (N.J + N.k) * ⟪p, p⟫ + N.k * ⟪p, w⟫ + (N.c + N.k * (N.b / N.m)) * ⟪p, e⟫ := by
    rw [d0, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]; ring
  have η1 : 0 ≤ (1 + N.m - N.a) / N.a := div_nonneg (by linarith [g.η0]) a0.le
  have η2 : (1 + N.m - N.a) / N.a ≤ 1 / 33 := by
    rw [div_le_iff₀ a0]; linarith [g.a, Sg.am]
  have pwη : N.m / N.a * ⟪p, w⟫ ≤ -((1 + N.m - N.a) / N.a * (193 / 200 * ⟪p, p⟫)) := by
    refine (mul_le_mul_of_nonneg_left T.pwη (show 0 ≤ N.m / N.a by linarith)).trans_eq ?_
    generalize ⟪p, p⟫ = P
    field_simp
  have K'ρ : (N.c + N.k * (N.b / N.m)) * ((1 - N.J - N.k) / N.c) = (1 - N.J - N.k) + N.k * (N.b / N.m * ((1 - N.J - N.k) / N.c)) := by field_simp
  have r1 : 1 - N.J - N.k ≤ 147 / 5000 := by
    have a : (1 - N.J - N.k) / N.c ≤ 147 / 5000 := by linarith [le_mul_of_one_le_left Z.r0 Z.K1, Z.r1]
    rw [div_le_iff₀ c0] at a; linarith [(Kbounds L Sg h).2.2]
  obtain ⟨q2, q0, r20, r02, co⟩ := heights P0 h2 h0 g.J k0 Z.k1 K'0 Z.K' Z.r0 K0 Z.r1 K'ρ r1 η1 η2 μ0 μ1 T.pwl T.pwu pwη T.pel T.peu
  obtain ⟨y, hy, z, hz, s, t, s0, s1, t0, t1, one, ez, pz⟩ := level (σ := 9548 / 10000) (by norm_num) hS (p := p) (hx 3) (hx 2) (hx 0) q2 q0 r20 r02
  refine ⟨y, hy, z, hz, pz, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = s * (N.m / N.a) - t * N.k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = t * (N.c + N.k * (N.b / N.m)) := ⟨_, rfl⟩
  have zy : z - y = b • perp p e - a • perp p w := by
    have pp : perp p (z - y) = z - y := by rw [perp, pz, zero_div, zero_smul, sub_zero]
    rw [← pp, ez, d0, d2, ha, hb]
    simp only [perp, inner_sub_right, inner_add_right, real_inner_smul_right]
    match_scalars <;> field_simp
    all_goals ring
  have aa : 79 / 100 ≤ a := by
    rw [ha]
    refine co s t (le_trans (by norm_num) s0) t1 one ?_
    rw [ez, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at pz
    exact (sub_eq_zero.1 pz).symm
  have bb : β * (N.b / N.m) ≤ b := by
    rw [hb]; exact hβ.trans (mul_le_mul_of_nonneg_right t0 K'0.le)
  have βK : 0 ≤ β * (N.b / N.m) := mul_nonneg β0 K0.le
  have q : ‖z - y‖ ^ 2 = b ^ 2 * ‖perp p e‖ ^ 2 - 2 * (a * b * ⟪perp p w, perp p e⟫) + a ^ 2 * ‖perp p w‖ ^ 2 := by
    rw [zy, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      real_inner_comm (perp p w) (perp p e)]
    ring
  have a2 := pow_le_pow_left₀ (by norm_num) aa 2
  have b2 := pow_le_pow_left₀ βK bb 2
  have ab := mul_le_mul aa bb βK (le_trans (by norm_num) aa)
  rw [q]
  generalize ⟪perp p w, perp p e⟫ = C at obt ⊢
  have W0 := sq_nonneg ‖perp p w‖
  have E0 := sq_nonneg ‖perp p e‖
  rw [mul_pow (N.b / N.m)]
  generalize ‖perp p w‖ ^ 2 = Wn at W0 ⊢
  generalize ‖perp p e‖ ^ 2 = En at E0 ⊢
  linarith only [mul_le_mul_of_nonneg_right a2 W0, mul_le_mul_of_nonneg_right b2 E0, mul_le_mul_of_nonpos_right ab obt]

set_option linter.unusedTactic false in
/-- Every vertex is, up to a multiple of `p`, `α w' + β e'` with `0 ≤ α ≤ 1`, `0 ≤ β ≤ K`. -/
theorem in_parallelogram {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.LowFCorner) (g : Range N)
    {p e w : ℝ³} (hp : p = x 5 - x 3) (he : e = x 4 - x 3) (hw : w = x 6 - x 3 - (x 5 - x 3) - (N.b / N.m) • (x 4 - x 3)) (i : Fin 7) :
    ∃ α β : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ N.b / N.m ∧ ∀ z : ℝ³, ⟪z, p⟫ = 0 → ⟪z, x i⟫ = ⟪z, x 3⟫ + (α * ⟪z, perp p w⟫ + β * ⟪z, perp p e⟫) := by
  have S := signs L h
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have k0 := L.k0
  have f0 := L.f0
  have d0 := L.d0
  have Z := g.sizes L h
  have K1 := Z.K1
  have K0 : 0 ≤ N.b / N.m := by linarith
  have key : ∀ α β γ : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ N.b / N.m → x i - x 3 = γ • p + α • w + β • e →
      ∃ α β : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ N.b / N.m ∧ ∀ z : ℝ³, ⟪z, p⟫ = 0 → ⟪z, x i⟫ = ⟪z, x 3⟫ + (α * ⟪z, perp p w⟫ + β * ⟪z, perp p e⟫) := by
    intro α β γ a b c d eq
    refine ⟨α, β, a, b, c, d, fun z hz => ?_⟩
    have : x i = x 3 + (γ • p + α • w + β • e) := by rw [← eq]; abel
    rw [this, inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      inner_perp_of hz, inner_perp_of hz, hz]
    ring
  have pt := points R a0.ne' i
  have eqΦ : ∀ z : ℝ³, Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) z = z 0 • p + z 1 • e + z 2 • (w + p + (N.b / N.m) • e) := fun z => by
    rw [hp, he, hw, Φ]; module
  rw [eqΦ] at pt
  have μ0 : 0 ≤ N.m / N.a := div_nonneg m0.le a0.le
  have μ1 : N.m / N.a ≤ 1 := by rw [div_le_one a0]; exact S.am.le
  have k1 : N.k ≤ 1 := by linarith [S.Jk, L.J0]
  have fK : 0 ≤ N.f * (N.b / N.m) - N.d := by
    have e : N.f * (N.b / N.m) - N.d = (N.b * N.f - N.d * N.m) / N.m := by field_simp
    rw [e]; exact div_nonneg (by linarith [L.L0]) m0.le
  have fK1 : N.f * (N.b / N.m) - N.d ≤ N.b / N.m := by linarith [mul_le_mul_of_nonneg_right g.f K0]
  have K'0 : 0 ≤ N.c + N.k * (N.b / N.m) := add_nonneg L.c0.le (mul_nonneg k0.le (by linarith))
  fin_cases i
  · refine key N.k (N.c + N.k * (N.b / N.m)) (N.J + N.k) k0.le k1 K'0 Z.K' (pt.trans ?_)
    simp [X]; module
  · refine key N.f (N.f * (N.b / N.m) - N.d) (N.i + N.f) f0.le g.f fK fK1 (pt.trans ?_)
    simp [X]; module
  · refine key (N.m / N.a) 0 (1 / N.a + N.m / N.a) μ0 μ1 le_rfl K0 (pt.trans ?_)
    simp [X]; match_scalars <;> field_simp
    all_goals ring
  · refine key 0 0 0 le_rfl zero_le_one le_rfl K0 (pt.trans ?_)
    simp [X]
  · refine key 0 1 0 le_rfl zero_le_one zero_le_one K1 (pt.trans ?_)
    simp [X]
  · refine key 0 0 1 le_rfl zero_le_one le_rfl K0 (pt.trans ?_)
    simp [X]
  · refine key 1 (N.b / N.m) 1 zero_le_one le_rfl K0 le_rfl (pt.trans ?_)
    simp [X]; module

/-- From a plan to the lengths, in units of `n = |p|`. -/
theorem unscale {n L c s B : ℝ} (n0 : 0 < n) (h : (|c / n| + L / n) * (B / n) + s / n < B / n) : (|c| + L) * B + s * n < n * B := by
  rw [abs_div, abs_of_pos n0] at h
  have := mul_lt_mul_of_pos_right h (mul_pos n0 n0)
  have e1 : ((|c| / n + L / n) * (B / n) + s / n) * (n * n) = (|c| + L) * B + s * n := by field_simp
  have e2 : B / n * (n * n) = n * B := by field_simp
  rwa [e1, e2] at this

/-- **The chord.** A thin solid of the case is Rupert. -/
theorem chord {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.LowFCorner) (g : Range N) {A0 T β γ : ℝ} (Pl : Plan A0 T β) (A00 : 0 ≤ A0) (T0 : 0 ≤ T) (β0 : 0 ≤ β)
    (hβ : β * (N.b / N.m) ≤ 9548 / 10000 * (N.c + N.k * (N.b / N.m))) (hT : (N.b / N.m) ^ 2 * γ ≤ T ^ 2)
    {p e w : ℝ³} (hp : p = x 5 - x 3) (he : e = x 4 - x 3) (hw : w = x 6 - x 3 - (x 5 - x 3) - (N.b / N.m) • (x 4 - x 3)) (Th : Thin N (A0 ^ 2) γ p e w) :
    IsRupert (univ.image x) := by
  have D : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := R.pos.2.2.2.2.2.2.2
  have Z := g.sizes L h
  have K0 : 0 < N.b / N.m := by linarith [Z.K1]
  have p0 : p ≠ 0 := by
    intro c
    apply D; rw [← hp, c]; simp [det3]
  have hx : ∀ i, x i ∈ convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³) := fun i =>
    subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem x (mem_univ i)))
  have solid : (interior (convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³))).Nonempty := by
    have m : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem x (mem_univ i)
    exact MinimalityExtra.ContactMirror.interior_nonempty (m 3) (m 5) (m 4) (m 6) D
  have eqΦ : ∀ z : ℝ³, Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) z = z 0 • p + z 1 • e + z 2 • (w + p + (N.b / N.m) • e) := fun z => by
    rw [hp, he, hw, Φ]; module
  -- `p`, `w'`, `e'` are independent
  have ne : ∀ α β : ℝ, β ≠ 0 ∨ α ≠ 0 → β • perp p w - α • perp p e ≠ 0 := by
    intro α β hh c
    have : Φ (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)
        !₂[-β - β * (⟪p, w⟫ / ⟪p, p⟫) + α * (⟪p, e⟫ / ⟪p, p⟫), -(β * (N.b / N.m)) - α, β] = 0 := by
      rw [eqΦ, ← c]; simp [perp]; module
    refine Φ_ne D ?_ this
    by_cases b : β = 0
    · exact Or.inl (by simpa [b] using hh)
    · exact Or.inr (Or.inl (by simpa using b))
  have w0 : perp p w ≠ 0 := by simpa using ne 0 1 (Or.inl one_ne_zero)
  have e0 : perp p e ≠ 0 := by simpa using ne (-1) 0 (Or.inr (by norm_num))
  have pw' : ⟪p, perp p w⟫ = 0 := inner_perp p0
  have pe' : ⟪p, perp p e⟫ = 0 := inner_perp p0
  have np : 0 < ‖p‖ := norm_pos_iff.2 p0
  have wn : ‖perp p w‖ ≤ A0 * ‖p‖ := by
    have := (perp_le (v := w) p0).trans Th.ww
    simp only [real_inner_self_eq_norm_sq] at this
    exact abs_le_of_sq_le_sq' (by rw [mul_pow]; exact this) (by positivity) |>.2
  have en : N.b / N.m * ‖perp p e‖ ≤ T * ‖p‖ := by
    have := (perp_le (v := e) p0).trans Th.ee
    simp only [real_inner_self_eq_norm_sq] at this
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have a := mul_le_mul_of_nonneg_left this (sq_nonneg (N.b / N.m))
    have b := mul_le_mul_of_nonneg_right hT (sq_nonneg ‖p‖)
    rw [mul_pow, mul_pow]; linarith
  have w1 : 0 < ‖perp p w‖ := norm_pos_iff.2 w0
  have e1 : 0 < N.b / N.m * ‖perp p e‖ := mul_pos K0 (norm_pos_iff.2 e0)
  -- the box
  have finish : ∀ (y z : ℝ³), y ∈ convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³) → z ∈ convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³) → ⟪p, z - y⟫ = 0 →
      ∀ (t m : ℝ³), ‖t‖ = 1 → ‖m‖ = 1 → ⟪t, m⟫ = 0 → ∀ a b E W : ℝ,
      (∀ i, a ≤ ⟪t, x i⟫ ∧ ⟪t, x i⟫ ≤ a + E ∧ b ≤ ⟪m, x i⟫ ∧ ⟪m, x i⟫ ≤ b + W) → E * ‖z - y‖ + W * ‖p‖ < ‖p‖ * ‖z - y‖ → IsRupert (univ.image x) := by
    intro y z hy hz pz t m t1 m1 tm a b E W box lt
    refine isRupert_of_perpendicular_chords _ solid (x 3) (x 5) y z (hx 3) (hx 5) hy hz (by rw [← hp]; exact pz) t m
      (by rw [real_inner_self_eq_norm_sq, t1, one_pow]) (by rw [real_inner_self_eq_norm_sq, m1, one_pow]) tm a b E W
      (fun v hv => ?_) (by rw [← hp]; exact lt)
    obtain ⟨i, _, rfl⟩ := mem_image.1 hv
    exact box i
  have para := in_parallelogram R L h g hp he hw
  -- a product with one factor in an interval
  have rng : ∀ {κ a v : ℝ}, 0 ≤ a → a ≤ κ → κ * min 0 v ≤ a * v ∧ a * v ≤ κ * min 0 v + κ * |v| := fun {κ a v} a0 a1 => by
    rcases le_total 0 v with s | s
    · rw [min_eq_left s, abs_of_nonneg s]
      exact ⟨by linarith [mul_nonneg a0 s], by linarith [mul_le_mul_of_nonneg_right a1 s]⟩
    · rw [min_eq_right s, abs_of_nonpos s]
      exact ⟨by linarith [mul_le_mul_of_nonpos_right a1 s], by linarith [mul_nonpos_of_nonneg_of_nonpos a0 s]⟩
  have sc : ∀ {a b : ℝ}, a ≤ b → a / ‖p‖ ≤ b / ‖p‖ := fun h => div_le_div_of_nonneg_right h np.le
  rcases le_or_gt ‖perp p w‖ (N.b / N.m * ‖perp p e‖) with q | q
  · obtain ⟨t, m, t1, m1, tm, tp, mp, tv, mv, ss, sq, ip⟩ := frame e0 pe' pw' fun a => by simpa using ne a 1 (Or.inl one_ne_zero)
    have ip' : N.b / N.m * ⟪perp p w, perp p e⟫ = N.b / N.m * ‖perp p e‖ * ⟪t, perp p w⟫ := by
      rw [real_inner_comm, ← ip]; ring
    have box : ∀ i, ⟪t, x 3⟫ + 1 * min 0 ⟪t, perp p w⟫ ≤ ⟪t, x i⟫ ∧ ⟪t, x i⟫ ≤ ⟪t, x 3⟫ + 1 * min 0 ⟪t, perp p w⟫ + (|⟪t, perp p w⟫| + N.b / N.m * ‖perp p e‖) ∧
        ⟪m, x 3⟫ ≤ ⟪m, x i⟫ ∧ ⟪m, x i⟫ ≤ ⟪m, x 3⟫ + ⟪m, perp p w⟫ := fun i => by
      obtain ⟨α, β, α0, α1, β0, β1, co⟩ := para i
      rw [co t tp, co m mp, tv, mv]
      have a := mul_le_mul_of_nonneg_right β1 (norm_nonneg (perp p e))
      have b := mul_nonneg β0 (norm_nonneg (perp p e))
      have c := mul_le_mul_of_nonneg_right α1 ss
      have d := mul_nonneg α0 ss
      have lo := rng (v := ⟪t, perp p w⟫) α0 α1
      exact ⟨by linarith [lo.1], by linarith [lo.2], by linarith, by linarith⟩
    have cs : (⟪t, perp p w⟫ / ‖p‖) ^ 2 + (⟪m, perp p w⟫ / ‖p‖) ^ 2 = (‖perp p w‖ / ‖p‖) ^ 2 := by
      rw [div_pow, div_pow, div_pow, ← add_div, sq]
    have lA := (div_le_iff₀ np).2 wn
    have LT := (div_le_iff₀ np).2 en
    rcases le_or_gt (-(‖perp p w‖ / 10)) ⟪t, perp p w⟫ with o | o
    · obtain ⟨y, hy, z, hz, pz, hB⟩ := chord_one (convex_convexHull ℝ _) Z hx hp he hw Th p0
      refine finish y z hy hz pz t m t1 m1 tm _ _ _ _ box (unscale np (Pl.one (div_pos w1 np) (sc q) lA LT (div_nonneg ss np.le) (div_nonneg (norm_nonneg _) np.le) cs ?_ ?_))
      · exact le_trans (le_of_eq (by ring)) (sc o)
      · rw [ip'] at hB
        have := div_le_div_of_nonneg_right hB (sq_nonneg ‖p‖)
        rw [div_pow ‖z - y‖]; convert this using 1; ring
    · have neg : ⟪perp p w, perp p e⟫ ≤ 0 := by
        rw [real_inner_comm, ← ip]; exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (by linarith)
      obtain ⟨y, hy, z, hz, pz, hB⟩ := chord_two (convex_convexHull ℝ _) R L h g hx hp he hw Th p0 β0 hβ neg
      refine finish y z hy hz pz t m t1 m1 tm _ _ _ _ box (unscale np (Pl.two (div_pos w1 np) (sc q) lA LT (div_nonneg ss np.le) (div_nonneg (norm_nonneg _) np.le) cs ?_ ?_))
      · exact (div_lt_div_of_pos_right o np).trans_eq (by ring)
      · rw [ip'] at hB
        have := div_le_div_of_nonneg_right hB (sq_nonneg ‖p‖)
        rw [div_pow ‖z - y‖]; convert this using 1; ring
  · obtain ⟨t, m, t1, m1, tm, tp, mp, tv, mv, ss, sq, ip⟩ := frame w0 pw' pe' fun a => by
      intro c
      by_cases a0 : a = 0
      · exact e0 (by simpa [a0] using c)
      · exact ne 1 a (Or.inl a0) (by rw [one_smul, ← neg_sub, c, neg_zero])
    have ip' : N.b / N.m * ⟪perp p w, perp p e⟫ = ‖perp p w‖ * (N.b / N.m * ⟪t, perp p e⟫) := by
      rw [← ip]; ring
    have ss' : 0 ≤ N.b / N.m * ⟪m, perp p e⟫ := mul_nonneg K0.le ss
    have box : ∀ i, ⟪t, x 3⟫ + N.b / N.m * min 0 ⟪t, perp p e⟫ ≤ ⟪t, x i⟫ ∧ ⟪t, x i⟫ ≤ ⟪t, x 3⟫ + N.b / N.m * min 0 ⟪t, perp p e⟫ + (|N.b / N.m * ⟪t, perp p e⟫| + ‖perp p w‖) ∧
        ⟪m, x 3⟫ ≤ ⟪m, x i⟫ ∧ ⟪m, x i⟫ ≤ ⟪m, x 3⟫ + N.b / N.m * ⟪m, perp p e⟫ := fun i => by
      obtain ⟨α, β, α0, α1, β0, β1, co⟩ := para i
      rw [co t tp, co m mp, tv, mv, abs_mul, abs_of_pos K0]
      have a := mul_le_mul_of_nonneg_right α1 (norm_nonneg (perp p w))
      have b := mul_nonneg α0 (norm_nonneg (perp p w))
      have c := mul_le_mul_of_nonneg_right β1 ss
      have d := mul_nonneg β0 ss
      have lo := rng (v := ⟪t, perp p e⟫) β0 β1
      exact ⟨by linarith [lo.1], by linarith [lo.2], by linarith, by linarith⟩
    have cs : (N.b / N.m * ⟪t, perp p e⟫ / ‖p‖) ^ 2 + (N.b / N.m * ⟪m, perp p e⟫ / ‖p‖) ^ 2 = (N.b / N.m * ‖perp p e‖ / ‖p‖) ^ 2 := by
      rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow, ← add_div, ← mul_add, sq]
    have LA := (div_le_iff₀ np).2 wn
    rcases le_or_gt (-(N.b / N.m * ‖perp p e‖ / 10)) (N.b / N.m * ⟪t, perp p e⟫) with o | o
    · obtain ⟨y, hy, z, hz, pz, hB⟩ := chord_one (convex_convexHull ℝ _) Z hx hp he hw Th p0
      refine finish y z hy hz pz t m t1 m1 tm _ _ _ _ box (unscale np (Pl.one' (div_pos e1 np) (sc q.le) LA (div_nonneg ss' np.le) (div_nonneg (norm_nonneg _) np.le) cs ?_ ?_))
      · exact le_trans (le_of_eq (by ring)) (sc o)
      · rw [ip'] at hB
        have := div_le_div_of_nonneg_right hB (sq_nonneg ‖p‖)
        rw [div_pow ‖z - y‖]; convert this using 1; ring
    · have neg : ⟪perp p w, perp p e⟫ ≤ 0 := by
        rw [← ip]; refine mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (neg_of_mul_neg_right (a := N.b / N.m) (by linarith) K0.le).le
      obtain ⟨y, hy, z, hz, pz, hB⟩ := chord_two (convex_convexHull ℝ _) R L h g hx hp he hw Th p0 β0 hβ neg
      refine finish y z hy hz pz t m t1 m1 tm _ _ _ _ box (unscale np (Pl.three (div_pos e1 np) (sc q.le) LA (div_nonneg ss' np.le) (div_nonneg (norm_nonneg _) np.le) cs ?_ ?_))
      · exact (div_lt_div_of_pos_right o np).trans_eq (by ring)
      · rw [ip'] at hB
        have := div_le_div_of_nonneg_right hB (sq_nonneg ‖p‖)
        rw [div_pow ‖z - y‖]; convert this using 1; ring

/-! ## The result -/

/-- **Theorem B.** With `K (r / c) ≤ W`, `W` at most `A0² (32/33 - 31/200)`, and `|e|² ≤ γ |p|²` from `Tilt`. -/
theorem isRupert_of_range {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.LowFCorner) (g : Range N) {W A0 T β γ : ℝ} (Pl : Plan A0 T β)
    (A00 : 0 ≤ A0) (T0 : 0 ≤ T) (β0 : 0 ≤ β) (hW : N.b / N.m * ((1 - N.J - N.k) / N.c) ≤ W) (W1 : W ≤ 147 / 5000) (WA : W ≤ A0 ^ 2 * (32 / 33 - 31 / 200)) (S3 : Tilt N γ)
    (hβ : β * (N.b / N.m) ≤ 9548 / 10000 * (N.c + N.k * (N.b / N.m))) (hT : (N.b / N.m) ^ 2 * γ ≤ T ^ 2) : IsRupert (univ.image x) := by
  by_cases hL : IsLocallyRupert (univ.image x)
  · exact hL.isRupert
  · exact chord R L h g Pl A00 T0 β0 hβ hT rfl rfl rfl (thinBounds R L h g hW W1 WA S3 hL rfl rfl rfl)

/-- `Tilt` with numbers in place of `s4 (r / c)` and of the factor of `(1 + m - a) / b`. -/
theorem Range.tilt {N : Nums} (g : Range N) (L : N.Label) (h : N.LowFCorner) {W δ γ : ℝ} (hW : N.b / N.m * ((1 - N.J - N.k) / N.c) ≤ W) (Wδ : 31 / 200 * δ ≤ 32 / 33 * (δ - W))
    (δ0 : 0 ≤ δ) (S3 : (1 + 3 / 20 * W + (l4 N - l3 N) / (l3 N - l2 N)) * ((1 - N.J - N.k) / N.c) ≤ γ * s4 N + (1 - δ) * ((1 + N.m - N.a) / N.b)) : Tilt N γ := by
  have Z := g.sizes L h
  have l := lam L (signs L h) (g.mid L h)
  have m0 := L.m0
  have l2b : l2 N ≤ 31 / 200 := by
    unfold l2; rw [div_le_iff₀ l.D2]
    have : N.k ≤ N.k * (N.b / N.m) := le_mul_of_one_le_right Z.k0.le Z.K1
    linarith [g.J, g.c, Z.k1]
  have l3b : 32 / 33 ≤ l3 N := by
    unfold l3; rw [le_div_iff₀ (by linarith)]; linarith [g.a, g.η0]
  have l32 : 0 < l3 N - l2 N := by linarith
  have ρW : (1 - N.J - N.k) / N.c ≤ W := by linarith [le_mul_of_one_le_left Z.r0 Z.K1]
  have a : s4 N * ((1 - N.J - N.k) / N.c) ≤ 3 / 20 * W := mul_le_mul (g.s4_le L h) ρW Z.r0 (by norm_num)
  have b : l3 N / (l3 N - l2 N) * (N.b / N.m * ((1 - N.J - N.k) / N.c)) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ l32]
    have c := mul_le_mul_of_nonneg_left hW l.l30
    have δW : 0 ≤ δ - W := by linarith
    linarith [mul_le_mul_of_nonneg_right l3b δW, mul_le_mul_of_nonneg_right l2b δ0]
  have η00 : 0 ≤ (1 + N.m - N.a) / N.b := div_nonneg (by linarith [g.η0]) L.b0.le
  unfold Tilt
  linarith [mul_le_mul_of_nonneg_right a Z.r0, mul_le_mul_of_nonneg_right b η00]

/-- The shape inequalities under which the thin solids of the case are Rupert: the widest range. `η = 1 + m - a`, `K = b / m`, `r = 1 - J - k`. -/
structure NearWide (N : Nums) : Prop extends Range N where
  K' : 98 / 100 * N.b ≤ N.c * N.m + N.k * N.b
  S3 : (201 / 200 + (l4 N - l3 N) / (l3 N - l2 N)) * ((1 - N.J - N.k) / N.c) ≤ 3 / 10 * s4 N + 193 / 200 * ((1 + N.m - N.a) / N.b)

theorem isRupert_of_nearWide {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.LowFCorner) (n : NearWide N) : IsRupert (univ.image x) := by
  have g := n.toRange
  have Z := g.sizes L h
  have m0 := L.m0
  refine isRupert_of_range R L h g plan_wide (by norm_num) (by norm_num) (by norm_num) Z.r1 le_rfl (by norm_num)
    (g.tilt L h (δ := 7 / 200) (γ := 3 / 10) Z.r1 (by norm_num) (by norm_num) ?_) ?_ ?_
  · linarith [n.S3, Z.r0]
  · have e : N.c + N.k * (N.b / N.m) = (N.c * N.m + N.k * N.b) / N.m := by field_simp
    have := div_le_div_of_nonneg_right n.K' m0.le
    rw [e]; rw [mul_div_assoc] at this; linarith [Z.K1]
  · have := pow_le_pow_left₀ (by linarith [Z.K1]) Z.K2 2
    linarith

/-- The form that the reduction of the case gives. -/
structure Near' (N : Nums) : Prop where
  J : 169 / 200 ≤ N.J
  c : 919 / 1000 ≤ N.c
  a : 39 ≤ N.a
  η0 : N.a ≤ N.m + 1
  K : N.b ≤ 447 / 400 * N.m
  K' : 4923 / 5000 * N.b ≤ N.c * N.m + N.k * N.b
  r : (1 - N.J - N.k) / N.c ≤ 223 / 10000
  f : N.f ≤ 1
  S3 : (101 / 100 + (l4 N - l3 N) / (l3 N - l2 N)) * ((1 - N.J - N.k) / N.c) ≤ 3 / 10 * s4 N + 97 / 100 * ((1 + N.m - N.a) / N.b)

theorem Near'.wide {N : Nums} (n : Near' N) (L : N.Label) (h : N.LowFCorner) : NearWide N := by
  have S := signs L h
  have m0 := L.m0
  have b0 := L.b0
  have c0 := L.c0
  have r := (div_le_iff₀ c0).1 n.r
  have η : (1 + N.m - N.a) / N.b ≤ (1 - N.J - N.k) / N.c := by
    rw [div_le_div_iff₀ b0 c0]; linarith [S.A4]
  refine ⟨⟨by linarith [n.J], by linarith [n.c], by linarith [n.a], n.η0, by linarith [n.K], ?_, n.f⟩, by linarith [n.K'], by linarith [n.S3]⟩
  linarith [mul_le_mul_of_nonneg_right r b0.le, mul_le_mul_of_nonneg_left n.K c0.le, mul_pos c0 m0]

end ThinCorner

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}

/-- **The case `Nums.LowFCorner` near the stratum.** `Nums.CornerLeft` is not needed. -/
theorem lowFCorner_nearWide {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.LowFCorner) (n : ThinCorner.NearWide N) : Rup x :=
  fun A => ThinCorner.isRupert_of_nearWide (R.map A) L h n

theorem lowFCorner_near' {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.LowFCorner) (n : ThinCorner.Near' N) : Rup x :=
  lowFCorner_nearWide R L h (n.wide L h)

/-- The hypotheses are satisfiable, together with `Nums.CornerLeft`. -/
example : ∃ N : Nums, N.Label ∧ N.LowFCorner ∧ N.CornerLeft ∧ ThinCorner.Near' N ∧ ThinCorner.NearWide N :=
  ⟨⟨(878/5), (928/5), (701/4), (1/122), (447/424), (510/511), (178/195), (31/32), (21/256), (19386379805/19398720992), (86039617/14549040744), (310641745/57879126312)⟩,
    by constructor <;> norm_num, by norm_num [Nums.LowFCorner], by norm_num [Nums.CornerLeft],
    by constructor <;> norm_num [ThinCorner.s4, ThinCorner.q, ThinCorner.l2, ThinCorner.l3, ThinCorner.l4],
    by refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> norm_num [ThinCorner.s4, ThinCorner.q, ThinCorner.l2, ThinCorner.l3, ThinCorner.l4]⟩

end MinimalityExtra.PentagonalBipyramid
