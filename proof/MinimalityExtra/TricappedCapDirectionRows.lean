module

public import MinimalityExtra.TricappedRowsOfSixNumberings
public import MinimalityExtra.TricappedCapDirectionAlgebra

@[expose] public noncomputable section

open scoped Topology
open Filter

namespace Minimality.TricappedRows

open Minimality.HubW

/-!
Three caps at a hub: the rows of the six numberings in the coordinates of the edges at the hub, and the two metric rows `basicRows`.

`L.uL`, `L.uM`, `L.uW` are the three caps in these coordinates, rescaled by `L.lam`, `L.mu`, `L.om`.
-/

/-! ### Ratios, the Gram form, the vectors -/

def Letters.p (L : Letters) : ℝ := L.b12 / L.d1
def Letters.q (L : Letters) : ℝ := L.b13 / L.d1
def Letters.r (L : Letters) : ℝ := L.b23 / L.d2
def Letters.s (L : Letters) : ℝ := L.d2 / L.b21
def Letters.t (L : Letters) : ℝ := L.d3 / L.b31
def Letters.η (L : Letters) : ℝ := L.d3 / L.b32
def Letters.k (L : Letters) : ℝ := L.b32 / L.b31
def Letters.K (L : Letters) : ℝ := 1 + L.k - L.t
def Letters.c (L : Letters) : ℝ := 1 - L.s + L.s * L.r
def Letters.E (L : Letters) : ℝ := L.p + L.q - 1
def Letters.lam (L : Letters) : ℝ := L.D1 / L.d1
def Letters.mu (L : Letters) : ℝ := L.D2 / L.b21
def Letters.om (L : Letters) : ℝ := L.D3 / L.b31

/-- The inner product of two vectors given by their coefficients on the three edges at the hub. -/
def Letters.dot (L : Letters) (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * (v.1 * L.g11 + v.2.1 * L.g12 + v.2.2 * L.g13) + u.2.1 * (v.1 * L.g12 + v.2.1 * L.g22 + v.2.2 * L.g23) +
    u.2.2 * (v.1 * L.g13 + v.2.1 * L.g23 + v.2.2 * L.g33)

/-- The edge to the corner 3. -/
def vw : ℝ × ℝ × ℝ := (0, 0, 1)
/-- `w - m`. -/
def vy : ℝ × ℝ × ℝ := (0, -1, 1)
/-- `l - s m - (1 - s) w`. -/
def Letters.vn (L : Letters) : ℝ × ℝ × ℝ := (1, -L.s, -(1 - L.s))
/-- The three caps, rescaled. -/
def Letters.uL (L : Letters) : ℝ × ℝ × ℝ := (-1, L.p, L.q)
def Letters.uM (L : Letters) : ℝ × ℝ × ℝ := (1, -L.s, L.s * L.r)
def Letters.uW (L : Letters) : ℝ × ℝ × ℝ := (1, L.k, -L.t)

/-! ### The shape in ratios -/

structure Pos (L : Letters) : Prop where
  d1 : 0 < L.d1
  d2 : 0 < L.d2
  d3 : 0 < L.d3
  b21 : 0 < L.b21
  b31 : 0 < L.b31
  b32 : 0 < L.b32
  lam : 0 < L.lam
  mu : 0 < L.mu
  om : 0 < L.om

theorem Shape.pos {L : Letters} (S : Shape L) : Pos L := by
  have d1 : 0 < L.d1 := zero_lt_one.trans_le S.d1
  have d2 : 0 < L.d2 := zero_lt_one.trans_le S.d2
  have d3 : 0 < L.d3 := zero_lt_one.trans S.d3
  have b21 : 0 < L.b21 := d2.trans S.h21
  have b31 : 0 < L.b31 := d3.trans S.h31
  have b32 : 0 < L.b32 := d3.trans S.h32
  exact ⟨d1, d2, d3, b21, b31, b32, div_pos (zero_lt_one.trans S.D1) d1, div_pos (zero_lt_one.trans S.D2) b21,
    div_pos (zero_lt_one.trans S.D3) b31⟩

theorem Shape.ratios {L : Letters} (S : Shape L) : Ratios L.s L.p L.q L.t L.η L.r L.k := by
  have P := S.pos
  refine ⟨div_pos P.d2 P.b21, ?_, (div_lt_one P.d1).2 S.h12, div_pos P.d3 P.b31, ?_, (div_lt_one P.d1).2 S.h13, div_pos P.d3 P.b32, ?_,
    (div_lt_one P.d2).2 S.h23, S.fold1, ?_⟩
  · unfold Letters.s Letters.p
    rw [div_lt_div_iff₀ P.b21 P.d1]; linarith [S.p12]
  · unfold Letters.t Letters.q
    rw [div_lt_div_iff₀ P.b31 P.d1]; linarith [S.p13]
  · unfold Letters.η Letters.r
    rw [div_lt_div_iff₀ P.b32 P.d2]; linarith [S.p23]
  · unfold Letters.k Letters.η Letters.t
    have := P.b31.ne'
    have := P.b32.ne'
    field_simp

theorem mu_eq {L : Letters} (P : Pos L) : L.mu = L.c + L.s / L.d2 := by
  unfold Letters.mu Letters.D2 Letters.c Letters.s Letters.r
  have := P.d2.ne'
  have := P.b21.ne'
  field_simp
  ring

theorem om_eq {L : Letters} (P : Pos L) : L.om = L.K + L.t / L.d3 := by
  unfold Letters.om Letters.D3 Letters.K Letters.k Letters.t
  have := P.d3.ne'
  have := P.b31.ne'
  field_simp
  ring

/-! ### The heights -/

theorem h_one (L : Letters) (a b c : ℝ) : L.h a b c 1 = L.dot (1, 0, 0) (a, b, c) := by
  simp [Letters.h, Letters.dot]
theorem h_two (L : Letters) (a b c : ℝ) : L.h a b c 2 = L.dot (0, 1, 0) (a, b, c) := by
  simp [Letters.h, Letters.dot]
theorem h_three (L : Letters) (a b c : ℝ) : L.h a b c 3 = L.dot vw (a, b, c) := by
  simp [Letters.h, Letters.dot, vw]

theorem h_five {L : Letters} (P : Pos L) (a b c : ℝ) : L.h a b c 5 = L.dot L.uL (a, b, c) / L.lam := by
  have e : L.h a b c 5 = (-L.d1 * (a * L.g11 + b * L.g12 + c * L.g13) + L.b12 * (a * L.g12 + b * L.g22 + c * L.g23) +
      L.b13 * (a * L.g13 + b * L.g23 + c * L.g33)) / L.D1 := rfl
  have D : L.D1 ≠ 0 := fun h => P.lam.ne' (by rw [Letters.lam, h, zero_div])
  rw [e, Letters.lam, div_div_eq_mul_div]
  congr 1
  simp only [Letters.dot, Letters.uL, Letters.p, Letters.q]
  have := P.d1.ne'
  field_simp

theorem h_six {L : Letters} (P : Pos L) (a b c : ℝ) : L.h a b c 6 = L.dot L.uM (a, b, c) / L.mu := by
  have e : L.h a b c 6 = (L.b21 * (a * L.g11 + b * L.g12 + c * L.g13) - L.d2 * (a * L.g12 + b * L.g22 + c * L.g23) +
      L.b23 * (a * L.g13 + b * L.g23 + c * L.g33)) / L.D2 := rfl
  rw [e, Letters.mu, div_div_eq_mul_div]
  congr 1
  simp only [Letters.dot, Letters.uM, Letters.s, Letters.r]
  have := P.d2.ne'
  have := P.b21.ne'
  field_simp
  ring

theorem h_four {L : Letters} (P : Pos L) (a b c : ℝ) : L.h a b c 4 = L.dot L.uW (a, b, c) / L.om := by
  have e : L.h a b c 4 = (L.b31 * (a * L.g11 + b * L.g12 + c * L.g13) + L.b32 * (a * L.g12 + b * L.g22 + c * L.g23) -
      L.d3 * (a * L.g13 + b * L.g23 + c * L.g33)) / L.D3 := rfl
  rw [e, Letters.om, div_div_eq_mul_div]
  congr 1
  simp only [Letters.dot, Letters.uW, Letters.k, Letters.t]
  have := P.b31.ne'
  field_simp
  ring

theorem h_rot (L : Letters) (a b c : ℝ) (i : Fin 7) : L.rot.h a b c i = L.h c a b (perm231 i) := by
  have e : ∀ i, perm231 i = ![0, 2, 3, 1, 5, 6, 4] i := fun _ => rfl
  rw [e]
  fin_cases i <;> simp [Letters.h, Letters.rot, Letters.D1, Letters.D2, Letters.D3] <;> ring

theorem h_swap (L : Letters) (a b c : ℝ) (i : Fin 7) : L.swap.h a b c i = L.h a c b (perm132 i) := by
  have e : ∀ i, perm132 i = ![0, 1, 3, 2, 6, 5, 4] i := fun _ => rfl
  rw [e]
  fin_cases i <;> simp [Letters.h, Letters.swap, Letters.D1, Letters.D2, Letters.D3] <;> ring

theorem lim0 {a b : ℝ} (h : ∀ θ, 0 < θ → θ ≤ 1 → 0 ≤ a + θ * b) : 0 ≤ a := by
  by_contra c
  rw [not_le] at c
  have m : 0 < 2 * (|b| + 1) := by positivity
  have t0 : 0 < min 1 (-a / (2 * (|b| + 1))) := lt_min one_pos (div_pos (neg_pos.2 c) m)
  have k := h _ t0 (min_le_left _ _)
  have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 (-a / (2 * (|b| + 1)))) (show 0 ≤ |b| + 1 by positivity)
  have e : -a / (2 * (|b| + 1)) * (|b| + 1) = -a / 2 := by
    have : |b| + 1 ≠ 0 := by positivity
    field_simp
  have h2 := mul_le_mul_of_nonneg_left (show b ≤ |b| + 1 by linarith [le_abs_self b]) t0.le
  linarith

/-! ### The views of the rows, at their limits -/

variable {L : Letters}

/-- The quadrilateral views of the numbering `3 1 2`: the direction `l - u m - (1 - u) w` for `s ≤ u ≤ p`. -/
theorem quadW (S : Shape L) (R : Rows30 L) {u : ℝ} (su : L.s ≤ u) (up : u ≤ L.p) :
    let v : ℝ × ℝ × ℝ := (1, -u, -(1 - u))
    0 ≤ L.dot vw v ∧ 0 ≤ L.dot L.uW v ∧ L.dot (0, 1, 0) v ≤ L.dot vw v ∧ L.dot (0, 1, 0) v ≤ L.dot L.uW v / L.om := by
  intro v
  have P := S.pos
  have T := S.ratios
  set β0 := (L.s + L.p) / 2 with hβ0
  have sβ : L.s < β0 := by rw [hβ0]; linarith [T.sp]
  have βp : β0 < L.p := by rw [hβ0]; linarith [T.sp]
  set ε := min ((1 - β0) / 2) (1 / (2 * L.d1)) with hε
  have ε0 : 0 < ε := lt_min (by linarith [T.p1]) (by have := P.d1; positivity)
  have εa : ε ≤ (1 - β0) / 2 := min_le_left _ _
  have εb : L.d1 * ε ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right ((1 - β0) / 2) (1 / (2 * L.d1))) P.d1.le
    have e : L.d1 * (1 / (2 * L.d1)) = 1 / 2 := by
      have := P.d1.ne'
      field_simp
    linarith
  set v1 : ℝ × ℝ × ℝ := (1, -β0, -(1 - β0 - ε)) with hv1
  have key : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      let z : ℝ × ℝ × ℝ := (1, -u + θ * (-β0 - -u), -(1 - u) + θ * (-(1 - β0 - ε) - -(1 - u)))
      0 ≤ L.dot vw z ∧ 0 ≤ L.dot L.uW z / L.om ∧ L.dot (0, 1, 0) z ≤ L.dot vw z ∧ L.dot (0, 1, 0) z ≤ L.dot L.uW z / L.om := by
    intro θ θ0 θ1 z
    set β := u + θ * (β0 - u) with hβ
    set α := 1 - β - θ * ε with hα
    have sb : L.s < β := by
      have := mul_pos θ0 (sub_pos.2 sβ)
      have := mul_nonneg (sub_nonneg.2 θ1) (sub_nonneg.2 su)
      rw [hβ]; linear_combination this + ‹0 < θ * (β0 - L.s)›
    have bp : β < L.p := by
      have h1 := mul_pos θ0 (sub_pos.2 βp)
      have := mul_nonneg (sub_nonneg.2 θ1) (sub_nonneg.2 up)
      rw [hβ]; linear_combination this + h1
    have θε : θ * ε ≤ ε := mul_le_of_le_one_left ε0.le θ1
    have θε0 : 0 < θ * ε := mul_pos θ0 ε0
    have α0 : 0 < α := by
      have h1 := mul_nonneg (sub_nonneg.2 θ1) (sub_nonneg.2 up)
      have h2 := mul_pos θ0 (show 0 < 1 - β0 - ε by linarith [T.p1])
      have h3 := mul_nonneg (sub_nonneg.2 θ1) (show 0 ≤ 1 - L.p by linarith [T.p1])
      have h4 : 0 < (1 - θ) * (1 - u) + θ * (1 - β0 - ε) := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 θ1) (by linarith [T.p1])) h2
      rw [hα, hβ]; linear_combination h4
    have αt : α < L.t := by rw [hα]; linarith [T.st]
    have αq : α < L.q := by rw [hα]; linarith [T.st, T.tq]
    have c1 : L.d1 * (1 - α - β) < 1 := by
      have e : 1 - α - β = θ * ε := by rw [hα]; ring
      rw [e]; linarith [mul_le_mul_of_nonneg_left θε P.d1.le]
    have c2 : L.b31 * α < L.d3 := by
      have := (lt_div_iff₀ P.b31).1 αt
      linarith
    have c3 : L.d2 < L.b21 * β := by
      have := (div_lt_iff₀ P.b21).1 sb
      linarith
    have c4 : L.d1 * α < L.b13 := by
      have := (lt_div_iff₀ P.d1).1 αq
      linarith
    have c5 : L.d1 * β < L.b12 := by
      have := (lt_div_iff₀ P.d1).1 bp
      linarith
    have k := R.p312.quad α β α0 (T.s0.trans sb) (by rw [hα]; linarith) c1 c2 c3 c4 c5
    simp only [h_rot] at k
    have i1 : perm231 (perm231 1) = 3 := by decide
    have i3 : perm231 (perm231 3) = 2 := by decide
    have i5 : perm231 (perm231 5) = 4 := by decide
    rw [i1, i3, i5, h_three, h_four P, h_two] at k
    have e : ((1 : ℝ), -β, -α) = z := by
      simp only [z, hα, hβ, Prod.mk.injEq, true_and]
      constructor <;> ring
    rwa [e] at k
  have lin : ∀ (f : ℝ × ℝ × ℝ) (θ : ℝ), L.dot f (1, -u + θ * (-β0 - -u), -(1 - u) + θ * (-(1 - β0 - ε) - -(1 - u))) =
      L.dot f v + θ * (L.dot f v1 - L.dot f v) := by
    intro f θ; simp only [Letters.dot, v, hv1]; ring
  have g1 : 0 ≤ L.dot vw v := lim0 (b := L.dot vw v1 - L.dot vw v) fun θ a b => by
    rw [← lin]; exact (key θ a b).1
  have g2 : 0 ≤ L.dot L.uW v / L.om := lim0 (b := (L.dot L.uW v1 - L.dot L.uW v) / L.om) fun θ a b => by
    have := (key θ a b).2.1
    rw [lin] at this
    linear_combination this
  have g3 : 0 ≤ L.dot vw v - L.dot (0, 1, 0) v :=
    lim0 (b := (L.dot vw v1 - L.dot vw v) - (L.dot (0, 1, 0) v1 - L.dot (0, 1, 0) v)) fun θ a b => by
      have := (key θ a b).2.2.1
      rw [lin, lin] at this
      linear_combination this
  have g4 : 0 ≤ L.dot L.uW v / L.om - L.dot (0, 1, 0) v :=
    lim0 (b := (L.dot L.uW v1 - L.dot L.uW v) / L.om - (L.dot (0, 1, 0) v1 - L.dot (0, 1, 0) v)) fun θ a b => by
      have := (key θ a b).2.2.2
      rw [lin, lin] at this
      linear_combination this
  refine ⟨g1, ?_, sub_nonneg.1 g3, sub_nonneg.1 g4⟩
  have := mul_nonneg g2 P.om.le
  rwa [div_mul_cancel₀ _ P.om.ne'] at this

/-- The quadrilateral view of the numbering `1 2 3` at `m - (1 - η) l - η w`. -/
theorem quadL (S : Shape L) (R : Rows30 L) :
    let v : ℝ × ℝ × ℝ := (-(1 - L.η), 1, -L.η)
    0 ≤ L.dot (1, 0, 0) v ∧ 0 ≤ L.dot L.uL v := by
  intro v
  have P := S.pos
  have T := S.ratios
  set β0 := (L.η + L.r) / 2 with hβ0
  have hβ : L.η < β0 := by rw [hβ0]; linarith [T.hr]
  have βr : β0 < L.r := by rw [hβ0]; linarith [T.hr]
  have β1 : β0 < 1 := βr.trans T.r1
  set ε := min ((1 - β0) / 2) (1 / (2 * L.d2)) with hε
  have ε0 : 0 < ε := lt_min (by linarith) (by have := P.d2; positivity)
  have εa : ε ≤ (1 - β0) / 2 := min_le_left _ _
  have εb : L.d2 * ε ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right ((1 - β0) / 2) (1 / (2 * L.d2))) P.d2.le
    have e : L.d2 * (1 / (2 * L.d2)) = 1 / 2 := by
      have := P.d2.ne'
      field_simp
    linarith
  set v1 : ℝ × ℝ × ℝ := (-(1 - β0 - ε), 1, -β0) with hv1
  have key : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      let z : ℝ × ℝ × ℝ := (-(1 - L.η) + θ * (-(1 - β0 - ε) - -(1 - L.η)), 1, -L.η + θ * (-β0 - -L.η))
      0 ≤ L.dot (1, 0, 0) z ∧ 0 ≤ L.dot L.uL z / L.lam := by
    intro θ θ0 θ1 z
    set β := L.η + θ * (β0 - L.η) with hb
    set α := 1 - β - θ * ε with hα
    have hb1 : L.η < β := by
      have := mul_pos θ0 (sub_pos.2 hβ)
      rw [hb]; linarith
    have br : β ≤ β0 := by
      have := mul_le_of_le_one_left (sub_nonneg.2 hβ.le) θ1
      rw [hb]; linarith
    have θε : θ * ε ≤ ε := mul_le_of_le_one_left ε0.le θ1
    have θε0 : 0 < θ * ε := mul_pos θ0 ε0
    have α0 : 0 < α := by rw [hα]; linarith
    have α1 : α ≤ 1 := by rw [hα]; linarith [T.h0]
    have β0' : 0 < β := T.h0.trans hb1
    have c1 : L.d2 * (1 - α - β) < 1 := by
      have e : 1 - α - β = θ * ε := by rw [hα]; ring
      rw [e]; linarith [mul_le_mul_of_nonneg_left θε P.d2.le]
    have c2 : L.b12 * α < L.d1 := lt_of_le_of_lt (mul_le_of_le_one_right S.b120.le α1) S.h12
    have c3 : L.d3 < L.b32 * β := by
      have := (div_lt_iff₀ P.b32).1 hb1
      linarith
    have c4 : L.d2 * α < L.b21 := lt_of_le_of_lt (mul_le_of_le_one_right P.d2.le α1) S.h21
    have c5 : L.d2 * β < L.b23 := by
      have := (lt_div_iff₀ P.d2).1 (lt_of_le_of_lt br βr)
      linarith
    have k := R.p123.quad α β α0 β0' (by rw [hα]; linarith) c1 c2 c3 c4 c5
    dsimp only at k
    rw [h_one, h_five P] at k
    have e : (-α, (1 : ℝ), -β) = z := by
      simp only [z, hα, hb, Prod.mk.injEq, true_and]
      constructor <;> ring
    rw [e] at k
    exact ⟨k.1, k.2.1⟩
  have lin : ∀ (f : ℝ × ℝ × ℝ) (θ : ℝ), L.dot f (-(1 - L.η) + θ * (-(1 - β0 - ε) - -(1 - L.η)), 1, -L.η + θ * (-β0 - -L.η)) =
      L.dot f v + θ * (L.dot f v1 - L.dot f v) := by
    intro f θ; simp only [Letters.dot, v, hv1]; ring
  have g1 : 0 ≤ L.dot (1, 0, 0) v := lim0 (b := L.dot (1, 0, 0) v1 - L.dot (1, 0, 0) v) fun θ a b => by
    rw [← lin]; exact (key θ a b).1
  have g2 : 0 ≤ L.dot L.uL v / L.lam := lim0 (b := (L.dot L.uL v1 - L.dot L.uL v) / L.lam) fun θ a b => by
    have := (key θ a b).2
    rw [lin] at this
    linear_combination this
  refine ⟨g1, ?_⟩
  have := mul_nonneg g2 P.lam.le
  rwa [div_mul_cancel₀ _ P.lam.ne'] at this

/-- The quadrilateral view through the hub at its two ends `v₀ = (d₁, d₂, 1 - d₁ - d₂)` and `v₁ = (1, q/r, -q)`. -/
theorem hubEnds (S : Shape L) (R : Rows30 L) :
    0 ≤ L.dot L.uM (L.d1, L.d2, 1 - L.d1 - L.d2) ∧ 0 ≤ L.dot L.uL (L.d1, L.d2, 1 - L.d1 - L.d2) ∧
      L.lam * L.dot vw (1, L.q / L.r, -L.q) ≤ L.dot L.uL (1, L.q / L.r, -L.q) := by
  have P := S.pos
  have T := S.ratios
  have q0 : 0 < L.q := T.t0.trans T.tq
  have r0 : 0 < L.r := T.h0.trans T.hr
  set D := L.d1 + L.d2 - 1 with hD
  have D1 : 1 ≤ D := by rw [hD]; linarith [S.d1, S.d2]
  have D0 : 0 < D := zero_lt_one.trans_le D1
  set a0 := L.d1 / D with ha0
  set c0 := L.d2 / D with hc0
  set a1 := 1 / L.q with ha1
  set c1 := 1 / L.r with hc1
  set v0 : ℝ × ℝ × ℝ := (a0, c0, -1) with hv0
  set v1 : ℝ × ℝ × ℝ := (a1, c1, -1) with hv1
  have key : ∀ μ : ℝ, 0 < μ → μ < 1 →
      let z : ℝ × ℝ × ℝ := (a0 + μ * (a1 - a0), c0 + μ * (c1 - c0), -1)
      0 ≤ L.dot L.uL z / L.lam ∧ 0 ≤ L.dot L.uM z / L.mu ∧ L.dot vw z ≤ L.dot L.uL z / L.lam := by
    intro μ μ0 μ1 z
    set a := a0 + μ * (a1 - a0) with ha
    set c := c0 + μ * (c1 - c0) with hc
    have mix : ∀ f g : ℝ, 0 ≤ f → 0 < g → 0 < (1 - μ) * f + μ * g := fun f g hf hg =>
      add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hf) (mul_pos μ0 hg)
    have mix' : ∀ f g : ℝ, 0 < f → 0 ≤ g → 0 < (1 - μ) * f + μ * g := fun f g hf hg =>
      add_pos_of_pos_of_nonneg (mul_pos (by linarith) hf) (mul_nonneg μ0.le hg)
    have a00 : 0 < a0 := div_pos P.d1 D0
    have c00 : 0 < c0 := div_pos P.d2 D0
    have a10 : 0 < a1 := by positivity
    have c10 : 0 < c1 := by positivity
    have A0 : 0 < a := by
      have := mix' a0 a1 a00 a10.le
      rw [ha]; linear_combination this
    have C0 : 0 < c := by
      have := mix' c0 c1 c00 c10.le
      rw [hc]; linear_combination this
    have s0 : a0 + c0 - 1 = 1 / D := by
      rw [ha0, hc0]
      have := D0.ne'
      field_simp
      rw [hD]; ring
    have e0a : L.d1 * (a0 + c0 - 1) - a0 = 0 := by rw [s0, ha0]; ring
    have e0c : L.d2 * (a0 + c0 - 1) - c0 = 0 := by rw [s0, hc0]; ring
    have a1g : 1 < a1 := by rw [ha1, lt_div_iff₀ q0]; linarith [T.q1]
    have c1g : 1 < c1 := by rw [hc1, lt_div_iff₀ r0]; linarith [T.r1]
    have e1a : 0 < L.d1 * (a1 + c1 - 1) - a1 := by
      have := mul_le_mul_of_nonneg_right S.d1 (show 0 ≤ a1 + c1 - 1 by linarith)
      linarith
    have e1c : 0 < L.d2 * (a1 + c1 - 1) - c1 := by
      have := mul_le_mul_of_nonneg_right S.d2 (show 0 ≤ a1 + c1 - 1 by linarith)
      linarith
    have h1 : a < L.d1 * (a + c - 1) := by
      have := mix _ _ e0a.symm.le e1a
      rw [ha, hc]; linear_combination this
    have h2 : c < L.d2 * (a + c - 1) := by
      have := mix _ _ e0c.symm.le e1c
      rw [ha, hc]; linear_combination this
    have b13D : L.b13 < D := by rw [hD]; linarith [S.h13, S.d2]
    have b23D : L.b23 < D := by rw [hD]; linarith [S.h23, S.d1]
    have h3 : L.b13 * a < L.d1 := by
      have f0 : 0 < L.d1 - L.b13 * a0 := by
        have e : L.d1 - L.b13 * a0 = L.d1 * (D - L.b13) / D := by
          rw [ha0]; have := D0.ne'; field_simp
        rw [e]; exact div_pos (mul_pos P.d1 (sub_pos.2 b13D)) D0
      have f1 : L.d1 - L.b13 * a1 = 0 := by
        rw [ha1]; unfold Letters.q
        have := P.d1.ne'; have := S.b130.ne'; field_simp; ring
      have := mix' _ _ f0 f1.symm.le
      rw [ha]; linear_combination this
    have h4 : L.b23 * c < L.d2 := by
      have f0 : 0 < L.d2 - L.b23 * c0 := by
        have e : L.d2 - L.b23 * c0 = L.d2 * (D - L.b23) / D := by
          rw [hc0]; have := D0.ne'; field_simp
        rw [e]; exact div_pos (mul_pos P.d2 (sub_pos.2 b23D)) D0
      have f1 : L.d2 - L.b23 * c1 = 0 := by
        rw [hc1]; unfold Letters.r
        have := P.d2.ne'; have := S.b230.ne'; field_simp; ring
      have := mix' _ _ f0 f1.symm.le
      rw [hc]; linear_combination this
    have h5 : L.d3 * a < L.b31 := by
      have t1 : L.t < 1 := T.tq.trans T.q1
      have f0 : 0 < 1 - L.t * a0 := by
        have : a0 ≤ 1 := by rw [ha0, div_le_one D0, hD]; linarith [S.d2]
        linarith [mul_le_mul_of_nonneg_left this T.t0.le]
      have f1 : 0 < 1 - L.t * a1 := by
        rw [ha1, mul_one_div, sub_pos, div_lt_one q0]; exact T.tq
      have g := mix _ _ f0.le f1
      have : L.t * a < 1 := by rw [ha]; linear_combination g
      have e : L.d3 * a = L.b31 * (L.t * a) := by
        unfold Letters.t; have := P.b31.ne'; field_simp
      rw [e]; exact mul_lt_of_lt_one_right P.b31 this
    have h6 : L.d3 * c < L.b32 := by
      have η1 : L.η < 1 := T.hr.trans T.r1
      have f0 : 0 < 1 - L.η * c0 := by
        have : c0 ≤ 1 := by rw [hc0, div_le_one D0, hD]; linarith [S.d1]
        linarith [mul_le_mul_of_nonneg_left this T.h0.le]
      have f1 : 0 < 1 - L.η * c1 := by
        rw [hc1, mul_one_div, sub_pos, div_lt_one r0]; exact T.hr
      have g := mix _ _ f0.le f1
      have : L.η * c < 1 := by rw [hc]; linear_combination g
      have e : L.d3 * c = L.b32 * (L.η * c) := by
        unfold Letters.η; have := P.b32.ne'; field_simp
      rw [e]; exact mul_lt_of_lt_one_right P.b32 this
    have k := R.p123.hubQuad a c A0 C0 h1 h2 h3 h4 h5 h6
    dsimp only at k
    rw [h_three, h_five P, h_six P] at k
    exact ⟨k.1, k.2.1, k.2.2.1⟩
  have lin0 : ∀ (f : ℝ × ℝ × ℝ) (θ : ℝ), L.dot f (a0 + θ / 2 * (a1 - a0), c0 + θ / 2 * (c1 - c0), -1) =
      L.dot f v0 + θ * ((L.dot f v1 - L.dot f v0) / 2) := by
    intro f θ; simp only [Letters.dot, hv0, hv1]; ring
  have lin1 : ∀ (f : ℝ × ℝ × ℝ) (θ : ℝ), L.dot f (a0 + (1 - θ / 2) * (a1 - a0), c0 + (1 - θ / 2) * (c1 - c0), -1) =
      L.dot f v1 + θ * ((L.dot f v0 - L.dot f v1) / 2) := by
    intro f θ; simp only [Letters.dot, hv0, hv1]; ring
  have gM : 0 ≤ L.dot L.uM v0 / L.mu := lim0 (b := (L.dot L.uM v1 - L.dot L.uM v0) / 2 / L.mu) fun θ a b => by
    have := (key (θ / 2) (by linarith) (by linarith)).2.1
    rw [lin0] at this
    linear_combination this
  have gL : 0 ≤ L.dot L.uL v0 / L.lam := lim0 (b := (L.dot L.uL v1 - L.dot L.uL v0) / 2 / L.lam) fun θ a b => by
    have := (key (θ / 2) (by linarith) (by linarith)).1
    rw [lin0] at this
    linear_combination this
  have g1 : 0 ≤ L.dot L.uL v1 / L.lam - L.dot vw v1 :=
    lim0 (b := (L.dot L.uL v0 - L.dot L.uL v1) / 2 / L.lam - (L.dot vw v0 - L.dot vw v1) / 2) fun θ a b => by
      have := (key (1 - θ / 2) (by linarith) (by linarith)).2.2
      rw [lin1, lin1] at this
      linear_combination this
  have e0 : ∀ f, L.dot f (L.d1, L.d2, 1 - L.d1 - L.d2) = D * L.dot f v0 := by
    intro f
    have h1 : D * a0 = L.d1 := mul_div_cancel₀ _ D0.ne'
    have h2 : D * c0 = L.d2 := mul_div_cancel₀ _ D0.ne'
    have h3 : 1 - L.d1 - L.d2 = D * -1 := by rw [hD]; ring
    rw [h3, ← h1, ← h2]
    simp only [Letters.dot, hv0]; ring
  have e1 : ∀ f, L.dot f (1, L.q / L.r, -L.q) = L.q * L.dot f v1 := by
    intro f
    have := q0.ne'
    have := r0.ne'
    simp only [Letters.dot, hv1, ha1, hc1]
    field_simp
  have nn : ∀ {x d : ℝ}, 0 < d → 0 ≤ x / d → 0 ≤ x := fun d0 h => by
    have := mul_nonneg h d0.le
    rwa [div_mul_cancel₀ _ d0.ne'] at this
  refine ⟨?_, ?_, ?_⟩
  · rw [e0]; exact mul_nonneg D0.le (nn P.mu gM)
  · rw [e0]; exact mul_nonneg D0.le (nn P.lam gL)
  · have h1 : L.dot vw v1 * L.lam ≤ L.dot L.uL v1 := (le_div_iff₀ P.lam).1 (sub_nonneg.1 g1)
    rw [e1, e1]
    have := mul_le_mul_of_nonneg_left h1 q0.le
    linarith

/-! ### The metric rows -/

/-- `x = w·n` and the others, in the letters. -/
def Letters.N (L : Letters) : ℝ := L.g33 - L.g23
def Letters.Y (L : Letters) : ℝ := L.dot vy vy
def Letters.x (L : Letters) : ℝ := L.dot vw L.vn
def Letters.P (L : Letters) : ℝ := L.dot vy L.vn
def Letters.C (L : Letters) : ℝ := L.dot L.vn L.vn
def Letters.D (L : Letters) : ℝ := L.dot L.uL vy

theorem metric (S : Shape L) (G : Gram L) (R : Rows30 L) :
    Metric L.s L.p L.q L.t L.η L.k L.N L.Y L.x L.P L.C L.D := by
  have P := S.pos
  have T := S.ratios
  have gram : ∀ v : ℝ × ℝ × ℝ, ¬ (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0) → 0 < L.dot v v := by
    intro v h
    have := G _ _ _ h
    simp only [Letters.dot]; linear_combination this
  have qs := quadW S R le_rfl T.sp.le
  have qp := quadW S R T.sp.le le_rfl
  have ql := quadL S R
  -- two views with a cap against the base
  have c1 : 0 ≤ L.dot L.uL vy := by
    have k := R.p132.capAgainstBase (show L.d3 ≤ L.b32 from S.h32.le)
    rw [h_swap, show perm132 5 = 5 by decide, h_five P] at k
    have := mul_nonneg k P.lam.le
    rwa [div_mul_cancel₀ _ P.lam.ne'] at this
  have c3 : 0 ≤ L.dot L.uW (-1, 1, 0) := by
    have k := R.p321.capAgainstBase (show L.d2 ≤ L.b21 from S.h21.le)
    rw [h_swap, show perm132 5 = 5 by decide, h_rot, h_rot, show perm231 (perm231 5) = 4 by decide, h_four P] at k
    have := mul_nonneg k P.om.le
    rwa [div_mul_cancel₀ _ P.om.ne'] at this
  refine ⟨gram vy (by simp [vy]), gram L.vn (by simp [Letters.vn]), ?eD, qs.1, ?P0, c1, ?A1, ?lo, ?hi⟩
  case eD =>
    simp only [Letters.D, Letters.N, Letters.Y, Letters.P, Letters.dot, Letters.uL, Letters.vn, vy]; ring
  case P0 =>
    have e : L.P = L.dot vw (1, -L.s, -(1 - L.s)) - L.dot (0, 1, 0) (1, -L.s, -(1 - L.s)) := by
      simp only [Letters.P, Letters.dot, Letters.vn, vy, vw]; ring
    rw [e]; exact sub_nonneg.2 qs.2.2.1
  case A1 =>
    have e : (L.s * L.Y - L.P - L.N) - (1 - L.η) * (L.s * (L.s * L.Y - L.P - L.N) + (L.x + L.C - L.s * L.P)) =
        L.dot (1, 0, 0) (-(1 - L.η), 1, -L.η) := by
      simp only [Letters.Y, Letters.P, Letters.N, Letters.x, Letters.C, Letters.dot, Letters.vn, vy, vw]; ring
    have := ql.1
    linarith
  case lo =>
    have e : ((1 + L.k - L.t) * L.x - (L.s + L.k) * L.P + L.C) -
        (L.p - L.s) * ((L.s + L.k) * L.Y - (1 + L.k - L.t) * L.N - L.P) = L.dot L.uW (1, -L.p, -(1 - L.p)) := by
      simp only [Letters.Y, Letters.P, Letters.N, Letters.x, Letters.C, Letters.dot, Letters.uW, Letters.vn, vy, vw]; ring
    have := qp.2.1
    linarith
  case hi =>
    have e : (1 - L.s) * ((L.s + L.k) * L.Y - (1 + L.k - L.t) * L.N - L.P) - ((1 + L.k - L.t) * L.x - (L.s + L.k) * L.P + L.C) =
        L.dot L.uW (-1, 1, 0) := by
      simp only [Letters.Y, Letters.P, Letters.N, Letters.x, Letters.C, Letters.dot, Letters.uW, Letters.vn, vy, vw]; ring
    linarith

/-! ### Two metric rows -/

theorem basicRows (S : Shape L) (G : Gram L) (R : Rows30 L) : L.g23 < L.g33 ∧ L.g13 < L.g12 := by
  have T := S.ratios
  have M := metric S G R
  have N0 := N_pos T M
  have eA : L.g12 - L.g13 = L.s * L.Y - L.P - L.N := by
    simp only [Letters.Y, Letters.P, Letters.N, Letters.dot, Letters.vn, vy]; ring
  refine ⟨sub_pos.1 N0, ?_⟩
  have := A_pos T M
  linarith

end Minimality.TricappedRows
