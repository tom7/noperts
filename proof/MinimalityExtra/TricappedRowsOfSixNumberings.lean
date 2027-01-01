module

public import MinimalityExtra.TricappedViewThroughTheHub
public import MinimalityExtra.TricappedInequalities.Statements1

@[expose] public section

/-!
Three caps at a hub: the numbers of the caps and the inner products at the hub as letters, and the rows that hold in the numberings of the corners for a solid which is not
locally Rupert (`rows30`). `isLocallyRupert_of_shape` reduces the case to these letters.
-/

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge

namespace Minimality.TricappedRows

/-! ### The letters -/

/-- The numbers of the three caps and the inner products of the three edges of the tetrahedron at the hub. -/
structure Letters where
  (d1 b12 b13 d2 b21 b23 d3 b31 b32 : ℝ)
  (g11 g22 g33 g12 g13 g23 : ℝ)

/-- The corners in the order `2, 3, 1`. -/
def Letters.rot (L : Letters) : Letters :=
  ⟨L.d2, L.b23, L.b21, L.d3, L.b32, L.b31, L.d1, L.b12, L.b13, L.g22, L.g33, L.g11, L.g23, L.g12, L.g13⟩

/-- The corners in the order `1, 3, 2`. -/
def Letters.swap (L : Letters) : Letters :=
  ⟨L.d1, L.b13, L.b12, L.d3, L.b31, L.b32, L.d2, L.b21, L.b23, L.g11, L.g33, L.g22, L.g13, L.g12, L.g23⟩

def Letters.D1 (L : Letters) : ℝ := 1 - L.d1 + L.b12 + L.b13
def Letters.D2 (L : Letters) : ℝ := 1 - L.d2 + L.b21 + L.b23
def Letters.D3 (L : Letters) : ℝ := 1 - L.d3 + L.b31 + L.b32

/-- The height of the vertex `i` over the hub, for the view `c₁ e₁ + c₂ e₂ + c₃ e₃`, where `e_i` is the edge from the hub to the corner `i`. -/
noncomputable def Letters.h (L : Letters) (c₁ c₂ c₃ : ℝ) : Fin 7 → ℝ :=
  let n1 := c₁ * L.g11 + c₂ * L.g12 + c₃ * L.g13
  let n2 := c₁ * L.g12 + c₂ * L.g22 + c₃ * L.g23
  let n3 := c₁ * L.g13 + c₂ * L.g23 + c₃ * L.g33
  ![0, n1, n2, n3, (L.b31 * n1 + L.b32 * n2 - L.d3 * n3) / L.D3, (-L.d1 * n1 + L.b12 * n2 + L.b13 * n3) / L.D1,
    (L.b21 * n1 - L.d2 * n2 + L.b23 * n3) / L.D2]

/-! ### The rows -/

/-- The rows for one numbering. -/
structure Rows (L : Letters) : Prop where
  /-- `HubQuad.hub_quad`. -/
  hubQuad : ∀ a c : ℝ, 0 < a → 0 < c → a < L.d1 * (a + c - 1) → c < L.d2 * (a + c - 1) → L.b13 * a < L.d1 → L.b23 * c < L.d2 →
    L.d3 * a < L.b31 → L.d3 * c < L.b32 →
    let h := L.h a c (-1)
    0 ≤ h 5 ∧ 0 ≤ h 6 ∧ h 3 ≤ h 5 ∧ h 3 ≤ h 6
  /-- `TricappedInterval.quad`. -/
  quad : ∀ α β : ℝ, 0 < α → 0 < β → α + β < 1 → L.d2 * (1 - α - β) < 1 → L.b12 * α < L.d1 → L.d3 < L.b32 * β → L.d2 * α < L.b21 →
    L.d2 * β < L.b23 →
    let h := L.h (-α) 1 (-β)
    0 ≤ h 1 ∧ 0 ≤ h 5 ∧ h 3 ≤ h 1 ∧ h 3 ≤ h 5
  /-- `TricappedInterval.inner_cap_nonneg`. -/
  capAgainstBase : L.d2 ≤ L.b23 → 0 ≤ L.h 0 1 (-1) 5
  /-- `TricappedWithLevelOfCornerLocally`, first part. -/
  levelOfACorner : ∀ y z : ℝ, L.d3 < L.b31 * z → L.d1 * (1 - z) < 1 + L.b12 → L.b12 < L.d1 * y → z < L.d3 * (y + z - 1) →
    L.d2 * (y + z - 1) < y → L.d1 * z < L.b13 → z < 1 →
    let h := L.h (-1) y z
    h 3 ≤ h 1 → h 3 ≤ h 2 → h 3 ≤ h 4 → 0 ≤ h 3 → h 5 ≤ h 3 → False

/-- The rows for all six numberings. -/
structure Rows30 (L : Letters) : Prop where
  p123 : Rows L
  p312 : Rows L.rot.rot
  p132 : Rows L.swap
  p213 : Rows L.rot.swap
  p321 : Rows L.rot.rot.swap

/-! ### The solid -/

/-- The solid with its letters. -/
structure Model (x : Fin 7 → ℝ³) (L : Letters) : Prop where
  inj : Function.Injective x
  solid : Solid x
  k1 : IsCapWithNumbers x 1 2 3 5 L.d1 L.b12 L.b13
  k2 : IsCapWithNumbers x 2 1 3 6 L.d2 L.b21 L.b23
  k3 : IsCapWithNumbers x 3 1 2 4 L.d3 L.b31 L.b32
  g11 : L.g11 = ⟪x 1 - x 0, x 1 - x 0⟫
  g22 : L.g22 = ⟪x 2 - x 0, x 2 - x 0⟫
  g33 : L.g33 = ⟪x 3 - x 0, x 3 - x 0⟫
  g12 : L.g12 = ⟪x 1 - x 0, x 2 - x 0⟫
  g13 : L.g13 = ⟪x 1 - x 0, x 3 - x 0⟫
  g23 : L.g23 = ⟪x 2 - x 0, x 3 - x 0⟫

variable {x : Fin 7 → ℝ³} {L : Letters}

theorem Model.tent (M : Model x L) : ∃ d b, Tent x d b 1 2 3 5 6 4 ∧
    (L.d1 = d 1 ∧ L.b12 = b 1 2 ∧ L.b13 = b 1 3) ∧ (L.d2 = d 2 ∧ L.b21 = b 2 1 ∧ L.b23 = b 2 3) ∧
    (L.d3 = d 3 ∧ L.b31 = b 3 1 ∧ L.b32 = b 3 2) := by
  obtain ⟨d, b, H⟩ := tent_of_solid M.solid
  exact ⟨d, b, H, numbers H M.k1, numbers H.rot.swap M.k2, numbers H.rot M.k3⟩

/-- The vector of the view with the coefficients `c₁`, `c₂`, `c₃`. -/
noncomputable def U (x : Fin 7 → ℝ³) (c₁ c₂ c₃ : ℝ) : ℝ³ := c₁ • (x 1 - x 0) + c₂ • (x 2 - x 0) + c₃ • (x 3 - x 0)

theorem Model.height (M : Model x L) (c₁ c₂ c₃ : ℝ) (i : Fin 7) : ⟪U x c₁ c₂ c₃, x i - x 0⟫ = L.h c₁ c₂ c₃ i := by
  obtain ⟨d, b, H, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := M.tent
  have n1 : ⟪U x c₁ c₂ c₃, x 1 - x 0⟫ = c₁ * L.g11 + c₂ * L.g12 + c₃ * L.g13 := by
    rw [M.g11, M.g12, M.g13, U, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (x 1 - x 0) (x 2 - x 0), real_inner_comm (x 1 - x 0) (x 3 - x 0)]
  have n2 : ⟪U x c₁ c₂ c₃, x 2 - x 0⟫ = c₁ * L.g12 + c₂ * L.g22 + c₃ * L.g23 := by
    rw [M.g12, M.g22, M.g23, U, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (x 2 - x 0) (x 3 - x 0)]
  have n3 : ⟪U x c₁ c₂ c₃, x 3 - x 0⟫ = c₁ * L.g13 + c₂ * L.g23 + c₃ * L.g33 := by
    rw [M.g13, M.g23, M.g33, U, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have e5 := H.ci.inner (U x c₁ c₂ c₃)
  have e6 := H.cj.inner (U x c₁ c₂ c₃)
  have e4 := H.ck.inner (U x c₁ c₂ c₃)
  have p5 := H.ci.D0
  have p6 := H.cj.D0
  have p4 := H.ck.D0
  simp only [D, n1, n2, n3, ← a1, ← a2, ← a3, ← a4, ← a5, ← a6, ← a7, ← a8, ← a9] at e4 e5 e6 p4 p5 p6
  fin_cases i
  · simp [Letters.h]
  · exact n1
  · exact n2
  · exact n3
  · change _ = _ / L.D3
    rw [eq_div_iff (show L.D3 ≠ 0 from p4.ne'), mul_comm]
    change L.D3 * ⟪U x c₁ c₂ c₃, x 4 - x 0⟫ = _
    unfold Letters.D3; linear_combination e4
  · change _ = _ / L.D1
    rw [eq_div_iff (show L.D1 ≠ 0 from p5.ne'), mul_comm]
    change L.D1 * ⟪U x c₁ c₂ c₃, x 5 - x 0⟫ = _
    unfold Letters.D1; linear_combination e5
  · change _ = _ / L.D2
    rw [eq_div_iff (show L.D2 ≠ 0 from p6.ne'), mul_comm]
    change L.D2 * ⟪U x c₁ c₂ c₃, x 6 - x 0⟫ = _
    unfold Letters.D2; linear_combination e6

theorem Model.level (M : Model x L) (c₁ c₂ c₃ : ℝ) (i : Fin 7) : ⟪U x c₁ c₂ c₃, x i⟫ = ⟪U x c₁ c₂ c₃, x 0⟫ + L.h c₁ c₂ c₃ i := by
  rw [← M.height, inner_sub_right]; ring

theorem Model.le_iff (M : Model x L) (c₁ c₂ c₃ : ℝ) (i j : Fin 7) : ⟪U x c₁ c₂ c₃, x i⟫ ≤ ⟪U x c₁ c₂ c₃, x j⟫ ↔ L.h c₁ c₂ c₃ i ≤ L.h c₁ c₂ c₃ j := by
  rw [M.level, M.level _ _ _ j, add_le_add_iff_left]

theorem Model.lt_iff (M : Model x L) (c₁ c₂ c₃ : ℝ) (i j : Fin 7) : ⟪U x c₁ c₂ c₃, x i⟫ < ⟪U x c₁ c₂ c₃, x j⟫ ↔ L.h c₁ c₂ c₃ i < L.h c₁ c₂ c₃ j := by
  rw [M.level, M.level _ _ _ j, add_lt_add_iff_left]

/-- **The rows for one numbering.** -/
theorem rows (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) : Rows L := by
  obtain ⟨d, b, H, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := M.tent
  have flip : ∀ c₁ c₂ c₃ i, ⟪x i - x 0, U x c₁ c₂ c₃⟫ = L.h c₁ c₂ c₃ i := fun _ _ _ _ => by rw [real_inner_comm, M.height]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c a0 c0 c1 c2 c3 c4 c5 c6 h
    rw [a1] at c1 c3; rw [a4] at c2 c4; rw [a3] at c3; rw [a6] at c4; rw [a7] at c5 c6; rw [a8] at c5; rw [a9] at c6
    have e : Minimality.HubQuad.vw x 1 2 3 a c = U x a c (-1) := by simp only [Minimality.HubQuad.vw, U]; module
    have k := Minimality.HubQuad.hub_quad H hN (a := a) (c := c) ⟨a0, c0, c1, c2, c3, c4, c5, c6⟩
    rw [e] at k
    simpa only [flip] using k
  · intro α β α0 β0 s t c1 c2 c3 c4 h
    rw [a4] at t c3 c4; rw [a2, a1] at c1; rw [a7, a9] at c2; rw [a5] at c3; rw [a6] at c4
    have e : view x 1 2 3 α β = U x (-α) 1 (-β) := by simp only [view, U]; module
    have k := Minimality.TricappedInterval.quad H hN (α := α) (β := β) ⟨α0, β0, s, t⟩ c1 c2 c3 c4
    rw [e] at k
    simpa only [flip] using k
  · intro t
    rw [a4, a6] at t
    have k := inner_cap_nonneg H M.inj hN t
    have e : x 2 - x 3 = U x 0 1 (-1) := by simp only [U]; module
    rw [e] at k
    simpa only [flip] using k
  have hc := tricappedWithLevelOfCornerLocally x _ _ _ _ _ _ _ _ _ M.solid M.k1 M.k2 M.k3
  have eu : ∀ y z : ℝ, y • (x 2 - x 0) - (x 1 - x 0) + z • (x 3 - x 0) = U x (-1) y z := fun y z => by simp only [U]; module
  · intro y z c0 c1 c2 c3 c4 c5 c6 h g1 g2 g3 g4 g5
    have k := (hc y z c0 c1).1 c2 c3 c4 c5 c6
    simp only [eu, M.le_iff] at k
    exact hN (k g1 g2 g3 g4 g5)

/-! ### The numberings -/

def perm231 : Equiv.Perm (Fin 7) := ⟨![0, 2, 3, 1, 5, 6, 4], ![0, 3, 1, 2, 6, 4, 5], by decide, by decide⟩
def perm132 : Equiv.Perm (Fin 7) := ⟨![0, 1, 3, 2, 6, 5, 4], ![0, 1, 3, 2, 6, 5, 4], by decide, by decide⟩

set_option maxRecDepth 10000 in
theorem Model.rot (M : Model x L) : Model (x ∘ perm231) L.rot := by
  have k1 := M.k1
  have k2 := M.k2
  have k3 := M.k3
  unfold IsCapWithNumbers at k1 k2 k3
  refine ⟨M.inj.comp perm231.injective, Solid.comp M.solid _ (by decide), ?_, ?_, ?_, M.g22, M.g33, M.g11, M.g23, ?_, ?_⟩
  · change x 0 + L.b23 • x 3 + L.b21 • x 1 = L.d2 • x 2 + (1 + L.b23 + L.b21 - L.d2) • x 6
    linear_combination (norm := module) k2
  · change x 0 + L.b32 • x 2 + L.b31 • x 1 = L.d3 • x 3 + (1 + L.b32 + L.b31 - L.d3) • x 4
    linear_combination (norm := module) k3
  · change x 0 + L.b12 • x 2 + L.b13 • x 3 = L.d1 • x 1 + (1 + L.b12 + L.b13 - L.d1) • x 5
    linear_combination (norm := module) k1
  · change L.g12 = ⟪x 2 - x 0, x 1 - x 0⟫
    rw [real_inner_comm]; exact M.g12
  · change L.g13 = ⟪x 3 - x 0, x 1 - x 0⟫
    rw [real_inner_comm]; exact M.g13

set_option maxRecDepth 10000 in
theorem Model.swap (M : Model x L) : Model (x ∘ perm132) L.swap := by
  have k1 := M.k1
  have k2 := M.k2
  have k3 := M.k3
  unfold IsCapWithNumbers at k1 k2 k3
  refine ⟨M.inj.comp perm132.injective, Solid.comp M.solid _ (by decide), ?_, ?_, ?_, M.g11, M.g33, M.g22, M.g13, M.g12, ?_⟩
  · change x 0 + L.b13 • x 3 + L.b12 • x 2 = L.d1 • x 1 + (1 + L.b13 + L.b12 - L.d1) • x 5
    linear_combination (norm := module) k1
  · change x 0 + L.b31 • x 1 + L.b32 • x 2 = L.d3 • x 3 + (1 + L.b31 + L.b32 - L.d3) • x 4
    exact k3
  · change x 0 + L.b21 • x 1 + L.b23 • x 3 = L.d2 • x 2 + (1 + L.b21 + L.b23 - L.d2) • x 6
    exact k2
  · change L.g23 = ⟪x 3 - x 0, x 2 - x 0⟫
    rw [real_inner_comm]; exact M.g23

/-- **All rows.** -/
theorem rows30 (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) : Rows30 L := by
  have r : ∀ {y : Fin 7 → ℝ³} {L : Letters}, Model y L → univ.image y = univ.image x → Rows L := fun M' e => rows M' (e ▸ hN)
  have ic : ∀ (x : Fin 7 → ℝ³) (π : Equiv.Perm (Fin 7)), univ.image (x ∘ π) = univ.image x := fun x π => by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  have e1 : univ.image (x ∘ perm231) = univ.image x := ic _ _
  have e2 : univ.image ((x ∘ perm231) ∘ perm231) = univ.image x := (ic _ _).trans e1
  exact ⟨r M rfl, r M.rot.rot e2, r M.swap (ic _ _), r M.rot.swap ((ic _ _).trans e1),
    r M.rot.rot.swap ((ic _ _).trans e2)⟩

/-! ### The case in the letters -/

/-- What is known about the numbers of the caps in the case `1 ≤ d₁, d₂`, `1 < d₃` with the three comparisons strict. -/
structure Shape (L : Letters) : Prop where
  b120 : 0 < L.b12
  b130 : 0 < L.b13
  b230 : 0 < L.b23
  d1 : 1 ≤ L.d1
  d2 : 1 ≤ L.d2
  d3 : 1 < L.d3
  h12 : L.b12 < L.d1
  h13 : L.b13 < L.d1
  h23 : L.b23 < L.d2
  h21 : L.d2 < L.b21
  h31 : L.d3 < L.b31
  h32 : L.d3 < L.b32
  p12 : L.d1 * L.d2 < L.b12 * L.b21
  p13 : L.d1 * L.d3 < L.b13 * L.b31
  p23 : L.d2 * L.d3 < L.b23 * L.b32
  D1 : 1 < L.D1
  D2 : 1 < L.D2
  D3 : 1 < L.D3
  fold1 : 1 ≤ L.d2 / L.b21 + L.d3 / L.b31

/-- The six inner products are those of three independent vectors. -/
def Gram (L : Letters) : Prop := ∀ a b c : ℝ, ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
  0 < a ^ 2 * L.g11 + b ^ 2 * L.g22 + c ^ 2 * L.g33 + 2 * a * b * L.g12 + 2 * a * c * L.g13 + 2 * b * c * L.g23

theorem Model.gram (M : Model x L) : Gram L := by
  intro a b c h
  obtain ⟨d, β, H, -⟩ := M.tent
  obtain ⟨e, f, g, ⟨e1, e2, e3⟩, ⟨f1, f2, f3⟩, g1, g2, g3⟩ := H.dual
  have ne : U x a b c ≠ 0 := by
    intro h0
    apply h
    have E := congrArg (fun z => ⟪e, z⟫) h0
    have F := congrArg (fun z => ⟪f, z⟫) h0
    have G := congrArg (fun z => ⟪g, z⟫) h0
    simp only [U, inner_add_right, real_inner_smul_right, e1, e2, e3, f1, f2, f3, g1, g2, g3, inner_zero_right] at E F G
    exact ⟨by linarith, by linarith, by linarith⟩
  have p := real_inner_self_pos.2 ne
  have q : ⟪U x a b c, U x a b c⟫ = a * L.h a b c 1 + b * L.h a b c 2 + c * L.h a b c 3 := by
    rw [← M.height, ← M.height, ← M.height]
    conv_lhs => arg 3; rw [U]
    simp only [inner_add_right, real_inner_smul_right]
  rw [q] at p
  change 0 < a * (a * L.g11 + b * L.g12 + c * L.g13) + b * (a * L.g12 + b * L.g22 + c * L.g23) + c * (a * L.g13 + b * L.g23 + c * L.g33) at p
  linear_combination p

/-- In the case, a solid is locally Rupert if its letters contradict the facts that hold for every solid that is not locally Rupert. -/
theorem isLocallyRupert_of_shape (hC : Shape L → Gram L → Rows30 L → False) (M : Model x L) (d1 : 1 ≤ L.d1) (d2 : 1 ≤ L.d2) (d3 : 1 < L.d3) (h12 : L.b12 < L.d1)
    (h13 : L.b13 < L.d1) (h23 : L.b23 < L.d2) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨d, b, H, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := M.tent
  have b12 : 0 < L.b12 := a2 ▸ H.ci.b0
  have b13 : 0 < L.b13 := a3 ▸ H.ci.b1
  have b23 : 0 < L.b23 := a6 ▸ H.cj.b1
  have p12 : L.d1 * L.d2 < L.b12 * L.b21 := by rw [a1, a2, a4, a5]; exact H.ij
  have p13 : L.d1 * L.d3 < L.b13 * L.b31 := by rw [a1, a3, a7, a8]; exact H.ik
  have p23 : L.d2 * L.d3 < L.b23 * L.b32 := by rw [a4, a6, a7, a9]; exact H.jk
  have h21 : L.d2 < L.b21 := by
    have b21 : 0 < L.b21 := a5 ▸ H.cj.b0
    exact lt_of_mul_lt_mul_left (p12.trans_le (mul_le_mul_of_nonneg_right h12.le b21.le)) (by linarith)
  have h31 : L.d3 < L.b31 := by
    have b31 : 0 < L.b31 := a8 ▸ H.ck.b0
    exact lt_of_mul_lt_mul_left (p13.trans_le (mul_le_mul_of_nonneg_right h13.le b31.le)) (by linarith)
  have h32 : L.d3 < L.b32 := by
    have b32 : 0 < L.b32 := a9 ▸ H.ck.b1
    exact lt_of_mul_lt_mul_left (p23.trans_le (mul_le_mul_of_nonneg_right h23.le b32.le)) (by linarith)
  have D2 : 1 < L.D2 := by
    have k := one_lt_D H M.inj hN
    unfold Letters.D2; rw [a4, a5, a6]; exact k
  have D1 : 1 < L.D1 := by
    have k := one_lt_D H.rot M.inj hN
    unfold Letters.D1; rw [a1, a2, a3]; simp only [D] at k; linarith
  have D3 : 1 < L.D3 := by
    have k := one_lt_D H.rot.rot M.inj hN
    unfold Letters.D3; rw [a7, a8, a9]; simp only [D] at k; linarith
  have fold1 : 1 ≤ L.d2 / L.b21 + L.d3 / L.b31 := by
    have k := folds H.rot M.inj hN
    rw [a4, a5, a7, a8]; linarith
  exact hC ⟨b12, b13, b23, d1, d2, d3, h12, h13, h23, h21, h31, h32, p12, p13, p23, D1, D2, D3, fold1⟩
    M.gram (rows30 M hN)

end Minimality.TricappedRows
