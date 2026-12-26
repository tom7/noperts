module

public import CompactSeptopert.Main
public import CompactSeptopert.Septopert

@[expose] public section

/-!
# The neighbourhoods of the special views of the Septopert

The tree of boxes does not treat the poses near the identity for the views in five regions. Here are these product neighbourhoods, with quaternion `(1, w)` and view
`(1, p, q)`, and the statement `LocalOK k` that the local charts have to prove. All constants are in the two tables `viewRows` and `rotRows`.
-/

namespace CompactSeptopert

attribute [local instance] septopert

open scoped Matrix

/-- A row `(A, B, C)` stands for `0 ≤ A + B p + C q`. -/
def viewRows : Fin 5 → List (ℤ × ℤ × ℤ) := ![
  -- (M) `|p| ≤ 1/4`, `|q + 1| ≤ 1/4`
  [(1, 4, 0), (1, -4, 0), (5, 0, 4), (-3, 0, -4)],
  -- (A) with `α = (1 + p + q)/3`: `|(1 - p)/2| ≤ α/16`, `|(1 + p - 2 q)/6| ≤ α/16`
  [(-23, 25, 1), (25, -23, 1), (-7, -7, 17), (9, 9, -15)],
  -- (arc and U) `|p| ≤ 1/8`, `-3/8 ≤ q ≤ 1/8`
  [(1, 8, 0), (1, -8, 0), (3, 0, 8), (1, 0, -8)],
  -- (P) with `α = (2 + p)/5`: `-1/32 ≤ (-1 + 2 p + 5 q)/(30 α) ≤ 1/8`, `|(1 - 2 p + q)/(6 α)| ≤ 1/16`
  [(-10, 35, 80), (10, -5, -20), (-34, 83, -40), (46, -77, 40)],
  -- (G) `|p - 4/11| ≤ 1/16`, `|q + 3/11| ≤ 1/16`
  [(75, -176, 0), (-53, 176, 0), (59, 0, 176), (-37, 0, -176)]]

/-- A row `(A₀, A₁, A₂, B)` stands for `|A₀ w₀ + A₁ w₁ + A₂ w₂| ≤ B`. -/
def rotRows : Fin 5 → List (ℤ × ℤ × ℤ × ℤ) := ![
  -- (M) `|w₁|`, `|w₀ + w₂|/2`, `|w₀ - w₂|/2 ≤ 1/8`
  [(0, 8, 0, 1), (4, 0, 4, 1), (4, 0, -4, 1)],
  -- (A) `|w₀ - w₁|/2`, `|w₀ + w₁ - 2 w₂|/6`, `|w₀ + w₁ + w₂|/3 ≤ 1/16`
  [(8, -8, 0, 1), (8, 8, -16, 3), (16, 16, 16, 3)],
  -- (arc and U) `|w| ≤ 1/16`
  [(16, 0, 0, 1), (0, 16, 0, 1), (0, 0, 16, 1)],
  -- (P) `|w| ≤ 1/16`
  [(16, 0, 0, 1), (0, 16, 0, 1), (0, 0, 16, 1)],
  -- (G) `|w| ≤ 1/32`
  [(32, 0, 0, 1), (0, 32, 0, 1), (0, 0, 32, 1)]]

def region (k : Fin 5) : Region := ⟨viewRows k, rotRows k⟩

/-- The list of the neighbourhoods, for the checker. -/
def regions : List Region := [region 0, region 1, region 2, region 3, region 4]

/-- The pose with view `(1, p, q)` and quaternion `(1, w)` is in the neighbourhood `k`. -/
def Nbhd (k : Fin 5) (p q : ℝ) (w : Fin 3 → ℝ) : Prop := InRegion (region k) p q w

/-- What the local charts have to prove. -/
def LocalOK (k : Fin 5) : Prop := RegionOK (region k)

/-- The test of the root box in chart `c`. -/
def check (c fuel D : ℕ) : Bool := checkAt regions c fuel D

theorem regions_small : ∀ k, (region k).Small := by unfold Region.Small; decide

/-- The theorem from four computations and the five local statements. -/
theorem isNopert_of_checks (hloc : ∀ k, LocalOK k) (h : ∀ c < 4, ∃ fuel D, check c fuel D = true) : IsNopert verts :=
  isNopert_of_regions regions (fun R hR => by
    obtain ⟨k, rfl⟩ : ∃ k, R = region k := by
      simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with h | h | h | h | h <;> exact ⟨_, h⟩
    exact ⟨regions_small k, hloc k⟩) h

/-! ### The same in the usual form -/

section
variable {p q : ℝ} {w : Fin 3 → ℝ}

/-- (M) -/
theorem nbhd_M : Nbhd 0 p q w ↔ (|p| ≤ 1 / 4 ∧ |q + 1| ≤ 1 / 4) ∧ |w 1| ≤ 1 / 8 ∧ |(w 0 + w 2) / 2| ≤ 1 / 8 ∧ |(w 0 - w 2) / 2| ≤ 1 / 8 := by
  simp only [Nbhd, InRegion, region, viewRows, rotRows, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, abs_le]
  push_cast
  constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> linarith

/-- (A); here `(1 + p + q) / 3` is `α`. -/
theorem nbhd_A : Nbhd 1 p q w ↔ (|(1 - p) / 2| ≤ (1 + p + q) / 3 / 16 ∧ |(1 + p - 2 * q) / 6| ≤ (1 + p + q) / 3 / 16) ∧
      |(w 0 - w 1) / 2| ≤ 1 / 16 ∧ |(w 0 + w 1 - 2 * w 2) / 6| ≤ 1 / 16 ∧ |(w 0 + w 1 + w 2) / 3| ≤ 1 / 16 := by
  simp only [Nbhd, InRegion, region, viewRows, rotRows, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, abs_le]
  push_cast
  constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> linarith

/-- (arc and U) -/
theorem nbhd_U : Nbhd 2 p q w ↔ (|p| ≤ 1 / 8 ∧ -3 / 8 ≤ q ∧ q ≤ 1 / 8) ∧ |w 0| ≤ 1 / 16 ∧ |w 1| ≤ 1 / 16 ∧ |w 2| ≤ 1 / 16 := by
  simp only [Nbhd, InRegion, region, viewRows, rotRows, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, abs_le]
  push_cast
  constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> linarith

/-- (P); here `(2 + p) / 5` is `α`. -/
theorem nbhd_P : Nbhd 3 p q w ↔ ((-1 / 32 * (30 * ((2 + p) / 5)) ≤ -1 + 2 * p + 5 * q ∧ -1 + 2 * p + 5 * q ≤ 1 / 8 * (30 * ((2 + p) / 5))) ∧
      |1 - 2 * p + q| ≤ 1 / 16 * (6 * ((2 + p) / 5))) ∧ |w 0| ≤ 1 / 16 ∧ |w 1| ≤ 1 / 16 ∧ |w 2| ≤ 1 / 16 := by
  simp only [Nbhd, InRegion, region, viewRows, rotRows, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, abs_le]
  push_cast
  constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> linarith

/-- (G) -/
theorem nbhd_G : Nbhd 4 p q w ↔ (|p - 4 / 11| ≤ 1 / 16 ∧ |q + 3 / 11| ≤ 1 / 16) ∧ |w 0| ≤ 1 / 32 ∧ |w 1| ≤ 1 / 32 ∧ |w 2| ≤ 1 / 32 := by
  simp only [Nbhd, InRegion, region, viewRows, rotRows, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, abs_le]
  push_cast
  constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> linarith

end

end CompactSeptopert

end
