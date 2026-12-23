module
public import MathlibSubset
public import Minimality.Type24Corner
public import Minimality.Prism
public import Minimality.SlideDS
public import Minimality.RimHDN
public import Minimality.Type24DS
public import Minimality.RimCellConv
public import Minimality.Type24Circle

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true
open scoped RealInnerProductSpace
open Filter Topology

namespace Minimality

namespace LeafB24

/-! ### Persistence along the tilt `u + ε e` -/

private theorem inner_tilt (a u e : ℝ³) (ε : ℝ) : ⟪a, u + ε • e⟫ = ⟪a, u⟫ + ε * ⟪a, e⟫ := by
  rw [inner_add_right, real_inner_smul_right]

theorem ev_inner_lt {a b u : ℝ³} (e : ℝ³)
    (h : ⟪a, u⟫ < ⟪b, u⟫ ∨ (⟪a, u⟫ = ⟪b, u⟫ ∧ ⟪a, e⟫ < ⟪b, e⟫)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪a, u + ε • e⟫ < ⟪b, u + ε • e⟫ := by
  have := eventually_pos_affine (A := ⟪b, u⟫ - ⟪a, u⟫) (B := ⟪b, e⟫ - ⟪a, e⟫) (by
    rcases h with h | ⟨h1, h2⟩
    · left; linarith
    · right; constructor <;> linarith)
  filter_upwards [this] with ε hε
  rw [inner_tilt, inner_tilt]; simp only [mul_sub] at hε; linarith

theorem ev_imp {p : Prop} {q : ℝ → Prop} {l : Filter ℝ} (h : p → ∀ᶠ ε in l, q ε) :
    ∀ᶠ ε in l, p → q ε := by
  by_cases hp : p
  · exact (h hp).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => absurd h hp

end LeafB24
end Minimality
