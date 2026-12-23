module

public import Minimality.TailBandTies
public import Minimality.EdgeTiltBD

@[expose] public section

namespace Minimality.TailBandTriple

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.MidQuad Minimality.MidQuad2 Minimality.T24 Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.TailSplit Minimality.T24.Corner Minimality.TailLam2Split Minimality.TailBandTies Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.Frame Minimality.T24.SAT

/-- Decidable bounded form of `DepthSepZ` on a 4-cycle of naturals. -/
def DSd (v : ZMod 4 → ℕ) (a c : ZMod 4) : Prop :=
  ((∀ s ∈ Finset.range 4, 0 < s → s ≤ (a - c).val → v c < v (c + s)) ∧
      ∀ s ∈ Finset.range 4, (a - c).val < s → v (c + s) < v c) ∨
    ((∀ s ∈ Finset.range 4, 0 < s → s ≤ (a - c).val → v (c + s) < v c) ∧
      ∀ s ∈ Finset.range 4, (a - c).val < s → v c < v (c + s))

instance (v : ZMod 4 → ℕ) (a c : ZMod 4) : Decidable (DSd v a c) := by unfold DSd; infer_instance

def q36 (σ : Equiv.Perm (Fin 5)) : ZMod 4 → ℕ := fun i =>
  (![σ 0, σ 1, σ 4, σ 3] : Fin 4 → Fin 5) i |>.val

def LP3 : List (ZMod 4 × ZMod 4) := [(0,2),(1,0),(2,1),(3,1)]

/-! ### Lex order of tilted depths -/

def idx5 : Fin 5 → Fin 7 := ![0, 2, 3, 4, 6]

noncomputable def zz (x : Fin 7 → ℝ³) (i : Fin 5) : ℝ := ⟪x (idx5 i), x 6 - x 3⟫
noncomputable def ff (x : Fin 7 → ℝ³) (l : ℝ) (i : Fin 5) : ℝ :=
  ⟪x (idx5 i), l • (x 4 - x 3) + (x 2 - x 3)⟫

theorem ev_lex (p1 p2 q1 q2 : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (p1 + ε * q1 < p2 + ε * q2 ↔ p1 < p2 ∨ (p1 = p2 ∧ q1 < q2)) := by
  rcases lt_trichotomy p1 p2 with h | h | h
  · have := ev_lin_neg (h := p1 - p2) (m := q1 - q2) (Or.inl (by linarith))
    filter_upwards [this] with ε hε
    exact ⟨fun _ => Or.inl h, fun _ => by nlinarith⟩
  · subst h
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    constructor
    · intro hh
      right; refine ⟨rfl, ?_⟩
      by_contra hn; push Not at hn
      nlinarith [mul_le_mul_of_nonneg_left hn hε'.le]
    · rintro (hh | ⟨_, hh⟩)
      · exact absurd hh (lt_irrefl _)
      · nlinarith [mul_pos hε' (sub_pos.2 hh)]
  · have := ev_lin_pos (h := p1 - p2) (m := q1 - q2) (Or.inl (by linarith))
    filter_upwards [this] with ε hε
    exact ⟨fun hh => absurd hh (not_lt.2 (by nlinarith)), fun hh => by
      rcases hh with hh | ⟨hh, _⟩ <;> linarith⟩

noncomputable def lexA (x : Fin 7 → ℝ³) (l : ℝ) (i j : Fin 5) : Prop :=
  zz x i < zz x j ∨ (zz x i = zz x j ∧ ff x l i < ff x l j)
noncomputable def lexB (x : Fin 7 → ℝ³) (l : ℝ) (i j : Fin 5) : Prop :=
  zz x i < zz x j ∨ (zz x i = zz x j ∧
    (l + 1) * zz x i - ff x l i < (l + 1) * zz x j - ff x l j)

/-! ### Choice of the tilt parameter `l` -/

/-! ### Closers at a concrete tilt -/

/-! ### Assembly (S526) -/

end Minimality.TailBandTriple
