module

public import Minimality.Generic.MotionCert
public import Minimality.LexCell

@[expose] public section

/-!
# Three-level tilted-view motion certificate

Like `MotionCert`, for the view `u₀ + ε d₁ + ε² d₂`.  A determinant row is decided at its first
nonzero level (`LexPos3` of the three `ε`-coefficients), which must be positive.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Filter Minimality.LexCell

/-- Determinant sign at the 3-level view `u₀ + ε d₁ + ε² d₂`, decided lexicographically. -/
def TiltSign3 (a b u₀ d₁ d₂ : ℝ³) : Prop :=
  LexPos3 (det3 a b u₀) (det3 a b d₁) (det3 a b d₂)

theorem det3_add_smul_smul (a b u d₁ d₂ : ℝ³) (ε : ℝ) :
    det3 a b (u + ε • d₁ + ε ^ 2 • d₂) =
      det3 a b u + ε * det3 a b d₁ + ε ^ 2 * det3 a b d₂ := by
  simp only [det3, inner_add_right, real_inner_smul_right]

theorem TiltSign3.eventually {a b u₀ d₁ d₂ : ℝ³} (h : TiltSign3 a b u₀ d₁ d₂) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 a b (u₀ + ε • d₁ + ε ^ 2 • d₂) := by
  simp only [det3_add_smul_smul]; exact ev_lexPos3 h

theorem TiltSign.toTiltSign3 {a b u₀ d : ℝ³} (h : TiltSign a b u₀ d) :
    TiltSign3 a b u₀ d 0 := by
  unfold TiltSign at h; unfold TiltSign3 LexPos3
  simp only [det3, inner_zero_right] at *
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Or.inl h2⟩

/-- Local certificate at `x` for the 3-level view, with ε-independent velocity `ω × x + τ`. -/
def MotionCert3 (V : Finset ℝ³) (u₀ d₁ d₂ ω τ x : ℝ³) : Prop :=
  (∃ y₀ ∈ V, ∃ y₁ ∈ V, TiltSign3 (y₁ - x) (y₀ - x) u₀ d₁ d₂ ∧
      TiltSign3 (y₁ - x) (cross ω x + τ) u₀ d₁ d₂ ∧
      TiltSign3 (x - y₀) (cross ω x + τ) u₀ d₁ d₂) ∨
  (∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, TiltSign3 (b - a) (c - a) u₀ d₁ d₂ ∧
      TiltSign3 (b - a) (x - a) u₀ d₁ d₂ ∧ TiltSign3 (c - b) (x - b) u₀ d₁ d₂ ∧
      TiltSign3 (a - c) (x - c) u₀ d₁ d₂)

theorem MotionCert3.eventually {V : Finset ℝ³} {u₀ d₁ d₂ ω τ x : ℝ³}
    (h : MotionCert3 V u₀ d₁ d₂ ω τ x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), TiltCert V (u₀ + ε • d₁ + ε ^ 2 • d₂) ω τ x := by
  rcases h with ⟨y₀, hy₀, y₁, hy₁, h0, h1, h2⟩ | ⟨a, ha, b, hb, c, hc, h0, h1, h2, h3⟩
  · filter_upwards [h0.eventually, h1.eventually, h2.eventually] with ε e0 e1 e2
    exact Or.inl ⟨y₀, hy₀, y₁, hy₁, e0, e1, e2⟩
  · filter_upwards [h0.eventually, h1.eventually, h2.eventually, h3.eventually] with ε e0 e1 e2 e3
    exact Or.inr ⟨a, ha, b, hb, c, hc, e0, e1, e2, e3⟩

theorem MotionCert.toMotionCert3 {V : Finset ℝ³} {u₀ d ω τ x : ℝ³}
    (h : MotionCert V u₀ d ω τ x) : MotionCert3 V u₀ d 0 ω τ x := by
  rcases h with ⟨y₀, hy₀, y₁, hy₁, h0, h1, h2⟩ | ⟨a, ha, b, hb, c, hc, h0, h1, h2, h3⟩
  · exact Or.inl ⟨y₀, hy₀, y₁, hy₁, h0.toTiltSign3, h1.toTiltSign3, h2.toTiltSign3⟩
  · exact Or.inr ⟨a, ha, b, hb, c, hc, h0.toTiltSign3, h1.toTiltSign3, h2.toTiltSign3,
      h3.toTiltSign3⟩

/-- **Statement A(M), three levels.** -/
theorem isRupert_of_motionCert3 (V : Finset ℝ³) (u₀ d₁ d₂ ω τ : ℝ³) (hu : u₀ ≠ 0)
    (h : ∀ x ∈ V, MotionCert3 V u₀ d₁ d₂ ω τ x) : IsRupert V := by
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u₀ + ε • d₁ + ε ^ 2 • d₂ ≠ 0 := by
    have hc : Continuous fun ε : ℝ => u₀ + ε • d₁ + ε ^ 2 • d₂ := by fun_prop
    exact (hc.continuousAt.eventually_ne (by simpa using hu)).filter_mono nhdsWithin_le_nhds
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V, TiltCert V (u₀ + ε • d₁ + ε ^ 2 • d₂) ω τ x :=
    (eventually_all_finset V).2 fun x hx => (h x hx).eventually
  obtain ⟨ε, h1, h2⟩ := (hall.and hne).exists
  exact isRupert_of_tiltCert V _ h2 ω τ h1

/-- Satisfiability: a `TiltSign3` row that is decided at the second level. -/
example : TiltSign3 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) 0
    (EuclideanSpace.single 2 1) 0 := by
  unfold TiltSign3 LexPos3 det3
  right
  simp [cross, EuclideanSpace.inner_single_right]

end Minimality
