module

public import MinimalityExtra.SidePlanes

@[expose] public section

/-!
# The planes around the triangle at a cap

A plane through a side of the triangle and through the cap is turned a little about the side (`exists_turned`). Then
`capSidePlanesMeetHasTriangularShadow` applies.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra

namespace Minimality.PlanesAtCap

theorem AreSidePlanes.rotate {V : Finset ℝ³} {x y z : ℝ³} {f g h : ℝ³ →ᵃ[ℝ] ℝ} (H : AreSidePlanes V x y z f g h) : AreSidePlanes V y z x g h f := by
  obtain ⟨hx, hy, hz, hV, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := H
  exact ⟨hy, hz, hx, fun v hv => ⟨(hV v hv).2.1, (hV v hv).2.2, (hV v hv).1⟩, ⟨b2, b3, b1⟩, ⟨c2, c3, c1⟩, a2, a3, a1⟩

/-- The plane at the side `yz` can be turned so that `a` is strictly inside. -/
theorem exists_turned {V : Finset ℝ³} {a x y z w : ℝ³} {f g h k : ℝ³ →ᵃ[ℝ] ℝ} (H : AreSidePlanes V x y z f g h) (ha : a ∈ V)
    (kx : k x = 0) (ky : k y = 0) (kz : k z = 0) (hV : ∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → v ≠ a → k v < 0) (ka : 0 < k a)
    (hf : f a < 0 ∨ ∀ v ∈ V, k v < 0 → f v < 0) (fw : f w = 0) (gw : g w = 0) (hw : h w = 0) (kw : k w < 0) :
    ∃ (f' : ℝ³ →ᵃ[ℝ] ℝ) (w' : ℝ³), AreSidePlanes V x y z f' g h ∧ f' a < 0 ∧ f' w' = 0 ∧ g w' = 0 ∧ h w' = 0 ∧ k w' < 0 := by
  rcases hf with hf | hf
  · exact ⟨f, w, H, hf, fw, gw, hw, kw⟩
  obtain ⟨hx, hy, hz, hS, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := H
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ V, k v < 0 → f v - ε * k v < 0 := by
    refine (Finset.eventually_all V).2 fun v hv => ?_
    by_cases hk : k v < 0
    · have hc : Tendsto (fun ε : ℝ => f v - ε * k v) (𝓝[>] 0) (𝓝 (f v - 0 * k v)) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      filter_upwards [hc.eventually_lt_const (by simpa using hf v hv hk)] with ε h1 _ using h1
    · exact Eventually.of_forall fun _ h1 => absurd h1 hk
  obtain ⟨ε, hε, ε0⟩ := (ev.and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have e : ∀ v, (f - ε • k) v = f v - ε * k v := fun v => by simp
  have hW : 0 < -(ε * k w) := by nlinarith only [kw, ε0]
  have hD : 0 < -f x + -(ε * k w) := by linarith
  set t := -f x / (-f x + -(ε * k w)) with ht
  have t0 : 0 < t := div_pos (by linarith) hD
  have line : ∀ φ : ℝ³ →ᵃ[ℝ] ℝ, φ (x + t • (w - x)) = φ x + t * (φ w - φ x) := fun φ => by
    rw [SidePlanes.apply_add_smul, SidePlanes.lin_sub]
  refine ⟨f - ε • k, x + t • (w - x), ⟨hx, hy, hz, fun v hv => ⟨?_, (hS v hv).2⟩, ?_, ⟨b1, b2, b3⟩, c1, c2, c3⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]
    by_cases vx : v = x
    · subst vx; rw [kx]; linarith
    by_cases vy : v = y
    · subst vy; rw [ky, a2]; simp
    by_cases vz : v = z
    · subst vz; rw [kz, a3]; simp
    by_cases va : v = a
    · subst va; linarith only [(hS v hv).1, mul_pos ε0 ka]
    · exact (hε v hv (hV v hv vx vy vz va)).le
  · simp only [e, kx, ky, kz, a2, a3, mul_zero, sub_zero, and_true]; exact a1
  · rw [e]; linarith only [(hS a ha).1, mul_pos ε0 ka]
  · rw [line, e, e, kx, fw, ht]; field_simp; ring
  · rw [line, b1, gw]; simp
  · rw [line, c1, hw]; simp
  · rw [line, kx]; nlinarith only [kw, t0]

/-- Proof of `PlanesAtCapMeetHasTriangularShadow`. -/
theorem _root_.MinimalityExtra.planesAtCapMeetHasTriangularShadow : PlanesAtCapMeetHasTriangularShadow := by
  intro V a x y z w f g h k H ha kx ky kz hV ka hf hg hh fw gw hw kw
  obtain ⟨f', w₁, H₁, fa, fw, gw, hw, kw⟩ := exists_turned H ha kx ky kz hV ka hf fw gw hw kw
  obtain ⟨g', w₂, H₂, ga, gw, hw, fw, kw⟩ := exists_turned (AreSidePlanes.rotate H₁) ha ky kz kx
    (fun v hv h1 h2 h3 => hV v hv h3 h1 h2) ka hg gw hw fw kw
  obtain ⟨h', w₃, H₃, ha', hw, fw, gw, kw⟩ := exists_turned (AreSidePlanes.rotate H₂) ha kz kx ky
    (fun v hv h1 h2 h3 => hV v hv h2 h3 h1) ka hh hw fw gw kw
  exact capSidePlanesMeetHasTriangularShadow V a x y z w₃ f' g' h' k (AreSidePlanes.rotate H₃) kx ky kz hV ka fa ga ha' fw gw hw kw

/-- A solid with such planes is locally Rupert. -/
theorem isLocallyRupert_of_planesAtCap {V : Finset ℝ³} {a x y z w : ℝ³} {f g h k : ℝ³ →ᵃ[ℝ] ℝ} (H : AreSidePlanes V x y z f g h) (ha : a ∈ V)
    (kx : k x = 0) (ky : k y = 0) (kz : k z = 0) (hV : ∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → v ≠ a → k v < 0) (ka : 0 < k a)
    (hf : f a < 0 ∨ ∀ v ∈ V, k v < 0 → f v < 0) (hg : g a < 0 ∨ ∀ v ∈ V, k v < 0 → g v < 0) (hh : h a < 0 ∨ ∀ v ∈ V, k v < 0 → h v < 0)
    (fw : f w = 0) (gw : g w = 0) (hw : h w = 0) (kw : k w < 0) : IsLocallyRupert V :=
  triangularShadowIsLocallyRupert V (planesAtCapMeetHasTriangularShadow V a x y z w f g h k H ha kx ky kz hV ka hf hg hh fw gw hw kw)

end Minimality.PlanesAtCap
