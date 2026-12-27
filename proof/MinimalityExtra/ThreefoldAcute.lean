module

public import MinimalityExtra.ThreefoldNear
public import MinimalityExtra.OnlyLocal

/-!
# An acute angle at the apex of `capSolid`

The acute corner theorem for the solid with the apex `c`, the neighbors `c + e₀`, `c + e₁`, `c + e₂` of the apex and the three vertices
`c + x eᵢ + x eⱼ + z eₖ`. The three edges are arbitrary independent vectors: no symmetry is needed.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ThreefoldNear

open Robust ArcCap MinimalityExtra

/-- **An acute angle at the apex makes the solid locally Rupert.** -/
theorem isLocallyRupert_capSolid {c e₀ e₁ e₂ : ℝ³} {x z : ℝ} (hdet : Minimality.det3 e₀ e₁ e₂ ≠ 0) (hz0 : 0 < z) (hzx : z < x)
    (h1 : 1 < 2 * x) (h2 : x < 1) (hac : 0 < ⟪e₀, e₂⟫ ∨ 0 < ⟪e₁, e₂⟫) :
    IsLocallyRupert (Finset.univ.image fun i => c + capSolid x z e₀ e₁ e₂ i) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = c + e₀ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = c + e₁ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = c + e₂ := ⟨_, rfl⟩
  have ep : p - c = e₀ := by rw [hp]; abel
  have er : r - c = e₁ := by rw [hr]; abel
  have ed : d - c = e₂ := by rw [hd]; abel
  obtain ⟨q, hq⟩ : ∃ q, q = c + (x • e₀ + x • e₁ + z • e₂) := ⟨_, rfl⟩
  -- a weight for `q`
  obtain ⟨l, hl0, hlz⟩ : ∃ l, max 0 ((x + z - 1) / (2 * x - 1)) < l ∧ l < z / x := by
    refine exists_between (max_lt (div_pos hz0 hx0) ?_)
    rw [div_lt_div_iff₀ (by linarith) hx0]
    linarith only [mul_pos (sub_pos.mpr hzx) (sub_pos.mpr h2)]
  have hl1 : 0 < l := (le_max_left _ _).trans_lt hl0
  have hl2 : x + z - 1 < l * (2 * x - 1) :=
    (div_lt_iff₀ (by linarith)).mp ((le_max_right _ _).trans_lt hl0)
  have hl3 : l * x < z := (lt_div_iff₀ hx0).mp hlz
  have hin : ∀ y₁ y₂ : ℝ, l * x < y₁ → l * x < y₂ → y₁ + y₂ - 1 < l * (2 * x - 1) →
      ∃ t : ℝ, c + (y₁ • e₀ + y₂ • e₁ + x • e₂) + t • (d - c) ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r}) := by
    intro y₁ y₂ g1 g2 g3
    refine ⟨l * z - x, ?_⟩
    convert mem_intrinsicInterior_four (c := c) (p := p) (q := q) (r := r)
      (l₀ := 1 - (y₁ - l * x) - l - (y₂ - l * x)) (l₁ := y₁ - l * x) (l₂ := l) (l₃ := y₂ - l * x)
      (by linarith) (by linarith) hl1 (by linarith) (by ring) using 1
    rw [hq, ed, hp, hr]; module
  have hmem : ∀ i, c + capSolid x z e₀ e₁ e₂ i ∈ Finset.univ.image fun i => c + capSolid x z e₀ e₁ e₂ i := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hc : c + capSolid x z e₀ e₁ e₂ 0 = c := add_zero c
  refine acuteCornerIsLocallyRupert _ c d p q r (by have := hmem 0; rwa [hc] at this) (hp ▸ hmem 1) (hq ▸ hmem 6) (hr ▸ hmem 2)
    ?_ ?_ ?_ (by rwa [ep, er, ed])
  · refine Minimality.affineIndependent_of_det3 ?_
    rwa [ep, er, ed]
  · refine ⟨c + (1 / (2 * x)) • (q - c), ⟨1 - 1 / (2 * x), 1 / (2 * x), ?_, by positivity, by ring,
      by module⟩, z / (2 * x), by positivity, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩⟩
    · rw [sub_pos, div_lt_one (by linarith)]; exact h1
    · have hxx : 1 / (2 * x) * x = 1 / 2 := by field_simp
      have hzz : z / (2 * x) = 1 / (2 * x) * z := by ring
      rw [hq, hzz, ed, hp, hr]
      linear_combination (norm := module) (-hxx) • e₀ + (-hxx) • e₁
  · intro v hv n1 n2 n3 n4
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    fin_cases i
    · exact absurd hc n1
    · exact absurd hp.symm n2
    · exact absurd hr.symm n4
    · refine Or.inr (Or.inl ⟨1, one_pos, Or.inl (Or.inl ?_)⟩)
      change c + e₂ - (1 : ℝ) • (d - c) = c
      rw [ed]; module
    · exact Or.inl (hin z x hl3 (hl3.trans hzx) (by linarith))
    · exact Or.inl (hin x z (hl3.trans hzx) hl3 (by linarith))
    · exact absurd hq.symm n3

theorem sq_det3 (a b c : ℝ³) : Minimality.det3 a b c ^ 2 = ⟪a, a⟫ * ⟪b, b⟫ * ⟪c, c⟫ + 2 * ⟪a, b⟫ * ⟪b, c⟫ * ⟪a, c⟫
    - ⟪a, a⟫ * ⟪b, c⟫ ^ 2 - ⟪b, b⟫ * ⟪a, c⟫ ^ 2 - ⟪c, c⟫ * ⟪a, b⟫ ^ 2 := by
  simp only [Minimality.det3_expand, inner3]; ring

/-- The same for the solids `a + s • cap x z p`. The unit vectors `p` have the product `g` with `0 < g < 1`. -/
theorem isLocallyRupert_cap {a : ℝ³} {s x z g : ℝ} {p : Fin 3 → ℝ³} (hs : 0 < s) (hp : Sym g p) (hg : 0 < g) (hg1 : g < 1) (hz0 : 0 < z)
    (hzx : z < x) (h1 : 1 < 2 * x) (h2 : x < 1) : IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  have e : (fun i => a + s • cap x z p i) = fun i => a + capSolid x z (s • p 0) (s • p 1) (s • p 2) i := by
    funext i
    congr 1
    fin_cases i <;> simp [cap, capSolid, smul_add, smul_smul, mul_comm]
  have E := hp.edges
  have i02 : 0 < ⟪s • p 0, s • p 2⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, E.h02]; positivity
  rw [e]
  refine isLocallyRupert_capSolid ?_ hz0 hzx h1 h2 (Or.inl i02)
  intro h0
  have h3 := sq_det3 (s • p 0) (s • p 1) (s • p 2)
  simp only [real_inner_smul_left, real_inner_smul_right, E.h0, E.h1, E.h2, E.h01, E.h02, E.h12, h0] at h3
  have h4 : 0 < s ^ 6 * ((1 - g) ^ 2 * (1 + 2 * g)) := by
    have := sub_pos.2 hg1
    positivity
  linarith only [h3, h4]

end ThreefoldNear
