module

public import MathlibSubset
public import Minimality.ThinBox

/-! # Needle box lemma (nopert229 notes/OB1-NEEDLE-BOX.md section 1, parts (A) and (B))

(A) `boxApplies_of_needlePose`: the inner box in the frame `e`, `n = (d - λ a)/√(1+λ²)` and four
positive-combination corners give `BoxApplies` (direct instance).

(B) `boxApplies_of_needleGap`: all points within `R` of the axis line `p + ℝ a`, two hull points
`Pu, Pl` at one axial level `t` with gap `h = ⟪d', Pu - Pl⟫` and a hull point `F` at axial distance
`ρ` from that level: `W/√(1+λ²) < h - 4R²/ρ` gives `BoxApplies`.  The sharp form is
`boxApplies_of_needleGap_core` (exact extents `μ`, `w`, `E` instead of `2R`, `2R`, `W/√(1+λ²)`). -/

@[expose] public section

namespace Minimality

open scoped RealInnerProductSpace
open Finset

/-! ## Helpers -/

private theorem hullComb_nonempty {V : Finset ℝ³} {P : ℝ³} (hP : HullComb V P) : V.Nonempty := by
  obtain ⟨ν, -, hs, -⟩ := hP
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  simp [h] at hs

/-! ## The slice-gap estimate (pure reals) -/

/-- The vertical slices of the triangle `(0,yu), (0,yl), (1,yF)` at abscissae `σ, σ' ∈ [0,σ₂]`
overlap in length at least `h - σ₂ E`, `h = yu - yl`, when all three heights lie in `[m, m+E]`. -/
private theorem needle_slice_gap (yu yl yF m E σ σ' σ₂ : ℝ) (hσ : 0 ≤ σ) (hσ2 : σ ≤ σ₂)
    (hσ' : 0 ≤ σ') (hσ'2 : σ' ≤ σ₂)
    (hu : m ≤ yu ∧ yu ≤ m + E) (hl : m ≤ yl ∧ yl ≤ m + E) (hF : m ≤ yF ∧ yF ≤ m + E)
    (hh : yl ≤ yu) :
    (yu - yl) - σ₂ * E ≤ (yu + σ * (yF - yu)) - (yl + σ' * (yF - yl)) := by
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hl1, hl2⟩ := hl
  obtain ⟨hF1, hF2⟩ := hF
  have hσ₂ : 0 ≤ σ₂ := hσ.trans hσ2
  rcases le_total yu yF with h1 | h1
  · -- yF above the top: only the lower line moves against us
    linarith only [mul_nonneg hσ (sub_nonneg.2 h1),
      mul_nonneg (sub_nonneg.2 hσ'2)
      (show 0 ≤ yF - yl by linarith),
      mul_nonneg hσ₂ (show 0 ≤ m + E - yF + (yl - m) by linarith), hσ, h1, hσ'2, hh, hσ₂, hl1,
      hF2]
  · rcases le_total yF yl with h2 | h2
    · linarith only [mul_nonneg hσ' (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hσ2)
        (show 0 ≤ yu - yF by linarith), mul_nonneg hσ₂ (show 0 ≤ m + E - yu + (yF - m) by linarith), hσ', h2, hσ2, h1, hσ₂, hu2, hF1]
    · linarith only [mul_nonneg (sub_nonneg.2 hσ2) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hσ'2) (sub_nonneg.2 h2), mul_nonneg hσ₂ (show 0 ≤ m + E - yu + (yl - m) by linarith), hσ2, h1, hσ'2, h2, hσ₂, hu2, hl1]

/-- The rectangle choice: a margin `δ > 0` and a bottom `c₁` such that the four corners
`(δ + s(μ+δ), c₁ + τ(w+δ))` lie strictly inside the triangle `(0,yu), (0,yl), (ρ,yF)`. -/
private theorem needle_rect (yu yl yF m E μ w ρ : ℝ) (hρ : 0 < ρ) (hμ : 0 ≤ μ) (hw : 0 ≤ w)
    (hu : m ≤ yu ∧ yu ≤ m + E) (hl : m ≤ yl ∧ yl ≤ m + E) (hF : m ≤ yF ∧ yF ≤ m + E)
    (hgap : w * ρ + μ * E < (yu - yl) * ρ) :
    ∃ δ c₁ : ℝ, 0 < δ ∧ ∀ s τ : ℝ, (s = 0 ∨ s = 1) → (τ = 0 ∨ τ = 1) →
      yl + (δ + s * (μ + δ)) / ρ * (yF - yl) < c₁ + τ * (w + δ) ∧
      c₁ + τ * (w + δ) < yu + (δ + s * (μ + δ)) / ρ * (yF - yu) := by
  have hE : 0 ≤ E := by linarith [hu.1, hu.2]
  have hEρ : 0 < E + ρ := by linarith
  have hh : yl ≤ yu := by
    by_contra hc
    push Not at hc
    nlinarith only [mul_nonneg hw hρ.le, mul_nonneg hμ hE, hgap, hw, hρ, hμ, hE, hc]
  set g := (yu - yl - w) * ρ - μ * E with hg
  have hg0 : 0 < g := by rw [hg]; nlinarith
  obtain ⟨δ, hδ0, hδg⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ * (E + ρ) = g :=
    ⟨g / (4 * (E + ρ)), by positivity, by field_simp⟩
  set σa := (δ + 0 * (μ + δ)) / ρ with hσa
  set σb := (δ + 1 * (μ + δ)) / ρ with hσb
  have hσa0 : 0 ≤ σa := by rw [hσa]; positivity
  have hσab : σa ≤ σb := by
    rw [hσa, hσb]; exact div_le_div_of_nonneg_right (by linarith) hρ.le
  have hσbρ : σb * ρ = 2 * δ + μ := by rw [hσb]; field_simp; ring
  have hkey : w + 2 * δ < (yu - yl) - σb * E := by
    have e1 : ((yu - yl) - σb * E - (w + 2 * δ)) * ρ = 2 * δ * (E + ρ) := by
      linear_combination (-E) * hσbρ - hδg + hg
    have e2 : 0 < ((yu - yl) - σb * E - (w + 2 * δ)) * ρ := by rw [e1]; positivity
    by_contra hc
    push Not at hc
    nlinarith only [e2, hρ, hc]
  set ℓa := yl + σa * (yF - yl)
  set ℓb := yl + σb * (yF - yl)
  refine ⟨δ, max ℓa ℓb + δ, hδ0, ?_⟩
  -- the overlap bound for every pair of slices
  have K : ∀ σ σ', 0 ≤ σ → σ ≤ σb → 0 ≤ σ' → σ' ≤ σb →
      (yu - yl) - σb * E ≤ (yu + σ * (yF - yu)) - (yl + σ' * (yF - yl)) :=
    fun σ σ' h1 h2 h3 h4 => needle_slice_gap yu yl yF m E σ σ' σb h1 h2 h3 h4 hu hl hF hh
  intro s τ hs hτ
  have hτ0 : 0 ≤ τ * (w + δ) := by rcases hτ with rfl | rfl <;> linarith only [hw, hδ0]
  have hτ1 : τ * (w + δ) ≤ w + δ := by rcases hτ with rfl | rfl <;> linarith only [hw, hδ0]
  have hmax : max ℓa ℓb = ℓa ∨ max ℓa ℓb = ℓb := max_choice ℓa ℓb
  rcases hs with rfl | rfl
  · rw [← hσa]
    refine ⟨by linarith [le_max_left ℓa ℓb], ?_⟩
    rcases hmax with hm | hm <;> rw [hm]
    · linarith [K σa σa hσa0 hσab hσa0 hσab]
    · linarith [K σa σb hσa0 hσab (hσa0.trans hσab) le_rfl]
  · rw [← hσb]
    refine ⟨by linarith [le_max_right ℓa ℓb], ?_⟩
    rcases hmax with hm | hm <;> rw [hm]
    · linarith [K σb σa (hσa0.trans hσab) le_rfl hσa0 hσab]
    · linarith [K σb σb (hσa0.trans hσab) le_rfl (hσa0.trans hσab) le_rfl]

/-! ## (B), sharp core form -/

/-- **Needle gap, core form.**  Inner frame `e, n` (box extents `μ`, `w`); outer frame `u, u'`
(axial `u`).  `Pu, Pl, F` are hull points; `Pu, Pl` share the axial level `t`, `F` lies at
axial level `t + ρ`; their `u'`-coordinates lie in `[m, m+E]`.  If
`w + μ E / ρ < ⟪u',Pu⟫ - ⟪u',Pl⟫`, the box lemma applies. -/
theorem boxApplies_of_needleGap_core (V : Finset ℝ³)
    (e n u u' : ℝ³) (hee : ⟪e, e⟫ = 1) (hnn : ⟪n, n⟫ = 1) (hen : ⟪e, n⟫ = 0)
    (huu : ⟪u, u⟫ = 1) (hu'u' : ⟪u', u'⟫ = 1) (huu' : ⟪u, u'⟫ = 0)
    (a₀ b₀ μ w : ℝ)
    (hbox : ∀ v ∈ V, a₀ ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ a₀ + μ ∧ b₀ ≤ ⟪n, v⟫ ∧ ⟪n, v⟫ ≤ b₀ + w)
    (Pu Pl F : ℝ³) (hu : HullComb V Pu) (hl : HullComb V Pl) (hF : HullComb V F)
    (t ρ m E : ℝ) (hρ : 0 < ρ)
    (htu : ⟪u, Pu⟫ = t) (htl : ⟪u, Pl⟫ = t) (htF : ⟪u, F⟫ = t + ρ)
    (hmu : m ≤ ⟪u', Pu⟫ ∧ ⟪u', Pu⟫ ≤ m + E) (hml : m ≤ ⟪u', Pl⟫ ∧ ⟪u', Pl⟫ ≤ m + E)
    (hmF : m ≤ ⟪u', F⟫ ∧ ⟪u', F⟫ ≤ m + E)
    (hgap : w * ρ + μ * E < (⟪u', Pu⟫ - ⟪u', Pl⟫) * ρ) :
    BoxApplies V := by
  obtain ⟨v₀, hv₀⟩ := hullComb_nonempty hu
  have hμ : 0 ≤ μ := by have := hbox v₀ hv₀; linarith [this.1, this.2.1]
  have hw : 0 ≤ w := by have := hbox v₀ hv₀; linarith [this.2.2.1, this.2.2.2]
  have hE : 0 ≤ E := by linarith [hmu.1, hmu.2]
  obtain ⟨δ, c₁, hδ, hcor⟩ :=
    needle_rect ⟪u', Pu⟫ ⟪u', Pl⟫ ⟪u', F⟫ m E μ w ρ hρ hμ hw hmu hml hmF hgap
  have hh : 0 < ⟪u', Pu⟫ - ⟪u', Pl⟫ := by
    by_contra hc
    push Not at hc
    nlinarith only [mul_nonneg hw hρ.le, mul_nonneg hμ hE, hgap, hw, hρ, hμ, hE, hc]
  set yu := ⟪u', Pu⟫ with hyu
  set yl := ⟪u', Pl⟫ with hyl
  set yF := ⟪u', F⟫ with hyF
  set h := yu - yl with hhdef
  have hR₂ := frameMat_mem_SO3 u u' huu hu'u' huu'
  let lF : ℝ² → ℝ := fun z => (z 0 - t) / ρ
  let lu : ℝ² → ℝ := fun z => (z 1 - yl - lF z * (yF - yl)) / h
  let ll : ℝ² → ℝ := fun z => 1 - lF z - lu z
  refine ⟨e, n, hee, hnn, hen, frameMat u u', hR₂, a₀, b₀, μ, w, t + δ, c₁, μ + δ, w + δ,
    by linarith, by linarith, by linarith, by linarith, hbox, ?_⟩
  intro s τ hs hτ
  obtain ⟨c1, c2⟩ := hcor s τ hs hτ
  have hs0 : 0 < δ + s * (μ + δ) := by rcases hs with rfl | rfl <;> simp <;> linarith
  have hlF : lF !₂[t + δ + s * (μ + δ), c₁ + τ * (w + δ)] = (δ + s * (μ + δ)) / ρ := by
    show ((t + δ + s * (μ + δ)) - t) / ρ = _; ring
  set σ := (δ + s * (μ + δ)) / ρ with hσ
  have hlu : lu !₂[t + δ + s * (μ + δ), c₁ + τ * (w + δ)]
      = (c₁ + τ * (w + δ) - (yl + σ * (yF - yl))) / h := by
    show (c₁ + τ * (w + δ) - yl - lF !₂[t + δ + s * (μ + δ), c₁ + τ * (w + δ)] * (yF - yl)) / h = _
    rw [hlF]; ring
  have hll : ll !₂[t + δ + s * (μ + δ), c₁ + τ * (w + δ)]
      = (yu + σ * (yF - yu) - (c₁ + τ * (w + δ))) / h := by
    simp only [ll, hlF, hlu]; field_simp; ring
  refine posComb_of_bary_hull V (frameMat u u') Pu Pl F hu hl hF lu ll lF ?_ ?_ _ ?_ ?_ ?_
  · intro z; simp only [ll]; ring
  · intro z
    rw [proj_frameMat, proj_frameMat, proj_frameMat, htu, htl, htF]
    ext i
    fin_cases i
    · simp only [ll, lu, lF]
      simp
      field_simp
      ring
    · simp only [ll, lu, lF]
      simp
      field_simp
      ring
  · rw [hlu]; exact div_pos (by linarith) hh
  · rw [hll]; exact div_pos (by linarith) hh
  · rw [hlF]; exact div_pos hs0 hρ

/-! ## The needle frame `n = (d - λ a)/√(1+λ²)` -/

/-! ## (A) -/

/-! ## (B) -/

/-! ## Satisfiability: a concrete needle (bipyramid over a thin rhombus) -/

end Minimality

end
