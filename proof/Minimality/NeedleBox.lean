module

public import Minimality.ThinCases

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

/-- Inner products of a hull combination lie between the bounds on the vertices. -/
theorem hullComb_inner_bounds {V : Finset ℝ³} {P : ℝ³} (hP : HullComb V P) (x : ℝ³) (m M : ℝ)
    (hV : ∀ v ∈ V, m ≤ ⟪x, v⟫ ∧ ⟪x, v⟫ ≤ M) : m ≤ ⟪x, P⟫ ∧ ⟪x, P⟫ ≤ M := by
  obtain ⟨ν, hν, hs, rfl⟩ := hP
  rw [inner_sum]
  simp only [real_inner_smul_right]
  constructor
  · calc m = ∑ v ∈ V, ν v * m := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hV v hv).1 (hν v hv)
  · calc _ ≤ ∑ v ∈ V, ν v * M :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hV v hv).2 (hν v hv)
      _ = M := by rw [← Finset.sum_mul, hs, one_mul]

theorem hullComb_nonempty {V : Finset ℝ³} {P : ℝ³} (hP : HullComb V P) : V.Nonempty := by
  obtain ⟨ν, -, hs, -⟩ := hP
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  simp [h] at hs

/-- A unit vector perpendicular to the axis sees each point within `R` of the axis line. -/
theorem needle_perp_bound (a p x v : ℝ³) (R : ℝ) (hxx : ⟪x, x⟫ = 1) (hxa : ⟪x, a⟫ = 0)
    (hR : ‖(v - p) - ⟪a, v - p⟫ • a‖ ≤ R) : ⟪x, p⟫ - R ≤ ⟪x, v⟫ ∧ ⟪x, v⟫ ≤ ⟪x, p⟫ + R := by
  have h1 := abs_inner_unit_le x ((v - p) - ⟪a, v - p⟫ • a) hxx
  have h2 : ⟪x, (v - p) - ⟪a, v - p⟫ • a⟫ = ⟪x, v⟫ - ⟪x, p⟫ := by
    simp [inner_sub_right, real_inner_smul_right, hxa]
  rw [h2] at h1
  have := (abs_le.1 (h1.trans hR))
  constructor <;> linarith [this.1, this.2]

/-! ## The slice-gap estimate (pure reals) -/

/-- The vertical slices of the triangle `(0,yu), (0,yl), (1,yF)` at abscissae `σ, σ' ∈ [0,σ₂]`
overlap in length at least `h - σ₂ E`, `h = yu - yl`, when all three heights lie in `[m, m+E]`. -/
theorem needle_slice_gap (yu yl yF m E σ σ' σ₂ : ℝ) (hσ : 0 ≤ σ) (hσ2 : σ ≤ σ₂)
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
    nlinarith [mul_nonneg hσ (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hσ'2)
      (show 0 ≤ yF - yl by linarith), mul_nonneg hσ₂ (show 0 ≤ m + E - yF + (yl - m) by linarith)]
  · rcases le_total yF yl with h2 | h2
    · nlinarith [mul_nonneg hσ' (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hσ2)
        (show 0 ≤ yu - yF by linarith),
        mul_nonneg hσ₂ (show 0 ≤ m + E - yu + (yF - m) by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hσ2) (sub_nonneg.2 h1),
        mul_nonneg (sub_nonneg.2 hσ'2) (sub_nonneg.2 h2),
        mul_nonneg hσ₂ (show 0 ≤ m + E - yu + (yl - m) by linarith)]

/-- The rectangle choice: a margin `δ > 0` and a bottom `c₁` such that the four corners
`(δ + s(μ+δ), c₁ + τ(w+δ))` lie strictly inside the triangle `(0,yu), (0,yl), (ρ,yF)`. -/
theorem needle_rect (yu yl yF m E μ w ρ : ℝ) (hρ : 0 < ρ) (hμ : 0 ≤ μ) (hw : 0 ≤ w)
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
    nlinarith [mul_nonneg hw hρ.le, mul_nonneg hμ hE]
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
    nlinarith
  set ℓa := yl + σa * (yF - yl)
  set ℓb := yl + σb * (yF - yl)
  refine ⟨δ, max ℓa ℓb + δ, hδ0, ?_⟩
  -- the overlap bound for every pair of slices
  have K : ∀ σ σ', 0 ≤ σ → σ ≤ σb → 0 ≤ σ' → σ' ≤ σb →
      (yu - yl) - σb * E ≤ (yu + σ * (yF - yu)) - (yl + σ' * (yF - yl)) :=
    fun σ σ' h1 h2 h3 h4 => needle_slice_gap yu yl yF m E σ σ' σb h1 h2 h3 h4 hu hl hF hh
  intro s τ hs hτ
  have hτ0 : 0 ≤ τ * (w + δ) := by rcases hτ with rfl | rfl <;> nlinarith
  have hτ1 : τ * (w + δ) ≤ w + δ := by rcases hτ with rfl | rfl <;> nlinarith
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
    nlinarith [mul_nonneg hw hρ.le, mul_nonneg hμ hE]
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

/-- The inner box direction of the needle pose. -/
noncomputable def needleN (a d : ℝ³) (lam : ℝ) : ℝ³ := (1 / √(1 + lam ^ 2)) • (d - lam • a)

theorem needleN_inner (a d v : ℝ³) (lam : ℝ) :
    ⟪needleN a d lam, v⟫ = (⟪d, v⟫ - lam * ⟪a, v⟫) / √(1 + lam ^ 2) := by
  simp only [needleN, real_inner_smul_left, inner_sub_left]
  ring

theorem needleN_unit (a d : ℝ³) (lam : ℝ) (haa : ⟪a, a⟫ = 1) (hdd : ⟪d, d⟫ = 1)
    (had : ⟪a, d⟫ = 0) : ⟪needleN a d lam, needleN a d lam⟫ = 1 := by
  rw [needleN_inner]
  have hda : ⟪d, a⟫ = 0 := by rw [real_inner_comm]; exact had
  have hs : (√(1 + lam ^ 2)) ^ 2 = 1 + lam ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < √(1 + lam ^ 2) := Real.sqrt_pos.2 (by positivity)
  simp only [needleN, real_inner_smul_right, inner_sub_right, haa, hdd, had, hda]
  field_simp
  nlinarith [hs]

theorem needleN_perp (a d e : ℝ³) (lam : ℝ) (hea : ⟪e, a⟫ = 0) (hed : ⟪e, d⟫ = 0) :
    ⟪e, needleN a d lam⟫ = 0 := by
  rw [real_inner_comm, needleN_inner, real_inner_comm e d, real_inner_comm e a, hea, hed]
  simp

theorem needleN_box (a d v : ℝ³) (lam c W : ℝ)
    (hv : c ≤ ⟪d, v⟫ - lam * ⟪a, v⟫ ∧ ⟪d, v⟫ - lam * ⟪a, v⟫ ≤ c + W) :
    c / √(1 + lam ^ 2) ≤ ⟪needleN a d lam, v⟫ ∧
      ⟪needleN a d lam, v⟫ ≤ c / √(1 + lam ^ 2) + W / √(1 + lam ^ 2) := by
  have hs0 : 0 ≤ √(1 + lam ^ 2) := Real.sqrt_nonneg _
  rw [needleN_inner, ← add_div]
  exact ⟨div_le_div_of_nonneg_right hv.1 hs0, div_le_div_of_nonneg_right hv.2 hs0⟩

/-! ## (A) -/

/-- **(A) Needle pose.**  `a, d` orthonormal, `e` a unit vector perpendicular to both (`e = ±a×d`),
`λ` a shear.  If the vertices lie in `⟪e,v⟫ ∈ [a₀, a₀+μ]` and `⟪d,v⟫ - λ⟪a,v⟫ ∈ [c, c+W]`, and the
four corners `(t₀ + sμ, y₀ + τ W/√(1+λ²))` are positive combinations in the outer view `R₂`
(the note takes `R₂ = frameMat a d'`), then the box lemma applies. -/
theorem boxApplies_of_needlePose (V : Finset ℝ³) (a d e : ℝ³)
    (haa : ⟪a, a⟫ = 1) (hdd : ⟪d, d⟫ = 1) (hee : ⟪e, e⟫ = 1) (had : ⟪a, d⟫ = 0)
    (hea : ⟪e, a⟫ = 0) (hed : ⟪e, d⟫ = 0)
    (lam a₀ μ c W : ℝ) (hμ : 0 < μ) (hW : 0 < W)
    (he : ∀ v ∈ V, a₀ ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ a₀ + μ)
    (hn : ∀ v ∈ V, c ≤ ⟪d, v⟫ - lam * ⟪a, v⟫ ∧ ⟪d, v⟫ - lam * ⟪a, v⟫ ≤ c + W)
    {R₂ : Matrix (Fin 3) (Fin 3) ℝ} (hR₂ : R₂ ∈ SO3) (t₀ y₀ : ℝ)
    (hcorner : ∀ s τ : ℝ, (s = 0 ∨ s = 1) → (τ = 0 ∨ τ = 1) →
      PosComb V R₂ !₂[t₀ + s * μ, y₀ + τ * (W / √(1 + lam ^ 2))]) :
    BoxApplies V := by
  have hs0 : 0 < √(1 + lam ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨e, needleN a d lam, hee, needleN_unit a d lam haa hdd had, needleN_perp a d e lam hea hed,
    R₂, hR₂, a₀, c / √(1 + lam ^ 2), μ, W / √(1 + lam ^ 2), t₀, y₀, μ, W / √(1 + lam ^ 2),
    hμ, div_pos hW hs0, le_rfl, le_rfl, ?_, hcorner⟩
  intro v hv
  exact ⟨(he v hv).1, (he v hv).2, needleN_box a d v lam c W (hn v hv)⟩

/-! ## (B) -/

/-- **(B) Needle gap.**  `a, d, d'` unit with `d, d' ⟂ a`, `e` unit with `e ⟂ a, d`; every vertex
within `R` of the line `p + ℝ a`; `⟪d,v⟫ - λ⟪a,v⟫ ∈ [c, c+W]` on `V`; hull points `Pu, Pl` at
axial level `t` and a hull point `F` at axial distance `ρ > 0` from it (either side).  If
`W/√(1+λ²) < ⟪d', Pu - Pl⟫ - 4R²/ρ`, the box lemma applies. -/
theorem boxApplies_of_needleGap (V : Finset ℝ³) (a d d' e p : ℝ³)
    (haa : ⟪a, a⟫ = 1) (hdd : ⟪d, d⟫ = 1) (hd'd' : ⟪d', d'⟫ = 1) (hee : ⟪e, e⟫ = 1)
    (had : ⟪a, d⟫ = 0) (had' : ⟪a, d'⟫ = 0) (hea : ⟪e, a⟫ = 0) (hed : ⟪e, d⟫ = 0)
    (R : ℝ) (hR : ∀ v ∈ V, ‖(v - p) - ⟪a, v - p⟫ • a‖ ≤ R)
    (lam c W : ℝ) (hn : ∀ v ∈ V, c ≤ ⟪d, v⟫ - lam * ⟪a, v⟫ ∧ ⟪d, v⟫ - lam * ⟪a, v⟫ ≤ c + W)
    (Pu Pl F : ℝ³) (hu : HullComb V Pu) (hl : HullComb V Pl) (hF : HullComb V F)
    (t ρ : ℝ) (hρ : 0 < ρ) (htu : ⟪a, Pu⟫ = t) (htl : ⟪a, Pl⟫ = t)
    (htF : ⟪a, F⟫ = t + ρ ∨ ⟪a, F⟫ = t - ρ)
    (hgap : W / √(1 + lam ^ 2) < ⟪d', Pu - Pl⟫ - 4 * R ^ 2 / ρ) :
    BoxApplies V := by
  have hd'a : ⟪d', a⟫ = 0 := by rw [real_inner_comm]; exact had'
  -- the inner box
  have hbox : ∀ v ∈ V, (⟪e, p⟫ - R) ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ (⟪e, p⟫ - R) + 2 * R ∧
      c / √(1 + lam ^ 2) ≤ ⟪needleN a d lam, v⟫ ∧
      ⟪needleN a d lam, v⟫ ≤ c / √(1 + lam ^ 2) + W / √(1 + lam ^ 2) := by
    intro v hv
    have h1 := needle_perp_bound a p e v R hee hea (hR v hv)
    have h2 := needleN_box a d v lam c W (hn v hv)
    exact ⟨h1.1, by linarith [h1.2], h2.1, h2.2⟩
  -- the outer heights
  have hd'V : ∀ v ∈ V, (⟪d', p⟫ - R) ≤ ⟪d', v⟫ ∧ ⟪d', v⟫ ≤ (⟪d', p⟫ - R) + 2 * R := by
    intro v hv
    have h1 := needle_perp_bound a p d' v R hd'd' hd'a (hR v hv)
    exact ⟨h1.1, by linarith [h1.2]⟩
  have hmu := hullComb_inner_bounds hu d' _ _ hd'V
  have hml := hullComb_inner_bounds hl d' _ _ hd'V
  have hmF := hullComb_inner_bounds hF d' _ _ hd'V
  have hgap' : W / √(1 + lam ^ 2) * ρ + 2 * R * (2 * R) < (⟪d', Pu⟫ - ⟪d', Pl⟫) * ρ := by
    have := mul_lt_mul_of_pos_right hgap hρ
    rw [inner_sub_right, sub_mul, div_mul_cancel₀ _ hρ.ne'] at this
    nlinarith
  have hen := needleN_perp a d e lam hea hed
  have hnn := needleN_unit a d lam haa hdd had
  rcases htF with hF' | hF'
  · exact boxApplies_of_needleGap_core V e (needleN a d lam) a d' hee hnn hen haa hd'd' had'
      _ _ _ _ hbox Pu Pl F hu hl hF t ρ _ _ hρ htu htl hF' hmu hml hmF hgap'
  · refine boxApplies_of_needleGap_core V e (needleN a d lam) (-a) d' hee hnn hen
      (by rw [inner_neg_left, inner_neg_right, neg_neg, haa]) hd'd'
      (by rw [inner_neg_left, had', neg_zero]) _ _ _ _ hbox Pu Pl F hu hl hF (-t) ρ _ _ hρ
      (by simp [htu]) (by simp [htl]) (by rw [inner_neg_left, hF']; ring) hmu hml hmF hgap'

/-! ## Satisfiability: a concrete needle (bipyramid over a thin rhombus) -/

theorem norm_le_of_inner_self_le (w : ℝ³) (R : ℝ) (hR : 0 ≤ R) (h : ⟪w, w⟫ ≤ R ^ 2) :
    ‖w‖ ≤ R := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg w]

open Classical in
/-- `V = {0, 10e₁, 5e₁ ± e₃, 5e₁ ± e₂/10}`: axis `e₁`, `d = e₂` (`λ = 0`, `W = 1/5`), `d' = e = e₃`,
`R = 1`, `P± = 5e₁ ± e₃` at `t = 5`, `F = 10e₁`, `ρ = 5`: `1/5 < 2 - 4/5`. -/
theorem needleGap_example :
    BoxApplies ({!₂[0, 0, 0], !₂[10, 0, 0], !₂[5, 0, 1], !₂[5, 0, -1], !₂[5, 1/10, 0],
      !₂[5, -1/10, 0]} : Finset ℝ³) := by
  refine boxApplies_of_needleGap _ !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] !₂[0, 0, 1] !₂[0, 0, 0]
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 1 ?_ 0 (-1/10) (1/5) ?_ !₂[5, 0, 1] !₂[5, 0, -1] !₂[10, 0, 0]
    (hullComb_of_mem (by simp)) (hullComb_of_mem (by simp)) (hullComb_of_mem (by simp))
    5 5 (by norm_num) ?_ ?_ (Or.inl ?_) ?_
  all_goals try (simp [inner, Fin.sum_univ_three]; done)
  all_goals try (simp [inner, Fin.sum_univ_three]; norm_num; done)
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact norm_le_of_inner_self_le _ _ (by norm_num)
        (by norm_num [inner, Fin.sum_univ_three])

end Minimality

end
