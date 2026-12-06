module

public import Minimality.NeedleBox

/-! # Needle box lemma, part (C) (nopert229 notes/OB1-NEEDLE-BOX.md section 1 (C), section 2)

`M(d)` (`needleM`) is the widest same-level chord of `conv V` in a direction `d ⟂ a`: the supremum of
`⟪d, P - Q⟫` over hull points `P, Q` at one axial level `⟪a,P⟫ = ⟪a,Q⟫`.

* `needle_shear` (planar LP duality, the easy half that is needed): if every same-level chord has
  `⟪d, P - Q⟫ ≤ m`, a shear `λ` puts `⟪d,v⟫ - λ⟪a,v⟫` into an interval of length `m` on `V`.
* `boxApplies_of_needleSlices` (C, core): a same-level chord `Pu, Pl` with `m + 8R²/D < ⟪d', Pu - Pl⟫`,
  `D` the axial distance of two hull points `p, q`, all points within `R` of an axis line.
* `boxApplies_of_needleGamma` (C, gamma form): with `γ(V) = 1 - inf_d M(d) / sup_d M(d)` over the unit
  directions `d ⟂ a` (`needleGamma`), `p, q = p + D a ∈ V`, `R > 0` the attained distance to the axis:
  `R/D < γ/8` gives `BoxApplies V`.
-/

@[expose] public section

namespace Minimality

open scoped RealInnerProductSpace
open Finset

/-! ## A third orthonormal direction -/

theorem inner_eq_three (x y : ℝ³) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- In `ℝ³`, two orthonormal vectors have a unit common normal (the cross product). -/
theorem exists_unit_perp2 (a d : ℝ³) (haa : ⟪a, a⟫ = 1) (hdd : ⟪d, d⟫ = 1) (had : ⟪a, d⟫ = 0) :
    ∃ e : ℝ³, ⟪e, e⟫ = 1 ∧ ⟪e, a⟫ = 0 ∧ ⟪e, d⟫ = 0 := by
  rw [inner_eq_three] at haa hdd had
  refine ⟨!₂[a 1 * d 2 - a 2 * d 1, a 2 * d 0 - a 0 * d 2, a 0 * d 1 - a 1 * d 0], ?_, ?_, ?_⟩ <;>
    rw [inner_eq_three] <;> simp
  · linear_combination (d 0 * d 0 + d 1 * d 1 + d 2 * d 2) * haa + hdd
      - (a 0 * d 0 + a 1 * d 1 + a 2 * d 2) * had
  · ring
  · ring

/-! ## Planar LP duality for the shear -/

/-- The 1-D Helly step: finitely many lower bounds below finitely many upper bounds have a common
point. -/
theorem exists_between_finset (Lo Up : Finset ℝ) (h : ∀ l ∈ Lo, ∀ u ∈ Up, l ≤ u) :
    ∃ x : ℝ, (∀ l ∈ Lo, l ≤ x) ∧ ∀ u ∈ Up, x ≤ u := by
  by_cases hL : Lo.Nonempty
  · exact ⟨Lo.max' hL, fun l hl => Lo.le_max' l hl,
      fun u hu => Lo.max'_le hL u (fun l hl => h l hl u hu)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    by_cases hU : Up.Nonempty
    · exact ⟨Up.min' hU, by simp [hL], fun u hu => Up.min'_le u hu⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      exact ⟨0, by simp [hL], by simp [hU]⟩

/-- Two crossing chords give a same-level chord: the lower bound of the pair `(i,j)`
(`⟪a,vj⟫ < ⟪a,vi⟫`) lies below the upper bound of the pair `(k,l)` (`⟪a,vk⟫ < ⟪a,vl⟫`). -/
theorem needle_shear_pair (V : Finset ℝ³) (a d : ℝ³) (m : ℝ)
    (hM : ∀ P Q, HullComb V P → HullComb V Q → ⟪a, P⟫ = ⟪a, Q⟫ → ⟪d, P - Q⟫ ≤ m)
    (vi vj vk vl : ℝ³) (hi : vi ∈ V) (hj : vj ∈ V) (hk : vk ∈ V) (hl : vl ∈ V)
    (hij : ⟪a, vj⟫ < ⟪a, vi⟫) (hkl : ⟪a, vk⟫ < ⟪a, vl⟫) :
    (⟪d, vi⟫ - ⟪d, vj⟫ - m) / (⟪a, vi⟫ - ⟪a, vj⟫)
      ≤ (⟪d, vl⟫ - ⟪d, vk⟫ + m) / (⟪a, vl⟫ - ⟪a, vk⟫) := by
  set A := ⟪a, vi⟫ - ⟪a, vj⟫ with hA
  set B := ⟪a, vl⟫ - ⟪a, vk⟫ with hB
  have hA0 : 0 < A := by rw [hA]; linarith
  have hB0 : 0 < B := by rw [hB]; linarith
  have hAB : 0 < A + B := by linarith
  set θ := A / (A + B) with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hAB]; linarith
  have h1θ : (1 - θ) * (A + B) = B := by rw [hθ]; field_simp; ring
  have hθ' : θ * (A + B) = A := by rw [hθ]; field_simp
  have hP := hullComb_segment hi hk hθ0 hθ1
  have hQ := hullComb_segment hj hl hθ0 hθ1
  have hlev : ⟪a, (1 - θ) • vi + θ • vk⟫ = ⟪a, (1 - θ) • vj + θ • vl⟫ := by
    simp only [inner_add_right, real_inner_smul_right]
    have : ((1 - θ) * ⟪a, vi⟫ + θ * ⟪a, vk⟫ - ((1 - θ) * ⟪a, vj⟫ + θ * ⟪a, vl⟫)) * (A + B) = 0 := by
      linear_combination A * h1θ - B * hθ'
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hch := hM _ _ hP hQ hlev
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right] at hch
  have key : B * (⟪d, vi⟫ - ⟪d, vj⟫) + A * (⟪d, vk⟫ - ⟪d, vl⟫) ≤ (A + B) * m := by
    have h2 := mul_le_mul_of_nonneg_right hch hAB.le
    have e1 : ((1 - θ) * ⟪d, vi⟫ + θ * ⟪d, vk⟫ - ((1 - θ) * ⟪d, vj⟫ + θ * ⟪d, vl⟫)) * (A + B)
        = B * (⟪d, vi⟫ - ⟪d, vj⟫) + A * (⟪d, vk⟫ - ⟪d, vl⟫) := by
      linear_combination (⟪d, vi⟫ - ⟪d, vj⟫) * h1θ + (⟪d, vk⟫ - ⟪d, vl⟫) * hθ'
    linarith
  rw [div_le_div_iff₀ hA0 hB0]
  linarith

/-- **Planar LP duality (the half needed).**  If every same-level chord of `conv V` has
`⟪d, P - Q⟫ ≤ m`, then some shear `λ` and offset `c` give `⟪d,v⟫ - λ⟪a,v⟫ ∈ [c, c+m]` on `V`. -/
theorem needle_shear (V : Finset ℝ³) (hV : V.Nonempty) (a d : ℝ³) (m : ℝ)
    (hM : ∀ P Q, HullComb V P → HullComb V Q → ⟪a, P⟫ = ⟪a, Q⟫ → ⟪d, P - Q⟫ ≤ m) :
    ∃ lam c : ℝ, ∀ v ∈ V, c ≤ ⟪d, v⟫ - lam * ⟪a, v⟫ ∧ ⟪d, v⟫ - lam * ⟪a, v⟫ ≤ c + m := by
  classical
  obtain ⟨Lo, hLo⟩ : ∃ Lo : Finset ℝ, Lo = ((V ×ˢ V).filter (fun z => ⟪a, z.2⟫ < ⟪a, z.1⟫)).image
    (fun z => (⟪d, z.1⟫ - ⟪d, z.2⟫ - m) / (⟪a, z.1⟫ - ⟪a, z.2⟫)) := ⟨_, rfl⟩
  obtain ⟨Up, hUp⟩ : ∃ Up : Finset ℝ, Up = ((V ×ˢ V).filter (fun z => ⟪a, z.1⟫ < ⟪a, z.2⟫)).image
    (fun z => (⟪d, z.2⟫ - ⟪d, z.1⟫ + m) / (⟪a, z.2⟫ - ⟪a, z.1⟫)) := ⟨_, rfl⟩
  have hLU : ∀ l ∈ Lo, ∀ u ∈ Up, l ≤ u := by
    intro l hl u hu
    rw [hLo, Finset.mem_image] at hl
    rw [hUp, Finset.mem_image] at hu
    obtain ⟨⟨vi, vj⟩, hij, rfl⟩ := hl
    obtain ⟨⟨vk, vl⟩, hkl, rfl⟩ := hu
    rw [Finset.mem_filter, Finset.mem_product] at hij hkl
    exact needle_shear_pair V a d m hM vi vj vk vl hij.1.1 hij.1.2 hkl.1.1 hkl.1.2 hij.2 hkl.2
  obtain ⟨lam, hlo, hup⟩ := exists_between_finset Lo Up hLU
  obtain ⟨w, hw, hcw⟩ := Finset.exists_mem_eq_inf' hV (fun v => ⟪d, v⟫ - lam * ⟪a, v⟫)
  refine ⟨lam, ⟪d, w⟫ - lam * ⟪a, w⟫, fun v hv => ⟨?_, ?_⟩⟩
  · rw [← hcw]; exact Finset.inf'_le (fun v => ⟪d, v⟫ - lam * ⟪a, v⟫) hv
  rcases lt_trichotomy ⟪a, w⟫ ⟪a, v⟫ with h | h | h
  · have hmem : (⟪d, v⟫ - ⟪d, w⟫ - m) / (⟪a, v⟫ - ⟪a, w⟫) ∈ Lo := by
      rw [hLo]
      exact Finset.mem_image.2 ⟨(v, w), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hv, hw⟩, h⟩, rfl⟩
    have h1 := hlo _ hmem
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  · have hch := hM v w (hullComb_of_mem hv) (hullComb_of_mem hw) h.symm
    rw [inner_sub_right] at hch
    rw [h]
    linarith
  · have hmem : (⟪d, w⟫ - ⟪d, v⟫ + m) / (⟪a, w⟫ - ⟪a, v⟫) ∈ Up := by
      rw [hUp]
      exact Finset.mem_image.2 ⟨(v, w), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hv, hw⟩, h⟩, rfl⟩
    have h1 := hup _ hmem
    rw [le_div_iff₀ (by linarith)] at h1
    linarith

/-! ## (C), core form -/

/-- **(C) Needle slices, core form.**  `a, d, d'` unit, `d, d' ⟂ a`; all points within `R` of the
line `o + ℝ a`; hull points `p, q` at axial distance `D > 0`; every same-level chord of `conv V`
has `⟪d, P - Q⟫ ≤ m`; a same-level chord `Pu, Pl` has `m + 8R²/D < ⟪d', Pu - Pl⟫`.  Then the box
lemma applies (shear from `needle_shear`, far end `p` or `q` at axial distance `ρ ≥ D/2`). -/
theorem boxApplies_of_needleSlices (V : Finset ℝ³) (a d d' o p q : ℝ³)
    (haa : ⟪a, a⟫ = 1) (hdd : ⟪d, d⟫ = 1) (hd'd' : ⟪d', d'⟫ = 1)
    (had : ⟪a, d⟫ = 0) (had' : ⟪a, d'⟫ = 0)
    (hp : HullComb V p) (hq : HullComb V q) (D : ℝ) (hD : 0 < D) (hpq : ⟪a, q⟫ - ⟪a, p⟫ = D)
    (R : ℝ) (hR : ∀ v ∈ V, ‖(v - o) - ⟪a, v - o⟫ • a‖ ≤ R)
    (m : ℝ) (hM : ∀ P Q, HullComb V P → HullComb V Q → ⟪a, P⟫ = ⟪a, Q⟫ → ⟪d, P - Q⟫ ≤ m)
    (Pu Pl : ℝ³) (hu : HullComb V Pu) (hl : HullComb V Pl) (hlev : ⟪a, Pu⟫ = ⟪a, Pl⟫)
    (hgap : m + 8 * R ^ 2 / D < ⟪d', Pu - Pl⟫) : BoxApplies V := by
  obtain ⟨e, hee, hea, hed⟩ := exists_unit_perp2 a d haa hdd had
  obtain ⟨lam, c, hn⟩ := needle_shear V (hullComb_nonempty hp) a d m hM
  have hm : 0 ≤ m := by
    have := hM Pu Pu hu hu rfl
    simpa using this
  have hs1 : 1 ≤ √(1 + lam ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have hmW : m / √(1 + lam ^ 2) ≤ m := div_le_self hm hs1
  set t := ⟪a, Pu⟫ with ht
  have hR2 : 0 ≤ 4 * R ^ 2 := by positivity
  -- the far end at axial distance ρ ≥ D/2
  have key : ∀ F : ℝ³, ∀ ρ : ℝ, HullComb V F → D / 2 ≤ ρ →
      (⟪a, F⟫ = t + ρ ∨ ⟪a, F⟫ = t - ρ) → BoxApplies V := by
    intro F ρ hF hρ hFt
    have hρ0 : 0 < ρ := by linarith
    have h4 : 4 * R ^ 2 / ρ ≤ 8 * R ^ 2 / D := by
      calc 4 * R ^ 2 / ρ ≤ 4 * R ^ 2 / (D / 2) := div_le_div_of_nonneg_left hR2 (by linarith) hρ
        _ = 8 * R ^ 2 / D := by field_simp; ring
    exact boxApplies_of_needleGap V a d d' e o haa hdd hd'd' hee had had' hea hed R hR lam c m hn
      Pu Pl F hu hl hF t ρ hρ0 rfl hlev.symm hFt (by linarith)
  by_cases hc : D / 2 ≤ t - ⟪a, p⟫
  · exact key p (t - ⟪a, p⟫) hp hc (Or.inr (by ring))
  · exact key q (⟪a, q⟫ - t) hq (by linarith) (Or.inl (by ring))

/-! ## The slice widths `M(d)` and `γ(V)` -/

/-- Values `⟪d, P - Q⟫` of same-level chords of `conv V`. -/
def needleChords (V : Finset ℝ³) (a d : ℝ³) : Set ℝ :=
  {s | ∃ P Q, HullComb V P ∧ HullComb V Q ∧ ⟪a, P⟫ = ⟪a, Q⟫ ∧ ⟪d, P - Q⟫ = s}

/-- `M(d)`: the widest same-level chord of `conv V` in direction `d` (max over the slices
`S_t = conv V ∩ {⟪a,x⟫ = t}` of their `d`-width). -/
noncomputable def needleM (V : Finset ℝ³) (a d : ℝ³) : ℝ := sSup (needleChords V a d)

/-- Unit directions perpendicular to the axis. -/
def needleDirs (a : ℝ³) : Set ℝ³ := {d | ⟪d, d⟫ = 1 ∧ ⟪a, d⟫ = 0}

/-- `γ(V) = 1 - min_d M(d) / max_d M(d)` over the unit directions `d ⟂ a`. -/
noncomputable def needleGamma (V : Finset ℝ³) (a : ℝ³) : ℝ :=
  1 - sInf (needleM V a '' needleDirs a) / sSup (needleM V a '' needleDirs a)

theorem needleChords_le (V : Finset ℝ³) (a d o : ℝ³) (hdd : ⟪d, d⟫ = 1) (had : ⟪a, d⟫ = 0)
    (R : ℝ) (hR : ∀ v ∈ V, ‖(v - o) - ⟪a, v - o⟫ • a‖ ≤ R) :
    ∀ s ∈ needleChords V a d, s ≤ 2 * R := by
  rintro s ⟨P, Q, hP, hQ, -, rfl⟩
  have hda : ⟪d, a⟫ = 0 := by rw [real_inner_comm]; exact had
  have hb : ∀ v ∈ V, ⟪d, o⟫ - R ≤ ⟪d, v⟫ ∧ ⟪d, v⟫ ≤ ⟪d, o⟫ + R :=
    fun v hv => needle_perp_bound a o d v R hdd hda (hR v hv)
  have h1 := hullComb_inner_bounds hP d _ _ hb
  have h2 := hullComb_inner_bounds hQ d _ _ hb
  rw [inner_sub_right]
  linarith [h1.2, h2.1]

theorem zero_mem_needleChords {V : Finset ℝ³} (hV : V.Nonempty) (a d : ℝ³) :
    (0 : ℝ) ∈ needleChords V a d := by
  obtain ⟨v, hv⟩ := hV
  exact ⟨v, v, hullComb_of_mem hv, hullComb_of_mem hv, rfl, by simp⟩

theorem le_needleM (V : Finset ℝ³) (a d o : ℝ³) (hdd : ⟪d, d⟫ = 1) (had : ⟪a, d⟫ = 0)
    (R : ℝ) (hR : ∀ v ∈ V, ‖(v - o) - ⟪a, v - o⟫ • a‖ ≤ R) {s : ℝ}
    (hs : s ∈ needleChords V a d) : s ≤ needleM V a d :=
  le_csSup ⟨2 * R, needleChords_le V a d o hdd had R hR⟩ hs

theorem needleM_le (V : Finset ℝ³) (hV : V.Nonempty) (a d : ℝ³) {b : ℝ}
    (hb : ∀ s ∈ needleChords V a d, s ≤ b) : needleM V a d ≤ b :=
  csSup_le ⟨0, zero_mem_needleChords hV a d⟩ hb

/-! ## (C), gamma form -/

/-- **(C) Needle Box Lemma, gamma form.**  `a` unit, `p, q = p + D a ∈ V` (`D > 0`), every point
within `R` of the axis line `p + ℝ a`, and `R > 0` attained at a vertex `v₀` whose axial
coordinate lies in `[⟪a,p⟫, ⟪a,q⟫]`.  If `R/D < γ(V)/8`, the box lemma applies. -/
theorem boxApplies_of_needleGamma (V : Finset ℝ³) (a p q v₀ : ℝ³) (haa : ⟪a, a⟫ = 1)
    (hp : p ∈ V) (hq : q ∈ V) (D : ℝ) (hD : 0 < D) (hpq : q = p + D • a)
    (R : ℝ) (hR0 : 0 < R) (hR : ∀ v ∈ V, ‖(v - p) - ⟪a, v - p⟫ • a‖ ≤ R)
    (hv₀ : v₀ ∈ V) (hRv₀ : ‖(v₀ - p) - ⟪a, v₀ - p⟫ • a‖ = R)
    (hs₀ : 0 ≤ ⟪a, v₀ - p⟫) (hs₁ : ⟪a, v₀ - p⟫ ≤ D)
    (hγ : R / D < needleGamma V a / 8) : BoxApplies V := by
  have hV : V.Nonempty := ⟨p, hp⟩
  set Ms := needleM V a '' needleDirs a with hMs
  -- the direction of v₀ from the axis: M ≥ R there
  set s := ⟪a, v₀ - p⟫ with hs
  set w := (v₀ - p) - s • a with hw
  have hwa : ⟪a, w⟫ = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, haa, hs]; ring
  have hww : ⟪w, w⟫ = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hw, hRv₀]
  set d₀ := (1 / R) • w with hd₀
  have hd₀d : d₀ ∈ needleDirs a := by
    refine ⟨?_, ?_⟩
    · rw [hd₀, real_inner_smul_left, real_inner_smul_right, hww]; field_simp
    · rw [hd₀, real_inner_smul_right, hwa, mul_zero]
  set θ := s / D with hθ
  have hX : HullComb V ((1 - θ) • p + θ • q) :=
    hullComb_segment hp hq (by rw [hθ]; positivity) (by rw [hθ, div_le_one hD]; exact hs₁)
  have hXeq : (1 - θ) • p + θ • q = p + s • a := by
    rw [hpq, hθ, smul_add, smul_smul, div_mul_cancel₀ _ hD.ne']
    module
  have hRchord : R ∈ needleChords V a d₀ := by
    refine ⟨v₀, (1 - θ) • p + θ • q, hullComb_of_mem hv₀, hX, ?_, ?_⟩
    · rw [hXeq, inner_add_right, real_inner_smul_right, haa, hs, inner_sub_right]; ring
    · rw [hXeq, show v₀ - (p + s • a) = w by rw [hw]; abel, hd₀, real_inner_smul_left, hww]
      field_simp
  -- bounds on the set of M values
  have hMle : ∀ x ∈ Ms, x ≤ 2 * R := by
    rintro x ⟨d, ⟨hdd, had⟩, rfl⟩
    exact needleM_le V hV a d (needleChords_le V a d p hdd had R hR)
  have hM0 : ∀ x ∈ Ms, 0 ≤ x := by
    rintro x ⟨d, ⟨hdd, had⟩, rfl⟩
    exact le_needleM V a d p hdd had R hR (zero_mem_needleChords hV a d)
  have hMne : Ms.Nonempty := ⟨_, d₀, hd₀d, rfl⟩
  have hRM : R ≤ needleM V a d₀ := le_needleM V a d₀ p hd₀d.1 hd₀d.2 R hR hRchord
  have hRS : R ≤ sSup Ms := hRM.trans (le_csSup ⟨2 * R, hMle⟩ ⟨d₀, hd₀d, rfl⟩)
  have hS0 : 0 < sSup Ms := by linarith
  -- the gap between max and min
  have hgapγ : 8 * R ^ 2 / D < sSup Ms - sInf Ms := by
    have h1 : 8 * R / D < 1 - sInf Ms / sSup Ms := by
      have := hγ
      rw [needleGamma, ← hMs] at this
      have e : R / D * 8 = 8 * R / D := by ring
      linarith
    have h2 : 8 * R / D * sSup Ms < sSup Ms - sInf Ms := by
      have := mul_lt_mul_of_pos_right h1 hS0
      rwa [sub_mul, one_mul, div_mul_cancel₀ _ hS0.ne'] at this
    have h3 : 8 * R ^ 2 / D ≤ 8 * R / D * sSup Ms := by
      rw [div_mul_eq_mul_div, sq]
      apply div_le_div_of_nonneg_right _ hD.le
      nlinarith
    linarith
  set g := sSup Ms - sInf Ms - 8 * R ^ 2 / D with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  obtain ⟨x, ⟨d, ⟨hdd, had⟩, rfl⟩, hxd⟩ :=
    exists_lt_of_csInf_lt hMne (show sInf Ms < sInf Ms + g / 3 by linarith)
  obtain ⟨y, ⟨d', ⟨hd'd', had'⟩, rfl⟩, hyd'⟩ :=
    exists_lt_of_lt_csSup hMne (show sSup Ms - g / 3 < sSup Ms by linarith)
  have hne' : (needleChords V a d').Nonempty := ⟨0, zero_mem_needleChords hV a d'⟩
  obtain ⟨z, ⟨Pu, Pl, hu, hl, hlev, rfl⟩, hz⟩ :=
    exists_lt_of_lt_csSup hne' (show needleM V a d' - g / 3 < needleM V a d' by linarith)
  refine boxApplies_of_needleSlices V a d d' p p q haa hdd hd'd' had had' (hullComb_of_mem hp)
    (hullComb_of_mem hq) D hD ?_ R hR (needleM V a d)
    (fun P Q hP hQ hPQ => le_needleM V a d p hdd had R hR ⟨P, Q, hP, hQ, hPQ, rfl⟩)
    Pu Pl hu hl hlev ?_
  · rw [hpq, inner_add_right, real_inner_smul_right, haa]; ring
  · linarith

/-- A lower bound for `γ(V)` from one bounded direction `d` (`M(d) ≤ m`) and one chord of length
`h > 0` in a direction `d'`. -/
theorem needleGamma_ge (V : Finset ℝ³) (hV : V.Nonempty) (a o d d' : ℝ³)
    (R : ℝ) (hR : ∀ v ∈ V, ‖(v - o) - ⟪a, v - o⟫ • a‖ ≤ R)
    (hd : d ∈ needleDirs a) (hd' : d' ∈ needleDirs a) (m h : ℝ) (hm : needleM V a d ≤ m)
    (hh : 0 < h) (hch : h ∈ needleChords V a d') : 1 - m / h ≤ needleGamma V a := by
  set Ms := needleM V a '' needleDirs a with hMs
  have hMle : ∀ x ∈ Ms, x ≤ 2 * R := by
    rintro x ⟨d, ⟨hdd, had⟩, rfl⟩
    exact needleM_le V hV a d (needleChords_le V a d o hdd had R hR)
  have hM0 : ∀ x ∈ Ms, 0 ≤ x := by
    rintro x ⟨d, ⟨hdd, had⟩, rfl⟩
    exact le_needleM V a d o hdd had R hR (zero_mem_needleChords hV a d)
  have hI : sInf Ms ≤ m := (csInf_le ⟨0, hM0⟩ ⟨d, hd, rfl⟩).trans hm
  have hI0 : 0 ≤ sInf Ms := le_csInf ⟨_, d, hd, rfl⟩ hM0
  have hS : h ≤ sSup Ms :=
    (le_needleM V a d' o hd'.1 hd'.2 R hR hch).trans (le_csSup ⟨2 * R, hMle⟩ ⟨d', hd', rfl⟩)
  have : sInf Ms / sSup Ms ≤ m / h := div_le_div₀ (hI0.trans hI) hI hh hS
  rw [needleGamma, ← hMs]
  linarith

open Classical in
/-- Satisfiability of `boxApplies_of_needleGamma`: `V = {0, 10e₁, 5e₁ ± e₃, 5e₁ ± e₂/10}`, axis `e₁`,
`p = 0`, `q = 10e₁` (`D = 10`), `R = 1` attained at `v₀ = 5e₁ + e₃`; `M(e₂) ≤ 1/5` and the chord
`2e₃` give `γ ≥ 9/10`, and `R/D = 1/10 < 9/80`. -/
theorem needleGamma_example :
    BoxApplies ({!₂[0, 0, 0], !₂[10, 0, 0], !₂[5, 0, 1], !₂[5, 0, -1], !₂[5, 1/10, 0],
      !₂[5, -1/10, 0]} : Finset ℝ³) := by
  set V : Finset ℝ³ := {!₂[0, 0, 0], !₂[10, 0, 0], !₂[5, 0, 1], !₂[5, 0, -1], !₂[5, 1/10, 0],
      !₂[5, -1/10, 0]} with hVdef
  have hV : V.Nonempty := ⟨!₂[0, 0, 0], by simp [hVdef]⟩
  have hR : ∀ v ∈ V, ‖(v - !₂[0, 0, 0]) - ⟪!₂[1, 0, 0], v - !₂[0, 0, 0]⟫ • !₂[1, 0, 0]‖ ≤ 1 := by
    intro v hv
    simp only [hVdef, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact norm_le_of_inner_self_le _ _ (by norm_num)
        (by norm_num [inner, Fin.sum_univ_three])
  have hd : (!₂[0, 1, 0] : ℝ³) ∈ needleDirs !₂[1, 0, 0] := by
    constructor <;> simp [inner, Fin.sum_univ_three]
  have hd' : (!₂[0, 0, 1] : ℝ³) ∈ needleDirs !₂[1, 0, 0] := by
    constructor <;> simp [inner, Fin.sum_univ_three]
  have hb : ∀ v ∈ V, -1/10 ≤ ⟪(!₂[0, 1, 0] : ℝ³), v⟫ ∧ ⟪(!₂[0, 1, 0] : ℝ³), v⟫ ≤ 1/10 := by
    intro v hv
    simp only [hVdef, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [inner, Fin.sum_univ_three]
  have hm : needleM V !₂[1, 0, 0] !₂[0, 1, 0] ≤ 1/5 := by
    refine needleM_le V hV _ _ ?_
    rintro s ⟨P, Q, hP, hQ, -, rfl⟩
    have h1 := hullComb_inner_bounds hP _ _ _ hb
    have h2 := hullComb_inner_bounds hQ _ _ _ hb
    rw [inner_sub_right]
    linarith [h1.2, h2.1]
  have hch : (2 : ℝ) ∈ needleChords V !₂[1, 0, 0] !₂[0, 0, 1] := by
    refine ⟨!₂[5, 0, 1], !₂[5, 0, -1], hullComb_of_mem (by simp [hVdef]),
      hullComb_of_mem (by simp [hVdef]), ?_, ?_⟩ <;> norm_num [inner, Fin.sum_univ_three]
  have hγ := needleGamma_ge V hV _ _ _ _ 1 hR hd hd' (1/5) 2 hm (by norm_num) hch
  refine boxApplies_of_needleGamma V !₂[1, 0, 0] !₂[0, 0, 0] !₂[10, 0, 0] !₂[5, 0, 1]
    (by simp [inner, Fin.sum_univ_three]) (by simp [hVdef]) (by simp [hVdef]) 10 (by norm_num) ?_
    1 one_pos hR (by simp [hVdef]) ?_ ?_ ?_ ?_
  · ext i; fin_cases i <;> simp
  · rw [EuclideanSpace.norm_eq]
    simp [inner, Fin.sum_univ_three]
  · norm_num [inner, Fin.sum_univ_three]
  · norm_num [inner, Fin.sum_univ_three]
  · linarith

end Minimality

end
