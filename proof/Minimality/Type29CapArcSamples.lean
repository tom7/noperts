module

public import Minimality.Type29CapArc
public import Minimality.GenericAffineSamples
public import Minimality.Type29GA

@[expose] public section

open Finset

namespace Minimality.H29

/-- The samples of `GenericAffineSamples` on the unit arc. -/
noncomputable abbrev capArcSamples (C : Finset ℝ) : Finset ℝ :=
  GenericAffineSamples.samples 0 1 C

theorem capArcSamples_card_le (C : Finset ℝ) :
    (capArcSamples C).card ≤ 2 * C.card + 4 :=
  GenericAffineSamples.samples_card_le 0 1 C

theorem capArcSamples_cover (C : Finset ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s ∈ capArcSamples C, s ∈ Set.Icc (0 : ℝ) 1 ∧
      (s = t ∨ ∀ z ∈ C, (z < s ∧ z < t) ∨ (s < z ∧ t < z)) :=
  GenericAffineSamples.samples_cover C ht

/-- The projected orientations of all twenty unordered triples are
represented by at most forty-four sample parameters. -/
theorem capArcOrientationSamples_card_le (x : Fin 6 → ℝ³) (u v : ℝ³) :
    (capArcSamples (capArcCuts x u v)).card ≤ 44 := by
  have h := capArcSamples_card_le (capArcCuts x u v)
  have hc := capArcCuts_card_le x u v
  omega

theorem capArcOrientationSamples_cover (x : Fin 6 → ℝ³) (u v : ℝ³) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s ∈ capArcSamples (capArcCuts x u v), s ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ i j k : Fin 6, i < j → j < k →
        (0 < capArcOrient x (capArcView u v s) (i,j,k) ↔
          0 < capArcOrient x (capArcView u v t) (i,j,k)) ∧
        (capArcOrient x (capArcView u v s) (i,j,k) < 0 ↔
          capArcOrient x (capArcView u v t) (i,j,k) < 0) := by
  obtain ⟨s, hs, hsI, hcut⟩ := capArcSamples_cover (capArcCuts x u v) ht
  refine ⟨s, hs, hsI, fun i j k hij hjk => ?_⟩
  rcases hcut with rfl | hcut
  · simp
  rcases le_total s t with h | h
  · exact capArcOrient_signStable x u v hij hjk h
      (fun z hz => (hcut z hz).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
  · have hh := capArcOrient_signStable x u v hij hjk h
      (fun z hz => (hcut z hz).elim (fun h => Or.inl h.2) (fun h => Or.inr h.1))
    exact ⟨hh.1.symm, hh.2.symm⟩

/-- Nonconstant rows are cut at their unique zero. Each row is a
pair of intercept and slope. -/
noncomputable abbrev capAffineCuts (R : Finset (ℝ × ℝ)) : Finset ℝ :=
  GenericAffineSamples.affineCuts R

theorem capAffineSamples_card_le (R : Finset (ℝ × ℝ)) :
    (capArcSamples (capAffineCuts R)).card ≤ 2 * R.card + 4 :=
  GenericAffineSamples.affineSamples_card_le 0 1 R

/-- The sample set realizes every affine sign pattern on the closed arc,
including equalities at cut points and rows that vanish identically. -/
theorem capAffineSamples_cover (R : Finset (ℝ × ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s ∈ capArcSamples (capAffineCuts R), s ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ r ∈ R, (0 < r.1 + r.2 * s ↔ 0 < r.1 + r.2 * t) ∧
        (r.1 + r.2 * s < 0 ↔ r.1 + r.2 * t < 0) :=
  GenericAffineSamples.affineSamples_cover R ht

end Minimality.H29

open scoped RealInnerProductSpace

namespace Minimality.H21

/-- A fixed cycle's robust depth test is decided by sampling all pairwise
depth differences. Samples at cuts retain exact depth ties. -/
theorem robUni_affineSamples {k : ℕ} [NeZero k] (a b : ZMod k → ℝ) (extra : Finset (ℝ × ℝ))
    {lo hi t : ℝ} (ht : t ∈ Set.Icc lo hi) :
    let rows := extra ∪ Finset.univ.image (fun ij : ZMod k × ZMod k =>
      (a ij.1 - a ij.2, b ij.1 - b ij.2))
    ∃ s ∈ GenericAffineSamples.samples lo hi (GenericAffineSamples.affineCuts rows),
      s ∈ Set.Icc lo hi ∧
        (∀ r ∈ extra, (0 < r.1 + r.2*s ↔ 0 < r.1 + r.2*t) ∧
          (r.1 + r.2*s < 0 ↔ r.1 + r.2*t < 0)) ∧
        (RobUni (fun i => a i + b i*s) ↔ RobUni (fun i => a i + b i*t)) := by
  classical
  let rows := extra ∪ Finset.univ.image (fun ij : ZMod k × ZMod k =>
    (a ij.1 - a ij.2, b ij.1 - b ij.2))
  obtain ⟨s, hs, hsI, he⟩ := GenericAffineSamples.affineSamples_cover rows ht
  have hcmp (i j : ZMod k) :
      a i + b i*s ≤ a j + b j*s ↔ a i + b i*t ≤ a j + b j*t := by
    have hm : (a i-a j,b i-b j) ∈ rows := mem_union_right _ (mem_image_of_mem _ (mem_univ (i,j)))
    have hpos := (he _ hm).1
    change (0 < (a i-a j)+(b i-b j)*s ↔ 0 < (a i-a j)+(b i-b j)*t) at hpos
    rw [← not_lt, ← not_lt]
    constructor
    · intro h hlt
      exact h (by linarith only [hpos.mpr (by linarith only [hlt])])
    · intro h hlt
      exact h (by linarith only [hpos.mp (by linarith only [hlt])])
  refine ⟨s, hs, hsI, fun r hr => he r (mem_union_left _ hr), ?_⟩
  unfold RobUni
  simp only [← hcmp]

/-- The facet-facing and robust-depth tests for a fixed lex silhouette
are simultaneously preserved at an adaptive sample. A fixed tilt is
retained, including at points where a primary facing vanishes. -/
theorem lexSilhouette_affineSamples {n m k : ℕ} [NeZero k]
    {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (c : ZMod k → Fin n) (pat : Fin m → Bool)
    (u v tilt : ℝ³) {lo hi t : ℝ} (ht : t ∈ Set.Icc lo hi)
    (hf : S0xFacOK F pat (u + t • v) tilt)
    (hd : RobUni (fun i => ⟪x (c i), u + t • v⟫)) :
    let a := fun i => ⟪x (c i), u⟫
    let b := fun i => ⟪x (c i), v⟫
    let fac := Finset.univ.image (fun j => (⟪F.N j,u⟫, ⟪F.N j,v⟫))
    let rows := fac ∪ Finset.univ.image (fun ij : ZMod k × ZMod k =>
      (a ij.1-a ij.2, b ij.1-b ij.2))
    ∃ s ∈ GenericAffineSamples.samples lo hi (GenericAffineSamples.affineCuts rows),
      s ∈ Set.Icc lo hi ∧ S0xFacOK F pat (u + s • v) tilt ∧
        RobUni (fun i => ⟪x (c i), u + s • v⟫) := by
  classical
  let fac := Finset.univ.image (fun j => (⟪F.N j,u⟫, ⟪F.N j,v⟫))
  simp only [inner_add_right, real_inner_smul_right, mul_comm t] at hd
  obtain ⟨s, hs, hsI, he, hr⟩ := robUni_affineSamples
    (fun i => ⟪x (c i), u⟫) (fun i => ⟪x (c i), v⟫) fac ht
  refine ⟨s, hs, hsI, ?_, ?_⟩
  · intro j
    have hm : (⟪F.N j,u⟫, ⟪F.N j,v⟫) ∈ fac := mem_image_of_mem _ (mem_univ j)
    obtain ⟨hp, hn⟩ := he _ hm
    change (0 < ⟪F.N j,u⟫ + ⟪F.N j,v⟫*s ↔ 0 < ⟪F.N j,u⟫ + ⟪F.N j,v⟫*t) at hp
    change (⟪F.N j,u⟫ + ⟪F.N j,v⟫*s < 0 ↔ ⟪F.N j,u⟫ + ⟪F.N j,v⟫*t < 0) at hn
    have hz : ⟪F.N j,u⟫ + ⟪F.N j,v⟫*t = 0 →
        ⟪F.N j,u⟫ + ⟪F.N j,v⟫*s = 0 := by
      intro h0
      apply le_antisymm
      · exact le_of_not_gt fun h' => h0.not_gt (hp.mp h')
      · exact le_of_not_gt fun h' => h0.not_lt (hn.mp h')
    have htj := hf j
    simp only [inner_add_right, real_inner_smul_right, mul_comm t] at htj
    simp only [inner_add_right, real_inner_smul_right, mul_comm s]
    constructor
    · intro hj
      rcases htj.1 hj with hh | ⟨hh, hv⟩
      · exact Or.inl (hp.mpr hh)
      · exact Or.inr ⟨hz hh, hv⟩
    · intro hj
      rcases htj.2 hj with hh | ⟨hh, hv⟩
      · exact Or.inl (neg_pos.mpr (hn.mpr (neg_pos.mp hh)))
      · exact Or.inr ⟨neg_eq_zero.mpr (hz (neg_eq_zero.mp hh)), hv⟩
  · simpa only [inner_add_right, real_inner_smul_right, mul_comm s] using hr.mpr hd

#print axioms lexSilhouette_affineSamples

end Minimality.H21

open Filter
open scoped Topology

namespace Minimality.H21

/-- Positive leading coefficients control a depth row under positive
transverse rescaling, even when the constant or linear term vanishes. -/
theorem eventually_pos_quadratic_of_leading {a b c : ℝ}
    (h : 0 < a ∨ (a = 0 ∧ (0 < b ∨ (b = 0 ∧ 0 < c)))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε*b + ε^2*c := by
  rcases h with ha | ⟨rfl, hb | ⟨rfl, hc⟩⟩
  · exact Minimality.Split.HEL.ev_pos_of_cont
      (g := fun ε : ℝ => a + ε*b + ε^2*c) (by fun_prop) (by simpa)
  · have hpos := Minimality.Split.HEL.ev_pos_of_cont
      (g := fun ε : ℝ => b + ε*c) (by fun_prop) (by simpa)
    filter_upwards [self_mem_nhdsWithin, hpos] with ε hε he
    have h' : 0 < ε*(b + ε*c) := mul_pos hε he
    nlinarith only [h']
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have h' := mul_pos (pow_pos hε 2) hc
    simpa using h'

/-- A robust reference order certified by the first nonzero coefficients
persists along the entire sufficiently small positive scaling interval. -/
theorem robUni_eventually_quadratic {k : ℕ} [NeZero k]
    (a b c ref : ZMod k → ℝ) (href : RobUni ref)
    (h : ∀ i j, ref i < ref j →
      (0 < a j-a i ∨ (a j=a i ∧ (0 < b j-b i ∨ (b j=b i ∧ 0 < c j-c i))))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), RobUni (fun i => a i + ε*b i + ε^2*c i) := by
  have hrow (i j : ZMod k) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ref i < ref j →
      a i + ε*b i + ε^2*c i < a j + ε*b j + ε^2*c j := by
    by_cases hij : ref i < ref j
    · have hp := eventually_pos_quadratic_of_leading
        (a := a j-a i) (b := b j-b i) (c := c j-c i)
        (by simpa only [sub_eq_zero] using h i j hij)
      filter_upwards [hp] with ε he _
      linarith only [he]
    · exact Eventually.of_forall fun _ hn => (hij hn).elim
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => hrow i j] with ε he
  have hc (i j : ZMod k)
      (hle : a i + ε*b i + ε^2*c i ≤ a j + ε*b j + ε^2*c j) : ref i ≤ ref j :=
    le_of_not_gt fun hlt => (he j i hlt).not_ge hle
  intro B d e f hd hde hef hf ⟨h1,h2,h3,h4⟩
  exact href B d e f hd hde hef hf ⟨hc _ _ h1, hc _ _ h2, hc _ _ h3, hc _ _ h4⟩

#print axioms robUni_eventually_quadratic

#print axioms eventually_pos_quadratic_of_leading

end Minimality.H21

namespace Minimality.H29

/-- Two bounded affine charts cover every projective direction in the
span of the two facet edges. The scale may reverse the view. -/
theorem facet023_twoCharts {x : Fin 7 → ℝ³} {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    let p := x 2 - x 0
    let q := x 3 - x 0
    ∃ s : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∃ r : ℝ, r ≠ 0 ∧
        (a • p + b • q = r • (p + s • q) ∨
         a • p + b • q = r • (q + s • p)) := by
  let p := x 2-x 0
  let q := x 3-x 0
  rcases le_total |b| |a| with h | h
  · have ha : a ≠ 0 := by
      intro he
      have hb : b = 0 := abs_eq_zero.mp (le_antisymm (by simpa [he] using h) (abs_nonneg _))
      exact hab.elim (fun hn => hn he) (fun hn => hn hb)
    have hs : |b/a| ≤ 1 := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr ha), one_mul]
      exact h
    refine ⟨b/a, abs_le.mp hs, a, ha, Or.inl ?_⟩
    rw [smul_add, smul_smul, mul_comm a (b/a), div_mul_cancel₀ _ ha]
  · have hb : b ≠ 0 := by
      intro he
      have ha : a = 0 := abs_eq_zero.mp (le_antisymm (by simpa [he] using h) (abs_nonneg _))
      exact hab.elim (fun hn => hn ha) (fun hn => hn he)
    have hs : |a/b| ≤ 1 := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hb), one_mul]
      exact h
    refine ⟨a/b, abs_le.mp hs, b, hb, Or.inr ?_⟩
    rw [smul_add, smul_smul, mul_comm b (a/b), div_mul_cancel₀ _ hb, add_comm]

#print axioms facet023_twoCharts

end Minimality.H29
