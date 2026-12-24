module

public import Simplicial.SignsCert
public import Minimality.Classify
public import Mathlib.Analysis.Convex.KreinMilman

@[expose] public section

/-!
# Classification of the simplicial 7-vertex solids

`exists_simplicialType`: seven points in convex position whose hull is a solid without a facet of
four or more points can be labelled `x 0, …, x 6` so that `x` or its mirror image is in the
normal form of one of the five types of `Simplicial/Types.lean`.

The proof follows `Minimality/Classify.lean`, with a triangle in place of the quadrilateral:
* `exists_facet`: the solid has a facet (an extreme point of the polar body), here a triangle;
  it gets the labels `0, 1, 2` (`exists_labelling`);
* `Geo y` collects the geometry used, and `hyps_of_geo` turns it into sign conditions
  (`Hyps`), for a relabelling with lexicographically least signs;
* the certificate `cert` gives the type (`cert_ok`, `check_sound`).
-/

namespace Simplicial

open Minimality Minimality.Classify
open scoped RealInnerProductSpace

/-! ### Signs of labelled points (as in `Minimality/Classify.lean`) -/

/-- `D` is alternating: permuting the arguments multiplies it by the sign. -/
theorem D_perm (y : Fin 7 → ℝ³) (p : (Fin 4 × Fin 4 × Fin 4 × Fin 4) × SignType)
    (hp : p ∈ permTable) (t : Fin 7 × Fin 7 × Fin 7 × Fin 7) :
    D y (tget t p.1.1) (tget t p.1.2.1) (tget t p.1.2.2.1) (tget t p.1.2.2.2) =
      (p.2 : ℝ) * D y t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  simp only [permTable, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | (simp [tget, D, det4_eq]; done) | (simp [tget, D, det4_eq]; ring)


/-- The determinant of a tuple is `±` that of its sorted 4-set, `0` at a repeated point. -/
theorem D_lookup (y : Fin 7 → ℝ³) (a b c d : Fin 7) :
    D y a b c d = ((lookup a b c d).2 : ℝ) *
      D y (Classify.quad (lookup a b c d).1).1 (Classify.quad (lookup a b c d).1).2.1
        (Classify.quad (lookup a b c d).1).2.2.1 (Classify.quad (lookup a b c d).1).2.2.2 := by
  have h := lookupOK_all a b c d
  simp only [lookupOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  generalize lookup a b c d = r at h ⊢
  rcases h with ⟨h0, hrep⟩ | ⟨p, hp, ⟨⟨⟨⟨he, ha⟩, hb⟩, hc⟩, hd⟩⟩
  · rw [h0]
    simp only [SignType.zero_eq_zero, SignType.coe_zero, zero_mul]
    rcases hrep with (((((h | h) | h) | h) | h) | h) <;> subst h <;>
      first | (simp [D, det4_eq]; done) | (simp [D, det4_eq]; ring)
  · subst ha hb hc hd
    rw [D_perm y p hp, he]


theorem sign_coe_signType (e : SignType) : SignType.sign (e : ℝ) = e := by
  cases e <;> simp


/-- The sign of any 4-tuple under `sig y` is `ν` times the sign of its determinant. -/
theorem fsg_sig (y : Fin 7 → ℝ³) (a b c d : Fin 7) :
    fsg (sig y) a b c d = nu y * SignType.sign (D y a b c d) := by
  rw [fsg, sig, D_lookup y a b c d, sign_mul, sign_coe_signType, mul_left_comm]


theorem mul_self_of_ne_zero {n : SignType} (hn : n ≠ 0) : n * n = 1 := by
  cases n <;> first | decide | exact (hn rfl).elim


theorem mul_mul_cancel {n : SignType} (hn : n ≠ 0) (a b : SignType) : n * a * (n * b) = a * b := by
  cases n <;> cases a <;> cases b <;> first | decide | exact (hn rfl).elim


theorem mul_cancel_left' {n : SignType} (hn : n ≠ 0) {a b : SignType} (h : n * a = n * b) :
    a = b := by
  have := congrArg (n * ·) h
  simp only [← mul_assoc, mul_self_of_ne_zero hn, one_mul] at this
  exact this


/-! ### Sign lemmas -/

theorem sign_trich (u : ℝ) : (u < 0 ∧ SignType.sign u = -1) ∨ (u = 0 ∧ SignType.sign u = 0) ∨
    (0 < u ∧ SignType.sign u = 1) := by
  rcases lt_trichotomy u 0 with h | h | h
  · exact Or.inl ⟨h, sign_neg h⟩
  · exact Or.inr (Or.inl ⟨h, by rw [h, sign_zero]⟩)
  · exact Or.inr (Or.inr ⟨h, sign_pos h⟩)


/-- The signs of three reals with sum `0`. -/
theorem viol3_sum {u v w : ℝ} (h : u + v + w = 0) :
    viol3 (SignType.sign u) (SignType.sign v) (SignType.sign w) = false := by
  rcases sign_trich u with ⟨hu, su⟩ | ⟨hu, su⟩ | ⟨hu, su⟩ <;>
  rcases sign_trich v with ⟨hv, sv⟩ | ⟨hv, sv⟩ | ⟨hv, sv⟩ <;>
  rcases sign_trich w with ⟨hw, sw⟩ | ⟨hw, sw⟩ | ⟨hw, sw⟩ <;>
  rw [su, sv, sw] <;> first | decide | (exfalso; linarith)


theorem div_nonneg_of_sign {u w : ℝ} (hw : w ≠ 0)
    (h : SignType.sign u = 0 ∨ SignType.sign u = SignType.sign w) : 0 ≤ u / w := by
  rcases sign_trich w with ⟨hw', sw⟩ | ⟨hw', sw⟩ | ⟨hw', sw⟩
  · rcases sign_trich u with ⟨hu, su⟩ | ⟨hu, su⟩ | ⟨hu, su⟩
    · exact div_nonneg_of_nonpos hu.le hw'.le
    · rw [hu, zero_div]
    · rw [su, sw] at h; exact absurd h (by decide)
  · exact absurd hw' hw
  · rcases sign_trich u with ⟨hu, su⟩ | ⟨hu, su⟩ | ⟨hu, su⟩
    · rw [su, sw] at h; exact absurd h (by decide)
    · rw [hu, zero_div]
    · exact (div_pos hu hw').le


/-! ### Facets -/

/-- A solid does not lie in a plane. -/
theorem flat_false {V : Finset ℝ³} (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    {N : ℝ³} (hN : N ≠ 0) {c : ℝ} (h : ∀ v ∈ V, ⟪N, v⟫ = c) : False := by
  have hsub : convexHull ℝ (V : Set ℝ³) ⊆ {z | ⟪N, z⟫ = c} :=
    convexHull_min (fun v hv => h v (Finset.mem_coe.mp hv))
      (convex_hyperplane (IsLinearMap.mk (fun a b => inner_add_right N a b)
        (fun a b => by rw [inner_smul_right, smul_eq_mul])) c)
  obtain ⟨q, hq⟩ := hsol
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  have hNn : 0 < ‖N‖ := norm_pos_iff.mpr hN
  have hmem : q + (r / 2 / ‖N‖) • N ∈ Metric.ball q r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hNn.ne']
    linarith
  have h1 : ⟪N, q + (r / 2 / ‖N‖) • N⟫ = c := hsub (interior_subset (hball hmem))
  have h2 : ⟪N, q⟫ = c := hsub (interior_subset hq)
  rw [inner_add_right, inner_smul_right, h2] at h1
  have h3 : 0 < r / 2 / ‖N‖ * ⟪N, N⟫ := mul_pos (by positivity) (real_inner_self_pos.mpr hN)
  linarith

/-- Fewer than three vectors have a common orthogonal direction. -/
theorem exists_orthogonal (T : Finset ℝ³) (hT : T.card < 3) :
    ∃ d : ℝ³, d ≠ 0 ∧ ∀ v ∈ T, ⟪d, v⟫ = 0 := by
  have hK : Submodule.span ℝ (T : Set ℝ³) ≠ ⊤ := by
    intro hK
    have h1 := finrank_span_finset_le_card (R := ℝ) T
    unfold Set.finrank at h1
    rw [hK, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨d, hd, hd0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot fun h0 => hK (Submodule.orthogonal_eq_bot_iff.mp h0)
  exact ⟨d, hd0, fun v hv =>
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Finset.mem_coe.mpr hv)) hd⟩

/-- Finitely many bounds `a v ≤ 1` survive a small move in the directions `± b`, if `b` vanishes
where the bound is attained. -/
theorem exists_small_move {ι : Type*} (V : Finset ι) (a b : ι → ℝ) (ha : ∀ v ∈ V, a v ≤ 1)
    (hb : ∀ v ∈ V, a v = 1 → b v = 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ v ∈ V, a v + e * b v ≤ 1 ∧ a v - e * b v ≤ 1 := by
  have hev : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ v ∈ V,
      a v + e * b v ≤ 1 ∧ a v - e * b v ≤ 1 := by
    rw [Finset.eventually_all]
    intro v hv
    rcases (ha v hv).eq_or_lt with h | h
    · refine Filter.Eventually.of_forall fun e => ?_
      rw [hb v hv h, h]
      simp
    · apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      have l1 := (show Continuous fun e : ℝ => a v + e * b v by fun_prop).tendsto 0
      have l2 := (show Continuous fun e : ℝ => a v - e * b v by fun_prop).tendsto 0
      simp only [zero_mul, add_zero, sub_zero] at l1 l2
      exact ((l1.eventually_lt_const h).and (l2.eventually_lt_const h)).mono
        fun e he => ⟨he.1.le, he.2.le⟩
  obtain ⟨e, he, he0⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨e, he0, he⟩

/-- **A solid has a facet** with at least three points: an extreme point of the polar body. -/
theorem exists_facet (V : Finset ℝ³) (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) :
    ∃ F : Finset ℝ³, F ⊂ V ∧ 3 ≤ F.card ∧ IsFacet V F := by
  classical
  have hsol' := hsol
  obtain ⟨p, hp⟩ := hsol'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  set P : Set ℝ³ := {n | ∀ v ∈ V, ⟪n, v - p⟫ ≤ 1} with hP
  have hclosed : IsClosed P := by
    have : P = ⋂ v ∈ V, {n : ℝ³ | ⟪n, v - p⟫ ≤ 1} := by ext n; simp [hP]
    rw [this]
    exact isClosed_biInter fun v _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hhull : ∀ n ∈ P, ∀ z ∈ convexHull ℝ (V : Set ℝ³), ⟪n, z⟫ ≤ 1 + ⟪n, p⟫ := by
    intro n hn z hz
    refine convexHull_min (t := {z | ⟪n, z⟫ ≤ 1 + ⟪n, p⟫}) (fun v hv => ?_)
      (convex_halfSpace_le (IsLinearMap.mk (fun a b => inner_add_right n a b)
        (fun a b => by rw [inner_smul_right, smul_eq_mul])) _) hz
    have := hn v (Finset.mem_coe.mp hv)
    rw [inner_sub_right] at this
    simp only [Set.mem_ofPred_eq]
    linarith
  have hbdd : Bornology.IsBounded P := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ³)) (r := 2 / r)).subset fun n hn => ?_
    rw [mem_closedBall_zero_iff]
    rcases eq_or_ne n 0 with rfl | h0
    · rw [norm_zero]; positivity
    have hnn : 0 < ‖n‖ := norm_pos_iff.mpr h0
    have hmem : p + (r / 2 / ‖n‖) • n ∈ Metric.ball p r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hnn.ne']
      linarith
    have h1 := hhull n hn _ (interior_subset (hball hmem))
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have h2 : r / 2 / ‖n‖ * ‖n‖ ^ 2 = r / 2 * ‖n‖ := by field_simp
    rw [h2] at h1
    rw [le_div_iff₀ hr]
    linarith
  have hne : P.Nonempty := ⟨0, fun v _ => by rw [inner_zero_left]; exact zero_le_one⟩
  obtain ⟨n, hn⟩ := IsCompact.extremePoints_nonempty (Metric.isCompact_of_isClosed_isBounded hclosed hbdd)
    hne
  have hnP : n ∈ P := hn.1
  set T := V.filter (fun v => ⟪n, v - p⟫ = 1) with hT
  have hTV : T ⊆ V := Finset.filter_subset _ _
  have hcard : 3 ≤ T.card := by
    by_contra hlt
    -- a direction orthogonal to the tight points
    obtain ⟨d, hd0, hd⟩ := exists_orthogonal (T.image fun v => v - p)
      (lt_of_le_of_lt Finset.card_image_le (not_le.mp hlt))
    have hdT : ∀ v ∈ T, ⟪d, v - p⟫ = 0 := fun v hv => hd _ (Finset.mem_image_of_mem _ hv)
    obtain ⟨e, he0, he⟩ := exists_small_move V (fun v => ⟪n, v - p⟫) (fun v => ⟪d, v - p⟫) hnP
      (fun v hv h => hdT v (Finset.mem_filter.mpr ⟨hv, h⟩))
    have hseg : n ∈ openSegment ℝ (n + e • d) (n - e • d) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have h1 : n + e • d ∈ P := fun v hv => by
      rw [inner_add_left, real_inner_smul_left]; exact (he v hv).1
    have h2 : n - e • d ∈ P := fun v hv => by
      rw [inner_sub_left, real_inner_smul_left]; exact (he v hv).2
    have heq := hn.2 h1 h2 hseg
    have : e • d = 0 := by simpa using heq
    exact (smul_ne_zero he0.ne' hd0) this
  have hn0 : n ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have := (Finset.mem_filter.mp hv).2
    rw [inner_zero_left] at this
    exact zero_ne_one this
  refine ⟨T, (Finset.ssubset_iff_subset_ne.mpr ⟨hTV, fun hE => ?_⟩), hcard, ?_⟩
  · refine flat_false hsol hn0 (c := 1 + ⟪n, p⟫) fun v hv => ?_
    have := (Finset.mem_filter.mp (hE.symm ▸ hv : v ∈ T)).2
    rw [inner_sub_right] at this
    linarith
  · have happ : ∀ z, (affOf 1 n p - AffineMap.const ℝ ℝ³ (1 : ℝ)) z = ⟪n, z - p⟫ - 1 := fun z => by
      change 1 * ⟪n, z - p⟫ - 1 = _
      rw [one_mul]
    refine ⟨affOf 1 n p - AffineMap.const ℝ ℝ³ (1 : ℝ), fun v hv => ?_, fun v hv hvT => ?_⟩
    · rw [happ, (Finset.mem_filter.mp hv).2, sub_self]
    · rw [happ]
      have := lt_of_le_of_ne (hnP v hv) fun h => hvT (Finset.mem_filter.mpr ⟨hv, h⟩)
      linarith

/-! ### The geometric hypotheses -/

/-- The geometry of a labelling used by the classification. -/
structure Geo (y : Fin 7 → ℝ³) : Prop where
  inj : Function.Injective y
  facet : ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i : Fin 7, (i.val < 3 → φ (y i) = 0) ∧ (3 ≤ i.val → φ (y i) < 0)
  ncol : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c → cross (y b - y a) (y c - y a) ≠ 0
  hull : ∀ (v : Fin 7) (S : Finset (Fin 7)), v ∉ S →
    y v ∉ convexHull ℝ ((S.image y : Finset ℝ³) : Set ℝ³)
  /-- No plane through four of the points has all the others weakly on one side. -/
  simp : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c → ∀ s : SignType,
    (∀ l, SignType.sign (D y a b c l) = 0 ∨ SignType.sign (D y a b c l) = s) →
    ∀ l, l ≠ a → l ≠ b → l ≠ c → D y a b c l ≠ 0

/-- Relabelling by a permutation preserving `{0,1,2}` keeps the hypotheses. -/
theorem Geo.comp {y : Fin 7 → ℝ³} (hG : Geo y) {h : Fin 7 → Fin 7} (hh : Function.Bijective h)
    (hq : ∀ i, (h i).val < 3 ↔ i.val < 3) : Geo (y ∘ h) where
  inj := hG.inj.comp hh.1
  facet := by
    obtain ⟨φ, hφ⟩ := hG.facet
    exact ⟨φ, fun i => ⟨fun hi => (hφ (h i)).1 ((hq i).2 hi),
      fun hi => (hφ (h i)).2 (by have := (hq i).1; omega)⟩⟩
  ncol a b c hab hac hbc := hG.ncol (h a) (h b) (h c) (hh.1.ne hab) (hh.1.ne hac) (hh.1.ne hbc)
  hull v S hv := by
    rw [← Finset.image_image]
    exact hG.hull (h v) (S.image h) (fun hm => hv (hh.1.mem_finset_image.mp hm))
  simp a b c hab hac hbc s hs l hla hlb hlc :=
    hG.simp (h a) (h b) (h c) (hh.1.ne hab) (hh.1.ne hac) (hh.1.ne hbc) s
      (fun m => by obtain ⟨m, rfl⟩ := hh.2 m; exact hs m) (h l) (hh.1.ne hla) (hh.1.ne hlb)
      (hh.1.ne hlc)

/-- The facet `{0,1,2,3}` in signs: for a triple `abc` of it, `det4 (a,b,c,·)` vanishes on the
facet and has one nonzero sign at the other points. -/
theorem facet_det4 {y : Fin 7 → ℝ³} (hG : Geo y) {a b c : Fin 7} (ha : a.val < 3)
    (hb : b.val < 3) (hc : c.val < 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ s : SignType, s ≠ 0 ∧ (∀ l : Fin 7, 3 ≤ l.val → SignType.sign (D y a b c l) = s) ∧
      ∀ d : Fin 7, d.val < 3 → D y a b c d = 0 := by
  obtain ⟨φ, hφ⟩ := hG.facet
  obtain ⟨L, hL⟩ := exists_normal_of_affine φ
  set n := cross (y b - y a) (y c - y a) with hn
  have hn0 : n ≠ 0 := hG.ncol a b c hab hac hbc
  have hnn : 0 < ⟪n, n⟫ := real_inner_self_pos.mpr hn0
  have hu : ⟪L, y b - y a⟫ = 0 := by rw [← hL, (hφ b).1 hb, (hφ a).1 ha, sub_zero]
  have hv : ⟪L, y c - y a⟫ = 0 := by rw [← hL, (hφ c).1 hc, (hφ a).1 ha, sub_zero]
  -- `φ · |n|² = ⟪L, n⟫ · det4 (a, b, c, ·)`
  have key : ∀ z : Fin 7, φ (y z) * ⟪n, n⟫ = ⟪L, n⟫ * D y a b c z := by
    intro z
    have hz : φ (y z) = ⟪L, y z - y a⟫ := by rw [← hL, (hφ a).1 ha, sub_zero]
    have := lagrange L (y b - y a) (y c - y a) (y z - y a)
    rw [hu, hv, zero_mul, zero_mul, sub_zero] at this
    rw [hz, D, det4, ← hn]
    linarith
  have h4 : (3 : Fin 7).val = 3 := rfl
  have hLn : ⟪L, n⟫ ≠ 0 := by
    intro h0
    have := key 3
    rw [h0, zero_mul] at this
    have h1 := (hφ 3).2 (by rw [h4])
    nlinarith
  refine ⟨-SignType.sign ⟪L, n⟫, ?_, fun l hl => ?_, fun d hd => ?_⟩
  · simpa using hLn
  · have hk := key l
    have hlt : ⟪L, n⟫ * D y a b c l < 0 := by
      rw [← hk]; exact mul_neg_of_neg_of_pos ((hφ l).2 hl) hnn
    rcases sign_trich ⟪L, n⟫ with ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩
    · rw [s1, sign_pos (pos_of_mul_neg_right hlt h1.le)]; decide
    · exact absurd h1 hLn
    · rw [s1, sign_neg (neg_of_mul_neg_right hlt h1.le)]
  · have hk := key d
    rw [(hφ d).1 hd, zero_mul] at hk
    exact (mul_eq_zero.mp hk.symm).resolve_left hLn


theorem nu_ne_zero {y : Fin 7 → ℝ³} (hG : Geo y) : nu y ≠ 0 := by
  obtain ⟨s, hs, hl, -⟩ := facet_det4 hG (a := 0) (b := 1) (c := 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [nu, hl 4 (by decide)]
  exact hs


/-- The Grassmann–Plücker relations in sign form. -/
theorem gp_of_geo (y : Fin 7 → ℝ³) (hn : nu y ≠ 0) (x z a b c d : Fin 7) :
    gpV (sig y) x z a b c d = false := by
  simp only [gpV, fsg_sig, mul_mul_cancel hn, ← sign_mul, ← Left.sign_neg]
  exact viol3_sum (det4_gp y x z a b c d)


/-- Convex position in sign form: no point in a tetrahedron of four others (Cramer). -/
theorem tet_of_geo {y : Fin 7 → ℝ³} (hG : Geo y) (v a b c d : Fin 7) (hva : v ≠ a) (hvb : v ≠ b)
    (hvc : v ≠ c) (hvd : v ≠ d) :
    tetV (fsg (sig y) a b c d) (fsg (sig y) v b c d) (fsg (sig y) a v c d) (fsg (sig y) a b v d)
      (fsg (sig y) a b c v) = false := by
  have hn := nu_ne_zero hG
  by_contra hne
  rw [Bool.not_eq_false] at hne
  simp only [tetV, fsg_sig, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at hne
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hne
  -- the weights are nonnegative
  set D0 := D y a b c d
  have hD0 : D0 ≠ 0 := by
    intro h; apply h0; rw [h, sign_zero, mul_zero]; rfl
  have hw : ∀ u : ℝ, (nu y * SignType.sign u = 0 ∨
      nu y * SignType.sign u = nu y * SignType.sign D0) → 0 ≤ u / D0 := by
    intro u hu
    refine div_nonneg_of_sign hD0 ?_
    rcases hu with hu | hu
    · left
      rcases mul_eq_zero.mp hu with h | h
      · exact absurd h hn
      · exact h
    · exact Or.inr (mul_cancel_left' hn hu)
  -- `y v` is in the hull of `y a, y b, y c, y d`
  apply hG.hull v {a, b, c, d} (by simp [hva, hvb, hvc, hvd])
  have hsum := det4_sum y v a b c d
  have hpt : y v = ∑ i : Fin 4, (![D y v b c d / D0, D y a v c d / D0, D y a b v d / D0,
      D y a b c v / D0] i) • (![y a, y b, y c, y d] i) := by
    ext k
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linarith [det4_cramer y v a b c d k]
  rw [hpt]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ (fun i _ => ?_)
  · fin_cases i
    · exact hw _ h1
    · exact hw _ h2
    · exact hw _ h3
    · exact hw _ h4
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    linarith
  · apply subset_convexHull
    fin_cases i <;> simp


/-- The sign vector of a relabelling `y ∘ h` is `act (sig y) h`. -/
theorem sig_comp {y : Fin 7 → ℝ³} (hn : nu y ≠ 0) (h : Fin 7 → Fin 7) :
    sig (y ∘ h) = act (sig y) h := by
  funext i
  rw [act, fsg_sig, fsg_sig, mul_mul_cancel hn]
  rfl


theorem affOf_apply (c : ℝ) (N p z : ℝ³) : affOf c N p z = c * ⟪N, z - p⟫ := rfl


/-- The relabellings preserving `{0,1,2}`. -/
def fixT : Finset (Equiv.Perm (Fin 7)) :=
  Finset.univ.filter fun h => ∀ i, (h i).val < 3 ↔ i.val < 3

/-- Some relabelling preserving `{0,1,2}` has lexicographically least signs: its sign vector
satisfies all of `Hyps`. -/
theorem exists_canonical {x : Fin 7 → ℝ³} (hG : Geo x) :
    ∃ g ∈ fixT, Geo (x ∘ g) ∧ Hyps (sig (x ∘ g)) := by
  obtain ⟨g, hg, hmin⟩ := fixT.exists_min_image (fun g => lexOrd.map (sig (x ∘ g)))
    ⟨1, by simp [fixT]⟩
  have hgq : ∀ i, (g i).val < 3 ↔ i.val < 3 := (Finset.mem_filter.mp hg).2
  have hGy : Geo (x ∘ g) := hG.comp g.bijective hgq
  refine ⟨g, hg, hGy, ?_⟩
  have hn := nu_ne_zero hGy
  obtain ⟨s012, -, h012, -⟩ := facet_det4 hGy (a := 0) (b := 1) (c := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨gp_of_geo _ hn, tet_of_geo hGy, fun l hl => ?_, ?_, ?_⟩
  · rw [fsg_sig, h012 l hl, ← h012 4 (by decide), ← nu, mul_self_of_ne_zero hn]; rfl
  · intro a b c hab hac hbc s hs l hla hlb hlc h0
    refine hGy.simp a b c hab hac hbc (nu (x ∘ g) * s) (fun m => ?_) l hla hlb hlc ?_
    · rcases hs m with h | h <;> rw [fsg_sig] at h
      · exact Or.inl ((mul_eq_zero.mp h).resolve_left hn)
      · exact Or.inr (by rw [← h, ← mul_assoc, mul_self_of_ne_zero hn, one_mul])
    · rw [fsg_sig] at h0
      exact sign_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hn)
  · intro h hh hq hlt
    have hbij := (Finite.injective_iff_bijective).mp hh
    set e := Equiv.ofBijective h hbij
    have hge : g * e ∈ fixT := by
      simp only [fixT, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
        Function.comp_apply]
      intro i
      rw [hgq, Equiv.ofBijective_apply, hq]
    have hle := hmin (g * e) hge
    have hcomp : x ∘ ⇑(g * e) = (x ∘ g) ∘ h := by
      funext i; simp [e]
    rw [hcomp, sig_comp hn h] at hle
    exact absurd hlt (not_lt.mpr hle)

/-- The mirror image has the opposite determinants. -/
theorem D_neg (y : Fin 7 → ℝ³) (a b c d : Fin 7) :
    D (fun i => -y i) a b c d = -D y a b c d := by
  simp only [D, det4_eq, PiLp.neg_apply]
  ring

/-- The sign conditions give the normal form. -/
theorem hasType_of_good {y : Fin 7 → ℝ³} {k : Fin 5} {π : Fin 7 → Fin 7} {s : SignType}
    (hs : s ≠ .zero) (hn : nu y ≠ 0)
    (h : ∀ f ∈ faces k, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 →
      fsg (sig y) (π f.1) (π f.2.1) (π f.2.2) (π l) = s) : HasType k (y ∘ π) := by
  have key : ∀ f ∈ faces k, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 →
      SignType.sign (D y (π f.1) (π f.2.1) (π f.2.2) (π l)) = nu y * s := by
    intro f hf l h1 h2 h3
    rw [← h f hf l h1 h2 h3, fsg_sig, ← mul_assoc, mul_self_of_ne_zero hn, one_mul]
  have hne : nu y * s ≠ 0 := mul_ne_zero hn hs
  cases hc : nu y * s with
  | zero => exact absurd hc hne
  | pos =>
    refine Or.inl fun f hf l h1 h2 h3 => ?_
    have := key f hf l h1 h2 h3
    rw [hc] at this
    exact sign_eq_one_iff.mp this
  | neg =>
    refine Or.inr fun f hf l h1 h2 h3 => ?_
    have h4 := key f hf l h1 h2 h3
    rw [hc] at h4
    have h5 : D y (π f.1) (π f.2.1) (π f.2.2) (π l) < 0 := sign_eq_neg_one_iff.mp h4
    have h6 := D_neg y (π f.1) (π f.2.1) (π f.2.2) (π l)
    simp only [D] at h5 h6
    simp only [Function.comp_apply]
    rw [h6]
    linarith

/-- Label the points so that the facet `F` gets the labels `0, 1, 2`. -/
theorem exists_labelling (V F : Finset ℝ³) (hV : V.card = 7) (hFV : F ⊆ V) (hF : F.card = 3) :
    ∃ x : Fin 7 → ℝ³, Function.Injective x ∧ Finset.univ.image x = V ∧
      ∀ i, (x i ∈ F ↔ i.val < 3) := by
  classical
  set L := F.toList ++ (V \ F).toList with hLdef
  have hlen : L.length = 7 := by
    rw [hLdef, List.length_append, Finset.length_toList, Finset.length_toList,
      Finset.card_sdiff_of_subset hFV, hV, hF]
  have hnd : L.Nodup := by
    rw [hLdef, List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb hab => ?_⟩
    rw [Finset.mem_toList] at ha hb
    exact (Finset.mem_sdiff.mp hb).2 (hab ▸ ha)
  have hF4 : F.toList.length = 3 := by rw [Finset.length_toList, hF]
  refine ⟨fun i => L[i.val]'(by omega), fun i j hij => Fin.ext ((hnd.getElem_inj_iff).mp hij),
    ?_, fun i => ?_⟩
  · refine Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      have hm : L[i.val]'(by omega) ∈ F.toList ++ (V \ F).toList := by
        rw [← hLdef]; exact List.getElem_mem _
      rw [List.mem_append, Finset.mem_toList, Finset.mem_toList] at hm
      rcases hm with hm | hm
      · exact hFV hm
      · exact (Finset.mem_sdiff.mp hm).1
    · rw [hV, Finset.card_image_of_injective _
        (fun i j hij => Fin.ext ((hnd.getElem_inj_iff).mp hij)), Finset.card_univ, Fintype.card_fin]
  · by_cases hi : i.val < 3
    · simp only [hi, iff_true]
      have := List.getElem_append_left (as := F.toList) (bs := (V \ F).toList)
        (h := by omega) (i := i.val) (h' := by rw [← hLdef]; omega)
      simp only [← hLdef] at this
      have hm := List.getElem_mem (l := F.toList) (n := i.val) (by omega)
      rw [Finset.mem_toList] at hm
      rw [this]
      exact hm
    · simp only [hi, iff_false]
      have := List.getElem_append_right (as := F.toList) (bs := (V \ F).toList)
        (h₁ := by omega) (i := i.val) (h₂ := by rw [← hLdef]; omega)
      simp only [← hLdef] at this
      rw [this]
      have hm := List.getElem_mem (l := (V \ F).toList) (n := i.val - F.toList.length)
        (by simp only [Finset.length_toList, Finset.card_sdiff_of_subset hFV, hV, hF]; omega)
      rw [Finset.mem_toList] at hm
      exact (Finset.mem_sdiff.mp hm).2


/-- **Classification of the simplicial 7-vertex solids.** Seven points in convex position whose
hull is a solid, and such that no facet contains more than three of them, can be labelled
`x 0, …, x 6` so that `x` or its mirror image is in the normal form of one of the five types. -/
theorem exists_simplicialType (V : Finset ℝ³) (hV : V.card = 7)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (hvert : ∀ v ∈ V, v ∉ convexHull ℝ ((V.erase v : Finset ℝ³) : Set ℝ³))
    (hsimp : ∀ F, F ⊂ V → IsFacet V F → F.card ≤ 3) :
    ∃ k : Fin 5, ∃ x : Fin 7 → ℝ³, Function.Injective x ∧ Finset.univ.image x = V ∧
      HasType k x := by
  classical
  obtain ⟨F, hFV, hF3, hfacet⟩ := exists_facet V hsol
  obtain ⟨x, hx, hxV, hxF⟩ := exists_labelling V F hV hFV.subset
    (le_antisymm (hsimp F hFV hfacet) hF3)
  have hmem : ∀ i, x i ∈ V := fun i => hxV ▸ Finset.mem_image_of_mem x (Finset.mem_univ i)
  have hncol : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c → cross (x b - x a) (x c - x a) ≠ 0 := by
    intro a b c hab hac hbc h0
    have hba : x b - x a ≠ 0 := sub_ne_zero.mpr (hx.ne hab.symm)
    obtain ⟨p, hp, hph⟩ := exists_mem_convexHull_erase_of_collinear (hmem a) (hmem b) (hmem c)
      (hx.ne hab) (hx.ne hac) (hx.ne hbc) (eq_smul_of_cross_eq_zero hba h0)
    exact hvert p hp hph
  have hG : Geo x := by
    refine ⟨hx, ?_, hncol, ?_, ?_⟩
    · obtain ⟨φ, hφF, hφV⟩ := hfacet
      exact ⟨φ, fun i => ⟨fun hi => hφF _ ((hxF i).2 hi),
        fun hi => hφV _ (hmem i) (fun h => by have := (hxF i).1 h; omega)⟩⟩
    · intro v S hv hin
      refine hvert (x v) (hmem v) (convexHull_mono (fun p hp => ?_) hin)
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨hx.ne (fun h => hv (h ▸ hs)), hmem s⟩)
    · intro a b c hab hac hbc s hs l hla hlb hlc h0
      set Z := (Finset.univ.filter fun i => D x a b c i = 0) with hZ
      have hD : ∀ i, D x a b c i = ⟪cross (x b - x a) (x c - x a), x i - x a⟫ := fun i => rfl
      have hsub : Z.image x ⊆ V := fun p hp => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        exact hmem i
      have hne : Z.image x ≠ V := by
        intro hE
        refine flat_false hsol (hncol a b c hab hac hbc)
          (c := ⟪cross (x b - x a) (x c - x a), x a⟫) fun v hv => ?_
        rw [← hE] at hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have := (Finset.mem_filter.mp hi).2
        rw [hD, inner_sub_right] at this
        linarith
      have hfac : IsFacet V (Z.image x) := by
        refine ⟨affOf (-(s : ℝ)) (cross (x b - x a) (x c - x a)) (x a), fun p hp => ?_,
          fun p hp hpZ => ?_⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
          rw [affOf_apply, ← hD, (Finset.mem_filter.mp hi).2, mul_zero]
        · rw [← hxV] at hp
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
          have hi0 : D x a b c i ≠ 0 := fun h =>
            hpZ (Finset.mem_image_of_mem x (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
          have hsi := (hs i).resolve_left fun h => hi0 (sign_eq_zero_iff.mp h)
          rw [affOf_apply, ← hD, ← hsi]
          rcases sign_trich (D x a b c i) with ⟨h, sh⟩ | ⟨h, sh⟩ | ⟨h, sh⟩
          · rw [sh]; simp only [SignType.coe_neg_one]; linarith
          · exact absurd h hi0
          · rw [sh]; simp only [SignType.coe_one]; linarith
      have hle := hsimp _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hfac
      rw [Finset.card_image_of_injective _ hx] at hle
      have h4 : ({a, b, c, l} : Finset (Fin 7)) ⊆ Z := by
        intro i hi
        rw [hZ, Finset.mem_filter]
        refine ⟨Finset.mem_univ i, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp only [D, det4_eq]; ring
        · simp only [D, det4_eq]; ring
        · simp only [D, det4_eq]; ring
        · exact h0
      have h5 := Finset.card_le_card h4
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, hla.symm]),
        Finset.card_insert_of_notMem (by simp [hbc, hlb.symm]),
        Finset.card_insert_of_notMem (by simp [hlc.symm]), Finset.card_singleton] at h5
      omega
  obtain ⟨g, -, hGy, hH⟩ := exists_canonical hG
  obtain ⟨k, π, s, hπ, hs, hf⟩ := check_sound cert _ cert_ok _ (fun _ _ h => by simp at h) hH
  refine ⟨k, (x ∘ g) ∘ π, hGy.inj.comp hπ, ?_, hasType_of_good hs (nu_ne_zero hGy) hf⟩
  rw [← hxV, ← Finset.image_image, ← Finset.image_image,
    Finset.image_univ_of_surjective ((Finite.injective_iff_surjective).mp hπ),
    Finset.image_univ_of_surjective g.surjective]

end Simplicial

end
