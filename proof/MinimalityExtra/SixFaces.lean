module

public import MinimalityExtra
public import MinimalityExtra.LocallyRupert
public import MinimalityExtra.LocallyRupertSeven
public import MinimalityExtra.EdgeShadowLevel
public import MinimalityExtra.CombinatorialCube
public import Rupert.Local
public import Nopert

/-!
# Every solid with at most six faces is locally Rupert

The solid is the set where at most six linear inequalities hold. If it has at most six vertices, or seven (then
some face has four corners), earlier theorems apply. It never has more than eight vertices: the dependencies
between the six planes give a tournament on the six faces, and each vertex gives a 3-cycle in it, of which there
are at most eight. With eight vertices, three faces meet at each vertex, and either two neighboring faces contain
all vertices or the solid has the type of a cube.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset


namespace MinimalityExtra

/-- A tournament on six points has at most eight 3-cycles. -/
theorem card_cycles_le_eight (R : Fin 6 → Fin 6 → Prop) [DecidableRel R]
    (has : ∀ i j, R i j → ¬ R j i) (htot : ∀ i j, i ≠ j → R i j ∨ R j i)
    (C : Finset (Finset (Fin 6))) (h3 : ∀ U ∈ C, U.card = 3)
    (hC : ∀ U ∈ C, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, R x y → R x z → y ≠ z → False) : C.card ≤ 8 := by
  have hirr : ∀ i, ¬ R i i := fun i h => has i i h h
  let out : Fin 6 → Finset (Fin 6) := fun i => univ.filter (R i)
  have hsum : ∑ i, (out i).card = 15 := by
    have h1 : ∑ i, (out i).card = ∑ i, ∑ j, if R i j then 1 else 0 :=
      sum_congr rfl fun i _ => card_filter _ _
    have h2 : (∑ i, ∑ j, if R i j then 1 else 0) + (∑ i, ∑ j, if R j i then 1 else 0)
        = ∑ i : Fin 6, ∑ j : Fin 6, if i ≠ j then 1 else 0 := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst h; simp [hirr]
      · rcases htot i j h with r | r
        · simp [h, r, has _ _ r]
        · simp [h, r, has _ _ r]
    have h3' : (∑ i : Fin 6, ∑ j : Fin 6, if i ≠ j then 1 else 0) = 30 := by decide
    have h4 : (∑ i, ∑ j, if R j i then 1 else 0) = ∑ i, ∑ j, if R i j then 1 else 0 := sum_comm
    omega
  let B : Fin 6 → Finset (Finset (Fin 6)) := fun i => ((out i).powersetCard 2).image (insert i)
  have hmem : ∀ i U, U ∈ B i → i ∈ U ∧ U.card = 3 ∧ ∀ y ∈ U, y ≠ i → R i y := by
    intro i U hU
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hU
    obtain ⟨hsub, hc⟩ := mem_powersetCard.1 hs
    have hi : i ∉ s := fun h => hirr i (mem_filter.1 (hsub h)).2
    refine ⟨mem_insert_self _ _, by rw [card_insert_of_notMem hi, hc], fun y hy hne => ?_⟩
    exact (mem_filter.1 (hsub ((mem_insert.1 hy).resolve_left hne))).2
  have hB : ∀ i, (B i).card = (out i).card.choose 2 := by
    intro i
    rw [card_image_of_injOn, card_powersetCard]
    intro s hs t ht h
    have hs' : i ∉ s := fun h => hirr i (mem_filter.1 ((mem_powersetCard.1 hs).1 h)).2
    have ht' : i ∉ t := fun h => hirr i (mem_filter.1 ((mem_powersetCard.1 ht).1 h)).2
    rw [← erase_insert hs', ← erase_insert ht', h]
  have hdis : (↑(univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint B := by
    intro i _ j _ hij
    refine disjoint_left.2 fun U hi hj => ?_
    have a := hmem i U hi
    have b := hmem j U hj
    exact has _ _ (a.2.2 j b.1 hij.symm) (b.2.2 i a.1 hij)
  have hsub : univ.biUnion B ⊆ (univ.powersetCard 3) \ C := by
    intro U hU
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 hU
    obtain ⟨hiU, hc, hR⟩ := hmem i U hi
    refine mem_sdiff.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc⟩, fun hUC => ?_⟩
    have : (U.erase i).card = 2 := by rw [card_erase_of_mem hiU, hc]
    obtain ⟨y, z, hyz, e⟩ := card_eq_two.1 this
    have hy : y ∈ U.erase i := by rw [e]; simp
    have hz : z ∈ U.erase i := by rw [e]; simp
    exact hC U hUC i hiU y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)
      (hR y (mem_of_mem_erase hy) (ne_of_mem_erase hy)) (hR z (mem_of_mem_erase hz) (ne_of_mem_erase hz)) hyz
  have hCsub : C ⊆ univ.powersetCard 3 := fun U hU => mem_powersetCard.2 ⟨subset_univ _, h3 U hU⟩
  have h1 := card_le_card hsub
  rw [card_biUnion hdis, card_sdiff_of_subset hCsub, card_powersetCard] at h1
  have h2 : ∀ d : ℕ, 2 * d ≤ d.choose 2 + 3 := by
    intro d
    match d with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | d + 3 =>
      have : ∀ e : ℕ, 2 * (e + 3) ≤ (e + 3).choose 2 + 3 := by
        intro e
        induction e with
        | zero => decide
        | succ e ih =>
          have h := Nat.choose_succ_succ' (e + 3) 1
          rw [Nat.choose_one_right, show (1 : ℕ) + 1 = 2 from rfl] at h
          rw [show e + 1 + 3 = (e + 3) + 1 from by omega, h]
          omega
      exact this d
  have h4 : 30 ≤ ∑ i, (B i).card + 18 := by
    have h5 : ∑ i, 2 * (out i).card ≤ ∑ i, ((B i).card + 3) :=
      sum_le_sum fun i _ => by rw [hB]; exact h2 _
    rw [← mul_sum, sum_add_distrib, hsum] at h5
    simpa using h5
  have h20 : (univ : Finset (Fin 6)).card.choose 3 = 20 := by decide
  have h6 := card_le_card hCsub
  rw [card_powersetCard] at h6
  omega

namespace SixFaces

variable (N : Fin 6 → ℝ³) (c : Fin 6 → ℝ)

/-- The solid cut out by the six inequalities. -/
def cut : Set ℝ³ := {x | ∀ f, ⟪N f, x⟫ ≤ c f}

/-- The planes through a point. -/
noncomputable def T (x : ℝ³) : Finset (Fin 6) := univ.filter fun f => ⟪N f, x⟫ = c f

/-- Bounded, with a point strictly inside, and no inequality can be left out. (Unused places are filled by the
trivial inequality `0 ≤ 1`.) -/
structure SixGood : Prop where
  strict : ∃ z, ∀ f, ⟪N f, z⟫ < c f
  bdd : Bornology.IsBounded (cut N c)
  irr : ∀ f, N f ≠ 0 → ∃ x, c f < ⟪N f, x⟫ ∧ ∀ g ≠ f, ⟪N g, x⟫ ≤ c g

variable {N c}

theorem mem_T {x : ℝ³} {f : Fin 6} : f ∈ T N c x ↔ ⟪N f, x⟫ = c f := by simp [T]

theorem SixGood.ne_zero (h : SixGood N c) {f : Fin 6} {x : ℝ³} (hf : ⟪N f, x⟫ = c f) : N f ≠ 0 := by
  obtain ⟨z, hz⟩ := h.strict
  intro h0
  have := hz f
  rw [h0, inner_zero_left] at this hf
  linarith

theorem SixGood.recession (h : SixGood N c) {d : ℝ³} (hd : ∀ f, ⟪N f, d⟫ ≤ 0) : d = 0 := by
  obtain ⟨z, hz⟩ := h.strict
  by_contra h0
  obtain ⟨R, hR⟩ := h.bdd.exists_norm_le
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 h0
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR z fun f => (hz f).le)
  set t : ℝ := (R + ‖z‖ + 1) / ‖d‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have hm : z + t • d ∈ cut N c := fun f => by
    rw [inner_add_right, real_inner_smul_right]
    nlinarith [hz f, hd f]
  have h1 := hR _ hm
  have h2 : ‖t • d‖ ≤ ‖z + t • d‖ + ‖z‖ := by
    simpa using norm_sub_le (z + t • d) z
  rw [norm_smul, Real.norm_of_nonneg ht0, ht, div_mul_cancel₀ _ hd0.ne'] at h2
  linarith

/-- A dependency between normals of planes through one point has two positive coefficients. -/
theorem SixGood.two_pos (h : SixGood N c) {v : ℝ³} {μ : Fin 6 → ℝ}
    (hμ : ∀ t, μ t ≠ 0 → ⟪N t, v⟫ = c t) (h0 : ∑ t, μ t • N t = 0) (hne : ∃ t, μ t ≠ 0) :
    ∃ a b, a ≠ b ∧ 0 < μ a ∧ 0 < μ b := by
  have key : ∀ p, ∃ t, t ≠ p ∧ 0 < μ t := by
    intro p
    by_contra hc
    push Not at hc
    have sum0 : ∀ x : ℝ³, ∑ t, μ t * (⟪N t, x⟫ - ⟪N t, v⟫) = 0 := by
      intro x
      have := congrArg (fun y => ⟪y, x - v⟫) h0
      simp only [sum_inner, real_inner_smul_left, inner_zero_left, inner_sub_right] at this
      simp only [mul_sub, sum_sub_distrib] at this ⊢
      linarith
    by_cases hp : 0 < μ p
    · have hpv := hμ p hp.ne'
      obtain ⟨x, hx, hxo⟩ := h.irr p (h.ne_zero hpv)
      have : 0 < ∑ t, μ t * (⟪N t, x⟫ - ⟪N t, v⟫) := by
        refine sum_pos' (fun t _ => ?_) ⟨p, mem_univ _, mul_pos hp (by linarith)⟩
        by_cases ht : μ t = 0
        · simp [ht]
        by_cases e : t = p
        · rw [e]; exact (mul_pos hp (by linarith)).le
        exact mul_nonneg_of_nonpos_of_nonpos (hc t e) (by linarith [hxo t e, hμ t ht])
      linarith [sum0 x]
    · obtain ⟨z, hz⟩ := h.strict
      have hall : ∀ t, μ t ≤ 0 := fun t => by
        by_cases e : t = p
        · rw [e]; exact le_of_not_gt hp
        · exact hc t e
      have pos : ∀ t, μ t ≠ 0 → 0 < μ t * (⟪N t, z⟫ - ⟪N t, v⟫) := fun t ht =>
        mul_pos_of_neg_of_neg (lt_of_le_of_ne (hall t) ht) (by linarith [hz t, hμ t ht])
      obtain ⟨t0, ht0⟩ := hne
      have : 0 < ∑ t, μ t * (⟪N t, z⟫ - ⟪N t, v⟫) := by
        refine sum_pos' (fun t _ => ?_) ⟨t0, mem_univ _, pos t0 ht0⟩
        by_cases ht : μ t = 0
        · simp [ht]
        exact (pos t ht).le
      linarith [sum0 z]
  obtain ⟨a, _, ha⟩ := key 0
  obtain ⟨b, hb, hb'⟩ := key a
  exact ⟨a, b, hb.symm, ha, hb'⟩

/-- At most three planes through a point of the solid have independent normals. -/
theorem SixGood.indep (h : SixGood N c) {v : ℝ³} {s : Finset (Fin 6)} (hs : s ⊆ T N c v) (h3 : s.card ≤ 3)
    {μ : Fin 6 → ℝ} (hμ : ∀ t, μ t ≠ 0 → t ∈ s) (h0 : ∑ t, μ t • N t = 0) : μ = 0 := by
  by_contra hne
  obtain ⟨t0, ht0⟩ := Function.ne_iff.1 hne
  have hv : ∀ t, μ t ≠ 0 → ⟪N t, v⟫ = c t := fun t ht => mem_T.1 (hs (hμ t ht))
  obtain ⟨a, b, hab, ha, hb⟩ := h.two_pos hv h0 ⟨t0, ht0⟩
  obtain ⟨d, e, hde, hd, he⟩ := h.two_pos (μ := -μ) (fun t ht => hv t (by simpa using ht))
    (by simp [neg_smul, h0]) ⟨t0, by simpa using ht0⟩
  simp only [Pi.neg_apply, neg_pos] at hd he
  have hsub : ({a, b, d, e} : Finset (Fin 6)) ⊆ s := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    refine hμ t ?_
    rcases ht with rfl | rfl | rfl | rfl <;> linarith
  have h4 : ({a, b, d, e} : Finset (Fin 6)).card = 4 := by
    have ne : ∀ x y, 0 < μ x → μ y < 0 → x ≠ y := fun x y hx hy h => by rw [h] at hx; linarith
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hde]
    · simp [ne b d hb hd, ne b e hb he]
    · simp [hab, ne a d ha hd, ne a e ha he]
  have := card_le_card hsub
  omega

/-- The values of the three normals on a vector. -/
noncomputable def ev (N : Fin 6 → ℝ³) (s : Finset (Fin 6)) : ℝ³ →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi fun t => (innerₛₗ ℝ (N t) : ℝ³ →ₗ[ℝ] ℝ)

theorem ev_apply {s : Finset (Fin 6)} (y : ℝ³) (t : s) : ev N s y t = ⟪N t, y⟫ := rfl

theorem SixGood.ev_bij (h : SixGood N c) {v : ℝ³} {s : Finset (Fin 6)} (hs : s ⊆ T N c v) (h3 : s.card = 3) :
    Function.Injective (ev N s) ∧ Function.Surjective (ev N s) := by
  have li : LinearIndependent ℝ fun t : s => N t := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let μ : Fin 6 → ℝ := fun t => if ht : t ∈ s then g ⟨t, ht⟩ else 0
    have e : ∑ t, μ t • N t = ∑ t : s, g t • N t := by
      rw [← sum_subset (subset_univ s) (fun t _ ht => by simp [μ, ht]), ← sum_attach]
      exact sum_congr rfl fun t _ => by simp [μ]
    have := h.indep hs h3.le (μ := μ) (fun t ht => by
      by_contra hn; exact ht (by simp [μ, hn])) (e.trans hg)
    simpa [μ] using congrFun this i
  have top : Submodule.span ℝ (Set.range fun t : s => N t) = ⊤ :=
    li.span_eq_top_of_card_eq_finrank' (by simp [h3])
  have inj : Function.Injective (ev N s) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have : ∀ z ∈ Submodule.span ℝ (Set.range fun t : s => N t), ⟪z, y⟫ = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨t, rfl⟩ := hz
        exact congrFun hy t
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul r a _ ha => rw [real_inner_smul_left, ha, mul_zero]
    exact inner_self_eq_zero.1 (this y (top ▸ Submodule.mem_top))
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [h3])).1 inj⟩

theorem SixGood.sep (h : SixGood N c) {v : ℝ³} {s : Finset (Fin 6)} (hs : s ⊆ T N c v) (h3 : s.card = 3)
    {y : ℝ³} (hy : ∀ t ∈ s, ⟪N t, y⟫ = 0) : y = 0 :=
  (h.ev_bij hs h3).1 (by rw [map_zero]; funext t; exact hy t t.2)

theorem SixGood.unique (h : SixGood N c) {v w : ℝ³} {s : Finset (Fin 6)} (h3 : s.card = 3)
    (hv : s ⊆ T N c v) (hw : s ⊆ T N c w) : v = w := by
  refine sub_eq_zero.1 (h.sep hv h3 fun t ht => ?_)
  rw [inner_sub_right, mem_T.1 (hv ht), mem_T.1 (hw ht), sub_self]

theorem SixGood.extreme (h : SixGood N c) {x : ℝ³} (hx : x ∈ cut N c) {s : Finset (Fin 6)} (h3 : s.card = 3)
    (hs : s ⊆ T N c x) : x ∈ (cut N c).extremePoints ℝ := by
  refine ⟨hx, fun a ha b hb hab => sub_eq_zero.1 (h.sep hs h3 fun t ht => ?_)⟩
  obtain ⟨α, β, hα, hβ, h1, e⟩ := hab
  have hx' := mem_T.1 (hs ht)
  rw [← e, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hx'
  have hb' : β = 1 - α := by linarith
  subst hb'
  have : ⟪N t, a⟫ = c t := le_antisymm (ha t) (by nlinarith only [hα, hβ, hx', hb t])
  rw [inner_sub_right, this, mem_T.1 (hs ht), sub_self]

theorem SixGood.three_le {x : ℝ³} (hx : x ∈ (cut N c).extremePoints ℝ) : 3 ≤ (T N c x).card := by
  by_contra hlt
  push Not at hlt
  have : LinearMap.ker (ev N (T N c x)) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
    omega
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 this
  have ev1 : ∀ᶠ t in nhds (0 : ℝ), ∀ f, ⟪N f, x + t • y⟫ ≤ c f := by
    rw [Filter.eventually_all]
    intro f
    by_cases hf : f ∈ T N c x
    · have h0 : ⟪N f, y⟫ = 0 := congrFun (LinearMap.mem_ker.1 hy) ⟨f, hf⟩
      exact Filter.Eventually.of_forall fun t => by
        rw [inner_add_right, real_inner_smul_right, h0, mul_zero, add_zero]; exact hx.1 f
    · have hlt' : ⟪N f, x⟫ < c f := lt_of_le_of_ne (hx.1 f) fun e => hf (mem_T.2 e)
      have : Filter.Tendsto (fun t : ℝ => ⟪N f, x + t • y⟫) (nhds 0) (nhds ⟪N f, x + (0 : ℝ) • y⟫) :=
        (Continuous.inner continuous_const (by fun_prop)).tendsto 0
      rw [zero_smul, add_zero] at this
      exact (this.eventually_lt_const hlt').mono fun t ht => ht.le
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 ev1
  have m : ∀ t : ℝ, |t| < ε → x + t • y ∈ cut N c := fun t ht => H (by simpa using ht)
  have h1 := m (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
  have h2 := m (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  have := hx.2 h1 h2 ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have h3 : (ε / 2) • y = 0 := by simpa using this
  exact hy0 ((smul_eq_zero.1 h3).resolve_left (by positivity))

/-- At most two vertices lie on two given planes. -/
theorem SixGood.line (h : SixGood N c) {f g : Fin 6} (hfg : f ≠ g) {a b d : ℝ³}
    (ha : a ∈ (cut N c).extremePoints ℝ) (hb : b ∈ (cut N c).extremePoints ℝ) (hd : d ∈ (cut N c).extremePoints ℝ)
    (fa : f ∈ T N c a) (ga : g ∈ T N c a) (fb : f ∈ T N c b) (gb : g ∈ T N c b)
    (fd : f ∈ T N c d) (gd : g ∈ T N c d) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : False := by
  obtain ⟨k, hk, hk'⟩ : ∃ k ∈ T N c a, k ∉ ({f, g} : Finset (Fin 6)) := by
    refine not_subset.1 fun hsub => ?_
    have := (SixGood.three_le ha).trans (card_le_card hsub)
    rw [card_pair hfg] at this
    omega
  set s : Finset (Fin 6) := {k, f, g} with hs
  have s3 : s.card = 3 := by rw [hs, card_insert_of_notMem hk', card_pair hfg]
  have sa : s ⊆ T N c a := by
    intro t ht
    simp only [hs, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have hk1 : ⟪N k, b - a⟫ ≠ 0 := by
    intro e
    refine hab (sub_eq_zero.1 (h.sep sa s3 (y := b - a) fun t ht => ?_)).symm
    simp only [hs, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact e
    · rw [inner_sub_right, mem_T.1 fa, mem_T.1 fb, sub_self]
    · rw [inner_sub_right, mem_T.1 ga, mem_T.1 gb, sub_self]
  set r : ℝ := ⟪N k, d - a⟫ / ⟪N k, b - a⟫ with hr
  have e : d - a = r • (b - a) := by
    refine sub_eq_zero.1 (h.sep sa s3 fun t ht => ?_)
    rw [inner_sub_right, real_inner_smul_right]
    simp only [hs, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · rw [hr, div_mul_cancel₀ _ hk1, sub_self]
    · simp only [inner_sub_right, mem_T.1 fa, mem_T.1 fb, mem_T.1 fd, sub_self, mul_zero]
    · simp only [inner_sub_right, mem_T.1 ga, mem_T.1 gb, mem_T.1 gd, sub_self, mul_zero]
  have e' : d = a + r • (b - a) := by rw [← e]; abel
  rcases lt_trichotomy r 0 with r0 | r0 | r0
  · have h1 : 0 < 1 - r := by linarith
    have : a ∈ openSegment ℝ d b := by
      refine ⟨1 / (1 - r), -r / (1 - r), by positivity, div_pos (by linarith) h1, by field_simp; ring, ?_⟩
      rw [e']
      match_scalars <;> field_simp <;> ring
    exact had (ha.2 hd.1 hb.1 this).symm
  · exact had (by rw [e', r0, zero_smul, add_zero])
  rcases lt_trichotomy r 1 with r1 | r1 | r1
  · have : d ∈ openSegment ℝ a b :=
      ⟨1 - r, r, by linarith, r0, by ring, by rw [e']; module⟩
    exact had (hd.2 ha.1 hb.1 this)
  · exact hbd (by rw [e', r1, one_smul]; abel)
  · have : b ∈ openSegment ℝ a d := by
      refine ⟨1 - 1 / r, 1 / r, sub_pos.2 ((div_lt_one r0).2 r1), by positivity, by ring, ?_⟩
      rw [e']
      match_scalars <;> field_simp; ring
    exact hab (hb.2 ha.1 hd.1 this)

/-- From a vertex on only three planes, two of them lead along an edge to another vertex. -/
theorem SixGood.edge (h : SixGood N c) {v : ℝ³} (hv : v ∈ (cut N c).extremePoints ℝ) (h3 : (T N c v).card = 3)
    {f g : Fin 6} (hf : f ∈ T N c v) (hg : g ∈ T N c v) (hfg : f ≠ g) :
    ∃ w ∈ (cut N c).extremePoints ℝ, w ≠ v ∧ f ∈ T N c w ∧ g ∈ T N c w := by
  obtain ⟨k, hk, hk'⟩ : ∃ k ∈ T N c v, k ∉ ({f, g} : Finset (Fin 6)) := by
    refine not_subset.1 fun hsub => ?_
    have := h3 ▸ card_le_card hsub
    rw [card_pair hfg] at this
    omega
  have kf : f ≠ k := fun e => hk' (by simp [e])
  have kg : g ≠ k := fun e => hk' (by simp [e])
  have hT : T N c v = {k, f, g} := by
    refine (eq_of_subset_of_card_le (fun t ht => ?_) ?_).symm
    · simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · rw [h3, card_insert_of_notMem hk', card_pair hfg]
  obtain ⟨y, hy⟩ := (h.ev_bij (Subset.refl _) h3).2 fun t => if t.1 = k then -1 else 0
  have yk : ⟪N k, y⟫ = -1 := by simpa [ev_apply] using congrFun hy ⟨k, hk⟩
  have yf : ⟪N f, y⟫ = 0 := by simpa [ev_apply, kf] using congrFun hy ⟨f, hf⟩
  have yg : ⟪N g, y⟫ = 0 := by simpa [ev_apply, kg] using congrFun hy ⟨g, hg⟩
  set A := univ.filter fun j => 0 < ⟪N j, y⟫ with hA
  have hAne : A.Nonempty := by
    by_contra hc
    have : y = 0 := h.recession fun j => le_of_not_gt fun hj =>
      hc ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
    rw [this, inner_zero_right] at yk
    norm_num at yk
  obtain ⟨j, hj, hmin⟩ := exists_min_image A (fun j => (c j - ⟪N j, v⟫) / ⟪N j, y⟫) hAne
  have jy : 0 < ⟪N j, y⟫ := (mem_filter.1 hj).2
  have jT : j ∉ T N c v := by
    rw [hT]
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at jy <;> linarith only [yk, jy, yf, yg]
  have jv : ⟪N j, v⟫ < c j := lt_of_le_of_ne (hv.1 j) fun e => jT (mem_T.2 e)
  set t : ℝ := (c j - ⟪N j, v⟫) / ⟪N j, y⟫ with ht
  have t0 : 0 < t := div_pos (by linarith) jy
  have val : ∀ i, ⟪N i, v + t • y⟫ = ⟪N i, v⟫ + t * ⟪N i, y⟫ := fun i => by
    rw [inner_add_right, real_inner_smul_right]
  have wP : v + t • y ∈ cut N c := by
    intro i
    rw [val]
    by_cases hi : 0 < ⟪N i, y⟫
    · have := hmin i (mem_filter.2 ⟨mem_univ _, hi⟩)
      rw [le_div_iff₀ hi] at this
      linarith
    · nlinarith only [t0, hi, hv.1 i]
  have wf : f ∈ T N c (v + t • y) := mem_T.2 (by rw [val, yf, mul_zero, add_zero, mem_T.1 hf])
  have wg : g ∈ T N c (v + t • y) := mem_T.2 (by rw [val, yg, mul_zero, add_zero, mem_T.1 hg])
  have wj : j ∈ T N c (v + t • y) := mem_T.2 (by rw [val, ht, div_mul_cancel₀ _ jy.ne']; ring)
  have s3 : ({j, f, g} : Finset (Fin 6)).card = 3 := by
    rw [card_insert_of_notMem, card_pair hfg]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => jT (e ▸ hf), fun e => jT (e ▸ hg)⟩
  refine ⟨_, h.extreme wP s3 (fun i hi => ?_), fun e => jT (e ▸ wj), wf, wg⟩
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> assumption

/-- The linear map whose kernel consists of the dependencies between the six inequalities. -/
noncomputable def dep (N : Fin 6 → ℝ³) (c : Fin 6 → ℝ) : (Fin 6 → ℝ) →ₗ[ℝ] ℝ³ × ℝ :=
  Fintype.linearCombination ℝ fun f => (N f, c f)

theorem mem_ker_dep {μ : Fin 6 → ℝ} : μ ∈ LinearMap.ker (dep N c) ↔ ∑ f, μ f • N f = 0 ∧ ∑ f, μ f * c f = 0 := by
  simp [dep, Fintype.linearCombination_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

/-- The dependencies form a plane, spanned by `β` and `γ`. -/
theorem SixGood.plane (h : SixGood N c) : ∃ β γ : Fin 6 → ℝ, β ∈ LinearMap.ker (dep N c) ∧ γ ∈ LinearMap.ker (dep N c) ∧
    (∀ a b : ℝ, a • β + b • γ = 0 → a = 0 ∧ b = 0) ∧ ∀ μ ∈ LinearMap.ker (dep N c), ∃ a b : ℝ, μ = a • β + b • γ := by
  have surj : LinearMap.range (dep N c) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨w, hw⟩ : ∃ w : ℝ³, ∀ y, ⟪w, y⟫ = φ (y, 0) :=
      ⟨(InnerProductSpace.toDual ℝ ℝ³).symm (φ ∘ₗ LinearMap.inl ℝ ℝ³ ℝ).toContinuousLinearMap,
        fun y => by rw [InnerProductSpace.toDual_symm_apply]; rfl⟩
    have split : ∀ (y : ℝ³) (t : ℝ), φ (y, t) = ⟪w, y⟫ + t * φ (0, 1) := by
      intro y t
      have : (y, t) = (y, (0 : ℝ)) + t • ((0 : ℝ³), (1 : ℝ)) := by simp
      rw [this, map_add, map_smul, hw, smul_eq_mul]
    have eq : ∀ f, ⟪N f, w⟫ + c f * φ (0, 1) = 0 := by
      intro f
      have : (N f, c f) ∈ LinearMap.range (dep N c) := ⟨Pi.single f 1, by
        simp [dep, Fintype.linearCombination_apply_single]⟩
      have := LinearMap.mem_ker.1 (hle this)
      rwa [split, real_inner_comm] at this
    obtain ⟨z, hz⟩ := h.strict
    by_cases t0 : φ (0, 1) = 0
    · have w0 : w = 0 := h.recession fun f => by
        have := eq f
        rw [t0, mul_zero, add_zero] at this
        exact this.le
      exact hφ (LinearMap.ext fun p => by
        obtain ⟨y, t⟩ := p
        rw [split, w0, t0]; simp)
    · set x0 : ℝ³ := (-(φ (0, 1))⁻¹) • w with hx0
      have tight : ∀ f, ⟪N f, x0⟫ = c f := by
        intro f
        rw [hx0, real_inner_smul_right, show ⟪N f, w⟫ = -(c f * φ (0, 1)) by linarith [eq f]]
        field_simp
      have neg : ∀ f, ⟪N f, z - x0⟫ < 0 := fun f => by
        rw [inner_sub_right, tight]; linarith [hz f]
      have := neg 0
      rw [h.recession fun f => (neg f).le, inner_zero_right] at this
      exact lt_irrefl _ this
  have k2 : Module.finrank ℝ (LinearMap.ker (dep N c)) = 2 := by
    have := (dep N c).finrank_range_add_finrank_ker
    rw [surj, finrank_top, Module.finrank_prod] at this
    simp at this
    omega
  let B := Module.finBasisOfFinrankEq ℝ _ k2
  refine ⟨(B 0).1, (B 1).1, (B 0).2, (B 1).2, fun a b e => ?_, fun μ hμ => ?_⟩
  · have : ∑ i, (![a, b] i) • B i = 0 := by
      apply Subtype.ext
      simpa [Fin.sum_univ_two] using e
    have := Fintype.linearIndependent_iff.1 B.linearIndependent _ this
    exact ⟨this 0, this 1⟩
  · refine ⟨B.repr ⟨μ, hμ⟩ 0, B.repr ⟨μ, hμ⟩ 1, ?_⟩
    have := congrArg Subtype.val (B.sum_repr ⟨μ, hμ⟩)
    rw [Fin.sum_univ_two] at this
    simp only [Submodule.coe_add, Submodule.coe_smul] at this
    exact this.symm

/-- A dependency applied to the distances of a point from the planes gives zero. -/
theorem slack_sum {μ : Fin 6 → ℝ} (hμ : μ ∈ LinearMap.ker (dep N c)) (x : ℝ³) :
    ∑ f, μ f * (c f - ⟪N f, x⟫) = 0 := by
  obtain ⟨h1, h2⟩ := mem_ker_dep.1 hμ
  have := congrArg (fun y => ⟪y, x⟫) h1
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at this
  simp only [mul_sub, sum_sub_distrib, h2, this, sub_self]

theorem sum_supported {x : ℝ³} {μ : Fin 6 → ℝ} (hμ : μ ∈ LinearMap.ker (dep N c)) {U : Finset (Fin 6)}
    (hU : ∀ f ∉ U, f ∈ T N c x) : ∑ f ∈ U, μ f * (c f - ⟪N f, x⟫) = 0 := by
  rw [sum_subset (subset_univ U) (fun f _ hf => by rw [mem_T.1 (hU f hf), sub_self, mul_zero])]
  exact slack_sum hμ x

set_option maxHeartbeats 1000000 in
/-- **The solid has at most eight vertices**, counting a vertex on four planes twice. -/
theorem SixGood.weights (h : SixGood N c) (V : Finset ℝ³) (hV : ∀ v, v ∈ V ↔ v ∈ (cut N c).extremePoints ℝ)
    (h4 : ∀ v ∈ V, (T N c v).card ≤ 4) : ∑ v ∈ V, ((T N c v).card - 2) ≤ 8 := by
  classical
  obtain ⟨β, γ, hβ, hγ, li, span⟩ := h.plane
  let ω : Fin 6 → Fin 6 → ℝ := fun i j => β i * γ j - β j * γ i
  let R : Fin 6 → Fin 6 → Prop := fun i j => 0 < ω i j ∨ (ω i j = 0 ∧ i < j)
  have anti : ∀ i j, ω j i = -ω i j := fun i j => by simp only [ω]; ring
  have Rirr : ∀ i, ¬ R i i := fun i => by
    have : ω i i = 0 := by simp only [ω]; ring
    simp [R, this]
  have Ras : ∀ i j, R i j → ¬ R j i := by
    rintro i j (a | ⟨a, a'⟩) (b | ⟨b, b'⟩) <;> rw [anti i j] at b
    · linarith
    · linarith
    · linarith
    · exact lt_asymm a' b'
  have Rtot : ∀ i j, i ≠ j → R i j ∨ R j i := by
    intro i j hij
    rcases lt_trichotomy (ω i j) 0 with a | a | a
    · exact Or.inr (Or.inl (by rw [anti i j]; linarith))
    · rcases lt_or_gt_of_ne hij with l | l
      · exact Or.inl (Or.inr ⟨a, l⟩)
      · exact Or.inr (Or.inr ⟨by rw [anti i j, a, neg_zero], l⟩)
    · exact Or.inl (Or.inl a)
  let C : Finset (Finset (Fin 6)) := (univ.powersetCard 3).filter fun U =>
    ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, R x y → R x z → y ≠ z → False
  have C8 : C.card ≤ 8 := card_cycles_le_eight R Ras Rtot C
    (fun U hU => (mem_powersetCard.1 (mem_filter.1 hU).1).2) (fun U hU => (mem_filter.1 hU).2)
  -- a set with a cyclic order belongs to `C`
  have cyc : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → R x y → R y z → R z x → ({x, y, z} : Finset _) ∈ C := by
    intro x y z xy xz yz a b d
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, card_eq_three.2 ⟨x, y, z, xy, xz, yz, rfl⟩⟩, ?_⟩
    intro p hp q hq r hr h1 h2 hne
    simp only [mem_insert, mem_singleton] at hp hq hr
    rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;> rcases hr with hr | hr | hr <;>
      rw [hp, hq] at h1 <;> rw [hp, hr] at h2 <;> rw [hq, hr] at hne <;>
      first
      | exact hne rfl
      | exact Rirr _ h1
      | exact Rirr _ h2
      | exact Ras _ _ a h1
      | exact Ras _ _ a h2
      | exact Ras _ _ b h1
      | exact Ras _ _ b h2
      | exact Ras _ _ d h1
      | exact Ras _ _ d h2
  let Φ : ℝ³ → Finset (Finset (Fin 6)) := fun v => C.filter fun U => Uᶜ ⊆ T N c v
  have dis : (V : Set ℝ³).PairwiseDisjoint Φ := by
    intro v _ w _ hvw
    refine disjoint_left.2 fun U a b => hvw ?_
    obtain ⟨aC, av⟩ := mem_filter.1 a
    have : Uᶜ.card = 3 := by
      rw [card_compl, (mem_powersetCard.1 (mem_filter.1 aC).1).2, Fintype.card_fin]
    exact h.unique this av (mem_filter.1 b).2
  have low : ∀ v ∈ V, (T N c v).card - 2 ≤ (Φ v).card := by
    intro v hv
    have ve := (hV v).1 hv
    have s0 : ∀ f, 0 ≤ c f - ⟪N f, v⟫ := fun f => sub_nonneg.2 (ve.1 f)
    have s1 : ∀ f ∉ T N c v, 0 < c f - ⟪N f, v⟫ := fun f hf =>
      lt_of_le_of_ne (s0 f) fun e => hf (mem_T.2 (by linarith))
    have h3 := SixGood.three_le ve
    have h4' := h4 v hv
    have cc : (T N c v)ᶜ.card = 6 - (T N c v).card := by rw [card_compl, Fintype.card_fin]
    have out : ∀ f ∉ (T N c v)ᶜ, f ∈ T N c v := fun f hf => by simpa using hf
    obtain e | e : (T N c v).card = 3 ∨ (T N c v).card = 4 := by omega
    · -- three planes: the other three form a cycle
      obtain ⟨u, w, x, uw, ux, wx, hU⟩ := card_eq_three.1 (by rw [cc, e] : (T N c v)ᶜ.card = 3)
      have nu : u ∉ T N c v := mem_compl.1 (by rw [hU]; simp)
      have nw : w ∉ T N c v := mem_compl.1 (by rw [hU]; simp)
      have nx : x ∉ T N c v := mem_compl.1 (by rw [hU]; simp)
      have eq : ∀ μ ∈ LinearMap.ker (dep N c), μ u * (c u - ⟪N u, v⟫) + μ w * (c w - ⟪N w, v⟫)
          + μ x * (c x - ⟪N x, v⟫) = 0 := by
        intro μ hμ
        have := sum_supported (x := v) hμ out
        rw [hU, sum_insert (by simp [uw, ux]), sum_pair wx] at this
        linarith only [this]
      have e1 := eq β hβ
      have e2 := eq γ hγ
      have su := s1 u nu
      have sw := s1 w nw
      have sx := s1 x nx
      set p := c u - ⟪N u, v⟫
      set q := c w - ⟪N w, v⟫
      set r := c x - ⟪N x, v⟫
      have k1 : ω w x * q = ω x u * p := by
        simp only [ω]; linear_combination (γ x) * e1 - (β x) * e2
      have k2 : ω x u * r = ω u w * q := by
        simp only [ω]; linear_combination (γ u) * e1 - (β u) * e2
      have nz : ω w x ≠ 0 := by
        intro z
        have z2 : ω x u = 0 := by
          rw [z, zero_mul] at k1
          exact (mul_eq_zero.1 k1.symm).resolve_right su.ne'
        have z3 : ω u w = 0 := by
          rw [z2, zero_mul] at k2
          exact (mul_eq_zero.1 k2.symm).resolve_right sw.ne'
        -- then a nontrivial dependency would vanish off the three planes
        have key : ∀ a b : ℝ, (a * β u + b * γ u = 0) → (a * β w + b * γ w = 0) →
            (a * β x + b * γ x = 0) → a = 0 ∧ b = 0 := by
          intro a b a1 a2 a3
          have mk : a • β + b • γ ∈ LinearMap.ker (dep N c) :=
            add_mem (Submodule.smul_mem _ _ hβ) (Submodule.smul_mem _ _ hγ)
          refine li a b (h.indep (Subset.refl _) e.le (fun t ht => ?_) (mem_ker_dep.1 mk).1)
          by_contra nt
          have : t ∈ ({u, w, x} : Finset _) := hU ▸ mem_compl.2 nt
          simp only [mem_insert, mem_singleton] at this
          apply ht
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rcases this with rfl | rfl | rfl <;> assumption
        have key2 : ∀ i ∈ ({u, w, x} : Finset (Fin 6)), β i = 0 ∧ γ i = 0 := by
          intro i hi
          have m : ∀ j ∈ ({u, w, x} : Finset (Fin 6)), ω i j = 0 := by
            intro j hj
            simp only [mem_insert, mem_singleton] at hi hj
            rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
              first
              | (simp only [ω]; ring1)
              | assumption
              | rwa [anti, neg_eq_zero]
          have a := key (γ i) (-β i) (by have := m u (by simp); simp only [ω] at this; linear_combination -this)
            (by have := m w (by simp); simp only [ω] at this; linear_combination -this)
            (by have := m x (by simp); simp only [ω] at this; linear_combination -this)
          exact ⟨neg_eq_zero.1 a.2, a.1⟩
        have := key 1 0 (by simp [(key2 u (by simp)).1]) (by simp [(key2 w (by simp)).1])
          (by simp [(key2 x (by simp)).1])
        exact one_ne_zero this.1
      have mem : (T N c v)ᶜ ∈ C := by
        rw [hU]
        rcases lt_or_gt_of_ne nz with l | l
        · have l2 : ω x u < 0 := neg_of_mul_neg_left (k1 ▸ mul_neg_of_neg_of_pos l sw) su.le
          have l3 : ω u w < 0 := neg_of_mul_neg_left (k2 ▸ mul_neg_of_neg_of_pos l2 sx) sw.le
          have := cyc x w u wx.symm ux.symm uw.symm (Or.inl (by rw [anti]; linarith))
            (Or.inl (by rw [anti]; linarith)) (Or.inl (by rw [anti]; linarith))
          rwa [show ({x, w, u} : Finset (Fin 6)) = {u, w, x} by
            ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at this
        · have l2 : 0 < ω x u := pos_of_mul_pos_left (k1 ▸ mul_pos l sw) su.le
          have l3 : 0 < ω u w := pos_of_mul_pos_left (k2 ▸ mul_pos l2 sx) sw.le
          exact cyc u w x uw ux wx (Or.inl l3) (Or.inl l) (Or.inl l2)
      rw [e]
      refine card_pos.2 ⟨_, mem_filter.2 ⟨mem, by rw [compl_compl]⟩⟩
    · -- four planes: they are dependent, with two coefficients of each sign
      obtain ⟨u, w, uw, hU⟩ := card_eq_two.1 (by rw [cc, e] : (T N c v)ᶜ.card = 2)
      have nu : u ∉ T N c v := mem_compl.1 (by rw [hU]; simp)
      have nw : w ∉ T N c v := mem_compl.1 (by rw [hU]; simp)
      have su := s1 u nu
      have sw := s1 w nw
      obtain ⟨μ, hμ0, hμs, hμ⟩ : ∃ μ : Fin 6 → ℝ, μ ≠ 0 ∧ (∀ t, μ t ≠ 0 → t ∈ T N c v) ∧
          μ ∈ LinearMap.ker (dep N c) := by
        have nli : ¬ LinearIndependent ℝ fun t : T N c v => N t := fun l => by
          have := l.fintype_card_le_finrank
          simp [e] at this
        obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 nli
        let μ : Fin 6 → ℝ := fun t => if ht : t ∈ T N c v then g ⟨t, ht⟩ else 0
        have supp : ∀ t, μ t ≠ 0 → t ∈ T N c v := fun t ht => by
          by_contra hn; exact ht (by simp [μ, hn])
        have e1 : ∑ t, μ t • N t = 0 := by
          rw [← hg, ← sum_subset (subset_univ (T N c v)) (fun t _ ht => by simp [μ, ht]), ← sum_attach]
          exact sum_congr rfl fun t _ => by simp [μ]
        refine ⟨μ, fun z => hi (by simpa [μ] using congrFun z i), supp, mem_ker_dep.2 ⟨e1, ?_⟩⟩
        have : ∀ t, μ t * c t = ⟪μ t • N t, v⟫ := fun t => by
          rw [real_inner_smul_left]
          by_cases z : μ t = 0
          · simp [z]
          · rw [mem_T.1 (supp t z)]
        rw [sum_congr rfl fun t _ => this t, ← sum_inner, e1, inner_zero_left]
      have μu : μ u = 0 := by_contra fun z => nu (hμs u z)
      have μw : μ w = 0 := by_contra fun z => nw (hμs w z)
      obtain ⟨a, b, hab⟩ := span μ hμ
      have ab : a ^ 2 + b ^ 2 ≠ 0 := by
        intro z
        have a0 : a = 0 := by nlinarith only [z, sq_nonneg b]
        have b0 : b = 0 := by nlinarith only [z, sq_nonneg a]
        exact hμ0 (by rw [hab, a0, b0]; simp)
      set ν : Fin 6 → ℝ := (-b / (a ^ 2 + b ^ 2)) • β + (a / (a ^ 2 + b ^ 2)) • γ with hν
      have νk : ν ∈ LinearMap.ker (dep N c) :=
        add_mem (Submodule.smul_mem _ _ hβ) (Submodule.smul_mem _ _ hγ)
      have ωμ : ∀ i j, ω i j = μ i * ν j - μ j * ν i := by
        intro i j
        simp only [ω, hν, hab, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
      have nueq : ν u * (c u - ⟪N u, v⟫) + ν w * (c w - ⟪N w, v⟫) = 0 := by
        have := sum_supported (x := v) νk out
        rwa [hU, sum_pair uw] at this
      have νu : ν u ≠ 0 := by
        intro z
        have zw : ν w = 0 := by
          rw [z, zero_mul, zero_add] at nueq
          exact (mul_eq_zero.1 nueq).resolve_right sw.ne'
        have νs : ∀ t, ν t ≠ 0 → t ∈ T N c v := fun t ht => by
          by_contra nt
          have : t ∈ ({u, w} : Finset _) := hU ▸ mem_compl.2 nt
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact ht z
          · exact ht zw
        have ω0 : ∀ i j, i ∉ T N c v → ω i j = 0 := fun i j hi => by
          have a1 : μ i = 0 := by_contra fun q => hi (hμs i q)
          have a2 : ν i = 0 := by_contra fun q => hi (νs i q)
          rw [ωμ, a1, a2]; ring
        -- then every dependency lives on the four planes, and there is only one
        obtain ⟨t, ht⟩ := Function.ne_iff.1 hμ0
        have ts := hμs t ht
        have s3 : ((T N c v).erase t).card ≤ 3 := by rw [card_erase_of_mem ts, e]
        have : μ t • ν - ν t • μ = 0 := by
          refine h.indep (v := v) (erase_subset t _) s3 (fun j hj => ?_) (mem_ker_dep.1
            (sub_mem (Submodule.smul_mem _ _ νk) (Submodule.smul_mem _ _ hμ))).1
          refine mem_erase.2 ⟨fun q => hj ?_, ?_⟩
          · subst q; simp [mul_comm]
          · by_contra nj
            have a1 : μ j = 0 := by_contra fun q => nj (hμs j q)
            have a2 : ν j = 0 := by_contra fun q => nj (νs j q)
            exact hj (by simp [a1, a2])
        have rel : ν = (ν t / μ t) • μ := by
          funext j
          have := congrFun this j
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
          rw [div_mul_eq_mul_div, eq_div_iff ht]
          linear_combination this
        have ω00 : ∀ i j, ω i j = 0 := fun i j => by
          rw [ωμ, rel]; simp only [Pi.smul_apply, smul_eq_mul]; ring
        have key : ∀ i, β i = 0 := by
          intro i
          by_contra bi
          have mk : γ i • β + (-β i) • γ = 0 := by
            funext j
            have := ω00 i j
            simp only [ω] at this
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            linear_combination -this
          exact bi (neg_eq_zero.1 (li _ _ mk).2)
        have : β = 0 := funext key
        exact one_ne_zero (li 1 0 (by rw [this]; simp)).1
      have both : ν w * (c w - ⟪N w, v⟫) = -(ν u * (c u - ⟪N u, v⟫)) := by linarith only [nueq]
      -- two planes with `μ t` of the sign that closes a cycle with `u`, `w`
      obtain ⟨x, y, ex, ey, hx, hy, hxy⟩ : ∃ x y : Finset (Fin 6), x ∈ Φ v ∧ y ∈ Φ v ∧ x ∈ C ∧ y ∈ C ∧ x ≠ y := by
        have main : ∀ (p q : Fin 6), p ≠ q → ({p, q} : Finset _) = {u, w} → R p q → ν p ≠ 0 →
            (∀ t, ω t p = μ t * ν p) → (∀ t, μ t * ν p > 0 → 0 < ω q t) →
            ∃ x y : Finset (Fin 6), x ∈ Φ v ∧ y ∈ Φ v ∧ x ∈ C ∧ y ∈ C ∧ x ≠ y := by
          intro p q pq hpq Rpq νp h1 h2
          have pos : ∃ s t, s ≠ t ∧ 0 < μ s * ν p ∧ 0 < μ t * ν p := by
            obtain ⟨s, t, st, a1, a2⟩ := h.two_pos (v := v) (μ := ν p • μ) (fun t ht => by
                refine mem_T.1 (hμs t fun z => ht ?_)
                simp [z])
              (by simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
                  rw [← smul_sum, (mem_ker_dep.1 hμ).1, smul_zero])
              (by obtain ⟨t, ht⟩ := Function.ne_iff.1 hμ0
                  exact ⟨t, mul_ne_zero νp ht⟩)
            simp only [Pi.smul_apply, smul_eq_mul] at a1 a2
            exact ⟨s, t, st, by rwa [mul_comm], by rwa [mul_comm]⟩
          obtain ⟨s, t, st, a1, a2⟩ := pos
          have one : ∀ t, 0 < μ t * ν p → ({t, p, q} : Finset (Fin 6)) ∈ Φ v ∧ ({t, p, q} : Finset (Fin 6)) ∈ C ∧
              t ∈ T N c v := by
            intro t ht
            have tT : t ∈ T N c v := hμs t fun z => by rw [z, zero_mul] at ht; exact lt_irrefl _ ht
            have pn : p ∉ T N c v := mem_compl.1 (hU ▸ hpq ▸ mem_insert_self _ _)
            have qn : q ∉ T N c v := mem_compl.1 (hU ▸ hpq ▸ mem_insert_of_mem (mem_singleton_self _))
            have tp : t ≠ p := fun z => pn (z ▸ tT)
            have tq : t ≠ q := fun z => qn (z ▸ tT)
            have mem : ({t, p, q} : Finset (Fin 6)) ∈ C :=
              cyc t p q tp tq pq (Or.inl (by rw [h1]; exact ht)) Rpq (Or.inl (h2 t ht))
            refine ⟨mem_filter.2 ⟨mem, fun j hj => ?_⟩, mem, tT⟩
            by_contra nj
            have : j ∈ ({p, q} : Finset (Fin 6)) := hpq ▸ hU ▸ mem_compl.2 nj
            exact mem_compl.1 hj (mem_insert_of_mem this)
          refine ⟨_, _, (one s a1).1, (one t a2).1, (one s a1).2.1, (one t a2).2.1, fun z => ?_⟩
          have : s ∈ ({t, p, q} : Finset (Fin 6)) := z ▸ mem_insert_self _ _
          rcases mem_insert.1 this with q1 | q1
          · exact st q1
          · exact mem_compl.1 (hU ▸ hpq ▸ q1) (one s a1).2.2
        have wνn : ν w ≠ 0 := by
          intro z
          rw [z, zero_mul] at both
          exact (mul_ne_zero νu su.ne') (neg_eq_zero.1 both.symm)
        have ω1 : ∀ t p, μ p = 0 → ω t p = μ t * ν p := fun t p z => by rw [ωμ, z]; ring
        have sign : ∀ t p q, μ p = 0 → μ q = 0 → ∀ sp sq : ℝ, 0 < sp → 0 < sq → ν q * sq = -(ν p * sp) →
            0 < μ t * ν p → 0 < ω q t := by
          intro t p q zp zq sp sq hsp hsq eq pos
          have : ω q t = -(μ t * ν q) := by rw [ωμ, zq]; ring
          rw [this]
          have : (μ t * ν q) * sq = -((μ t * ν p) * sp) := by linear_combination (μ t) * eq
          have : (μ t * ν q) * sq < 0 := by rw [this]; exact neg_neg_of_pos (mul_pos pos hsp)
          exact neg_pos.2 (neg_of_mul_neg_left this hsq.le)
        rcases Rtot u w uw with r | r
        · exact main u w uw rfl r νu (fun t => ω1 t u μu)
            (fun t => sign t u w μu μw _ _ su sw both)
        · exact main w u uw.symm (pair_comm _ _) r wνn (fun t => ω1 t w μw)
            (fun t => sign t w u μw μu _ _ sw su (by linarith only [nueq]))
      rw [e]
      exact one_lt_card.2 ⟨x, ex, y, ey, hxy⟩
  calc ∑ v ∈ V, ((T N c v).card - 2) ≤ ∑ v ∈ V, (Φ v).card := sum_le_sum low
    _ = (V.biUnion Φ).card := (card_biUnion dis).symm
    _ ≤ C.card := card_le_card (biUnion_subset.2 fun _ _ => filter_subset _ _)
    _ ≤ 8 := C8

set_option maxHeartbeats 1000000 in
/-- The theorem for six inequalities none of which can be left out. -/
theorem SixGood.locallyRupert (h : SixGood N c) : ∃ V : Finset ℝ³, convexHull ℝ (V : Set ℝ³) = cut N c ∧ IsLocallyRupert V := by
  classical
  have fin : ((cut N c).extremePoints ℝ).Finite := by
    refine Set.Finite.of_finite_image (f := T N c) (Set.toFinite _) fun v hv w _ e => ?_
    obtain ⟨s, hs, s3⟩ := exists_subset_card_eq (SixGood.three_le hv)
    exact h.unique s3 hs (e ▸ hs)
  set V := fin.toFinset with hVd
  have hV : ∀ v, v ∈ V ↔ v ∈ (cut N c).extremePoints ℝ := fun v => fin.mem_toFinset
  have VS : (V : Set ℝ³) = (cut N c).extremePoints ℝ := fin.coe_toFinset
  have closed : IsClosed (cut N c) := by
    simp only [cut, Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_le (by fun_prop) continuous_const
  have convex : Convex ℝ (cut N c) := by
    simp only [cut, Set.ofPred_forall]
    exact convex_iInter fun f => convex_halfSpace_le (innerₗ ℝ³ (N f)).isLinear (c f)
  have compact : IsCompact (cut N c) := Metric.isCompact_of_isClosed_isBounded closed h.bdd
  have hull : convexHull ℝ (V : Set ℝ³) = cut N c := by
    have := closure_convexHull_extremePoints compact convex
    rwa [← VS, (V.finite_toSet.isClosed_convexHull ℝ).closure_eq] at this
  refine ⟨V, hull, ?_⟩
  have int : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty := by
    obtain ⟨z, hz⟩ := h.strict
    have ho : IsOpen (⋂ f, {x : ℝ³ | ⟪N f, x⟫ < c f}) :=
      isOpen_iInter_of_finite fun f => isOpen_lt (by fun_prop) continuous_const
    have hs : (⋂ f, {x : ℝ³ | ⟪N f, x⟫ < c f}) ⊆ cut N c := fun x hx f => (Set.mem_iInter.1 hx f).le
    rw [hull]
    exact ⟨z, interior_maximal hs ho (Set.mem_iInter.2 hz)⟩
  by_cases c6 : V.card ≤ 6
  · exact atMostSixVerticesLocallyRupert V c6 int
  set F : Fin 6 → Finset ℝ³ := fun f => V.filter fun v => f ∈ T N c v with hF
  set E : Fin 6 → Fin 6 → Finset ℝ³ := fun f g => V.filter fun v => f ∈ T N c v ∧ g ∈ T N c v with hE
  have E2 : ∀ f g, f ≠ g → (E f g).card ≤ 2 := by
    intro f g hfg
    by_contra hc
    obtain ⟨a, ha, b, hb, d, hd, ab, ad, bd⟩ := two_lt_card.1 (not_le.1 hc)
    simp only [hE, mem_filter] at ha hb hd
    exact h.line hfg ((hV _).1 ha.1) ((hV _).1 hb.1) ((hV _).1 hd.1) ha.2.1 ha.2.2 hb.2.1 hb.2.2 hd.2.1 hd.2.2
      ab ad bd
  have three : ∀ v ∈ V, 3 ≤ (T N c v).card := fun v hv => SixGood.three_le ((hV v).1 hv)
  have star : ∀ f, ∑ g ∈ univ.erase f, (E f g).card = ∑ v ∈ F f, ((T N c v).card - 1) := by
    intro f
    have e1 : ∀ g, E f g = (F f).filter fun v => g ∈ T N c v := fun g => by
      simp only [hE, hF, filter_filter]
    simp only [e1, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    rw [← card_filter, filter_mem_eq_inter, erase_inter, univ_inter, card_erase_of_mem (mem_filter.1 hv).2]
  have F5 : ∀ f, (F f).card ≤ 5 := by
    intro f
    have h1 : ∑ g ∈ univ.erase f, (E f g).card ≤ ∑ g ∈ univ.erase f, 2 :=
      sum_le_sum fun g hg => E2 f g (ne_of_mem_erase hg).symm
    have h2 : ∑ v ∈ F f, 2 ≤ ∑ v ∈ F f, ((T N c v).card - 1) :=
      sum_le_sum fun v hv => by have := three v (mem_filter.1 hv).1; omega
    rw [star] at h1
    have := h2.trans h1
    simp at this
    omega
  have total : ∑ f, (F f).card = ∑ v ∈ V, (T N c v).card := by
    simp only [hF, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  have T4 : ∀ v ∈ V, (T N c v).card ≤ 4 := by
    intro v hv
    by_contra h5
    obtain ⟨u, hu⟩ : ∃ u, ∀ t ∉ T N c v, t = u := by
      have : (T N c v)ᶜ.card ≤ 1 := by rw [card_compl, Fintype.card_fin]; omega
      rcases (T N c v)ᶜ.eq_empty_or_nonempty with e | ⟨u, hu⟩
      · exact ⟨0, fun t ht => absurd (mem_compl.2 ht) (e ▸ notMem_empty t)⟩
      · exact ⟨u, fun t ht => card_le_one.1 this t (mem_compl.2 ht) u hu⟩
    have sub : V.erase v ⊆ F u := by
      intro w hw
      refine mem_filter.2 ⟨mem_of_mem_erase hw, by_contra fun nu => ne_of_mem_erase hw ?_⟩
      have : T N c w ⊆ T N c v := fun t ht => by_contra fun nt => nu (hu t nt ▸ ht)
      obtain ⟨s, hs, s3⟩ := exists_subset_card_eq (three w (mem_of_mem_erase hw))
      exact h.unique s3 hs (hs.trans this)
    have := (card_le_card sub).trans (F5 u)
    rw [card_erase_of_mem hv] at this
    omega
  have W := h.weights V hV T4
  by_cases c7 : V.card = 7
  · -- some face has four corners
    obtain ⟨f, hf⟩ : ∃ f, 4 ≤ (F f).card := by
      by_contra hc
      push Not at hc
      have h1 : ∑ f, (F f).card ≤ ∑ f : Fin 6, 3 := sum_le_sum fun f _ => Nat.le_of_lt_succ (hc f)
      have h2 : ∑ v ∈ V, 3 ≤ ∑ v ∈ V, (T N c v).card := sum_le_sum three
      simp [c7] at h1 h2
      omega
    set face : Set ℝ³ := {x | x ∈ cut N c ∧ ⟪N f, x⟫ = c f} with hface
    have ext : IsExtreme ℝ (cut N c) face := by
      refine ⟨fun x hx => hx.1, fun a ha b hb x hx hs => ⟨ha, ?_⟩⟩
      obtain ⟨α, β, hα, hβ, h1, e⟩ := hs
      have hx' := hx.2
      rw [← e, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hx'
      have hb' : β = 1 - α := by linarith only [h1]
      subst hb'
      exact le_antisymm (ha f) (by nlinarith only [hα, hβ, hx', hb f])
    have conv : Convex ℝ face := convex.inter (convex_hyperplane (innerₗ ℝ³ (N f)).isLinear (c f))
    have pts : face.extremePoints ℝ = (F f : Set ℝ³) := by
      rw [ext.extremePoints_eq]
      ext x
      simp only [Set.mem_inter_iff, hF, coe_filter, Set.mem_ofPred_eq, hV, mem_T, hface]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a.2⟩, fun ⟨a, b⟩ => ⟨⟨a.1, b⟩, a⟩⟩
    have n3 : (face.extremePoints ℝ).ncard ≠ 3 := by rw [pts, Set.ncard_coe_finset]; omega
    have Ff : ∀ x ∈ F f, x ∈ face := fun x hx =>
      ⟨((hV x).1 (mem_filter.1 hx).1).1, mem_T.1 (mem_filter.1 hx).2⟩
    have dim : (affineSpan ℝ face).finDim = 2 := by
      have N0 : N f ≠ 0 := by
        obtain ⟨x, hx⟩ := card_pos.1 (show 0 < (F f).card by omega)
        exact h.ne_zero (Ff x hx).2
      have le : vectorSpan ℝ face ≤ (ℝ ∙ N f)ᗮ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
        change ⟪N f, a - b⟫ = 0
        rw [inner_sub_right, ha.2, hb.2, sub_self]
      have d2 : Module.finrank ℝ (ℝ ∙ N f)ᗮ = 2 := by
        have := (ℝ ∙ N f).finrank_add_finrank_orthogonal
        rw [finrank_span_singleton N0, finrank_euclideanSpace_fin] at this
        omega
      have up := (Submodule.finrank_mono le).trans d2.le
      have low : 2 ≤ Module.finrank ℝ (vectorSpan ℝ face) := by
        by_contra hc
        have col : Collinear ℝ face := by
          rw [collinear_iff_finrank_le_one]; omega
        obtain ⟨p0, d, hd⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 col
        obtain ⟨a, ha, b, hb, e, he, ab, ae, be⟩ := two_lt_card.1 (show 2 < (F f).card by omega)
        have ex : ∀ x ∈ F f, x ∈ face.extremePoints ℝ := fun x hx => by rw [pts]; exact hx
        obtain ⟨ra, hra⟩ := hd a (Ff a ha)
        obtain ⟨rb, hrb⟩ := hd b (Ff b hb)
        obtain ⟨re, hre⟩ := hd e (Ff e he)
        simp only [vadd_eq_add] at hra hrb hre
        have mid : ∀ x y z : ℝ³, x ∈ face.extremePoints ℝ → y ∈ face → z ∈ face → ∀ rx ry rz : ℝ,
            x = rx • d + p0 → y = ry • d + p0 → z = rz • d + p0 → ry < rx → rx < rz → x ≠ y → False := by
          intro x y z hx hy hz rx ry rz ex1 ey ez l1 l2 ne
          have pos : 0 < rz - ry := by linarith only [l1, l2]
          have : x ∈ openSegment ℝ y z := by
            refine ⟨(rz - rx) / (rz - ry), (rx - ry) / (rz - ry), div_pos (by linarith only [l2]) pos,
              div_pos (by linarith only [l1]) pos, by field_simp; ring, ?_⟩
            rw [ex1, ey, ez]
            match_scalars <;> field_simp <;> ring
          exact ne (hx.2 hy hz this).symm
        have rne : ∀ x y : ℝ³, ∀ rx ry : ℝ, x = rx • d + p0 → y = ry • d + p0 → x ≠ y → rx ≠ ry :=
          fun x y rx ry ex1 ey ne e => ne (by rw [ex1, ey, e])
        have n1 := rne a b ra rb hra hrb ab
        have n2 := rne a e ra re hra hre ae
        have n3 := rne b e rb re hrb hre be
        rcases lt_or_gt_of_ne n1 with l1 | l1 <;> rcases lt_or_gt_of_ne n2 with l2 | l2 <;>
          rcases lt_or_gt_of_ne n3 with l3 | l3
        all_goals first
          | (exfalso; linarith only [l1, l2, l3])
          | exact mid a b e (ex a ha) (Ff b hb) (Ff e he) ra rb re hra hrb hre l1 l2 ab
          | exact mid a e b (ex a ha) (Ff e he) (Ff b hb) ra re rb hra hre hrb l2 l1 ae
          | exact mid b a e (ex b hb) (Ff a ha) (Ff e he) rb ra re hrb hra hre l1 l3 ab.symm
          | exact mid b e a (ex b hb) (Ff e he) (Ff a ha) rb re ra hrb hre hra l3 l1 be
          | exact mid e a b (ex e he) (Ff a ha) (Ff b hb) re ra rb hre hra hrb l2 l3 ae.symm
          | exact mid e b a (ex e he) (Ff b hb) (Ff a ha) re rb ra hre hrb hra l3 l2 be.symm
      have e2 : Module.finrank ℝ (affineSpan ℝ face).direction = 2 := by
        rw [direction_affineSpan]; omega
      have nb : affineSpan ℝ face ≠ ⊥ := by
        obtain ⟨x, hx⟩ := card_pos.1 (show 0 < (F f).card by omega)
        intro e
        have := subset_affineSpan ℝ face (Ff x hx)
        rw [e] at this
        exact this
      rw [AffineSubspace.finDim_eq_finrank nb, e2]
      rfl
    refine nonSimplicialSevenVerticesLocallyRupert V c7.le int face ?_ n3
    rw [hull]
    exact ⟨ext, dim, conv⟩
  -- eight vertices, three planes through each
  have s1 : ∑ v ∈ V, 1 ≤ ∑ v ∈ V, ((T N c v).card - 2) :=
    sum_le_sum fun v hv => by have := three v hv; omega
  have V8 : V.card = 8 := by
    have := s1.trans W
    simp at this
    omega
  have T3 : ∀ v ∈ V, (T N c v).card = 3 := by
    intro v hv
    by_contra ne
    have : ∑ v ∈ V, 1 < ∑ v ∈ V, ((T N c v).card - 2) :=
      sum_lt_sum (fun v hv => by have := three v hv; omega) ⟨v, hv, by have := three v hv; omega⟩
    simp at this
    omega
  have Fsum : ∑ f, (F f).card = 24 := by
    rw [total, sum_congr rfl T3]; simp [V8]
  have E02 : ∀ f g, f ≠ g → (E f g).card = 0 ∨ (E f g).card = 2 := by
    intro f g hfg
    rcases (E f g).eq_empty_or_nonempty with e | ⟨v, hv⟩
    · exact Or.inl (by rw [e, card_empty])
    obtain ⟨vV, fv, gv⟩ := mem_filter.1 hv
    obtain ⟨w, hw, ne, fw, gw⟩ := h.edge ((hV v).1 vV) (T3 v vV) fv gv hfg
    have : 1 < (E f g).card :=
      one_lt_card.2 ⟨w, mem_filter.2 ⟨(hV w).2 hw, fw, gw⟩, v, hv, ne⟩
    exact Or.inr (by have := E2 f g hfg; omega)
  have nbr : ∀ f, ∑ g ∈ univ.erase f, (E f g).card = 2 * (F f).card := by
    intro f
    rw [star, sum_congr rfl fun v hv => by rw [T3 v (mem_filter.1 hv).1]]
    simp [mul_comm]
  have union : ∀ f g, (V.filter fun v => f ∈ T N c v ∨ g ∈ T N c v).card + (E f g).card = (F f).card + (F g).card := by
    intro f g
    simp only [hE, hF, filter_or, filter_and]
    exact card_union_add_card_inter _ _
  by_cases cover : ∃ f g, f ≠ g ∧ (E f g).card = 2 ∧ ∀ v ∈ V, f ∈ T N c v ∨ g ∈ T N c v
  · obtain ⟨f, g, hfg, e2, all⟩ := cover
    obtain ⟨p, q, pq, e⟩ := card_eq_two.1 e2
    have hp : p ∈ E f g := by rw [e]; simp
    have hq : q ∈ E f g := by rw [e]; simp
    obtain ⟨pV, fp, gp⟩ := mem_filter.1 hp
    obtain ⟨qV, fq, gq⟩ := mem_filter.1 hq
    let φ : Fin 6 → ℝ³ →ᵃ[ℝ] ℝ := fun f => (innerₗ ℝ³ (N f)).toAffineMap - AffineMap.const ℝ ℝ³ (c f)
    have φv : ∀ f x, φ f x = ⟪N f, x⟫ - c f := fun f x => rfl
    have φ0 : ∀ f x, f ∈ T N c x → φ f x = 0 := fun f x hx => by rw [φv, mem_T.1 hx, sub_self]
    have φle : ∀ f, ∀ x ∈ V, φ f x ≤ 0 := fun f x hx => by
      rw [φv]; linarith only [((hV x).1 hx).1 f]
    have ne : ∀ f, ∃ x ∈ V, φ f x ≠ 0 := by
      intro f
      by_contra hc
      push Not at hc
      have : V ⊆ F f := fun x hx => by
        refine mem_filter.2 ⟨hx, mem_T.2 ?_⟩
        have := hc x hx
        rw [φv] at this
        linarith only [this]
      have := (card_le_card this).trans (F5 f)
      omega
    refine twoFacesWithAllVerticesLocally V (φ f) (φ g) p q ?_ pV qV pq (φ0 _ _ fp) (φ0 _ _ fq)
      (φ0 _ _ gp) (φ0 _ _ gq) (fun v hv => ⟨φle f v hv, φle g v hv, ?_⟩) (ne f) (ne g)
    · have := convex.convexIndependent_extremePoints
      rw [← VS] at this
      exact this
    · exact (all v hv).imp (φ0 _ _) (φ0 _ _)
  -- otherwise the solid is a combinatorial cube
  have no5 : ∀ f g, f ≠ g → (F f).card = 5 → (F g).card = 5 → False := by
    intro f g hfg a b
    have u := union f g
    have le : (V.filter fun v => f ∈ T N c v ∨ g ∈ T N c v).card ≤ V.card := card_filter_le _ _
    rcases E02 f g hfg with e | e
    · omega
    refine cover ⟨f, g, hfg, e, fun v hv => ?_⟩
    have : (V.filter fun v => f ∈ T N c v ∨ g ∈ T N c v) = V := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    exact (mem_filter.1 (show v ∈ V.filter fun v => f ∈ T N c v ∨ g ∈ T N c v by rw [this]; exact hv)).2
  have all4 : ∀ f, (F f).card = 4 := by
    -- neighbors of a face: as many as its corners
    set A : Fin 6 → Finset (Fin 6) := fun f => (univ.erase f).filter fun g => (E f g).card = 2 with hA
    have Ac : ∀ f, (A f).card = (F f).card := by
      intro f
      have : ∑ g ∈ univ.erase f, (E f g).card = ∑ g ∈ univ.erase f, if (E f g).card = 2 then 2 else 0 := by
        refine sum_congr rfl fun g hg => ?_
        rcases E02 f g (ne_of_mem_erase hg).symm with e | e <;> simp [e]
      rw [nbr, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul] at this
      simp only [hA]
      omega
    have Am : ∀ f g, g ∈ A f ↔ g ≠ f ∧ (E f g).card = 2 := fun f g => by simp [hA]
    have Esymm : ∀ f g, E f g = E g f := fun f g => by simp only [hE, and_comm]
    have Asymm : ∀ f g, g ∈ A f → f ∈ A g := fun f g hg => by
      rw [Am] at hg ⊢; exact ⟨hg.1.symm, Esymm f g ▸ hg.2⟩
    have full : ∀ f, (F f).card = 5 → ∀ g ≠ f, g ∈ A f := by
      intro f h5 g hg
      have : A f = univ.erase f := eq_of_subset_of_card_le (filter_subset _ _) (by simp [Ac, h5])
      rw [this]; exact mem_erase.2 ⟨hg, mem_univ _⟩
    have ge4 : ∀ b, 4 ≤ (F b).card := by
      intro b
      by_contra hb
      obtain ⟨g, hg⟩ : ∃ g, (F g).card = 5 := by
        by_contra hc
        push Not at hc
        have : ∑ f, (F f).card < ∑ f : Fin 6, 4 :=
          sum_lt_sum (fun f _ => by have := F5 f; have := hc f; omega) ⟨b, mem_univ _, by omega⟩
        simp at this
        omega
      have gb : g ≠ b := fun e => by rw [e] at hg; omega
      have rest : ∀ f, f ≠ g → (F f).card ≤ 4 := fun f hf => by
        have := F5 f
        have : (F f).card ≠ 5 := fun e => no5 f g hf e hg
        omega
      have split : ∀ x : Fin 6, x ≠ g → x ≠ b → (F x).card = 4 ∧ (F b).card = 3 := by
        intro x xg xb
        have h1 := sum_erase_add univ (fun f => (F f).card) (mem_univ g)
        have h2 := sum_erase_add (univ.erase g) (fun f => (F f).card) (mem_erase.2 ⟨gb.symm, mem_univ b⟩)
        have h3 := sum_erase_add ((univ.erase g).erase b) (fun f => (F f).card)
          (mem_erase.2 ⟨xb, mem_erase.2 ⟨xg, mem_univ x⟩⟩)
        have h4 : ∑ f ∈ ((univ.erase g).erase b).erase x, (F f).card ≤ ∑ f ∈ ((univ.erase g).erase b).erase x, 4 :=
          sum_le_sum fun f hf => rest f (ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hf)))
        have c3 : (((univ.erase g).erase b).erase x).card = 3 := by
          rw [card_erase_of_mem (mem_erase.2 ⟨xb, mem_erase.2 ⟨xg, mem_univ x⟩⟩),
            card_erase_of_mem (mem_erase.2 ⟨gb.symm, mem_univ b⟩), card_erase_of_mem (mem_univ g)]
          simp
        rw [sum_const, c3, smul_eq_mul] at h4
        have := rest x xg
        omega
      have bA : g ∈ A b := Asymm _ _ (full g hg b gb.symm)
      -- the two faces `a`, `a'` that are not next to `b`
      have b3 : (F b).card = 3 := by
        obtain ⟨x, hx⟩ : ∃ x : Fin 6, x ∉ ({g, b} : Finset (Fin 6)) := by
          refine not_forall.1 fun hc => ?_
          have := card_le_card (show (univ : Finset (Fin 6)) ⊆ {g, b} from fun x _ => hc x)
          rw [card_pair gb] at this
          simp at this
        simp only [mem_insert, mem_singleton, not_or] at hx
        exact (split x hx.1 hx.2).2
      set W' := (univ.erase b) \ A b with hW
      have W2 : W'.card = 2 := by
        rw [hW, card_sdiff_of_subset (show A b ⊆ univ.erase b from filter_subset _ _), Ac, b3]
        simp
      obtain ⟨a, a', aa, eW⟩ := card_eq_two.1 W2
      have am : a ∈ W' := by rw [eW]; simp
      have am' : a' ∈ W' := by rw [eW]; simp
      simp only [hW, mem_sdiff, mem_erase, mem_univ, and_true] at am am'
      have ag : a ≠ g := fun e => am.2 (e ▸ bA)
      have ag' : a' ≠ g := fun e => am'.2 (e ▸ bA)
      have nb : ∀ x, x ≠ g → x ≠ b → x ∉ A b → A x = (univ.erase x).erase b := by
        intro x xg xb xn
        refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
        · refine mem_erase.2 ⟨fun e => xn (Asymm _ _ (e ▸ hy)), filter_subset _ _ hy⟩
        · rw [Ac, (split x xg xb).1, card_erase_of_mem (mem_erase.2 ⟨xb.symm, mem_univ _⟩),
            card_erase_of_mem (mem_univ _)]
          simp
      have Aa := nb a ag am.1 am.2
      have Aa' := nb a' ag' am'.1 am'.2
      set R' := ((A b).erase g) with hR
      have R2 : R'.card = 2 := by rw [hR, card_erase_of_mem bA, Ac, b3]
      obtain ⟨d, e, de, eR⟩ := card_eq_two.1 R2
      have dm : d ∈ R' := by rw [eR]; simp
      have em : e ∈ R' := by rw [eR]; simp
      simp only [hR, mem_erase] at dm em
      have db : d ≠ b := (Am _ _ |>.1 dm.2).1
      have eb : e ≠ b := (Am _ _ |>.1 em.2).1
      have da : d ≠ a := fun q => am.2 (q ▸ dm.2)
      have da' : d ≠ a' := fun q => am'.2 (q ▸ dm.2)
      -- `d` is next to `g`, `b`, `a`, `a'`, so not to `e`
      have de0 : e ∉ A d := by
        intro hde
        have sub : ({e, g, b, a, a'} : Finset (Fin 6)) ⊆ A d := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact hde
          · exact Asymm _ _ (full _ hg d dm.1)
          · exact Asymm _ _ dm.2
          · exact Asymm _ _ (by rw [Aa]; exact mem_erase.2 ⟨db, mem_erase.2 ⟨da, mem_univ _⟩⟩)
          · exact Asymm _ _ (by rw [Aa']; exact mem_erase.2 ⟨db, mem_erase.2 ⟨da', mem_univ _⟩⟩)
        have c5 : ({e, g, b, a, a'} : Finset (Fin 6)).card = 5 := by
          have ea : e ≠ a := fun q => am.2 (q ▸ em.2)
          have ea' : e ≠ a' := fun q => am'.2 (q ▸ em.2)
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair aa]
          · simp [am.1.symm, am'.1.symm]
          · simp [gb, ag.symm, ag'.symm]
          · simp [em.1, eb, ea, ea']
        have := card_le_card sub
        rw [c5, Ac, (split d dm.1 db).1] at this
        omega
      -- the corners of `b` lie on `g` and one of `d`, `e`
      have sub : F b ⊆ (univ : Finset (Fin 2)).image (fun i => if h : (V.filter fun v => ({b, g, ![d, e] i} : Finset _) ⊆ T N c v).Nonempty then h.choose else 0) := by
        intro v hv
        obtain ⟨vV, bv⟩ := mem_filter.1 hv
        have inA : ∀ y ∈ T N c v, y ≠ b → y ∈ A b := by
          intro y hy yb
          refine (Am _ _).2 ⟨yb, (E02 b y yb.symm).resolve_left fun z => ?_⟩
          exact (card_pos.2 ⟨v, mem_filter.2 ⟨vV, bv, hy⟩⟩).ne' z
        have r2 : ((T N c v).erase b).card = 2 := by rw [card_erase_of_mem bv, T3 v vV]
        have rs : (T N c v).erase b ⊆ {g, d, e} := by
          intro y hy
          have := inA y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
          by_cases yg : y = g
          · simp [yg]
          have : y ∈ R' := mem_erase.2 ⟨yg, this⟩
          rw [eR] at this
          simp only [mem_insert, mem_singleton] at this ⊢
          exact Or.inr this
        have notde : ¬ (d ∈ T N c v ∧ e ∈ T N c v) := fun ⟨p, q⟩ =>
          de0 ((Am _ _).2 ⟨de.symm, (E02 d e de).resolve_left (card_pos.2 ⟨v, mem_filter.2 ⟨vV, p, q⟩⟩).ne'⟩)
        have gv : g ∈ T N c v := by
          by_contra ng
          have : (T N c v).erase b ⊆ {d, e} := fun y hy => by
            have := rs hy
            simp only [mem_insert, mem_singleton] at this ⊢
            exact this.resolve_left fun q => ng (q ▸ mem_of_mem_erase hy)
          have eq := eq_of_subset_of_card_le this (by rw [r2, card_pair de])
          exact notde ⟨mem_of_mem_erase (eq.symm ▸ mem_insert_self _ _),
            mem_of_mem_erase (eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))⟩
        have : ∃ i : Fin 2, ![d, e] i ∈ T N c v := by
          obtain ⟨y, hy, yg⟩ : ∃ y ∈ (T N c v).erase b, y ≠ g := by
            obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.1 (show 1 < ((T N c v).erase b).card by omega)
            by_cases q : x = g
            · exact ⟨y, hy, fun r => xy (q.trans r.symm)⟩
            · exact ⟨x, hx, q⟩
          have := rs hy
          simp only [mem_insert, mem_singleton] at this
          rcases this with q | q | q
          · exact absurd q yg
          · exact ⟨0, by simpa [← q] using mem_of_mem_erase hy⟩
          · exact ⟨1, by simpa [← q] using mem_of_mem_erase hy⟩
        obtain ⟨i, hi⟩ := this
        have s3 : ({b, g, ![d, e] i} : Finset (Fin 6)).card = 3 := by
          have : ![d, e] i ≠ b ∧ ![d, e] i ≠ g := by
            fin_cases i
            · exact ⟨db, dm.1⟩
            · exact ⟨eb, em.1⟩
          rw [card_insert_of_notMem, card_pair this.2.symm]
          simp [gb.symm, this.1.symm]
        have vs : ({b, g, ![d, e] i} : Finset _) ⊆ T N c v := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> assumption
        have ne : (V.filter fun v => ({b, g, ![d, e] i} : Finset _) ⊆ T N c v).Nonempty :=
          ⟨v, mem_filter.2 ⟨vV, vs⟩⟩
        refine mem_image.2 ⟨i, mem_univ _, ?_⟩
        rw [dite_eq_left ne]
        exact h.unique s3 (mem_filter.1 ne.choose_spec).2 vs
      have := (card_le_card sub).trans card_image_le
      simp [b3] at this
    intro f
    by_contra ne
    have : (F f).card = 5 := by have := ge4 f; have := F5 f; omega
    have : ∑ g, (F g).card = 25 := by
      have r : ∀ g ∈ univ.erase f, (F g).card = 4 := fun g hg => by
        have := ge4 g
        have := F5 g
        have : (F g).card ≠ 5 := fun e => no5 g f (ne_of_mem_erase hg) e (by assumption)
        omega
      rw [← sum_erase_add univ _ (mem_univ f), sum_congr rfl r, sum_const, card_erase_of_mem (mem_univ f)]
      simp
      omega
    omega
  have opp : ∀ f, ∃ g, g ≠ f ∧ (E f g).card = 0 ∧ ∀ x, x ≠ f → x ≠ g → (E f x).card = 2 := by
    intro f
    set Z := (univ.erase f).filter fun g => ¬ (E f g).card = 2 with hZ
    have Z1 : Z.card = 1 := by
      have h1 := card_filter_add_card_filter_not (s := univ.erase f) (fun g => (E f g).card = 2)
      have : ∑ g ∈ univ.erase f, (E f g).card = ∑ g ∈ univ.erase f, if (E f g).card = 2 then 2 else 0 := by
        refine sum_congr rfl fun g hg => ?_
        rcases E02 f g (ne_of_mem_erase hg).symm with e | e <;> simp [e]
      rw [nbr, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, all4] at this
      rw [card_erase_of_mem (mem_univ f)] at h1
      simp only [card_univ, Fintype.card_fin] at h1
      rw [hZ]; omega
    obtain ⟨g, hg⟩ := card_eq_one.1 Z1
    have gm : g ∈ Z := by rw [hg]; simp
    obtain ⟨ge, g2⟩ := mem_filter.1 gm
    have gf := ne_of_mem_erase ge
    refine ⟨g, gf, (E02 f g gf.symm).resolve_right g2, fun x xf xg => ?_⟩
    by_contra ne
    have : x ∈ Z := mem_filter.2 ⟨mem_erase.2 ⟨xf, mem_univ _⟩, ne⟩
    rw [hg, mem_singleton] at this
    exact xg this
  choose σ σne σ0 σ2 using opp
  have Esymm : ∀ f g, E f g = E g f := fun f g => by simp only [hE, and_comm]
  have uniq : ∀ f g, g ≠ f → (E f g).card = 0 → g = σ f := fun f g gf z => by
    by_contra ne
    have := σ2 f g gf ne
    omega
  have σσ : ∀ f, σ (σ f) = f := fun f =>
    (uniq (σ f) f (σne f).symm (by rw [Esymm]; exact σ0 f)).symm
  have one : ∀ f, ∀ v ∈ V, (f ∈ T N c v ∨ σ f ∈ T N c v) ∧ ¬ (f ∈ T N c v ∧ σ f ∈ T N c v) := by
    intro f v hv
    have u := union f (σ f)
    rw [σ0, all4, all4] at u
    have eq : (V.filter fun v => f ∈ T N c v ∨ σ f ∈ T N c v) = V :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    refine ⟨(mem_filter.1 (show v ∈ V.filter fun v => f ∈ T N c v ∨ σ f ∈ T N c v by rw [eq]; exact hv)).2, fun ⟨a, b⟩ => ?_⟩
    have : v ∈ E f (σ f) := mem_filter.2 ⟨hv, a, b⟩
    rw [card_eq_zero.1 (σ0 f)] at this
    exact notMem_empty _ this
  -- three pairs of opposite faces
  have pick : ∀ s : Finset (Fin 6), s.card < 6 → ∃ x, x ∉ s := by
    intro s hs
    refine not_forall.1 fun hc => ?_
    have := card_le_card (show (univ : Finset (Fin 6)) ⊆ s from fun x _ => hc x)
    simp at this
    omega
  set a0 : Fin 6 := 0 with ha0
  obtain ⟨b0, hb0⟩ := pick {a0, σ a0} (card_le_two.trans_lt (by omega))
  obtain ⟨c0, hc0⟩ := pick {a0, σ a0, b0, σ b0} (card_le_four.trans_lt (by omega))
  simp only [mem_insert, mem_singleton, not_or] at hb0 hc0
  set A : Fin 2 → Fin 6 := ![a0, σ a0] with hA
  set B : Fin 2 → Fin 6 := ![b0, σ b0] with hB
  set C : Fin 2 → Fin 6 := ![c0, σ c0] with hC
  have flip : ∀ {x y : Fin 6}, x ≠ y → x ≠ σ y → σ x ≠ y ∧ σ x ≠ σ y := fun {x y} h1 h2 =>
    ⟨fun e => h2 (by rw [← e, σσ]), fun e => h1 (by rw [← σσ x, e, σσ])⟩
  have AB : ∀ i j, A i ≠ B j := by
    intro i j
    have f1 := flip hb0.1 hb0.2
    fin_cases i <;> fin_cases j
    · exact Ne.symm hb0.1
    · exact f1.1.symm
    · exact Ne.symm hb0.2
    · exact f1.2.symm
  have AC : ∀ i k, A i ≠ C k := by
    intro i k
    have f1 := flip hc0.1 hc0.2.1
    fin_cases i <;> fin_cases k
    · exact Ne.symm hc0.1
    · exact f1.1.symm
    · exact Ne.symm hc0.2.1
    · exact f1.2.symm
  have BC : ∀ j k, B j ≠ C k := by
    intro j k
    have f1 := flip hc0.2.2.1 hc0.2.2.2
    fin_cases j <;> fin_cases k
    · exact Ne.symm hc0.2.2.1
    · exact f1.1.symm
    · exact Ne.symm hc0.2.2.2
    · exact f1.2.symm
  have two : ∀ (X : Fin 2 → Fin 6), X 1 = σ (X 0) → ∀ v ∈ V, ∃ i, ∀ s, (X s ∈ T N c v ↔ i = s) := by
    intro X hX v hv
    obtain ⟨o, no⟩ := one (X 0) v hv
    rw [← hX] at o no
    rcases o with o | o
    · refine ⟨0, fun s => ?_⟩
      fin_cases s
      · simpa using o
      · simpa using fun q => no ⟨o, q⟩
    · refine ⟨1, fun s => ?_⟩
      fin_cases s
      · simpa using fun q => no ⟨q, o⟩
      · simpa using o
  have XA : A 1 = σ (A 0) := rfl
  have XB : B 1 = σ (B 0) := rfl
  have XC : C 1 = σ (C 0) := rfl
  have three' : ∀ i j k, ({A i, B j, C k} : Finset (Fin 6)).card = 3 := fun i j k =>
    card_eq_three.2 ⟨_, _, _, AB i j, AC i k, BC j k, rfl⟩
  have sub3 : ∀ (v : ℝ³) i j k, A i ∈ T N c v → B j ∈ T N c v → C k ∈ T N c v → ({A i, B j, C k} : Finset _) ⊆ T N c v := by
    intro v i j k a b d y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have ex : ∀ i j k, ∃ v ∈ V, A i ∈ T N c v ∧ B j ∈ T N c v ∧ C k ∈ T N c v := by
    have ch : ∀ v : V, ∃ p : Fin 2 × Fin 2 × Fin 2, (∀ s, A s ∈ T N c v.1 ↔ p.1 = s) ∧
        (∀ s, B s ∈ T N c v.1 ↔ p.2.1 = s) ∧ (∀ s, C s ∈ T N c v.1 ↔ p.2.2 = s) := by
      intro v
      obtain ⟨i, hi⟩ := two A XA v v.2
      obtain ⟨j, hj⟩ := two B XB v v.2
      obtain ⟨k, hk⟩ := two C XC v v.2
      exact ⟨(i, j, k), hi, hj, hk⟩
    choose code h1 h2 h3 using ch
    have inj : Function.Injective code := by
      intro v w e
      refine Subtype.ext (h.unique (three' (code v).1 (code v).2.1 (code v).2.2)
        (sub3 _ _ _ _ ((h1 v _).2 rfl) ((h2 v _).2 rfl) ((h3 v _).2 rfl)) ?_)
      exact sub3 _ _ _ _ ((h1 w _).2 (by rw [e])) ((h2 w _).2 (by rw [e])) ((h3 w _).2 (by rw [e]))
    have surj := ((Fintype.bijective_iff_injective_and_card code).2 ⟨inj, by simp [V8]⟩).2
    intro i j k
    obtain ⟨v, hv⟩ := surj (i, j, k)
    exact ⟨v.1, v.2, (h1 v _).2 (by rw [hv]), (h2 v _).2 (by rw [hv]), (h3 v _).2 (by rw [hv])⟩
  choose w wV wa wb wc using ex
  have onlyv : ∀ (X : Fin 2 → Fin 6), X 1 = σ (X 0) → ∀ v ∈ V, ∀ i, X i ∈ T N c v → ∀ s, X s ∈ T N c v → i = s := by
    intro X hX v hv i hi s hs
    obtain ⟨t, ht⟩ := two X hX v hv
    exact ((ht i).1 hi).symm.trans ((ht s).1 hs)
  let φ : Fin 6 → ℝ³ →ᵃ[ℝ] ℝ := fun f => (innerₗ ℝ³ (N f)).toAffineMap - AffineMap.const ℝ ℝ³ (c f)
  have φv : ∀ f x, φ f x = ⟪N f, x⟫ - c f := fun f x => rfl
  have face : ∀ (X : Fin 2 → Fin 6), X 1 = σ (X 0) → ∀ v ∈ V, ∀ i, X i ∈ T N c v → ∀ s,
      (i = s → φ (X s) v = 0) ∧ (i ≠ s → φ (X s) v < 0) := by
    intro X hX v hv i hi s
    refine ⟨fun e => by rw [φv, ← e, mem_T.1 hi, sub_self], fun ne => ?_⟩
    have : ⟪N (X s), v⟫ < c (X s) := lt_of_le_of_ne (((hV v).1 hv).1 _) fun e =>
      ne (onlyv X hX v hv i hi s (mem_T.2 e))
    rw [φv]; linarith only [this]
  have cube : IsCombinatorialCube w (fun s => φ (A s)) (fun s => φ (B s)) (fun s => φ (C s)) := by
    intro i j k s
    have a := face A XA _ (wV i j k) i (wa i j k) s
    have b := face B XB _ (wV i j k) j (wb i j k) s
    have d := face C XC _ (wV i j k) k (wc i j k) s
    exact ⟨a.1, a.2, b.1, b.2, d.1, d.2⟩
  have img : (univ.image fun e : Fin 2 × Fin 2 × Fin 2 => w e.1 e.2.1 e.2.2) = V := by
    ext v
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨e, _, rfl⟩ := mem_image.1 hv
      exact wV _ _ _
    · obtain ⟨i, hi⟩ := two A XA v hv
      obtain ⟨j, hj⟩ := two B XB v hv
      obtain ⟨k, hk⟩ := two C XC v hv
      refine mem_image.2 ⟨(i, j, k), mem_univ _, ?_⟩
      exact h.unique (three' i j k) (sub3 _ _ _ _ (wa i j k) (wb i j k) (wc i j k))
        (sub3 _ _ _ _ ((hi i).2 rfl) ((hj j).2 rfl) ((hk k).2 rfl))
  rw [← img]
  exact combinatorialCubeLocally w _ _ _ cube

/-- Six inequalities, some of which may be superfluous (they are replaced by `0 ≤ 1` one after the other). -/
theorem locallyRupert_of_six (n : ℕ) (N : Fin 6 → ℝ³) (c : Fin 6 → ℝ) (hn : (univ.filter fun f => N f ≠ 0).card = n)
    (hz : ∀ f, N f = 0 → c f = 1) (strict : ∃ z, ∀ f, ⟪N f, z⟫ < c f) (bdd : Bornology.IsBounded (cut N c)) :
    ∃ V : Finset ℝ³, convexHull ℝ (V : Set ℝ³) = cut N c ∧ IsLocallyRupert V := by
  induction n using Nat.strong_induction_on generalizing N c with
  | _ n ih =>
    by_cases irr : ∀ f, N f ≠ 0 → ∃ x, c f < ⟪N f, x⟫ ∧ ∀ g ≠ f, ⟪N g, x⟫ ≤ c g
    · exact SixGood.locallyRupert ⟨strict, bdd, irr⟩
    push Not at irr
    obtain ⟨f, f0, red⟩ := irr
    set N' := Function.update N f 0 with hN
    set c' := Function.update c f 1 with hc
    have same : cut N' c' = cut N c := by
      ext x
      constructor
      · intro hx g
        have other : ∀ g ≠ f, ⟪N g, x⟫ ≤ c g := fun g hg => by
          simpa [hN, hc, Function.update_of_ne hg] using hx g
        by_cases e : g = f
        · rw [e]
          by_contra lt
          obtain ⟨g, hg, hgt⟩ := red x (not_le.1 lt)
          exact absurd (other g hg) (not_le.2 hgt)
        · exact other g e
      · intro hx g
        by_cases e : g = f
        · subst e; simp [hN, hc]
        · simpa [hN, hc, Function.update_of_ne e] using hx g
    obtain ⟨z, hzz⟩ := strict
    have := ih (univ.filter fun g => N' g ≠ 0).card (by
      rw [← hn]
      refine card_lt_card ⟨fun g hg => ?_, fun sub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hg ⊢
        by_cases e : g = f
        · rw [e]; exact f0
        · rwa [hN, Function.update_of_ne e] at hg
      · have := sub (mem_filter.2 ⟨mem_univ f, f0⟩)
        simp [hN] at this) N' c' rfl
      (fun g hg => by
        by_cases e : g = f
        · simp [hc, e]
        · rw [hc, Function.update_of_ne e]; exact hz g (by rwa [hN, Function.update_of_ne e] at hg))
      ⟨z, fun g => by
        by_cases e : g = f
        · subst e; simp [hN, hc]
        · simpa [hN, hc, Function.update_of_ne e] using hzz g⟩
      (same ▸ bdd)
    rwa [same] at this

end SixFaces

theorem solidsWithAtMostSixFacesLocally : SolidsWithAtMostSixFacesLocally := by
  intro n hn N c K bdd ⟨z, hz⟩
  -- leave out the zero normals and fill up to six places with `0 ≤ 1`
  let N' : Fin 6 → ℝ³ := fun f => if h : f.1 < n then N ⟨f.1, h⟩ else 0
  let c' : Fin 6 → ℝ := fun f => if h : f.1 < n then (if N ⟨f.1, h⟩ = 0 then 1 else c ⟨f.1, h⟩) else 1
  have zK : z ∈ K := interior_subset hz
  have same : SixFaces.cut N' c' = K := by
    ext x
    constructor
    · intro hx i
      by_cases h0 : N i = 0
      · have := zK i
        rw [h0, inner_zero_left] at this ⊢
        exact this
      have := hx ⟨i.1, lt_of_lt_of_le i.2 hn⟩
      simpa [N', c', i.2, h0] using this
    · intro hx f
      by_cases h : f.1 < n
      · by_cases h0 : N ⟨f.1, h⟩ = 0
        · simp [N', c', h, h0]
        · simpa [N', c', h, h0] using hx ⟨f.1, h⟩
      · simp [N', c', h]
  have zs : ∀ f, N' f = 0 → c' f = 1 := by
    intro f hf
    by_cases h : f.1 < n
    · simp only [N', h, dite_eq_left] at hf
      simp [c', h, hf]
    · simp [c', h]
  have strict : ∀ f, ⟪N' f, z⟫ < c' f := by
    intro f
    by_cases h0 : N' f = 0
    · rw [zs f h0, h0, inner_zero_left]; exact one_pos
    have le : ∀ x ∈ K, ⟪N' f, x⟫ ≤ c' f := fun x hx => (same.symm ▸ hx : x ∈ SixFaces.cut N' c') f
    refine lt_of_le_of_ne (le z zK) fun e => ?_
    have : ∀ᶠ t in nhds (0 : ℝ), z + t • N' f ∈ K := by
      have : Filter.Tendsto (fun t : ℝ => z + t • N' f) (nhds 0) (nhds (z + (0 : ℝ) • N' f)) :=
        (by fun_prop : Continuous fun t : ℝ => z + t • N' f).tendsto 0
      rw [zero_smul, add_zero] at this
      exact this (mem_interior_iff_mem_nhds.1 hz)
    obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 this
    have := le _ (H (show dist (ε / 2) 0 < ε by simp [abs_of_pos hε]; linarith))
    rw [inner_add_right, real_inner_smul_right, e] at this
    have pos : 0 < ⟪N' f, N' f⟫ := real_inner_self_pos.2 h0
    linarith only [this, mul_pos (half_pos hε) pos]
  obtain ⟨V, hV, lr⟩ := SixFaces.locallyRupert_of_six _ N' c' rfl zs ⟨z, strict⟩ (same ▸ bdd)
  exact ⟨V, hV.trans same, lr⟩

theorem nopertsHaveAtLeastSevenFaces : NopertsHaveAtLeastSevenFaces := by
  intro n N c vs hK hN
  have int := hN.interior_nonempty
  have hn := hN.2
  by_contra h
  have bdd : Bornology.IsBounded {x : ℝ³ | ∀ f, ⟪N f, x⟫ ≤ c f} :=
    hK ▸ ((vs.finite_toSet.isCompact_convexHull ℝ).isBounded)
  obtain ⟨W, hW, lr⟩ := solidsWithAtMostSixFacesLocally n (by omega) N c bdd (hK ▸ int)
  exact hn (isLocallyRupert_of_convexHull_eq (hW.trans hK.symm) lr).isRupert

end MinimalityExtra

end
