module

public import Minimality.MidQuad2

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.TailCells

open Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.TailCerts
open Minimality.EdgeTilt Minimality.EdgeViewLink Minimality.MidQuad Minimality.MidQuad2

/-! ## Generic tail lift helper (continuous `ParPairAt` + unconditional `F₁, F₂` tilt) -/

private lemma ev_parPairAt_of_at {k : ℕ} [NeZero k] {p : ZMod k → ℝ³} {u d : ℝ³} {a c : ZMod k}
    (h : ParPairAt p u a c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt p (u + ε • d) a c := by
  have hfin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ∈ (Finset.univ.filter (· ≠ c)),
      det3 (p (a + 1) - p a) (p j - p c) (u + ε • d) *
      det3 (p (a + 1) - p a) (p c - p a) (u + ε • d) < 0 := by
    refine Filter.eventually_all_finset (Finset.univ.filter (· ≠ c)) |>.2 fun j hj => ?_
    have hjc : j ≠ c := (Finset.mem_filter.mp hj).2
    have h0 : det3 (p (a + 1) - p a) (p j - p c) u *
        det3 (p (a + 1) - p a) (p c - p a) u < 0 := h j hjc
    have hcont : Continuous fun ε : ℝ =>
        det3 (p (a + 1) - p a) (p j - p c) (u + ε • d) *
        det3 (p (a + 1) - p a) (p c - p a) (u + ε • d) := by
      unfold det3; fun_prop
    exact (hcont.continuousAt.eventually (Iio_mem_nhds (by simpa using h0))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hfin] with ε hε j hjc
  exact hε j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjc⟩)

private lemma tail_lift_rupert {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (c : ZMod k → Fin 7) (hc : Function.Injective c)
    (U Dn : Finset (Fin 9)) (hcyc : S0xCycUD s0x_S24 c U Dn)
    {p J v₁ v₂ : Fin 7} (hpJ : p ≠ J) (hv₁₂ : v₁ ≠ v₂)
    {F₁ F₂ : Fin 9} (hF₁_dn : F₁ ∈ Dn) (hF₂_dn : F₂ ∈ Dn)
    (hp₁ : p ∈ s0x_S24 F₁) (hp₂ : p ∈ s0x_S24 F₂)
    (hJ₁ : J ∈ s0x_S24 F₁) (hJ₂ : J ∈ s0x_S24 F₂)
    (hv₁_F₂ : v₁ ∈ s0x_S24 F₂) (hv₁_F₁ : v₁ ∉ s0x_S24 F₁) (hv₂_F₂ : v₂ ∉ s0x_S24 F₂)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, x J - x p⟫)
    (hD : ∀ t ∈ Dn, t ≠ F₁ → t ≠ F₂ → ⟪F.N t, x J - x p⟫ < 0)
    {a b : ZMod k}
    (hpar : ParPairAt (fun i => x (c i)) (x J - x p) a b)
    (hz : DepthSepZ (fun i => ⟪x (c i), x J - x p⟫) a b) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have hJp : x J ≠ x p := fun h => hpJ (hx h).symm
  have hpp1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ParPairAt (fun i => x (c i)) ((x J - x p) + ε • ((1 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) a b :=
    ev_parPairAt_of_at hpar
  have hpp2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ParPairAt (fun i => x (c i)) ((x J - x p) + ε • ((2 : ℝ) • (x v₁ - x p) + (x v₂ - x p))) a b :=
    ev_parPairAt_of_at hpar
  obtain ⟨ε₁, hpp₁, _⟩ := (hpp1.and self_mem_nhdsWithin).exists
  have hW0 : Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)) ≠ 0 :=
    @Wv_ne_zero_of_parPairAt k _ (by omega) (fun i => x (c i)) _ a b hpp₁
  obtain ⟨l, hl12, hW⟩ := exists_tilt_Wv_ne hW0 (fun hu hv1 hv2 =>
    eq_zero_of_perp_edgeFrame F hJp hp₁ hp₂ hJ₁ hJ₂ hv₁_F₂ hv₁_F₁ hv₂_F₂ hu hv1 hv2)
  have hU' : ∀ l' : ℝ, 0 < l' → ∀ t ∈ U, 0 < ⟪F.N t, x J - x p⟫ ∨
      (⟪F.N t, x J - x p⟫ = 0 ∧ 0 < ⟪F.N t, l' • (x v₁ - x p) + (x v₂ - x p)⟫) := by
    intro _ _ t ht; exact Or.inl (hU t ht)
  have hD' : ∀ l' : ℝ, 0 < l' → ∀ t ∈ Dn, t ≠ F₁ → t ≠ F₂ →
      ⟪F.N t, x J - x p⟫ < 0 ∨
      (⟪F.N t, x J - x p⟫ = 0 ∧ ⟪F.N t, l' • (x v₁ - x p) + (x v₂ - x p)⟫ < 0) := by
    intro _ _ t ht h1 h2; exact Or.inl (hD t ht h1 h2)
  have _ := hF₁_dn; have _ := hF₂_dn
  rcases hl12 with rfl | rfl
  · exact isRupert_edgeView_link_torque_tilt F hx (by omega) hc hcyc
      hp₁ hp₂ hJ₁ hJ₂ hv₁_F₁ hv₂_F₂ zero_lt_one
      (hU' 1 zero_lt_one) (hD' 1 zero_lt_one)
      ((hpp1.and (FaceCircle.ev_depthSepZ _ hz)).mono fun _ h => depthSepAt_of h.1 h.2)
      (by simpa using hW)
  · exact isRupert_edgeView_link_torque_tilt F hx (by omega) hc hcyc
      hp₁ hp₂ hJ₁ hJ₂ hv₁_F₁ hv₂_F₂ (by norm_num)
      (hU' 2 (by norm_num)) (hD' 2 (by norm_num))
      ((hpp2.and (FaceCircle.ev_depthSepZ _ hz)).mono fun _ h => depthSepAt_of h.1 h.2)
      (by simpa using hW)

/-! ## Piercing contradiction helpers -/

private lemma not_pierce_22 {x : Fin 7 → ℝ³} {a b c d : Fin 7} {u : ℝ³}
    (hp : ∃ w1 w2 m1 m2 : ℝ, 0 < w1 ∧ 0 < w2 ∧ 0 < m1 ∧ 0 < m2 ∧
      w1 + w2 = 1 ∧ m1 + m2 = 1 ∧
      w1 • x a + w2 • x b = m1 • x c + m2 • x d) :
    ¬ ((⟪x a, u⟫ < ⟪x c, u⟫ ∧ ⟪x b, u⟫ < ⟪x c, u⟫ ∧ ⟪x a, u⟫ < ⟪x d, u⟫ ∧ ⟪x b, u⟫ < ⟪x d, u⟫) ∨
       (⟪x c, u⟫ < ⟪x a, u⟫ ∧ ⟪x c, u⟫ < ⟪x b, u⟫ ∧ ⟪x d, u⟫ < ⟪x a, u⟫ ∧ ⟪x d, u⟫ < ⟪x b, u⟫)) := by
  obtain ⟨w1, w2, m1, m2, hw1, hw2, hm1, hm2, hw, hm, heq⟩ := hp
  have hdot : w1 * ⟪x a, u⟫ + w2 * ⟪x b, u⟫ = m1 * ⟪x c, u⟫ + m2 * ⟪x d, u⟫ := by
    have h := congrArg (fun v => ⟪v, u⟫) heq
    simpa only [inner_add_left, real_inner_smul_left] using h
  rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
  · have ha_lt : ⟪x a, u⟫ < min ⟪x c, u⟫ ⟪x d, u⟫ := lt_min h1 h3
    have hb_lt : ⟪x b, u⟫ < min ⟪x c, u⟫ ⟪x d, u⟫ := lt_min h2 h4
    have hc_ge : min ⟪x c, u⟫ ⟪x d, u⟫ ≤ ⟪x c, u⟫ := min_le_left _ _
    have hd_ge : min ⟪x c, u⟫ ⟪x d, u⟫ ≤ ⟪x d, u⟫ := min_le_right _ _
    have hL1 := mul_lt_mul_of_pos_left ha_lt hw1
    have hL2 := mul_lt_mul_of_pos_left hb_lt hw2
    have hR1 := mul_le_mul_of_nonneg_left hc_ge hm1.le
    have hR2 := mul_le_mul_of_nonneg_left hd_ge hm2.le
    linarith [show (w1 + w2) * min ⟪x c, u⟫ ⟪x d, u⟫ = (m1 + m2) * min ⟪x c, u⟫ ⟪x d, u⟫ by rw [hw, hm]]
  · have ha_gt : max ⟪x c, u⟫ ⟪x d, u⟫ < ⟪x a, u⟫ := max_lt h1 h3
    have hb_gt : max ⟪x c, u⟫ ⟪x d, u⟫ < ⟪x b, u⟫ := max_lt h2 h4
    have hc_le : ⟪x c, u⟫ ≤ max ⟪x c, u⟫ ⟪x d, u⟫ := le_max_left _ _
    have hd_le : ⟪x d, u⟫ ≤ max ⟪x c, u⟫ ⟪x d, u⟫ := le_max_right _ _
    have hL1 := mul_lt_mul_of_pos_left ha_gt hw1
    have hL2 := mul_lt_mul_of_pos_left hb_gt hw2
    have hR1 := mul_le_mul_of_nonneg_left hc_le hm1.le
    have hR2 := mul_le_mul_of_nonneg_left hd_le hm2.le
    linarith [show (w1 + w2) * max ⟪x c, u⟫ ⟪x d, u⟫ = (m1 + m2) * max ⟪x c, u⟫ ⟪x d, u⟫ by rw [hw, hm]]

private lemma not_pierce_23 {x : Fin 7 → ℝ³} {a b c d e : Fin 7} {u : ℝ³}
    (hp : ∃ w1 w2 m1 m2 m3 : ℝ, 0 < w1 ∧ 0 < w2 ∧ 0 < m1 ∧ 0 < m2 ∧ 0 < m3 ∧
      w1 + w2 = 1 ∧ m1 + m2 + m3 = 1 ∧
      w1 • x a + w2 • x b = m1 • x c + m2 • x d + m3 • x e) :
    ¬ ((⟪x a, u⟫ < ⟪x c, u⟫ ∧ ⟪x b, u⟫ < ⟪x c, u⟫ ∧ ⟪x a, u⟫ < ⟪x d, u⟫ ∧ ⟪x b, u⟫ < ⟪x d, u⟫ ∧
        ⟪x a, u⟫ < ⟪x e, u⟫ ∧ ⟪x b, u⟫ < ⟪x e, u⟫) ∨
       (⟪x c, u⟫ < ⟪x a, u⟫ ∧ ⟪x c, u⟫ < ⟪x b, u⟫ ∧ ⟪x d, u⟫ < ⟪x a, u⟫ ∧ ⟪x d, u⟫ < ⟪x b, u⟫ ∧
        ⟪x e, u⟫ < ⟪x a, u⟫ ∧ ⟪x e, u⟫ < ⟪x b, u⟫)) := by
  obtain ⟨w1, w2, m1, m2, m3, hw1, hw2, hm1, hm2, hm3, hw, hm, heq⟩ := hp
  have hdot : w1 * ⟪x a, u⟫ + w2 * ⟪x b, u⟫ = m1 * ⟪x c, u⟫ + m2 * ⟪x d, u⟫ + m3 * ⟪x e, u⟫ := by
    have h := congrArg (fun v => ⟪v, u⟫) heq
    simpa only [inner_add_left, real_inner_smul_left] using h
  rintro (⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩)
  · have ha_lt : ⟪x a, u⟫ < min ⟪x c, u⟫ (min ⟪x d, u⟫ ⟪x e, u⟫) := lt_min h1 (lt_min h3 h5)
    have hb_lt : ⟪x b, u⟫ < min ⟪x c, u⟫ (min ⟪x d, u⟫ ⟪x e, u⟫) := lt_min h2 (lt_min h4 h6)
    have hc_ge : min ⟪x c, u⟫ (min ⟪x d, u⟫ ⟪x e, u⟫) ≤ ⟪x c, u⟫ := min_le_left _ _
    have hd_ge : min ⟪x c, u⟫ (min ⟪x d, u⟫ ⟪x e, u⟫) ≤ ⟪x d, u⟫ := (min_le_right _ _).trans (min_le_left _ _)
    have he_ge : min ⟪x c, u⟫ (min ⟪x d, u⟫ ⟪x e, u⟫) ≤ ⟪x e, u⟫ := (min_le_right _ _).trans (min_le_right _ _)
    have hL1 := mul_lt_mul_of_pos_left ha_lt hw1
    have hL2 := mul_lt_mul_of_pos_left hb_lt hw2
    have hR1 := mul_le_mul_of_nonneg_left hc_ge hm1.le
    have hR2 := mul_le_mul_of_nonneg_left hd_ge hm2.le
    have hR3 := mul_le_mul_of_nonneg_left he_ge hm3.le
    linarith [show (w1 + w2) * min ⟪x c, u⟫ (min ⟪x d, u⟫ ⟪x e, u⟫) =
        (m1 + m2 + m3) * min ⟪x c, u⟫ (min ⟪x d, u⟫ ⟪x e, u⟫) by rw [hw, hm]]
  · have ha_gt : max ⟪x c, u⟫ (max ⟪x d, u⟫ ⟪x e, u⟫) < ⟪x a, u⟫ := max_lt h1 (max_lt h3 h5)
    have hb_gt : max ⟪x c, u⟫ (max ⟪x d, u⟫ ⟪x e, u⟫) < ⟪x b, u⟫ := max_lt h2 (max_lt h4 h6)
    have hc_le : ⟪x c, u⟫ ≤ max ⟪x c, u⟫ (max ⟪x d, u⟫ ⟪x e, u⟫) := le_max_left _ _
    have hd_le : ⟪x d, u⟫ ≤ max ⟪x c, u⟫ (max ⟪x d, u⟫ ⟪x e, u⟫) := (le_max_left _ _).trans (le_max_right _ _)
    have he_le : ⟪x e, u⟫ ≤ max ⟪x c, u⟫ (max ⟪x d, u⟫ ⟪x e, u⟫) := (le_max_right _ _).trans (le_max_right _ _)
    have hL1 := mul_lt_mul_of_pos_left ha_gt hw1
    have hL2 := mul_lt_mul_of_pos_left hb_gt hw2
    have hR1 := mul_le_mul_of_nonneg_left hc_le hm1.le
    have hR2 := mul_le_mul_of_nonneg_left hd_le hm2.le
    have hR3 := mul_le_mul_of_nonneg_left he_le hm3.le
    linarith [show (w1 + w2) * max ⟪x c, u⟫ (max ⟪x d, u⟫ ⟪x e, u⟫) =
        (m1 + m2 + m3) * max ⟪x c, u⟫ (max ⟪x d, u⟫ ⟪x e, u⟫) by rw [hw, hm]]

/-! ## 6-point permutation & `DepthSepZ` cover infrastructure -/

private def depthSepZBool (c : List (Fin 6)) (a b : Nat) (rk : Fin 6 → Nat) : Bool :=
  let k := c.length
  let d := (a + k - b) % k
  let zb := rk (c.getD b 0)
  ((List.range d).all (fun s => zb < rk (c.getD ((b + (s + 1)) % k) 0)) &&
   (List.range (k - 1 - d)).all (fun s => rk (c.getD ((b + (d + 1 + s)) % k) 0) < zb)) ||
  ((List.range d).all (fun s => rk (c.getD ((b + (s + 1)) % k) 0) < zb) &&
   (List.range (k - 1 - d)).all (fun s => zb < rk (c.getD ((b + (d + 1 + s)) % k) 0)))

private def insAll {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insAll x ys).map (y :: ·)

private def permsList {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (permsList xs).flatMap (insAll x)

private lemma append_cons_mem_insAll {α : Type} (x : α) (l₁ l₂ : List α) :
    l₁ ++ x :: l₂ ∈ insAll x (l₁ ++ l₂) := by
  induction l₁ with
  | nil => cases l₂ <;> simp [insAll]
  | cons y ys ih =>
    simp only [List.cons_append, insAll, List.mem_cons, List.mem_map]
    right; exact ⟨ys ++ x :: l₂, ih, rfl⟩

private lemma mem_permsList_of_perm {α : Type} [DecidableEq α] {l r : List α}
    (h : l.Perm r) : l ∈ permsList r := by
  induction r generalizing l with
  | nil => rw [List.Perm.eq_nil h]; exact List.mem_singleton_self _
  | cons x xs ih =>
    have hx : x ∈ l := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
    have hperm : (l₁ ++ l₂).Perm xs := by
      have h1 : (x :: (l₁ ++ l₂)).Perm (l₁ ++ x :: l₂) := List.perm_middle.symm
      exact (List.perm_cons x).mp (h1.trans h)
    simp only [permsList, List.mem_flatMap]
    exact ⟨l₁ ++ l₂, ih hperm, append_cons_mem_insAll x l₁ l₂⟩

private lemma depthSepZ_of_depthSepZBool {k : ℕ} [NeZero k] (c : List (Fin 6)) (hc : c.length = k)
    (a b : Fin k) (rk : Fin 6 → Nat) (z : ZMod k → ℝ)
    (hrk : ∀ i j : Fin k, rk (c.getD i.val 0) < rk (c.getD j.val 0) ↔ z (i.val : ZMod k) < z (j.val : ZMod k))
    (h : depthSepZBool c a.val b.val rk = true) :
    DepthSepZ z (a.val : ZMod k) (b.val : ZMod k) := by
  have hval : ((a.val : ZMod k) - (b.val : ZMod k)).val = (a.val + k - b.val) % k := by
    rw [← ZMod.val_natCast (n := k) (a.val + k - b.val)]
    congr 1
    have hk : ((k : ℕ) : ZMod k) = 0 := ZMod.natCast_self k
    have hle : b.val ≤ a.val + k := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, hk, add_zero]
  dsimp [depthSepZBool] at h
  rw [hc] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  have hcast : ∀ s : ℕ, ((b.val : ZMod k) + (s : ZMod k)) = (((b.val + s) % k : ℕ) : ZMod k) := by
    intro s; rw [← Nat.cast_add, ZMod.natCast_mod]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [hval]
    refine ⟨fun s hs0 hsd => ?_, fun s hsd hsk => ?_⟩
    · have hs' : s - 1 < (a.val + k - b.val) % k := by omega
      have hlt := (hrk b ⟨(b.val + s) % k, Nat.mod_lt _ (NeZero.pos k)⟩).mp
        (by simpa [show s - 1 + 1 = s by omega] using h1 (s - 1) hs')
      rwa [hcast]
    · have hdk : (a.val + k - b.val) % k < k := Nat.mod_lt _ (NeZero.pos k)
      have hs' : s - ((a.val + k - b.val) % k + 1) < k - 1 - (a.val + k - b.val) % k := by omega
      have hlt := (hrk ⟨(b.val + s) % k, Nat.mod_lt _ (NeZero.pos k)⟩ b).mp
        (by simpa [show (a.val + k - b.val) % k + 1 + (s - ((a.val + k - b.val) % k + 1)) = s by omega] using h2 _ hs')
      rwa [hcast]
  · right; rw [hval]
    refine ⟨fun s hs0 hsd => ?_, fun s hsd hsk => ?_⟩
    · have hs' : s - 1 < (a.val + k - b.val) % k := by omega
      have hlt := (hrk ⟨(b.val + s) % k, Nat.mod_lt _ (NeZero.pos k)⟩ b).mp
        (by simpa [show s - 1 + 1 = s by omega] using h1 (s - 1) hs')
      rwa [hcast]
    · have hdk : (a.val + k - b.val) % k < k := Nat.mod_lt _ (NeZero.pos k)
      have hs' : s - ((a.val + k - b.val) % k + 1) < k - 1 - (a.val + k - b.val) % k := by omega
      have hlt := (hrk b ⟨(b.val + s) % k, Nat.mod_lt _ (NeZero.pos k)⟩).mp
        (by simpa [show (a.val + k - b.val) % k + 1 + (s - ((a.val + k - b.val) % k + 1)) = s by omega] using h2 _ hs')
      rwa [hcast]

private lemma idxOf_lt_iff_zv {zv : Fin 6 → ℝ} (hzv_inj : Function.Injective zv) :
    let p := (List.finRange 6).insertionSort (fun a b => decide (zv a ≤ zv b) = true)
    ∀ u v : Fin 6, p.idxOf u < p.idxOf v ↔ zv u < zv v := by
  intro p u v
  have hp_perm : p.Perm (List.finRange 6) := List.perm_insertionSort _ _
  have hp_sorted : p.Pairwise (fun a b => zv a ≤ zv b) :=
    (List.pairwise_insertionSort (fun a b => decide (zv a ≤ zv b) = true) (List.finRange 6)).imp
      (fun h => of_decide_eq_true h)
  have hu_mem : u ∈ p := hp_perm.mem_iff.mpr (List.mem_finRange u)
  have hv_mem : v ∈ p := hp_perm.mem_iff.mpr (List.mem_finRange v)
  have hu_lt : p.idxOf u < p.length := List.idxOf_lt_length_iff.mpr hu_mem
  have hv_lt : p.idxOf v < p.length := List.idxOf_lt_length_iff.mpr hv_mem
  constructor
  · intro hlt
    have hle : zv (p[p.idxOf u]) ≤ zv (p[p.idxOf v]) :=
      List.pairwise_iff_getElem.mp hp_sorted (p.idxOf u) (p.idxOf v) hu_lt hv_lt hlt
    rw [List.getElem_idxOf hu_lt, List.getElem_idxOf hv_lt] at hle
    have huv : u ≠ v := fun h => by subst h; exact hlt.ne rfl
    exact lt_of_le_of_ne hle (fun heq => huv (hzv_inj heq))
  · intro hlt
    by_contra hge
    have hle : p.idxOf v ≤ p.idxOf u := Nat.le_of_not_lt hge
    rcases eq_or_lt_of_le hle with heq | hlt'
    · have : p[p.idxOf v] = p[p.idxOf u] := by simp [heq]
      rw [List.getElem_idxOf hv_lt, List.getElem_idxOf hu_lt] at this
      subst this; exact hlt.ne rfl
    · have hzle : zv (p[p.idxOf v]) ≤ zv (p[p.idxOf u]) :=
        List.pairwise_iff_getElem.mp hp_sorted (p.idxOf v) (p.idxOf u) hv_lt hu_lt hlt'
      rw [List.getElem_idxOf hu_lt, List.getElem_idxOf hv_lt] at hzle
      linarith

/-! ## Cell (2): `pp35 = 66426`, edge `35` (`p = 3, J = 5`) -/

def c35p : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]
def c35m : ZMod 4 → Fin 7 := ![2, 6, 4, 3]
def p35pList : List Nat := [3, 3, 4, 2, 3]
def p35mList : List Nat := [2, 0, 1, 1]
def p35pZ : ZMod 5 → ZMod 5 := ![3, 3, 4, 2, 3]
def p35mZ : ZMod 4 → ZMod 4 := ![2, 0, 1, 1]

private lemma inj_c35p : Function.Injective c35p := by
  intro i j h
  have hZ : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [c35p]

private lemma inj_c35m : Function.Injective c35m := by
  intro i j h
  have hZ : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl <;>
    simp_all [c35m]

private def cell35OrderOK (p : List (Fin 6)) : Bool :=
  let rk : Fin 6 → Nat := fun v => p.idxOf v
  -- 0->0, 1->5, 2->6, 3->2, 4->3, 5->4
  let z0 := rk 0; let z5 := rk 1; let z6 := rk 2
  let z2 := rk 3; let z3 := rk 4; let z4 := rk 5
  if z3 > z5 then true
  -- C1 = 24|356
  else if (z2 < z3 && z4 < z3 && z2 < z5 && z4 < z5 && z2 < z6 && z4 < z6) ||
          (z3 < z2 && z3 < z4 && z5 < z2 && z5 < z4 && z6 < z2 && z6 < z4) then true
  -- C3 = 03|45
  else if (z0 < z4 && z3 < z4 && z0 < z5 && z3 < z5) ||
          (z4 < z0 && z4 < z3 && z5 < z0 && z5 < z3) then true
  else
    let c35pL : List (Fin 6) := [0, 1, 3, 2, 5]
    let c35mL : List (Fin 6) := [3, 2, 5, 4]
    (List.range 5).any (fun a => depthSepZBool c35pL a (p35pList.getD a 0) rk) ||
    (List.range 4).any (fun a => depthSepZBool c35mL a (p35mList.getD a 0) rk)

private theorem cell35_cover_decide :
    (permsList [1, 2, 3, 4, 5]).all (fun q => (insAll 0 q).all cell35OrderOK) = true := by
  decide

private lemma cell35_cover {z0 z5 z6 z2 z3 z4 : ℝ}
    (hz35 : z3 < z5)
    (h05 : z0 ≠ z5) (h06 : z0 ≠ z6) (h02 : z0 ≠ z2) (h03 : z0 ≠ z3) (h04 : z0 ≠ z4)
    (h56 : z5 ≠ z6) (h52 : z5 ≠ z2) (h54 : z5 ≠ z4)
    (h62 : z6 ≠ z2) (h63 : z6 ≠ z3) (h64 : z6 ≠ z4)
    (h23 : z2 ≠ z3) (h24 : z2 ≠ z4) (h34 : z3 ≠ z4)
    (hc1 : ¬ ((z2 < z3 ∧ z4 < z3 ∧ z2 < z5 ∧ z4 < z5 ∧ z2 < z6 ∧ z4 < z6) ∨
              (z3 < z2 ∧ z3 < z4 ∧ z5 < z2 ∧ z5 < z4 ∧ z6 < z2 ∧ z6 < z4)))
    (hc3 : ¬ ((z0 < z4 ∧ z3 < z4 ∧ z0 < z5 ∧ z3 < z5) ∨
              (z4 < z0 ∧ z4 < z3 ∧ z5 < z0 ∧ z5 < z3))) :
    (∃ a : ZMod 5, DepthSepZ ![z0, z5, z2, z6, z4] a (p35pZ a)) ∨
    (∃ a : ZMod 4, DepthSepZ (MidQuad.z4 z2 z6 z4 z3) a (p35mZ a)) := by
  let zv : Fin 6 → ℝ := ![z0, z5, z6, z2, z3, z4]
  have hzv_inj : Function.Injective zv := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by
      first | exact h05 | exact h06 | exact h02 | exact h03 | exact h04 |
              exact h56 | exact h52 | exact hz35.ne.symm | exact h54 |
              exact h62 | exact h63 | exact h64 |
              exact h23 | exact h24 | exact h34 |
              exact h05.symm | exact h06.symm | exact h02.symm | exact h03.symm | exact h04.symm |
              exact h56.symm | exact h52.symm | exact hz35.ne | exact h54.symm |
              exact h62.symm | exact h63.symm | exact h64.symm |
              exact h23.symm | exact h24.symm | exact h34.symm)
  let p := (List.finRange 6).insertionSort (fun a b => decide (zv a ≤ zv b) = true)
  have hp_perm : p.Perm (List.finRange 6) := List.perm_insertionSort _ _
  have hp_mem' : p ∈ (permsList [1, 2, 3, 4, 5]).flatMap (insAll 0) :=
    mem_permsList_of_perm (by simpa [List.finRange] using hp_perm)
  obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp_mem'
  have hok : cell35OrderOK p = true :=
    List.all_eq_true.mp (List.all_eq_true.mp cell35_cover_decide q hq) p hpq
  have hidx_lt : ∀ u v : Fin 6, p.idxOf u < p.idxOf v ↔ zv u < zv v := idxOf_lt_iff_zv hzv_inj
  dsimp [cell35OrderOK] at hok
  have h35_not : ¬ (p.idxOf 4 > p.idxOf 1) := fun h => hz35.asymm ((hidx_lt 1 4).mp h)
  have hc1_false : ((p.idxOf 3 < p.idxOf 4 && p.idxOf 5 < p.idxOf 4 && p.idxOf 3 < p.idxOf 1 &&
      p.idxOf 5 < p.idxOf 1 && p.idxOf 3 < p.idxOf 2 && p.idxOf 5 < p.idxOf 2) ||
      (p.idxOf 4 < p.idxOf 3 && p.idxOf 4 < p.idxOf 5 && p.idxOf 1 < p.idxOf 3 &&
      p.idxOf 1 < p.idxOf 5 && p.idxOf 2 < p.idxOf 3 && p.idxOf 2 < p.idxOf 5)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc, hidx_lt] at h
      exact hc1 (by simpa [zv, and_assoc] using h)
  have hc3_false : ((p.idxOf 0 < p.idxOf 5 && p.idxOf 4 < p.idxOf 5 && p.idxOf 0 < p.idxOf 1 &&
      p.idxOf 4 < p.idxOf 1) ||
      (p.idxOf 5 < p.idxOf 0 && p.idxOf 5 < p.idxOf 4 && p.idxOf 1 < p.idxOf 0 &&
      p.idxOf 1 < p.idxOf 4)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc, hidx_lt] at h
      exact hc3 (by simpa [zv, and_assoc] using h)
  rw [ite_eq_right h35_not,
      ite_eq_right (by rw [hc1_false]; decide),
      ite_eq_right (by rw [hc3_false]; decide)] at hok
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range] at hok
  rcases hok with ⟨a, ha5, hds⟩ | ⟨a, ha4, hds⟩
  · left
    have hb5 : p35pList.getD a 0 < 5 := by interval_cases a <;> decide
    refine ⟨(a : ZMod 5), ?_⟩
    have hrk : ∀ i j : Fin 5,
        p.idxOf ([0, 1, 3, 2, 5].getD i.val 0) < p.idxOf ([0, 1, 3, 2, 5].getD j.val 0) ↔
        ![z0, z5, z2, z6, z4] (i.val : ZMod 5) < ![z0, z5, z2, z6, z4] (j.val : ZMod 5) := by
      intro i j; rw [hidx_lt]; fin_cases i <;> fin_cases j <;> simp [zv]
    have hres := depthSepZ_of_depthSepZBool [0, 1, 3, 2, 5] rfl ⟨a, ha5⟩
      ⟨p35pList.getD a 0, hb5⟩ (fun v => p.idxOf v) ![z0, z5, z2, z6, z4] hrk hds
    have hres' : DepthSepZ ![z0, z5, z2, z6, z4] (a : ZMod 5) ((p35pList.getD a 0 : ℕ) : ZMod 5) := by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha5, Nat.mod_eq_of_lt hb5] using hres
    have hpeq : ((p35pList.getD a 0 : ℕ) : ZMod 5) = p35pZ (a : ZMod 5) := by
      interval_cases a <;> decide
    rwa [hpeq] at hres'
  · right
    have hb4 : p35mList.getD a 0 < 4 := by interval_cases a <;> decide
    refine ⟨(a : ZMod 4), ?_⟩
    have hrk : ∀ i j : Fin 4,
        p.idxOf ([3, 2, 5, 4].getD i.val 0) < p.idxOf ([3, 2, 5, 4].getD j.val 0) ↔
        MidQuad.z4 z2 z6 z4 z3 (i.val : ZMod 4) < MidQuad.z4 z2 z6 z4 z3 (j.val : ZMod 4) := by
      intro i j; rw [hidx_lt]; fin_cases i <;> fin_cases j <;> simp [zv, MidQuad.z4]
    have hres := depthSepZ_of_depthSepZBool [3, 2, 5, 4] rfl ⟨a, ha4⟩
      ⟨p35mList.getD a 0, hb4⟩ (fun v => p.idxOf v) (MidQuad.z4 z2 z6 z4 z3) hrk hds
    have hres' : DepthSepZ (MidQuad.z4 z2 z6 z4 z3) (a : ZMod 4) ((p35mList.getD a 0 : ℕ) : ZMod 4) := by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha4, Nat.mod_eq_of_lt hb4] using hres
    have hpeq : ((p35mList.getD a 0 : ℕ) : ZMod 4) = p35mZ (a : ZMod 4) := by
      interval_cases a <;> decide
    rwa [hpeq] at hres'

/-- **HT150 Cell (2) (`pp35 = 66426`, edge `35`)**:
Closes via both lifts (`c35p = ![0, 5, 2, 6, 4]` at `x 5 - x 3`, `c35m = ![2, 6, 4, 3]` at `x 3 - x 5`)
and two circuits (`C1 = 24|356` and `C3 = 03|45`). -/
theorem isRupert_tail_cell35 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hA : 0 < ⟪F.N 0, x 5 - x 3⟫) (hB : 0 < ⟪F.N 1, x 5 - x 3⟫)
    (hC : 0 < ⟪F.N 2, x 5 - x 3⟫) (hE : 0 < ⟪F.N 4, x 5 - x 3⟫)
    (hF : 0 < ⟪F.N 5, x 5 - x 3⟫) (hH : ⟪F.N 7, x 5 - x 3⟫ < 0)
    (hI : ⟪F.N 8, x 5 - x 3⟫ < 0)
    (hpar_p : ∀ a : ZMod 5, ParPairAt (fun i => x (c35p i)) (x 5 - x 3) a (p35pZ a))
    (hpar_m : ∀ a : ZMod 4, ParPairAt (fun i => x (c35m i)) (x 3 - x 5) a (p35mZ a))
    (hC1 : ∃ a3 a5 a6 m2 m4 : ℝ, 0 < a3 ∧ 0 < a5 ∧ 0 < a6 ∧ 0 < m2 ∧ 0 < m4 ∧
      a3 + a5 + a6 = 1 ∧ m2 + m4 = 1 ∧
      a3 • x 3 + a5 • x 5 + a6 • x 6 = m2 • x 2 + m4 • x 4)
    (hC3 : ∃ a0 a3 m4 m5 : ℝ, 0 < a0 ∧ 0 < a3 ∧ 0 < m4 ∧ 0 < m5 ∧
      a0 + a3 = 1 ∧ m4 + m5 = 1 ∧
      a0 • x 0 + a3 • x 3 = m4 • x 4 + m5 • x 5)
    (hdist : ∀ i ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)),
      ∀ j ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 3 ∧ j = 5)) → (¬ (i = 5 ∧ j = 3)) →
      ⟪x i - x j, x 5 - x 3⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  let u : ℝ³ := x 5 - x 3
  let z : Fin 7 → ℝ := fun i => ⟪x i, u⟫
  have hne : ∀ i j : Fin 7, i ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)) →
      j ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)) → i ≠ j →
      (¬ (i = 3 ∧ j = 5)) → (¬ (i = 5 ∧ j = 3)) → z i ≠ z j := by
    intro i j hi hj hij h35 h53 heq
    have h0 := hdist i hi j hj hij h35 h53
    dsimp [z, u] at heq; rw [inner_sub_left] at h0; exact h0 (sub_eq_zero.mpr heq)
  have hz35 : z 3 < z 5 := by
    have h0 : 0 < ⟪x 5 - x 3, x 5 - x 3⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr (fun h =>
      absurd (EdgeViewLink.inj_of_fac24 F h) (by decide)))
    dsimp [z, u]; rw [inner_sub_left] at h0; linarith
  have h05 := hne 0 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h06 := hne 0 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h02 := hne 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h03 := hne 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h04 := hne 0 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h56 := hne 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h52 := hne 5 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h54 := hne 5 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h62 := hne 6 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h63 := hne 6 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h64 := hne 6 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 := hne 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 := hne 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h34 := hne 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc1 : ¬ ((z 2 < z 3 ∧ z 4 < z 3 ∧ z 2 < z 5 ∧ z 4 < z 5 ∧ z 2 < z 6 ∧ z 4 < z 6) ∨
                (z 3 < z 2 ∧ z 3 < z 4 ∧ z 5 < z 2 ∧ z 5 < z 4 ∧ z 6 < z 2 ∧ z 6 < z 4)) := by
    obtain ⟨a3, a5, a6, m2, m4, ha3, ha5, ha6, hm2, hm4, ha, hm, heq⟩ := hC1
    exact not_pierce_23 (u := u) ⟨m2, m4, a3, a5, a6, hm2, hm4, ha3, ha5, ha6, hm, ha, heq.symm⟩
  have hc3 : ¬ ((z 0 < z 4 ∧ z 3 < z 4 ∧ z 0 < z 5 ∧ z 3 < z 5) ∨
                (z 4 < z 0 ∧ z 4 < z 3 ∧ z 5 < z 0 ∧ z 5 < z 3)) :=
    not_pierce_22 (u := u) hC3
  have hD_0 : ⟪F.N 3, x 5 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 3 (by decide), sub_self]
  have hG_0 : ⟪F.N 6, x 5 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 5 (by decide), F.zero 6 3 (by decide), sub_self]
  rcases cell35_cover hz35 h05 h06 h02 h03 h04 h56 h52 h54 h62 h63 h64 h23 h24 h34 hc1 hc3 with
    ⟨a, ha⟩ | ⟨a, ha⟩
  · have hba : p35pZ a ≠ a := (by decide : ∀ z : ZMod 5, p35pZ z ≠ z) a
    have hba1 : p35pZ a ≠ a + 1 := (by decide : ∀ z : ZMod 5, p35pZ z ≠ z + 1) a
    have hcyc : S0xCycUD s0x_S24 c35p {0, 1, 2, 4, 5} {3, 6, 7, 8} := by decide
    have hz' : DepthSepZ (fun i => ⟪x (c35p i), x 5 - x 3⟫) a (p35pZ a) := by
      have heq : (fun i => ⟪x (c35p i), x 5 - x 3⟫) = ![z 0, z 5, z 2, z 6, z 4] := by
        ext i; fin_cases i <;> rfl
      rw [heq]; exact ha
    refine tail_lift_rupert (k := 5) (by norm_num) F c35p inj_c35p {0, 1, 2, 4, 5} {3, 6, 7, 8}
      hcyc (p := 3) (J := 5) (v₁ := 2) (v₂ := 1) (by decide) (by decide)
      (F₁ := 3) (F₂ := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ?_ ?_ (hpar_p a) hz'
    · intro t ht; fin_cases t <;> simp at ht <;> assumption
    · intro t ht h1 h2; fin_cases t <;> simp at ht <;> first | exact absurd rfl h1 | exact absurd rfl h2 | assumption
  · have hba : p35mZ a ≠ a := (by decide : ∀ z : ZMod 4, p35mZ z ≠ z) a
    have hba1 : p35mZ a ≠ a + 1 := (by decide : ∀ z : ZMod 4, p35mZ z ≠ z + 1) a
    have hcyc : S0xCycUD s0x_S24 c35m {7, 8} {0, 1, 2, 3, 4, 5, 6} := by decide
    have hD_0' : ⟪F.N 3, x 3 - x 5⟫ = 0 := by
      rw [show x 3 - x 5 = -(x 5 - x 3) by abel, inner_neg_right, hD_0, neg_zero]
    have hG_0' : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
      rw [show x 3 - x 5 = -(x 5 - x 3) by abel, inner_neg_right, hG_0, neg_zero]
    have hz' : DepthSepZ (fun i => ⟪x (c35m i), x 3 - x 5⟫) a (p35mZ a) := by
      have heq : (fun i => ⟪x (c35m i), x 3 - x 5⟫) = fun i => -(MidQuad.z4 (z 2) (z 6) (z 4) (z 3) i) := by
        ext i; fin_cases i <;>
        · dsimp [c35m, MidQuad.z4, z, u]
          rw [show x 3 - x 5 = -(x 5 - x 3) by abel, inner_neg_right]
      rw [heq]
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨fun s hs1 hs2 => neg_lt_neg (h1 s hs1 hs2), fun s hs1 hs2 => neg_lt_neg (h2 s hs1 hs2)⟩
      · left; exact ⟨fun s hs1 hs2 => neg_lt_neg (h1 s hs1 hs2), fun s hs1 hs2 => neg_lt_neg (h2 s hs1 hs2)⟩
    refine tail_lift_rupert (k := 4) (by norm_num) F c35m inj_c35m {7, 8} {0, 1, 2, 3, 4, 5, 6}
      hcyc (p := 5) (J := 3) (v₁ := 2) (v₂ := 1) (by decide) (by decide)
      (F₁ := 3) (F₂ := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ?_ ?_ (hpar_m a) hz'
    · intro t ht; fin_cases t <;> simp at ht <;>
      · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, inner_neg_right, neg_pos]; assumption
    · intro t ht h1 h2; fin_cases t <;> simp at ht <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        (rw [show x 3 - x 5 = -(x 5 - x 3) by abel, inner_neg_right, neg_lt_zero]; assumption)

/-! ## Cell (3): `pp35 = 26522`, edge `34` (`p = 3, J = 4`) -/

def c34p : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]
def c34m : ZMod 4 → Fin 7 := ![2, 6, 3, 5]
def p34pList : List Nat := [2, 3, 1, 2, 2]
def p34mList : List Nat := [3, 0, 0, 1]
def p34pZ : ZMod 5 → ZMod 5 := ![2, 3, 1, 2, 2]
def p34mZ : ZMod 4 → ZMod 4 := ![3, 0, 0, 1]

private lemma inj_c34p : Function.Injective c34p := by
  intro i j h
  have hZ : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [c34p]

private lemma inj_c34m : Function.Injective c34m := by
  intro i j h
  have hZ : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl <;>
    simp_all [c34m]

private def cell34OrderOK (p : List (Fin 6)) : Bool :=
  let rk : Fin 6 → Nat := fun v => p.idxOf v
  -- 0->0, 1->5, 2->6, 3->2, 4->3, 5->4
  let z0 := rk 0; let z5 := rk 1; let z6 := rk 2
  let z2 := rk 3; let z3 := rk 4; let z4 := rk 5
  if z3 > z4 then true
  -- C1' = 56|234
  else if (z5 < z2 && z6 < z2 && z5 < z3 && z6 < z3 && z5 < z4 && z6 < z4) ||
          (z2 < z5 && z2 < z6 && z3 < z5 && z3 < z6 && z4 < z5 && z4 < z6) then true
  -- C3 = 03|45
  else if (z0 < z4 && z3 < z4 && z0 < z5 && z3 < z5) ||
          (z4 < z0 && z4 < z3 && z5 < z0 && z5 < z3) then true
  else
    let c34pL : List (Fin 6) := [0, 1, 3, 2, 5]
    let c34mL : List (Fin 6) := [3, 2, 4, 1]
    (List.range 5).any (fun a => depthSepZBool c34pL a (p34pList.getD a 0) rk) ||
    (List.range 4).any (fun a => depthSepZBool c34mL a (p34mList.getD a 0) rk)

private theorem cell34_cover_decide :
    (permsList [1, 2, 3, 4, 5]).all (fun q => (insAll 0 q).all cell34OrderOK) = true := by
  decide

private lemma cell34_cover {z0 z5 z6 z2 z3 z4 : ℝ}
    (hz34 : z3 < z4)
    (h05 : z0 ≠ z5) (h06 : z0 ≠ z6) (h02 : z0 ≠ z2) (h03 : z0 ≠ z3) (h04 : z0 ≠ z4)
    (h56 : z5 ≠ z6) (h52 : z5 ≠ z2) (h53 : z5 ≠ z3) (h54 : z5 ≠ z4)
    (h62 : z6 ≠ z2) (h63 : z6 ≠ z3) (h64 : z6 ≠ z4)
    (h23 : z2 ≠ z3) (h24 : z2 ≠ z4)
    (hc1p : ¬ ((z5 < z2 ∧ z6 < z2 ∧ z5 < z3 ∧ z6 < z3 ∧ z5 < z4 ∧ z6 < z4) ∨
               (z2 < z5 ∧ z2 < z6 ∧ z3 < z5 ∧ z3 < z6 ∧ z4 < z5 ∧ z4 < z6)))
    (hc3 : ¬ ((z0 < z4 ∧ z3 < z4 ∧ z0 < z5 ∧ z3 < z5) ∨
              (z4 < z0 ∧ z4 < z3 ∧ z5 < z0 ∧ z5 < z3))) :
    (∃ a : ZMod 5, DepthSepZ ![z0, z5, z2, z6, z4] a (p34pZ a)) ∨
    (∃ a : ZMod 4, DepthSepZ (MidQuad.z4 z2 z6 z3 z5) a (p34mZ a)) := by
  let zv : Fin 6 → ℝ := ![z0, z5, z6, z2, z3, z4]
  have hzv_inj : Function.Injective zv := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by
      first | exact h05 | exact h06 | exact h02 | exact h03 | exact h04 |
              exact h56 | exact h52 | exact h53 | exact h54 |
              exact h62 | exact h63 | exact h64 |
              exact h23 | exact h24 | exact hz34.ne |
              exact h05.symm | exact h06.symm | exact h02.symm | exact h03.symm | exact h04.symm |
              exact h56.symm | exact h52.symm | exact h53.symm | exact h54.symm |
              exact h62.symm | exact h63.symm | exact h64.symm |
              exact h23.symm | exact h24.symm | exact hz34.ne.symm)
  let p := (List.finRange 6).insertionSort (fun a b => decide (zv a ≤ zv b) = true)
  have hp_perm : p.Perm (List.finRange 6) := List.perm_insertionSort _ _
  have hp_mem' : p ∈ (permsList [1, 2, 3, 4, 5]).flatMap (insAll 0) :=
    mem_permsList_of_perm (by simpa [List.finRange] using hp_perm)
  obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp_mem'
  have hok : cell34OrderOK p = true :=
    List.all_eq_true.mp (List.all_eq_true.mp cell34_cover_decide q hq) p hpq
  have hidx_lt : ∀ u v : Fin 6, p.idxOf u < p.idxOf v ↔ zv u < zv v := idxOf_lt_iff_zv hzv_inj
  dsimp [cell34OrderOK] at hok
  have h34_not : ¬ (p.idxOf 4 > p.idxOf 5) := fun h => hz34.asymm ((hidx_lt 5 4).mp h)
  have hc1p_false : ((p.idxOf 1 < p.idxOf 3 && p.idxOf 2 < p.idxOf 3 && p.idxOf 1 < p.idxOf 4 &&
      p.idxOf 2 < p.idxOf 4 && p.idxOf 1 < p.idxOf 5 && p.idxOf 2 < p.idxOf 5) ||
      (p.idxOf 3 < p.idxOf 1 && p.idxOf 3 < p.idxOf 2 && p.idxOf 4 < p.idxOf 1 &&
      p.idxOf 4 < p.idxOf 2 && p.idxOf 5 < p.idxOf 1 && p.idxOf 5 < p.idxOf 2)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc, hidx_lt] at h
      exact hc1p (by simpa [zv, and_assoc] using h)
  have hc3_false : ((p.idxOf 0 < p.idxOf 5 && p.idxOf 4 < p.idxOf 5 && p.idxOf 0 < p.idxOf 1 &&
      p.idxOf 4 < p.idxOf 1) ||
      (p.idxOf 5 < p.idxOf 0 && p.idxOf 5 < p.idxOf 4 && p.idxOf 1 < p.idxOf 0 &&
      p.idxOf 1 < p.idxOf 4)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc, hidx_lt] at h
      exact hc3 (by simpa [zv, and_assoc] using h)
  rw [ite_eq_right h34_not,
      ite_eq_right (by rw [hc1p_false]; decide),
      ite_eq_right (by rw [hc3_false]; decide)] at hok
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range] at hok
  rcases hok with ⟨a, ha5, hds⟩ | ⟨a, ha4, hds⟩
  · left
    have hb5 : p34pList.getD a 0 < 5 := by interval_cases a <;> decide
    refine ⟨(a : ZMod 5), ?_⟩
    have hrk : ∀ i j : Fin 5,
        p.idxOf ([0, 1, 3, 2, 5].getD i.val 0) < p.idxOf ([0, 1, 3, 2, 5].getD j.val 0) ↔
        ![z0, z5, z2, z6, z4] (i.val : ZMod 5) < ![z0, z5, z2, z6, z4] (j.val : ZMod 5) := by
      intro i j; rw [hidx_lt]; fin_cases i <;> fin_cases j <;> simp [zv]
    have hres := depthSepZ_of_depthSepZBool [0, 1, 3, 2, 5] rfl ⟨a, ha5⟩
      ⟨p34pList.getD a 0, hb5⟩ (fun v => p.idxOf v) ![z0, z5, z2, z6, z4] hrk hds
    have hres' : DepthSepZ ![z0, z5, z2, z6, z4] (a : ZMod 5) ((p34pList.getD a 0 : ℕ) : ZMod 5) := by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha5, Nat.mod_eq_of_lt hb5] using hres
    have hpeq : ((p34pList.getD a 0 : ℕ) : ZMod 5) = p34pZ (a : ZMod 5) := by
      interval_cases a <;> decide
    rwa [hpeq] at hres'
  · right
    have hb4 : p34mList.getD a 0 < 4 := by interval_cases a <;> decide
    refine ⟨(a : ZMod 4), ?_⟩
    have hrk : ∀ i j : Fin 4,
        p.idxOf ([3, 2, 4, 1].getD i.val 0) < p.idxOf ([3, 2, 4, 1].getD j.val 0) ↔
        MidQuad.z4 z2 z6 z3 z5 (i.val : ZMod 4) < MidQuad.z4 z2 z6 z3 z5 (j.val : ZMod 4) := by
      intro i j; rw [hidx_lt]; fin_cases i <;> fin_cases j <;> simp [zv, MidQuad.z4]
    have hres := depthSepZ_of_depthSepZBool [3, 2, 4, 1] rfl ⟨a, ha4⟩
      ⟨p34mList.getD a 0, hb4⟩ (fun v => p.idxOf v) (MidQuad.z4 z2 z6 z3 z5) hrk hds
    have hres' : DepthSepZ (MidQuad.z4 z2 z6 z3 z5) (a : ZMod 4) ((p34mList.getD a 0 : ℕ) : ZMod 4) := by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha4, Nat.mod_eq_of_lt hb4] using hres
    have hpeq : ((p34mList.getD a 0 : ℕ) : ZMod 4) = p34mZ (a : ZMod 4) := by
      interval_cases a <;> decide
    rwa [hpeq] at hres'

/-- **HT150 Cell (3) (`pp35 = 26522`, edge `34`)**:
Closes via both lifts (`c34p = ![0, 5, 2, 6, 4]` at `x 4 - x 3`, `c34m = ![2, 6, 3, 5]` at `x 3 - x 4`)
and two circuits (`C1' = 56|234` and `C3 = 03|45`). -/
theorem isRupert_tail_cell34 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hA : 0 < ⟪F.N 0, x 4 - x 3⟫) (hB : 0 < ⟪F.N 1, x 4 - x 3⟫)
    (hC : 0 < ⟪F.N 2, x 4 - x 3⟫) (hE : 0 < ⟪F.N 4, x 4 - x 3⟫)
    (hF : 0 < ⟪F.N 5, x 4 - x 3⟫) (hG : ⟪F.N 6, x 4 - x 3⟫ < 0)
    (hH : ⟪F.N 7, x 4 - x 3⟫ < 0)
    (hpar_p : ∀ a : ZMod 5, ParPairAt (fun i => x (c34p i)) (x 4 - x 3) a (p34pZ a))
    (hpar_m : ∀ a : ZMod 4, ParPairAt (fun i => x (c34m i)) (x 3 - x 4) a (p34mZ a))
    (hC1p : ∃ a2 a3 a4 m5 m6 : ℝ, 0 < a2 ∧ 0 < a3 ∧ 0 < a4 ∧ 0 < m5 ∧ 0 < m6 ∧
      a2 + a3 + a4 = 1 ∧ m5 + m6 = 1 ∧
      a2 • x 2 + a3 • x 3 + a4 • x 4 = m5 • x 5 + m6 • x 6)
    (hC3 : ∃ a0 a3 m4 m5 : ℝ, 0 < a0 ∧ 0 < a3 ∧ 0 < m4 ∧ 0 < m5 ∧
      a0 + a3 = 1 ∧ m4 + m5 = 1 ∧
      a0 • x 0 + a3 • x 3 = m4 • x 4 + m5 • x 5)
    (hdist : ∀ i ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)),
      ∀ j ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)), i ≠ j →
      (¬ (i = 3 ∧ j = 4)) → (¬ (i = 4 ∧ j = 3)) →
      ⟪x i - x j, x 4 - x 3⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  let u : ℝ³ := x 4 - x 3
  let z : Fin 7 → ℝ := fun i => ⟪x i, u⟫
  have hne : ∀ i j : Fin 7, i ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)) →
      j ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)) → i ≠ j →
      (¬ (i = 3 ∧ j = 4)) → (¬ (i = 4 ∧ j = 3)) → z i ≠ z j := by
    intro i j hi hj hij h34 h43 heq
    have h0 := hdist i hi j hj hij h34 h43
    dsimp [z, u] at heq; rw [inner_sub_left] at h0; exact h0 (sub_eq_zero.mpr heq)
  have hz34 : z 3 < z 4 := by
    have h0 : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr (fun h =>
      absurd (EdgeViewLink.inj_of_fac24 F h) (by decide)))
    dsimp [z, u]; rw [inner_sub_left] at h0; linarith
  have h05 := hne 0 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h06 := hne 0 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h02 := hne 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h03 := hne 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h04 := hne 0 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h56 := hne 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h52 := hne 5 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h53 := hne 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h54 := hne 5 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h62 := hne 6 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h63 := hne 6 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h64 := hne 6 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 := hne 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 := hne 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc1p : ¬ ((z 5 < z 2 ∧ z 6 < z 2 ∧ z 5 < z 3 ∧ z 6 < z 3 ∧ z 5 < z 4 ∧ z 6 < z 4) ∨
                 (z 2 < z 5 ∧ z 2 < z 6 ∧ z 3 < z 5 ∧ z 3 < z 6 ∧ z 4 < z 5 ∧ z 4 < z 6)) := by
    obtain ⟨a2, a3, a4, m5, m6, ha2, ha3, ha4, hm5, hm6, ha, hm, heq⟩ := hC1p
    exact not_pierce_23 (u := u) ⟨m5, m6, a2, a3, a4, hm5, hm6, ha2, ha3, ha4, hm, ha, heq.symm⟩
  have hc3 : ¬ ((z 0 < z 4 ∧ z 3 < z 4 ∧ z 0 < z 5 ∧ z 3 < z 5) ∨
                (z 4 < z 0 ∧ z 4 < z 3 ∧ z 5 < z 0 ∧ z 5 < z 3)) :=
    not_pierce_22 (u := u) hC3
  have hD_0 : ⟪F.N 3, x 4 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 3 (by decide), sub_self]
  have hI_0 : ⟪F.N 8, x 4 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 3 (by decide), sub_self]
  rcases cell34_cover hz34 h05 h06 h02 h03 h04 h56 h52 h53 h54 h62 h63 h64 h23 h24 hc1p hc3 with
    ⟨a, ha⟩ | ⟨a, ha⟩
  · have hba : p34pZ a ≠ a := (by decide : ∀ z : ZMod 5, p34pZ z ≠ z) a
    have hba1 : p34pZ a ≠ a + 1 := (by decide : ∀ z : ZMod 5, p34pZ z ≠ z + 1) a
    have hcyc : S0xCycUD s0x_S24 c34p {0, 1, 2, 4, 5} {3, 6, 7, 8} := by decide
    have hz' : DepthSepZ (fun i => ⟪x (c34p i), x 4 - x 3⟫) a (p34pZ a) := by
      have heq : (fun i => ⟪x (c34p i), x 4 - x 3⟫) = ![z 0, z 5, z 2, z 6, z 4] := by
        ext i; fin_cases i <;> rfl
      rw [heq]; exact ha
    refine tail_lift_rupert (k := 5) (by norm_num) F c34p inj_c34p {0, 1, 2, 4, 5} {3, 6, 7, 8}
      hcyc (p := 3) (J := 4) (v₁ := 6) (v₂ := 1) (by decide) (by decide)
      (F₁ := 3) (F₂ := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ?_ ?_ (hpar_p a) hz'
    · intro t ht; fin_cases t <;> simp at ht <;> assumption
    · intro t ht h1 h2; fin_cases t <;> simp at ht <;> first | exact absurd rfl h1 | exact absurd rfl h2 | assumption
  · have hba : p34mZ a ≠ a := (by decide : ∀ z : ZMod 4, p34mZ z ≠ z) a
    have hba1 : p34mZ a ≠ a + 1 := (by decide : ∀ z : ZMod 4, p34mZ z ≠ z + 1) a
    have hcyc : S0xCycUD s0x_S24 c34m {6, 7} {0, 1, 2, 3, 4, 5, 8} := by decide
    have hD_0' : ⟪F.N 3, x 3 - x 4⟫ = 0 := by
      rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, hD_0, neg_zero]
    have hI_0' : ⟪F.N 8, x 3 - x 4⟫ = 0 := by
      rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, hI_0, neg_zero]
    have hz' : DepthSepZ (fun i => ⟪x (c34m i), x 3 - x 4⟫) a (p34mZ a) := by
      have heq : (fun i => ⟪x (c34m i), x 3 - x 4⟫) = fun i => -(MidQuad.z4 (z 2) (z 6) (z 3) (z 5) i) := by
        ext i; fin_cases i <;>
        · dsimp [c34m, MidQuad.z4, z, u]
          rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right]
      rw [heq]
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨fun s hs1 hs2 => neg_lt_neg (h1 s hs1 hs2), fun s hs1 hs2 => neg_lt_neg (h2 s hs1 hs2)⟩
      · left; exact ⟨fun s hs1 hs2 => neg_lt_neg (h1 s hs1 hs2), fun s hs1 hs2 => neg_lt_neg (h2 s hs1 hs2)⟩
    refine tail_lift_rupert (k := 4) (by norm_num) F c34m inj_c34m {6, 7} {0, 1, 2, 3, 4, 5, 8}
      hcyc (p := 4) (J := 3) (v₁ := 6) (v₂ := 1) (by decide) (by decide)
      (F₁ := 3) (F₂ := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ?_ ?_ (hpar_m a) hz'
    · intro t ht; fin_cases t <;> simp at ht <;>
      · rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, neg_pos]; assumption
    · intro t ht h1 h2; fin_cases t <;> simp at ht <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        (rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, neg_lt_zero]; assumption)

end Minimality.TailCells

#print axioms Minimality.TailCells.isRupert_tail_cell35
#print axioms Minimality.TailCells.isRupert_tail_cell34
