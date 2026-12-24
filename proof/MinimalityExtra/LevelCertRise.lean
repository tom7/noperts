module

public import MinimalityExtra.LevelCert

/-!
# Certificates with assumptions

`unlevelSolids_of_certRise` is `unlevelSolids_of_cert` for the solids in which certain edges rise away from the planes of certain faces.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.CubeType Minimality.SAT.Checker

namespace Minimality.SignCert

variable {T : CombType} {p n : ℕ → ℝ³} {c : ℕ → ℝ}

/-- An assumption: the edge number `r.1 / 2` rises, in the direction of the dart `r.1`, away from the face `r.2`. As a literal. -/
def riseLit (T : CombType) (r : ℕ × ℕ) : ℕ := tl T.faces (T.dart r.1).2.2.1 (T.dart r.1).2.2.2 r.2

theorem sat_riseLit (R : Realizes T p n c) (hT : T.ok = true) {r : ℕ × ℕ} (h1 : r.1 / 2 < T.edges.length) (h2 : r.2 < T.faces)
    (hor : 0 < along p n (T.dart r.1)) (h : 0 < ⟪n r.2, p (T.dart r.1).2.1 - p (T.dart r.1).1⟫) :
    Sat (fun v => decide (0 < valh T.faces T.verts n p v)) (riseLit T r) := by
  have E := dart_facts hT h1
  have hd : 0 < det3 (n (T.dart r.1).2.2.1) (n (T.dart r.1).2.2.2) (n r.2) := by
    have h3 := R.corner_eq E (n r.2)
    have h4 := mul_pos (real_inner_self_pos.2 (R.cross_ne E)) h
    rw [h3] at h4
    exact pos_of_mul_pos_right h4 hor.le
  have he : 0 < evh T.faces T.verts n p (riseLit T r) := by
    rw [riseLit, evh_tl E.f E.g h2]
    exact hd
  unfold evh at he
  unfold Sat
  rcases Nat.mod_two_eq_zero_or_one (riseLit T r) with e | e
  · rw [ite_eq_left e] at he
    simpa [e] using he
  · rw [ite_eq_right (by omega)] at he
    simp only [e, beq_iff_eq, one_ne_zero, beq_eq_false_iff_ne.2, ne_eq, not_false_eq_true, Bool.false_eq, decide_eq_false_iff_not]
    linarith

/-- **A certificate with level lines, and with assumptions.** As `isLocallyRupert_of_levelCert`. -/
theorem isLocallyRupert_of_levelCertRise (R : Realizes T p n c) (hT : T.ok = true) (rules : List LevelRule) (A : List (ℕ × ℕ))
    (hAok : ∀ r ∈ A, r.1 / 2 < T.edges.length ∧ r.2 < T.faces)
    (hA : ∀ r ∈ A, 0 < ⟪n r.2, p (T.dart r.1).2.1 - p (T.dart r.1).1⟫)
    (hok : ∀ r ∈ rules, r.ok T = true) (hun : ∀ ρ : ℕ → Bool, (∀ r ∈ A, Sat ρ (riseLit T r)) → ¬ ∀ cl ∈ rules.map (LevelRule.clause T), SatCl ρ cl)
    (hne : ∀ r ∈ rules, ∀ l ∈ r.clause T, valh T.faces T.verts n p (l / 2) ≠ 0) : IsLocallyRupert (Realizes.points T p) := by
  have main : ∀ (p n : ℕ → ℝ³), Realizes T p n c → (∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart d)) →
      (∀ r ∈ A, 0 < ⟪n r.2, p (T.dart r.1).2.1 - p (T.dart r.1).1⟫) →
      (∀ r ∈ rules, ∀ l ∈ r.clause T, valh T.faces T.verts n p (l / 2) ≠ 0) → IsLocallyRupert (Realizes.points T p) := by
    intro p n R hor hA hne
    have h := hun (fun v => decide (0 < valh T.faces T.verts n p v)) fun r hr =>
      sat_riseLit R hT (hAok r hr).1 (hAok r hr).2 (hor _ (hAok r hr).1) (hA r hr)
    push Not at h
    obtain ⟨cl, hcl, hs⟩ := h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hcl
    refine (levelRule_sound R hT hor r (hok r hr) fun l hl => ?_).isLocallyRupert
    have h1 := hne r hr l hl
    have h2 : ¬ Sat (fun v => decide (0 < valh T.faces T.verts n p v)) l := fun h => hs ⟨l, hl, h⟩
    unfold Sat at h2
    unfold evh
    rcases Nat.mod_two_eq_zero_or_one l with e | e
    · rw [ite_eq_left e]
      simp only [e, beq_self_eq_true, beq_iff_eq, Bool.true_eq, decide_eq_true_eq, not_lt] at h2
      exact lt_of_le_of_ne h2 h1
    · rw [ite_eq_right (by omega)]
      simp only [e, beq_iff_eq, not_lt, ne_eq, one_ne_zero, not_false_eq_true, beq_eq_false_iff_ne.2,
        Bool.false_eq, decide_eq_false_iff_not] at h2
      linarith
  have sgn : ∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart 0) * along p n (T.dart d) := by
    intro d hd
    have := R.along_sign hT _ hd
    rwa [along_dart (2 * (d / 2)), Nat.mul_div_cancel_left _ two_pos, ← along_dart d] at this
  rcases lt_or_ge 0 (along p n (T.dart 0)) with h0 | h0
  · exact main p n R (fun d hd => pos_of_mul_pos_right (sgn d hd) h0.le) hA hne
  · refine Minimality.Frame.isLocallyRupert_neg _ ?_
    have e : (Realizes.points T p).image Neg.neg = Realizes.points T fun v => -p v := by
      rw [Realizes.points, image_image]; rfl
    rw [e]
    refine main _ _ R.neg (fun d hd => ?_) (fun r hr => by
      rw [show -p (T.dart r.1).2.1 - -p (T.dart r.1).1 = -(p (T.dart r.1).2.1 - p (T.dart r.1).1) by abel, inner_neg_neg]
      exact hA r hr) fun r hr l hl => (valh_neg _ _ _).2 (hne r hr l hl)
    have e : ∀ x : ℕ × ℕ × ℕ × ℕ, along (fun v => -p v) (fun f => -n f) x = -along p n x := fun x => by
      simp only [along, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.neg_apply,
        PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [e]
    have := sgn d hd
    by_contra hc
    exact absurd (mul_nonpos_of_nonpos_of_nonneg h0 (by linarith)) this.not_ge

/-- **A certificate closes a part of a combinatorial type.** As `unlevelSolids_of_cert`, for the solids that satisfy the assumptions `A`. -/
theorem unlevelSolids_of_certRise {F V : ℕ} (I : Fin F → Finset (Fin V)) (T : CombType) (rules : List LevelRule) (A : List (ℕ × ℕ))
    (hAok : ∀ r ∈ A, r.1 / 2 < T.edges.length ∧ r.2 < T.faces)
    
    (hI : T.hasFaces I) (h3 : 3 ≤ F) (hT : T.ok = true) (hok : levelCertOK T rules = true)
    (hun : ∀ ρ : ℕ → Bool, (∀ r ∈ A, Sat ρ (riseLit T r)) → ¬ ∀ cl ∈ rules.map (LevelRule.clause T), SatCl ρ cl)
    (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ) (hS : IsSolid I p a) (hG : InGeneralPosition a) (g3 : HasNoLevelVertices p a)
    (hA : ∀ r ∈ A, ∀ (f : Fin F) (x y : Fin V), f.val = r.2 → x.val = (T.dart r.1).1 → y.val = (T.dart r.1).2.1 → a f (p x) < a f (p y)) :
    IsLocallyRupert (univ.image p) := by
  obtain ⟨g1, g2⟩ := hG
  obtain ⟨rfl, rfl, hI⟩ := hI
  choose N hN using fun f => Minimality.exists_normal_of_affine (a f)
  let q : ℕ → ℝ³ := fun v => if h : v < T.verts then p ⟨v, h⟩ else 0
  let n : ℕ → ℝ³ := fun f => if h : f < T.faces then N ⟨f, h⟩ else 0
  let c : ℕ → ℝ := fun f => if h : f < T.faces then -a ⟨f, h⟩ 0 else 0
  have hin : ∀ f y, ⟪N f, y⟫ = a f y + -a f 0 := fun f y => by
    have := hN f y 0; rw [sub_zero] at this; linarith
  have hli : ∀ f y, (a f).linear y = ⟪N f, y⟫ := fun f y => by
    have := (a f).linear_apply_vsub y 0
    simp only [vsub_eq_sub, sub_zero] at this
    rw [this, hN, sub_zero]
  have R : Realizes T q n c := by
    constructor
    all_goals
      intro f hf v hv h
      have e := hI ⟨f, hf⟩ ⟨v, hv⟩
      simp only [h] at e
      simp only [q, n, c, hf, hv, dite_eq_left, hin]
    · linarith [(hS ⟨f, hf⟩ ⟨v, hv⟩).1 (of_decide_eq_true e.symm)]
    · linarith [(hS ⟨f, hf⟩ ⟨v, hv⟩).2 (of_decide_eq_false e.symm)]
  have hd : ∀ i j k, i < T.faces → j < T.faces → k < T.faces → i ≠ j → i ≠ k → j ≠ k → det3 (n i) (n j) (n k) ≠ 0 := by
    intro i j k hi hj hk h1 h2 h3
    simp only [n, hi, hj, hk, dite_eq_left]
    exact det3_ne_zero_of_forms (hli _) (hli _) (hli _) (g1 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ (by simpa using h1) (by simpa using h2) (by simpa using h3))
  have hx : ∀ i j, i < T.faces → j < T.faces → i ≠ j → cross (n i) (n j) ≠ 0 := by
    intro i j hi hj h
    obtain ⟨m, hm, m1, m2⟩ : ∃ m < T.faces, m ≠ i ∧ m ≠ j := by
      by_cases q0 : 0 ≠ i ∧ 0 ≠ j
      · exact ⟨0, by omega, q0⟩
      by_cases q1 : 1 ≠ i ∧ 1 ≠ j
      · exact ⟨1, by omega, q1⟩
      · exact ⟨2, by omega, by omega, by omega⟩
    exact cross_ne_zero (hd i j m hi hj hm h m1.symm m2.symm)
  have o1 : ∀ i (hi : i < T.faces) x, (a ⟨i, hi⟩).linear x = ⟪n i, x⟫ := fun i hi x => by
    rw [hli]; simp only [n, hi, dite_eq_left]
  have z1 : ∀ i j (hi : i < T.faces), (a ⟨i, hi⟩).linear (cross (n i) (n j)) = 0 := fun i j hi => by
    rw [o1, inner_cross, CubeType.det3_self_left]
  have z2 : ∀ i j (hj : j < T.faces), (a ⟨j, hj⟩).linear (cross (n i) (n j)) = 0 := fun i j hj => by
    rw [o1, inner_cross, CubeType.det3_self_right]
  have hgen : ∀ v, genericVarh T.faces T.verts v = true → valh T.faces T.verts n q v ≠ 0 := fun v hv => by
    unfold genericVarh at hv
    unfold valh
    by_cases hb : v < hbase T.faces
    · rw [ite_eq_left hb]
      rw [show Nat.blt v (hbase T.faces) = true by simpa [Nat.blt] using hb, Bool.cond_true] at hv
      refine val_ne h3 hd (fun i j k l hi hj hk hl hij hkl hne => ?_) (fun h => absurd h (by simp)) hv
      refine g2 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ (by simpa using hij.ne) (by simpa using hkl.ne) (fun e => ?_) _ _
        (hx i j hi hj hij.ne) (hx k l hk hl hkl.ne) (z1 i j hi) (z2 i j hj) (z1 k l hk) (z2 k l hl)
      have a1 : (⟨i, hi⟩ : Fin T.faces) ∈ ({⟨k, hk⟩, ⟨l, hl⟩} : Finset (Fin T.faces)) := e ▸ by simp
      have a2 : (⟨j, hj⟩ : Fin T.faces) ∈ ({⟨k, hk⟩, ⟨l, hl⟩} : Finset (Fin T.faces)) := e ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq] at a1 a2
      apply hne
      ext <;> simp only <;> omega
    · rw [ite_eq_right hb]
      have : Nat.blt v (hbase T.faces) = false := by
        cases h : Nat.blt v (hbase T.faces)
        · rfl
        · exact absurd (lt_of_blt h) hb
      rw [this, Bool.cond_false] at hv
      simp only [pairOK, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨h1, h2⟩, h4⟩, h5⟩ := hv
      have h1 := lt_of_blt h1
      have h2 := lt_of_blt h2
      have h4 := lt_of_blt h4
      have h5 := lt_of_blt h5
      have h6 := h4.trans h5
      have h7 : (v - hbase T.faces) / T.verts / T.verts % T.faces < T.faces := Nat.mod_lt _ (by omega)
      have := g3 ⟨_, h1⟩ ⟨_, h7⟩ (by simpa using h2.ne) ⟨_, h5⟩ ⟨_, h6⟩ (by simpa using h4.ne') _ (hx _ _ h1 h7 h2.ne) (z1 _ _ h1) (z2 _ _ h7)
      simpa only [pcross, q, h5, h6, dite_eq_left] using this
  have e : univ.image p = Realizes.points T q := by
    ext x
    simp only [Realizes.points, mem_image, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨v, v.2, by simp only [q, v.2, dite_eq_left]⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, by simp only [q, hv, dite_eq_left]⟩
  rw [e]
  simp only [levelCertOK, List.all_eq_true, Bool.and_eq_true] at hok
  refine isLocallyRupert_of_levelCertRise R hT rules A hAok (fun r hr => ?_) (fun r hr => (hok r hr).1) hun fun r hr l hl => hgen _ ((hok r hr).2 l hl)
  obtain ⟨r1, r2⟩ := hAok r hr
  have E := dart_facts hT r1
  have x1 := E.x
  have y1 := E.y
  have := hA r hr ⟨_, r2⟩ ⟨_, x1⟩ ⟨_, y1⟩ rfl rfl rfl
  simp only [q, n, x1, y1, r2, dite_eq_left]
  rw [inner_sub_right, hin, hin]
  linarith

end Minimality.SignCert
