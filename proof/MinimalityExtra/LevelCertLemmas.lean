module

public import MinimalityExtra.LevelCertRise

/-!
# Certificates that use lemmas

A solid that is not locally Rupert, renumbered by a symmetry of its combinatorial type, is again such a solid. So a statement
"these triples of faces do not all turn this way", once proved for all such solids of a type, holds for all its images. A certificate may use the
images of earlier statements as clauses (`false_of_lemmaCert`).
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.CubeType Minimality.SAT.Checker

namespace Minimality.SignCert

variable {T : CombType} {p n : ℕ → ℝ³} {c : ℕ → ℝ}

/-- The signs of a solid, as a valuation of the variables. -/
noncomputable def solidSigns (T : CombType) (n p : ℕ → ℝ³) (v : ℕ) : Bool := decide (0 < valh T.faces T.verts n p v)

theorem sat_solidSigns (T : CombType) (n p : ℕ → ℝ³) {l : ℕ} (h : 0 < evh T.faces T.verts n p l) : Sat (solidSigns T n p) l := by
  unfold evh at h
  unfold Sat solidSigns
  rcases Nat.mod_two_eq_zero_or_one l with e | e
  · rw [ite_eq_left e] at h
    simpa [e] using h
  · rw [ite_eq_right (by omega)] at h
    simp only [e, beq_iff_eq, one_ne_zero, beq_eq_false_iff_ne.2, ne_eq, not_false_eq_true, Bool.false_eq, decide_eq_false_iff_not]
    linarith

/-- **A certificate with level lines and further clauses `K`**, which hold for the solid and for its mirror image. As `isLocallyRupert_of_levelCert`. -/
theorem isLocallyRupert_of_levelCertWith (R : Realizes T p n c) (hT : T.ok = true) (rules : List LevelRule) (K : List (List ℕ))
    (hK : ∀ cl ∈ K, SatCl (solidSigns T n p) cl ∧ SatCl (solidSigns T (fun f => -n f) (fun v => -p v)) cl)
    (hok : ∀ r ∈ rules, r.ok T = true) (hun : ∀ ρ : ℕ → Bool, ¬ ∀ cl ∈ rules.map (LevelRule.clause T) ++ K, SatCl ρ cl)
    (hne : ∀ r ∈ rules, ∀ l ∈ r.clause T, valh T.faces T.verts n p (l / 2) ≠ 0) : IsLocallyRupert (Realizes.points T p) := by
  have main : ∀ (p n : ℕ → ℝ³), Realizes T p n c → (∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart d)) →
      (∀ cl ∈ K, SatCl (solidSigns T n p) cl) →
      (∀ r ∈ rules, ∀ l ∈ r.clause T, valh T.faces T.verts n p (l / 2) ≠ 0) → IsLocallyRupert (Realizes.points T p) := by
    intro p n R hor hK hne
    have h := hun (solidSigns T n p)
    push Not at h
    obtain ⟨cl, hcl, hs⟩ := h
    rcases List.mem_append.1 hcl with hcl | hcl
    swap
    · exact absurd (hK cl hcl) hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hcl
    refine (levelRule_sound R hT hor r (hok r hr) fun l hl => ?_).isLocallyRupert
    have h1 := hne r hr l hl
    have h2 : ¬ 0 < evh T.faces T.verts n p l := fun h => hs ⟨l, hl, sat_solidSigns T n p h⟩
    refine lt_of_le_of_ne (not_lt.1 h2) ?_
    unfold evh
    split_ifs
    · exact h1
    · exact neg_ne_zero.2 h1
  have sgn : ∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart 0) * along p n (T.dart d) := by
    intro d hd
    have := R.along_sign hT _ hd
    rwa [along_dart (2 * (d / 2)), Nat.mul_div_cancel_left _ two_pos, ← along_dart d] at this
  rcases lt_or_ge 0 (along p n (T.dart 0)) with h0 | h0
  · exact main p n R (fun d hd => pos_of_mul_pos_right (sgn d hd) h0.le) (fun cl h => (hK cl h).1) hne
  · refine Minimality.Frame.isLocallyRupert_neg _ ?_
    have e : (Realizes.points T p).image Neg.neg = Realizes.points T fun v => -p v := by
      rw [Realizes.points, image_image]; rfl
    rw [e]
    refine main _ _ R.neg (fun d hd => ?_) (fun cl h => (hK cl h).2) fun r hr l hl => (valh_neg _ _ _).2 (hne r hr l hl)
    have e : ∀ x : ℕ × ℕ × ℕ × ℕ, along (fun v => -p v) (fun f => -n f) x = -along p n x := fun x => by
      simp only [along, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.neg_apply,
        PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [e]
    have := sgn d hd
    by_contra hc
    exact absurd (mul_nonpos_of_nonpos_of_nonneg h0 (by linarith)) this.not_ge

/-- A solid of the type, with normals, and with nonzero signs. -/
theorem exists_realizes {F V : ℕ} (I : Fin F → Finset (Fin V)) (T : CombType) (hI : T.hasFaces I) (h3 : 3 ≤ F)
    (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ) (hS : IsSolid I p a) (hG : InGeneralPosition a) (g3 : HasNoLevelVertices p a) :
    ∃ (q n : ℕ → ℝ³) (c : ℕ → ℝ), Realizes T q n c ∧ univ.image p = Realizes.points T q ∧
      (∀ v, genericVarh T.faces T.verts v = true → valh T.faces T.verts n q v ≠ 0) ∧ ∀ (f : Fin F) x, (a f).linear x = ⟪n f.val, x⟫ := by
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
  exact ⟨q, n, c, R, e, hgen, fun f x => o1 f.1 f.2 x⟩

theorem gradientDet_eq {F : ℕ} {a : Fin F → ℝ³ →ᵃ[ℝ] ℝ} {n : ℕ → ℝ³} (h : ∀ (f : Fin F) x, (a f).linear x = ⟪n f.val, x⟫) (i j k : Fin F) :
    gradientDet a i j k = det3 (n i.val) (n j.val) (n k.val) := by
  have e : ∀ (f : Fin F) (s : Fin 3), (a f).linear (EuclideanSpace.single s 1) = n f.val s := fun f s => by
    rw [h, EuclideanSpace.inner_single_right]; simp
  rw [gradientDet, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e, det3, cross,
    PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- The faces `i`, `j`, `k` are different. -/
def distinct {F : ℕ} (i j k : Fin F) : Bool := !(Nat.beq i.val j.val || Nat.beq i.val k.val || Nat.beq j.val k.val)

theorem gradientDet_ne {F : ℕ} {a : Fin F → ℝ³ →ᵃ[ℝ] ℝ} (hG : InGeneralPosition a) {i j k : Fin F} (h : distinct i j k = true) :
    gradientDet a i j k ≠ 0 := by
  choose N hN using fun f => Minimality.exists_normal_of_affine (a f)
  have hli : ∀ f y, (a f).linear y = ⟪N f, y⟫ := fun f y => by
    have := (a f).linear_apply_vsub y 0
    simp only [vsub_eq_sub, sub_zero] at this
    rw [this, hN, sub_zero]
  let n : ℕ → ℝ³ := fun m => if h : m < F then N ⟨m, h⟩ else 0
  have e : ∀ f : Fin F, ∀ x, (a f).linear x = ⟪n f.val, x⟫ := fun f x => by simp only [n, f.2, dite_eq_left, hli]
  rw [gradientDet_eq (n := n) e]
  simp only [distinct, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  have h1 : i ≠ j := by rintro rfl; simp at h
  have h2 : i ≠ k := by rintro rfl; simp at h
  have h4 : j ≠ k := by rintro rfl; simp at h
  exact det3_ne_zero_of_forms (e i) (e j) (e k) (hG.1 i j k h1 h2 h4)

/-- The literal: if the triple `r` has the sign `b`, then the triple in `x` turns as `x` says. -/
def turnLit {F : ℕ} (b : Bool) (x : Fin F × Fin F × Fin F × Bool) : ℕ :=
  bif x.2.2.2 == b then tl F x.1.val x.2.1.val x.2.2.1.val else ng (tl F x.1.val x.2.1.val x.2.2.1.val)

/-- The literal: the triple `r` does not have the sign `b`. -/
def refLit {F : ℕ} (b : Bool) (r : Fin F × Fin F × Fin F) : ℕ :=
  bif b then ng (tl F r.1.val r.2.1.val r.2.2.val) else tl F r.1.val r.2.1.val r.2.2.val

theorem sat_ref_or_turn {F V : ℕ} {a : Fin F → ℝ³ →ᵃ[ℝ] ℝ} (hG : InGeneralPosition a) {n p : ℕ → ℝ³}
    (h : (∀ i j k : Fin F, evh F V n p (tl F i.val j.val k.val) = gradientDet a i j k) ∨
      ∀ i j k : Fin F, evh F V n p (tl F i.val j.val k.val) = -gradientDet a i j k)
    (b : Bool) {r : Fin F × Fin F × Fin F} (hr : distinct r.1 r.2.1 r.2.2 = true) :
    0 < evh F V n p (refLit b r) ∨ ∀ x, distinct x.1 x.2.1 x.2.2.1 = true →
      (TurnsAs a r x → 0 < evh F V n p (turnLit b x)) ∧ (¬ TurnsAs a r x → 0 < evh F V n p (ng (turnLit b x))) := by
  have hR := gradientDet_ne hG hr
  by_cases h0 : 0 < evh F V n p (refLit b r)
  · exact Or.inl h0
  refine Or.inr fun x hx => ?_
  have hX := gradientDet_ne hG hx
  unfold TurnsAs
  have nn : ∀ {x y : ℝ}, y ≠ 0 → x ≠ 0 → ¬ 0 < x * y → x * y < 0 := fun h1 h2 h3 => lt_of_le_of_ne (not_lt.1 h3) (mul_ne_zero h2 h1)
  generalize hRR : gradientDet a r.1 r.2.1 r.2.2 = u at *
  generalize hXX : gradientDet a x.1 x.2.1 x.2.2.1 = w at *
  obtain ⟨i, j, k, s⟩ := x
  simp only at hXX hX
  have e1 : (true == true) = true := rfl
  have e2 : (true == false) = false := rfl
  have e3 : (false == true) = false := rfl
  have e4 : (false == false) = true := rfl
  rcases lt_or_gt_of_ne hR with hu | hu <;> rcases lt_or_gt_of_ne hX with hw | hw <;>
  [have m := mul_pos_of_neg_of_neg hw hu; have m := mul_neg_of_pos_of_neg hw hu; have m := mul_neg_of_neg_of_pos hw hu; have m := mul_pos hw hu] <;>
  rcases h with h | h <;> cases b <;> cases s <;>
    simp only [refLit, turnLit, Bool.cond_true, Bool.cond_false, evh_ng, h, hRR, hXX, e1, e2, e3, e4, neg_neg, ite_true, ite_false,
      Bool.false_eq_true, one_mul, neg_mul] at h0 ⊢ <;>
    first
    | (exfalso; linarith)
    | (constructor <;> intro H <;> linarith)

/-- The use of a lemma: the renumbering of the faces, the triples that do not all turn as in the list, and a sign of the renumbered triple `r`. -/
abbrev LemmaUse (F : ℕ) := (Fin F → Fin F) × List (Fin F × Fin F × Fin F × Bool) × Bool

/-- The renumbered triple. -/
def moved {F : ℕ} (τ : Fin F → Fin F) (x : Fin F × Fin F × Fin F × Bool) : Fin F × Fin F × Fin F × Bool := (τ x.1, τ x.2.1, τ x.2.2.1, x.2.2.2)

/-- The clause of a lemma. -/
def LemmaUse.clause {F : ℕ} (r : Fin F × Fin F × Fin F) (u : LemmaUse F) : List ℕ :=
  refLit u.2.2 (u.1 r.1, u.1 r.2.1, u.1 r.2.2) :: u.2.1.map fun x => ng (turnLit u.2.2 (moved u.1 x))

/-- The clause of an assumption. -/
def assumed {F : ℕ} (r : Fin F × Fin F × Fin F) (b : Bool) (x : Fin F × Fin F × Fin F × Bool) : List ℕ := [refLit b r, turnLit b x]

/-- All triples consist of different faces. -/
def LemmaUse.ok {F : ℕ} (r : Fin F × Fin F × Fin F) (u : LemmaUse F) : Bool :=
  distinct (u.1 r.1) (u.1 r.2.1) (u.1 r.2.2) && u.2.1.all fun x => distinct (u.1 x.1) (u.1 x.2.1) (u.1 x.2.2.1)

/-- A solid with the given faces, in general position and without level vertices, that is not locally Rupert. -/
structure Stuck {F V : ℕ} (I : Fin F → Finset (Fin V)) (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ) : Prop where
  solid : IsSolid I p a
  general : InGeneralPosition a
  unlevel : HasNoLevelVertices p a
  stuck : ¬ IsLocallyRupert (univ.image p)

theorem Stuck.comp {F V : ℕ} {I : Fin F → Finset (Fin V)} {p : Fin V → ℝ³} {a : Fin F → ℝ³ →ᵃ[ℝ] ℝ} (h : Stuck I p a)
    {τ : Equiv.Perm (Fin F)} (hτ : IsFaceSymmetry I τ) : ∃ q, Stuck I q (a ∘ τ) := by
  obtain ⟨σ, hσ⟩ := hτ
  have hm : ∀ f v, v ∈ I f ↔ σ v ∈ I (τ f) := fun f v => by rw [hσ]; simp
  refine ⟨p ∘ σ, fun f v => ?_, ⟨fun i j k h1 h2 h3 => ?_, fun i j k l h1 h2 h3 => ?_⟩, fun i j h1 v w h2 => ?_, ?_⟩
  · rw [hm]; exact h.solid (τ f) (σ v)
  · exact h.general.1 _ _ _ (τ.injective.ne h1) (τ.injective.ne h2) (τ.injective.ne h3)
  · refine h.general.2 _ _ _ _ (τ.injective.ne h1) (τ.injective.ne h2) fun e => h3 ?_
    apply Finset.image_injective τ.injective
    simpa only [Finset.image_insert, Finset.image_singleton] using e
  · exact h.unlevel _ _ (τ.injective.ne h1) _ _ (σ.injective.ne h2)
  · have e : univ.image (p ∘ σ) = univ.image p := by
      rw [← Finset.image_image, Finset.image_univ_equiv]
    rw [e]; exact h.stuck

/-- **A certificate that uses lemmas.** The lemmas `uses` hold for the renumbered solids, the triples in `A` turn as assumed, and the clauses contradict
each other. -/
theorem false_of_lemmaCert {F V : ℕ} {I : Fin F → Finset (Fin V)} (T : CombType) (rules : List LevelRule) (r : Fin F × Fin F × Fin F)
    (uses : List (LemmaUse F)) (A : List (Fin F × Fin F × Fin F × Bool)) (b : Bool)
    (hI : T.hasFaces I) (h3 : 3 ≤ F) (hT : T.ok = true) (hok : levelCertOK T rules = true) (hr : distinct r.1 r.2.1 r.2.2 = true)
    (hu : (uses.all fun u => u.ok r) = true) (hA : (A.all fun x => distinct x.1 x.2.1 x.2.2.1) = true)
    (hun : ∀ ρ : ℕ → Bool, ¬ ∀ cl ∈ rules.map (LevelRule.clause T) ++ (uses.map (LemmaUse.clause r) ++ A.map (assumed r b)), SatCl ρ cl)
    {p : Fin V → ℝ³} {a : Fin F → ℝ³ →ᵃ[ℝ] ℝ} (h : Stuck I p a)
    (huses : ∀ u ∈ uses, ¬ ∀ x ∈ u.2.1, TurnsAs (a ∘ u.1) r x) (hturns : ∀ x ∈ A, TurnsAs a r x) : False := by
  obtain ⟨q, n, c, R, e, hgen, hn⟩ := exists_realizes I T hI h3 p a h.solid h.general h.unlevel
  refine h.stuck (e ▸ ?_)
  have hF := hI.1
  simp only [levelCertOK, List.all_eq_true, Bool.and_eq_true] at hok
  simp only [List.all_eq_true] at hu hA
  have key : ∀ m q' : ℕ → ℝ³, ((∀ i j k : Fin F, evh F T.verts m q' (tl F i.val j.val k.val) = gradientDet a i j k) ∨
      ∀ i j k : Fin F, evh F T.verts m q' (tl F i.val j.val k.val) = -gradientDet a i j k) →
      ∀ cl ∈ uses.map (LemmaUse.clause r) ++ A.map (assumed r b), SatCl (solidSigns T m q') cl := by
    intro m q' hm cl hcl
    have sat : ∀ {l}, 0 < evh F T.verts m q' l → Sat (solidSigns T m q') l := fun {l} hl => sat_solidSigns T m q' (by rw [hF]; exact hl)
    rcases List.mem_append.1 hcl with hcl | hcl
    · obtain ⟨⟨τ, L, s⟩, hu', rfl⟩ := List.mem_map.1 hcl
      have h1 := hu _ hu'
      simp only [LemmaUse.ok, Bool.and_eq_true, List.all_eq_true] at h1
      rcases sat_ref_or_turn h.general hm s (r := (τ r.1, τ r.2.1, τ r.2.2)) h1.1 with h2 | h2
      · exact ⟨_, List.mem_cons_self, sat h2⟩
      · have h4 := huses _ hu'
        push Not at h4
        obtain ⟨x, hx, h5⟩ := h4
        refine ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hx), sat ((h2 (moved τ x) (h1.2 x hx)).2 fun h6 => h5 ?_)⟩
        have e : ∀ i j k, gradientDet (a ∘ τ) i j k = gradientDet a (τ i) (τ j) (τ k) := fun i j k => by
          unfold gradientDet
          congr 2
          funext r s
          fin_cases r <;> rfl
        unfold TurnsAs at h6 ⊢
        rw [e, e]
        exact h6
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hcl
      rcases sat_ref_or_turn h.general hm b (r := r) hr with h2 | h2
      · exact ⟨_, List.mem_cons_self, sat h2⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), sat ((h2 x (hA x hx)).1 (hturns x hx))⟩
  refine isLocallyRupert_of_levelCertWith R hT rules _ (fun cl hcl => ⟨key n q (Or.inl fun i j k => ?_) cl hcl, key _ _ (Or.inr fun i j k => ?_) cl hcl⟩)
    (fun r hr => (hok r hr).1) hun fun r hr l hl => hgen _ ((hok r hr).2 l hl)
  · rw [evh_tl i.2 j.2 k.2, gradientDet_eq hn]
  · rw [evh_tl i.2 j.2 k.2, gradientDet_eq hn]
    simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

end Minimality.SignCert
