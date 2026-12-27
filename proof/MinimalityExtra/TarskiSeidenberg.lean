module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.Zorn
public import Mathlib.Tactic

/-!
# Semialgebraic sets and the Tarski-Seidenberg theorem

`IsSemialgebraic S`: the set `S` in `ℝ^σ` is a finite Boolean combination of sets `{p > 0}`, `p` a real
polynomial.  Main results:

* `IsSemialgebraic.exists_insertNth`, `IsSemialgebraic.image_removeNth`: the projection of a
  semialgebraic set along a coordinate is semialgebraic (Tarski-Seidenberg);
* `IsSemialgebraic.exists_sum`, `forall_sum`, `image`: quantifiers over `ℝ^n`, polynomial images;
* `IsSemialgebraic.finite_union_intervals`: a semialgebraic subset of the line is a finite union of
  intervals; `finite_of_countable`, `finite_of_countable_pi`: if it is countable, it is finite.

## The proof

Let `𝒜` be the Boolean algebra of semialgebraic sets in the parameter space `Ω = ℝ^σ`.  By Zorn's
lemma there is a maximal ring `B` of functions `Ω → ℝ` which contains the polynomials and such that
`{b > 0} ∈ 𝒜` for all `b ∈ B`.  Maximality means: if `{q(f) > 0} ∈ 𝒜` for all `q ∈ B[T]`, then
`f ∈ B` (otherwise adjoin `f`).  For example `B` contains the pointwise inverses of its elements.

The main step (`Full.exists_roots`): for `p ∈ B[T]` there are finitely many functions in `B` such
that, for each parameter `x` with `p_x ≠ 0`, each root of `p_x` is the value at `x` of one of them.
This is an induction on the degree `n` of `p`; we may assume that `p` is monic.  Let `G` consist of
the functions for the roots of `p'` and two bounds for the roots of `p`.  A root of `p_x` that is not
a value of `G` is the only one between two neighbouring values `a(x) < b(x)`, and it exists exactly
if `p_x(a) p_x(b) < 0`.  Let `f(x)` be this root (and `0` if there is none).  To see that `f ∈ B`, let
`q ∈ B[T]`, and let `r` be its remainder modulo `p`, so `q(f) = r(f)` and `deg r < n`.  Position
of `f(x)` relative to `u ∈ B` can be read off from the sign of `p_x(u)`.  So we can say between which
roots of `r` it lies, and the sign of `r(f)` is the sign of `r` at the midpoint.

Finally `∃ t, (x, t) ∈ S` is equivalent to `(x, u(x)) ∈ S` for one of finitely many `u ∈ B`: the
roots of the polynomials that occur in `S`, the midpoints of two of them, and the roots `± 1`.
-/

@[expose] public section

open Polynomial Set

namespace Semialgebraic

/-! ### Real polynomials in one variable -/

/-- A continuous function without zeros between `s` and `t` has the same sign at `s` and `t`. -/
lemma pos_of_pos_of_no_root (P : ℝ[X]) {s t : ℝ} (h : ∀ u ∈ uIcc s t, P.eval u ≠ 0)
    (hs : 0 < P.eval s) : 0 < P.eval t := by
  by_contra ht
  have h0 : (0 : ℝ) ∈ uIcc (P.eval s) (P.eval t) := by
    rw [mem_uIcc]; right; exact ⟨not_lt.1 ht, hs.le⟩
  obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (f := fun u => P.eval u)
    P.continuousOn h0
  exact h u hu hu0

/-- If `P'` has no zero in `(a, b)`, then `P` is strictly monotone on `[a, b]`. -/
lemma strictMono_or_anti (P : ℝ[X]) {a b : ℝ} (hab : a < b)
    (h : ∀ u, a < u → u < b → (derivative P).eval u ≠ 0) :
    StrictMonoOn (fun u => P.eval u) (Icc a b) ∨ StrictAntiOn (fun u => P.eval u) (Icc a b) := by
  have key : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u < v → P.eval u ≠ P.eval v := by
    intro u hu v hv huv he
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero (f := fun u => P.eval u) huv
      P.continuousOn he
    rw [Polynomial.deriv] at hc0
    exact h c (hu.1.trans_lt hc.1) (hc.2.trans_le hv.2) hc0
  refine ContinuousOn.strictMonoOn_of_injOn_Icc' hab.le P.continuousOn ?_
  intro u hu v hv he
  rcases lt_trichotomy u v with h1 | h1 | h1
  · exact absurd he (key u hu v hv h1)
  · exact h1
  · exact absurd he.symm (key v hv u hu h1)

/-- The position of the root `t` of `P` in `(a, b)`, read off from signs of `P`. -/
lemma root_position (P : ℝ[X]) {a b t : ℝ} (hat : a < t) (htb : t < b) (ht : P.eval t = 0)
    (h : ∀ u, a < u → u < b → (derivative P).eval u ≠ 0) :
    P.eval a * P.eval b < 0 ∧
      (∀ u, u < t ↔ u ≤ a ∨ (u < b ∧ 0 < P.eval u * P.eval a)) ∧
      (∀ u, t < u ↔ b ≤ u ∨ (a < u ∧ 0 < P.eval u * P.eval b)) := by
  have hab := hat.trans htb
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have htm : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  rcases strictMono_or_anti P hab h with hm | hm
  · have h1 : P.eval a < 0 := ht ▸ hm ha htm hat
    have h2 : 0 < P.eval b := ht ▸ hm htm hb htb
    refine ⟨mul_neg_of_neg_of_pos h1 h2, fun u => ⟨fun hu => ?_, ?_⟩, fun u => ⟨fun hu => ?_, ?_⟩⟩
    · rcases le_or_gt u a with h3 | h3
      · exact Or.inl h3
      · have : P.eval u < 0 := ht ▸ hm ⟨h3.le, (hu.trans htb).le⟩ htm hu
        exact Or.inr ⟨hu.trans htb, mul_pos_of_neg_of_neg this h1⟩
    · rintro (h3 | ⟨h3, h4⟩)
      · exact h3.trans_lt hat
      · by_contra hu
        have hu := not_lt.1 hu
        have : 0 ≤ P.eval u := ht ▸ hm.monotoneOn htm ⟨hat.le.trans hu, h3.le⟩ hu
        nlinarith only [h1, h4, this]
    · rcases le_or_gt b u with h3 | h3
      · exact Or.inl h3
      · have : 0 < P.eval u := ht ▸ hm htm ⟨(hat.trans hu).le, h3.le⟩ hu
        exact Or.inr ⟨hat.trans hu, mul_pos this h2⟩
    · rintro (h3 | ⟨h3, h4⟩)
      · exact htb.trans_le h3
      · by_contra hu
        have hu := not_lt.1 hu
        have : P.eval u ≤ 0 := ht ▸ hm.monotoneOn ⟨h3.le, hu.trans htb.le⟩ htm hu
        nlinarith
  · have h1 : 0 < P.eval a := ht ▸ hm ha htm hat
    have h2 : P.eval b < 0 := ht ▸ hm htm hb htb
    refine ⟨mul_neg_of_pos_of_neg h1 h2, fun u => ⟨fun hu => ?_, ?_⟩, fun u => ⟨fun hu => ?_, ?_⟩⟩
    · rcases le_or_gt u a with h3 | h3
      · exact Or.inl h3
      · have : 0 < P.eval u := ht ▸ hm ⟨h3.le, (hu.trans htb).le⟩ htm hu
        exact Or.inr ⟨hu.trans htb, mul_pos this h1⟩
    · rintro (h3 | ⟨h3, h4⟩)
      · exact h3.trans_lt hat
      · by_contra hu
        have hu := not_lt.1 hu
        have : P.eval u ≤ 0 := ht ▸ hm.antitoneOn htm ⟨hat.le.trans hu, h3.le⟩ hu
        nlinarith
    · rcases le_or_gt b u with h3 | h3
      · exact Or.inl h3
      · have : P.eval u < 0 := ht ▸ hm htm ⟨(hat.trans hu).le, h3.le⟩ hu
        exact Or.inr ⟨hat.trans hu, mul_pos_of_neg_of_neg this h2⟩
    · rintro (h3 | ⟨h3, h4⟩)
      · exact htb.trans_le h3
      · by_contra hu
        have hu := not_lt.1 hu
        have : 0 ≤ P.eval u := ht ▸ hm.antitoneOn ⟨h3.le, hu.trans htb.le⟩ htm hu
        nlinarith

/-- A polynomial bound for the roots of a monic polynomial. -/
lemma root_bound (P : ℝ[X]) (hP : P.Monic) {t : ℝ} (ht : P.eval t = 0) {n : ℕ}
    (hn : P.natDegree = n) : |t| < 2 + ∑ i ∈ Finset.range n, P.coeff i ^ 2 := by
  have h := IsRoot.norm_lt_cauchyBound hP.ne_zero (show P.IsRoot t from ht)
  set S := ∑ i ∈ Finset.range n, P.coeff i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : (cauchyBound P : ℝ) ≤ 2 + S := by
    have h3 : (Finset.range P.natDegree).sup (fun i => ‖P.coeff i‖₊) ≤ Real.toNNReal (1 + S) := by
      refine Finset.sup_le fun i hi => ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith), coe_nnNorm, Real.norm_eq_abs]
      have h4 : P.coeff i ^ 2 ≤ S :=
        Finset.single_le_sum (f := fun i => P.coeff i ^ 2) (fun i _ => sq_nonneg _) (hn ▸ hi)
      linarith only [hS0, h4, sq_abs (P.coeff i), sq_nonneg (|P.coeff i| - 1)]
    have h5 := NNReal.coe_le_coe.2 h3
    rw [Real.coe_toNNReal _ (by linarith)] at h5
    simp only [cauchyBound, hP.leadingCoeff, nnNorm_one, div_one, NNReal.coe_add, NNReal.coe_one]
    linarith
  have h' : |t| < (cauchyBound P : ℝ) := by simpa using NNReal.coe_lt_coe.2 h
  exact h'.trans_le h2

/-! ### Neighbours in a finite set of functions -/

lemma exists_below {Y : Type*} {H : Set Y} (hH : H.Finite) (v : Y → ℝ) (t : ℝ)
    (h : ∃ k ∈ H, v k < t) : ∃ k ∈ H, v k < t ∧ ∀ l ∈ H, v l < t → v l ≤ v k := by
  obtain ⟨k, hk, hkt⟩ := h
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image {k ∈ H | v k < t} v (hH.subset (sep_subset _ _))
    ⟨k, hk, hkt⟩
  exact ⟨m, hm.1, hm.2, fun l hl hlt => hmax l ⟨hl, hlt⟩⟩

lemma exists_above {Y : Type*} {H : Set Y} (hH : H.Finite) (v : Y → ℝ) (t : ℝ)
    (h : ∃ k ∈ H, t < v k) : ∃ k ∈ H, t < v k ∧ ∀ l ∈ H, t < v l → v k ≤ v l := by
  obtain ⟨k, hk, hkt⟩ := h
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image {k ∈ H | t < v k} v (hH.subset (sep_subset _ _))
    ⟨k, hk, hkt⟩
  exact ⟨m, hm.1, hm.2, fun l hl hlt => hmin l ⟨hl, hlt⟩⟩

/-! ### Boolean algebras of sets, as predicates -/

variable {Ω : Type*} {𝒜 : BooleanSubalgebra (Set Ω)}

lemma d_not {P : Ω → Prop} (h : {x | P x} ∈ 𝒜) : {x | ¬ P x} ∈ 𝒜 := 𝒜.compl_mem' h

lemma d_and {P Q : Ω → Prop} (h : {x | P x} ∈ 𝒜) (h' : {x | Q x} ∈ 𝒜) :
    {x | P x ∧ Q x} ∈ 𝒜 := 𝒜.infClosed' h h'

lemma d_or {P Q : Ω → Prop} (h : {x | P x} ∈ 𝒜) (h' : {x | Q x} ∈ 𝒜) :
    {x | P x ∨ Q x} ∈ 𝒜 := 𝒜.supClosed' h h'

lemma d_const (p : Prop) : {_x : Ω | p} ∈ 𝒜 := by
  by_cases h : p
  · have : {_x : Ω | p} = (⊥ : Set Ω)ᶜ := by ext; simp [h]
    rw [this]; exact 𝒜.compl_mem' 𝒜.bot_mem'
  · have : {_x : Ω | p} = (⊥ : Set Ω) := by ext; simp [h]
    rw [this]; exact 𝒜.bot_mem'

lemma d_imp {P Q : Ω → Prop} (h : {x | P x} ∈ 𝒜) (h' : {x | Q x} ∈ 𝒜) :
    {x | P x → Q x} ∈ 𝒜 := by
  simp only [imp_iff_not_or]; exact d_or (d_not h) h'

lemma d_ball {Y : Type*} {H : Set Y} (hH : H.Finite) {P : Y → Ω → Prop}
    (h : ∀ y ∈ H, {x | P y x} ∈ 𝒜) : {x | ∀ y ∈ H, P y x} ∈ 𝒜 := by
  induction H, hH using Set.Finite.induction_on with
  | empty => simpa using d_const (𝒜 := 𝒜) True
  | insert _ _ ih =>
    simp only [forall_mem_insert]
    exact d_and (h _ (mem_insert _ _)) (ih fun y hy => h y (mem_insert_of_mem _ hy))

lemma d_bex {Y : Type*} {H : Set Y} (hH : H.Finite) {P : Y → Ω → Prop}
    (h : ∀ y ∈ H, {x | P y x} ∈ 𝒜) : {x | ∃ y ∈ H, P y x} ∈ 𝒜 := by
  have := d_not (d_ball hH fun y hy => d_not (h y hy))
  simpa using this

/-! ### Rings of functions -/

/-- Evaluation of the coefficients (functions on `Ω`) of a polynomial at the point `x`. -/
noncomputable def ev {B : Subring (Ω → ℝ)} (x : Ω) : B[X] →+* ℝ[X] :=
  mapRingHom ((Pi.evalRingHom (fun _ => ℝ) x).comp B.subtype)

lemma ev_coeff {B : Subring (Ω → ℝ)} (x : Ω) (q : B[X]) (i : ℕ) :
    (ev x q).coeff i = (q.coeff i : Ω → ℝ) x := by
  simp [ev]

lemma ev_C {B : Subring (Ω → ℝ)} (x : Ω) (b : B) : ev x (C b) = C ((b : Ω → ℝ) x) := by
  simp [ev]

lemma ev_X {B : Subring (Ω → ℝ)} (x : Ω) : ev x (X : B[X]) = X := by
  simp [ev]

lemma ev_eval {B : Subring (Ω → ℝ)} (x : Ω) (q : B[X]) (b : B) :
    (ev x q).eval ((b : Ω → ℝ) x) = ((q.eval b : B) : Ω → ℝ) x := by
  have := Polynomial.eval_map_apply (f := (Pi.evalRingHom (fun _ => ℝ) x).comp B.subtype) (p := q) b
  simpa [ev] using this

/-- `B` is a maximal ring of functions whose positivity sets belong to `𝒜`: a function `f` belongs
to `B` as soon as all sets `{q(f) > 0}`, `q ∈ B[T]`, belong to `𝒜`. -/
structure Full (𝒜 : BooleanSubalgebra (Set Ω)) (B : Subring (Ω → ℝ)) : Prop where
  pos : ∀ b ∈ B, {x | 0 < b x} ∈ 𝒜
  max : ∀ f : Ω → ℝ, (∀ q : B[X], {x | 0 < (ev x q).eval (f x)} ∈ 𝒜) → f ∈ B

/-- Zorn: every ring of functions whose positivity sets belong to `𝒜` lies in a full one. -/
theorem exists_full (A : Subring (Ω → ℝ)) (hA : ∀ b ∈ A, {x | 0 < b x} ∈ 𝒜) :
    ∃ B, A ≤ B ∧ Full 𝒜 B := by
  obtain ⟨B, hAB, hB⟩ := zorn_le_nonempty₀ {B : Subring (Ω → ℝ) | ∀ b ∈ B, {x | 0 < b x} ∈ 𝒜}
    (fun c hc hch y hy => ⟨sSup c, fun b hb => by
      obtain ⟨s, hs, hbs⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hb
      exact hc hs b hbs, fun z hz => le_sSup hz⟩) A hA
  refine ⟨B, hAB, hB.prop, fun f hf => ?_⟩
  have hev : ∀ (q : B[X]) x, eval₂RingHom B.subtype f q x = (ev x q).eval (f x) := by
    intro q x
    have := Polynomial.hom_eval₂ q B.subtype (Pi.evalRingHom (fun _ => ℝ) x) f
    simpa [ev, eval_map] using this
  have hle : B ≤ (eval₂RingHom B.subtype f).range := fun b hb => ⟨C ⟨b, hb⟩, by simp⟩
  have hmem : (eval₂RingHom B.subtype f).range ∈
      {B : Subring (Ω → ℝ) | ∀ b ∈ B, {x | 0 < b x} ∈ 𝒜} := by
    rintro _ ⟨q, rfl⟩
    simp only [hev]
    exact hf q
  exact hB.le_of_ge hmem hle ⟨X, by simp⟩

namespace Full

variable {B : Subring (Ω → ℝ)} (hB : Full 𝒜 B)
include hB

lemma lt {a b : Ω → ℝ} (ha : a ∈ B) (hb : b ∈ B) : {x | a x < b x} ∈ 𝒜 := by
  simpa using hB.pos _ (B.sub_mem hb ha)

lemma le {a b : Ω → ℝ} (ha : a ∈ B) (hb : b ∈ B) : {x | a x ≤ b x} ∈ 𝒜 := by
  simpa using d_not (hB.lt hb ha)

lemma eq {a b : Ω → ℝ} (ha : a ∈ B) (hb : b ∈ B) : {x | a x = b x} ∈ 𝒜 := by
  simpa only [le_antisymm_iff] using d_and (hB.le ha hb) (hB.le hb ha)

omit hB in
lemma eval_mem (q : B[X]) {u : Ω → ℝ} (hu : u ∈ B) : (fun x => (ev x q).eval (u x)) ∈ B := by
  have : (fun x => (ev x q).eval (u x)) = ((q.eval ⟨u, hu⟩ : B) : Ω → ℝ) := by
    ext x; exact ev_eval x q ⟨u, hu⟩
  rw [this]; exact Subtype.property _

/-- A full ring contains the pointwise inverses of its elements. -/
lemma inv_mem {b : Ω → ℝ} (hb : b ∈ B) : (fun x => (b x)⁻¹) ∈ B := by
  refine hB.max _ fun q => ?_
  set n := q.natDegree
  let r : Ω → ℝ := ∑ i ∈ Finset.range (n + 1), (q.coeff i : Ω → ℝ) * b ^ (2 * n - i)
  have hr : r ∈ B := B.sum_mem fun i _ => B.mul_mem (q.coeff i).2 (B.pow_mem hb _)
  have key : ∀ x, b x ≠ 0 → r x = (ev x q).eval (b x)⁻¹ * (b x ^ n) ^ 2 := by
    intro x hx
    have hd : (ev x q).natDegree < n + 1 := Nat.lt_succ_of_le natDegree_map_le
    rw [eval_eq_sum_range' hd, Finset.sum_mul]
    simp only [r, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, ev_coeff]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ 2 * n := by have := Finset.mem_range.1 hi; omega
    rw [mul_assoc, pow_sub₀ _ hx hi, inv_pow, ← pow_mul, mul_comm n 2, mul_comm (b x ^ (2 * n))]
  have h0 := B.zero_mem
  have := d_or (d_and (d_not (hB.eq hb h0)) (hB.pos r hr))
    (d_and (hB.eq hb h0) (hB.pos _ (eval_mem q h0)))
  convert this using 3 with x
  by_cases hx : b x = 0
  · simp [hx]
  · have hp : 0 < (b x ^ n) ^ 2 := by positivity
    simp [hx, key x hx, mul_pos_iff_of_pos_right hp]

/-- Uniform description of a root of a monic polynomial `p` of degree `n`, by the roots of
polynomials of smaller degree: the roots of all `p_x` are values of finitely many functions in `B`. -/
lemma monic_step {n : ℕ}
    (IH : ∀ p : B[X], p.natDegree < n → ∃ H : Set (Ω → ℝ), H.Finite ∧ H ⊆ B ∧
      ∀ x t, ev x p ≠ 0 → (ev x p).eval t = 0 → ∃ h ∈ H, h x = t)
    (hhalf : (fun _ => (2 : ℝ)⁻¹) ∈ B)
    (p : B[X]) (hp : p.Monic) (hpn : p.natDegree = n) :
    ∃ H : Set (Ω → ℝ), H.Finite ∧ H ⊆ B ∧
      ∀ x t, (ev x p).eval t = 0 → ∃ h ∈ H, h x = t := by
  classical
  have hpx : ∀ x, (ev x p).Monic := fun x => hp.map _
  have hpd : ∀ x, (ev x p).natDegree = n := fun x => by
    rw [← hpn]; exact hp.natDegree_map _
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine ⟨∅, finite_empty, empty_subset _, fun x t ht => ?_⟩
    have := (hpx x).natDegree_eq_zero.1 ((hpd x).trans hn)
    simp [this] at ht
  -- the critical points, and a bound for the roots
  obtain ⟨H₀, hH₀, hH₀B, hcrit⟩ := IH (derivative p) (by
    rw [← hpn]; exact natDegree_derivative_lt (by omega))
  have hder : ∀ x, ev x (derivative p) = derivative (ev x p) := fun x => (derivative_map _ _).symm
  have hder0 : ∀ x, ev x (derivative p) ≠ 0 := fun x h => by
    rw [hder] at h
    have := derivative_eq_zero.1 h
    rw [hpd] at this; omega
  let M : Ω → ℝ := 2 + ∑ i ∈ Finset.range n, (p.coeff i : Ω → ℝ) ^ 2
  have hM : M ∈ B := B.add_mem (ofNat_mem B 2) (B.sum_mem fun i _ => B.pow_mem (p.coeff i).2 _)
  have hMx : ∀ x t, (ev x p).eval t = 0 → |t| < M x := by
    intro x t ht
    have := root_bound _ (hpx x) ht (hpd x)
    simpa [M, ev_coeff, Finset.sum_apply] using this
  let G : Set (Ω → ℝ) := H₀ ∪ {M, -M}
  have hG : G.Finite := hH₀.union (by simp)
  have hGB : G ⊆ B := by
    rintro g (hg | rfl | rfl)
    · exact hH₀B hg
    · exact hM
    · exact B.neg_mem hM
  -- the cell on which `p_x` has a root between the neighbours `a x` and `b x` of `G`
  let E : (Ω → ℝ) → (Ω → ℝ) → Ω → Prop := fun a b x =>
    (a x < b x ∧ (ev x p).eval (a x) * (ev x p).eval (b x) < 0) ∧ ∀ g ∈ G, ¬ (a x < g x ∧ g x < b x)
  have hE : ∀ a ∈ G, ∀ b ∈ G, {x | E a b x} ∈ 𝒜 := by
    intro a ha b hb
    refine d_and (d_and (hB.lt (hGB ha) (hGB hb)) ?_) (d_ball hG fun g hg =>
      d_not (d_and (hB.lt (hGB ha) (hGB hg)) (hB.lt (hGB hg) (hGB hb))))
    exact hB.lt (B.mul_mem (eval_mem p (hGB ha)) (eval_mem p (hGB hb))) B.zero_mem
  have hEd : ∀ a b x, E a b x → ∀ u, a x < u → u < b x → (derivative (ev x p)).eval u ≠ 0 := by
    intro a b x h u hau hub hu
    rw [← hder] at hu
    obtain ⟨g, hg, rfl⟩ := hcrit x u (hder0 x) hu
    exact h.2 g (Or.inl hg) ⟨hau, hub⟩
  have hroot : ∀ a b x, E a b x → ∃ t, a x < t ∧ t < b x ∧ (ev x p).eval t = 0 := by
    intro a b x h
    have hab := h.1.1
    have hs := h.1.2
    have h0 : (0 : ℝ) ∈ uIcc ((ev x p).eval (a x)) ((ev x p).eval (b x)) := by
      rw [mem_uIcc]
      rcases mul_neg_iff.1 hs with h | h
      · right; exact ⟨h.2.le, h.1.le⟩
      · left; exact ⟨h.1.le, h.2.le⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc (f := fun u => (ev x p).eval u)
      (ev x p).continuousOn h0
    rw [uIcc_of_le hab.le] at ht
    have ht0 : (ev x p).eval t = 0 := ht0
    refine ⟨t, lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_, ht0⟩
    · rintro rfl; simp [ht0] at hs
    · rintro rfl; simp [ht0] at hs
  let f : (Ω → ℝ) → (Ω → ℝ) → Ω → ℝ := fun a b x =>
    if h : E a b x then (hroot a b x h).choose else 0
  have hf : ∀ a b x, E a b x → a x < f a b x ∧ f a b x < b x ∧ (ev x p).eval (f a b x) = 0 := by
    intro a b x h
    simp only [f, dite_eq_left h]
    exact (hroot a b x h).choose_spec
  have hfB : ∀ a ∈ G, ∀ b ∈ G, f a b ∈ B := by
    intro a ha b hb
    refine hB.max _ fun q => ?_
    -- replace `q` by its remainder `r` modulo `p`
    set r := q %ₘ p with hr
    have hrd : r.natDegree < n := by
      rw [← hpn]
      exact natDegree_modByMonic_lt q hp (by rintro rfl; simp at hpn; omega)
    have hqr : ∀ x, E a b x → (ev x q).eval (f a b x) = (ev x r).eval (f a b x) := by
      intro x h
      conv_lhs => rw [← modByMonic_add_div q p]
      simp [map_add, map_mul, (hf a b x h).2.2, hr]
    obtain ⟨K, hK, hKB, hKr⟩ := IH r hrd
    have hGK : (G ∪ K).Finite := hG.union hK
    have hGKB : G ∪ K ⊆ B := union_subset hGB hKB
    have hpos : ∀ x, E a b x → (0 < (ev x r).eval (f a b x) ↔
        ∃ u ∈ G ∪ K, ∃ v ∈ G ∪ K,
          ((u x ≤ a x ∨ (u x < b x ∧ 0 < (ev x p).eval (u x) * (ev x p).eval (a x))) ∧
            (b x ≤ v x ∨ (a x < v x ∧ 0 < (ev x p).eval (v x) * (ev x p).eval (b x)))) ∧
          (∀ k ∈ K, u x < k x ∧ k x < v x → ¬ (ev x r).eval (k x) = 0) ∧
          0 < (ev x r).eval ((u x + v x) * 2⁻¹)) := by
      intro x h
      obtain ⟨h1, h2, h3⟩ := hf a b x h
      obtain ⟨-, hlt, hgt⟩ := root_position _ h1 h2 h3 (hEd a b x h)
      simp only [← hlt, ← hgt]
      have same : ∀ u v : Ω → ℝ, u x < f a b x → f a b x < v x → ev x r ≠ 0 →
          (∀ k ∈ K, u x < k x ∧ k x < v x → ¬ (ev x r).eval (k x) = 0) →
          ∀ w ∈ Ioo (u x) (v x), (ev x r).eval w ≠ 0 := by
        intro u v _ _ hr0 hk w hw hw0
        obtain ⟨k, hkK, rfl⟩ := hKr x w hr0 hw0
        exact hk k hkK hw hw0
      constructor
      · intro hp0
        have hr0 : ev x r ≠ 0 := by intro h0; simp [h0] at hp0
        obtain ⟨u, hu, huf, hu'⟩ := exists_below hGK (fun g => g x) (f a b x) ⟨a, Or.inl ha, h1⟩
        obtain ⟨v, hv, hvf, hv'⟩ := exists_above hGK (fun g => g x) (f a b x) ⟨b, Or.inl hb, h2⟩
        have hk : ∀ k ∈ K, u x < k x ∧ k x < v x → ¬ (ev x r).eval (k x) = 0 := by
          rintro k hk ⟨hk1, hk2⟩ hk0
          rcases lt_trichotomy (k x) (f a b x) with h4 | h4 | h4
          · exact absurd (hu' k (Or.inr hk) h4) (not_le.2 hk1)
          · rw [h4] at hk0; exact hp0.ne' hk0
          · exact absurd (hv' k (Or.inr hk) h4) (not_le.2 hk2)
        refine ⟨u, hu, v, hv, ⟨huf, hvf⟩, hk, ?_⟩
        refine pos_of_pos_of_no_root _ (fun w hw => ?_) hp0
        refine same u v huf hvf hr0 hk w (ordConnected_Ioo.uIcc_subset ⟨huf, hvf⟩ ?_ hw)
        have huf : u x < f a b x := huf
        have hvf : f a b x < v x := hvf
        constructor <;> linarith
      · rintro ⟨u, hu, v, hv, ⟨huf, hvf⟩, hk, hm⟩
        have hr0 : ev x r ≠ 0 := by intro h0; simp [h0] at hm
        refine pos_of_pos_of_no_root _ (fun w hw => ?_) hm
        refine same u v huf hvf hr0 hk w (ordConnected_Ioo.uIcc_subset ?_ ⟨huf, hvf⟩ hw)
        constructor <;> linarith
    have hD : {x | ∃ u ∈ G ∪ K, ∃ v ∈ G ∪ K,
          ((u x ≤ a x ∨ (u x < b x ∧ 0 < (ev x p).eval (u x) * (ev x p).eval (a x))) ∧
            (b x ≤ v x ∨ (a x < v x ∧ 0 < (ev x p).eval (v x) * (ev x p).eval (b x)))) ∧
          (∀ k ∈ K, u x < k x ∧ k x < v x → ¬ (ev x r).eval (k x) = 0) ∧
          0 < (ev x r).eval ((u x + v x) * 2⁻¹)} ∈ 𝒜 := by
      refine d_bex hGK fun u hu => d_bex hGK fun v hv => ?_
      have hu := hGKB hu
      have hv := hGKB hv
      have ha := hGB ha
      have hb := hGB hb
      refine d_and (d_and (d_or (hB.le hu ha) (d_and (hB.lt hu hb) ?_))
        (d_or (hB.le hb hv) (d_and (hB.lt ha hv) ?_))) (d_and (d_ball hK fun k hk => ?_) ?_)
      · exact hB.pos _ (B.mul_mem (eval_mem p hu) (eval_mem p ha))
      · exact hB.pos _ (B.mul_mem (eval_mem p hv) (eval_mem p hb))
      · have hk := hKB hk
        exact d_imp (d_and (hB.lt hu hk) (hB.lt hk hv)) (d_not (hB.eq (eval_mem r hk) B.zero_mem))
      · exact hB.pos _ (eval_mem r (B.mul_mem (B.add_mem hu hv) hhalf))
    have := d_or (d_and (hE a ha b hb) hD)
      (d_and (d_not (hE a ha b hb)) (hB.pos _ (eval_mem q B.zero_mem)))
    convert this using 3 with x
    by_cases h : E a b x
    · simp only [h, true_and, not_true, false_and, or_false]
      rw [hqr x h]; exact hpos x h
    · have hf0 : f a b x = 0 := by simp only [f, dite_eq_right h]
      simp [h, hf0]
  refine ⟨G ∪ image2 f G G, hG.union (hG.image2 _ hG), ?_, fun x t ht => ?_⟩
  · rintro g (hg | ⟨a, ha, b, hb, rfl⟩)
    · exact hGB hg
    · exact hfB a ha b hb
  by_cases htG : ∃ g ∈ G, g x = t
  · obtain ⟨g, hg, h⟩ := htG
    exact ⟨g, Or.inl hg, h⟩
  have hMt := abs_lt.1 (hMx x t ht)
  obtain ⟨a, ha, hat, ha'⟩ := exists_below hG (fun g => g x) t ⟨-M, by simp [G], hMt.1⟩
  obtain ⟨b, hb, hbt, hb'⟩ := exists_above hG (fun g => g x) t ⟨M, by simp [G], hMt.2⟩
  have hgap : ∀ g ∈ G, ¬ (a x < g x ∧ g x < b x) := by
    rintro g hg ⟨h1, h2⟩
    rcases lt_trichotomy (g x) t with h4 | h4 | h4
    · exact absurd (ha' g hg h4) (not_le.2 h1)
    · exact htG ⟨g, hg, h4⟩
    · exact absurd (hb' g hg h4) (not_le.2 h2)
  have hd : ∀ u, a x < u → u < b x → (derivative (ev x p)).eval u ≠ 0 := by
    intro u hau hub hu
    rw [← hder] at hu
    obtain ⟨g, hg, rfl⟩ := hcrit x u (hder0 x) hu
    exact hgap g (Or.inl hg) ⟨hau, hub⟩
  obtain ⟨hs, hlt, hgt⟩ := root_position _ hat hbt ht hd
  have hEx : E a b x := ⟨⟨lt_trans hat hbt, hs⟩, hgap⟩
  obtain ⟨h1, h2, h3⟩ := hf a b x hEx
  obtain ⟨-, hlt', hgt'⟩ := root_position _ h1 h2 h3 hd
  refine ⟨f a b, Or.inr ⟨a, ha, b, hb, rfl⟩, le_antisymm ?_ ?_⟩
  · by_contra h
    exact lt_irrefl _ ((hlt _).2 ((hlt' _).1 (not_le.1 h)))
  · by_contra h
    exact lt_irrefl _ ((hlt' _).2 ((hlt _).1 (not_le.1 h)))

/-- The roots of all `p_x ≠ 0` are values of finitely many functions in `B`. -/
theorem exists_roots (hhalf : (fun _ => (2 : ℝ)⁻¹) ∈ B) (n : ℕ) :
    ∀ p : B[X], p.natDegree < n → ∃ H : Set (Ω → ℝ), H.Finite ∧ H ⊆ B ∧
      ∀ x t, ev x p ≠ 0 → (ev x p).eval t = 0 → ∃ h ∈ H, h x = t := by
  induction n with
  | zero => intro p hp; omega
  | succ n IH =>
    intro p hp
    rcases Nat.lt_or_ge p.natDegree n with h | h
    · exact IH p h
    have hpn : p.natDegree = n := by omega
    rcases Nat.eq_zero_or_pos n with hn | hn
    · refine ⟨∅, finite_empty, empty_subset _, fun x t h0 ht => ?_⟩
      rw [eq_C_of_natDegree_eq_zero (hpn.trans hn), ev_C] at h0 ht
      simp only [eval_C] at ht
      simp [ht] at h0
    have hle : p.eraseLead.natDegree < n := by
      have := eraseLead_natDegree_le p; omega
    let c : Ω → ℝ := (p.leadingCoeff : Ω → ℝ)
    let c' : B := ⟨fun x => (c x)⁻¹, hB.inv_mem p.leadingCoeff.2⟩
    have hdeg : (C c' * p.eraseLead).degree < n := by
      refine lt_of_le_of_lt degree_le_natDegree ?_
      exact_mod_cast lt_of_le_of_lt (natDegree_C_mul_le _ _) hle
    have hdec : ∀ x, ev x p = ev x p.eraseLead + C (c x) * X ^ n := by
      intro x
      conv_lhs => rw [← eraseLead_add_C_mul_X_pow p]
      simp [ev_C, ev_X, hpn, c]
    obtain ⟨H₁, hH₁, hH₁B, h₁⟩ := IH p.eraseLead hle
    rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨x₀⟩⟩
    · exact ⟨∅, finite_empty, empty_subset _, fun x => hΩ.elim x⟩
    have : Nontrivial B := ⟨0, 1, fun h => by
      have := congrFun (congrArg Subtype.val h) x₀
      simp at this⟩
    have hnd : (X ^ n + C c' * p.eraseLead).natDegree = n := by
      rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
    obtain ⟨H₂, hH₂, hH₂B, h₂⟩ := hB.monic_step IH hhalf (X ^ n + C c' * p.eraseLead)
      (monic_X_pow_add hdeg) hnd
    refine ⟨H₁ ∪ H₂, hH₁.union hH₂, union_subset hH₁B hH₂B, fun x t h0 ht => ?_⟩
    by_cases hc : c x = 0
    · have h3 : ev x p = ev x p.eraseLead := by rw [hdec, hc]; simp
      rw [h3] at h0 ht
      obtain ⟨h, hh, e⟩ := h₁ x t h0 ht
      exact ⟨h, Or.inl hh, e⟩
    · obtain ⟨h, hh, e⟩ := h₂ x t (by
        rw [hdec] at ht
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at ht
        simp only [map_add, map_mul, map_pow, ev_C, ev_X, eval_add, eval_mul, eval_C, eval_pow,
          eval_X, c']
        field_simp
        linarith only [ht])
      exact ⟨h, Or.inr hh, e⟩

end Full

end Semialgebraic

open Semialgebraic

/-! ### Semialgebraic sets -/

/-- The semialgebraic sets in `ℝ^σ`: the finite Boolean combinations of the sets `{p > 0}`, `p` a
real polynomial.  (`{p = 0}` is one of them: `IsSemialgebraic.eq_zero`.) -/
inductive IsSemialgebraic {σ : Type*} : Set (σ → ℝ) → Prop
  | pos (p : MvPolynomial σ ℝ) : IsSemialgebraic {x | 0 < MvPolynomial.eval x p}
  | compl {S : Set (σ → ℝ)} : IsSemialgebraic S → IsSemialgebraic Sᶜ
  | inter {S T : Set (σ → ℝ)} : IsSemialgebraic S → IsSemialgebraic T → IsSemialgebraic (S ∩ T)

namespace IsSemialgebraic

variable {σ τ : Type*}

lemma union {S T : Set (σ → ℝ)} (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) :
    IsSemialgebraic (S ∪ T) := by
  have := (hS.compl.inter hT.compl).compl
  rwa [compl_inter, compl_compl, compl_compl] at this

lemma empty : IsSemialgebraic (∅ : Set (σ → ℝ)) := by
  simpa using pos (0 : MvPolynomial σ ℝ)

lemma univ : IsSemialgebraic (Set.univ : Set (σ → ℝ)) := by
  simpa using (empty (σ := σ)).compl

lemma nonneg (p : MvPolynomial σ ℝ) : IsSemialgebraic {x | 0 ≤ MvPolynomial.eval x p} := by
  have := (pos (-p)).compl
  simpa [compl_ofPred] using this

lemma eq_zero (p : MvPolynomial σ ℝ) : IsSemialgebraic {x | MvPolynomial.eval x p = 0} := by
  have := (nonneg p).inter (nonneg (-p))
  convert this using 1
  ext x
  simp [le_antisymm_iff, and_comm]

lemma iInter {ι : Type*} [Finite ι] {S : ι → Set (σ → ℝ)} (h : ∀ i, IsSemialgebraic (S i)) :
    IsSemialgebraic (⋂ i, S i) := by
  have : ∀ I : Set ι, I.Finite → IsSemialgebraic (⋂ i ∈ I, S i) := by
    intro I hI
    induction I, hI using Set.Finite.induction_on with
    | empty => simpa using univ
    | insert _ _ ih => rw [biInter_insert]; exact (h _).inter ih
  simpa using this Set.univ finite_univ

lemma iUnion {ι : Type*} [Finite ι] {S : ι → Set (σ → ℝ)} (h : ∀ i, IsSemialgebraic (S i)) :
    IsSemialgebraic (⋃ i, S i) := by
  simpa [compl_iInter] using (iInter fun i => (h i).compl).compl

/-- The preimage of a semialgebraic set under a polynomial map is semialgebraic. -/
theorem preimage {S : Set (τ → ℝ)} (hS : IsSemialgebraic S) (φ : τ → MvPolynomial σ ℝ) :
    IsSemialgebraic {x : σ → ℝ | (fun i => MvPolynomial.eval x (φ i)) ∈ S} := by
  induction hS with
  | pos p =>
    have e : ∀ x, MvPolynomial.eval (fun i => MvPolynomial.eval x (φ i)) p =
        MvPolynomial.eval x (MvPolynomial.aeval φ p) := by
      intro x
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    simpa only [mem_ofPred_eq, e] using pos (MvPolynomial.aeval φ p)
  | compl _ h => exact h.compl
  | inter _ _ h h' => exact h.inter h'

/-- The Boolean algebra of semialgebraic sets. -/
def algebra (σ : Type*) : BooleanSubalgebra (Set (σ → ℝ)) where
  carrier := {S | IsSemialgebraic S}
  supClosed' := fun _ h _ h' => h.union h'
  infClosed' := fun _ h _ h' => h.inter h'
  compl_mem' := fun h => h.compl
  bot_mem' := empty

/-- The point of `ℝ^(Option σ)` with last coordinate `t` and the others given by `x`. -/
def pt (x : σ → ℝ) (t : ℝ) : Option σ → ℝ := fun o => o.elim t x

/-- What a full ring `B` does for a semialgebraic set `S` in one more variable. -/
lemma cells {B : Subring ((σ → ℝ) → ℝ)} (hB : Full (algebra σ) B)
    (hpoly : ∀ p : MvPolynomial σ ℝ, (fun x => MvPolynomial.eval x p) ∈ B)
    {S : Set (Option σ → ℝ)} (hS : IsSemialgebraic S) :
    (∀ u ∈ B, {x | pt x (u x) ∈ S} ∈ algebra σ) ∧
      ∃ H : Set ((σ → ℝ) → ℝ), H.Finite ∧ H ⊆ B ∧
        ∀ x s t, (∀ h ∈ H, h x ∉ uIcc s t) → (pt x s ∈ S → pt x t ∈ S) := by
  have hconst : ∀ c : ℝ, (fun _ => c) ∈ B := fun c => by simpa using hpoly (MvPolynomial.C c)
  induction hS with
  | pos p =>
    have hP : ∃ P : B[X], ∀ x t, MvPolynomial.eval (pt x t) p = (ev x P).eval t := by
      induction p using MvPolynomial.induction_on with
      | C a => exact ⟨C ⟨_, hconst a⟩, fun x t => by simp [ev_C]⟩
      | add p q hp hq =>
        obtain ⟨P, hP⟩ := hp
        obtain ⟨Q, hQ⟩ := hq
        exact ⟨P + Q, fun x t => by simp [hP, hQ]⟩
      | mul_X p i hp =>
        obtain ⟨P, hP⟩ := hp
        cases i with
        | none => exact ⟨P * X, fun x t => by simp [hP, ev_X, pt]⟩
        | some i =>
          have hi : (fun x : σ → ℝ => x i) ∈ B := by simpa using hpoly (MvPolynomial.X i)
          exact ⟨P * C ⟨_, hi⟩, fun x t => by simp [hP, ev_C, pt]⟩
    obtain ⟨P, hP⟩ := hP
    simp only [mem_ofPred_eq, hP]
    refine ⟨fun u hu => hB.pos _ (Full.eval_mem P hu), ?_⟩
    obtain ⟨H, hH, hHB, h⟩ := hB.exists_roots (hconst _) _ P (Nat.lt_succ_self _)
    refine ⟨H, hH, hHB, fun x s t hst hs => pos_of_pos_of_no_root _ (fun u hu hu0 => ?_) hs⟩
    obtain ⟨k, hk, rfl⟩ := h x u (by intro h0; simp [h0] at hs) hu0
    exact hst k hk hu
  | compl _ ih =>
    obtain ⟨h1, H, hH, hHB, h⟩ := ih
    exact ⟨fun u hu => d_not (h1 u hu), H, hH, hHB, fun x s t hst hs ht =>
      hs (h x t s (by simpa only [uIcc_comm] using hst) ht)⟩
  | inter _ _ ih ih' =>
    obtain ⟨h1, H, hH, hHB, h⟩ := ih
    obtain ⟨h1', H', hH', hHB', h'⟩ := ih'
    exact ⟨fun u hu => d_and (h1 u hu) (h1' u hu), H ∪ H', hH.union hH', union_subset hHB hHB',
      fun x s t hst hs => ⟨h x s t (fun k hk => hst k (Or.inl hk)) hs.1,
        h' x s t (fun k hk => hst k (Or.inr hk)) hs.2⟩⟩

lemma exists_full_poly (σ : Type*) : ∃ B : Subring ((σ → ℝ) → ℝ), Full (algebra σ) B ∧
    ∀ p : MvPolynomial σ ℝ, (fun x => MvPolynomial.eval x p) ∈ B := by
  let φ : MvPolynomial σ ℝ →+* ((σ → ℝ) → ℝ) := RingHom.pi fun x => MvPolynomial.eval x
  obtain ⟨B, hAB, hB⟩ := exists_full (𝒜 := algebra σ) φ.range (by
    rintro _ ⟨p, rfl⟩; exact pos p)
  exact ⟨B, hB, fun p => hAB ⟨p, rfl⟩⟩

/-- **Tarski-Seidenberg**, one variable: the projection of a semialgebraic set along one coordinate
is semialgebraic. -/
theorem exists_pt {S : Set (Option σ → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic {x | ∃ t, pt x t ∈ S} := by
  obtain ⟨B, hB, hpoly⟩ := exists_full_poly σ
  obtain ⟨h1, H, hH, hHB, h⟩ := cells hB hpoly hS
  have hconst : ∀ c : ℝ, (fun _ => c) ∈ B := fun c => by simpa using hpoly (MvPolynomial.C c)
  -- the test points: the special values, points between two of them, and points beyond all
  let H' := insert 0 H
  have hH' : H'.Finite := hH.insert _
  have hHB' : H' ⊆ B := insert_subset B.zero_mem hHB
  let T : Set ((σ → ℝ) → ℝ) := image2 (fun a b x => (a x + b x) * 2⁻¹) H' H' ∪
    ((fun a x => a x + 1) '' H' ∪ (fun a x => a x - 1) '' H')
  have hT : T.Finite := (hH'.image2 _ hH').union ((hH'.image _).union (hH'.image _))
  have hTB : T ⊆ B := by
    rintro _ (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact B.mul_mem (B.add_mem (hHB' ha) (hHB' hb)) (hconst _)
    · exact B.add_mem (hHB' ha) (hconst 1)
    · exact B.sub_mem (hHB' ha) (hconst 1)
  have key : {x | ∃ t, pt x t ∈ S} = {x | ∃ u ∈ T, pt x (u x) ∈ S} := by
    ext x
    refine ⟨?_, fun ⟨u, _, hu⟩ => ⟨u x, hu⟩⟩
    rintro ⟨t, ht⟩
    by_cases htH : ∃ k ∈ H', k x = t
    · obtain ⟨k, hk, rfl⟩ := htH
      refine ⟨_, Or.inl ⟨k, hk, k, hk, rfl⟩, ?_⟩
      have : (k x + k x) * 2⁻¹ = k x := by ring
      simpa only [this] using ht
    push Not at htH
    by_cases ha : ∃ k ∈ H', k x < t
    · obtain ⟨a, ha, hat, ha'⟩ := exists_below hH' (fun g => g x) t ha
      by_cases hb : ∃ k ∈ H', t < k x
      · obtain ⟨b, hb, hbt, hb'⟩ := exists_above hH' (fun g => g x) t hb
        refine ⟨_, Or.inl ⟨a, ha, b, hb, rfl⟩, h x t _ (fun k hk hkt => ?_) ht⟩
        have h2 := ordConnected_Ioo.uIcc_subset (s := Ioo (a x) (b x)) ⟨hat, hbt⟩
          (y := (a x + b x) * 2⁻¹) (by
            have hat : a x < t := hat
            have hbt : t < b x := hbt
            constructor <;> linarith) hkt
        rcases lt_or_gt_of_ne (htH k (Or.inr hk)) with h4 | h4
        · exact absurd (ha' k (Or.inr hk) h4) (not_le.2 h2.1)
        · exact absurd (hb' k (Or.inr hk) h4) (not_le.2 h2.2)
      · push Not at hb
        refine ⟨_, Or.inr (Or.inl ⟨a, ha, rfl⟩), h x t _ (fun k hk hkt => ?_) ht⟩
        have h2 := ordConnected_Ioi.uIcc_subset (s := Ioi (a x)) hat
          (y := a x + 1) (by simp) hkt
        have h4 := lt_of_le_of_ne (hb k (Or.inr hk)) (htH k (Or.inr hk))
        exact absurd (ha' k (Or.inr hk) h4) (not_le.2 h2)
    · push Not at ha
      obtain ⟨b, hb, hbt, hb'⟩ := exists_above hH' (fun g => g x) t
        ⟨0, mem_insert _ _, lt_of_le_of_ne (ha 0 (mem_insert _ _)) (htH 0 (mem_insert _ _)).symm⟩
      refine ⟨_, Or.inr (Or.inr ⟨b, hb, rfl⟩), h x t _ (fun k hk hkt => ?_) ht⟩
      have h2 := ordConnected_Iio.uIcc_subset (s := Iio (b x)) hbt
        (y := b x - 1) (by simp) hkt
      have h4 := lt_of_le_of_ne (ha k (Or.inr hk)) (htH k (Or.inr hk)).symm
      exact absurd (hb' k (Or.inr hk) h4) (not_le.2 h2)
  rw [key]
  exact d_bex (𝒜 := algebra σ) hT fun u hu => h1 u (hTB hu)

/-- **Tarski-Seidenberg** in coordinates: dropping the coordinate `i` of `ℝ^(m+1)`. -/
theorem exists_insertNth {m : ℕ} (i : Fin (m + 1)) {S : Set (Fin (m + 1) → ℝ)}
    (hS : IsSemialgebraic S) :
    IsSemialgebraic {x : Fin m → ℝ | ∃ t, i.insertNth (α := fun _ => ℝ) t x ∈ S} := by
  have := exists_pt (hS.preimage fun j => MvPolynomial.X (R := ℝ) (finSuccEquiv' i j))
  have e : ∀ (x : Fin m → ℝ) t, i.insertNth (α := fun _ => ℝ) t x =
      fun j => pt x t (finSuccEquiv' i j) := by
    intro x t
    ext j
    refine Fin.succAboveCases i ?_ (fun j => ?_) j <;> simp [pt]
  simpa only [mem_ofPred_eq, MvPolynomial.eval_X, ← e] using this

/-- **Tarski-Seidenberg**: the image of a semialgebraic set in `ℝ^(m+1)` under the projection to
`ℝ^m` which drops the coordinate `i` is semialgebraic. -/
theorem image_removeNth {m : ℕ} (i : Fin (m + 1)) {S : Set (Fin (m + 1) → ℝ)}
    (hS : IsSemialgebraic S) :
    IsSemialgebraic ((fun y => i.removeNth y : (Fin (m + 1) → ℝ) → Fin m → ℝ) '' S) := by
  convert hS.exists_insertNth i using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y i, by simpa using hy⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, ht, by simp⟩

/-- Semialgebraic sets are closed under `∃ y ∈ ℝ^τ`, `τ` finite; the set `σ` of the remaining
variables is arbitrary. -/
theorem exists_sum [Finite τ] {S : Set (σ ⊕ τ → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic {x : σ → ℝ | ∃ y : τ → ℝ, Sum.elim x y ∈ S} := by
  induction τ using Finite.induction_empty_option with
  | of_equiv e ih =>
    rename_i α β
    have := ih (hS.preimage fun j => MvPolynomial.X (R := ℝ) (Sum.map id e.symm j))
    convert this using 3 with x
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y ∘ e, ?_⟩
      refine mem_of_eq_of_mem (s := S) ?_ hy
      ext (j | j) <;> simp
    · rintro ⟨y, hy⟩
      refine ⟨y ∘ e.symm, ?_⟩
      refine mem_of_eq_of_mem (s := S) ?_ hy
      ext (j | j) <;> simp
  | h_empty =>
    have := hS.preimage (σ := σ) (Sum.elim (fun i => MvPolynomial.X i) fun j => j.elim)
    convert this using 3 with x
    have e : ∀ y : PEmpty → ℝ, Sum.elim x y = fun i => MvPolynomial.eval x
        ((Sum.elim (fun i => MvPolynomial.X i) fun j => j.elim : σ ⊕ PEmpty → MvPolynomial σ ℝ) i) := by
      intro y; ext (j | j)
      · simp
      · exact j.elim
    exact ⟨fun ⟨y, hy⟩ => e y ▸ hy, fun h => ⟨fun j => j.elim, by rw [e]; exact h⟩⟩
  | h_option ih =>
    rename_i α _
    let g : σ ⊕ Option α → Option (σ ⊕ α) :=
      Sum.elim (fun i => some (Sum.inl i)) fun o => o.elim none fun a => some (Sum.inr a)
    have := ih (exists_pt (hS.preimage fun j => MvPolynomial.X (R := ℝ) (g j)))
    convert this using 3 with x
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun a => y (some a), y none, ?_⟩
      refine mem_of_eq_of_mem (s := S) ?_ hy
      ext (j | _ | j) <;> simp [g, pt]
    · rintro ⟨y, t, hy⟩
      refine ⟨fun o => o.elim t y, ?_⟩
      refine mem_of_eq_of_mem (s := S) ?_ hy
      ext (j | _ | j) <;> simp [g, pt]

/-- Semialgebraic sets are closed under `∀ y ∈ ℝ^τ`, `τ` finite. -/
theorem forall_sum [Finite τ] {S : Set (σ ⊕ τ → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic {x : σ → ℝ | ∀ y : τ → ℝ, Sum.elim x y ∈ S} := by
  have := hS.compl.exists_sum.compl
  simpa [compl_ofPred] using this

/-- The image of a semialgebraic set under a polynomial map `ℝ^σ → ℝ^τ` is semialgebraic. -/
theorem image [Finite σ] [Finite τ] {S : Set (σ → ℝ)} (hS : IsSemialgebraic S)
    (φ : τ → MvPolynomial σ ℝ) :
    IsSemialgebraic ((fun x i => MvPolynomial.eval x (φ i)) '' S) := by
  have h1 := hS.preimage fun j => MvPolynomial.X (R := ℝ) (Sum.inr j : τ ⊕ σ)
  have h2 := iInter fun i : τ => eq_zero
    (MvPolynomial.rename Sum.inr (φ i) - MvPolynomial.X (R := ℝ) (Sum.inl i : τ ⊕ σ))
  convert (h1.inter h2).exists_sum using 1
  ext y
  simp [MvPolynomial.eval_rename, Function.comp_def, funext_iff, sub_eq_zero]

/-! ### Semialgebraic subsets of the line -/

/-- A semialgebraic subset `T` of the line has finitely many break points: membership in `T` is
constant on each interval that contains none of them. -/
theorem finite_breaks {T : Set ℝ} (hT : IsSemialgebraic {y : Fin 1 → ℝ | y 0 ∈ T}) :
    ∃ F : Set ℝ, F.Finite ∧ ∀ s t, (∀ c ∈ F, c ∉ uIcc s t) → (s ∈ T ↔ t ∈ T) := by
  obtain ⟨B, hB, hpoly⟩ := exists_full_poly Empty
  obtain ⟨-, H, hH, -, h⟩ := cells hB hpoly
    (hT.preimage fun _ => MvPolynomial.X (R := ℝ) (none : Option Empty))
  simp only [MvPolynomial.eval_X, mem_ofPred_eq, pt, Option.elim_none] at h
  refine ⟨(fun k => k default) '' H, hH.image _, fun s t hst => ?_⟩
  have h' : ∀ k ∈ H, k default ∉ uIcc s t := fun k hk => hst _ ⟨k, hk, rfl⟩
  exact ⟨h default s t h', h default t s (by simpa only [uIcc_comm] using h')⟩

/-- A semialgebraic subset of the line is a finite union of intervals (order-connected sets; points
are intervals too). -/
theorem finite_union_intervals {T : Set ℝ} (hT : IsSemialgebraic {y : Fin 1 → ℝ | y 0 ∈ T}) :
    ∃ I : Set (Set ℝ), I.Finite ∧ (∀ J ∈ I, J.OrdConnected) ∧ T = ⋃₀ I := by
  obtain ⟨F, hF, h⟩ := hT.finite_breaks
  -- the position of `t` relative to the break points
  let pos : ℝ → Set ℝ × Set ℝ := fun t => (F ∩ Iio t, F ∩ Iic t)
  have hpos : ∀ s t, s ≤ t → pos s = pos t → s = t ∨ ∀ c ∈ F, c ∉ Icc s t := by
    intro s t hst he
    rcases hst.eq_or_lt with h1 | h1
    · exact Or.inl h1
    right
    rintro c hc ⟨hsc, hct⟩
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    have h2 : c ∈ F ∩ Iic s := by
      have : c ∈ F ∩ Iic t := ⟨hc, hct⟩
      rwa [← show F ∩ Iic s = F ∩ Iic t from e2] at this
    have h3 : c = s := le_antisymm h2.2 hsc
    have h4 : c ∈ F ∩ Iio t := ⟨hc, h3 ▸ h1⟩
    rw [← show F ∩ Iio s = F ∩ Iio t from e1] at h4
    exact absurd h4.2 (by simp [h3])
  have hfin : (range pos).Finite :=
    (hF.finite_subsets.prod hF.finite_subsets).subset (by
      rintro _ ⟨t, rfl⟩; exact ⟨inter_subset_left, inter_subset_left⟩)
  refine ⟨(fun v => pos ⁻¹' {v}) '' (pos '' T), (hfin.subset (image_subset_range _ _)).image _,
    ?_, ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    refine ⟨fun s hs t ht u hu => ?_⟩
    have mono : ∀ {a b : ℝ}, a ≤ b → F ∩ Iio a ⊆ F ∩ Iio b ∧ F ∩ Iic a ⊆ F ∩ Iic b := fun hab =>
      ⟨inter_subset_inter_right _ (Iio_subset_Iio hab), inter_subset_inter_right _ (Iic_subset_Iic.2 hab)⟩
    have hs : pos s = v := hs
    have ht : pos t = v := ht
    have e := hs.trans ht.symm
    change pos u = v
    rw [← hs]
    have m1 := mono hu.1
    have m2 := mono hu.2
    have e1 : F ∩ Iio s = F ∩ Iio t := congrArg Prod.fst e
    have e2 : F ∩ Iic s = F ∩ Iic t := congrArg Prod.snd e
    exact Prod.ext (Subset.antisymm (m2.1.trans e1.ge) m1.1) (Subset.antisymm (m2.2.trans e2.ge) m1.2)
  · ext t
    constructor
    · intro ht
      exact ⟨_, ⟨pos t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, ht⟩
      have ht : pos t = pos s := ht
      rcases le_total s t with hst | hst
      · rcases hpos s t hst ht.symm with rfl | h1
        · exact hs
        · exact (h s t (by rwa [uIcc_of_le hst])).1 hs
      · rcases hpos t s hst ht with rfl | h1
        · exact hs
        · exact (h t s (by rwa [uIcc_of_le hst])).2 hs

/-- A countable semialgebraic subset of the line is finite. -/
theorem finite_of_countable {T : Set ℝ} (hT : IsSemialgebraic {y : Fin 1 → ℝ | y 0 ∈ T})
    (hc : T.Countable) : T.Finite := by
  obtain ⟨F, hF, h⟩ := hT.finite_breaks
  refine hF.subset fun t ht => ?_
  by_contra htF
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl t htF
  obtain ⟨s, hs, hsT⟩ := (hc.dense_compl ℝ).exists_mem_open Metric.isOpen_ball
    ⟨t, Metric.mem_ball_self he⟩
  refine hs ((h t s fun c hcF hcu => ?_).1 ht)
  rw [Real.ball_eq_Ioo] at hball hsT
  exact hball (ordConnected_Ioo.uIcc_subset (by constructor <;> linarith) hsT hcu) hcF

/-- A countable semialgebraic set in `ℝ^σ`, `σ` finite, is finite. -/
theorem finite_of_countable_pi [Finite σ] {S : Set (σ → ℝ)} (hS : IsSemialgebraic S)
    (hc : S.Countable) : S.Finite := by
  have h : ∀ i, ((fun x : σ → ℝ => x i) '' S).Finite := by
    intro i
    refine finite_of_countable ?_ (hc.image _)
    convert hS.image (τ := Fin 1) (fun _ => MvPolynomial.X i) using 1
    ext y
    simp [funext_iff]
  exact (Set.Finite.pi h).subset fun x hx i _ => ⟨x, hx, rfl⟩

end IsSemialgebraic

/-! ### Instances: the hypotheses are satisfiable, and countability is needed -/

/-- The unit circle; its projection to the first coordinate is semialgebraic. -/
example : IsSemialgebraic {x : Fin 1 → ℝ | ∃ t, (1 : Fin 2).insertNth (α := fun _ => ℝ) t x ∈
    {z : Fin 2 → ℝ | MvPolynomial.eval z (.X 0 ^ 2 + .X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) = 0}} :=
  (IsSemialgebraic.eq_zero _).exists_insertNth 1

/-- The integers are not semialgebraic. -/
example : ¬ IsSemialgebraic {y : Fin 1 → ℝ | y 0 ∈ range ((↑) : ℤ → ℝ)} := fun h =>
  infinite_range_of_injective Int.cast_injective (h.finite_of_countable (countable_range _))
