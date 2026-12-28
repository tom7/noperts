module

public import MinimalityExtra.FourDim
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Seven vertices: every list of heights is one fold

Proofs of `SevenHeightsAreOneFold`, `EightHeightsNeedNotBeOneFold` and `SevenVertexRupertIffOneFoldMovesInside`.

A vertex with its height is the vector `P a = (1, x a, k a)` of `ℝ⁵`, and `h : Fin 5 → ℝ` is a function on such vectors. A
*support* is an `h` with `h 4 = ±1` that is nonnegative on all seven and zero on four of them.

- `exists_support`: For generic `P`, a support goes through each vertex.
- `search_all`: The finite computation.
- `generic_fold`: For generic `P`, two supports of the same sign contain all seven.
- `eventually_det_ne`: A perturbation along the moment curve is generic.
- `limit_support`: Supports have a limit, because no supporting plane contains four vertices.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter Matrix

namespace MinimalityExtra

open Minimality

namespace FoldSeven

/-! ### The finite computation -/

/-- The set of the bits of `m`. -/
def bitsOf (m : ℕ) : Finset (Fin 7) := Finset.univ.filter fun a => m.testBit a

/-- The positions of the bits of `m`, in increasing order. -/
def bitList (m : ℕ) : List ℕ := (List.range 7).filter fun a => m.testBit a

/-- A triple of positions at which the sign word `e` alternates. -/
def alternates (e m : ℕ) : Bool :=
  match bitList m with
  | [i, j, l] => (e.testBit i != e.testBit j) && (e.testBit j != e.testBit l)
  | _ => false

def triples (e : ℕ) : List ℕ := (List.range 128).filter (alternates e)

/-- Four triples that satisfy a linear identity with positive coefficients. -/
def identity (t1 t2 t3 t4 : ℕ) : Bool :=
  (t1 &&& t3 &&& (127 ^^^ (t2 ||| t4)) != 0) && (t2 &&& t3 &&& (127 ^^^ (t1 ||| t4)) != 0) &&
    (t1 &&& t4 &&& (127 ^^^ (t2 ||| t3)) != 0) && decide ((bitList (t1 ||| t2 ||| t3 ||| t4)).length ≤ 5)

def hasIdentity (R B : List ℕ) : Bool :=
  R.any fun t1 => R.any fun t2 => B.any fun t3 => B.any fun t4 => identity t1 t2 t3 t4

/-- A coloring is impossible: a label is missed by no triple of one color, or there is an identity. -/
def impossible (R B : List ℕ) : Bool :=
  (List.range 7).any (fun a => (R.all fun t => t.testBit a) || (B.all fun t => t.testBit a)) ||
    hasIdentity R B || hasIdentity B R

/-- All colorings in which disjoint triples have different colors. -/
def search (R B : List ℕ) : List ℕ → Bool
  | [] => impossible R B
  | t :: P => (if R.all (fun s => s &&& t != 0) then search (t :: R) B P else true) &&
      (if B.all (fun s => s &&& t != 0) then search R (t :: B) P else true)

theorem search_all : ((List.range 128).all fun e => search [] [] (triples e)) = true := by decide +kernel

theorem search_sound (c : ℕ → Bool) (Q : ℕ → Prop) (hd : ∀ s t, Q s → Q t → s &&& t = 0 → c s ≠ c t) :
    ∀ P R B : List ℕ, (∀ s ∈ P, Q s) → (∀ s ∈ R, Q s ∧ c s = true) → (∀ s ∈ B, Q s ∧ c s = false) →
      search R B P = true → ∃ R' B' : List ℕ, R ⊆ R' ∧ B ⊆ B' ∧ (∀ s ∈ P, s ∈ R' ∨ s ∈ B') ∧
        (∀ s ∈ R', Q s ∧ c s = true) ∧ (∀ s ∈ B', Q s ∧ c s = false) ∧ impossible R' B' = true := by
  intro P
  induction P with
  | nil =>
    intro R B _ hR hB h
    exact ⟨R, B, List.Subset.refl _, List.Subset.refl _, by simp, hR, hB, h⟩
  | cons t P ih =>
    intro R B hP hR hB h
    have ht : Q t := hP t List.mem_cons_self
    have hP' : ∀ s ∈ P, Q s := fun s hs => hP s (List.mem_cons_of_mem _ hs)
    rw [search, Bool.and_eq_true] at h
    cases hc : c t with
    | true =>
      have hall : R.all (fun s => s &&& t != 0) = true := by
        rw [List.all_eq_true]
        intro s hs
        rw [bne_iff_ne]
        intro h0
        exact hd s t (hR s hs).1 ht h0 ((hR s hs).2.trans hc.symm)
      rw [ite_eq_left hall] at h
      obtain ⟨R', B', h1, h2, h3, h4, h5, h6⟩ := ih (t :: R) B hP' (List.forall_mem_cons.2 ⟨⟨ht, hc⟩, hR⟩) hB h.1
      refine ⟨R', B', fun s hs => h1 (List.mem_cons_of_mem _ hs), h2, ?_, h4, h5, h6⟩
      exact List.forall_mem_cons.2 ⟨Or.inl (h1 List.mem_cons_self), h3⟩
    | false =>
      have hall : B.all (fun s => s &&& t != 0) = true := by
        rw [List.all_eq_true]
        intro s hs
        rw [bne_iff_ne]
        intro h0
        exact hd s t (hB s hs).1 ht h0 ((hB s hs).2.trans hc.symm)
      rw [ite_eq_left hall] at h
      obtain ⟨R', B', h1, h2, h3, h4, h5, h6⟩ := ih R (t :: B) hP' hR (List.forall_mem_cons.2 ⟨⟨ht, hc⟩, hB⟩) h.2
      refine ⟨R', B', h1, fun s hs => h2 (List.mem_cons_of_mem _ hs), ?_, h4, h5, h6⟩
      exact List.forall_mem_cons.2 ⟨Or.inr (h2 List.mem_cons_self), h3⟩

theorem bitList_triple : ∀ i j l : Fin 7, i < j → j < l →
    bitList (2 ^ i.val ||| 2 ^ j.val ||| 2 ^ l.val) = [i.val, j.val, l.val] ∧
      (2 ^ i.val ||| 2 ^ j.val ||| 2 ^ l.val) < 128 ∧
      bitsOf (2 ^ i.val ||| 2 ^ j.val ||| 2 ^ l.val) = {i, j, l} := by decide +kernel

theorem of_three : ∀ m < 128, (bitList m).length = 3 → ∃ i j l : Fin 7, i < j ∧ j < l ∧
    m = 2 ^ i.val ||| 2 ^ j.val ||| 2 ^ l.val := by decide +kernel

theorem card_bitsOf : ∀ m < 128, (bitsOf m).card = (bitList m).length := by decide +kernel

theorem mem_bitsOf (m : ℕ) (a : Fin 7) : a ∈ bitsOf m ↔ m.testBit a = true := by simp [bitsOf]

theorem mem_triples {e m : ℕ} : m ∈ triples e ↔ m < 128 ∧ alternates e m = true := by
  simp [triples, List.mem_filter, List.mem_range]

theorem mem_triples_iff (e m : ℕ) : m ∈ triples e ↔ ∃ i j l : Fin 7, i < j ∧ j < l ∧
    m = 2 ^ i.val ||| 2 ^ j.val ||| 2 ^ l.val ∧ e.testBit i ≠ e.testBit j ∧ e.testBit j ≠ e.testBit l := by
  rw [mem_triples]
  constructor
  · rintro ⟨hm, h⟩
    have h3 : (bitList m).length = 3 := by
      unfold alternates at h
      split at h
      · rename_i heq; rw [heq]; rfl
      · exact absurd h Bool.false_ne_true
    obtain ⟨i, j, l, hij, hjl, rfl⟩ := of_three m hm h3
    rw [alternates, (bitList_triple i j l hij hjl).1] at h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact ⟨i, j, l, hij, hjl, rfl, h⟩
  · rintro ⟨i, j, l, hij, hjl, rfl, h⟩
    refine ⟨(bitList_triple i j l hij hjl).2.1, ?_⟩
    rw [alternates, (bitList_triple i j l hij hjl).1]
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact h

/-! ### Generic lifted points -/

section Generic

variable (P : Fin 7 → Fin 5 → ℝ)

/-- The labels at which the function `h` vanishes. -/
noncomputable def zeros (h : Fin 5 → ℝ) : Finset (Fin 7) := Finset.univ.filter fun a => P a ⬝ᵥ h = 0

theorem mem_zeros (h : Fin 5 → ℝ) (a : Fin 7) : a ∈ zeros P h ↔ P a ⬝ᵥ h = 0 := by simp [zeros]

/-- A support with sign `σ`. -/
def Supp (σ : ℝ) (h : Fin 5 → ℝ) : Prop := h 4 = σ ∧ (∀ a, 0 ≤ P a ⬝ᵥ h) ∧ (zeros P h).card = 4

/-- Any five of the lifted points are independent. -/
def Five : Prop := ∀ S : Finset (Fin 7), S.card = 5 → ∀ h : Fin 5 → ℝ, (∀ a ∈ S, P a ⬝ᵥ h = 0) → h = 0

/-- Any four of the points are independent. -/
def Four : Prop := ∀ S : Finset (Fin 7), S.card = 4 → ∀ h : Fin 5 → ℝ, h 4 = 0 → (∀ a ∈ S, P a ⬝ᵥ h = 0) → h = 0

/-- Each point is a vertex. -/
def Vertices : Prop := ∀ a, ∃ h : Fin 5 → ℝ, h 4 = 0 ∧ P a ⬝ᵥ h = 0 ∧ ∀ b ≠ a, 0 < P b ⬝ᵥ h

variable {P}

theorem eq_zero_of_five (h5 : Five P) (h : Fin 5 → ℝ) (S : Finset (Fin 7)) (hS : 5 ≤ S.card)
    (hz : ∀ a ∈ S, P a ⬝ᵥ h = 0) : h = 0 := by
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq hS
  exact h5 T hc h fun a ha => hz a (hT ha)

theorem exists_support (h0 : ∀ a, P a 0 = 1) (h5 : Five P) (h4 : Four P) (hv : Vertices P) (σ : ℝ) (hσ : σ ≠ 0)
    (a : Fin 7) : ∃ h, Supp P σ h ∧ P a ⬝ᵥ h = 0 := by
  have push : ∀ n : ℕ, ∀ g : Fin 5 → ℝ, g 4 = σ → (∀ b, 0 ≤ P b ⬝ᵥ g) → P a ⬝ᵥ g = 0 → 4 - (zeros P g).card ≤ n →
      ∃ h, Supp P σ h ∧ P a ⬝ᵥ h = 0 := by
    intro n
    induction n with
    | zero =>
      intro g g4 gn ga hn
      refine ⟨g, ⟨g4, gn, le_antisymm ?_ (by omega)⟩, ga⟩
      by_contra hc
      have := eq_zero_of_five h5 g (zeros P g) (by omega) fun b hb => (mem_zeros P g b).1 hb
      exact hσ (by rw [← g4, this]; rfl)
    | succ n ih =>
      intro g g4 gn ga hn
      by_cases hc : 4 ≤ (zeros P g).card
      · exact ih g g4 gn ga (by omega)
      set Z := zeros P g with hZ
      let φ : (Fin 5 → ℝ) →ₗ[ℝ] ℝ × (Z → ℝ) :=
        (LinearMap.proj 4).prod (LinearMap.pi fun b : Z => (LinearMap.proj b.1) ∘ₗ (Matrix.of P).mulVecLin)
      have hker : LinearMap.ker φ ≠ ⊥ := by
        refine LinearMap.ker_ne_bot_of_finrank_lt ?_
        rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
          Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin]
        omega
      obtain ⟨h, hh, hne⟩ := (Submodule.ne_bot_iff _).1 hker
      rw [LinearMap.mem_ker] at hh
      have hh4 : h 4 = 0 := congrArg Prod.fst hh
      have hhZ : ∀ b ∈ Z, P b ⬝ᵥ h = 0 := fun b hb => congrFun (congrArg Prod.snd hh) ⟨b, hb⟩
      have hex : ∃ h : Fin 5 → ℝ, h 4 = 0 ∧ (∀ b ∈ Z, P b ⬝ᵥ h = 0) ∧ ∃ b, P b ⬝ᵥ h < 0 := by
        have : ∃ b, P b ⬝ᵥ h ≠ 0 := by
          by_contra hall
          push Not at hall
          obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 7))) (n := 4) (by simp)
          exact hne (h4 T hT h hh4 fun b _ => hall b)
        obtain ⟨b, hb⟩ := this
        rcases lt_or_gt_of_ne hb with hb | hb
        · exact ⟨h, hh4, hhZ, b, hb⟩
        · refine ⟨-h, by simp [hh4], fun c hc => by simp [hhZ c hc], b, by simpa using hb⟩
      obtain ⟨h, hh4, hhZ, b, hb⟩ := hex
      set N := Finset.univ.filter fun c => P c ⬝ᵥ h < 0 with hN
      have hNne : N.Nonempty := ⟨b, by simp [hN, hb]⟩
      obtain ⟨d, hd, hmin⟩ := N.exists_min_image (fun c => P c ⬝ᵥ g / -(P c ⬝ᵥ h)) hNne
      have hdneg : P d ⬝ᵥ h < 0 := (Finset.mem_filter.1 hd).2
      set t := P d ⬝ᵥ g / -(P d ⬝ᵥ h) with ht
      have htn : 0 ≤ t := div_nonneg (gn d) (by linarith)
      have val : ∀ c, P c ⬝ᵥ (g + t • h) = P c ⬝ᵥ g + t * (P c ⬝ᵥ h) := fun c => by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have gn' : ∀ c, 0 ≤ P c ⬝ᵥ (g + t • h) := by
        intro c
        rw [val]
        by_cases hc : P c ⬝ᵥ h < 0
        · have := hmin c (by simp [hN, hc])
          rw [le_div_iff₀ (by linarith)] at this
          linarith
        · have := mul_nonneg htn (not_lt.1 hc)
          linarith [gn c]
      have hZd : insert d Z ⊆ zeros P (g + t • h) := by
        intro c hc
        rw [mem_zeros, val]
        rcases Finset.mem_insert.1 hc with rfl | hc
        · have : P c ⬝ᵥ h ≠ 0 := hdneg.ne
          rw [ht]
          field_simp
          ring
        · rw [hhZ c hc, (mem_zeros P g c).1 hc]; ring
      have hdZ : d ∉ Z := fun hd => hdneg.ne (hhZ d hd)
      refine ih (g + t • h) (by simp [g4, hh4]) gn' ?_ ?_
      · exact (mem_zeros P _ a).1 (hZd (Finset.mem_insert_of_mem (by rw [hZ, mem_zeros]; exact ga)))
      · have := Finset.card_le_card hZd
        rw [Finset.card_insert_of_notMem hdZ] at this
        omega
  obtain ⟨u, u4, ua, up⟩ := hv a
  set M := ∑ b ∈ Finset.univ.erase a, |σ * (P b 4 - P a 4)| / (P b ⬝ᵥ u) with hM
  set g : Fin 5 → ℝ := Pi.single 4 σ - Pi.single 0 (σ * P a 4) + M • u with hg
  have val : ∀ b, P b ⬝ᵥ g = σ * (P b 4 - P a 4) + M * (P b ⬝ᵥ u) := by
    intro b
    rw [hg, dotProduct_add, dotProduct_sub, dotProduct_single, dotProduct_single, dotProduct_smul, smul_eq_mul,
      h0]
    ring
  have ga : P a ⬝ᵥ g = 0 := by rw [val, ua]; ring
  refine push 4 g ?_ (fun b => ?_) ga (by omega)
  · simp [hg, u4]
  by_cases hb : b = a
  · rw [hb, ga]
  have hpos := up b hb
  have hterm : |σ * (P b 4 - P a 4)| / (P b ⬝ᵥ u) ≤ M := by
    refine Finset.single_le_sum (f := fun b => |σ * (P b 4 - P a 4)| / (P b ⬝ᵥ u)) (fun c hc => ?_)
      (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩)
    exact div_nonneg (abs_nonneg _) (up c (Finset.ne_of_mem_erase hc)).le
  rw [div_le_iff₀ hpos] at hterm
  rw [val]
  linarith [neg_abs_le (σ * (P b 4 - P a 4))]

theorem interpolate (h5 : Five P) (S : Finset (Fin 7)) (hS : S.card = 5) (f : Fin 7 → ℝ) :
    ∃ h : Fin 5 → ℝ, ∀ a ∈ S, P a ⬝ᵥ h = f a := by
  let φ : (Fin 5 → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun b : S => (LinearMap.proj b.1) ∘ₗ (Matrix.of P).mulVecLin
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun h hh => h5 S hS h fun a ha => congrFun hh ⟨a, ha⟩
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_fin, hS])).1 hinj
  obtain ⟨h, hh⟩ := hsurj fun a => f a.1
  exact ⟨h, fun a ha => congrFun hh ⟨a, ha⟩⟩

/-- A dependency of the lifted points annihilates the values of each function. -/
theorem sum_dep {w : Fin 7 → ℝ} (hw : w ᵥ* Matrix.of P = 0) (h : Fin 5 → ℝ) : ∑ a, w a * (P a ⬝ᵥ h) = 0 := by
  change w ⬝ᵥ (Matrix.of P *ᵥ h) = 0
  rw [dotProduct_mulVec, hw, zero_dotProduct]

theorem exists_dependencies (h5 : Five P) : ∃ lam mu : Fin 7 → ℝ, lam ᵥ* Matrix.of P = 0 ∧ mu ᵥ* Matrix.of P = 0 ∧
    (∀ a, lam a ≠ 0) ∧ ∀ i j, i ≠ j → lam i * mu j - lam j * mu i ≠ 0 := by
  set φ := (Matrix.of P).vecMulLinear with hφ
  have hk : 2 ≤ Module.finrank ℝ (LinearMap.ker φ) := by
    have h1 := φ.finrank_range_add_finrank_ker
    have h2 := (LinearMap.range φ).finrank_le
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 h2
    omega
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hk
  set u : Fin 7 → ℝ := (f 0).1 with hu
  set v : Fin 7 → ℝ := (f 1).1 with hv
  have hu0 : u ᵥ* Matrix.of P = 0 := (f 0).2
  have hv0 : v ᵥ* Matrix.of P = 0 := (f 1).2
  have hdet : ∀ i j, i ≠ j → u i * v j - u j * v i ≠ 0 := by
    intro i j hij hd
    have hM : (!![u i, u j; v i, v j]).det = 0 := by rw [det_fin_two_of]; linarith
    obtain ⟨c, hc, hcm⟩ := exists_vecMul_eq_zero_iff.2 hM
    have hi : c 0 * u i + c 1 * v i = 0 := by simpa [vecMul, dotProduct, Fin.sum_univ_two] using congrFun hcm 0
    have hj : c 0 * u j + c 1 * v j = 0 := by simpa [vecMul, dotProduct, Fin.sum_univ_two] using congrFun hcm 1
    set w : Fin 7 → ℝ := c 0 • u + c 1 • v with hw
    have hw0 : w ᵥ* Matrix.of P = 0 := by rw [hw, add_vecMul, smul_vecMul, smul_vecMul, hu0, hv0]; simp
    have hwz : w = 0 := by
      set S : Finset (Fin 7) := {i, j}ᶜ with hS
      have hS5 : S.card = 5 := by rw [hS, Finset.card_compl, Finset.card_pair hij]; rfl
      funext a
      by_cases ha : a ∈ S
      · obtain ⟨h, hh⟩ := interpolate h5 S hS5 (Pi.single a 1)
        have := sum_dep hw0 h
        rw [Finset.sum_eq_single a] at this
        · simpa [hh a ha] using this
        · intro b _ hb
          by_cases hbS : b ∈ S
          · rw [hh b hbS, Pi.single_eq_of_ne hb, mul_zero]
          · have : b = i ∨ b = j := by simpa [hS, or_iff_not_imp_left] using hbS
            rcases this with rfl | rfl
            · simp [hw, hi]
            · simp [hw, hj]
        · simp
      · have : a = i ∨ a = j := by simpa [hS, or_iff_not_imp_left] using ha
        rcases this with rfl | rfl
        · simpa [hw] using hi
        · simpa [hw] using hj
    have hsum : ∑ n : Fin 2, c n • f n = 0 := by
      rw [Fin.sum_univ_two]
      exact Subtype.ext hwz
    have := Fintype.linearIndependent_iff.1 hf c hsum
    exact hc (funext this)
  have hfin : (Set.range fun a => -(u a) / v a).Finite := Set.finite_range _
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  refine ⟨u + t • v, v, ?_, hv0, fun a ha => ?_, fun i j hij => ?_⟩
  · rw [add_vecMul, smul_vecMul, hu0, hv0]; simp
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha
    by_cases hva : v a = 0
    · rw [hva, mul_zero, add_zero] at ha
      obtain ⟨b, hb⟩ := exists_ne a
      exact hdet a b hb.symm (by rw [ha, hva]; ring)
    · exact ht ⟨a, by dsimp only; rw [div_eq_iff hva]; linarith⟩
  · have := hdet i j hij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    intro h
    exact this (by linear_combination h)

/-- A function that vanishes off `T` and is positive on `T`. -/
def PosOn (P : Fin 7 → Fin 5 → ℝ) (T : Finset (Fin 7)) (h : Fin 5 → ℝ) : Prop :=
  (∀ a ∉ T, P a ⬝ᵥ h = 0) ∧ ∀ a ∈ T, 0 < P a ⬝ᵥ h

theorem posOn_last_ne (h4 : Four P) {T : Finset (Fin 7)} (hT : T.card = 3) {h : Fin 5 → ℝ} (hh : PosOn P T h) :
    h 4 ≠ 0 := by
  intro e
  have hc : Tᶜ.card = 4 := by rw [Finset.card_compl, hT]; rfl
  have := h4 Tᶜ hc h e fun a ha => hh.1 a (Finset.mem_compl.1 ha)
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < T.card by omega)
  have := hh.2 a ha
  simp [*] at this

theorem posOn_color (h5 : Five P) {T : Finset (Fin 7)} (hT : T.card = 3) {h g : Fin 5 → ℝ} (hh : PosOn P T h)
    (hg : PosOn P T g) (h4 : 0 < h 4) : 0 < g 4 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < T.card by omega)
  have hha := hh.2 a ha
  set t := P a ⬝ᵥ g / (P a ⬝ᵥ h) with ht
  have htp : 0 < t := div_pos (hg.2 a ha) hha
  have e : g - t • h = 0 := by
    refine eq_zero_of_five h5 _ (insert a Tᶜ) ?_ fun b hb => ?_
    · rw [Finset.card_insert_of_notMem (by simpa using ha), Finset.card_compl, hT]; rfl
    · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [ht, div_mul_cancel₀ _ hha.ne', sub_self]
      · rw [hg.1 b (Finset.mem_compl.1 hb), hh.1 b (Finset.mem_compl.1 hb), mul_zero, sub_zero]
  rw [sub_eq_zero.1 e]
  exact mul_pos htp h4

theorem supp_of_posOn (h4 : Four P) {T : Finset (Fin 7)} (hT : T.card = 3) {h : Fin 5 → ℝ} (hh : PosOn P T h)
    (σ : ℝ) (hσ : 0 < σ / h 4) : Supp P σ ((σ / h 4) • h) ∧ zeros P ((σ / h 4) • h) = Tᶜ := by
  have val : ∀ a, P a ⬝ᵥ ((σ / h 4) • h) = σ / h 4 * (P a ⬝ᵥ h) := fun a => by rw [dotProduct_smul, smul_eq_mul]
  have hz : zeros P ((σ / h 4) • h) = Tᶜ := by
    ext a
    rw [mem_zeros, val, mul_eq_zero, or_iff_right hσ.ne', Finset.mem_compl]
    exact ⟨fun h0 ha => (hh.2 a ha).ne' h0, hh.1 a⟩
  refine ⟨⟨?_, fun a => ?_, ?_⟩, hz⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (posOn_last_ne h4 hT hh)]
  · rw [val]
    by_cases ha : a ∈ T
    · exact (mul_pos hσ (hh.2 a ha)).le
    · rw [hh.1 a ha, mul_zero]
  · rw [hz, Finset.card_compl, hT]; rfl

theorem sum_triple {i j l : Fin 7} (hij : i < j) (hjl : j < l) (w f : Fin 7 → ℝ)
    (hf : ∀ a ∉ ({i, j, l} : Finset (Fin 7)), f a = 0) : ∑ a, w a * f a = w i * f i + w j * f j + w l * f l := by
  rw [← Finset.sum_subset (Finset.subset_univ {i, j, l}) fun a _ ha => by rw [hf a ha, mul_zero],
    Finset.sum_insert (by simp [hij.ne, (hij.trans hjl).ne]), Finset.sum_insert (by simp [hjl.ne]),
    Finset.sum_singleton, add_assoc]

/-- The determinant of two rows of the dependencies, from the order of the slopes. -/
theorem det_pos_iff {lam mu : Fin 7 → ℝ} (hl : ∀ a, lam a ≠ 0) {i j : Fin 7} (hs : mu i / lam i < mu j / lam j) :
    (0 < lam i * mu j - lam j * mu i ↔ 0 < lam i * lam j) ∧
      (lam i * mu j - lam j * mu i < 0 ↔ lam i * lam j < 0) := by
  have e : lam i * mu j - lam j * mu i = lam i * lam j * (mu j / lam j - mu i / lam i) := by
    have := hl i
    have := hl j
    field_simp
  have hp : 0 < mu j / lam j - mu i / lam i := by linarith
  rw [e]
  exact ⟨mul_pos_iff_of_pos_right hp, by
    rw [← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right hp, neg_pos]⟩

theorem alternating_of_posOn {lam mu : Fin 7 → ℝ} (hlam : lam ᵥ* Matrix.of P = 0) (hmu : mu ᵥ* Matrix.of P = 0)
    (hl : ∀ a, lam a ≠ 0) (hs : ∀ i j : Fin 7, i < j → mu i / lam i < mu j / lam j) {i j l : Fin 7}
    (hij : i < j) (hjl : j < l) {h : Fin 5 → ℝ} (hh : PosOn P {i, j, l} h) :
    decide (0 < lam i) ≠ decide (0 < lam j) ∧ decide (0 < lam j) ≠ decide (0 < lam l) := by
  have e1 := sum_dep hlam h
  have e2 := sum_dep hmu h
  rw [sum_triple hij hjl _ _ hh.1] at e1 e2
  have pi := hh.2 i (by simp)
  have pj := hh.2 j (by simp)
  have pl := hh.2 l (by simp)
  have dij := (det_pos_iff hl (hs i j hij))
  have dil := (det_pos_iff hl (hs i l (hij.trans hjl)))
  have djl := (det_pos_iff hl (hs j l hjl))
  have a : (P i ⬝ᵥ h) * (lam i * mu l - lam l * mu i) + (P j ⬝ᵥ h) * (lam j * mu l - lam l * mu j) = 0 := by
    linear_combination mu l * e1 - lam l * e2
  have b : (P j ⬝ᵥ h) * (lam i * mu j - lam j * mu i) + (P l ⬝ᵥ h) * (lam i * mu l - lam l * mu i) = 0 := by
    linear_combination (-(mu i)) * e1 + lam i * e2
  have key : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → ∀ z : ℝ, z ≠ 0 → (0 < x * z → y * z < 0) →
      (x * z < 0 → 0 < y * z) → decide (0 < x) ≠ decide (0 < y) := by
    intro x y hx hy z hz h1 h2 e
    rw [decide_eq_decide] at e
    rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hz with hz | hz
    · exact absurd (h1 (mul_pos_of_neg_of_neg hx hz)) (not_lt.2
        (mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 fun c => hx.not_gt (e.2 c)) hy) hz).le)
    · exact absurd (h2 (mul_neg_of_neg_of_pos hx hz)) (not_lt.2
        (mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.1 fun c => hx.not_gt (e.2 c)) hy) hz).le)
    · exact absurd (h2 (mul_neg_of_pos_of_neg hx hz)) (not_lt.2 (mul_neg_of_pos_of_neg (e.1 hx) hz).le)
    · exact absurd (h1 (mul_pos hx hz)) (not_lt.2 (mul_pos (e.1 hx) hz).le)
  constructor
  · refine key _ _ (hl i) (hl j) (lam l) (hl l) (fun c => ?_) (fun c => ?_)
    · exact djl.2.1 (neg_of_mul_neg_right (by nlinarith [mul_pos pi (dil.1.2 c)]) pj.le)
    · exact djl.1.1 (pos_of_mul_pos_right (by nlinarith [mul_neg_of_pos_of_neg pi (dil.2.2 c)]) pj.le)
  · have c' : ∀ c : Fin 7, lam c * lam i = lam i * lam c := fun c => mul_comm _ _
    refine key _ _ (hl j) (hl l) (lam i) (hl i) (fun c => ?_) (fun c => ?_)
    · rw [c'] at c ⊢
      exact dil.2.1 (neg_of_mul_neg_right (by nlinarith [mul_pos pj (dij.1.2 c)]) pl.le)
    · rw [c'] at c ⊢
      exact dil.1.1 (pos_of_mul_pos_right (by nlinarith [mul_neg_of_pos_of_neg pj (dij.2.2 c)]) pl.le)

theorem posOn_of_alternating (h5 : Five P) {lam mu : Fin 7 → ℝ} (hlam : lam ᵥ* Matrix.of P = 0)
    (hmu : mu ᵥ* Matrix.of P = 0) (hl : ∀ a, lam a ≠ 0) (hs : ∀ i j : Fin 7, i < j → mu i / lam i < mu j / lam j)
    {i j l : Fin 7} (hij : i < j) (hjl : j < l) (a1 : decide (0 < lam i) ≠ decide (0 < lam j))
    (a2 : decide (0 < lam j) ≠ decide (0 < lam l)) : ∃ h, PosOn P {i, j, l} h := by
  have hil := hij.trans hjl
  have opp : ∀ x y : Fin 7, decide (0 < lam x) ≠ decide (0 < lam y) → lam x * lam y < 0 := by
    intro x y h
    rw [Ne, decide_eq_decide] at h
    rcases lt_or_gt_of_ne (hl x) with hx | hx <;> rcases lt_or_gt_of_ne (hl y) with hy | hy
    · exact absurd (iff_of_false hx.not_gt hy.not_gt) h
    · exact mul_neg_of_neg_of_pos hx hy
    · exact mul_neg_of_pos_of_neg hx hy
    · exact absurd (iff_of_true hx hy) h
  have nij := opp i j a1
  have njl := opp j l a2
  have pil : 0 < lam i * lam l := by
    have : 0 < lam j * lam j * (lam i * lam l) := by nlinarith [mul_pos_of_neg_of_neg nij njl]
    exact pos_of_mul_pos_right this (mul_self_nonneg _)
  have dij := (det_pos_iff hl (hs i j hij)).2.2 nij
  have dil := (det_pos_iff hl (hs i l hil)).1.2 pil
  have djl := (det_pos_iff hl (hs j l hjl)).2.2 njl
  set d : Fin 7 → ℝ := fun a => if a = i then -(lam j * mu l - lam l * mu j)
    else if a = j then lam i * mu l - lam l * mu i else if a = l then -(lam i * mu j - lam j * mu i) else 0 with hd
  have di : d i = -(lam j * mu l - lam l * mu j) := by simp [hd]
  have dj : d j = lam i * mu l - lam l * mu i := by simp [hd, hij.ne']
  have dl : d l = -(lam i * mu j - lam j * mu i) := by simp [hd, hil.ne', hjl.ne']
  have d0 : ∀ a ∉ ({i, j, l} : Finset (Fin 7)), d a = 0 := fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [hd, ha.1, ha.2.1, ha.2.2]
  set S : Finset (Fin 7) := {i, j}ᶜ with hS
  have hS5 : S.card = 5 := by rw [hS, Finset.card_compl, Finset.card_pair hij.ne]; rfl
  obtain ⟨h, hh⟩ := interpolate h5 S hS5 d
  have hoff : ∀ a, a ≠ i → a ≠ j → P a ⬝ᵥ h - d a = 0 := fun a ha hb => by
    rw [hh a (by simp [hS, ha, hb]), sub_self]
  have key : ∀ w : Fin 7 → ℝ, w ᵥ* Matrix.of P = 0 → w i * d i + w j * d j + w l * d l = 0 →
      w i * (P i ⬝ᵥ h - d i) + w j * (P j ⬝ᵥ h - d j) = 0 := by
    intro w hw h0
    have e1 : ∑ a, w a * (P a ⬝ᵥ h - d a) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [sum_dep hw, sum_triple hij hjl _ _ d0, h0, sub_zero]
    rw [Fintype.sum_eq_add i j hij.ne fun a ha => by rw [hoff a ha.1 ha.2, mul_zero]] at e1
    exact e1
  have k1 := key lam hlam (by rw [di, dj, dl]; ring)
  have k2 := key mu hmu (by rw [di, dj, dl]; ring)
  have zi : P i ⬝ᵥ h - d i = 0 := by
    have : (P i ⬝ᵥ h - d i) * (lam i * mu j - lam j * mu i) = 0 := by
      linear_combination mu j * k1 - lam j * k2
    exact (mul_eq_zero.1 this).resolve_right dij.ne
  have zj : P j ⬝ᵥ h - d j = 0 := by
    have : (P j ⬝ᵥ h - d j) * (lam i * mu j - lam j * mu i) = 0 := by
      linear_combination lam i * k2 - mu i * k1
    exact (mul_eq_zero.1 this).resolve_right dij.ne
  have all : ∀ a, P a ⬝ᵥ h = d a := by
    intro a
    refine sub_eq_zero.1 ?_
    by_cases ha : a = i
    · rw [ha]; exact zi
    by_cases hb : a = j
    · rw [hb]; exact zj
    exact hoff a ha hb
  refine ⟨h, fun a ha => by rw [all, d0 a ha], fun a ha => ?_⟩
  rw [all]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · rw [di]; linarith
  · rw [dj]; exact dil
  · rw [dl]; linarith

theorem identity_contra (h5 : Five P) {T1 T2 T3 T4 : Finset (Fin 7)} {h1 h2 h3 h4 : Fin 5 → ℝ}
    (p1 : PosOn P T1 h1) (p2 : PosOn P T2 h2) (p3 : PosOn P T3 h3) (p4 : PosOn P T4 h4) {a c d : Fin 7}
    (a1 : a ∈ T1) (a2 : a ∉ T2) (a3 : a ∈ T3) (a4 : a ∉ T4) (c1 : c ∉ T1) (c2 : c ∈ T2) (c3 : c ∈ T3) (c4 : c ∉ T4)
    (d1 : d ∈ T1) (d2 : d ∉ T2) (d3 : d ∉ T3) (d4 : d ∈ T4) (hU : (T1 ∪ T2 ∪ T3 ∪ T4).card ≤ 5) :
    ∃ α β δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < δ ∧ α * h1 4 + β * h2 4 = h3 4 + δ * h4 4 := by
  set α := P a ⬝ᵥ h3 / (P a ⬝ᵥ h1) with hα
  set β := P c ⬝ᵥ h3 / (P c ⬝ᵥ h2) with hβ
  set δ := α * (P d ⬝ᵥ h1) / (P d ⬝ᵥ h4) with hδ
  have αp : 0 < α := div_pos (p3.2 a a3) (p1.2 a a1)
  have βp : 0 < β := div_pos (p3.2 c c3) (p2.2 c c2)
  have δp : 0 < δ := div_pos (mul_pos αp (p1.2 d d1)) (p4.2 d d4)
  refine ⟨α, β, δ, αp, βp, δp, ?_⟩
  set w := α • h1 + β • h2 - h3 - δ • h4 with hw
  have val : ∀ b, P b ⬝ᵥ w = α * (P b ⬝ᵥ h1) + β * (P b ⬝ᵥ h2) - P b ⬝ᵥ h3 - δ * (P b ⬝ᵥ h4) := fun b => by
    simp only [hw, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have w0 : w = 0 := by
    set U := T1 ∪ T2 ∪ T3 ∪ T4 with hUd
    have m : ∀ b, b ∉ U → b ∉ T1 ∧ b ∉ T2 ∧ b ∉ T3 ∧ b ∉ T4 := fun b hb => by
      simpa [hUd, and_assoc] using hb
    have hac : a ≠ c := fun e => a2 (e ▸ c2)
    have had : a ≠ d := fun e => a4 (e ▸ d4)
    have hcd : c ≠ d := fun e => c1 (e ▸ d1)
    refine eq_zero_of_five h5 w ({a, c, d} ∪ Uᶜ) ?_ fun b hb => ?_
    · have hdisj : Disjoint ({a, c, d} : Finset (Fin 7)) Uᶜ := by
        rw [Finset.disjoint_left]
        intro b hb
        rw [Finset.mem_compl, not_not]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl <;> simp [hUd, a1, c2, d1]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_compl, Fintype.card_fin,
        Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_pair hcd]
      omega
    rw [val]
    rcases Finset.mem_union.1 hb with hb | hb
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · rw [p2.1 b a2, p4.1 b a4, hα, div_mul_cancel₀ _ (p1.2 b a1).ne']; ring
      · rw [p1.1 b c1, p4.1 b c4, hβ, div_mul_cancel₀ _ (p2.2 b c2).ne']; ring
      · rw [p2.1 b d2, p3.1 b d3, hδ, div_mul_cancel₀ _ (p4.2 b d4).ne']; ring
    · obtain ⟨e1, e2, e3, e4⟩ := m b (Finset.mem_compl.1 hb)
      rw [p1.1 b e1, p2.1 b e2, p3.1 b e3, p4.1 b e4]; ring
  have := congrFun w0 4
  simp only [hw, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  linarith

/-- The case of generic points, with the labels in the order of the slopes. -/
theorem sorted_fold (h0 : ∀ a, P a 0 = 1) (h5 : Five P) (h4 : Four P) (hv : Vertices P) {lam mu : Fin 7 → ℝ}
    (hlam : lam ᵥ* Matrix.of P = 0) (hmu : mu ᵥ* Matrix.of P = 0) (hl : ∀ a, lam a ≠ 0)
    (hs : ∀ i j : Fin 7, i < j → mu i / lam i < mu j / lam j) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ g g', Supp P σ g ∧ Supp P σ g' ∧ ∀ a, P a ⬝ᵥ g = 0 ∨ P a ⬝ᵥ g' = 0 := by
  by_contra hno
  set e := Nat.ofBits fun a : Fin 7 => decide (0 < lam a) with he
  have eb : ∀ a : Fin 7, e.testBit a = decide (0 < lam a) := fun a => by
    rw [he, Nat.testBit_ofBits_lt _ _ a.isLt]
  have elt : e < 128 := Nat.ofBits_lt_two_pow _
  have tri : ∀ m ∈ triples e, (bitsOf m).card = 3 ∧ ∃ h, PosOn P (bitsOf m) h := by
    intro m hm
    obtain ⟨i, j, l, hij, hjl, rfl, a1, a2⟩ := (mem_triples_iff e m).1 hm
    rw [(bitList_triple i j l hij hjl).2.2]
    rw [eb, eb] at a1 a2
    exact ⟨by rw [Finset.card_insert_of_notMem (by simp [hij.ne, (hij.trans hjl).ne]),
      Finset.card_pair hjl.ne], posOn_of_alternating h5 hlam hmu hl hs hij hjl a1 a2⟩
  let c : ℕ → Bool := fun m => @decide (∃ h, PosOn P (bitsOf m) h ∧ 0 < h 4) (Classical.propDecidable _)
  have ctrue : ∀ m ∈ triples e, c m = true → ∀ h, PosOn P (bitsOf m) h → 0 < h 4 := by
    intro m hm hc h hh
    obtain ⟨g, hg, g4⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hc
    exact posOn_color h5 (tri m hm).1 hg hh g4
  have cfalse : ∀ m ∈ triples e, c m = false → ∀ h, PosOn P (bitsOf m) h → h 4 < 0 := by
    intro m hm hc h hh
    refine lt_of_le_of_ne (not_lt.1 fun g4 => ?_) (posOn_last_ne h4 (tri m hm).1 hh)
    exact (@of_decide_eq_false _ (Classical.propDecidable _) hc) ⟨h, hh, g4⟩
  have disj : ∀ s t, s ∈ triples e → t ∈ triples e → s &&& t = 0 → c s ≠ c t := by
    intro s t hs' ht hst hc
    obtain ⟨cs, h, hh⟩ := tri s hs'
    obtain ⟨ct, g, hg⟩ := tri t ht
    obtain ⟨σ, hσ, p, q⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ / h 4 ∧ 0 < σ / g 4 := by
      cases hcs : c s with
      | true =>
        exact ⟨1, Or.inl rfl, div_pos one_pos (ctrue s hs' hcs h hh),
          div_pos one_pos (ctrue t ht (hc ▸ hcs) g hg)⟩
      | false =>
        exact ⟨-1, Or.inr rfl, div_pos_of_neg_of_neg (by norm_num) (cfalse s hs' hcs h hh),
          div_pos_of_neg_of_neg (by norm_num) (cfalse t ht (hc ▸ hcs) g hg)⟩
    have S1 := supp_of_posOn h4 cs hh σ p
    have S2 := supp_of_posOn h4 ct hg σ q
    refine hno ⟨σ, hσ, _, _, S1.1, S2.1, fun a => ?_⟩
    rw [← mem_zeros, ← mem_zeros, S1.2, S2.2, Finset.mem_compl, Finset.mem_compl, ← not_and_or]
    rintro ⟨ha, hb⟩
    rw [mem_bitsOf] at ha hb
    have : (s &&& t).testBit a = true := by rw [Nat.testBit_and, ha, hb]; rfl
    rw [hst, Nat.zero_testBit] at this
    exact Bool.false_ne_true this
  obtain ⟨R, B, -, -, hall, hR, hB, himp⟩ := search_sound c (fun m => m ∈ triples e) disj (triples e) [] []
    (fun _ h => h) (by simp) (by simp) (List.all_eq_true.1 search_all e (List.mem_range.2 elt))
  have miss : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ a : Fin 7, ∃ m ∈ triples e, m.testBit a = false ∧
      ∃ h, PosOn P (bitsOf m) h ∧ 0 < σ * h 4 := by
    intro σ hσ a
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨h, ⟨h4σ, hn, hz⟩, ha⟩ := exists_support h0 h5 h4 hv σ hσ0 a
    have h3 : (zeros P h)ᶜ.card = 3 := by rw [Finset.card_compl, hz]; rfl
    obtain ⟨i, j, l, hij, hjl, hT⟩ : ∃ i j l : Fin 7, i < j ∧ j < l ∧ (zeros P h)ᶜ = {i, j, l} := by
      have key : ∀ T : Finset (Fin 7), T.card = 3 → ∃ i j l : Fin 7, i < j ∧ j < l ∧ T = {i, j, l} := by
        decide +kernel
      exact key _ h3
    have hp : PosOn P {i, j, l} h := by
      rw [← hT]
      exact ⟨fun b hb => (mem_zeros P h b).1 (by simpa using hb), fun b hb =>
        lt_of_le_of_ne (hn b) fun e0 => Finset.mem_compl.1 hb ((mem_zeros P h b).2 e0.symm)⟩
    have alt := alternating_of_posOn hlam hmu hl hs hij hjl hp
    have bt := bitList_triple i j l hij hjl
    refine ⟨_, (mem_triples_iff e _).2 ⟨i, j, l, hij, hjl, rfl, by rw [eb, eb]; exact alt.1,
      by rw [eb, eb]; exact alt.2⟩, ?_, h, by rw [bt.2.2]; exact hp, ?_⟩
    · have : a ∉ (zeros P h)ᶜ := by simpa [mem_zeros] using ha
      rw [hT, ← bt.2.2, mem_bitsOf] at this
      exact Bool.eq_false_iff.2 this
    · rw [h4σ]; rcases hσ with rfl | rfl <;> norm_num
  have noId : ∀ R B : List ℕ, (∀ s ∈ R, s ∈ triples e) → (∀ s ∈ B, s ∈ triples e) → ∀ σ : ℝ,
      (∀ s ∈ R, ∀ h, PosOn P (bitsOf s) h → 0 < σ * h 4) → (∀ s ∈ B, ∀ h, PosOn P (bitsOf s) h → σ * h 4 < 0) →
      hasIdentity R B = true → False := by
    intro R B mR mB σ sR sB h
    simp only [hasIdentity, List.any_eq_true] at h
    obtain ⟨t1, m1, t2, m2, t3, m3, t4, m4, hid⟩ := h
    simp only [identity, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hid
    obtain ⟨⟨⟨ha, hc⟩, hd⟩, hlen⟩ := hid
    have get : ∀ x y z w : ℕ, x < 128 → x &&& y &&& (127 ^^^ (z ||| w)) ≠ 0 → ∃ a : Fin 7,
        a ∈ bitsOf x ∧ a ∈ bitsOf y ∧ a ∉ bitsOf z ∧ a ∉ bitsOf w := by
      intro x y z w x128 hne
      obtain ⟨n, hn⟩ := Nat.exists_testBit_of_ne_zero hne
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Bool.and_eq_true] at hn
      obtain ⟨⟨hx, hy⟩, hz⟩ := hn
      have n7 : n < 7 := by
        by_contra c7
        have : x.testBit n = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le x128 (Nat.pow_le_pow_right two_pos (by omega : 7 ≤ n)))
        rw [this] at hx
        exact Bool.false_ne_true hx
      have h127 : Nat.testBit 127 n = true := by
        rw [show (127 : ℕ) = 2 ^ 7 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
        simpa using n7
      rw [h127, Bool.true_xor, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
      exact ⟨⟨n, n7⟩, by simpa [mem_bitsOf] using hx, by simpa [mem_bitsOf] using hy,
        by simpa [mem_bitsOf] using hz.1, by simpa [mem_bitsOf] using hz.2⟩
    have lt128 : ∀ m ∈ triples e, m < 128 := fun m hm => (mem_triples.1 hm).1
    obtain ⟨a, a1, a3, a2, a4⟩ := get _ _ _ _ (lt128 _ (mR _ m1)) ha
    obtain ⟨c', c2, c3, c1, c4⟩ := get _ _ _ _ (lt128 _ (mR _ m2)) hc
    obtain ⟨d, d1, d4, d2, d3⟩ := get _ _ _ _ (lt128 _ (mR _ m1)) hd
    have hU : (bitsOf t1 ∪ bitsOf t2 ∪ bitsOf t3 ∪ bitsOf t4).card ≤ 5 := by
      have eU : bitsOf t1 ∪ bitsOf t2 ∪ bitsOf t3 ∪ bitsOf t4 = bitsOf (t1 ||| t2 ||| t3 ||| t4) := by
        ext b
        simp [mem_bitsOf, Nat.testBit_or, or_assoc]
      rw [eU, card_bitsOf _ (Nat.or_lt_two_pow (n := 7) (Nat.or_lt_two_pow (Nat.or_lt_two_pow (lt128 _ (mR _ m1))
        (lt128 _ (mR _ m2))) (lt128 _ (mB _ m3))) (lt128 _ (mB _ m4)))]
      exact hlen
    obtain ⟨-, h1, p1⟩ := tri t1 (mR _ m1)
    obtain ⟨-, h2, p2⟩ := tri t2 (mR _ m2)
    obtain ⟨-, h3, p3⟩ := tri t3 (mB _ m3)
    obtain ⟨-, k4, p4⟩ := tri t4 (mB _ m4)
    obtain ⟨α, β, δ, αp, βp, δp, eq⟩ := identity_contra h5 p1 p2 p3 p4 a1 a2 a3 a4 c1 c2 c3 c4 d1 d2 d3 d4 hU
    have x1 := mul_pos αp (sR _ m1 _ p1)
    have x2 := mul_pos βp (sR _ m2 _ p2)
    have x3 := sB _ m3 _ p3
    have x4 := mul_neg_of_pos_of_neg δp (sB _ m4 _ p4)
    have : σ * (α * h1 4 + β * h2 4) = σ * (h3 4 + δ * k4 4) := by rw [eq]
    nlinarith
  have mR : ∀ s ∈ R, s ∈ triples e := fun s hs => (hR s hs).1
  have mB : ∀ s ∈ B, s ∈ triples e := fun s hs => (hB s hs).1
  have sR : ∀ s ∈ R, ∀ h, PosOn P (bitsOf s) h → 0 < h 4 := fun s hs => ctrue s (hR s hs).1 (hR s hs).2
  have sB : ∀ s ∈ B, ∀ h, PosOn P (bitsOf s) h → h 4 < 0 := fun s hs => cfalse s (hB s hs).1 (hB s hs).2
  simp only [impossible, Bool.or_eq_true] at himp
  rcases himp with (h | h) | h
  · rw [List.any_eq_true] at h
    obtain ⟨a, ha, h⟩ := h
    rw [List.mem_range] at ha
    rw [Bool.or_eq_true, List.all_eq_true, List.all_eq_true] at h
    rcases h with h | h
    · obtain ⟨m, hm, hbit, g, hg, pos⟩ := miss 1 (Or.inl rfl) ⟨a, ha⟩
      rw [one_mul] at pos
      rcases hall m hm with hm' | hm'
      · exact Bool.false_ne_true (hbit.symm.trans (h m hm'))
      · exact (sB m hm' g hg).not_gt pos
    · obtain ⟨m, hm, hbit, g, hg, pos⟩ := miss (-1) (Or.inr rfl) ⟨a, ha⟩
      rcases hall m hm with hm' | hm'
      · have := sR m hm' g hg; linarith
      · exact Bool.false_ne_true (hbit.symm.trans (h m hm'))
  · exact noId R B mR mB 1 (fun s hs h hh => by rw [one_mul]; exact sR s hs h hh)
      (fun s hs h hh => by rw [one_mul]; exact sB s hs h hh) h
  · exact noId B R mB mR (-1) (fun s hs h hh => by have := sB s hs h hh; linarith)
      (fun s hs h hh => by have := sR s hs h hh; linarith) h

/-- **The generic case.** -/
theorem generic_fold (h0 : ∀ a, P a 0 = 1) (h5 : Five P) (h4 : Four P) (hv : Vertices P) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ g g', Supp P σ g ∧ Supp P σ g' ∧ ∀ a, P a ⬝ᵥ g = 0 ∨ P a ⬝ᵥ g' = 0 := by
  obtain ⟨lam, mu, hlam, hmu, hl, hdet⟩ := exists_dependencies h5
  set s : Fin 7 → ℝ := fun a => mu a / lam a with hs
  have sinj : Function.Injective s := by
    intro i j h
    by_contra hij
    apply hdet i j hij
    simp only [hs] at h
    rw [div_eq_div_iff (hl i) (hl j)] at h
    linear_combination -h
  set π := Tuple.sort s with hπ
  have mono : StrictMono (s ∘ π) :=
    (Tuple.monotone_sort s).strictMono_of_injective (sinj.comp π.injective)
  have card : ∀ S : Finset (Fin 7), (S.map π.symm.toEmbedding).card = S.card := fun S => Finset.card_map _
  have back : ∀ (S : Finset (Fin 7)) (h : Fin 5 → ℝ), (∀ a ∈ S, P a ⬝ᵥ h = 0) →
      ∀ a ∈ S.map π.symm.toEmbedding, P (π a) ⬝ᵥ h = 0 := by
    intro S h hz a ha
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at ha
    exact hz _ ha
  have dep : ∀ w : Fin 7 → ℝ, w ᵥ* Matrix.of P = 0 → (w ∘ π) ᵥ* Matrix.of (P ∘ π) = 0 := by
    intro w hw
    funext j
    have := congrFun hw j
    exact (Equiv.sum_comp π fun a => w a * P a j).trans this
  obtain ⟨σ, hσ, g, g', ⟨g4, gn, gz⟩, ⟨g4', gn', gz'⟩, cover⟩ := sorted_fold (P := P ∘ π) (fun a => h0 _)
    (fun S hS h hz => h5 (S.map π.toEmbedding) (by rw [Finset.card_map, hS]) h fun a ha => by
      rw [Finset.mem_map_equiv] at ha
      simpa using hz _ ha)
    (fun S hS h h4' hz => h4 (S.map π.toEmbedding) (by rw [Finset.card_map, hS]) h h4' fun a ha => by
      rw [Finset.mem_map_equiv] at ha
      simpa using hz _ ha)
    (fun a => by
      obtain ⟨h, x1, x2, x3⟩ := hv (π a)
      exact ⟨h, x1, x2, fun b hb => x3 _ (fun e => hb (π.injective e))⟩)
    (dep lam hlam) (dep mu hmu) (fun a => hl _) (fun i j hij => mono hij)
  have zc : ∀ h : Fin 5 → ℝ, (zeros P h).card = (zeros (P ∘ π) h).card := fun h => by
    have : zeros (P ∘ π) h = (zeros P h).map π.symm.toEmbedding := by
      ext a
      rw [Finset.mem_map_equiv, Equiv.symm_symm, mem_zeros, mem_zeros]
      rfl
    rw [this, card]
  have all : ∀ (Q : Fin 7 → Prop), (∀ a, Q (π a)) → ∀ a, Q a := fun Q h a => by simpa using h (π.symm a)
  exact ⟨σ, hσ, g, g', ⟨g4, all (fun a => 0 ≤ P a ⬝ᵥ g) gn, (zc g).trans gz⟩,
    ⟨g4', all (fun a => 0 ≤ P a ⬝ᵥ g') gn', (zc g').trans gz'⟩, all (fun a => P a ⬝ᵥ g = 0 ∨ P a ⬝ᵥ g' = 0) cover⟩

end Generic

/-! ### Perturbation and limit -/

/-- A perturbation along the moment curve makes `d + 1` points of `ℝᵈ` affinely independent. -/
theorem eventually_det_ne {d : ℕ} (X : Fin (d + 1) → Fin d → ℝ) (n : Fin (d + 1) → ℝ) (hn : Function.Injective n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (Matrix.of fun i => (Fin.cons 1 fun j => X i j + t * n i ^ (j.val + 1) : Fin (d + 1) → ℝ)).det ≠ 0 := by
  set M : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun t => Matrix.of fun i => (Fin.cons 1 fun j => X i j + t * n i ^ (j.val + 1) : Fin (d + 1) → ℝ) with hM
  set N : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun s => Matrix.of fun i => (Fin.cons 1 fun j => n i ^ (j.val + 1) + s * X i j : Fin (d + 1) → ℝ) with hN
  have N0 : (N 0).det ≠ 0 := by
    have : N 0 = vandermonde n := by
      ext i j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [hN, vandermonde]
      · simp [hN, vandermonde]
    rw [this]
    exact det_vandermonde_ne_zero_iff.2 hn
  have cont : Continuous fun s => (N s).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [hN, of_apply, Fin.cons_zero]; exact continuous_const
    · simp only [hN, of_apply, Fin.cons_succ]; fun_prop
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, (N s).det ≠ 0 ∧ 0 < s := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (N s).det ≠ 0 :=
      (cont.continuousAt.eventually_ne N0).filter_mono nhdsWithin_le_nhds
    exact (h1.and self_mem_nhdsWithin).exists
  have Ms : (M s⁻¹).det ≠ 0 := by
    have : M s⁻¹ = N s * diagonal (Fin.cons 1 fun _ => s⁻¹ : Fin (d + 1) → ℝ) := by
      ext i j
      rw [mul_diagonal]
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [hM, hN]
      · simp only [hM, hN, of_apply, Fin.cons_succ]
        field_simp
        ring
    rw [this, det_mul, det_diagonal, Fin.prod_cons]
    refine mul_ne_zero hs (mul_ne_zero one_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => inv_ne_zero hs0.ne'))
  set A : Matrix (Fin (d + 1)) (Fin (d + 1)) (Polynomial ℝ) := Matrix.of fun i =>
    (Fin.cons 1 fun j => Polynomial.C (X i j) + Polynomial.X * Polynomial.C (n i ^ (j.val + 1)) :
      Fin (d + 1) → Polynomial ℝ) with hA
  have ev : ∀ t, A.det.eval t = (M t).det := by
    intro t
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [hA, hM]
    · simp [hA, hM]
  have p0 : A.det ≠ 0 := fun h => Ms (by rw [← ev, h, Polynomial.eval_zero])
  have fin := (Polynomial.finite_setOfPred_isRoot p0).sdiff (t := {0})
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ ({t | A.det.IsRoot t} \ {0})ᶜ :=
    fin.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht t0
  intro h
  exact ht ⟨show A.det.eval t = 0 by rw [ev]; exact h, ne_of_gt t0⟩

/-- The lifted points, moved along the moment curve. -/
def moved (x : Fin 7 → ℝ³) (k : Fin 7 → ℝ) (t : ℝ) (a : Fin 7) : Fin 5 → ℝ :=
  ![1, x a 0 + t * (a.val + 1 : ℝ), x a 1 + t * (a.val + 1 : ℝ) ^ 2, x a 2 + t * (a.val + 1 : ℝ) ^ 3,
    k a + t * (a.val + 1 : ℝ) ^ 4]

theorem moved_dot (x : Fin 7 → ℝ³) (k : Fin 7 → ℝ) (t : ℝ) (a : Fin 7) (h : Fin 5 → ℝ) :
    moved x k t a ⬝ᵥ h = h 0 + (x a 0 + t * (a.val + 1 : ℝ)) * h 1 + (x a 1 + t * (a.val + 1 : ℝ) ^ 2) * h 2 +
      (x a 2 + t * (a.val + 1 : ℝ) ^ 3) * h 3 + (k a + t * (a.val + 1 : ℝ) ^ 4) * h 4 := by
  simp [moved, dotProduct, Fin.sum_univ_five]

theorem label_injective : Function.Injective fun a : Fin 7 => (a.val + 1 : ℝ) := by
  intro a b h
  exact Fin.ext (by exact_mod_cast add_right_cancel h)

theorem eventually_five (x : Fin 7 → ℝ³) (k : Fin 7 → ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Five (moved x k t) := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ f : Fin 5 → Fin 7, Function.Injective f →
      (Matrix.of fun i => moved x k t (f i)).det ≠ 0 := by
    rw [eventually_all]
    intro f
    by_cases hf : Function.Injective f
    · filter_upwards [eventually_det_ne (d := 4) (fun i => ![x (f i) 0, x (f i) 1, x (f i) 2, k (f i)])
        (fun i => ((f i).val + 1 : ℝ)) (label_injective.comp hf)] with t ht _
      have e : (Matrix.of fun i => moved x k t (f i)) = Matrix.of fun i => (Fin.cons 1 fun j =>
          ![x (f i) 0, x (f i) 1, x (f i) 2, k (f i)] j + t * ((f i).val + 1 : ℝ) ^ (j.val + 1) : Fin 5 → ℝ) := by
        ext i j
        fin_cases j <;> simp [moved] <;> rfl
      rwa [e]
    · exact Eventually.of_forall fun _ h => absurd h hf
  filter_upwards [h1] with t ht S hS h hz
  set f := S.orderEmbOfFin hS with hf
  refine eq_zero_of_mulVec_eq_zero (ht f f.injective) ?_
  funext i
  exact hz _ (S.orderEmbOfFin_mem hS i)

theorem eventually_four (x : Fin 7 → ℝ³) (k : Fin 7 → ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Four (moved x k t) := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ f : Fin 4 → Fin 7, Function.Injective f →
      (Matrix.of fun i => (Fin.cons 1 fun j => x (f i) j + t * ((f i).val + 1 : ℝ) ^ (j.val + 1) :
        Fin 4 → ℝ)).det ≠ 0 := by
    rw [eventually_all]
    intro f
    by_cases hf : Function.Injective f
    · filter_upwards [eventually_det_ne (d := 3) (fun i j => x (f i) j)
        (fun i => ((f i).val + 1 : ℝ)) (label_injective.comp hf)] with t ht _
      exact ht
    · exact Eventually.of_forall fun _ h => absurd h hf
  filter_upwards [h1] with t ht S hS h h4 hz
  set f := S.orderEmbOfFin hS with hf
  have e : (fun j : Fin 4 => h j.castSucc) = 0 := by
    refine eq_zero_of_mulVec_eq_zero (ht f f.injective) ?_
    funext i
    have := hz _ (S.orderEmbOfFin_mem hS i)
    rw [moved_dot, h4] at this
    simp only [mulVec, dotProduct, of_apply, Fin.sum_univ_four, Fin.cons_zero, Pi.zero_apply]
    change 1 * h 0 + (x (f i) 0 + t * ((f i).val + 1 : ℝ) ^ 1) * h 1 +
      (x (f i) 1 + t * ((f i).val + 1 : ℝ) ^ 2) * h 2 + (x (f i) 2 + t * ((f i).val + 1 : ℝ) ^ 3) * h 3 = 0
    rw [← hf] at this
    linear_combination this
  funext j
  fin_cases j
  exacts [congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3, h4]

theorem eventually_vertices (x : Fin 7 → ℝ³) (k : Fin 7 → ℝ) (hv : ∀ i, x i ∉ convexHull ℝ (x '' {i}ᶜ)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Vertices (moved x k t) := by
  refine eventually_all.2 fun a => ?_
  obtain ⟨f, c, hfa, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (x '' {a}ᶜ))
    ((Set.toFinite _).isClosed_convexHull ℝ) (hv a)
  set w : Fin 3 → ℝ := fun j => f (EuclideanSpace.single j 1) with hw
  have fw : ∀ y : ℝ³, f y = y 0 * w 0 + y 1 * w 1 + y 2 * w 2 := by
    intro y
    have e : y = y 0 • EuclideanSpace.single 0 (1 : ℝ) + y 1 • EuclideanSpace.single 1 (1 : ℝ) +
        y 2 • EuclideanSpace.single 2 (1 : ℝ) := by
      ext j; fin_cases j <;> simp
    conv_lhs => rw [e]
    simp only [map_add, map_smul, smul_eq_mul, hw]
  set u : ℝ → Fin 5 → ℝ := fun t => ![-((x a 0 + t * (a.val + 1 : ℝ)) * w 0 +
    (x a 1 + t * (a.val + 1 : ℝ) ^ 2) * w 1 + (x a 2 + t * (a.val + 1 : ℝ) ^ 3) * w 2), w 0, w 1, w 2, 0] with hu
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b ≠ a, 0 < moved x k t b ⬝ᵥ u t := by
    refine eventually_all.2 fun b => ?_
    by_cases hb : b = a
    · exact Eventually.of_forall fun _ h => absurd hb h
    have c0 : Continuous fun t => moved x k t b ⬝ᵥ u t := by
      simp only [moved_dot, hu, Matrix.cons_val]
      fun_prop
    have h0 : 0 < moved x k 0 b ⬝ᵥ u 0 := by
      have h1 := hf (x b) (subset_convexHull ℝ _ ⟨b, hb, rfl⟩)
      have h2 := hfa.trans h1
      rw [fw, fw] at h2
      simp only [moved_dot, hu, Matrix.cons_val]
      linarith
    filter_upwards [(c0.continuousAt.eventually_const_lt h0).filter_mono nhdsWithin_le_nhds] with t ht _
    exact ht
  filter_upwards [pos] with t ht
  refine ⟨u t, rfl, ?_, ht⟩
  simp only [moved_dot, hu, Matrix.cons_val]
  ring

/-- **The limit of supports.** A limit function with last coefficient zero would be a supporting plane through four vertices. -/
theorem limit_support (x : Fin 7 → ℝ³) (k : Fin 7 → ℝ)
    (hsimp : ∀ h : Fin 5 → ℝ, h 4 = 0 → h ≠ 0 → (∀ b, 0 ≤ moved x k 0 b ⬝ᵥ h) → (zeros (moved x k 0) h).card ≤ 3)
    (U : Ultrafilter ℝ) (hU : (U : Filter ℝ) ≤ 𝓝 0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (I : Finset (Fin 7))
    (hI : I.card = 4) (g : ℝ → Fin 5 → ℝ) (hg : ∀ᶠ t in (U : Filter ℝ), g t 4 = σ ∧
      (∀ b, 0 ≤ moved x k t b ⬝ᵥ g t) ∧ ∀ b ∈ I, moved x k t b ⬝ᵥ g t = 0) :
    ∃ g0 : Fin 5 → ℝ, g0 4 = σ ∧ (∀ b, 0 ≤ moved x k 0 b ⬝ᵥ g0) ∧ ∀ b ∈ I, moved x k 0 b ⬝ᵥ g0 = 0 := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set v : ℝ → Fin 5 → ℝ := fun t => ‖g t‖⁻¹ • g t with hv
  have sph : ∀ᶠ t in (U : Filter ℝ), v t ∈ Metric.sphere (0 : Fin 5 → ℝ) 1 := by
    filter_upwards [hg] with t ht
    have : g t ≠ 0 := by
      intro e
      have := ht.1
      rw [e, Pi.zero_apply] at this
      rw [← this, mul_zero] at hσσ
      exact zero_ne_one hσσ
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (𝕜 := ℝ) this
  obtain ⟨v0, hv0, lim⟩ := (isCompact_sphere (0 : Fin 5 → ℝ) 1).ultrafilter_le_nhds (U.map v)
    (le_principal_iff.2 sph)
  have lim' : Tendsto v (U : Filter ℝ) (𝓝 v0) := lim
  have lj : ∀ j, Tendsto (fun t => v t j) (U : Filter ℝ) (𝓝 (v0 j)) := tendsto_pi_nhds.1 lim'
  have lval : ∀ b, Tendsto (fun t => moved x k t b ⬝ᵥ v t) (U : Filter ℝ) (𝓝 (moved x k 0 b ⬝ᵥ v0)) := by
    intro b
    refine tendsto_finsetSum _ fun j _ => Tendsto.mul ?_ (lj j)
    have c0 : Continuous fun t => moved x k t b j := by
      fin_cases j <;> simp only [moved, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
    exact c0.continuousAt.tendsto.mono_left hU
  have val : ∀ t b, moved x k t b ⬝ᵥ v t = ‖g t‖⁻¹ * (moved x k t b ⬝ᵥ g t) := fun t b => by
    rw [hv, dotProduct_smul, smul_eq_mul]
  have nn : ∀ b, 0 ≤ moved x k 0 b ⬝ᵥ v0 := fun b => by
    refine ge_of_tendsto (lval b) ?_
    filter_upwards [hg] with t ht
    rw [val]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (ht.2.1 b)
  have zI : ∀ b ∈ I, moved x k 0 b ⬝ᵥ v0 = 0 := fun b hb => by
    refine tendsto_nhds_unique (lval b) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hg] with t ht
    rw [val, ht.2.2 b hb, mul_zero]
  have last : 0 ≤ σ * v0 4 := by
    refine ge_of_tendsto ((lj 4).const_mul σ) ?_
    filter_upwards [hg] with t ht
    change 0 ≤ σ * (‖g t‖⁻¹ * g t 4)
    rw [ht.1, mul_left_comm, hσσ, mul_one]
    exact inv_nonneg.2 (norm_nonneg _)
  have ne : v0 4 ≠ 0 := by
    intro e
    have v00 : v0 ≠ 0 := by
      intro e0
      rw [e0] at hv0
      simp at hv0
    have h1 := hsimp v0 e v00 nn
    have h2 := Finset.card_le_card (show I ⊆ zeros (moved x k 0) v0 from fun b hb => (mem_zeros _ _ _).2 (zI b hb))
    omega
  have sp : 0 < σ / v0 4 := by
    have : 0 < σ * v0 4 := lt_of_le_of_ne last (mul_ne_zero (by rintro rfl; simp at hσσ) ne).symm
    rw [show σ / v0 4 = σ * v0 4 / (v0 4 * v0 4) by field_simp]
    exact div_pos this (mul_self_pos.2 ne)
  have val0 : ∀ b, moved x k 0 b ⬝ᵥ ((σ / v0 4) • v0) = σ / v0 4 * (moved x k 0 b ⬝ᵥ v0) := fun b => by
    rw [dotProduct_smul, smul_eq_mul]
  refine ⟨(σ / v0 4) • v0, ?_, fun b => ?_, fun b hb => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ ne]
  · rw [val0]; exact mul_nonneg sp.le (nn b)
  · rw [val0, zI b hb, mul_zero]

theorem exists_eventually_eq {α β : Type*} [Finite β] (U : Ultrafilter α) (f : α → β) :
    ∃ y, ∀ᶠ t in (U : Filter α), f t = y := by
  obtain ⟨y, hy⟩ := (U.map f).eq_pure_of_finite
  refine ⟨y, ?_⟩
  have : {y} ∈ U.map f := by rw [hy]; exact rfl
  exact this

end FoldSeven

open FoldSeven

theorem sevenHeightsAreOneFold : SevenHeightsAreOneFold := by
  intro x hv hsimp k
  have mv : ∀ b (h : Fin 5 → ℝ), moved x k 0 b ⬝ᵥ h = h 0 + ⟪(!₂[h 1, h 2, h 3] : ℝ³), x b⟫ + k b * h 4 := by
    intro b h
    rw [moved_dot, FourDim.inner_three]
    simp
    ring
  have hsimp' : ∀ h : Fin 5 → ℝ, h 4 = 0 → h ≠ 0 → (∀ b, 0 ≤ moved x k 0 b ⬝ᵥ h) →
      (zeros (moved x k 0) h).card ≤ 3 := by
    intro h h4 hne nn
    set w : ℝ³ := !₂[h 1, h 2, h 3] with hw
    by_cases hw0 : w = 0
    · have : zeros (moved x k 0) h = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        rw [mem_zeros, mv, ← hw, hw0, h4, inner_zero_left, mul_zero, add_zero, add_zero] at hb
        apply hne
        have e1 : h 1 = 0 := by simpa [hw] using congrArg (fun v : ℝ³ => v 0) hw0
        have e2 : h 2 = 0 := by simpa [hw] using congrArg (fun v : ℝ³ => v 1) hw0
        have e3 : h 3 = 0 := by simpa [hw] using congrArg (fun v : ℝ³ => v 2) hw0
        funext j
        fin_cases j
        exacts [hb, e1, e2, e3, h4]
      rw [this]
      simp
    have := hsimp (-w) (h 0) (neg_ne_zero.2 hw0) fun i => by
      have := nn i
      rw [mv, ← hw, h4, mul_zero, add_zero] at this
      rw [inner_neg_left]; linarith
    have e : {i | ⟪-w, x i⟫ = h 0} = ↑(zeros (moved x k 0) h) := by
      ext i
      rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_zeros, mv, ← hw, h4, mul_zero, add_zero, inner_neg_left]
      constructor <;> intro h <;> linarith
    rwa [e, Set.ncard_coe_finset] at this
  set U := Ultrafilter.of (𝓝[>] (0 : ℝ)) with hU
  have hUle : (U : Filter ℝ) ≤ 𝓝[>] (0 : ℝ) := Ultrafilter.of_le _
  have good : ∀ᶠ t in (U : Filter ℝ), ∃ q : ℝ × (Fin 5 → ℝ) × (Fin 5 → ℝ), (q.1 = 1 ∨ q.1 = -1) ∧
      Supp (moved x k t) q.1 q.2.1 ∧ Supp (moved x k t) q.1 q.2.2 ∧
      ∀ a, moved x k t a ⬝ᵥ q.2.1 = 0 ∨ moved x k t a ⬝ᵥ q.2.2 = 0 := by
    refine Eventually.filter_mono hUle ?_
    filter_upwards [eventually_five x k, eventually_four x k, eventually_vertices x k hv] with t h5 h4 hvt
    obtain ⟨σ, hσ, g, g', h⟩ := generic_fold (P := moved x k t) (fun _ => rfl) h5 h4 hvt
    exact ⟨(σ, g, g'), hσ, h⟩
  obtain ⟨q, hq⟩ := good.choice
  obtain ⟨⟨s, I, J⟩, hd⟩ := exists_eventually_eq U fun t =>
    ((decide ((q t).1 = 1), zeros (moved x k t) (q t).2.1, zeros (moved x k t) (q t).2.2) :
      Bool × Finset (Fin 7) × Finset (Fin 7))
  set σ : ℝ := if s then 1 else -1 with hσd
  have hσ : σ = 1 ∨ σ = -1 := by rw [hσd]; split <;> simp
  have all : ∀ᶠ t in (U : Filter ℝ), ((q t).2.1 4 = σ ∧ (∀ b, 0 ≤ moved x k t b ⬝ᵥ (q t).2.1) ∧
      (∀ b ∈ I, moved x k t b ⬝ᵥ (q t).2.1 = 0)) ∧ ((q t).2.2 4 = σ ∧ (∀ b, 0 ≤ moved x k t b ⬝ᵥ (q t).2.2) ∧
      (∀ b ∈ J, moved x k t b ⬝ᵥ (q t).2.2 = 0)) ∧ I.card = 4 ∧ J.card = 4 ∧ I ∪ J = Finset.univ := by
    filter_upwards [hq, hd] with t ⟨h1, ⟨a4, an, az⟩, ⟨b4, bn, bz⟩, cov⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨es, eI, eJ⟩ := e
    have e1 : (q t).1 = σ := by
      rw [hσd, ← es]
      rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
    subst eI eJ
    refine ⟨⟨a4.trans e1, an, fun b hb => (mem_zeros _ _ _).1 hb⟩, ⟨b4.trans e1, bn, fun b hb => (mem_zeros _ _ _).1 hb⟩,
      az, bz, ?_⟩
    rw [Finset.eq_univ_iff_forall]
    intro a
    rw [Finset.mem_union, mem_zeros, mem_zeros]
    exact cov a
  have hU0 : (U : Filter ℝ) ≤ 𝓝 0 := hUle.trans nhdsWithin_le_nhds
  obtain ⟨-, -, hIc, hJc, hIJ⟩ := all.exists.choose_spec
  obtain ⟨g, g4, gn, gz⟩ := limit_support x k hsimp' U hU0 σ hσ I hIc (fun t => (q t).2.1) (all.mono fun _ h => h.1)
  obtain ⟨g', g4', gn', gz'⟩ := limit_support x k hsimp' U hU0 σ hσ J hJc (fun t => (q t).2.2)
    (all.mono fun _ h => h.2.1)
  let L : (Fin 5 → ℝ) → (ℝ³ →ᵃ[ℝ] ℝ) := fun g =>
    (-(innerₛₗ ℝ (!₂[g 1, g 2, g 3] : ℝ³))).toAffineMap + AffineMap.const ℝ ℝ³ (-(g 0))
  have Lv : ∀ (g : Fin 5 → ℝ), g 4 = σ → ∀ b, σ * k b - L g (x b) = moved x k 0 b ⬝ᵥ g := by
    intro g g4 b
    have : L g (x b) = -⟪(!₂[g 1, g 2, g 3] : ℝ³), x b⟫ + -(g 0) := rfl
    rw [this, mv, g4]
    ring
  have le : ∀ b, L g (x b) ≤ σ * k b := fun b => by linarith [Lv g g4 b, gn b]
  have le' : ∀ b, L g' (x b) ≤ σ * k b := fun b => by linarith [Lv g' g4' b, gn' b]
  have eqI : ∀ b ∈ I, σ * k b = L g (x b) := fun b hb => by linarith [Lv g g4 b, gz b hb]
  have eqJ : ∀ b ∈ J, σ * k b = L g' (x b) := fun b hb => by linarith [Lv g' g4' b, gz' b hb]
  have inter : (I ∩ J).card = 1 := by
    have := Finset.card_union_add_card_inter I J
    rw [hIJ, hIc, hJc, Finset.card_univ, Fintype.card_fin] at this
    omega
  refine ⟨σ, L g, L g', I, J, hσ, hIc, hJc, hIJ, inter, fun b => ?_, eqI, eqJ⟩
  have : b ∈ I ∪ J := hIJ ▸ Finset.mem_univ b
  rcases Finset.mem_union.1 this with hb | hb
  · rw [max_eq_left (eqI b hb ▸ le' b)]; exact eqI b hb
  · rw [max_eq_right (eqJ b hb ▸ le b)]; exact eqJ b hb

/-! ### Eight vertices -/

namespace FoldSeven

theorem not_mem_hull_of_lt {n : ℕ} (x : Fin n → ℝ³) (i : Fin n) (w : ℝ³) (h : ∀ j ≠ i, ⟪w, x j⟫ < ⟪w, x i⟫) :
    x i ∉ convexHull ℝ (x '' {i}ᶜ) := by
  intro hm
  have : convexHull ℝ (x '' {i}ᶜ) ⊆ {y | (innerₛₗ ℝ w) y < ⟪w, x i⟫} :=
    convexHull_min (by rintro _ ⟨j, hj, rfl⟩; exact h j hj) (convex_halfSpace_lt (innerₛₗ ℝ w).isLinear _)
  exact lt_irrefl ⟪w, x i⟫ (this hm)

/-- Four pairs of opposite points. -/
noncomputable def eight : Fin 8 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0], !₂[0, 0, 1], !₂[0, 0, -1],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, -1 / 2]]

def eightHeights : Fin 8 → ℝ := ![0, 0, 0, 0, 0, 0, 1, -1]

theorem eight_vertex (i : Fin 8) : eight i ∉ convexHull ℝ (eight '' {i}ᶜ) := by
  refine not_mem_hull_of_lt _ _ (![!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0], !₂[0, 0, 1], !₂[0, 0, -1],
    !₂[1, 1, 1], !₂[-1, -1, -1]] i) fun j hj => ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | (rw [FourDim.inner_three, FourDim.inner_three]; norm_num [eight])

theorem eight_simplicial (w : ℝ³) (c : ℝ) (hw : w ≠ 0) (h : ∀ i, ⟪w, eight i⟫ ≤ c) :
    {i | ⟪w, eight i⟫ = c}.ncard ≤ 3 := by
  have v : ∀ i, ⟪w, eight i⟫ = ![w 0, -w 0, w 1, -w 1, w 2, -w 2, (w 0 + w 1 + w 2) / 2,
      -(w 0 + w 1 + w 2) / 2] i := by
    intro i
    fin_cases i <;> simp [eight, FourDim.inner_three] <;> ring
  have b0 : w 0 ≤ c := by simpa [v] using h 0
  have b1 : -w 0 ≤ c := by simpa [v] using h 1
  have b2 : w 1 ≤ c := by simpa [v] using h 2
  have b3 : -w 1 ≤ c := by simpa [v] using h 3
  have b4 : w 2 ≤ c := by simpa [v] using h 4
  have b5 : -w 2 ≤ c := by simpa [v] using h 5
  have cpos : 0 < c := by
    by_contra hc
    push Not at hc
    apply hw
    ext j
    fin_cases j
    · change w 0 = 0; linarith
    · change w 1 = 0; linarith
    · change w 2 = 0; linarith
  by_contra hcard
  push Not at hcard
  set S : Finset (Fin 8) := Finset.univ.filter fun i => ⟪w, eight i⟫ = c with hS
  have eS : {i | ⟪w, eight i⟫ = c} = ↑S := by ext; simp [hS]
  rw [eS, Set.ncard_coe_finset] at hcard
  have opp : ∀ i ∈ S, ∀ j ∈ S, i.val / 2 = j.val / 2 → i = j := by
    intro i hi j hj hij
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, v] at hi hj
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide) |
      (simp at hi hj; exfalso; linarith)
  have img : S.image (fun i : Fin 8 => i.val / 2) = Finset.range 4 := by
    refine Finset.eq_of_subset_of_card_le (fun n hn => ?_) ?_
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hn
      rw [Finset.mem_range]; omega
    · rw [Finset.card_image_of_injOn fun i hi j hj => opp i hi j hj, Finset.card_range]
      omega
  have get : ∀ n < 4, ∃ i ∈ S, i.val / 2 = n := fun n hn => by
    have : n ∈ S.image (fun i : Fin 8 => i.val / 2) := by rw [img, Finset.mem_range]; exact hn
    exact Finset.mem_image.1 this
  have pair : ∀ n (i j : Fin 8), (∀ a : Fin 8, a.val / 2 = n → a = i ∨ a = j) → n < 4 →
      ⟪w, eight i⟫ = c ∨ ⟪w, eight j⟫ = c := by
    intro n i j hij hn
    obtain ⟨a, ha, e⟩ := get n hn
    have := (Finset.mem_filter.1 ha).2
    rcases hij a e with rfl | rfl
    · exact Or.inl this
    · exact Or.inr this
  have p0 := pair 0 0 1 (by decide) (by omega)
  have p1 := pair 1 2 3 (by decide) (by omega)
  have p2 := pair 2 4 5 (by decide) (by omega)
  have p3 := pair 3 6 7 (by decide) (by omega)
  simp only [v] at p0 p1 p2 p3
  simp at p0 p1 p2 p3
  rcases p0 with p0 | p0 <;> rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rcases p3 with p3 | p3 <;>
    linarith

theorem eight_not_fold (s : ℝ) (hs : s = 1 ∨ s = -1) (l m : ℝ³ →ᵃ[ℝ] ℝ)
    (h : ∀ i, s * eightHeights i = max (l (eight i)) (m (eight i))) : False := by
  have form : ∀ f : ℝ³ →ᵃ[ℝ] ℝ, ∃ c a b d : ℝ, ∀ y : ℝ³, f y = c + a * y 0 + b * y 1 + d * y 2 := by
    intro f
    refine ⟨f 0, f.linear (EuclideanSpace.single 0 1), f.linear (EuclideanSpace.single 1 1),
      f.linear (EuclideanSpace.single 2 1), fun y => ?_⟩
    have e : y = y 0 • EuclideanSpace.single 0 (1 : ℝ) + y 1 • EuclideanSpace.single 1 (1 : ℝ) +
        y 2 • EuclideanSpace.single 2 (1 : ℝ) := by
      ext j; fin_cases j <;> simp
    have h1 := congrFun f.decomp y
    rw [Pi.add_apply] at h1
    have h2 : f.linear y = y 0 * f.linear (EuclideanSpace.single 0 1) + y 1 * f.linear (EuclideanSpace.single 1 1) +
        y 2 * f.linear (EuclideanSpace.single 2 1) := by
      conv_lhs => rw [e]
      simp only [map_add, map_smul, smul_eq_mul]
    rw [h1, h2]
    ring
  obtain ⟨c, a1, a2, a3, hl⟩ := form l
  obtain ⟨d, b1, b2, b3, hm⟩ := form m
  have tight : ∀ i, l (eight i) ≤ s * eightHeights i ∧ m (eight i) ≤ s * eightHeights i ∧
      (l (eight i) = s * eightHeights i ∨ m (eight i) = s * eightHeights i) := by
    intro i
    rw [h i]
    refine ⟨le_max_left _ _, le_max_right _ _, ?_⟩
    rcases max_choice (l (eight i)) (m (eight i)) with e | e <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have at_ : ∀ i (u v r : ℝ), l (eight i) = u → m (eight i) = v → s * eightHeights i = r →
      u ≤ r ∧ v ≤ r ∧ (u = r ∨ v = r) := by
    intro i u v r hu hv hr
    subst hu hv hr
    exact tight i
  have T0 := at_ 0 (c + a1) (d + b1) (0)
    (by simp [hl, eight]) (by simp [hm, eight]) (by simp [eightHeights])
  have T1 := at_ 1 (c + -a1) (d + -b1) (0)
    (by simp [hl, eight]) (by simp [hm, eight]) (by simp [eightHeights])
  have T2 := at_ 2 (c + a2) (d + b2) (0)
    (by simp [hl, eight]) (by simp [hm, eight]) (by simp [eightHeights])
  have T3 := at_ 3 (c + -a2) (d + -b2) (0)
    (by simp [hl, eight]) (by simp [hm, eight]) (by simp [eightHeights])
  have T4 := at_ 4 (c + a3) (d + b3) (0)
    (by simp [hl, eight]) (by simp [hm, eight]) (by simp [eightHeights])
  have T5 := at_ 5 (c + -a3) (d + -b3) (0)
    (by simp [hl, eight]) (by simp [hm, eight]) (by simp [eightHeights])
  have T6 := at_ 6 (c + a1 * (1 / 2) + a2 * (1 / 2) + a3 * (1 / 2)) (d + b1 * (1 / 2) + b2 * (1 / 2) + b3 * (1 / 2)) (s)
    (by simp [hl, eight]) (by simp [hm, eight]) (by simp [eightHeights])
  have T7 := at_ 7 (c + a1 * (-1 / 2) + a2 * (-1 / 2) + a3 * (-1 / 2)) (d + b1 * (-1 / 2) + b2 * (-1 / 2) + b3 * (-1 / 2)) (-s)
    (by simp [hl, eight]) (by simp [hm, eight]) (by simp [eightHeights])
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  -- neither function is attained at two opposite points
  have key : ∀ c a1 a2 a3 : ℝ, c + a1 ≤ 0 → c + -a1 ≤ 0 → c + a2 ≤ 0 → c + -a2 ≤ 0 → c + a3 ≤ 0 → c + -a3 ≤ 0 →
      c + a1 * (1 / 2) + a2 * (1 / 2) + a3 * (1 / 2) ≤ s →
      c + a1 * (-1 / 2) + a2 * (-1 / 2) + a3 * (-1 / 2) ≤ -s →
      ¬(c + a1 = 0 ∧ c + -a1 = 0) ∧ ¬(c + a2 = 0 ∧ c + -a2 = 0) ∧ ¬(c + a3 = 0 ∧ c + -a3 = 0) ∧
        ¬(c + a1 * (1 / 2) + a2 * (1 / 2) + a3 * (1 / 2) = s ∧
          c + a1 * (-1 / 2) + a2 * (-1 / 2) + a3 * (-1 / 2) = -s) := by
    intro c a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8
    have flat : c = 0 → False := by
      intro c0
      have e1 : a1 = 0 := by linarith
      have e2 : a2 = 0 := by linarith
      have e3 : a3 = 0 := by linarith
      rw [c0, e1, e2, e3] at h7 h8
      exact hs0 (by linarith)
    exact ⟨fun h => flat (by linarith [h.1, h.2]), fun h => flat (by linarith [h.1, h.2]),
      fun h => flat (by linarith [h.1, h.2]), fun h => flat (by linarith [h.1, h.2])⟩
  have kl := key c a1 a2 a3 T0.1 T1.1 T2.1 T3.1 T4.1 T5.1 T6.1 T7.1
  have km := key d b1 b2 b3 T0.2.1 T1.2.1 T2.2.1 T3.2.1 T4.2.1 T5.2.1 T6.2.1 T7.2.1
  have split : ∀ {p q p' q' : Prop}, p ∨ p' → q ∨ q' → ¬(p ∧ q) → ¬(p' ∧ q') → p ∧ q' ∨ p' ∧ q := by
    rintro _ _ _ _ (h1 | h1) (h2 | h2) n1 n2
    exacts [absurd ⟨h1, h2⟩ n1, Or.inl ⟨h1, h2⟩, Or.inr ⟨h1, h2⟩, absurd ⟨h1, h2⟩ n2]
  have S0 := split T0.2.2 T1.2.2 kl.1 km.1
  have S1 := split T2.2.2 T3.2.2 kl.2.1 km.2.1
  have S2 := split T4.2.2 T5.2.2 kl.2.2.1 km.2.2.1
  have S3 := split T6.2.2 T7.2.2 kl.2.2.2 km.2.2.2
  have c0 : c ≤ 0 := by linarith [T0.1, T1.1]
  have d0 : d ≤ 0 := by linarith [T0.2.1, T1.2.1]
  have flat : c + d = 0 → False := by
    intro e
    have ec : c = 0 := by linarith
    have ed : d = 0 := by linarith
    rcases S0 with ⟨x, y⟩ | ⟨x, y⟩ <;>
    · have e1 : a1 = 0 := by linarith [T0.1, T1.1]
      have e2 : a2 = 0 := by linarith [T2.1, T3.1]
      have e3 : a3 = 0 := by linarith [T4.1, T5.1]
      have h7 := T6.1
      have h8 := T7.1
      rw [ec, e1, e2, e3] at h7 h8
      exact hs0 (by linarith)
  apply flat
  rcases S0 with ⟨x0, y0⟩ | ⟨x0, y0⟩ <;> rcases S1 with ⟨x1, y1⟩ | ⟨x1, y1⟩ <;>
    rcases S2 with ⟨x2, y2⟩ | ⟨x2, y2⟩ <;> rcases S3 with ⟨x3, y3⟩ | ⟨x3, y3⟩ <;> linarith

end FoldSeven

theorem eightHeightsNeedNotBeOneFold : EightHeightsNeedNotBeOneFold :=
  ⟨eight, eightHeights, eight_vertex, eight_simplicial, fun s l m hs h => eight_not_fold s hs l m h⟩

/-! ### Rupert -/

theorem sevenVertexRupertIffOneFoldMovesInside : SevenVertexRupertIffOneFoldMovesInside := by
  intro x hv hsimp
  set V : Finset ℝ³ := Finset.univ.image x with hV
  have hVx : (V : Set ℝ³) = Set.range x := by simp [hV]
  have hint : (interior (convexHull ℝ (Set.range x))).Nonempty := by
    rw [(convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top, affineSpan_convexHull]
    by_contra htop
    have hlt : (affineSpan ℝ (Set.range x)).direction ≠ ⊤ := by
      intro h
      exact htop ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨x 0, subset_affineSpan ℝ (Set.range x) (Set.mem_range_self 0)⟩).1 h)
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 (mt Submodule.orthogonal_eq_bot_iff.1 hlt)
    have flat : ∀ i, ⟪w, x i⟫ = ⟪w, x 0⟫ := fun i => by
      have : x i -ᵥ x 0 ∈ (affineSpan ℝ (Set.range x)).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ (Set.range x) (Set.mem_range_self i))
          (subset_affineSpan ℝ (Set.range x) (Set.mem_range_self 0))
      have := Submodule.inner_left_of_mem_orthogonal this hw
      rw [vsub_eq_sub, inner_sub_right] at this
      linarith
    have := hsimp w _ hw0 fun i => (flat i).le
    rw [show {i | ⟪w, x i⟫ = ⟪w, x 0⟫} = Set.univ from Set.eq_univ_of_forall flat, Set.ncard_univ,
      Nat.card_fin] at this
    omega
  constructor
  · intro hR
    rw [isRupert_iff_shadows] at hR
    obtain ⟨R, hR, τ, S, hS, hsub⟩ := hR
    rw [hVx] at hsub
    have mem1 : ∀ M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, M * M.transpose = 1 ∧ M.transpose * M = 1 := by
      intro M hM
      have h1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hM).1
      exact ⟨by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff _ _).mp h1,
        by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff' _ _).mp h1⟩
    have act : ∀ (M N : Matrix (Fin 3) (Fin 3) ℝ) (y : ℝ³),
        M.toEuclideanLin (N.toEuclideanLin y) = (M * N).toEuclideanLin y := by
      intro M N y
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have one : ∀ y : ℝ³, (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin y = y := by
      intro y; simp
    let Q : ℝ³ →ₗ[ℝ] ℝ² :=
      { toFun := fun x => proj_xy (S.toEuclideanLin x)
        map_add' := fun x y => by ext i; fin_cases i <;> simp [proj_xy]
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [proj_xy] }
    have hsurj : Function.Surjective Q := by
      intro m
      refine ⟨S.transpose.toEuclideanLin !₂[m 0, m 1, 0], ?_⟩
      change proj_xy (S.toEuclideanLin (S.transpose.toEuclideanLin !₂[m 0, m 1, 0])) = m
      rw [act, (mem1 S hS).1, one]
      ext i; fin_cases i <;> rfl
    set K := convexHull ℝ (Set.range x) with hK
    have hy : ∀ i, ∃ y ∈ interior K, Q y = τ + proj_xy (R.toEuclideanLin (x i)) := by
      intro i
      have : τ + proj_xy (R.toEuclideanLin (x i)) ∈ interior (Q '' K) :=
        hsub ⟨x i, subset_convexHull ℝ _ ⟨i, rfl⟩, rfl⟩
      exact FourDim.interior_image_subset (convex_convexHull ℝ _) hint Q hsurj this
    choose y hy hQy using hy
    set v : ℝ³ := S.transpose.toEuclideanLin !₂[0, 0, 1] with hvd
    set t : ℝ³ := S.transpose.toEuclideanLin !₂[τ 0, τ 1, 0] with htd
    set L : ℝ³ →ₗ[ℝ] ℝ³ := (S.transpose * R).toEuclideanLin with hL
    have SR : (S.transpose * R).transpose * (S.transpose * R) = 1 := by
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc S, (mem1 S hS).1,
        Matrix.one_mul, (mem1 R hR).2]
    have Ln : ∀ z, ‖L z‖ = ‖z‖ := by
      intro z
      have h1 : S.transpose ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
        rw [Matrix.mem_specialOrthogonalGroup_iff, det_transpose]
        refine ⟨?_, (Matrix.mem_specialOrthogonalGroup_iff.mp hS).2⟩
        rw [Matrix.mem_orthogonalGroup_iff]
        simpa [Matrix.star_eq_conjTranspose] using (mem1 S hS).2
      rw [hL, ← act, RupertStab.rot_norm h1, RupertStab.rot_norm hR]
    set Ri : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := (LinearIsometry.mk L Ln).toLinearIsometryEquiv rfl with hRi
    have Riv : ∀ z, Ri z = L z := fun z => rfl
    have vn : ‖v‖ = 1 := by
      have h1 : S.transpose ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
        rw [Matrix.mem_specialOrthogonalGroup_iff, det_transpose]
        refine ⟨?_, (Matrix.mem_specialOrthogonalGroup_iff.mp hS).2⟩
        rw [Matrix.mem_orthogonalGroup_iff]
        simpa [Matrix.star_eq_conjTranspose] using (mem1 S hS).2
      rw [hvd, RupertStab.rot_norm h1, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    set K' : Fin 7 → ℝ := fun i => S.toEuclideanLin (y i) 2 - R.toEuclideanLin (x i) 2 with hK'
    have ey : ∀ i, y i = Ri (x i) + t + K' i • v := by
      intro i
      have e1 : S.toEuclideanLin (y i) = R.toEuclideanLin (x i) + !₂[τ 0, τ 1, 0] + K' i • !₂[0, 0, 1] := by
        have h0 := congrArg (fun p : ℝ² => p 0) (hQy i)
        have h1 := congrArg (fun p : ℝ² => p 1) (hQy i)
        change S.toEuclideanLin (y i) 0 = τ 0 + R.toEuclideanLin (x i) 0 at h0
        change S.toEuclideanLin (y i) 1 = τ 1 + R.toEuclideanLin (x i) 1 at h1
        ext j
        fin_cases j
        · simp [h0, add_comm]
        · simp [h1, add_comm]
        · simp [hK']
      have := congrArg (S.transpose.toEuclideanLin) e1
      rw [act, (mem1 S hS).2, one, map_add, map_add, map_smul, act] at this
      exact this
    obtain ⟨s, l, m, I, J, hs, hI, hJ, hIJ, hinter, hmax, hl, hm⟩ := sevenHeightsAreOneFold x hv hsimp K'
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨Ri, t, s • v, l, m - l, I, J, ?_, fun i => ?_, hI, hJ, hIJ, hinter, fun i hi => ?_, fun i hi => ?_⟩
    · rw [norm_smul, vn, mul_one]
      rcases hs with rfl | rfl <;> simp
    · have e : (l (x i) + max 0 ((m - l) (x i))) = s * K' i := by
        rw [hmax i]
        change l (x i) + max 0 (m (x i) - l (x i)) = max (l (x i)) (m (x i))
        rw [← max_add_add_left, add_zero, add_sub_cancel]
      rw [e, smul_smul, mul_right_comm, hs2, one_mul, ← ey]
      exact hy i
    · change m (x i) - l (x i) ≤ 0
      have h1 := hmax i
      rw [hl i hi] at h1
      linarith [le_max_right (l (x i)) (m (x i))]
    · change 0 ≤ m (x i) - l (x i)
      have h1 := hmax i
      rw [hm i hi] at h1
      linarith [le_max_left (l (x i)) (m (x i))]
  · rintro ⟨R, t, v, a, b, -, -, hvn, hmem, -⟩
    set W := Submodule.span ℝ {v} with hW
    have hv0 : v ≠ 0 := by rintro rfl; simp at hvn
    have hdim : Module.finrank ℝ Wᗮ = 2 := by
      have h1 := finrank_span_singleton (K := ℝ) hv0
      have h2 := W.finrank_add_finrank_orthogonal
      rw [← hW] at h1
      rw [h1, finrank_euclideanSpace_fin] at h2
      omega
    set e := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hdim) with he
    set r : Fin 2 → ℝ³ := fun i => (e i : ℝ³) with hr
    have hro : Orthonormal ℝ r := e.orthonormal.comp_linearIsometry Wᗮ.subtypeₗᵢ
    have hrv : ∀ i, ⟪r i, v⟫ = 0 := fun i =>
      Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self v) (e i).2
    have hpo : Orthonormal ℝ (fun i => R.symm (r i)) := hro.comp_linearIsometryEquiv R.symm
    refine SectionShadow.isRupert_of_screens hpo hro (SectionShadow.screen r t) fun y hy => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    have key : SectionShadow.screen r t + SectionShadow.screen (fun i => R.symm (r i)) (x i) =
        SectionShadow.screen r (R (x i) + t + (a (x i) + max 0 (b (x i))) • v) := by
      ext j
      have e1 : ⟪R.symm (r j), x i⟫ = ⟪r j, R (x i)⟫ := by
        rw [← R.inner_map_map, R.apply_symm_apply]
      rw [PiLp.add_apply, SectionShadow.screen_apply, SectionShadow.screen_apply, SectionShadow.screen_apply, e1,
        inner_add_right, inner_add_right, inner_smul_right, hrv]
      ring
    rw [key, hVx]
    exact SectionShadow.screen_mem_interior hro (hmem i)

end MinimalityExtra
