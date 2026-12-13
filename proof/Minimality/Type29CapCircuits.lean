module

public import Minimality.Type29CapArc
public import Minimality.Farkas3DConverse

@[expose] public section

open scoped RealInnerProductSpace

namespace Minimality.Split

/-- Tests obtained after eliminating a screen translation. In the triple
test the determinants are the positive circuit weights. -/
def ScreenTranslationCircuits {ι : Type*} (w : ℝ³) (n : ι → ℝ³) (A : ι → ℝ) : Prop :=
  (∀ i j, ∀ l : ℝ, 0 < l → n i+l • n j = 0 → 0 < A i+l*A j) ∧
  ∀ i j k, 0 < det3 (n j) (n k) w → 0 < det3 (n k) (n i) w →
    0 < det3 (n i) (n j) w →
    0 < det3 (n j) (n k) w*A i+det3 (n k) (n i) w*A j+det3 (n i) (n j) w*A k

private theorem screenDot (a b : ℝ³) : (fun i => a i) ⬝ᵥ (fun i => b i) = ⟪a,b⟫ := by
  rw [Farkas3D.dotProduct_fin3,inner3]

private theorem screenDet (a b c : ℝ³) :
    Farkas3D.det3 (fun i => a i) (fun i => b i) (fun i => c i) = det3 a b c := by
  simp only [Farkas3D.det3_eq,det3]
  ring

/-- Exact translation elimination for any finite family of nonzero screen normals. -/
theorem screenTranslationCircuits_iff {ι : Type*} [Fintype ι] (w : ℝ³) (hw : w ≠ 0)
    (n : ι → ℝ³) (A : ι → ℝ) (horth : ∀ i, ⟪w,n i⟫ = 0) (hn : ∀ i, n i ≠ 0) :
    ScreenTranslationCircuits w n A ↔
      ∃ τ : ℝ³, ⟪w,τ⟫ = 0 ∧ ∀ i, ⟪n i,τ⟫ < A i := by
  classical
  constructor
  · rintro ⟨hp,ht⟩
    let e := (Fintype.equivFin ι).symm
    let c : Fin 3 → ℝ := fun j => w j
    let N (i : Fin (Fintype.card ι)) : Fin 3 → ℝ := fun j => n (e i) j
    have hc : c ≠ 0 := by
      intro hz
      apply hw
      ext j
      exact congrFun hz j
    have hn' (i : Fin (Fintype.card ι)) : N i ≠ 0 := by
      intro hz
      apply hn (e i)
      ext j
      exact congrFun hz j
    have ho (i : Fin (Fintype.card ι)) : c ⬝ᵥ N i = 0 := by
      rw [show c ⬝ᵥ N i = ⟪w,n (e i)⟫ from screenDot _ _]
      exact horth _
    have htri (i j k : Fin (Fintype.card ι)) :
        0 < Farkas3D.det3 (N j) (N k) c → 0 < Farkas3D.det3 (N k) (N i) c →
        0 < Farkas3D.det3 (N i) (N j) c →
        0 < Farkas3D.det3 (N j) (N k) c*A (e i)+
          Farkas3D.det3 (N k) (N i) c*A (e j)+Farkas3D.det3 (N i) (N j) c*A (e k) := by
      simpa only [N,c,screenDet] using ht (e i) (e j) (e k)
    have hpair (i j : Fin (Fintype.card ι)) (l : ℝ) (hl : 0 < l)
        (hz : N i+l • N j = 0) : 0 < A (e i)+l*A (e j) := by
      apply hp (e i) (e j) l hl
      ext k
      exact congrFun hz k
    obtain ⟨τ,hτ,hrows⟩ := Farkas3DConverse.farkas_3d_converse c hc N (A ∘ e) ho hn' htri hpair
    let v : ℝ³ := WithLp.toLp 2 τ
    refine ⟨v,(screenDot w v).symm.trans hτ,?_⟩
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [← screenDot]
    exact hrows j
  · rintro ⟨τ,_,hτ⟩
    constructor
    · intro i j l hl hz
      have hd := congrArg (fun v : ℝ³ => ⟪v,τ⟫) hz
      simp only [inner_add_left,real_inner_smul_left,inner_zero_left] at hd
      linarith only [hτ i,mul_lt_mul_of_pos_left (hτ j) hl,hd]
    · intro i j k hi hj hk
      have hs (a : ι) : (fun j => w j) ⬝ᵥ (fun j => n a j) = 0 :=
        (screenDot w (n a)).trans (horth a)
      have he := Farkas3D.cramer_3d_perp (fun j => w j) (fun j => n i j)
        (fun l => n j l) (fun j => n k j) (hs i) (hs j) (hs k)
      have hb := congrArg (fun p : Fin 3 → ℝ => p ⬝ᵥ (fun j => τ j)) he
      simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,zero_dotProduct,screenDet,screenDot] at hb
      linarith only [hb,mul_lt_mul_of_pos_left (hτ i) hi,
        mul_lt_mul_of_pos_left (hτ j) hj,mul_lt_mul_of_pos_left (hτ k) hk]

/-- Translation-free inequalities indexed by the edges and their endpoints. -/
noncomputable def RimSpinCircuits {n k : ℕ} [NeZero k] (x : Fin n → ℝ³)
    (lab : ZMod k → Fin n) (w ω : ℝ³) : Prop :=
  let edge (i : ZMod k) := x (lab (i+1))-x (lab i)
  ScreenTranslationCircuits w (fun ib : ZMod k × Bool => cross (edge ib.1) w)
    (fun ib => det3 (edge ib.1) (cross ω (x (lab (if ib.2 then ib.1+1 else ib.1)))) w)

/-- The circuit test supplies a single translation for all rim edges
at once. The rim and hidden-point tests remain purely geometric. -/
theorem freeAt_of_rimSpinCircuits {n k : ℕ} [NeZero k] (hk : 3 ≤ k) (x : Fin n → ℝ³)
    (lab : ZMod k → Fin n) (w ω : ℝ³) (hw : w ≠ 0)
    (hinj : Function.Injective lab) (hrim : StrictRimN x w lab)
    (hhid : HiddenInTriangles x w lab)
    (hn : ∀ i, cross (x (lab (i+1))-x (lab i)) w ≠ 0)
    (h : RimSpinCircuits x lab w ω) : FreeAt (Finset.univ.image x) w := by
  let edge (i : ZMod k) := x (lab (i+1))-x (lab i)
  let N (ib : ZMod k × Bool) := cross (edge ib.1) w
  let A (ib : ZMod k × Bool) := det3 (edge ib.1) (cross ω (x (lab (if ib.2 then ib.1+1 else ib.1)))) w
  have ho (ib : ZMod k × Bool) : ⟪w,N ib⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_cross_right _ _
  obtain ⟨τ,_,hs⟩ := (screenTranslationCircuits_iff w hw N A ho (fun ib => hn ib.1)).1 h
  have he (e y : ℝ³) :
      det3 e (cross ω y+τ) w = det3 e (cross ω y) w-⟪cross e w,τ⟫ := by
    simp only [det3,inner3,cross_0,cross_1,cross_2,PiLp.add_apply]
    ring
  apply freeAt_of_rimMotion hk x w lab hinj hrim hhid
  refine ⟨ω,τ,fun i => ⟨?_,?_⟩⟩
  · rw [he]
    exact sub_pos.mpr (hs (i,false))
  · rw [he]
    exact sub_pos.mpr (hs (i,true))

/-- The difference of the two rotational offsets of a rim edge.
The translation cancels before any screen coordinates are chosen. -/
theorem rimSpin_endpoint_diff (a b w ω : ℝ³) :
    det3 (b-a) (cross ω b) w-det3 (b-a) (cross ω a) w =
      ⟪b-a,b-a⟫*⟪ω,w⟫-⟪ω,b-a⟫*⟪b-a,w⟫ := by
  simp only [det3,inner3,cross_0,cross_1,cross_2,PiLp.sub_apply]
  ring

/-- At an edge depth tie, the smaller offset is selected by the spin
sign alone, independently of the two free angular coordinates. -/
theorem rimSpin_endpoint_order_of_tie {a b w ω : ℝ³} (hab : a ≠ b)
    (htie : ⟪b-a,w⟫ = 0) :
    det3 (b-a) (cross ω a) w < det3 (b-a) (cross ω b) w ↔ 0 < ⟪ω,w⟫ := by
  rw [← sub_pos, rimSpin_endpoint_diff, htie, mul_zero, sub_zero]
  have hn : 0 < ⟪b-a,b-a⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hab.symm)
  exact ⟨fun h => pos_of_mul_pos_right h hn.le, mul_pos hn⟩

end Minimality.Split

namespace Minimality.H29

open Finset H29K1

/-- The six retained Type 29 vertices, in their original order. -/
def capBase29 (x : Fin 7 → ℝ³) (i : Fin 6) : ℝ³ := x i.castSucc

theorem image_capBase29 (x : Fin 7 → ℝ³) :
    univ.image (capBase29 x) = (univ.erase 6).image x := by
  ext y
  simp only [mem_image,mem_univ,true_and,mem_erase,and_true]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.castSucc,by exact Fin.castSucc_ne_last i,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    have hn : i.val ≠ 6 := fun h => hi (Fin.ext h)
    have hl : i.val < 6 := by omega
    exact ⟨⟨i.val,hl⟩,congrArg x (Fin.ext rfl)⟩

/-- A translation-free circuit certificate on either cap arc closes
the original seven-point solid. -/
theorem isRupert_of_capArcCircuits {x : Fin 7 → ℝ³} (N : NF29 x) (ho : OB6 x)
    {f : ℝ³} (hf : Cap29Foot x f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin 7) (hj : j = 4 ∨ j = 5)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (lab : ZMod k → Fin 6) (ω : ℝ³)
    (hinj : Function.Injective lab)
    (h : let w := capArcView (x 3-f) (x j-f) t
      w ≠ 0 ∧ Split.StrictRimN (capBase29 x) w lab ∧ Split.HiddenInTriangles (capBase29 x) w lab ∧
      (∀ i, cross (capBase29 x (lab (i+1))-capBase29 x (lab i)) w ≠ 0) ∧
      Split.RimSpinCircuits (capBase29 x) lab w ω) : IsRupert (univ.image x) := by
  obtain ⟨hw,hrim,hhid,hn,hrows⟩ := h
  have hfree := Split.freeAt_of_rimSpinCircuits hk (capBase29 x) lab _ ω hw hinj hrim hhid hn hrows
  rw [image_capBase29] at hfree
  exact isRupert_of_capSandwichFree29 N ho
    (capSandwichClosedFree29_iff.mp (capSandwichClosedFree29_of_arc hf ht j hj hfree))

/-- Circuit weights change sign only when projected edge directions
become parallel. The screen normals contribute a common positive factor. -/
theorem capArc_normal_det (a b w : ℝ³) :
    Split.det3 (cross a w) (cross b w) w = ⟪w,w⟫ * Split.det3 a b w := by
  simp only [Split.det3,Split.inner3,Split.cross_0,Split.cross_1,Split.cross_2]
  ring

/-- Pairs of disjoint edges, each edge written in increasing order, with
the first edge ordered before the second by its smaller endpoint. -/
def capDisjointEdgePairs : Finset ((Fin 6 × Fin 6) × (Fin 6 × Fin 6)) :=
  univ.filter fun (⟨i,j⟩,⟨k,l⟩) =>
    i < j ∧ k < l ∧ i < k ∧ j ≠ k ∧ j ≠ l

set_option maxRecDepth 4096 in
/-- Exactly 45 disjoint pairs need to be considered. Pairs of edges
sharing a vertex use the triple cuts already in `capArcCuts`. -/
theorem capDisjointEdgePairs_card : capDisjointEdgePairs.card = 45 := by decide

noncomputable def capDisjointCuts (x : Fin 6 → ℝ³) (u v : ℝ³) : Finset ℝ := by
  classical
  let D := fun w (ij_kl : (Fin 6 × Fin 6) × (Fin 6 × Fin 6)) =>
    Split.det3 (x ij_kl.1.2-x ij_kl.1.1) (x ij_kl.2.2-x ij_kl.2.1) w
  exact (capDisjointEdgePairs.filter fun p => D u p ≠ D v p).image
    fun p => D u p/(D u p-D v p)

theorem capDisjointCuts_card_le (x : Fin 6 → ℝ³) (u v : ℝ³) :
    (capDisjointCuts x u v).card ≤ 45 := by
  classical
  unfold capDisjointCuts
  exact card_image_le.trans ((card_filter_le _ _).trans_eq capDisjointEdgePairs_card)

theorem capDisjoint_mem_cuts_of_tie (x : Fin 6 → ℝ³) (u v : ℝ³)
    {p : (Fin 6 × Fin 6) × (Fin 6 × Fin 6)} (hp : p ∈ capDisjointEdgePairs)
    {t : ℝ} :
    let a := x p.1.2-x p.1.1
    let b := x p.2.2-x p.2.1
    Split.det3 a b u ≠ Split.det3 a b v →
      Split.det3 a b (capArcView u v t) = 0 → t ∈ capDisjointCuts x u v := by
  classical
  intro a b hne hz
  rw [capArcView_det] at hz
  unfold capDisjointCuts
  exact mem_image.2 ⟨p,mem_filter.2 ⟨hp,hne⟩,
    ((eq_div_iff (sub_ne_zero.mpr hne)).2 (by linarith only [hz])).symm⟩

noncomputable def capCircuitCuts (x : Fin 6 → ℝ³) (u v : ℝ³) : Finset ℝ := by
  classical
  exact capArcCuts x u v ∪ capDisjointCuts x u v

theorem capCircuitCuts_card_le (x : Fin 6 → ℝ³) (u v : ℝ³) :
    (capCircuitCuts x u v).card ≤ 65 := by
  classical
  unfold capCircuitCuts
  exact (card_union_le _ _).trans (Nat.add_le_add (capArcCuts_card_le x u v) (capDisjointCuts_card_le x u v))

end Minimality.H29
