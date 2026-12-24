module

public import Pipeline.KCapStrict

@[expose] public section

/-!
# A balanced leaf at one point, and leaves with their polynomials computed once

`Leaf.checkBy` computes all polynomials of a leaf for each box. A chart of a certificate can have thousands of boxes and only a few different
witnesses. Here the polynomials of a witness are computed once (`Leaf.prepare`), and the ones that are already good on the whole root box of the chart
are dropped. Each box tests only the rest (`LeafPolys.check`).

* `Leaf.not_fits_at`: the values of the polynomials of a leaf at one point exclude a fit with contact of the pose over this point.
* `Leaf.not_fits_of_prepare`: the same from the test of the prepared polynomials on a box.
-/

namespace Noperts.Pipeline.KCap

open Noperts.Pipeline.KCap.PVec

variable {K : Type} [ExactScalarOps K]

/-- The conditions on the lists of a leaf. -/
def Leaf.wellFormed (V : Array (KVec K)) (l : Leaf) : Bool :=
  l.shapeOk && l.indicesOk V && decide ((tuples l.n fun k => l.S k).length = l.inner.length)

/-- The value of contact `k` at the first vertex of its outer set, minus the one at vertex `j`. -/
def Leaf.outerPoly (V : Array (KVec K)) (l : Leaf) (cd : ChartData K) (k j : ℕ) : KPoly K 5 :=
  PVec.dot (l.d V cd k) (PVec.const (vsub (vertex V ((l.S k).headD 0)) (vertex V j)))

/-- The polynomials that have to be nonnegative: the weights of a triple, and the comparisons with the vertices outside of the outer sets. -/
def Leaf.sidePolys (V : Array (KVec K)) (l : Leaf) (cd : ChartData K) : List (KPoly K 5) :=
  (if l.n = 2 then [] else (List.range 3).map (l.lam V cd)) ++
    (List.range l.n).flatMap fun k => ((List.range V.size).filter fun j => !(l.S k).contains j).map (l.outerPoly V cd k)

/-- The polynomials that have to be positive: the witness sums, one for each choice in the outer sets. -/
def Leaf.sumPolys (V : Array (KVec K)) (l : Leaf) (cd : ChartData K) : List (KPoly K 5) :=
  ((tuples l.n fun k => l.S k).zip l.inner).map (l.entryPoly V cd)

/-- **A balanced witness at one point**: if the side polynomials are nonnegative and the witness sums positive at `y`, then the pose with the view and the
Cayley vector over `y` is not a fit with contact. -/
theorem Leaf.not_fits_at [ExactScalarVal K] (uP wP : PVec K) (V : Array (KVec K)) (l : Leaf) (hwf : l.wellFormed V = true) (y : Fin 5 → ℝ)
    (hside : ∀ q ∈ l.sidePolys V (chartDataOf uP wP V), 0 ≤ KPoly.eval 5 q y)
    (hsum : ∀ q ∈ l.sumPolys V (chartDataOf uP wP V), 0 < KPoly.eval 5 q y)
    (S : Set ℝ³) (hS : S = convexHull ℝ {v | ∃ vj ∈ V.toList.map kval, v = Cap.toEuc vj})
    (p : MatrixPose) (ξ : ℝ) (hview : p.view = ξ • uP.eval y)
    (hR : p.relativeRotation = cayleyMatrix (wP.eval y 0) (wP.eval y 1) (wP.eval y 2)) :
    ¬ FitsWithin 0 p S := by
  set cd := chartDataOf uP wP V with hcd
  simp only [Leaf.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨hshape, hind⟩, hlen⟩ := hwf
  set n := l.n with hn
  set u := uP.eval y with hu
  set w := wP.eval y with hw'
  unfold Leaf.indicesOk at hind
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hind
  obtain ⟨⟨⟨⟨hol, hedges⟩, hout⟩, hinn⟩, hbl⟩ := hind
  have hSk : ∀ k < n, l.S k ∈ l.outer := by
    intro k hk
    unfold Leaf.S
    rw [List.getD_eq_getElem?_getD]
    have : k < l.outer.length := by rw [hol]; exact hk
    simp [this, List.getElem_mem]
  have hSne : ∀ k < n, l.S k ≠ [] := fun k hk => (hout _ (hSk k hk)).1
  let c : ℕ → Fin 3 → ℝ := fun k => kval (l.dir V k)
  let lamR : ℕ → ℝ := fun k => KPoly.eval 5 (l.lam V cd k) y
  let f : ℕ → ℕ → ℝ := fun k j => rdot (kval (vertex V j)) (rcross u (c k))
  -- the outer maxima
  have hjm : ∀ k : Fin n, ∃ jm ∈ l.S k, ∀ j' ∈ l.S k, f k j' ≤ f k jm := by
    intro k
    classical
    obtain ⟨jm, hjm, hmax⟩ := (l.S k).toFinset.exists_max_image (f k)
      (by
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hSne k k.isLt)
        exact ⟨a, List.mem_toFinset.mpr ha⟩)
    exact ⟨jm, List.mem_toFinset.mp hjm, fun j' hj' => hmax j' (List.mem_toFinset.mpr hj')⟩
  choose jm hjmS hjmmax using hjm
  have hmaxV : ∀ k : Fin n, ∀ m < V.size, f k m ≤ f k (jm k) := by
    intro k m hm
    by_cases hc : m ∈ l.S k
    · exact hjmmax k m hc
    · have h := hside (l.outerPoly V cd k m) (by
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr k.isLt, List.mem_map.mpr ⟨m, ?_, rfl⟩⟩)
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hm, by simpa using hc⟩)
      rw [Leaf.outerPoly, PVec.eval_dot, PVec.eval_const, eval_d, kval_vsub] at h
      have h0' : (l.S k).headD 0 ∈ l.S k := by
        cases hS : l.S k with
        | nil => exact absurd hS (hSne k k.isLt)
        | cons a t => simp
      have := hjmmax k _ h0'
      rw [rdot_comm', rdot_sub_left] at h
      have e : cd.u.eval y = u := rfl
      rw [e] at h
      simp only [f, c] at this ⊢
      linarith
  -- the tuple of the maxima and its inner choices
  have hmem : (fun k : Fin n => jm k) ∈ tuples n (fun k => l.S k) := mem_tuples n _ _ (fun k => hjmS k)
  obtain ⟨idx, hidx, hT⟩ := List.mem_iff_getElem.mp hmem
  have hidx' : idx < l.inner.length := by rw [← hlen]; exact hidx
  set it := l.inner[idx] with hit
  have hzip : ((tuples n fun k => l.S k).zip l.inner)[idx]'(by simp [hidx, hidx']) = ((tuples n fun k => l.S k)[idx], it) := by simp [hit]
  have hin := List.getElem_mem (by simp [hidx, hidx'] : idx < ((tuples n fun k => l.S k).zip l.inner).length)
  rw [hzip, hT] at hin
  have hpos := hsum _ (List.mem_map.mpr ⟨_, hin, rfl⟩)
  have hitv := hinn it (List.getElem_mem hidx')
  have hiv : ∀ k < n, l.innerValid V (it.getD k 0) := by
    intro k hk
    have hlt : it.getD k 0 < V.size + l.blends.length := by
      rw [List.getD_eq_getElem?_getD]
      have : k < it.length := by rw [hitv.1]; exact hk
      simp only [this, List.getElem?_eq_getElem, Option.getD_some]
      exact hitv.2 _ (List.getElem_mem this)
    by_cases hv : it.getD k 0 < V.size
    · exact Or.inl hv
    · right
      have hb := hbl _ (l.blend_mem (it.getD k 0 - V.size) (by omega))
      exact ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩
  have hP0 := eval_tuplePolyOf uP wP V l (fun k => if h : k < n then jm ⟨k, h⟩ else 0) (fun k => it.getD k 0) hiv y
  have hshape' := hshape
  unfold Leaf.shapeOk at hshape'
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hshape'
  have hlam : ∀ k : Fin n, 0 ≤ lamR k := by
    intro k
    simp only [lamR]
    by_cases h2 : l.n = 2
    · simp [Leaf.lam, h2, eval_kOne]
    · refine hside _ (List.mem_append_left _ ?_)
      rw [ite_eq_right h2]
      refine List.mem_map.mpr ⟨k, List.mem_range.mpr ?_, rfl⟩
      rcases hshape' with ⟨h2', -⟩ | h3 <;> omega
  refine balanced_pose_not_fits_hull (V.toList.map kval) S hS p u ξ hview w hR (fun k : Fin n => c k) (fun k => lamR k)
    (fun k => l.innerPt V (it.getD k 0)) (fun k => kval (vertex V (jm k))) hlam ?_ ?_ ?_ ?_
  · rw [Fin.sum_univ_eq_sum_range (fun k => lamR k • rcross u (c k)) n]
    rcases hshape' with ⟨h2', he⟩ | h3'
    · have hl1 : ∀ k, lamR k = 1 := by
        intro k; simp only [lamR, Leaf.lam]; rw [ite_eq_left (by omega)]; exact eval_kOne y
      have hc1 : c 1 = -c 0 := by
        simp only [c, kval_dir, he]; abel
      rw [← hn] at h2'
      rw [h2']
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hl1, one_smul, hc1, rcross_neg_right, add_neg_cancel]
    · have hl3 : ∀ k, lamR k = l.s * rdot (rcross (c ((k + 1) % 3)) (c ((k + 2) % 3))) u := by
        intro k
        have hn2 : ¬ l.n = 2 := by omega
        simp only [lamR, Leaf.lam, hn2, ite_false, KPoly.eval_scale, PVec.eval_dot, PVec.eval_const, kval_vcross]
        rw [show cd.u.eval y = u from rfl]
      rw [← hn] at h3'
      rw [h3']
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hl3]
      have := cramer3 (l.s : ℝ) u (c 0) (c 1) (c 2)
      simpa using this
  · intro k
    rw [hS]
    exact innerPt_mem V l _ (hiv k k.isLt)
  · intro k v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ha
    have hm' : m < V.size := by simpa using hm
    have := hmaxV k m hm'
    have e : kval V.toList[m] = kval (vertex V m) := by simp [vertex, Array.getD, hm']
    rw [e]
    exact this
  · have e : ∀ k : Fin n, (if h : (k : ℕ) < n then jm ⟨k, h⟩ else 0) = jm k := fun k => by rw [dite_eq_left k.isLt]
    simp only [e] at hP0
    exact hP0 ▸ hpos

/-! ### Prepared polynomials -/

/-- A polynomial with the degrees used for its Bernstein coefficients. The soundness needs nothing about them. -/
structure DPoly (K : Type) where
  poly : KPoly K 5
  degs : Array ℕ

def DPoly.of (q : KPoly K 5) : DPoly K := ⟨q, Array.ofFn (KCap.degs q)⟩

def DPoly.deg (q : DPoly K) (i : Fin 5) : ℕ := q.degs.getD i 0

/-- The Bernstein coefficients are nonnegative. -/
def DPoly.nonneg (q : DPoly K) (box : Box) : Bool := decide (0 ≤ KPoly.lowerDeg 5 q.deg q.poly box)

/-- `q` is positive at the points of the box where the variables in `vars` are, as in `posOffOn`. -/
def DPoly.pos (vars : List (Fin 5)) (q : DPoly K) (box : Box) : Bool :=
  let m := KPoly.lowerDeg 5 q.deg q.poly box
  decide (0 < m) || (decide (0 ≤ m) && KPoly.cornerPos 5 q.deg (fun i => vars.contains i) q.poly box)

theorem DPoly.nonneg_sound [ExactScalarVal K] {q : DPoly K} {box : Box} (h : q.nonneg box = true) (hw : ∀ i, 0 ≤ (box i).2) {y : Fin 5 → ℝ}
    (hy : KPoly.InBox box y) : 0 ≤ KPoly.eval 5 q.poly y :=
  le_trans (by exact_mod_cast (of_decide_eq_true h : (0 : ℚ) ≤ _)) (KPoly.lowerDeg_le_eval 5 q.deg q.poly box y hw hy)

theorem DPoly.pos_sound [ExactScalarVal K] {vars : List (Fin 5)} {q : DPoly K} {box : Box} (h : q.pos vars box = true) (hw : ∀ i, 0 ≤ (box i).2)
    {y : Fin 5 → ℝ} (hy : KPoly.InBox box y) (hv : ∀ i ∈ vars, 0 < y i) : 0 < KPoly.eval 5 q.poly y := by
  simp only [DPoly.pos, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · exact lt_of_lt_of_le (by exact_mod_cast h) (KPoly.lowerDeg_le_eval 5 q.deg q.poly box y hw hy)
  · exact KPoly.cornerPos_sound 5 _ _ q.poly box y hw hy h1 h2 fun i hi => hv i (by simpa using hi)

/-- The polynomials of a leaf that are not good on the whole root box. -/
structure LeafPolys (K : Type) where
  side : List (DPoly K)
  sum : List (DPoly K)

/-- The prepared polynomials of a leaf. The witness sums are divided by the variables in `vars`. -/
def Leaf.prepare (V : Array (KVec K)) (cd : ChartData K) (vars : List (Fin 5)) (root : Box) (l : Leaf) : Option (LeafPolys K) :=
  if l.wellFormed V then
    some ⟨((l.sidePolys V cd).map .of).filter fun q => !q.nonneg root,
      ((l.sumPolys V cd).map fun q => .of (divVars vars q)).filter fun q => !q.pos vars root⟩
  else none

def LeafPolys.check (vars : List (Fin 5)) (P : LeafPolys K) (box : Box) : Bool :=
  P.side.all (·.nonneg box) && P.sum.all (·.pos vars box)

/-- **A checked box excludes fits with contact** at its points where the variables in `vars` are positive. -/
theorem Leaf.not_fits_of_prepare [ExactScalarVal K] (uP wP : PVec K) (V : Array (KVec K)) (vars : List (Fin 5)) (root : Box) (l : Leaf)
    (P : LeafPolys K) (hP : l.prepare V (chartDataOf uP wP V) vars root = some P) (box : Box) (h : P.check vars box = true)
    (hroot : ∀ i, 0 ≤ (root i).2) (hbox : ∀ i, 0 ≤ (box i).2) (y : Fin 5 → ℝ) (hyr : KPoly.InBox root y) (hy : KPoly.InBox box y)
    (hv : ∀ i ∈ vars, 0 < y i) (S : Set ℝ³) (hS : S = convexHull ℝ {v | ∃ vj ∈ V.toList.map kval, v = Cap.toEuc vj})
    (p : MatrixPose) (ξ : ℝ) (hview : p.view = ξ • uP.eval y)
    (hR : p.relativeRotation = cayleyMatrix (wP.eval y 0) (wP.eval y 1) (wP.eval y 2)) :
    ¬ FitsWithin 0 p S := by
  unfold Leaf.prepare at hP
  split_ifs at hP with hwf
  cases hP
  simp only [LeafPolys.check, Bool.and_eq_true, List.all_eq_true] at h
  refine l.not_fits_at uP wP V hwf y (fun q hq => ?_) (fun q hq => ?_) S hS p ξ hview hR
  · by_cases hr : (DPoly.of q).nonneg root = true
    · exact DPoly.nonneg_sound hr hroot hyr
    · exact DPoly.nonneg_sound (h.1 _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q, hq, rfl⟩, by simpa using hr⟩)) hbox hy
  · refine eval_pos_of_divVars vars y hv q ?_
    by_cases hr : (DPoly.of (divVars vars q)).pos vars root = true
    · exact DPoly.pos_sound hr hroot hyr hv
    · exact DPoly.pos_sound (h.2 _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q, hq, rfl⟩, by simpa using hr⟩)) hbox hy hv

end Noperts.Pipeline.KCap
