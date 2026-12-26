module

public import Compact.FieldTree

@[expose] public section

/-!
# Charts for a solid that is between several solids

The conditions of a leaf in `FieldLeaf.lean` are linear in the vertices, and view and rotation don't depend on the vertices. So if the same leaf passes the test for several solids, then its
contacts also work for each combination of these solids with weights that aren't negative. This helps for solids whose vertices depend on a real parameter: the view and the rotation of the
charts and the ties are the same for all of them, and they are between solids with integer vertices that have the same ties.

* The checker: `Chart.testAll` has the test of `FieldCheck.lean` for the chart's own vertices, and for each other list the conditions that depend on the vertices.
* It is correct: `Chart.noPassage_of_testAll`.
-/

namespace Compact.Field

open Compact.Local
open scoped Matrix

namespace Chart

/-! ### The checker -/

section
variable (C : Chart)

/-- The list has as many vertices as the chart, and the bound `vm` is correct for it too. So the digits that the chart has for its own vertices are also enough for this list. -/
def fits (vs : List Pt) : Bool := Nat.beq vs.length C.vs.length && smallV C.vm vs

/-- `Chart.sup` for other vertices: the inner vertex of the contact exists, and its outer vertex is extreme among `vs`. `B l` is `n × b_l`, and `O` and `S` are the sums for `vs`. -/
def supV (vs : List Pt) (b T m : Nat) (B0 B1 B2 : Vec) (O : Int) (S : Vec) (t : Contact) : Bool :=
  Nat.blt t.i vs.length && nonneg C.F b T m (dif O S (Vec.lin t.c0 t.c1 t.c2 B0 B1 B2) (Pt.vec C.vm (vs.getD t.j default)) C.F)

/-- `Chart.ineqN` for other vertices: the sum over the contacts minus the multipliers. -/
def ineqV (vs : List Pt) (l0 l1 : Nat) (L : List (List Contact)) (x w : V5 Int) : Num :=
  C.gopt x w l0 l1 (Num.scale (wt x w (C.d.sub C.df))
    (val C.F vs C.vm (C.nb x w C.b0) (C.nb x w C.b1) (C.nb x w C.b2) (C.qv x w) (C.uv x w) (fun e => hom x w (Deg.s C.E) (Deg.s e)) L))

/-- The conditions of a leaf that depend on the vertices, for each list in `l`: the supports at the point `x`, `w`, and the inequality at the point `x'`, `w'`.

The view, the rotation and the vectors `n × b` are written with `C` and not with a chart that has the vertices `vs`. So they are the same terms for all lists, and the kernel evaluates them
only once; otherwise the test takes two or three times as long. -/
def leafV (b bs l0 l1 : Nat) (L : List (List Contact)) (z : Int) (x w x' w' : V5 Int) : List (List Pt) → Bool
  | [] => true
  | vs :: l =>
    (allL (allC (C.supV vs bs (mask bs C.ds.size) (Nat.mul C.vs.length (mu C.B C.dn)) (C.nb x w C.b0) (C.nb x w C.b1) (C.nb x w C.b2) (ones z vs) (sums z vs))) L &&
      nonneg C.F b (mask b C.d.size) (mu C.B C.d) (C.ineqV vs l0 l1 L x' w')) && leafV b bs l0 l1 L z x w x' w' l

/-- `Chart.run` for several solids: each leaf passes the test for the chart's own vertices, and `leafV` for the lists in `l`. Splits and regions don't depend on the vertices. -/
def runV (l : List (List Pt)) : Tree → V5 Int → V5 Int → Bool
  | .split i l' r, lo, hi => runV l l' lo (hi.put i (Local.mid (lo.at i) (hi.at i))) && runV l r (lo.put i (Local.mid (lo.at i) (hi.at i))) hi
  | .leaf b bs g0 g1 g2 l0 l1 L, lo, hi =>
    C.leafOk b bs g0 g1 g2 l0 l1 L lo hi &&
      C.leafV b bs l0 l1 L (ys bs C.ds).x3 (pts lo hi (ys bs C.ds)) (wts C.den (ys bs C.ds)) (pts lo hi (ys b C.d)) (wts C.den (ys b C.d)) l
  | .skip k, lo, hi => C.run (.skip k) lo hi

/-- The complete test: `Chart.test` for the chart's own vertices and for the lists in `l`. -/
def testAll (l : List (List Pt)) (lo hi : V5 Int) (T : Tree) : Bool := C.good && ((l.all C.fits && (inB C.B lo && inB C.B hi)) && C.runV l T lo hi)

/-- The same test for a packed tree, as in `Chart.check`. -/
def checkAll (l : List (List Pt)) (lo hi : V5 Int) (D : Nat) : Bool :=
  rdTree (Nat.pow 2 (Nat.succ (Nat.log2 (Nat.sub C.vs.length 1)))) (Nat.succ C.E) C.mir.isSome 32 D fun T _ => C.testAll l lo hi T

/-- The chart is correct on the root box, for its own vertices and for the lists in `l`. -/
def OkAll (l : List (List Pt)) (lo hi : V5 Int) : Prop := ∃ T, C.testAll l lo hi T = true

/-- The chart with other vertices. -/
def withV (vs : List Pt) : Chart := { C with vs := vs }

end

theorem okAll_of_check {C : Chart} {l : List (List Pt)} {lo hi : V5 Int} (D : Nat) (h : C.checkAll l lo hi D = true) : C.OkAll l lo hi :=
  let ⟨T, _, h⟩ := rdTree_true h; ⟨T, h⟩

/-! ### Combinations of the solids -/

variable {θ : ℝ} {C : Chart}

/-- The vertices `V` are a combination of the lists, with weights that aren't negative. -/
def Between (θ : ℝ) (S : List (List Pt)) {n : ℕ} (V : Fin n → Fin 3 → ℝ) : Prop :=
  ∃ c : Fin S.length → ℝ, (∀ k, 0 ≤ c k) ∧ ∀ j : Fin n, V j = ∑ k, c k • vN θ S[k] j

theorem csumR_sum {ι : Type*} [Fintype ι] (c : ι → ℝ) (f : ι → Contact → ℝ) : ∀ l, csumR (fun t => ∑ k, c k * f k t) l = ∑ k, c k * csumR (f k) l
  | [] => by simp [csumR]
  | t :: l => by simp only [csumR, csumR_sum c f l, mul_add, Finset.sum_add_distrib]

theorem psumR_sum {ι : Type*} [Fintype ι] (c : ι → ℝ) (f : ι → Contact → ℝ) (s : ℝ) : ∀ (L : List (List Contact)) (e : ℕ),
    psumR (fun t => ∑ k, c k * f k t) s e L = ∑ k, c k * psumR (f k) s e L
  | [], _ => by simp [psumR]
  | l :: L, e => by
    simp only [psumR, csumR_sum, psumR_sum c f s L, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

theorem turn_sum {ι : Type*} [Fintype ι] (c : ι → ℝ) (f : ι → Fin 3 → ℝ) (q : ℝ) (u : Fin 3 → ℝ) : turn q u (∑ k, c k • f k) = ∑ k, c k • turn q u (f k) := by
  funext i
  simp only [turn_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [show (![∑ k, u 1 * (c k * f k 2) - ∑ k, u 2 * (c k * f k 1), ∑ k, u 2 * (c k * f k 0) - ∑ k, u 0 * (c k * f k 2), ∑ k, u 0 * (c k * f k 1) - ∑ k, u 1 * (c k * f k 0)] :
      Fin 3 → ℝ) i = ∑ k, c k * (![u 1 * f k 2 - u 2 * f k 1, u 2 * f k 0 - u 0 * f k 2, u 0 * f k 1 - u 1 * f k 0] : Fin 3 → ℝ) i from ?_]
  · rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, ← Finset.sum_sub_distrib] <;> exact Finset.sum_congr rfl fun k _ => by ring

/-- **The conditions of a leaf are linear in the vertices.** -/
theorem Leaf.sum_smul {ι : Type*} [Fintype ι] [Nonempty ι] {L : List (List Contact)} {x : V5 ℝ} {n : ℕ} {c : ι → ℝ} (hc : ∀ k, 0 ≤ c k) {v : ι → ℕ → Fin 3 → ℝ}
    (h : ∀ k, C.Leaf θ L x n (v k)) : C.Leaf θ L x n fun j => ∑ k, c k • v k j := by
  have h0 := h (Classical.arbitrary ι)
  refine ⟨h0.bal, h0.inner, fun l hl t ht j hj => ?_, ?_, h0.nonzero⟩
  · rw [← Finset.sum_sub_distrib, dotProduct_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [← smul_sub, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (hc k) ((h k).sup l hl t ht j hj)
  · refine (Finset.sum_nonneg (s := Finset.univ) fun k _ => mul_nonneg (hc k) (h k).sum).trans_eq ?_
    rw [← psumR_sum]
    congr 1
    funext t
    rw [turn_sum, dotProduct_sum, dotProduct_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [dotProduct_smul, smul_eq_mul]; ring

/-! ### The test is correct -/

variable (hF : C.F.Is θ) (hC : C.Good)

section
include hF hC

/-- The conditions of a leaf for another list. -/
theorem leaf_of_testV {lo hi : V5 ℤ} (hl : InB C.B lo) (hh : InB C.B hi) {b bs : ℕ} {g0 g1 g2 : ℤ} {l0 l1 : ℕ} {L : List (List Contact)}
    (h : C.leafOk b bs g0 g1 g2 l0 l1 L lo hi = true) {x : V5 ℝ} (hx : In C.den lo hi x) (h0 : lo.x0 < C.den.x0 * x.x0)
    (hcell : ∀ m ∈ C.mir, 0 ≤ mon x C.dv ∧ 0 ≤ gR (Pt.val θ m) (C.nR θ x) (C.qR θ x) (C.uR θ x)) : ∀ {l : List (List Pt)}, (∀ vs ∈ l, C.fits vs = true) →
    C.leafV b bs l0 l1 L (ys bs C.ds).x3 (pts lo hi (ys bs C.ds)) (wts C.den (ys bs C.ds)) (pts lo hi (ys b C.d)) (wts C.den (ys b C.d)) l = true →
    ∀ vs ∈ l, C.Leaf θ L x C.vs.length (vN θ vs)
  | [], _, _, _, hv => absurd hv List.not_mem_nil
  | vs :: l, hf, hV, vs', hv => by
    simp only [leafV, Bool.and_eq_true] at hV
    obtain ⟨⟨h1, h2⟩, h3⟩ := hV
    obtain ⟨hf, hf'⟩ := List.forall_mem_cons.mp hf
    rcases List.mem_cons.mp hv with rfl | hv
    · have h' := leaf_of_test hF hC hl hh hx h h0 hcell
      unfold leafOk at h
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
      obtain ⟨⟨hb, hbs, hL⟩, -⟩ := h
      simp only [fits, Bool.and_eq_true] at hf
      have hn : vs'.length = C.vs.length := Nat.eq_of_beq_eq_true hf.1
      have hC' : (C.withV vs').Good := ⟨hC.n, hC.q, hC.regs, hC.d3, hC.d4, hC.br, hC.df, hC.mir, hf.2, hC.den, hC.dB⟩
      have hd : (C.withV vs').ds = C.ds := by unfold ds; rw [show (C.withV vs').vs.length = C.vs.length from hn]; rfl
      have hS := sup_of_test (C := C.withV vs') hF hC' hl hh hx hbs (L := L) (by
        rw [hd, show (C.withV vs').vs.length = C.vs.length from hn]; exact h1)
      have hI := sum_of_test (C := C.withV vs') hF hC' hl hh hx (l0 := l0) (l1 := l1) hb hL h2 hcell
      exact ⟨h'.bal, h'.inner, fun l hl t ht k hk => (hS l hl t ht).2 k (hn.symm ▸ hk), hI, h'.nonzero⟩
    · exact leaf_of_testV hl hh h hx h0 hcell hf' h3 vs' hv

theorem runV_noPassage {l : List (List Pt)} (hf : ∀ vs ∈ l, C.fits vs = true) {V : Fin C.vs.length → Fin 3 → ℝ} (hV : Between θ (C.vs :: l) V) {x : V5 ℝ} (hs : 0 < x.x0)
    (hcell : ∀ m ∈ C.mir, 0 ≤ mon x C.dv ∧ 0 ≤ gR (Pt.val θ m) (C.nR θ x) (C.qR θ x) (C.uR θ x)) :
    ∀ (T : Tree) {lo hi : V5 ℤ}, InB C.B lo → InB C.B hi → C.runV l T lo hi = true → In3 C.den lo hi x →
      (∃ R ∈ C.regs, InRegion θ R x) ∨ ¬ Passage V (C.nR θ x) (C.qR θ x) (C.uR θ x)
  | .split i l' r, lo, hi, hl, hh, h, hx => by
    simp only [runV, Bool.and_eq_true] at h
    obtain ⟨b1, b2⟩ := hl.put hh i
    rcases hx.split i (Local.mid (lo.at i) (hi.at i)) with h1 | h1
    · exact runV_noPassage hf hV hs hcell l' hl b2 h.1 h1
    · exact runV_noPassage hf hV hs hcell r b1 hh h.2 h1
  | .leaf .., lo, hi, hl, hh, h, hx => by
    simp only [runV, Bool.and_eq_true] at h
    obtain ⟨c, hc, e⟩ := hV
    have : Nonempty (Fin (C.vs :: l).length) := ⟨⟨0, Nat.succ_pos _⟩⟩
    have key := Leaf.sum_smul (θ := θ) hc (v := fun k => vN θ (C.vs :: l)[k]) fun k => by
      rcases List.mem_cons.mp (List.getElem_mem k.2) with h1 | h1
      · show C.Leaf θ _ x C.vs.length (vN θ (C.vs :: l)[(k : ℕ)])
        rw [h1]
        exact leaf_of_test hF hC hl hh hx.1 h.1 hx.2 hcell
      · exact leaf_of_testV hF hC hl hh h.1 hx.1 hx.2 hcell hf h.2 _ h1
    right
    rw [show V = _ from funext e]
    exact key.noPassage hs
  | .skip k, lo, hi, hl, hh, h, hx => by
    rw [runV, run] at h
    split at h
    · exact absurd h (by simp)
    · next R hR =>
      have := region_mem hR
      exact .inl ⟨R, this, skip_inRegion hF hC hl hh hx.1 (allR_iff hC.regs R this) h⟩

end

include hF in
/-- **The chart is correct**, for all solids between its own vertices and the lists. -/
theorem noPassage_of_testAll {l : List (List Pt)} {lo hi : V5 ℤ} (h : C.OkAll l lo hi) {V : Fin C.vs.length → Fin 3 → ℝ} (hV : Between θ (C.vs :: l) V) {x : V5 ℝ} (hx : In C.den lo hi x)
    (h0 : lo.x0 < C.den.x0 * x.x0) (hs : 0 < x.x0) (hcell : ∀ m ∈ C.mir, 0 ≤ mon x C.dv ∧ 0 ≤ gR (Pt.val θ m) (C.nR θ x) (C.qR θ x) (C.uR θ x)) :
    (∃ R ∈ C.regs, InRegion θ R x) ∨ ¬ Passage V (C.nR θ x) (C.qR θ x) (C.uR θ x) := by
  obtain ⟨T, h⟩ := h
  unfold testAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, ⟨hf, h2, h3⟩, h4⟩ := h
  exact runV_noPassage hF (.of_good h1) hf hV hs hcell T (InB.of_inB h2) (InB.of_inB h3) h4 ⟨hx, h0⟩

end Chart

/-! ### Integer vertices -/

/-- The rational numbers as a field for the charts, with `θ = 0`. -/
def rational : Fld where
  r0 := 0
  r1 := 0
  r2 := 0
  k := 3
  corners := [(1, 0, 0)]

theorem rational_is : rational.Is 0 where
  eq := by simp [rational]
  pos a b c H := by simpa [rational] using H
  k0 := by decide
  k1 := by decide
  k2 := by decide

end Compact.Field

end
