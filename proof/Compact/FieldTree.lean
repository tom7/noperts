module

public import Compact.FieldLeaf
public import Compact.LocalTree

@[expose] public section

/-!
# The tree of a chart over a number field is correct

`noPassage_of_test`: if the test of a chart succeeds, then no pose of its root box is a passage, except perhaps those at the lower end of `s` and those in the regions that are treated
elsewhere. This says nothing about fits with contact.

The trees are packed into numbers, as in `LocalPack.lean`: `Chart.ok_of_check`.
-/

namespace Compact.Field

open Compact.Local

namespace Chart

variable {θ : ℝ} {C : Chart}

/-- The point is in the box, and not at the lower end of `s`. -/
def In3 (den : V5 ℕ) (lo hi : V5 ℤ) (x : V5 ℝ) : Prop := In den lo hi x ∧ lo.x0 < den.x0 * x.x0

theorem In3.split {den : V5 ℕ} {lo hi : V5 ℤ} {x : V5 ℝ} (h : In3 den lo hi x) (i : ℕ) (m : ℤ) : In3 den lo (hi.put i m) x ∨ In3 den (lo.put i m) hi x := by
  set j : Fin 5 := ⟨min i 4, by omega⟩ with hj
  have hj' : ∀ k : Fin 5, min i 4 = (k : ℕ) → k = j := fun k hk => Fin.ext (by rw [hj, ← hk])
  rcases le_or_gt ((den.at j : ℝ) * x.at j) m with h1 | h1
  · left
    refine ⟨fun k => ⟨(h.1 k).1, ?_⟩, ?_⟩
    · rw [at_put]; split_ifs with hk
      · rw [hj' k hk]; exact h1
      · exact (h.1 k).2
    · exact h.2
  · right
    refine ⟨fun k => ⟨?_, (h.1 k).2⟩, ?_⟩
    · rw [at_put]; split_ifs with hk
      · rw [hj' k hk]; exact h1.le
      · exact (h.1 k).1
    · have := at_put lo i m 0
      change (lo.put i m).x0 = _ at this
      rw [this]; split_ifs with hk
      · rw [← hj' 0 hk] at h1; exact h1
      · exact h.2

/-- The conditions of the region are true. -/
def InRegion (θ : ℝ) (R : List (List FTerm)) (x : V5 ℝ) : Prop := ∀ p ∈ R, 0 ≤ evR θ x p

theorem allP_iff {p : List FTerm → Bool} : ∀ {L : List (List FTerm)}, allP p L = true → ∀ l ∈ L, p l = true
  | [], _, _, h => absurd h List.not_mem_nil
  | l :: L, h, l', h' => by
    simp only [allP, Bool.and_eq_true] at h
    rcases List.mem_cons.mp h' with rfl | h'
    · exact h.1
    · exact allP_iff h.2 _ h'

theorem allR_iff {p : List FTerm → Bool} : ∀ {L : List (List (List FTerm))}, allR p L = true → ∀ l ∈ L, allP p l = true
  | [], _, _, h => absurd h List.not_mem_nil
  | l :: L, h, l', h' => by
    simp only [allR, Bool.and_eq_true] at h
    rcases List.mem_cons.mp h' with rfl | h'
    · exact h.1
    · exact allR_iff h.2 _ h'

theorem region_mem : ∀ {k : ℕ} {L : List (List (List FTerm))} {R : List (List FTerm)}, region k L = some R → R ∈ L
  | 0, _ :: _, _, h => Option.some.inj h ▸ List.mem_cons_self
  | _ + 1, _ :: _, _, h => List.mem_cons_of_mem _ (region_mem h)

variable (hF : C.F.Is θ) (hC : C.Good)
include hF hC

theorem skip_inRegion {lo hi : V5 ℤ} (hl : InB C.B lo) (hh : InB C.B hi) {x : V5 ℝ} (hx : In C.den lo hi x) : ∀ {R : List (List FTerm)}, allP (degs C.dr) R = true →
    C.skipOk R (pts lo hi (ys C.br C.dr)) (wts C.den (ys C.br C.dr)) = true → InRegion θ R x
  | [], _, _ => fun _ h => absurd h List.not_mem_nil
  | p :: R, hd, h => by
    simp only [allP, skipOk, Bool.and_eq_true] at hd h
    refine List.forall_mem_cons.mpr ⟨?_, skip_inRegion hl hh hx hd.2 h.2⟩
    exact closed_of_half (cts_evR p) hC.den
      (fun x hx => Rp.nonneg (K := ctx hC hl hh C.br C.dr hx) hF hC.br (Deg.le_refl _) rfl (Rp.evP hd.1) (Ctx.m_eq (K := ctx hC hl hh C.br C.dr hx) _) h.1) hx

theorem run_noPassage {x : V5 ℝ} (hs : 0 < x.x0) (hcell : ∀ m ∈ C.mir, 0 ≤ mon x C.dv ∧ 0 ≤ gR (Pt.val θ m) (C.nR θ x) (C.qR θ x) (C.uR θ x)) :
    ∀ (T : Tree) {lo hi : V5 ℤ}, InB C.B lo → InB C.B hi → C.run T lo hi = true → In3 C.den lo hi x →
      (∃ R ∈ C.regs, InRegion θ R x) ∨ ¬ Passage (C.verts θ) (C.nR θ x) (C.qR θ x) (C.uR θ x)
  | .split i l r, lo, hi, hl, hh, h, hx => by
    simp only [run, Bool.and_eq_true] at h
    obtain ⟨b1, b2⟩ := hl.put hh i
    rcases hx.split i (Local.mid (lo.at i) (hi.at i)) with h1 | h1
    · exact run_noPassage hs hcell l hl b2 h.1 h1
    · exact run_noPassage hs hcell r b1 hh h.2 h1
  | .leaf .., lo, hi, hl, hh, h, hx => .inr (leaf_noPassage hF hC hl hh h hx.1 hx.2 hs hcell)
  | .skip k, lo, hi, hl, hh, h, hx => by
    rw [run] at h
    split at h
    · exact absurd h (by simp)
    · next R hR =>
      have := region_mem hR
      exact .inl ⟨R, this, skip_inRegion hF hC hl hh hx.1 (allR_iff hC.regs R this) h⟩

omit hC in
/-- **The chart is correct.** -/
theorem noPassage_of_test {lo hi : V5 ℤ} (h : C.Ok lo hi) {x : V5 ℝ} (hx : In C.den lo hi x) (h0 : lo.x0 < C.den.x0 * x.x0) (hs : 0 < x.x0)
    (hcell : ∀ m ∈ C.mir, 0 ≤ mon x C.dv ∧ 0 ≤ gR (Pt.val θ m) (C.nR θ x) (C.qR θ x) (C.uR θ x)) :
    (∃ R ∈ C.regs, InRegion θ R x) ∨ ¬ Passage (C.verts θ) (C.nR θ x) (C.qR θ x) (C.uR θ x) := by
  obtain ⟨T, h⟩ := h
  unfold test at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  exact run_noPassage hF (.of_good h1) hs hcell T (InB.of_inB h2) (InB.of_inB h3) h4 ⟨hx, h0⟩

end Chart

/-! ### Packed trees -/

section
variable {α : Type}

/-- A leaf: the width of the numbers in the contacts, the numbers of binary digits divided by 8, the width of the vector `g` and the vector, the multipliers if there are any, the
contacts for `n` powers of `s`. A vertex has as many digits as `M` needs. -/
def rdLeaf (M n : Nat) (mir : Bool) (D : Nat) (k : Tree → Nat → α) : α :=
  let w := Nat.mod D 32
  let b := Nat.mul 8 (Nat.mod (Nat.div D 32) 256)
  let bs := Nat.mul 8 (Nat.mod (Nat.div D 8192) 256)
  let v := Nat.mod (Nat.div D 2097152) 32
  let V := Nat.pow 2 v
  let G := Nat.div D 67108864
  let D := Nat.div G (Nat.mul V (Nat.mul V V))
  match mir with
  | false => rdLists M w n D fun L D' => k (.leaf b bs (num v G) (num v (Nat.div G V)) (num v (Nat.div G (Nat.mul V V))) 0 0 L) D'
  | true => rdLists M w n (Nat.div D 4294967296) fun L D' =>
    k (.leaf b bs (num v G) (num v (Nat.div G V)) (num v (Nat.div G (Nat.mul V V))) (Nat.mod D 65536) (Nat.mod (Nat.div D 65536) 65536) L) D'

/-- A tree of depth less than `f`. The first digit is the number of the variable of a split, or 5 for a region, or 6 for a leaf. -/
def rdTree (M n : Nat) (mir : Bool) : Nat → Nat → (Tree → Nat → α) → α
  | 0, D, k => k (.skip 0) D
  | .succ f, D, k =>
    match Nat.mod D 8 with
    | 5 => k (.skip (Nat.mod (Nat.div D 8) 8)) (Nat.div D 64)
    | 6 => rdLeaf M n mir (Nat.div D 8) k
    | i => rdTree M n mir f (Nat.div D 8) fun l D => rdTree M n mir f D fun r D => k (.split i l r) D

theorem rdLeaf_true {M n D : Nat} {mir : Bool} {k : Tree → Nat → Bool} (h : rdLeaf M n mir D k = true) : ∃ T D', k T D' = true := by
  unfold rdLeaf at h
  dsimp only at h
  split at h <;> exact let ⟨_, _, h⟩ := rdLists_true h; ⟨_, _, h⟩

theorem rdTree_true {M n : Nat} {mir : Bool} : ∀ {f D : Nat} {k : Tree → Nat → Bool}, rdTree M n mir f D k = true → ∃ T D', k T D' = true
  | 0, _, _, h => ⟨_, _, h⟩
  | .succ _, _, _, h => by
    unfold rdTree at h
    split at h
    · exact ⟨_, _, h⟩
    · exact rdLeaf_true h
    · exact let ⟨_, _, h⟩ := rdTree_true h; let ⟨_, _, h⟩ := rdTree_true h; ⟨_, _, h⟩

/-- The test for a chart with a packed tree. -/
def Chart.check (C : Chart) (lo hi : V5 Int) (D : Nat) : Bool :=
  rdTree (Nat.pow 2 (Nat.succ (Nat.log2 (Nat.sub C.vs.length 1)))) (Nat.succ C.E) C.mir.isSome 32 D fun T _ => C.test lo hi T

theorem Chart.ok_of_check {C : Chart} {lo hi : V5 Int} (D : Nat) (h : C.check lo hi D = true) : C.Ok lo hi := let ⟨T, _, h⟩ := rdTree_true h; ⟨T, h⟩

end

/-! ### The tribonacci constant -/

/-- The field of the snub cube: `θ³ = 1 + θ + θ²`. -/
def tribonacci : Fld where
  r0 := 1
  r1 := 1
  r2 := 1
  k := 7
  corners := [(10000, 18293, 33730), (10000, 18593, 33730), (10000, 18293, 34030)]

theorem tribonacci_is {θ : ℝ} (h : θ ^ 3 = θ ^ 2 + θ + 1) : tribonacci.Is θ where
  eq := by simp only [tribonacci]; push_cast; linarith
  pos a b c H := by
    simp only [tribonacci, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at H
    push_cast at H
    obtain ⟨h0, h1, h2⟩ := H
    have l : 1.8392 < θ := by nlinarith [sq_nonneg θ, sq_nonneg (θ + 1), sq_nonneg (θ - 1.8392)]
    have u : θ < 1.8393 := by nlinarith [sq_nonneg θ, sq_nonneg (θ + 1), sq_nonneg (θ - 1.8393)]
    -- `(1, θ, θ²)` is a combination of the corners, with weights that are at least 0.3
    have t1 : 3.3825 < θ ^ 2 := by nlinarith
    have t2 : θ ^ 2 < 3.3831 := by nlinarith
    have w1 : 0 ≤ (θ - 1.8293) / 0.03 := by apply div_nonneg <;> linarith
    have w2 : 0 ≤ (θ ^ 2 - 3.373) / 0.03 := by apply div_nonneg <;> linarith
    have w0 : 0 ≤ 1 - (θ - 1.8293) / 0.03 - (θ ^ 2 - 3.373) / 0.03 := by
      rw [sub_sub, ← add_div, sub_nonneg, div_le_one (by norm_num)]; linarith
    have := add_nonneg (add_nonneg (mul_nonneg w0 h0) (mul_nonneg w1 h1)) (mul_nonneg w2 h2)
    refine nonneg_of_mul_nonneg_right (b := a + b * θ + c * θ ^ 2) (a := 10000) (this.trans_eq ?_) (by norm_num)
    ring
  k0 := by decide
  k1 := by decide
  k2 := by decide

/-- The field of the golden ratio. The equation is that of `θ² = 1 + θ`, times `θ + 1`; the corners are in the plane where `θ² = 1 + θ`. -/
def golden : Fld where
  r0 := 1
  r1 := 2
  r2 := 0
  k := 7
  corners := [(1000, 1608, 2608), (1000, 1628, 2628)]

theorem golden_is {θ : ℝ} (h : θ ^ 2 = θ + 1) (h1 : 0 < θ) : golden.Is θ where
  eq := by simp only [golden]; push_cast; linear_combination (θ + 1) * h
  pos a b c H := by
    simp only [golden, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at H
    push_cast at H
    obtain ⟨h2, h3⟩ := H
    have l : 1.608 < θ := by nlinarith
    have u : θ < 1.628 := by nlinarith
    have := add_nonneg (mul_nonneg (sub_nonneg.mpr u.le) h2) (mul_nonneg (sub_nonneg.mpr l.le) h3)
    refine nonneg_of_mul_nonneg_right (b := a + b * θ + c * θ ^ 2) (a := 20) (this.trans_eq ?_) (by norm_num)
    rw [h]; ring
  k0 := by decide
  k1 := by decide
  k2 := by decide

end Compact.Field

end
