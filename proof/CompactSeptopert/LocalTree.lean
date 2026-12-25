module

public import CompactSeptopert.LocalLeaf

@[expose] public section

/-!
# The tree of a local chart is correct

`good_of_test`: if the test of a chart succeeds, then all poses of its root box that are in the chamber and in the cell and have `s > 0` are not passages.
-/

namespace CompactSeptopert.Local

theorem at_put {α : Type} (v : V5 α) (i : ℕ) (a : α) (j : Fin 5) : (v.put i a).at j = if min i 4 = (j : ℕ) then a else v.at j := by
  rcases i with _ | _ | _ | _ | i
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl
  · have : min (i + 1 + 1 + 1 + 1) 4 = 4 := by omega
    rw [this]; fin_cases j <;> rfl

theorem at_min {α : Type} (v : V5 α) (i : ℕ) : v.at i = v.at (min i 4) := by
  rcases i with _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · have : min (i + 1 + 1 + 1 + 1) 4 = 4 := by omega
    rw [this]; rfl

theorem InB.put {B : V5 ℕ} {v w : V5 ℤ} (hv : InB B v) (hw : InB B w) (i : ℕ) : InB B (v.put i (mid (v.at i) (w.at i))) ∧ InB B (w.put i (mid (v.at i) (w.at i))) := by
  have h : ∀ j : Fin 5, min i 4 = (j : ℕ) → (mid (v.at i) (w.at i)).natAbs ≤ B.at j := by
    intro j hj
    have h1 := hv j
    have h2 := hw j
    rw [← hj, ← at_min] at h1 h2
    rw [← hj]
    show ((v.at i + w.at i) / 2).natAbs ≤ _
    omega
  constructor <;> intro j <;> rw [at_put] <;> split_ifs with h' <;> first | exact h j h' | exact hv j | exact hw j

/-- The point is in the box; it is at an upper end only if this is an upper end of the root box `R`. -/
def In2 (den : V5 ℕ) (R lo hi : V5 ℤ) (x : V5 ℝ) : Prop :=
  In den lo hi x ∧ ∀ i : Fin 5, (den.at i : ℝ) * x.at i = hi.at i → hi.at i = R.at i

theorem In2.split {den : V5 ℕ} {R lo hi : V5 ℤ} {x : V5 ℝ} (h : In2 den R lo hi x) (i : ℕ) (m : ℤ) :
    In2 den R lo (hi.put i m) x ∨ In2 den R (lo.put i m) hi x := by
  set j : Fin 5 := ⟨min i 4, by omega⟩ with hj
  have hj' : ∀ k : Fin 5, min i 4 = (k : ℕ) → k = j := fun k hk => Fin.ext (by rw [hj, ← hk])
  rcases lt_or_ge ((den.at j : ℝ) * x.at j) m with h1 | h1
  · left
    refine ⟨fun k => ⟨(h.1 k).1, ?_⟩, fun k => ?_⟩
    · rw [at_put]; split_ifs with hk
      · rw [hj' k hk]; exact h1.le
      · exact (h.1 k).2
    · rw [at_put]; split_ifs with hk
      · intro e; rw [hj' k hk] at e; exact absurd e h1.ne
      · exact h.2 k
  · right
    refine ⟨fun k => ⟨?_, (h.1 k).2⟩, h.2⟩
    rw [at_put]; split_ifs with hk
    · rw [hj' k hk]; exact h1
    · exact (h.1 k).1

/-! ### Outside the chamber -/

theorem intLt_iff {x y : ℤ} (h : intLt x y = true) : x < y := by
  unfold intLt at h
  have e : Int.sub y x = y - x := rfl
  rw [e] at h
  split at h
  · next n hn =>
    have : 0 < n := by simpa [Nat.blt_eq] using h
    have : (0 : ℤ) < y - x := by rw [hn]; exact Int.natCast_pos.mpr this
    omega
  · exact absurd h (by simp)

/-- A larger `x_i` makes the sum larger. -/
theorem linIn_iff {i : Fin 5} {x x' : V5 ℝ} (h1 : ∀ j : Fin 5, j ≠ i → x.at j = x'.at j) (h2 : x.at i < x'.at i) :
    ∀ {l : List STerm} {b : Bool}, linIn i b l = true → evSR x l ≤ evSR x' l ∧ (b = false → evSR x l < evSR x' l)
  | [], b, h => ⟨le_rfl, fun hb => by rw [linIn, hb] at h; exact absurd h (by simp)⟩
  | t :: l, b, h => by
    rw [linIn] at h
    split at h
    · next h0 =>
      obtain ⟨a, c⟩ := linIn_iff h1 h2 h
      have e : mon x t.e = mon x' t.e := by
        have k := fun j hj => h1 j hj
        have e0 := h1 0; have e1 := h1 1; have e2 := h1 2; have e3 := h1 3; have e4 := h1 4
        unfold mon
        fin_cases i
        · have h0 : t.e.x0 = 0 := h0
          rw [h0, show x.x1 = x'.x1 from e1 (by decide), show x.x2 = x'.x2 from e2 (by decide), show x.x3 = x'.x3 from e3 (by decide),
            show x.x4 = x'.x4 from e4 (by decide), pow_zero, pow_zero]
        · have h0 : t.e.x1 = 0 := h0
          rw [h0, show x.x0 = x'.x0 from e0 (by decide), show x.x2 = x'.x2 from e2 (by decide), show x.x3 = x'.x3 from e3 (by decide),
            show x.x4 = x'.x4 from e4 (by decide), pow_zero, pow_zero]
        · have h0 : t.e.x2 = 0 := h0
          rw [h0, show x.x0 = x'.x0 from e0 (by decide), show x.x1 = x'.x1 from e1 (by decide), show x.x3 = x'.x3 from e3 (by decide),
            show x.x4 = x'.x4 from e4 (by decide), pow_zero, pow_zero]
        · have h0 : t.e.x3 = 0 := h0
          rw [h0, show x.x0 = x'.x0 from e0 (by decide), show x.x1 = x'.x1 from e1 (by decide), show x.x2 = x'.x2 from e2 (by decide),
            show x.x4 = x'.x4 from e4 (by decide), pow_zero, pow_zero]
        · have h0 : t.e.x4 = 0 := h0
          rw [h0, show x.x0 = x'.x0 from e0 (by decide), show x.x1 = x'.x1 from e1 (by decide), show x.x2 = x'.x2 from e2 (by decide),
            show x.x3 = x'.x3 from e3 (by decide), pow_zero, pow_zero]
      rw [evSR, evSR, e]
      exact ⟨by linarith, fun hb => by linarith [c hb]⟩
    · next n h0 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h3, h4, h5⟩ := h
      obtain ⟨a, -⟩ := linIn_iff h1 h2 h5
      have hc : (0 : ℝ) < t.c := by exact_mod_cast intLt_iff h4
      have h3 : t.e.x0 + (t.e.x1 + (t.e.x2 + (t.e.x3 + t.e.x4))) = 1 := Nat.eq_of_beq_eq_true h3
      have e : mon x t.e < mon x' t.e := by
        unfold mon
        fin_cases i
        · have h0 : t.e.x0 = n + 1 := h0
          have h2 : x.x0 < x'.x0 := h2
          rw [show t.e.x0 = 1 by omega, show t.e.x1 = 0 by omega, show t.e.x2 = 0 by omega, show t.e.x3 = 0 by omega, show t.e.x4 = 0 by omega]; simpa
        · have h0 : t.e.x1 = n + 1 := h0
          have h2 : x.x1 < x'.x1 := h2
          rw [show t.e.x0 = 0 by omega, show t.e.x1 = 1 by omega, show t.e.x2 = 0 by omega, show t.e.x3 = 0 by omega, show t.e.x4 = 0 by omega]; simpa
        · have h0 : t.e.x2 = n + 1 := h0
          have h2 : x.x2 < x'.x2 := h2
          rw [show t.e.x0 = 0 by omega, show t.e.x1 = 0 by omega, show t.e.x2 = 1 by omega, show t.e.x3 = 0 by omega, show t.e.x4 = 0 by omega]; simpa
        · have h0 : t.e.x3 = n + 1 := h0
          have h2 : x.x3 < x'.x3 := h2
          rw [show t.e.x0 = 0 by omega, show t.e.x1 = 0 by omega, show t.e.x2 = 0 by omega, show t.e.x3 = 1 by omega, show t.e.x4 = 0 by omega]; simpa
        · have h0 : t.e.x4 = n + 1 := h0
          have h2 : x.x4 < x'.x4 := h2
          rw [show t.e.x0 = 0 by omega, show t.e.x1 = 0 by omega, show t.e.x2 = 0 by omega, show t.e.x3 = 0 by omega, show t.e.x4 = 1 by omega]; simpa
      have := mul_lt_mul_of_pos_left e hc
      rw [evSR, evSR]
      exact ⟨by linarith, fun _ => by linarith⟩

theorem linIn_min (i : ℕ) : ∀ (l : List STerm) (b : Bool), linIn i b l = linIn (min i 4) b l
  | [], _ => rfl
  | t :: l, b => by rw [linIn, linIn, ← at_min, linIn_min i l, linIn_min i l]

theorem nth_mem : ∀ (k : ℕ) (L : List (List STerm)), nth k L = [] ∨ nth k L ∈ L
  | _, [] => Or.inl (by cases ‹ℕ› <;> rfl)
  | 0, _ :: _ => Or.inr List.mem_cons_self
  | k + 1, _ :: L => (nth_mem k L).imp id (List.mem_cons_of_mem _)

theorem out_false {C : Chart} (hC : C.Good) {R lo hi : V5 ℤ} (hl : InB C.B lo) (hh : InB C.B hi) {k i : ℕ}
    (h : outOk C (nth k C.cham) i (intLt (hi.at i) (R.at i)) (pts lo hi (ys C.bc C.dc)) (wts C.den (ys C.bc C.dc)) = true)
    {x : V5 ℝ} (hx : In2 C.den R lo hi x) (hch : ∀ l ∈ C.cham, 0 ≤ evSR x l) : False := by
  unfold outOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hm : nth k C.cham ∈ C.cham := by
    rcases nth_mem k C.cham with h | h
    · rw [h] at h2; exact absurd h2 (by simp [linIn])
    · exact h
  set l := nth k C.cham
  obtain ⟨g1, g2⟩ := hC.cham l hm
  -- `l ≤ 0` in the box
  have hle : ∀ x, In C.den lo hi x → 0 ≤ -evSR x l := by
    intro x hx
    refine closed_of_half (F := fun x => -evSR x l) (fun x z => (cts_evSR l x z).neg) hC.den (fun x hx => ?_) hx
    have r := (Rep.evS (K := ctx hC hl hh C.bc C.dc hx) g1).neg
    exact Rep.nonneg (d' := C.dc) hC.bc0 (Deg.le_refl _) rfl r (by rw [Ctx.m_eq]; exact g2) h3
  set j : Fin 5 := ⟨min i 4, by omega⟩ with hj
  have hd : (0 : ℝ) < C.den.at j := by exact_mod_cast hC.den j
  have hlt : hi.at j < R.at j := by have := intLt_iff h1; rwa [at_min hi, at_min R] at this
  have hxj : (C.den.at j : ℝ) * x.at j < hi.at j := lt_of_le_of_ne (hx.1 j).2 fun e => absurd (hx.2 j e) hlt.ne
  set x' : V5 ℝ := x.put j (hi.at j / C.den.at j) with hx'
  have at' : ∀ m : Fin 5, x'.at m = if m = j then (hi.at j / C.den.at j : ℝ) else x.at m := by
    intro m
    have hjm : min (j : ℕ) 4 = j := by omega
    rw [hx', at_put, hjm]
    by_cases h : m = j
    · rw [h]; simp
    · rw [ite_eq_right h, ite_eq_right fun h' => h (Fin.ext h'.symm)]
  have hin : In C.den lo hi x' := by
    intro m
    rw [at']
    split_ifs with h
    · subst h
      have : (C.den.at j : ℝ) * (hi.at j / C.den.at j) = hi.at j := by field_simp
      rw [this]; exact ⟨(hx.1 j).1.trans (hx.1 j).2, le_rfl⟩
    · exact hx.1 m
  rw [linIn_min] at h2
  have key := (linIn_iff (i := j) (x := x) (x' := x') (fun m hm => by rw [at', ite_eq_right hm])
    (by rw [at', ite_eq_left rfl, lt_div_iff₀ hd]; linarith) h2).2 rfl
  have := hle x' hin
  have := hch l hm
  linarith

/-! ### The tree -/

theorem run_good {C : Chart} (hC : C.Good) (R : V5 ℤ) {x : V5 ℝ} (hs : 0 < x.x0) (hr : 0 ≤ x.x2 ^ C.r) (hn : C.nR x ≠ 0)
    (hch : ∀ l ∈ C.cham, 0 ≤ evSR x l) (hcell : Cell (C.nR x) C.q (C.uR x)) :
    ∀ (T : Tree) {lo hi : V5 ℤ}, InB C.B lo → InB C.B hi → run C R T lo hi = true → In2 C.den R lo hi x → Good (C.nR x) C.q (C.uR x)
  | .split i l r, lo, hi, hl, hh, h, hx => by
    simp only [run, Bool.and_eq_true] at h
    obtain ⟨b1, b2⟩ := hl.put hh i
    rcases hx.split i (mid (lo.at i) (hi.at i)) with h1 | h1
    · exact run_good hC R hs hr hn hch hcell l hl b2 h.1 h1
    · exact run_good hC R hs hr hn hch hcell r b1 hh h.2 h1
  | .leaf cb l0 l1 c, lo, hi, hl, hh, h, hx => leaf_good hC hl hh h hx.1 hs hr hn hcell
  | .out k i, lo, hi, hl, hh, h, hx => (out_false hC hl hh h hx hch).elim

/-- The chart is correct on the root box. -/
def Ok (C : Chart) (lo hi : V5 ℤ) : Prop := ∃ T, test C lo hi T = true

/-- **The chart is correct.** -/
theorem good_of_test {C : Chart} {lo hi : V5 ℤ} (h : Ok C lo hi) {x : V5 ℝ} (hx : In C.den lo hi x) (hs : 0 < x.x0) (hr : 0 ≤ x.x2 ^ C.r) (hn : C.nR x ≠ 0)
    (hch : ∀ l ∈ C.cham, 0 ≤ evSR x l) (hcell : Cell (C.nR x) C.q (C.uR x)) : Good (C.nR x) C.q (C.uR x) := by
  obtain ⟨T, h⟩ := h
  unfold test at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  exact run_good (Chart.Good.of_good h1) hi hs hr hn hch hcell T (InB.of_inB h2) (InB.of_inB h3) h4 ⟨hx, fun _ _ => rfl⟩

end CompactSeptopert.Local

end
