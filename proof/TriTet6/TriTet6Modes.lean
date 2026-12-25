module

public import TriTet6.TriTet6Heights
public import TriTet6.TriTet6Rows
public import TriTet6.TriTet6Long

/-!
# Five majority labels

The *mode* of a row is its majority label. At most one of the gaps between
neighbors is at least 1 in each group. So the middle labels `b`, `e` and `f` have
modes, and also at least one extreme label of each group. The mode of a middle
label is not the mode of any other label, and the extreme labels have at least
two modes. These are five modes, but a group has at most four labels. So one of `e`
and `f` has a mode in the group opposite to the mode of `b` (`exists_opposite`).
-/

@[expose] public section

namespace TriTet6

/-! ## Modes -/

/-- The properties of the modes `μ i` of the rows which are needed to select the
vertices. `Mt i` says that row `i` has more than half of its weight at `μ i`. The constant
in `mixed` is `4/3 * (841/392 - 3/4)`. -/
structure Modes (H : Fin 7 → ℝ) (Mt : Fin 7 → Prop) (μ : Fin 7 → Fin 7) : Prop where
  edge : ∀ i j, Same i j → i ≠ j → (H i - H j) ^ 2 < 1 →
    Mt i ∧ Mt j ∧ μ i ≠ μ j ∧ Same (μ i) (μ j)
  same : ∀ i j, Same i j → i ≠ j → Mt i → Mt j → μ i = μ j → 3 < (H i - H j) ^ 2
  mixed : ∀ i j, ¬ Same i j → Mt i → Mt j → μ i = μ j → 547/294 < (H i - H j) ^ 2

theorem Modes.neg {H : Fin 7 → ℝ} {Mt : Fin 7 → Prop} {μ : Fin 7 → Fin 7} (m : Modes H Mt μ) :
    Modes (fun i => -H i) Mt μ := by
  have e (i j) : (-H i - -H j) ^ 2 = (H i - H j) ^ 2 := by ring
  constructor <;> simp only [e]
  exacts [m.edge, m.same, m.mixed]

/-- Three points with distances above 1 do not fit into an interval of length 2. -/
theorem no_three {p q r : ℝ} (pq : 1 < (p - q) ^ 2) (pr : 1 < (p - r) ^ 2) (qr : 1 < (q - r) ^ 2)
    (pq' : (p - q) ^ 2 ≤ 4) (pr' : (p - r) ^ 2 ≤ 4) (qr' : (q - r) ^ 2 ≤ 4) : False := by
  have far {u v : ℝ} (h : 1 < (u - v) ^ 2) : u + 1 < v ∨ v + 1 < u := by
    rcases lt_abs.mp ((one_lt_sq_iff_one_lt_abs _).mp h) with h | h
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  have near {u v : ℝ} (h : (u - v) ^ 2 ≤ 4) : u ≤ v + 2 ∧ v ≤ u + 2 := by
    have := abs_le_of_sq_le_sq' (show (u - v) ^ 2 ≤ 2 ^ 2 by linarith) (by norm_num)
    constructor <;> linarith
  obtain ⟨a1, a2⟩ := near pq'
  obtain ⟨b1, b2⟩ := near pr'
  obtain ⟨c1, c2⟩ := near qr'
  rcases far pq with u | u <;> rcases far pr with v | v <;> rcases far qr with w | w <;> linarith

/-! ## Five modes -/

/-- A group has at most four labels. -/
theorem no_five (p q r s t : Fin 7) (pq : Same p q) (pr : Same p r) (ps : Same p s)
    (pt : Same p t) :
    p ≠ q → p ≠ r → q ≠ r → s ≠ p → s ≠ q → s ≠ r → t ≠ p → t ≠ q → t ≠ r → s = t := by
  unfold Same at *
  omega

variable {H : Fin 7 → ℝ} {Mt : Fin 7 → Prop} {μ : Fin 7 → Fin 7} {a b c d e f g : Fin 7}

/-- Neighbors with a short gap. -/
theorem Modes.lt_edge (M : Modes H Mt μ) {i j : Fin 7} (s : Same i j) (lt : H i < H j)
    (h : H j - H i < 1) : Mt i ∧ Mt j ∧ μ i ≠ μ j ∧ Same (μ i) (μ j) :=
  M.edge i j s (fun e => lt.ne (congrArg H e)) (by nlinarith)

/-- The middle labels always have modes. -/
theorem middle_modes (S : Sorted H a b c d e f g) (M : Modes H Mt μ) : Mt b ∧ Mt e ∧ Mt f := by
  have h := S.heights
  obtain ⟨s1, s2, s3, -⟩ := h.short
  exact ⟨s1.elim (fun x => (M.lt_edge S.sab h.ab x).2.1) (fun x => (M.lt_edge S.sbc h.bc x).1),
    s2.elim (fun x => (M.lt_edge S.sde h.de x).2.1) (fun x => (M.lt_edge S.sef h.ef x).1),
    s3.elim (fun x => (M.lt_edge S.sef h.ef x).2.1) (fun x => (M.lt_edge S.sfg h.fg x).1)⟩

/-- The mode of a middle label is not a mode of the lower labels. The statement
for the upper labels follows by negation. -/
theorem middle_ne (S : Sorted H a b c d e f g) (M : Modes H Mt μ) :
    (Mt a → μ a ≠ μ b ∧ μ a ≠ μ e ∧ μ a ≠ μ f) ∧ (Mt d → μ d ≠ μ b ∧ μ d ≠ μ e) ∧
      (Mt g → μ g ≠ μ e) ∧ μ b ≠ μ e ∧ μ e ≠ μ f := by
  have h := S.heights
  obtain ⟨mb, me, mf⟩ := middle_modes S M
  obtain ⟨x1, x2, x3, x4⟩ := h.middle_same
  obtain ⟨y1, y2, y3, y4⟩ := h.middle_mixed
  have ne {i j : Fin 7} (lt : H i < H j) : i ≠ j := fun e => lt.ne (congrArg H e)
  have obe := S.opp
  have obf : ¬ Same b f := fun o => obe (o.trans S.sef.symm)
  have obd : ¬ Same b d := fun o => obe (o.trans S.sde)
  have oae : ¬ Same a e := fun o => obe (S.sab.symm.trans o)
  have oaf : ¬ Same a f := fun o => obf (S.sab.symm.trans o)
  refine ⟨fun ma => ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩, fun md => ⟨fun q => ?_, fun q => ?_⟩,
    fun mg q => ?_, fun q => ?_, fun q => ?_⟩
  · linarith [M.same a b S.sab (ne h.ab) ma mb q, sub_sq_comm (H a) (H b)]
  · linarith [M.mixed a e oae ma me q]
  · linarith [M.mixed a f oaf ma mf q]
  · linarith [M.mixed b d obd mb md q.symm]
  · linarith [M.same d e S.sde (ne h.de) md me q, sub_sq_comm (H d) (H e)]
  · linarith [M.same g e (S.sef.trans S.sfg).symm (ne (h.ef.trans h.fg)).symm mg me q]
  · linarith [M.mixed b e obe mb me q]
  · linarith [M.same e f S.sef (ne h.ef) me mf q, sub_sq_comm (H e) (H f)]

/-- One of the middle labels of the tetrahedron has a mode in the group
opposite to the mode of `b`. -/
theorem exists_opposite (S : Sorted H a b c d e f g) (M : Modes H Mt μ) :
    ¬ Same (μ b) (μ e) ∨ ¬ Same (μ b) (μ f) := by
  by_contra! w
  obtain ⟨be, bf⟩ := w
  have h := S.heights
  obtain ⟨a1, d1, g1, ne1, ne2⟩ := middle_ne S M
  obtain ⟨c1, g2, d2, ne3, -⟩ := middle_ne S.neg M.neg
  -- All extreme labels with modes have the same one.
  have key {u v : Fin 7} (mu : Same (μ b) (μ u) ∧ μ u ≠ μ b ∧ μ u ≠ μ e ∧ μ u ≠ μ f)
      (mv : Same (μ b) (μ v) ∧ μ v ≠ μ b ∧ μ v ≠ μ e ∧ μ v ≠ μ f) : μ u = μ v :=
    no_five _ _ _ _ _ be bf mu.1 mv.1 ne1 ne3 ne2 mu.2.1 mu.2.2.1 mu.2.2.2 mv.2.1 mv.2.2.1
      mv.2.2.2
  have pa (x : H b - H a < 1) : Mt a ∧ Same (μ b) (μ a) ∧ μ a ≠ μ b ∧ μ a ≠ μ e ∧ μ a ≠ μ f := by
    have m := M.lt_edge S.sab h.ab x
    exact ⟨m.1, m.2.2.2.symm, a1 m.1⟩
  have pc (y : H c - H b < 1) : Mt c ∧ Same (μ b) (μ c) ∧ μ c ≠ μ b ∧ μ c ≠ μ e ∧ μ c ≠ μ f := by
    have m := M.lt_edge S.sbc h.bc y
    have k := c1 m.2.1
    exact ⟨m.2.1, m.2.2.2, k.1, k.2.2, k.2.1⟩
  have pd (l : H e - H d < 1) : Mt d ∧ Same (μ b) (μ d) ∧ μ d ≠ μ b ∧ μ d ≠ μ e ∧ μ d ≠ μ f := by
    have m := M.lt_edge S.sde h.de l
    exact ⟨m.1, be.trans m.2.2.2.symm, (d1 m.1).1, (d1 m.1).2, d2 m.1⟩
  have pg (r : H g - H f < 1) : Mt g ∧ Same (μ b) (μ g) ∧ μ g ≠ μ b ∧ μ g ≠ μ e ∧ μ g ≠ μ f := by
    have m := M.lt_edge S.sfg h.fg r
    exact ⟨m.2.1, bf.trans m.2.2.2, (g2 m.2.1).1, g1 m.2.1, (g2 m.2.1).2⟩
  have oad : ¬ Same a d := fun o => S.opp (S.sab.symm.trans (o.trans S.sde))
  have oag : ¬ Same a g := fun o => S.opp (S.sab.symm.trans (o.trans (S.sef.trans S.sfg).symm))
  have ocd : ¬ Same c d := fun o => S.opp (S.sbc.trans (o.trans S.sde))
  have ocg : ¬ Same c g := fun o => S.opp (S.sbc.trans (o.trans (S.sef.trans S.sfg).symm))
  have sac := S.sab.trans S.sbc
  have sdg := S.sde.trans (S.sef.trans S.sfg)
  have nac : a ≠ c := fun e => (h.ab.trans h.bc).ne (congrArg H e)
  have ndg : d ≠ g := fun e => (h.de.trans (h.ef.trans h.fg)).ne (congrArg H e)
  obtain ⟨r1, r2, r3, r4⟩ := h.range
  obtain ⟨-, -, r5, r6⟩ := h.neg.range
  rw [neg_sub_neg, sub_sq_comm] at r5 r6
  have same {i j : Fin 7} (s : Same i j) (ne : i ≠ j) (mi : Mt i) (mj : Mt j) (q : μ i = μ j) :
      1 < (H i - H j) ^ 2 := by linarith [M.same i j s ne mi mj q]
  have mixed {i j : Fin 7} (s : ¬ Same i j) (mi : Mt i) (mj : Mt j) (q : μ i = μ j) :
      1 < (H i - H j) ^ 2 := by linarith [M.mixed i j s mi mj q]
  obtain ⟨s1, -, -, s2⟩ := h.short
  by_cases x : H b - H a < 1 <;> by_cases y : H c - H b < 1 <;> by_cases l : H e - H d < 1 <;>
    by_cases r : H g - H f < 1
  all_goals try first
    | exact absurd s1 (not_or.mpr ⟨x, y⟩)
    | exact absurd s2 (not_or.mpr ⟨l, r⟩)
  -- Three extreme labels with modes, first `a, c, d` or `a, c, g`.
  iterate 2
    obtain ⟨ma, qa⟩ := pa x
    obtain ⟨mc, qc⟩ := pc y
    obtain ⟨md, qd⟩ := pd l
    exact no_three (same sac nac ma mc (key qa qc)) (mixed oad ma md (key qa qd))
      (mixed ocd mc md (key qc qd)) r1 r3 r6
  · obtain ⟨ma, qa⟩ := pa x
    obtain ⟨mc, qc⟩ := pc y
    obtain ⟨mg, qg⟩ := pg r
    exact no_three (same sac nac ma mc (key qa qc)) (mixed oag ma mg (key qa qg))
      (mixed ocg mc mg (key qc qg)) r1 r4 r5
  · obtain ⟨ma, qa⟩ := pa x
    obtain ⟨md, qd⟩ := pd l
    obtain ⟨mg, qg⟩ := pg r
    exact no_three (mixed oad ma md (key qa qd)) (mixed oag ma mg (key qa qg))
      (same sdg ndg md mg (key qd qg)) r3 r4 r2
  · -- Two extreme labels with modes, here `a` and `d`.
    obtain ⟨ma, qa⟩ := pa x
    obtain ⟨md, qd⟩ := pd l
    linarith [M.mixed a d oad ma md (key qa qd), h.lowest_lowest (not_lt.mp y) (not_lt.mp r)]
  · obtain ⟨ma, qa⟩ := pa x
    obtain ⟨mg, qg⟩ := pg r
    linarith [M.mixed a g oag ma mg (key qa qg), h.lowest_highest (not_lt.mp y) (not_lt.mp l)]
  · obtain ⟨mc, qc⟩ := pc y
    obtain ⟨md, qd⟩ := pd l
    obtain ⟨mg, qg⟩ := pg r
    exact no_three (mixed ocd mc md (key qc qd)) (mixed ocg mc mg (key qc qg))
      (same sdg ndg md mg (key qd qg)) r6 r5 r2
  · obtain ⟨mc, qc⟩ := pc y
    obtain ⟨md, qd⟩ := pd l
    have k := h.neg.lowest_highest (by linarith) (by linarith)
    rw [neg_sub_neg, sub_sq_comm] at k
    linarith [M.mixed c d ocd mc md (key qc qd)]
  · obtain ⟨mc, qc⟩ := pc y
    obtain ⟨mg, qg⟩ := pg r
    have k := h.neg.lowest_lowest (by linarith) (by linarith)
    rw [neg_sub_neg, sub_sq_comm] at k
    linarith [M.mixed c g ocg mc mg (key qc qg)]

/-! ## The modes of a passage -/

open scoped Matrix in
/-- The inequality `edge_le` for the scaled heights. -/
theorem edge_scaled {R S : Matrix (Fin 6) (Fin 6) ℝ} (K : Coupling R S) (hR : Rᵀ * R = 1)
    (hS : Sᵀ * S = 1) {s : ℝ} (hs : s ^ 2 = 4/3) (i j : Fin 7) :
    ‖vertex i - vertex j‖ ^ 2 - 3/4 * (s * height (R 5) i - s * height (R 5) j) ^ 2 ≤
      ‖mean (K.a i) - mean (K.a j)‖ ^ 2 := by
  have e : 3/4 * (s * height (R 5) i - s * height (R 5) j) ^ 2 =
      (height (R 5) i - height (R 5) j) ^ 2 := by
    linear_combination 3/4 * (height (R 5) i - height (R 5) j) ^ 2 * hs
  rw [e]
  exact edge_le K hR hS i j

theorem mode_unique {w : Fin 7 → ℝ} (hw : Row w) {i j : Fin 7} (hi : 1/2 < w i)
    (hj : 1/2 < w j) : i = j := by
  by_contra ne
  have h := Finset.add_le_sum (s := Finset.univ) (fun l _ => hw.nonneg l) (Finset.mem_univ i)
    (Finset.mem_univ j) ne
  rw [hw.tot] at h
  linarith

open scoped Matrix in
/-- The label with the largest weight as the mode. The last part bounds the
misses of two rows with a long difference. -/
theorem exists_modes {R S : Matrix (Fin 6) (Fin 6) ℝ} (K : Coupling R S) (hR : Rᵀ * R = 1)
    (hS : Sᵀ * S = 1) {s : ℝ} (hs : s ^ 2 = 4/3) : ∃ μ : Fin 7 → Fin 7,
      Modes (fun i => s * height (R 5) i) (fun i => 1/2 < K.a i (μ i)) μ ∧
      ∀ i j, Same i j → i ≠ j → (s * height (R 5) i - s * height (R 5) j) ^ 2 < 1 →
        ‖mean (K.a i) - mean (K.a j)‖ ^ 2 ≤
          3 - 3/2 * ((1 - K.a i (μ i)) + (1 - K.a j (μ j))) := by
  choose μ hμ using fun i => Finite.exists_max (K.a i)
  have low := edge_scaled K hR hS hs
  have edge (i j) (sm : Same i j) (ne : i ≠ j)
      (g : (s * height (R 5) i - s * height (R 5) j) ^ 2 < 1) :
      (1/2 < K.a i (μ i) ∧ 1/2 < K.a j (μ j) ∧ μ i ≠ μ j ∧ Same (μ i) (μ j)) ∧
        ‖mean (K.a i) - mean (K.a j)‖ ^ 2 ≤
          3 - 3/2 * ((1 - K.a i (μ i)) + (1 - K.a j (μ j))) := by
    have l := low i j
    rw [dist_same ne sm] at l
    obtain ⟨I, J, IJ, sIJ, half, bound⟩ := long_edge (K.row i) (K.row j) (by linarith)
    have xI : 1/2 < K.a i I := by linarith [(K.row j).le_one J]
    have yJ : 1/2 < K.a j J := by linarith [(K.row i).le_one I]
    have xi := xI.trans_le (hμ i I)
    have yj := yJ.trans_le (hμ j J)
    rw [mode_unique (K.row i) xI xi, mode_unique (K.row j) yJ yj] at IJ sIJ bound
    exact ⟨⟨xi, yj, IJ, sIJ⟩, bound⟩
  refine ⟨μ, ⟨fun i j sm ne g => (edge i j sm ne g).1, fun i j sm ne mi mj q => ?_,
    fun i j op mi mj q => ?_⟩, fun i j sm ne g => (edge i j sm ne g).2⟩
  · have l := low i j
    rw [dist_same ne sm] at l
    rw [← q] at mj
    linarith [dist_mean_same_lt (K.row i) (K.row j) mi mj]
  · have l := low i j
    rw [dist_opposite op] at l
    rw [← q] at mj
    linarith [dist_mean_same_lt (K.row i) (K.row j) mi mj]

end TriTet6
