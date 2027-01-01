module

public import MinimalityExtra.TricappedInequalities.SixNumberReduction
public import MinimalityExtra.TricappedInequalities.KroneckerBoxSound
public import MinimalityExtra.TricappedInequalities.SixNumberCertificate1
public import MinimalityExtra.TricappedInequalities.SixNumberCertificate2
public import MinimalityExtra.TricappedInequalities.SixNumberCertificate3
public import MinimalityExtra.TricappedInequalities.SixNumberCertificate4
public import MinimalityExtra.TricappedInequalities.SixNumberCertificate5

/-!
# An inequality in six numbers

`six_number_inequality`: five linear inequalities for four unknowns imply that a linear form in the unknowns is positive. The coefficients depend on
six numbers `p`, `q`,
`r`, `s`, `D`, `e` in a region. The proof has two combinations of the inequalities (see `SixNumberReduction`). That one of them has nonnegative
multipliers is a statement about polynomials in the four numbers `q`, `r`, `(1 - s) / (r q)`, `(p - s) / (1 - s)` in the unit cube,
and it is proved by a division of the
cube into 1372 boxes.
-/

@[expose] public section

namespace SixNumbers

open KroneckerBoxCheck

/-! ## The certificate -/

/-- The division of the unit cube. -/
def tree : Tree4 :=
    (Tree4.N part1 (Tree4.N (Tree4.N part2 (Tree4.N part3 (Tree4.N (Tree4.N part4 (Tree4.N part5 part6)) (Tree4.N part7 (Tree4.N (Tree4.N part8
        (Tree4.N
    (Tree4.N part9 (Tree4.N part10 (Tree4.N part11 (Tree4.N (Tree4.N part12 (Tree4.N part13 part14)) part15)))) part16)) part17))))) (Tree4.N (Tree4.N
    part18 (Tree4.N (Tree4.N (Tree4.N part19 (Tree4.N part20 part21)) (Tree4.N part22 part23)) (Tree4.N (Tree4.N part24 (Tree4.N part25 part26))
        (Tree4.N
    part27 (Tree4.N (Tree4.N (Tree4.N (Tree4.N part28 (Tree4.N part29 part30)) (Tree4.N part31 (Tree4.N part32 part33))) part34) (Tree4.N (Tree4.N
        (Tree4.N
    part35 (Tree4.N part36 part37)) part38) part39)))))) (Tree4.N part40 (Tree4.N part41 (Tree4.N (Tree4.N (Tree4.N (Tree4.N (Tree4.N part42 part43)
    part44) (Tree4.N (Tree4.N (Tree4.N (Tree4.N part45 part46) part47) part48) part49)) part50) part51))))))

theorem tree_check : tree.check lists .a Box.unit = true :=
    (Tree4.check_node part1_check (Tree4.check_node (Tree4.check_node part2_check (Tree4.check_node part3_check (Tree4.check_node (Tree4.check_node
    part4_check (Tree4.check_node part5_check part6_check)) (Tree4.check_node part7_check (Tree4.check_node (Tree4.check_node part8_check
        (Tree4.check_node
    (Tree4.check_node part9_check (Tree4.check_node part10_check (Tree4.check_node part11_check (Tree4.check_node (Tree4.check_node part12_check
    (Tree4.check_node part13_check part14_check)) part15_check)))) part16_check)) part17_check))))) (Tree4.check_node (Tree4.check_node part18_check
    (Tree4.check_node (Tree4.check_node (Tree4.check_node part19_check (Tree4.check_node part20_check part21_check)) (Tree4.check_node part22_check
    part23_check)) (Tree4.check_node (Tree4.check_node part24_check (Tree4.check_node part25_check part26_check)) (Tree4.check_node part27_check
    (Tree4.check_node (Tree4.check_node (Tree4.check_node (Tree4.check_node part28_check (Tree4.check_node part29_check part30_check))
        (Tree4.check_node
    part31_check (Tree4.check_node part32_check part33_check))) part34_check) (Tree4.check_node (Tree4.check_node (Tree4.check_node part35_check
    (Tree4.check_node part36_check part37_check)) part38_check) part39_check)))))) (Tree4.check_node part40_check (Tree4.check_node part41_check
    (Tree4.check_node (Tree4.check_node (Tree4.check_node (Tree4.check_node (Tree4.check_node part42_check part43_check) part44_check)
        (Tree4.check_node
    (Tree4.check_node (Tree4.check_node (Tree4.check_node part45_check part46_check) part47_check) part48_check) part49_check)) part50_check)
    part51_check))))))

theorem other_check : allPos other.n Box.unit other.l = true := by decide +kernel

/-! ## The values of the polynomials -/

/-- The point of the cube belongs to the numbers `p`, `q`, `r`, `s`. -/
structure Fits (x : Ix → ℝ) (p q r s : ℝ) : Prop where
  v_q : SixNumbers.q.val x = q
  v_r : SixNumbers.r.val x = r
  v_t : SixNumbers.t.val x = 1 - s
  v_s : SixNumbers.s.val x = s
  v_p : SixNumbers.p.val x = p
  v_c : SixNumbers.c.val x * (1 - s) = 1 - p
  v_g : SixNumbers.g.val x * (1 - s) = p - s
  v_w : SixNumbers.w.val x = 1 - r
  v_k : SixNumbers.k.val x = p + q - 1
  v_b : SixNumbers.b.val x = Shape.b r s
  v_h : SixNumbers.h.val x = Shape.h q s
  v_J : SixNumbers.J.val x = Shape.J q r s
  v_G : SixNumbers.G.val x = Shape.G q r
  v_M : SixNumbers.M.val x = Shape.M p q s
  v_one : SixNumbers.one.val x = 1
  v_D0 : SixNumbers.D0.val x = 1 - q + (1 - s) / r
  v_N0 : SixNumbers.N0.val x = Shape.N p q r s (1 - q + (1 - s) / r)
  v_N1 : SixNumbers.N1.val x = Shape.N p q r s 1

theorem exists_fits {p q r s : ℝ} (hsp : s < p) (hp : p < 1) (hq : 0 < q) (hq1 : q < 1) (hr : 0 < r) (hr1 : r < 1) (hD : 1 - q + (1 - s) / r < 1) :
    ∃ x : Ix → ℝ, (∀ i, 0 < x i) ∧ (∀ i, x i < 1) ∧ Fits x p q r s := by
  have t0 : 0 < 1 - s := by linarith
  have l1 : (1 - s) / (r * q) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1 - s) / r < q := by linarith
    rw [div_lt_iff₀ hr] at this; linarith
  let x : Ix → ℝ := Four.get ⟨q, r, (1 - s) / (r * q), (p - s) / (1 - s)⟩
  have o : SixNumbers.one.val x = 1 := Nat.cast_one
  have t : SixNumbers.t.val x = 1 - s := by change r * q * ((1 - s) / (r * q)) = 1 - s; field_simp
  have ql : q * ((1 - s) / (r * q)) = (1 - s) / r := by field_simp
  have rl : r * ((1 - s) / (r * q)) * q = 1 - s := by field_simp
  have g : SixNumbers.g.val x * (1 - s) = p - s := by change (p - s) / (1 - s) * (1 - s) = p - s; field_simp
  have c : SixNumbers.c.val x * (1 - s) = 1 - p := by
    change (SixNumbers.one.val x - SixNumbers.g.val x) * (1 - s) = 1 - p; rw [o]; linear_combination -g
  have s' : SixNumbers.s.val x = s := by change SixNumbers.one.val x - SixNumbers.t.val x = s; rw [o, t]; ring
  have p' : SixNumbers.p.val x = p := by change SixNumbers.one.val x - SixNumbers.c.val x * SixNumbers.t.val x = p; rw [o, t, c]; ring
  have a : SixNumbers.a.val x = p - s := by change SixNumbers.g.val x * SixNumbers.t.val x = p - s; rw [t, g]
  have w : SixNumbers.w.val x = 1 - r := by change SixNumbers.one.val x - r = 1 - r; rw [o]
  have k : SixNumbers.k.val x = p + q - 1 := by
    change q * (SixNumbers.one.val x - SixNumbers.c.val x * r * ((1 - s) / (r * q))) = p + q - 1
    rw [o]; linear_combination -c - SixNumbers.c.val x * rl
  have b : SixNumbers.b.val x = Shape.b r s := by
    change r + SixNumbers.t.val x * (SixNumbers.one.val x - r) = _; rw [o, t, Shape.b]; ring
  have h : SixNumbers.h.val x = Shape.h q s := by
    change q * (SixNumbers.one.val x - r * ((1 - s) / (r * q))) = _; rw [o, Shape.h]; linear_combination -rl
  have J : SixNumbers.J.val x = Shape.J q r s := by change q + r * SixNumbers.s.val x = _; rw [s', Shape.J]; ring
  have G : SixNumbers.G.val x = Shape.G q r := by change r + q * SixNumbers.w.val x = _; rw [w, Shape.G]; ring
  have M : SixNumbers.M.val x = Shape.M p q s := by
    change q * (SixNumbers.s.val x - SixNumbers.p.val x * r * ((1 - s) / (r * q))) = _; rw [s', p', Shape.M]; linear_combination -p * rl
  have D0 : SixNumbers.D0.val x = 1 - q + (1 - s) / r := by
    change SixNumbers.one.val x - q * (SixNumbers.one.val x - (1 - s) / (r * q)) = _; rw [o]; linear_combination ql
  refine ⟨x, ?_, ?_, rfl, rfl, t, s', p', c, g, w, k, b, h, J, G, M, o, D0, ?_, ?_⟩
  · intro i; cases i
    exacts [hq, hr, div_pos t0 (by positivity), div_pos (sub_pos.2 hsp) t0]
  · intro i; cases i
    exacts [hq1, hr1, l1, (div_lt_one t0).2 (by linarith)]
  · change SixNumbers.J.val x * (SixNumbers.one.val x + q * ((1 - s) / (r * q)) * SixNumbers.w.val x) + SixNumbers.a.val x * r * SixNumbers.h.val x =
        _
    rw [J, o, w, a, h, ql, Shape.N]
    have : (1 - s) / r * r = 1 - s := by field_simp
    simp only [Shape.h]; linear_combination -Shape.J q r s * this
  · change SixNumbers.J.val x * (SixNumbers.one.val x + SixNumbers.h.val x) + SixNumbers.a.val x * r * SixNumbers.h.val x = _
    rw [J, o, a, h, Shape.N]

section Values

variable {x : Ix → ℝ} {p q r s v' i : ℝ} {v : Poly4}

/-- The tests at the second corner. -/
theorem second_of_lists (hx : Fits x p q r s) (hv : v.val x = v') (hi : i * (H v).val x = (1 - s) * (R v).val x) (hH : 0 < (H v).val x) {d : ℝ} {D' N'
    O' : Poly4}
    (hD : D'.val x = d) (hN : N'.val x = Shape.N p q r s d) (hO : O'.val x = p * d * Shape.G q r + r * Shape.b r s * Shape.M p q s)
    (h1 : 0 < (T v N' O').val x) (h2 : 0 < (U v N' O').val x) (h3 : 0 < (Lz v N').val x) (h4 : 0 < (Z v D' N').val x) :
    0 < Shape.value₂ p q r s d v' i ∧ 0 < Shape.slope₂ p q r s d v' i ∧ 0 < Shape.edge₂ p q r s d v' i ∧ 0 < Shape.height₂ p q r s d v' i := by
  have eT : (T v N' O').val x = (b.val x + v.val x) * O'.val x * (H v).val x - SixNumbers.p.val x * N'.val x * (v.val x * (H v).val x -
      SixNumbers.r.val x * t.val x * (R v).val x) := rfl
  have eC : (C v).val x = (b.val x * w.val x - SixNumbers.r.val x * v.val x) * (H v).val x + SixNumbers.r.val x * t.val x * (R v).val x := rfl
  have eU : (U v N' O').val x = b.val x * (T v N' O').val x + N'.val x * M.val x * (C v).val x := rfl
  have eL : (Lz v N').val x = (C v).val x * N'.val x + SixNumbers.r.val x * (b.val x + v.val x) * (b.val x * b.val x) * (H v).val x := rfl
  have eZ : (Z v D' N').val x = SixNumbers.p.val x * (C v).val x * N'.val x + b.val x * SixNumbers.r.val x * (b.val x + v.val x) * (H v).val x *
      (SixNumbers.p.val x * D'.val x + M.val x) := rfl
  rw [hv, hO, hN, hx.v_b, hx.v_p, hx.v_r, hx.v_t] at eT
  rw [hv, hx.v_b, hx.v_r, hx.v_t, hx.v_w] at eC
  rw [hN, hx.v_b, hx.v_M, eT, eC] at eU
  rw [hv, hN, hx.v_b, hx.v_r, eC] at eL
  rw [hv, hN, hx.v_b, hx.v_r, hx.v_p, hx.v_M, hD, eC] at eZ
  rw [eU] at h2; rw [eT] at h1; rw [eL] at h3; rw [eZ] at h4
  generalize (H v).val x = H' at *
  generalize (R v).val x = R' at *
  refine ⟨pos_of_mul_pos_right (a := H') (h2.trans_eq ?_) hH.le, pos_of_mul_pos_right (a := H') (h1.trans_eq ?_) hH.le,
    pos_of_mul_pos_right (a := H') (h3.trans_eq ?_) hH.le, pos_of_mul_pos_right (a := H') (h4.trans_eq ?_) hH.le⟩
  · rw [Shape.value₂, Shape.slope₂, Shape.C]
    linear_combination (-(Shape.b r s * p * Shape.N p q r s d * r + Shape.N p q r s d * Shape.M p q s * r)) * hi
  · rw [Shape.slope₂]; linear_combination (-(p * Shape.N p q r s d * r)) * hi
  · rw [Shape.edge₂, Shape.C]; linear_combination (-(Shape.N p q r s d * r)) * hi
  · rw [Shape.height₂, Shape.C]; linear_combination (-(p * Shape.N p q r s d * r)) * hi

/-- The tests at the first corner for `e = p + q - 1`. -/
theorem first_of_list_k (hx : Fits x p q r s) (hi : i * (H k).val x = (1 - s) * (R k).val x) (hH : 0 < (H k).val x) (hs : s < 1)
    (h1 : 0 < Vk.val x) (h2 : 0 < Sk.val x) : 0 < Shape.value₁ p q r s (p + q - 1) i ∧ 0 < Shape.slope₁ p q r s (p + q - 1) i := by
  have eV : Vk.val x = ((c.val x * b.val x + k.val x) * M.val x - SixNumbers.p.val x * b.val x * g.val x) * (H k).val x +
    (R k).val x * (SixNumbers.r.val x * SixNumbers.s.val x * (SixNumbers.p.val x * b.val x + M.val x)) := rfl
  have eS : Sk.val x = (w.val x * SixNumbers.q.val x * M.val x + SixNumbers.r.val x * (c.val x * SixNumbers.s.val x * (SixNumbers.q.val x *
      SixNumbers.q.val x +
    SixNumbers.p.val x * h.val x) - SixNumbers.p.val x * SixNumbers.q.val x * t.val x)) * (H k).val x +
    SixNumbers.p.val x * SixNumbers.s.val x * SixNumbers.r.val x * J.val x * (R k).val x := rfl
  have hc := hx.v_c
  have hg := hx.v_g
  rw [hx.v_b, hx.v_k, hx.v_M, hx.v_p, hx.v_r, hx.v_s] at eV
  rw [hx.v_w, hx.v_q, hx.v_M, hx.v_r, hx.v_s, hx.v_p, hx.v_h, hx.v_t, hx.v_J] at eS
  have h1' := mul_pos (sub_pos.2 hs) h1
  have h2' := mul_pos (sub_pos.2 hs) h2
  rw [eV] at h1'; rw [eS] at h2'
  generalize (H k).val x = H' at *
  generalize (R k).val x = R' at *
  generalize c.val x = c' at *
  generalize g.val x = g' at *
  refine ⟨pos_of_mul_pos_right (a := H') (h1'.trans_eq ?_) hH.le, pos_of_mul_pos_right (a := H') (h2'.trans_eq ?_) hH.le⟩
  · simp only [Shape.value₁, Shape.C, Shape.b, Shape.M]
    linear_combination (H' * (s * q - p * (1 - s)) * (1 - s + r * s)) * hc - (H' * p * (1 - s + r * s)) * hg - (r * s * (p * (1 - s + r * s) + (s * q
        - p * (1 - s)))) * hi
  · simp only [Shape.slope₁, Shape.b, Shape.M, Shape.h, Shape.J]
    linear_combination (r * s * (q * q + p * (q - (1 - s))) * H') * hc - (p * s * r * (r * s + q)) * hi

/-- The tests at the first corner for `e = s`. -/
theorem first_of_list_s (hx : Fits x p q r s) (hi : i * (H SixNumbers.s).val x = (1 - s) * (R SixNumbers.s).val x) (hH : 0 < (H SixNumbers.s).val x)
    (h1 : 0 < Vs.val x) (h2 : 0 < Ss.val x) : 0 < Shape.value₁ p q r s s i ∧ 0 < Shape.slope₁ p q r s s i := by
  have eV : Vs.val x = ((b.val x + t.val x * SixNumbers.s.val x) * M.val x - SixNumbers.p.val x * SixNumbers.s.val x * b.val x * SixNumbers.s.val x) *
      (H SixNumbers.s).val x +
    t.val x * (R SixNumbers.s).val x * (SixNumbers.r.val x * SixNumbers.s.val x * (SixNumbers.p.val x * b.val x + M.val x)) := rfl
  have eS : Ss.val x = (SixNumbers.q.val x * b.val x * M.val x - SixNumbers.r.val x * h.val x * SixNumbers.s.val x * SixNumbers.p.val x *
      SixNumbers.s.val x) * (H SixNumbers.s).val x +
    t.val x * SixNumbers.p.val x * SixNumbers.s.val x * SixNumbers.r.val x * J.val x * (R SixNumbers.s).val x := rfl
  rw [hx.v_b, hx.v_M, hx.v_p, hx.v_r, hx.v_s, hx.v_t] at eV
  rw [hx.v_b, hx.v_q, hx.v_M, hx.v_r, hx.v_s, hx.v_p, hx.v_h, hx.v_t, hx.v_J] at eS
  rw [eV] at h1; rw [eS] at h2
  generalize (H SixNumbers.s).val x = H' at *
  generalize (R SixNumbers.s).val x = R' at *
  refine ⟨pos_of_mul_pos_right (a := H') (h1.trans_eq ?_) hH.le, pos_of_mul_pos_right (a := H') (h2.trans_eq ?_) hH.le⟩
  · simp only [Shape.value₁, Shape.C, Shape.b, Shape.M]
    linear_combination (-(r * s * (p * (1 - s + r * s) + (s * q - p * (1 - s))))) * hi
  · rw [Shape.slope₁]; linear_combination (-(p * s * r * Shape.J q r s)) * hi

end Values

/-! ## The inequality -/

/-- The number `j` for `e = v`. -/
theorem ray_le {p q r s e v : ℝ} (hs : 0 < s) (hsp : s < p) (hp : p < 1) (hq : 0 < q) (hr : 0 < r) (hr1 : r < 1) (he : 0 < e) (hev : e ≤ v) :
    e * ((1 - s) * ((p - s) * Shape.G q r * v) / ((p - s) * Shape.G q r * v + (1 - p) * (Shape.b r s + v) * Shape.J q r s)) ≤
      v * ((1 - s) / (1 + (1 - p) * (Shape.b r s + e) * Shape.J q r s / ((p - s) * Shape.G q r * e))) := by
  have b0 := Shape.b_pos hr hs (hsp.trans hp)
  have J0 := Shape.J_pos hr hs hq
  have G0 := Shape.G_pos hr hr1 hq
  have a0 := sub_pos.2 hsp
  have u0 := sub_pos.2 hp
  have t0 := sub_pos.2 (hsp.trans hp)
  have v0 := he.trans_le hev
  have e1 : v * ((1 - s) / (1 + (1 - p) * (Shape.b r s + e) * Shape.J q r s / ((p - s) * Shape.G q r * e))) =
      (1 - s) * (p - s) * Shape.G q r * e * v / ((p - s) * Shape.G q r * e + (1 - p) * (Shape.b r s + e) * Shape.J q r s) := by
    field_simp
  have e2 : e * ((1 - s) * ((p - s) * Shape.G q r * v) / ((p - s) * Shape.G q r * v + (1 - p) * (Shape.b r s + v) * Shape.J q r s)) =
      (1 - s) * (p - s) * Shape.G q r * e * v / ((p - s) * Shape.G q r * v + (1 - p) * (Shape.b r s + v) * Shape.J q r s) := by
    rw [mul_div_assoc']; congr 1; ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

/-- The values of `O0` and `O1`. -/
theorem O_val {x : Ix → ℝ} {p q r s : ℝ} (hx : Fits x p q r s) :
    O0.val x = p * (1 - q + (1 - s) / r) * Shape.G q r + r * Shape.b r s * Shape.M p q s ∧
        O1.val x = p * 1 * Shape.G q r + r * Shape.b r s * Shape.M p q s := by
  constructor
  · have : O0.val x = SixNumbers.p.val x * SixNumbers.D0.val x * SixNumbers.G.val x + SixNumbers.r.val x * SixNumbers.b.val x * SixNumbers.M.val x :=
        rfl
    rw [this, hx.v_p, hx.v_r, hx.v_D0, hx.v_G, hx.v_b, hx.v_M]
  · have : O1.val x = SixNumbers.p.val x * SixNumbers.G.val x + SixNumbers.r.val x * SixNumbers.b.val x * SixNumbers.M.val x := rfl
    rw [this, hx.v_p, hx.v_r, hx.v_G, hx.v_b, hx.v_M, mul_one]

/-- The tests at the second corner for `e = 0`. -/
theorem origin_tests {x : Ix → ℝ} {p q r s D : ℝ} (hx : Fits x p q r s) (x0 : ∀ i, 0 < x i) (x1 : ∀ i,
    x i < 1) (hD0 : 1 - q + (1 - s) / r ≤ D) (hD1 : D ≤ 1) :
    0 < p * D * Shape.G q r + r * Shape.b r s * Shape.M p q s ∧
      0 < Shape.b r s * (p * D * Shape.G q r + r * Shape.b r s * Shape.M p q s) + Shape.N p q r s D * Shape.M p q s * (1 - r) := by
  have ot := allPos_sound other_check (Box.mem_unit x0 x1) x0
  simp only [other, List.forall_mem_cons] at ot
  obtain ⟨o0, o1, u0, u1, -⟩ := ot
  obtain ⟨eO0, eO1⟩ := O_val hx
  have eU0 : U00.val x = Shape.b r s * O0.val x + Shape.N p q r s (1 - q + (1 - s) / r) * Shape.M p q s * (1 - r) := by
    have : U00.val x = SixNumbers.b.val x * O0.val x + N0.val x * SixNumbers.M.val x * w.val x := rfl
    rw [this, hx.v_b, hx.v_N0, hx.v_M, hx.v_w]
  have eU1 : U01.val x = Shape.b r s * O1.val x + Shape.N p q r s 1 * Shape.M p q s * (1 - r) := by
    have : U01.val x = SixNumbers.b.val x * O1.val x + N1.val x * SixNumbers.M.val x * w.val x := rfl
    rw [this, hx.v_b, hx.v_N1, hx.v_M, hx.v_w]
  rw [eU0, eO0] at u0
  rw [eU1, eO1] at u1
  rw [eO0] at o0
  rw [eO1] at o1
  exact ⟨Shape.pos_between (f := fun D => p * D * Shape.G q r + r * Shape.b r s * Shape.M p q s) (fun D => by ring) o0 o1 hD0 hD1,
    Shape.pos_between (f := fun D => Shape.b r s * (p * D * Shape.G q r + r * Shape.b r s * Shape.M p q s) + Shape.N p q r s D * Shape.M p q s * (1 -
        r)) (fun D => by simp only [Shape.N]; ring) u0 u1 hD0 hD1⟩

/-- One of the two corners has all its tests positive. -/
theorem corner_tests {p q r s D e j : ℝ} (hs : 0 < s) (hsp : s < p) (hp : p < 1) (hq : 0 < q) (hq1 : q < 1) (hr : 0 < r) (hr1 : r < 1) (he : 0 < e)
    (hes : e < s)
    (hek : e ≤ p + q - 1) (hD : s * D ≤ p * Shape.b r s) (hD0 : 1 - q + (1 - s) / r ≤ D) (hD1 : D < 1)
    (hj : (1 - s) / (1 + (1 - p) * (Shape.b r s + e) * Shape.J q r s / ((p - s) * Shape.G q r * e)) ≤ j) :
    (0 < Shape.value₁ p q r s e j ∧ 0 < Shape.slope₁ p q r s e j) ∨
      (0 < Shape.value₂ p q r s D e j ∧ 0 < Shape.slope₂ p q r s D e j ∧ 0 < Shape.edge₂ p q r s D e j ∧ 0 < Shape.height₂ p q r s D e j) := by
  have s1 := hsp.trans hp
  have p0 := hs.trans hsp
  have t0 := sub_pos.2 s1
  have tr : 1 - s < (1 - s) / r := by rw [lt_div_iff₀ hr]; exact mul_lt_of_lt_one_right t0 hr1
  have hh : 0 < Shape.h q s := by rw [Shape.h]; linarith
  have tD : 1 - s < D := by linarith
  obtain ⟨x, x0, x1, hx⟩ := exists_fits hsp hp hq hq1 hr hr1 (hD0.trans_lt hD1)
  have R0 : ∀ v : Poly4, 0 < v.val x → 0 < (H v).val x ∧
      (1 - s) * ((p - s) * Shape.G q r * v.val x) / ((p - s) * Shape.G q r * v.val x + (1 - p) * (Shape.b r s + v.val x) * Shape.J q r s) * (H v).val
          x = (1 - s) * (R v).val x := by
    intro v v0
    have eR : (R v).val x = g.val x * SixNumbers.G.val x * v.val x := rfl
    have eH : (H v).val x = (R v).val x + c.val x * (SixNumbers.b.val x + v.val x) * SixNumbers.J.val x := rfl
    rw [hx.v_b, hx.v_J] at eH
    rw [hx.v_G] at eR
    have b0 := Shape.b_pos hr hs s1
    have J0 := Shape.J_pos hr hs hq
    have G0 := Shape.G_pos hr hr1 hq
    have a0 := sub_pos.2 hsp
    have u0 := sub_pos.2 hp
    have g0 : 0 < g.val x := x0 .d
    have c0 : 0 < c.val x := pos_of_mul_pos_left (by rw [hx.v_c]; exact u0) t0.le
    refine ⟨by rw [eH, eR]; positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity), eH, eR, ← hx.v_g, ← hx.v_c]; ring
  have first : ∀ v i : ℝ, 0 < v → e ≤ v → e * i ≤ v * ((1 - s) / (1 + (1 - p) * (Shape.b r s + e) * Shape.J q r s / ((p - s) * Shape.G q r * e))) →
      0 < SixNumbers.M1.val x →
      0 < Shape.value₁ p q r s v i ∧ 0 < Shape.slope₁ p q r s v i → 0 < Shape.value₁ p q r s e j ∧ 0 < Shape.slope₁ p q r s e j :=
          fun v i v0 hev hi hM h12 =>
    Shape.first_of_ray hs p0 s1 hq hr v0 he.le hev (hi.trans (mul_le_mul_of_nonneg_left hj v0.le)) (by
      rw [← hx.v_M]; exact mul_pos (x0 .a) hM) h12.1 h12.2
  obtain ⟨o1, o2⟩ := origin_tests hx x0 x1 hD0 hD1.le
  obtain ⟨eO0, eO1⟩ := O_val hx
  have second : ∀ v i : ℝ, 0 < v → e ≤ v → e * i ≤ v * ((1 - s) / (1 + (1 - p) * (Shape.b r s + e) * Shape.J q r s / ((p - s) * Shape.G q r * e))) →
      (0 < Shape.value₂ p q r s (1 - q + (1 - s) / r) v i ∧ 0 < Shape.slope₂ p q r s (1 - q + (1 - s) / r) v i ∧
          0 < Shape.edge₂ p q r s (1 - q + (1 - s) / r) v i ∧
        0 < Shape.height₂ p q r s (1 - q + (1 - s) / r) v i) →
      (0 < Shape.value₂ p q r s 1 v i ∧ 0 < Shape.slope₂ p q r s 1 v i ∧ 0 < Shape.edge₂ p q r s 1 v i ∧ 0 < Shape.height₂ p q r s 1 v i) →
      0 < Shape.value₂ p q r s D e j ∧ 0 < Shape.slope₂ p q r s D e j ∧ 0 < Shape.edge₂ p q r s D e j ∧ 0 < Shape.height₂ p q r s D e j := by
    intro v i v0 hev hi a0 a1
    obtain ⟨b1, b2, b3, b4⟩ := Shape.second_of_ends hD0 hD1.le a0 a1
    exact Shape.second_of_ray hs hsp hp hq hr hr1 hh tD v0 he.le hev (hi.trans (mul_le_mul_of_nonneg_left hj v0.le))
      o1 o2 b1 b2 b3 b4
  have k0 : 0 < p + q - 1 := he.trans_le hek
  have Rk := R0 k (by rw [hx.v_k]; exact k0)
  have Rs := R0 SixNumbers.s (by rw [hx.v_s]; exact hs)
  rw [hx.v_k] at Rk
  rw [hx.v_s] at Rs
  have rk := ray_le hs hsp hp hq hr hr1 he hek
  have rs := ray_le hs hsp hp hq hr hr1 he hes.le
  obtain ⟨n, hn⟩ := Tree4.sound tree_check x0 x1
  rcases n with _ | _ | _ | _ | _ | n
  · simp only [lists, pick, List.forall_mem_cons] at hn
    have e1 : wall.val x = SixNumbers.s.val x * SixNumbers.D0.val x - SixNumbers.p.val x * SixNumbers.b.val x := rfl
    rw [hx.v_s, hx.v_D0, hx.v_p, hx.v_b] at e1
    have := hn.1
    rw [e1] at this
    have := mul_le_mul_of_nonneg_left hD0 hs.le
    linarith
  · simp only [lists, pick, List.forall_mem_cons] at hn
    exact .inl (first _ _ k0 hek rk hn.1 (first_of_list_k hx Rk.2 Rk.1 s1 hn.2.1 hn.2.2.1))
  · simp only [lists, pick, List.forall_mem_cons] at hn
    exact .inl (first _ _ hs hes.le rs hn.1 (first_of_list_s hx Rs.2 Rs.1 hn.2.1 hn.2.2.1))
  · simp only [lists, pick, List.forall_mem_cons] at hn
    obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, -⟩ := hn
    exact .inr (second _ _ k0 hek rk (second_of_lists hx hx.v_k Rk.2 Rk.1 hx.v_D0 hx.v_N0 eO0 a1 a2 a3 a4) (second_of_lists hx hx.v_k Rk.2 Rk.1
        hx.v_one hx.v_N1 eO1 b1 b2 b3 b4))
  · simp only [lists, pick, List.forall_mem_cons] at hn
    obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, -⟩ := hn
    exact .inr (second _ _ hs hes.le rs (second_of_lists hx hx.v_s Rs.2 Rs.1 hx.v_D0 hx.v_N0 eO0 a1 a2 a3 a4) (second_of_lists hx hx.v_s Rs.2 Rs.1
        hx.v_one hx.v_N1 eO1 b1 b2 b3 b4))
  · have := hn (.num 0) (by simp [lists, pick])
    simp [Poly4.val] at this

/-- If all tests of one of the two corners are positive, then the target is positive. -/
theorem target_of_tests {p q r s D e j Y z F X E a b B k P J G ρ : ℝ} (hs : 0 < s) (hsp : s < p) (hp : p < 1) (hq : q < 1) (hr : 0 < r) (hr1 : r < 1)
    (he : 0 < e) (ha : a = p - s) (hb : b = 1 - s + r * s) (hB : B = b + e) (hk : k = p + q - 1) (hP : P = k + D) (hJ : J = r * s + q)
    (hG : G = r + q - r * q) (hρ : ρ = max (a / s) (a * P / (a + s * D + p * e))) (hD0 : 1 - q + (1 - s) / r ≤ D) (hD1 : D < 1)
    (hj : 0 ≤ j)
    (ht : (0 < Shape.value₁ p q r s e j ∧ 0 < Shape.slope₁ p q r s e j) ∨
      (0 < Shape.value₂ p q r s D e j ∧ 0 < Shape.slope₂ p q r s D e j ∧ 0 < Shape.edge₂ p q r s D e j ∧ 0 < Shape.height₂ p q r s D e j))
    (hY : max b D ≤ Y) (hz : 0 ≤ z)
    (c₁ : 0 ≤ s * X - E)
    (c₂ : 0 ≤ (a - ρ * s) * X + (1 + ρ) * E - (k - ρ) * (b + z))
    (c₃ : 0 ≤ (G - B * r) * z + B * J * F - J * X + r * E - G * e)
    (c₄ : 0 ≤ X - b * F)
    (c₅ : 0 ≤ (r * k - J * (1 - r) - P * r) * z + J * (P - a * (1 - r)) * F - r * a * X - r * E + r * k * b + J * (1 - r) * k - P * G) :
    0 < (b / r + j - B) * (E + (Y - b) * z) + B * b / r * (X + (Y - b) * F) - b * (e / r - j) * (Y + z) := by
  obtain ⟨y, rfl⟩ : ∃ y, Y = b + y := ⟨Y - b, by ring⟩
  have hy : 0 ≤ y := by have := (le_max_left _ _).trans hY; linarith
  have hyD : D ≤ b + y := (le_max_right _ _).trans hY
  have t0 := sub_pos.2 (hsp.trans hp)
  have tr : 1 - s < (1 - s) / r := by rw [lt_div_iff₀ hr]; exact mul_lt_of_lt_one_right t0 hr1
  have hq0 : 0 < q := by linarith
  have D0 : 0 < D := by linarith
  have hb' : b = Shape.b r s := hb
  have hJ' : J = Shape.J q r s := hJ
  have hG' : G = Shape.G q r := hG
  have b0 : 0 < b := by rw [hb']; exact Shape.b_pos hr hs (hsp.trans hp)
  have key : 0 < Shape.target r s e j y z F X E := by
    subst ha hB hk hP hρ
    rw [hb', hJ', hG'] at c₃
    rw [hb', hJ', hG'] at c₅
    rw [hb'] at hyD c₂ c₄
    rcases le_total ((p - s) * (p + q - 1 + D) / (p - s + s * D + p * e)) ((p - s) / s) with l | l
    · rw [max_eq_left l] at c₂
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
      · obtain ⟨k1, k2⟩ := Shape.first_of_polynomials hs (hs.trans hsp) h1 h2
        exact Shape.target_pos_of_first hs hsp hp hr hq0 he hj hy hz le_rfl k1 k2 c₁ c₂ c₃
      · exact Shape.target_pos_of_second hs hsp hp hr hr1 hq0 (by rw [Shape.h]; linarith) D0 he hy hyD hz h1 h2 h3 h4 c₂ c₄ c₅
    · rw [max_eq_right l] at c₂
      obtain ⟨k1, k2⟩ := Shape.first_of_branch hs hsp hp hq0 hr hr1 D0 he hj l
      exact Shape.target_pos_of_first hs hsp hp hr hq0 he hj hy hz l k1 k2 c₁ c₂ c₃
  have id : (b / r + j - B) * (E + (b + y - b) * z) + B * b / r * (X + (b + y - b) * F) - b * (e / r - j) * (b + y + z) = Shape.target r s e j y z F X
      E / r := by
    rw [Shape.target, Shape.C, hB, ← hb']; field_simp; ring
  rw [id]; positivity


/-- **An inequality in six numbers.** In the region given by
the first hypotheses, the five linear inequalities `c₁, ..., c₅` for the unknowns `z`, `F`, `X`, `E` imply that
the target is positive. -/
theorem six_number_inequality {p q r s D e j Y z F X E a b B k P J G ρ : ℝ} (hs : 0 < s) (hsp : s < p) (hp : p < 1) (hq : q < 1) (hr : 0 < r) (hr1 : r
    < 1)
    (he : 0 < e) (hes : e < s) (ha : a = p - s) (hb : b = 1 - s + r * s) (hB : B = b + e) (hk : k = p + q - 1) (hP : P = k + D) (hJ : J = r * s + q)
    (hG : G = r + q - r * q) (hρ : ρ = max (a / s) (a * P / (a + s * D + p * e))) (hek : e ≤ k) (hD : s * D ≤ p * b) (hD0 : 1 - q + (1 - s) / r ≤ D)
        (hD1 : D < 1)
    (hj : (1 - s) / (1 + (1 - p) * B * J / (a * G * e)) ≤ j) (hY : max b D ≤ Y) (hz : 0 ≤ z)
    (c₁ : 0 ≤ s * X - E)
    (c₂ : 0 ≤ (a - ρ * s) * X + (1 + ρ) * E - (k - ρ) * (b + z))
    (c₃ : 0 ≤ (G - B * r) * z + B * J * F - J * X + r * E - G * e)
    (c₄ : 0 ≤ X - b * F)
    (c₅ : 0 ≤ (r * k - J * (1 - r) - P * r) * z + J * (P - a * (1 - r)) * F - r * a * X - r * E + r * k * b + J * (1 - r) * k - P * G) :
    0 < (b / r + j - B) * (E + (Y - b) * z) + B * b / r * (X + (Y - b) * F) - b * (e / r - j) * (Y + z) := by
  have t0 := sub_pos.2 (hsp.trans hp)
  have tr : 1 - s < (1 - s) / r := by rw [lt_div_iff₀ hr]; exact mul_lt_of_lt_one_right t0 hr1
  have hq0 : 0 < q := by linarith
  have hb' : b = Shape.b r s := hb
  have hJ' : J = Shape.J q r s := hJ
  have hG' : G = Shape.G q r := hG
  have j0 : 0 ≤ j := by
    refine le_trans ?_ hj
    have := sub_pos.2 hp
    have b0 : 0 < b := by rw [hb']; exact Shape.b_pos hr hs (hsp.trans hp)
    have J0 : 0 < J := by rw [hJ']; exact Shape.J_pos hr hs hq0
    have G0 : 0 < G := by rw [hG']; exact Shape.G_pos hr hr1 hq0
    have a0 : 0 < a := by rw [ha]; linarith
    have : 0 < B := by rw [hB]; positivity
    positivity
  refine target_of_tests hs hsp hp hq hr hr1 he ha hb hB hk hP hJ hG hρ hD0 hD1 j0 (corner_tests hs hsp hp hq0 hq hr hr1 he hes ?_ ?_ hD0 hD1 ?_) hY
      hz c₁ c₂ c₃ c₄ c₅
  · rw [← hk]; exact hek
  · rw [← hb']; exact hD
  · rw [← hb', ← hJ', ← hG', ← hB, ← ha]; exact hj

end SixNumbers
