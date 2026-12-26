module

public import CompactSeptopert.CellGap

@[expose] public section

/-!
# The leaves are correct

`BoxGood` is the claim for a box: each pose of the box in the chamber `q ≤ p` and in the cell is good. The integer inequalities of a leaf prove this claim (`boxGood_of_leafOK`). A box outside of the cell is
a leaf without contacts: then the inequality says that the multipliers contribute something positive, which isn't possible in the cell.
-/

set_option linter.concreteInstances false

namespace CompactSeptopert

open scoped Matrix

open Kernel Finset

/-- The point `(p, q, x, y, z)` is in the box. The upper end for `p` belongs to the box only at the end of the domain. -/
structure InBox (p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 : ℕ) (p q x y z : ℝ) : Prop where
  p0 : (p0 : ℝ) ≤ 16384 * (p + 1)
  p1 : 16384 * (p + 1) < p1 ∨ p1 = 32768 ∧ 16384 * (p + 1) ≤ p1
  q0 : (q0 : ℝ) ≤ 16384 * (q + 1)
  q1 : 16384 * (q + 1) ≤ q1
  x0 : (x0 : ℝ) ≤ 16384 * (x + 1)
  x1 : 16384 * (x + 1) ≤ x1
  y0 : (y0 : ℝ) ≤ 16384 * (y + 1)
  y1 : 16384 * (y + 1) ≤ y1
  z0 : (z0 : ℝ) ≤ 16384 * (z + 1)
  z1 : 16384 * (z + 1) ≤ z1

variable [Solid]

/-- The claim for a box in chart `c`. -/
def BoxGood (c p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 : ℕ) : Prop :=
  ∀ p q x y z : ℝ, InBox p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 p q x y z → q ≤ p → Cell ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) → Good ![1, p, q] (tq c 1 x y z) (uv c 1 x y z)

section
variable {c p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 : ℕ} {pv qv : ℕ → ℤ}

omit [Solid] in
theorem tq_scale (c : ℕ) (x y z : ℝ) : 16384 * tq c 1 x y z = tq c 16384 (16384 * x) (16384 * y) (16384 * z) := by unfold tq; split <;> ring
omit [Solid] in
theorem uq_scale (c : ℕ) (x y z : ℝ) (i : ℕ) : 16384 * uq c 1 x y z i = uq c 16384 (16384 * x) (16384 * y) (16384 * z) i := by
  unfold uq; split <;> split <;> ring
omit [Solid] in
theorem tq_cast (c : ℕ) (x y z : ℤ) : ((tq c 16384 x y z : ℤ) : ℝ) = tq c 16384 (x : ℝ) y z := by unfold tq; split <;> simp
omit [Solid] in
theorem uq_cast (c : ℕ) (x y z : ℤ) (i : ℕ) : ((uq c 16384 x y z i : ℤ) : ℝ) = uq c 16384 (x : ℝ) y z i := by unfold uq; split <;> split <;> simp

omit [Solid] in
/-- The pose in scaled coordinates. -/
theorem cN_eq {w : ℕ → ℝ} {p q : ℝ} (h1 : ∑ v ∈ range 4, w v = 1) (hp : ∑ v ∈ range 4, w v * pv v = 16384 * p)
    (hq : ∑ v ∈ range 4, w v * qv v = 16384 * q) : cN w (nu pv qv) = (16384 : ℝ) • ![1, p, q] := by
  have h0 : cmb w (fun _ => 16384) = 16384 := by unfold cmb; rw [← sum_mul, h1]; norm_num
  funext i
  fin_cases i <;> simp [cN] <;> first | exact h0 | exact hp | exact hq

omit [Solid] in
theorem cx_real (r : ℕ) : ((cx x0 x1 r : ℤ) : ℝ) = if r % 2 = 0 then (x0 : ℝ) - 16384 else (x1 : ℝ) - 16384 := by unfold cx; split <;> push_cast <;> rfl
omit [Solid] in
theorem cy_real (r : ℕ) : ((cy y0 y1 r : ℤ) : ℝ) = if r / 2 % 2 = 0 then (y0 : ℝ) - 16384 else (y1 : ℝ) - 16384 := by unfold cy; split <;> push_cast <;> rfl
omit [Solid] in
theorem cz_real (r : ℕ) : ((cz z0 z1 r : ℤ) : ℝ) = if r / 4 % 2 = 0 then (z0 : ℝ) - 16384 else (z1 : ℝ) - 16384 := by unfold cz; split <;> push_cast <;> rfl

omit [Solid] in
/-- An affine function of `t` for `|t|`. -/
theorem abs_line {X Y Z : ℝ} (hx : (x0 : ℝ) - 16384 ≤ X) (hx' : X ≤ (x1 : ℝ) - 16384) (hy : (y0 : ℝ) - 16384 ≤ Y) (hy' : Y ≤ (y1 : ℝ) - 16384)
    (hz : (z0 : ℝ) - 16384 ≤ Z) (hz' : Z ≤ (z1 : ℝ) - 16384) :
    ∃ A B : ℝ, (∀ r, A + B * (tC c x0 x1 y0 y1 z0 z1 r : ℝ) = |(tC c x0 x1 y0 y1 z0 z1 r : ℝ)|) ∧ |tq c 16384 X Y Z| ≤ A + B * tq c 16384 X Y Z := by
  unfold tC
  simp only [tq_cast, cx_real, cy_real, cz_real]
  unfold tq
  split
  · exact ⟨16384, 0, fun r => by norm_num, by norm_num⟩
  · obtain ⟨A, B, h0, h1, h⟩ := exists_abs_le (hx.trans hx')
    exact ⟨A, B, fun r => by split <;> assumption, h _ hx hx'⟩
  · obtain ⟨A, B, h0, h1, h⟩ := exists_abs_le (hy.trans hy')
    exact ⟨A, B, fun r => by split <;> assumption, h _ hy hy'⟩
  · obtain ⟨A, B, h0, h1, h⟩ := exists_abs_le (hz.trans hz')
    exact ⟨A, B, fun r => by split <;> assumption, h _ hz hz'⟩

/-- The vertex of contact `k`. -/
def cs (k : Fin 8) : Fin 7 := ⟨min k 6, by omega⟩

theorem vt_V (l : Fin 3) (k : Fin 8) : (vt l k : ℤ) = V (cs k) l + Solid.m := by
  obtain ⟨⟨ha, hb, hc, hd, he⟩, -⟩ := Solid.size
  fin_cases k <;> fin_cases l <;> first | exact sh_cast ha | exact sh_cast hb | exact sh_cast hc | exact sh_cast hd | exact sh_cast he
theorem vt_V' (l : Fin 3) (j : Fin 7) : (vt l j : ℤ) = V j l + Solid.m := by
  obtain ⟨⟨ha, hb, hc, hd, he⟩, -⟩ := Solid.size
  fin_cases j <;> fin_cases l <;> first | exact sh_cast ha | exact sh_cast hb | exact sh_cast hc | exact sh_cast hd | exact sh_cast he

theorem boxGood_of_leafOK (hc4 : c < 4) (hH : Hull p0 p1 q0 q1 pv qv) (h : LeafOK c pv qv x0 x1 y0 y1 z0 z1) : BoxGood c p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 := by
  intro p q x y z hb hpq hc
  obtain ⟨μ, hμ, γ, hγ, m, hm, hsq, h⟩ := h
  have hp1 : 16384 * (p + 1) ≤ p1 := by rcases hb.p1 with h | h; exacts [h.le, h.2]
  obtain ⟨w, hw, h1, hp, hq⟩ := hH.hull (16384 * p) (16384 * q) (by linarith [hb.p0]) (by linarith) (by linarith [hb.q0]) (by linarith [hb.q1]) (by linarith)
  have hN' := cN_eq h1 hp hq
  have hC : Cell (cN w (nu pv qv)) (16384 * tq c 1 x y z) ((16384 : ℝ) • uv c 1 x y z) := by rw [hN']; exact hc.scale (by norm_num)
  refine good_of_scale (c := 16384) (k := 16384) (by norm_num) (by norm_num) ?_
  rw [← hN']
  set ν := nu pv qv with hν
  obtain ⟨U, hU⟩ : ∃ U, U = (16384 : ℝ) • uv c 1 x y z := ⟨_, rfl⟩
  have eU : ∀ i : Fin 3, U i = uq c 16384 (16384 * x) (16384 * y) (16384 * z) i := fun i => by
    rw [hU, ← uq_scale]; rfl
  rw [← hU] at hC ⊢
  rw [tq_scale] at hC ⊢
  have hx : (x0 : ℝ) - 16384 ≤ 16384 * x := by linarith [hb.x0]
  have hx' : 16384 * x ≤ (x1 : ℝ) - 16384 := by linarith [hb.x1]
  have hy : (y0 : ℝ) - 16384 ≤ 16384 * y := by linarith [hb.y0]
  have hy' : 16384 * y ≤ (y1 : ℝ) - 16384 := by linarith [hb.y1]
  have hz : (z0 : ℝ) - 16384 ≤ 16384 * z := by linarith [hb.z0]
  have hz' : 16384 * z ≤ (z1 : ℝ) - 16384 := by linarith [hb.z1]
  obtain ⟨A, B, hAB, hAB'⟩ := abs_line (c := c) hx hx' hy hy' hz hz'
  have hneg := mult_nonpos hμ hw h1 hAB' hC
  let C : Fin 8 → Fin 3 → ℝ := fun k i => γ i k
  let N : ℕ → Fin 3 → ℝ := fun v i => ν i v
  have hd : ∀ v k i, (N v ⨯₃ C k) i = (dd ν γ i k v : ℝ) := by
    intro v k i; fin_cases i <;> simp [N, C, crossProduct, dd]
  have hN : cN w ν = ∑ v ∈ range 4, w v • N v := by
    funext i; simp [cN, cmb, N, Finset.sum_apply]
  have hdsum : ∀ (i : ℕ) v, ∑ k : Fin 8, (dd ν γ i k v : ℝ) = 0 := by
    intro i v
    have : ∑ s ∈ range 8, dd ν γ i s v = 0 := by unfold dd; split <;> rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hγ, hγ] <;> ring
    rw [Finset.sum_range] at this
    exact_mod_cast this
  by_cases hU0 : U = 0
  · rw [hU0]; exact good_identity _ _
  refine good_of_gap_pos C cs ?_ ?_
  · funext i
    have := hγ i
    rw [Finset.sum_range] at this
    simp only [C, Finset.sum_apply, Pi.zero_apply]
    exact_mod_cast this
  · -- the gap
    set T := tq c 16384 (16384 * x) (16384 * y) (16384 * z) with hT
    have key : ∀ v < 4, 32768 * (U 0 * U 0 + (U 1 * U 1 + U 2 * U 2)) ≤ 32768 * gap C cs (N v) T U +
        (lM μ ν v 0 * T + (lM μ ν v 1 * U 0 + (lM μ ν v 2 * U 1 + lM μ ν v 3 * U 2)) - (A + B * T) * kM μ ν v) := by
      intro v hv
      let W : Fin 3 → Fin 3 → ℝ := fun i l => (ww ν γ i l v : ℝ)
      let hh : ℝ := ((∑ s ∈ range 8, m s v : ℤ) : ℝ)
      have hW : ∀ i l, W i l = ∑ k, (N v ⨯₃ C k) i * vR (cs k) l := by
        intro i l
        have e : ∀ k : Fin 8, (N v ⨯₃ C k) i * vR (cs k) l = (dd ν γ i k v : ℝ) * (vt l k : ℝ) - Solid.m * (dd ν γ i k v : ℝ) := by
          intro k
          have : ((vt l k : ℕ) : ℝ) = (V (cs k) l : ℝ) + Solid.m := by exact_mod_cast vt_V l k
          rw [hd, this]; unfold vR; ring
        rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, ← mul_sum, hdsum, mul_zero, sub_zero]
        show ((ww ν γ i l v : ℤ) : ℝ) = _
        unfold ww; rw [Finset.sum_range]; push_cast; rfl
      have hhH : ∑ k, H (N v ⨯₃ C k) ≤ hh := by
        have e : ∀ k : Fin 8, H (N v ⨯₃ C k) ≤ (m k v : ℝ) - Solid.m * ((dd ν γ 0 k v : ℝ) + dd ν γ 1 k v + dd ν γ 2 k v) := by
          intro k
          refine H_le fun j => ?_
          have := (Int.cast_le (R := ℝ)).mpr (hm k k.2 v hv j (by omega))
          have e0 : ((vt 0 j : ℕ) : ℝ) = (V j 0 : ℝ) + Solid.m := by exact_mod_cast vt_V' 0 j
          have e1 : ((vt 1 j : ℕ) : ℝ) = (V j 1 : ℝ) + Solid.m := by exact_mod_cast vt_V' 1 j
          have e2 : ((vt 2 j : ℕ) : ℝ) = (V j 2 : ℝ) + Solid.m := by exact_mod_cast vt_V' 2 j
          push_cast at this
          rw [e0, e1, e2] at this
          simp only [dotProduct, Fin.sum_univ_three, hd, vR]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
          linarith
        refine (sum_le_sum fun k _ => e k).trans_eq ?_
        rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, hdsum, hdsum, hdsum]
        show _ = ((∑ s ∈ range 8, m s v : ℤ) : ℝ)
        rw [Finset.sum_range]; push_cast; ring
      -- the inner vertices are vertices, so the coefficient of `t²` isn't positive
      have htr : ww ν γ 0 0 v + (ww ν γ 1 1 v + ww ν γ 2 2 v) - ∑ s ∈ range 8, m s v ≤ 0 := by
        have := sum_le_sum fun s hs => hm s (mem_range.mp hs) v hv s (mem_range.mp hs)
        rw [sum_add_distrib, sum_add_distrib] at this
        unfold ww; linarith
      obtain ⟨s0, s1, s2⟩ := hsq v hv
      have g := le_gap C cs (N v) W hh T U hW hhH
      have bf := box_form hc4 W hh (lM μ ν v) (kM μ ν v) A B (by simp only [W, hh, Fin.val_zero, Fin.val_one, Fin.val_two]; exact_mod_cast htr)
        (by simp only [W, hh, Fin.val_zero, Fin.val_one, Fin.val_two]; exact_mod_cast (by linarith : ww ν γ 0 0 v - (ww ν γ 1 1 v + ww ν γ 2 2 v) - ∑ s ∈ range 8, m s v - 1 ≤ 0))
        (by simp only [W, hh, Fin.val_zero, Fin.val_one, Fin.val_two]; exact_mod_cast (by linarith : ww ν γ 1 1 v - (ww ν γ 0 0 v + ww ν γ 2 2 v) - ∑ s ∈ range 8, m s v - 1 ≤ 0))
        (by simp only [W, hh, Fin.val_zero, Fin.val_one, Fin.val_two]; exact_mod_cast (by linarith : ww ν γ 2 2 v - (ww ν γ 0 0 v + ww ν γ 1 1 v) - ∑ s ∈ range 8, m s v - 1 ≤ 0))
        hx hx' hy hy' hz hz' (fun r hr X Y Z hX hY hZ => ?_)
      · have e0 := eU 0; have e1 := eU 1; have e2 := eU 2
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
        rw [← e0, ← e1, ← e2, ← hT] at bf
        unfold GR at bf
        linarith
      · have i := (Int.cast_le (R := ℝ)).mpr (h r hr v hv)
        rw [Int.cast_add, Mz_real, Int.cast_abs, ← hAB r] at i
        have et : (tC c x0 x1 y0 y1 z0 z1 r : ℝ) = tq c 16384 X Y Z := by unfold tC; rw [tq_cast, cx_real, cy_real, cz_real, hX, hY, hZ]
        have eu : ∀ i, (uC c x0 x1 y0 y1 z0 z1 i r : ℝ) = uq c 16384 X Y Z i := fun i => by unfold uC; rw [uq_cast, cx_real, cy_real, cz_real, hX, hY, hZ]
        rw [← et, ← eu, ← eu, ← eu]
        generalize tC c x0 x1 y0 y1 z0 z1 r = t at i ⊢
        generalize uC c x0 x1 y0 y1 z0 z1 0 r = u0 at i ⊢; generalize uC c x0 x1 y0 y1 z0 z1 1 r = u1 at i ⊢; generalize uC c x0 x1 y0 y1 z0 z1 2 r = u2 at i ⊢
        rw [Int.cast_zero] at i
        refine i.trans_eq ?_
        unfold Fz GR FR
        simp only [W, hh, Fin.val_zero, Fin.val_one, Fin.val_two]
        generalize (∑ s ∈ range 8, m s v) = M
        push_cast; ring
    have s := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (key v (mem_range.mp hv)) (hw v)
    rw [← sum_mul, h1, one_mul] at s
    simp only [mul_add (w _), sum_add_distrib] at s
    have e : ∑ v ∈ range 4, w v * (32768 * gap C cs (N v) T U) = 32768 * ∑ v ∈ range 4, w v * gap C cs (N v) T U := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    rw [e] at s
    have gv := gap_view (range 4) w (fun v _ => hw v) N C cs T U
    rw [hN]
    have pos : 0 < U 0 * U 0 + (U 1 * U 1 + U 2 * U 2) := by
      by_contra hn
      have n0 := mul_self_nonneg (U 0); have n1 := mul_self_nonneg (U 1); have n2 := mul_self_nonneg (U 2)
      have k0 : U 0 = 0 := mul_self_eq_zero.mp (by linarith)
      have k1 : U 1 = 0 := mul_self_eq_zero.mp (by linarith)
      have k2 : U 2 = 0 := mul_self_eq_zero.mp (by linarith)
      exact hU0 (by funext i; fin_cases i; exacts [k0, k1, k2])
    simp only [mul_add] at hneg s
    linarith
end

end CompactSeptopert

end
