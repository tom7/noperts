module

public import MinimalityExtra.TricappedInequalities.CornerTwo.Inequality
public import MinimalityExtra.TricappedInequalities.InnerShapeInequalities

/-!
# Parallel sides: the cap `6` above the corner `2`

The statement `CornerTwo` about nine numbers, from the tests in `CornerTwo.Inequality`. The rows `EL`, `ML` and `NR` are not used.
-/

@[expose] public section

namespace MinimalityExtra.TricappedInnerShapeInequalities

open SecondCorner

/-- **The cap `6` above the corner `2`.** -/
theorem cornerTwo : CornerTwo := by
  intro n R T t hT hek Y HY z F X E H H'
  have N := signs R
  have hs1 : n.s < 1 := sub_pos.1 N.s1
  have TD := hT.TD
  have hl0 : 0 < n.q - (1 - n.s) := by linarith [hT.st, hT.tq]
  have t0 := N.s1.trans_le hT.st
  have T0 : 0 < T := pos_of_mul_pos_right (t0.trans hT.tT) R.r0.le
  have hb : n.b = 1 - n.s + n.r * n.s := rfl
  have hy := sub_pos.2 HY.bY
  have eB : n.B = n.b + n.e := rfl
  have eJ : n.J = n.r * n.s + n.q := rfl
  have eG : n.G = n.r + n.q - n.r * n.q := rfl
  have B0 := N.B0
  have N0 : 0 < n.b + z := add_pos_of_pos_of_nonneg N.b0 H.z0
  suffices g : 0 < (E + n.B * X - n.e * (n.b + z)) + (Y - n.b) * (z + n.B * F - n.e) by
    unfold Num.goal; linarith
  rcases le_or_gt (n.a * n.P / (n.a + n.s * n.D + n.p * n.e)) (n.a / n.s) with hρ | hρ
  swap
  · have eρ : n.rho = n.a * n.P / (n.a + n.s * n.D + n.p * n.e) := max_eq_right hρ.le
    have M0 : 0 < n.a + n.s * n.D + n.p * n.e := add_pos (add_pos N.a0 (mul_pos R.s0 N.D0)) (mul_pos N.p0 R.e0)
    rw [div_lt_div_iff₀ R.s0 M0, mul_assoc] at hρ
    have h1 := lt_of_mul_lt_mul_left hρ N.a0.le
    exact pos_of_rho_large R.s0 N.p0 R.r0 N.q0 R.r1 hs1 R.e0 hb eB eJ eG rfl hl0 HY.bY H.z0 H.c1 H.ten H.E' N.ρ0 (le_rho_mul R)
      (rho_large R.s0 hs1 N.p0 R.e0 N.D0 N.a0 (by rw [eρ, div_mul_cancel₀ _ M0.ne']; rfl) (by rw [mul_comm n.s (_ + _)]; exact h1.le))
  have eρ : n.rho * n.s = n.p - n.s := by rw [Num.rho, max_eq_left hρ, div_mul_cancel₀ _ R.s0.ne']; rfl
  obtain ⟨m, hm⟩ : ∃ m, m = n.s * n.q - (1 - n.s) := ⟨_, rfl⟩
  have pE := row_E (q := n.q) R.s0.le eρ H.ten
  rw [← hm] at pE
  have hh := mul_pos N.s1 (sub_pos.2 R.p1)
  have pE' : m * (n.b + z) ≤ n.p * E := by linarith [mul_pos hh N0]
  have hE : m * (n.b + z) ≤ E := by
    refine le_of_mul_le_mul_left ?_ N.p0
    have : 0 ≤ (1 - n.p) * (m + (1 - n.s)) := by
      rw [hm]; linarith [mul_pos (sub_pos.2 R.p1) (mul_pos R.s0 N.q0)]
    linarith [mul_nonneg this N0.le]
  -- the constant term
  have hqD : n.r * (1 - n.q) + (1 - n.s) ≤ n.r * n.D := by
    have := mul_lt_mul_of_pos_left R.lev R.r0
    rw [mul_add, mul_div_cancel₀ _ R.r0.ne'] at this
    exact this.le
  have rD := mul_lt_mul_of_pos_left R.D1 R.r0
  have DT := lt_mul_third R.s0 R.sp R.p1 R.r1 N.D0 hT.st hT.tT T0 HY.bY HY.DY HY.top
  obtain ⟨KI, hKI⟩ : ∃ KI, KI = n.G - n.r * (T - t + (1 - n.D)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = n.q * (n.q - (1 - n.D)) + n.r * n.p * (n.q - t) + n.r * T * (1 - n.q) + n.s * KI := ⟨_, rfl⟩
  have row := H'.F1
  rw [← hKI, ← hC] at row
  obtain ⟨KI0, hC1⟩ := constant_ge R.sp R.r0 hl0 rfl eG hKI hC hT.st R.q1 R.r1 N.q0 hs1 TD hT.tq.le
  have C0 : 0 < C := by linarith [mul_pos hl0 N.G0, mul_pos N.G0 N.D0]
  have hC2 := constant_le' R.p1 R.r0 rfl eG hC hT.st N.b0 hb R.q1 TD hT.tq.le
  -- the tests
  have hw : n.s * (1 - n.s + n.r * (1 - n.q)) ≤ n.b * n.r := by
    linarith [mul_le_mul_of_nonneg_left hqD R.s0.le, mul_le_mul_of_nonneg_left R.sD R.r0.le, mul_le_mul_of_nonneg_left R.p1.le (mul_pos R.r0 N.b0).le]
  obtain ⟨i, hi, G⟩ := tests hs1 N.q0 R.q1 R.r0 R.r1 (by linarith) hb eJ eG rfl rfl rfl hm hw
  have eq : n.e ≤ n.q := by
    rcases hek with h | h
    · have : n.k = n.p + n.q - 1 := rfl
      linarith [R.p1]
    · exact (h.trans hT.tq).le
  have hei : n.e ≤ i := by rcases hi with rfl | rfl; exacts [R.es.le, eq]
  have i0 := R.e0.trans_le hei
  have him : 0 ≤ i - m := by
    have h1 := mul_pos R.s0 (sub_pos.2 R.q1)
    have h2 := mul_pos N.q0 N.s1
    rw [hm]
    rcases hi with h | h <;> rw [h] <;> linarith [N.s1]
  have H0 : 0 < n.q - (1 - n.s) + n.r * (1 - n.s) := add_pos hl0 (mul_pos R.r0 N.s1)
  have m0 : 0 < V n.s n.b m i → 0 < m := fun h => by
    rw [V] at h
    exact pos_of_mul_pos_right (a := n.s + (n.b + i)) (by linarith [mul_pos R.s0 i0]) (by linarith [R.s0, N.b0])
  have hI := I_ge (e := n.e) B0.le H.c1 hE R.s0.le
  have hS : 0 < m → _ := fun h => S_ge R.s0.le R.r0.le N.q0.le hl0.le B0.le h.le hb eB eJ eG rfl H.z0 H.c1 hE H.E'
  rcases G with ⟨hV, hR⟩ | ⟨c, c1, hV, hK, hZ⟩ | ⟨hF, hV⟩
  · exact pos_of_ends R.s0 N.b0 N.J0 (mul_pos (mul_pos R.r0 hl0) R.s0).le R.e0.le hei eB (m0 hV) hy H.z0 hI (hS (m0 hV)) hV hR
  · exact pos_of_cut R.s0 N.b0 N.J0 N.q0 H0 R.e0.le hei eB c1 (m0 hV) hy H.z0 hI (hS (m0 hV)) rfl
      (fun h => F_ge (κ := n.ka Y) R.s0 R.sp R.p1 R.r0 R.r1 N.b0 hb rfl rfl N.D0 R.D1 HY.DY rfl (one_pos.trans c1) (by
          linarith) H.z0 H.F0 H.c1 pE' H.LL)
      hV hK hZ
  · have h5 := constant_lt R.sp R.p1 R.r0 hl0 rfl eG hKI hC hT.st i0 R.q1 hs1 rfl H0 rfl N.D0 TD hT.tT DT hF
    obtain ⟨F0, S0⟩ := S_pos N.b0 R.e0.le hei eB N.G0 N.D0 C0 KI0 H.z0 row h5
    refine add_pos ?_ (mul_pos hy S0)
    rcases hV with hV | ⟨h1, h2⟩
    · refine pos_of_mul_pos_right (a := n.s) (lt_of_lt_of_le (mul_pos ?_ N0) hI) R.s0.le
      have := affine_pos (a := (n.s + n.b) * m) (c := m - n.s) (mul_pos (add_pos R.s0 N.b0) (m0 hV)) (by rw [V] at hV; linarith) R.e0.le hei
      rw [eB]; linarith
    · exact I_pos R.s0 R.r0 N.b0 R.e0.le hei eB N.G0 N.D0 R.D1 (by linarith) C0 H.z0 F0 H.E0 H.A H.wl hE row h5 him hC2 h1 h2

end MinimalityExtra.TricappedInnerShapeInequalities
