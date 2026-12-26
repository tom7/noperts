module

public import Compact.CellGap
public import Compact.Region

@[expose] public section

/-!
# The leaves are correct

`Covered` is the claim for a box: a pose of the box that fits, also with contact, is the identity or in one of the regions. The integer inequalities of a leaf give contacts
whose gap is at least `|u|²`, up to a factor, for all poses of the box (`leafGap_of_leafOK`); so none of them fits, except for the identity. A box outside of the cell is a leaf
without contacts: then the inequality says that the multipliers contribute something positive, which isn't possible in the cell.
-/

namespace Compact

open scoped Matrix

open Kernel Finset

/-- The point `(p, q, x, y, z)` is in the box. The upper end for `p` belongs to the box only at the end of the domain. -/
structure InBox (b : Box) (p q x y z : ℝ) : Prop where
  p0 : (b.p0 : ℝ) ≤ 16384 * (p + 1)
  p1 : 16384 * (p + 1) < b.p1 ∨ b.p1 = 32768 ∧ 16384 * (p + 1) ≤ b.p1
  q0 : (b.q0 : ℝ) ≤ 16384 * (q + 1)
  q1 : 16384 * (q + 1) ≤ b.q1
  x0 : (b.x0 : ℝ) ≤ 16384 * (x + 1)
  x1 : 16384 * (x + 1) ≤ b.x1
  y0 : (b.y0 : ℝ) ≤ 16384 * (y + 1)
  y1 : 16384 * (y + 1) ≤ b.y1
  z0 : (b.z0 : ℝ) ≤ 16384 * (z + 1)
  z1 : 16384 * (z + 1) ≤ b.z1

theorem InBox.p1' {b : Box} {p q x y z : ℝ} (h : InBox b p q x y z) : 16384 * (p + 1) ≤ b.p1 := by
  rcases h.p1 with h | h
  exacts [h.le, h.2]

section
variable {J : Type*} (V : J → Fin 3 → ℝ) (sym : Bool)

/-- **The claim for a box** in chart `c`, with the regions `T`. -/
def Covered (T : List Region) (c : ℕ) (b : Box) : Prop :=
  ∀ p q x y z : ℝ, InBox b p q x y z → InDomain sym p q (tq c 1 x y z) (uv c 1 x y z) → Fits V ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) →
    Handled T p q (tq c 1 x y z) (uv c 1 x y z)

/-- One list of contacts serves all poses of the box. -/
def LeafGap [Fintype J] [Nonempty J] (c : ℕ) (b : Box) : Prop :=
  ∃ (C : Fin 8 → Fin 3 → ℝ) (s : Fin 8 → J), ∑ k, C k = 0 ∧ ∀ p q x y z : ℝ, InBox b p q x y z → InDomain sym p q (tq c 1 x y z) (uv c 1 x y z) →
    uv c 1 x y z ⬝ᵥ uv c 1 x y z ≤ 16384 * gap V C s ![1, p, q] (tq c 1 x y z) (uv c 1 x y z)

variable {V sym}

theorem LeafGap.covered [Fintype J] [Nonempty J] {c : ℕ} {b : Box} (h : LeafGap V sym c b) (T : List Region) : Covered V sym T c b := by
  obtain ⟨C, s, hC, h⟩ := h
  intro p q x y z hb hd hf
  refine Or.inl (by_contra fun h0 => not_fits_of_gap_pos C s hC ?_ hf)
  have : 0 < uv c 1 x y z ⬝ᵥ uv c 1 x y z := lt_of_le_of_ne (by simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg _) fun e => h0 (dotProduct_self_eq_zero.mp e.symm)
  linarith [h p q x y z hb hd]

end

section
variable {c : ℕ} {b : Box} {pv qv : ℕ → ℤ}

theorem tq_scale (c : ℕ) (x y z : ℝ) : 16384 * tq c 1 x y z = tq c 16384 (16384 * x) (16384 * y) (16384 * z) := by unfold tq; split <;> ring
theorem uq_scale (c : ℕ) (x y z : ℝ) (i : ℕ) : 16384 * uq c 1 x y z i = uq c 16384 (16384 * x) (16384 * y) (16384 * z) i := by
  unfold uq; split <;> split <;> ring
theorem tq_cast (c : ℕ) (x y z : ℤ) : ((tq c 16384 x y z : ℤ) : ℝ) = tq c 16384 (x : ℝ) y z := by unfold tq; split <;> simp
theorem uq_cast (c : ℕ) (x y z : ℤ) (i : ℕ) : ((uq c 16384 x y z i : ℤ) : ℝ) = uq c 16384 (x : ℝ) y z i := by unfold uq; split <;> split <;> simp

/-- The pose in scaled coordinates. -/
theorem cN_eq {w : ℕ → ℝ} {p q : ℝ} (h1 : ∑ v ∈ range 4, w v = 1) (hp : ∑ v ∈ range 4, w v * pv v = 16384 * p)
    (hq : ∑ v ∈ range 4, w v * qv v = 16384 * q) : cN w (nu pv qv) = (16384 : ℝ) • ![1, p, q] := by
  have h0 : cmb w (fun _ => 16384) = 16384 := by unfold cmb; rw [← sum_mul, h1]; norm_num
  funext i
  fin_cases i <;> simp [cN] <;> first | exact h0 | exact hp | exact hq

theorem cx_real (x0 x1 r : ℕ) : ((cx x0 x1 r : ℤ) : ℝ) = if r % 2 = 0 then (x0 : ℝ) - 16384 else (x1 : ℝ) - 16384 := by unfold cx; split <;> push_cast <;> rfl
theorem cy_real (y0 y1 r : ℕ) : ((cy y0 y1 r : ℤ) : ℝ) = if r / 2 % 2 = 0 then (y0 : ℝ) - 16384 else (y1 : ℝ) - 16384 := by unfold cy; split <;> push_cast <;> rfl
theorem cz_real (z0 z1 r : ℕ) : ((cz z0 z1 r : ℤ) : ℝ) = if r / 4 % 2 = 0 then (z0 : ℝ) - 16384 else (z1 : ℝ) - 16384 := by unfold cz; split <;> push_cast <;> rfl

/-- An affine function of `t` for `|t|`. -/
theorem abs_line {X Y Z : ℝ} (hx : (b.x0 : ℝ) - 16384 ≤ X) (hx' : X ≤ (b.x1 : ℝ) - 16384) (hy : (b.y0 : ℝ) - 16384 ≤ Y) (hy' : Y ≤ (b.y1 : ℝ) - 16384)
    (hz : (b.z0 : ℝ) - 16384 ≤ Z) (hz' : Z ≤ (b.z1 : ℝ) - 16384) :
    ∃ A B : ℝ, (∀ r, A + B * (tC c b r : ℝ) = |(tC c b r : ℝ)|) ∧ |tq c 16384 X Y Z| ≤ A + B * tq c 16384 X Y Z := by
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

/-- **The leaf is correct.** -/
theorem leafGap_of_leafOK {P : Solid} {sym : Bool} (hc4 : c < 4) (hH : Hull sym b pv qv) (h : LeafOK P sym c pv qv b) : LeafGap P.vert sym c b := by
  obtain ⟨μ, hμ, hμ0, γ, xs, hγ, hxs, m, hm, hsq, h⟩ := h
  choose idx hidx using fun s => List.mem_iff_get.mp (hxs s)
  let C : Fin 8 → Fin 3 → ℝ := fun k i => γ i k
  let s : Fin 8 → Fin P.pts.length := fun k => idx k
  refine ⟨C, s, ?_, fun p q x y z hb hd => ?_⟩
  · funext i
    have := hγ i
    rw [Finset.sum_range] at this
    simp only [C, Finset.sum_apply, Pi.zero_apply]
    exact_mod_cast this
  obtain ⟨w, hw, h1, hp, hq⟩ := hH.hull (16384 * p) (16384 * q) (by linarith [hb.p0]) (by linarith [hb.p1']) (by linarith [hb.q0]) (by linarith [hb.q1])
    (fun hs => by linarith [(hd hs).1])
  have hN' := cN_eq h1 hp hq
  set ν := nu pv qv with hν
  -- the scaled pose
  obtain ⟨U, hU⟩ : ∃ U, U = (16384 : ℝ) • uv c 1 x y z := ⟨_, rfl⟩
  have eU : ∀ i : Fin 3, U i = uq c 16384 (16384 * x) (16384 * y) (16384 * z) i := fun i => by
    rw [hU, ← uq_scale]; rfl
  set t := tq c 16384 (16384 * x) (16384 * y) (16384 * z) with ht
  have hC : sym = true → Cell (cN w ν) t U := fun hs => by
    rw [hN', hU, ht, ← tq_scale]; exact (hd hs).2.scale (by norm_num)
  have hx : (b.x0 : ℝ) - 16384 ≤ 16384 * x := by linarith [hb.x0]
  have hx' : 16384 * x ≤ (b.x1 : ℝ) - 16384 := by linarith [hb.x1]
  have hy : (b.y0 : ℝ) - 16384 ≤ 16384 * y := by linarith [hb.y0]
  have hy' : 16384 * y ≤ (b.y1 : ℝ) - 16384 := by linarith [hb.y1]
  have hz : (b.z0 : ℝ) - 16384 ≤ 16384 * z := by linarith [hb.z0]
  have hz' : 16384 * z ≤ (b.z1 : ℝ) - 16384 := by linarith [hb.z1]
  obtain ⟨A, B, hAB, hAB'⟩ := abs_line (c := c) hx hx' hy hy' hz hz'
  rw [← ht] at hAB'
  -- the multipliers
  let M : ℕ → ℝ := fun v => lM μ ν v 0 * t + (lM μ ν v 1 * U 0 + (lM μ ν v 2 * U 1 + lM μ ν v 3 * U 2)) - (A + B * t) * kM μ ν v
  have hneg : ∑ v ∈ range 4, w v * M v ≤ 0 := by
    cases sym with
    | true => exact mult_nonpos hμ hw h1 hAB' (hC rfl)
    | false => simp [M, hμ0 rfl, Mul.none, lM, kM]
  let N : ℕ → Fin 3 → ℝ := fun v i => ν i v
  have hd : ∀ v k i, (N v ⨯₃ C k) i = (dd ν γ i k v : ℝ) := by
    intro v k i; fin_cases i <;> simp [N, C, crossProduct, dd]
  have hN : cN w ν = ∑ v ∈ range 4, w v • N v := by
    funext i; simp [cN, cmb, N, Finset.sum_apply]
  have key : ∀ v < 4, 32768 * (U 0 * U 0 + (U 1 * U 1 + U 2 * U 2)) ≤ 32768 * gap P.vert C s (N v) t U + P.unit * M v := by
    intro v hv
    let W : Fin 3 → Fin 3 → ℝ := fun i l => (ww ν γ xs i l v : ℝ)
    let hh : ℝ := ((∑ s ∈ range 8, m s v : ℤ) : ℝ)
    have hW : ∀ i l, W i l = ∑ k, (N v ⨯₃ C k) i * P.vert (s k) l := by
      intro i l
      have e : ∀ k : Fin 8, (N v ⨯₃ C k) i * P.vert (s k) l = (dd ν γ i k v : ℝ) * coord l (xs k) := fun k => by
        rw [hd, Solid.vert, vec_apply]; congr 3; exact hidx k
      rw [sum_congr rfl fun k _ => e k]
      show ((ww ν γ xs i l v : ℤ) : ℝ) = _
      unfold ww; rw [Finset.sum_range]; push_cast; rfl
    have hhH : ∑ k, H P.vert (N v ⨯₃ C k) ≤ hh := by
      have e : ∀ k : Fin 8, H P.vert (N v ⨯₃ C k) ≤ (m k v : ℝ) := by
        intro k
        refine H_le fun j => ?_
        have := (Int.cast_le (R := ℝ)).mpr (hm k k.2 v hv P.pts[j] (List.getElem_mem _))
        push_cast at this
        simp only [dotProduct, Fin.sum_univ_three, hd, Solid.vert, vec_apply]
        exact this
      refine (sum_le_sum fun k _ => e k).trans_eq ?_
      show _ = ((∑ s ∈ range 8, m s v : ℤ) : ℝ)
      rw [Finset.sum_range]; push_cast; rfl
    -- the inner vertices are vertices, so the coefficient of `t²` isn't positive
    have htr : ww ν γ xs 0 0 v + (ww ν γ xs 1 1 v + ww ν γ xs 2 2 v) - ∑ s ∈ range 8, m s v ≤ 0 := by
      have := sum_le_sum fun s hs => hm s (mem_range.mp hs) v hv (xs s) (hxs s)
      rw [sum_add_distrib, sum_add_distrib] at this
      unfold ww; linarith
    obtain ⟨s0, s1, s2⟩ := hsq v hv
    have g := le_gap C s (N v) W hh t U hW hhH
    have bf := box_form hc4 W hh (fun i => P.unit * lM μ ν v i) (P.unit * kM μ ν v) A B
      (by simp only [W, hh, Fin.val_zero, Fin.val_one, Fin.val_two]; exact_mod_cast htr)
      (by simp only [W, hh, Fin.val_zero, Fin.val_one, Fin.val_two]; exact fun hc => by have := s0 hc; exact_mod_cast (by linarith : ww ν γ xs 0 0 v - (ww ν γ xs 1 1 v + ww ν γ xs 2 2 v) - ∑ s ∈ range 8, m s v - 1 ≤ 0))
      (by simp only [W, hh, Fin.val_zero, Fin.val_one, Fin.val_two]; exact fun hc => by have := s1 hc; exact_mod_cast (by linarith : ww ν γ xs 1 1 v - (ww ν γ xs 0 0 v + ww ν γ xs 2 2 v) - ∑ s ∈ range 8, m s v - 1 ≤ 0))
      (by simp only [W, hh, Fin.val_zero, Fin.val_one, Fin.val_two]; exact fun hc => by have := s2 hc; exact_mod_cast (by linarith : ww ν γ xs 2 2 v - (ww ν γ xs 0 0 v + ww ν γ xs 1 1 v) - ∑ s ∈ range 8, m s v - 1 ≤ 0))
      hx hx' hy hy' hz hz' (fun r hr X Y Z hX hY hZ => ?_)
    · have e0 := eU 0; have e1 := eU 1; have e2 := eU 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
      rw [← e0, ← e1, ← e2, ← ht] at bf
      unfold GR at bf
      simp only [M]
      linarith
    · have i := (Int.cast_le (R := ℝ)).mpr (h r hr v hv)
      rw [Int.cast_add, Int.cast_mul, Mz_real, Int.cast_abs, ← hAB r] at i
      have et : (tC c b r : ℝ) = tq c 16384 X Y Z := by unfold tC; rw [tq_cast, cx_real, cy_real, cz_real, hX, hY, hZ]
      have eu : ∀ i, (uC c b i r : ℝ) = uq c 16384 X Y Z i := fun i => by unfold uC; rw [uq_cast, cx_real, cy_real, cz_real, hX, hY, hZ]
      rw [← et, ← eu, ← eu, ← eu]
      generalize tC c b r = t at i ⊢
      generalize uC c b 0 r = u0 at i ⊢; generalize uC c b 1 r = u1 at i ⊢; generalize uC c b 2 r = u2 at i ⊢
      rw [Int.cast_zero] at i
      refine i.trans_eq ?_
      unfold Fz GR FR
      simp only [W, hh, Fin.val_zero, Fin.val_one, Fin.val_two]
      generalize (∑ s ∈ range 8, m s v) = M
      push_cast; ring
  -- the combination of the corner views
  have S := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (key v (mem_range.mp hv)) (hw v)
  rw [← sum_mul, h1, one_mul] at S
  simp only [mul_add (w _), sum_add_distrib] at S
  have e1 : ∑ v ∈ range 4, w v * (32768 * gap P.vert C s (N v) t U) = 32768 * ∑ v ∈ range 4, w v * gap P.vert C s (N v) t U := by
    rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
  have e2 : ∑ v ∈ range 4, w v * (P.unit * M v) = P.unit * ∑ v ∈ range 4, w v * M v := by
    rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
  rw [e1, e2] at S
  have g1 := gap_view (V := P.vert) (range 4) w (fun v _ => hw v) N C s t U
  have et : t = 16384 * tq c 1 x y z := (tq_scale c x y z).symm
  rw [← hN, hN', et, hU] at g1
  have g2 := g1.trans (gap_scale C s _ _ _ (by norm_num))
  have g3 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) P.unit) hneg
  have e3 : U 0 * U 0 + (U 1 * U 1 + U 2 * U 2) = 16384 ^ 2 * (uv c 1 x y z ⬝ᵥ uv c 1 x y z) := by
    rw [hU]; simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
  rw [e3, et, hU] at S
  linarith
end

end Compact

end
