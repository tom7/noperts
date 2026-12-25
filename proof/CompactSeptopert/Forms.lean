module

public import CompactSeptopert.Arith

@[expose] public section

/-!
# The arithmetic of the checker: the coefficients of the form

`forms_spec`: if the test `forms` succeeds, the inequality of the box holds for each corner view, each corner of the rectangle, each end and the polar form, and
each choice of the penalties.
-/

namespace CompactSeptopert.Kernel

set_option exponentiation.threshold 100000

theorem natAdd (x y : ℕ) : Nat.add x y = x + y := rfl
theorem natMul (x y : ℕ) : Nat.mul x y = x * y := rfl
theorem natSub (x y : ℕ) : Nat.sub x y = x - y := rfl
theorem sb_cast (x y : ℕ) : ((sb x y : ℕ) : ZMod M1) = x + (-1) * y := by
  show ((x + N1 * y : ℕ) : ZMod M1) = _
  rw [Nat.cast_add, Nat.cast_mul, N1_cast]

theorem P4_neg (f : ℕ → ℤ) : (-1) * P4 f = P4 fun v => -f v := by
  have := P4_smul (-1) f; push_cast at this; rw [this]; congr 1; funext v; ring
theorem P16_two (f : ℕ → ℕ → ℤ) : 2 * P16 f = P16 fun j v => 2 * f j v := by
  have := P16_smul 2 f; push_cast at this; exact this
theorem P16_S (f : ℕ → ℕ → ℤ) : 16384 * P16 f = P16 fun j v => 16384 * f j v := by
  have := P16_smul 16384 f; push_cast at this; exact this
theorem P16_SS (f : ℕ → ℕ → ℤ) : 268435456 * P16 f = P16 fun j v => 268435456 * f j v := by
  have := P16_smul 268435456 f; push_cast at this; exact this

theorem oneab_PR : ((oneab : ℕ) : ZMod M1) = PR fun _ => 1 := by
  rw [oneab_cast]; unfold PR; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
theorem oneabS_PR : ((oneabS : ℕ) : ZMod M1) = PR fun _ => 16384 := by
  unfold oneabS S; rw [Nat.cast_mul, oneab_PR]; have := PR_smul 16384 fun _ => 1; push_cast at this ⊢; simpa using this
theorem oneabS2_PR : ((oneabS2 : ℕ) : ZMod M1) = PR fun _ => 268435456 := by
  unfold oneabS2 SS; rw [Nat.cast_mul, oneab_PR]; have := PR_smul 268435456 fun _ => 1; push_cast at this ⊢; simpa using this

/-- The square coefficient of `t`, …: the formulas of the checker for one corner. -/
def cU (w : ℕ → ℕ → ℕ → ℤ) (h : ℕ → ℤ) (v : ℕ) : ℤ := 2 * (268435456 * (w 0 0 v + w 1 1 v + (w 2 2 v + -h v)))
def cR (σ : ℤ) (w : ℕ → ℕ → ℕ → ℤ) (a b : ℤ) (v : ℕ) : ℤ :=
  2 * (σ * 32768 * (b * (w 1 0 v + -w 0 1 v) + (a * (w 0 2 v + -w 2 0 v) + 16384 * (w 2 1 v + -w 1 2 v))))
def cS (w : ℕ → ℕ → ℕ → ℤ) (h : ℕ → ℤ) (a b : ℤ) (v : ℕ) : ℤ :=
  2 * (268435456 * (w 0 0 v + -h v + -(w 1 1 v + w 2 2 v)) + (a ^ 2 * (w 1 1 v + -h v + -(w 0 0 v + w 2 2 v)) + b ^ 2 * (w 2 2 v + -h v + -(w 0 0 v + w 1 1 v))) +
    2 * (16384 * (a * (w 0 1 v + w 1 0 v) + b * (w 0 2 v + w 2 0 v)) + a * b * (w 1 2 v + w 2 1 v)))

theorem abs_mul_le {x y X Y : ℤ} (h1 : |x| ≤ X) (h2 : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

section bounds
variable {w : ℕ → ℕ → ℕ → ℤ} {h : ℕ → ℤ} {a b σ : ℤ} {v : ℕ}

theorem bnd_cU (hw : ∀ i l, |w i l v| ≤ 2 ^ 41) (hh : |h v| ≤ 2 ^ 44) : |cU w h v| ≤ 2 ^ 77 := by
  have := abs_le.mp hh
  have h0 := abs_le.mp (hw 0 0); have h1 := abs_le.mp (hw 1 1); have h2 := abs_le.mp (hw 2 2)
  unfold cU; rw [abs_le]; constructor <;> linarith [this.1, this.2, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem bnd_cR (hσ : |σ| ≤ 1) (hw : ∀ i l, |w i l v| ≤ 2 ^ 41) (ha : |a| ≤ 16384) (hb : |b| ≤ 16384) : |cR σ w a b v| ≤ 2 ^ 77 := by
  have h2 : ∀ i l i' l', |w i l v + -w i' l' v| ≤ 2 ^ 42 := fun i l i' l' => by
    have h0 := abs_le.mp (hw i l); have h1 := abs_le.mp (hw i' l'); rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have e1 := abs_le.mp (abs_mul_le hσ (abs_mul_le hb (h2 1 0 0 1)))
  have e2 := abs_le.mp (abs_mul_le hσ (abs_mul_le ha (h2 0 2 2 0)))
  have e3 := abs_le.mp (abs_mul_le hσ (h2 2 1 1 2))
  have : cR σ w a b v = 65536 * (σ * (b * (w 1 0 v + -w 0 1 v))) + 65536 * (σ * (a * (w 0 2 v + -w 2 0 v))) + 1073741824 * (σ * (w 2 1 v + -w 1 2 v)) := by
    unfold cR; ring
  rw [this, abs_le]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

theorem bnd_cS (hw : ∀ i l, |w i l v| ≤ 2 ^ 41) (hh : |h v| ≤ 2 ^ 44) (ha : |a| ≤ 16384) (hb : |b| ≤ 16384) : |cS w h a b v| ≤ 2 ^ 76 := by
  have q := abs_le.mp hh
  have h3 : ∀ i j k, |w i i v + -h v + -(w j j v + w k k v)| ≤ 2 ^ 44 + 3 * 2 ^ 41 := fun i j k => by
    have h0 := abs_le.mp (hw i i); have h1 := abs_le.mp (hw j j); have h2 := abs_le.mp (hw k k)
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, q.1, q.2]
  have h2 : ∀ i l i' l', |w i l v + w i' l' v| ≤ 2 ^ 42 := fun i l i' l' => by
    have h0 := abs_le.mp (hw i l); have h1 := abs_le.mp (hw i' l'); rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have e0 := abs_le.mp (h3 0 1 2)
  have e1 := abs_le.mp (abs_mul_le (abs_mul_le ha ha) (h3 1 0 2))
  have e2 := abs_le.mp (abs_mul_le (abs_mul_le hb hb) (h3 2 0 1))
  have e3 := abs_le.mp (abs_mul_le ha (h2 0 1 1 0))
  have e4 := abs_le.mp (abs_mul_le hb (h2 0 2 2 0))
  have e5 := abs_le.mp (abs_mul_le (abs_mul_le ha hb) (h2 1 2 2 1))
  have : cS w h a b v = 536870912 * (w 0 0 v + -h v + -(w 1 1 v + w 2 2 v)) + 2 * (a * a * (w 1 1 v + -h v + -(w 0 0 v + w 2 2 v))) +
      2 * (b * b * (w 2 2 v + -h v + -(w 0 0 v + w 1 1 v))) + 65536 * (a * (w 0 1 v + w 1 0 v)) + 65536 * (b * (w 0 2 v + w 2 0 v)) +
      4 * (a * b * (w 1 2 v + w 2 1 v)) := by unfold cS; ring
  rw [this, abs_le]
  constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2]
end bounds

theorem forms_spec {t2 tr r2 sg W00 W11 W22 W01 W10 W02 W20 W12 W21 nh A B AB AA BB wa wb x2 xr y2 : ℕ} (t r s : ℕ → ℕ)
    (ht : t2 = t 0 + t 1 * R1 + t 2 * R2) (hr : tr = r 0 + r 1 * R1 + r 2 * R2) (hs : r2 = s 0 + s 1 * R1 + s 2 * R2)
    (bt : ∀ j < 3, t j ≤ 2 ^ 29) (br : ∀ j < 3, r j ≤ 2 ^ 29) (bs : ∀ j < 3, s j ≤ 2 ^ 29) (bwa : wa ≤ 2 ^ 30) (bwb : wb ≤ 2 ^ 30)
    {σ : ℤ} (hσ : |σ| ≤ 1) (hsg : (sg : ZMod M1) = (σ : ZMod M1)) (w : ℕ → ℕ → ℕ → ℤ) (h : ℕ → ℤ)
    (h00 : (W00 : ZMod M1) = P4 (w 0 0)) (h11 : (W11 : ZMod M1) = P4 (w 1 1)) (h22 : (W22 : ZMod M1) = P4 (w 2 2))
    (h01 : (W01 : ZMod M1) = P4 (w 0 1)) (h10 : (W10 : ZMod M1) = P4 (w 1 0)) (h02 : (W02 : ZMod M1) = P4 (w 0 2))
    (h20 : (W20 : ZMod M1) = P4 (w 2 0)) (h12 : (W12 : ZMod M1) = P4 (w 1 2)) (h21 : (W21 : ZMod M1) = P4 (w 2 1))
    (hnh : (nh : ZMod M1) = P4 fun v => -h v) (α β : ℕ → ℤ)
    (hA : (A : ZMod M1) = PR α) (hB : (B : ZMod M1) = PR β) (hAB : (AB : ZMod M1) = PR fun j => α j * β j)
    (hAA : (AA : ZMod M1) = PR fun j => α j ^ 2) (hBB : (BB : ZMod M1) = PR fun j => β j ^ 2) (e2 er f2 : ℕ → ℕ → ℤ)
    (hx2 : (x2 : ZMod M1) = P16 e2) (hxr : (xr : ZMod M1) = P16 er) (hy2 : (y2 : ZMod M1) = P16 f2)
    (bw : ∀ i l, ∀ v < 4, |w i l v| ≤ 2 ^ 41) (bh : ∀ v < 4, |h v| ≤ 2 ^ 44) (bα : ∀ j < 4, |α j| ≤ 16384) (bβ : ∀ j < 4, |β j| ≤ 16384)
    (b2 : ∀ j < 4, ∀ v < 4, |e2 j v| ≤ 2 ^ 76) (b3 : ∀ j < 4, ∀ v < 4, |er j v| ≤ 2 ^ 76) (b4 : ∀ j < 4, ∀ v < 4, |f2 j v| ≤ 2 ^ 76)
    (H : forms t2 tr r2 sg W00 W11 W22 W01 W10 W02 W20 W12 W21 nh A B AB AA BB wa wb x2 xr y2 = true) :
    ∀ k < 4, ∀ j < 3, ∀ c < 4, ∀ v < 4,
      (s j : ℤ) * ((k % 2 : ℕ) * (wa * (w 1 1 v - w 0 0 v - w 2 2 v - h v)) + (k / 2 : ℕ) * (wb * (w 2 2 v - w 0 0 v - w 1 1 v - h v))) ≤
        2 * (t j * (e2 c v + cU w h v) + r j * (er c v + cR σ w (α c) (β c) v) + s j * (f2 c v + cS w h (α c) (β c) v)) := by
  have lt : ∀ {x y : ℤ}, |x| ≤ 2 ^ 76 → |y| ≤ 2 ^ 77 → |x + y| < 2 ^ 78 := fun h1 h2 => by
    rw [abs_le] at h1 h2; rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have bU : ∀ j < 4, ∀ v < 4, |e2 j v + cU w h v| < 2 ^ 78 := fun j hj v hv => lt (b2 j hj v hv) (bnd_cU (fun i l => bw i l v hv) (bh v hv))
  have bR : ∀ j < 4, ∀ v < 4, |er j v + cR σ w (α j) (β j) v| < 2 ^ 78 :=
    fun j hj v hv => lt (b3 j hj v hv) (bnd_cR hσ (fun i l => bw i l v hv) (bα j hj) (bβ j hj))
  have bS : ∀ j < 4, ∀ v < 4, |f2 j v + cS w h (α j) (β j) v| < 2 ^ 78 :=
    fun j hj v hv => lt (b4 j hj v hv) ((bnd_cS (fun i l => bw i l v hv) (bh v hv) (bα j hj) (bβ j hj)).trans (by norm_num))
  have bP : ∀ i j k, ∀ c < 4, ∀ v < 4, |(fun (_ v : ℕ) => w i i v + w j j v + -(w k k v + -h v)) c v| ≤ 2 ^ 48 := fun i j k c _ v hv => by
    have q := abs_le.mp (bh v hv)
    have h0 := abs_le.mp (bw i i v hv); have h1 := abs_le.mp (bw j j v hv); have h2 := abs_le.mp (bw k k v hv)
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, q.1, q.2]
  have l48 : ∀ {f : ℕ → ℕ → ℤ}, (∀ c < 4, ∀ v < 4, |f c v| ≤ 2 ^ 48) → ∀ c < 4, ∀ v < 4, |f c v| < 2 ^ 78 :=
    fun h c hc v hv => (h c hc v hv).trans_lt (by norm_num)
  have u1 := bi_spec (x := Nat.add x2 (Nat.mul 2 (Nat.mul oneabS2 (Nat.add (Nat.add W00 W11) (Nat.add W22 nh))))) (f := fun j v => e2 j v + cU w h v) (by
    simp only [natAdd, natMul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h00, h11, h22, hnh, hx2, oneabS2_PR, P4_add, PR_mul, P16_two, P16_S, P16_add, cU]) bU
  have u2 := bi_spec (x := Nat.add xr (Nat.mul 2 (Nat.mul (Nat.mul sg S2') (Nat.add (Nat.mul B (sb W10 W01)) (Nat.add (Nat.mul A (sb W02 W20)) (Nat.mul oneabS (sb W21 W12)))))))
    (f := fun j v => er j v + cR σ w (α j) (β j) v) (by
    have : (((σ * 32768 : ℤ)) : ZMod M1) = σ * 32768 := by push_cast; ring
    simp only [natAdd, natMul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sb_cast, h01, h10, h02, h20, h12, h21, hxr, hA, hB, hsg, S2', oneabS_PR, P4_neg, P4_add,
      PR_mul, ← this, P16_smul, P16_two, P16_S, P16_add, cR]) bR
  have u3 := bi_spec (x := Nat.add y2 (Nat.mul 2 (Nat.add (Nat.add (Nat.mul oneabS2 (Nat.add (Nat.add W00 nh) (Nat.mul N1 (Nat.add W11 W22))))
         (Nat.add (Nat.mul AA (Nat.add (Nat.add W11 nh) (Nat.mul N1 (Nat.add W00 W22))))
         (Nat.mul BB (Nat.add (Nat.add W22 nh) (Nat.mul N1 (Nat.add W00 W11))))))
      (Nat.mul 2 (Nat.add (Nat.mul S (Nat.add (Nat.mul A (Nat.add W01 W10)) (Nat.mul B (Nat.add W02 W20))))
         (Nat.mul AB (Nat.add W12 W21))))))) (f := fun j v => f2 j v + cS w h (α j) (β j) v) (by
    simp only [natAdd, natMul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, N1_cast, h00, h11, h22, h01, h10, h02, h20, h12, h21, hnh, hy2, hA, hB, hAB, hAA, hBB, S,
      oneabS2_PR, P4_neg, P4_add, PR_mul, P16_two, P16_S, P16_add, cS]) bS
  have u4 := bi_spec (x := Nat.mul oneab (sb (Nat.add W00 W22) (Nat.add W11 nh))) (f := fun _ v => w 0 0 v + w 2 2 v + -(w 1 1 v + -h v)) (by
    simp only [natAdd, natMul, Nat.cast_add, Nat.cast_mul, sb_cast, h00, h11, h22, hnh, oneab_PR, P4_neg, P4_add, PR_mul, one_mul]) (l48 (bP 0 2 1))
  have u5 := bi_spec (x := Nat.mul oneab (sb (Nat.add W00 W11) (Nat.add W22 nh))) (f := fun _ v => w 0 0 v + w 1 1 v + -(w 2 2 v + -h v)) (by
    simp only [natAdd, natMul, Nat.cast_add, Nat.cast_mul, sb_cast, h00, h11, h22, hnh, oneab_PR, P4_neg, P4_add, PR_mul, one_mul]) (l48 (bP 0 1 2))
  have L := last_spec (m := 0) (by norm_num) (by rw [zero_mul, add_zero]) t r s ht hr hs _ _ _ _ _ u1 u2 u3 u4 u5
    (fun i hi => (bU _ (by omega) _ (by omega)).le) (fun i hi => (bR _ (by omega) _ (by omega)).le) (fun i hi => (bS _ (by omega) _ (by omega)).le)
    (fun i hi => bP 0 2 1 (i / 4) (by omega) (i % 4) (by omega)) (fun i hi => bP 0 1 2 (i / 4) (by omega) (i % 4) (by omega)) bt br bs bwa bwb H
  intro k hk j hj c hc v hv
  have := L k hk j hj (4 * c + v) (by omega)
  unfold lastVal at this
  dsimp only at this
  rw [show (4 * c + v) / 4 = c by omega, show (4 * c + v) % 4 = v by omega] at this
  push_cast at this ⊢
  linarith

end CompactSeptopert.Kernel

end
