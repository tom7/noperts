module

public import CompactSeptopert.LeafGood
public import CompactSeptopert.Region

@[expose] public section

/-!
# The checker is correct

* `loc` is the test that a box lies in one of the neighbourhoods of the special views; `loc_sound`.
* `run_sound`: if `run` accepts a certificate, all poses of the box are good, and the rest of the digits is accepted by the continuation.
* `allGood_of_roots`: four boxes, one for each chart, cover the whole domain.
-/

set_option linter.concreteInstances false

namespace CompactSeptopert

open scoped Matrix
open Kernel Finset

set_option exponentiation.threshold 100000

/-! ### The local test -/

/-- An integer modulo `M1`. -/
def zn (x : ℤ) : ℕ := match x with | .ofNat n => n | .negSucc n => Nat.mul N1 (Nat.succ n)

/-- `0 ≤ A + B p + C q` at the four corner views. -/
def viewRow (P Q : ℕ) (x : ℤ × ℤ × ℤ) : Bool :=
  nn (Nat.add (Nat.mul (zn x.1) E4) (Nat.add (Nat.mul (zn x.2.1) P) (Nat.mul (zn x.2.2) Q)))

/-- `|A₀ x + A₁ y + A₂ z| ≤ B` at a corner. -/
def rotCorner (r : ℤ × ℤ × ℤ × ℤ) (x y z : ℕ) : Bool :=
  Nat.ble (Int.natAbs (r.1 * ((x : ℤ) - 16384) + r.2.1 * ((y : ℤ) - 16384) + r.2.2.1 * ((z : ℤ) - 16384))) (Nat.mul (Int.toNat r.2.2.2) S)

/-- An inequality for the rotation, for the box. -/
def rotRow (x0 x1 y0 y1 z0 z1 : ℕ) (r : ℤ × ℤ × ℤ × ℤ) : Bool :=
  (rotCorner r x0 y0 z0 && rotCorner r x1 y0 z0 && (rotCorner r x0 y1 z0 && rotCorner r x1 y1 z0)) &&
    (rotCorner r x0 y0 z1 && rotCorner r x1 y0 z1 && (rotCorner r x0 y1 z1 && rotCorner r x1 y1 z1))

def locR (R : Region) : BoxFn := fun p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 =>
  R.rot.all (rotRow x0 x1 y0 y1 z0 z1) && views p0 p1 q0 q1 (fun P Q _ => R.view.all (viewRow P Q))

/-- The test for the boxes in the neighbourhood `k` of the list. They are in chart 0. -/
def loc (T : List Region) (c k : ℕ) : BoxFn :=
  match c with
  | 0 => T.rec (fun _ _ _ _ _ _ _ _ _ _ _ => false) (fun R _ rec k => match k with | 0 => locR R | .succ k => rec k) k
  | _ => fun _ _ _ _ _ _ _ _ _ _ => false

theorem zn_cast (x : ℤ) : ((zn x : ℕ) : ZMod M1) = (x : ZMod M1) := by
  cases x with
  | ofNat n => simp [zn]
  | negSucc n =>
    show ((N1 * (n + 1) : ℕ) : ZMod M1) = _
    rw [Nat.cast_mul, N1_cast, Int.cast_negSucc]; push_cast; ring

theorem viewRow_spec {P Q : ℕ} {pv qv : ℕ → ℤ} (hP : (P : ZMod M1) = P4 pv) (hQ : (Q : ZMod M1) = P4 qv) (bp : ∀ v < 4, |pv v| ≤ 16384) (bq : ∀ v < 4, |qv v| ≤ 16384)
    {x : ℤ × ℤ × ℤ} (b0 : |x.1| ≤ 2 ^ 20) (b1 : |x.2.1| ≤ 2 ^ 20) (b2 : |x.2.2| ≤ 2 ^ 20) (h : viewRow P Q x = true) :
    ∀ v < 4, 0 ≤ x.1 * 16384 + x.2.1 * pv v + x.2.2 * qv v := by
  intro v hv
  refine nn_spec (f := fun j v => if j = 0 then x.1 * 16384 + x.2.1 * pv v + x.2.2 * qv v else 0) ?_ (fun j _ v hv => ?_) h 0 (by norm_num) v hv
  · simp only [natAdd, natMul, Nat.cast_add, Nat.cast_mul, zn_cast, hP, hQ, E4_cast]
    unfold P32 P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num; ring
  · have a := abs_le.mp b0; have c := abs_le.mp (abs_mul_le b1 (bp v hv)); have e := abs_le.mp (abs_mul_le b2 (bq v hv))
    split
    · rw [abs_lt]; constructor <;> linarith [a.1, a.2, c.1, c.2, e.1, e.2]
    · norm_num

theorem rotRow_spec {x0 x1 y0 y1 z0 z1 : ℕ} {r : ℤ × ℤ × ℤ × ℤ} (hB : 0 ≤ r.2.2.2) (h : rotRow x0 x1 y0 y1 z0 z1 r = true) {x y z : ℝ}
    (hx : (x0 : ℝ) ≤ 16384 * (x + 1)) (hx' : 16384 * (x + 1) ≤ x1) (hy : (y0 : ℝ) ≤ 16384 * (y + 1)) (hy' : 16384 * (y + 1) ≤ y1)
    (hz : (z0 : ℝ) ≤ 16384 * (z + 1)) (hz' : 16384 * (z + 1) ≤ z1) : |(r.1 : ℝ) * x + r.2.1 * y + r.2.2.1 * z| ≤ r.2.2.2 := by
  obtain ⟨A, B, C, K⟩ := r
  dsimp only at hB h ⊢
  have co : ∀ {X Y Z : ℕ}, rotCorner (A, B, C, K) X Y Z = true →
      |(A : ℝ) * ((X : ℝ) - 16384) + B * ((Y : ℝ) - 16384) + C * ((Z : ℝ) - 16384)| ≤ K * 16384 := by
    intro X Y Z h
    have h1 : (A * ((X : ℤ) - 16384) + B * ((Y : ℤ) - 16384) + C * ((Z : ℤ) - 16384)).natAbs ≤ K.toNat * 16384 := Nat.le_of_ble_eq_true h
    have h2 : (((A * ((X : ℤ) - 16384) + B * ((Y : ℤ) - 16384) + C * ((Z : ℤ) - 16384)).natAbs : ℕ) : ℤ) ≤ ((K.toNat * 16384 : ℕ) : ℤ) := by exact_mod_cast h1
    rw [Nat.cast_mul, Int.natCast_natAbs, Int.toNat_of_nonneg hB] at h2
    exact_mod_cast h2
  unfold rotRow at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩ := h
  have h0 := abs_le.mp (co h0); have h1 := abs_le.mp (co h1); have h2 := abs_le.mp (co h2); have h3 := abs_le.mp (co h3)
  have h4 := abs_le.mp (co h4); have h5 := abs_le.mp (co h5); have h6 := abs_le.mp (co h6); have h7 := abs_le.mp (co h7)
  have g : ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 ≤ (K : ℝ) * 16384 + s * (A * (16384 * x) + B * (16384 * y) + C * (16384 * z)) := by
    intro s hs
    refine box3 (fun X Y Z => (K : ℝ) * 16384 + s * (A * X + B * Y + C * Z)) le_rfl le_rfl le_rfl (fun _ _ _ _ _ => by ring) (fun _ _ _ _ _ => by ring) (fun _ _ _ _ _ => by ring)
      (x₀ := (x0 : ℝ) - 16384) (x₁ := (x1 : ℝ) - 16384) (y₀ := (y0 : ℝ) - 16384) (y₁ := (y1 : ℝ) - 16384) (z₀ := (z0 : ℝ) - 16384) (z₁ := (z1 : ℝ) - 16384)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (fun r hr => ?_)
    rcases hs with rfl | rfl <;> interval_cases r <;> norm_num <;> linarith
  have g1 := g 1 (Or.inl rfl); have g2 := g (-1) (Or.inr rfl)
  rw [abs_le]; constructor <;> linarith

variable [Solid]

theorem locR_sound {R : Region} (hR : R.Small) {p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 : ℕ} (H : RegionOK R) (d : Dom p0 p1 q0 q1 x0 x1 y0 y1 z0 z1)
    (h : locR R p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 = true) : BoxGood 0 p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 := by
  intro p q x y z hb hpq hc
  have hp1 : 16384 * (p + 1) ≤ p1 := by rcases hb.p1 with h | h; exacts [h.le, h.2]
  have b1 : (p1 : ℝ) ≤ 32768 := by exact_mod_cast d.p1
  have b2 : (0 : ℝ) ≤ q0 := Nat.cast_nonneg _
  unfold locR at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr, hv⟩ := h
  obtain ⟨pv, qv, P, Q, _, hv, hH, hP, hQ, _⟩ := views_spec d.p d.p1 d.q d.q1 hv
  refine H p q _ (by linarith [hb.q0]) hpq (by linarith) hc ⟨fun r hx => ?_, fun r hx => ?_⟩
  · obtain ⟨w, hw, h1, hp, hq⟩ := hH.hull (16384 * p) (16384 * q) (by linarith [hb.p0]) (by linarith) (by linarith [hb.q0]) (by linarith [hb.q1]) (by linarith)
    obtain ⟨c0, c1, c2⟩ := hR.1 r hx
    have g := viewRow_spec hP hQ hH.bp hH.bq c0 c1 c2 (List.all_eq_true.mp hv r hx)
    have s : 0 ≤ ∑ v ∈ range 4, w v * ((r.1 : ℝ) * 16384 + r.2.1 * pv v + r.2.2 * qv v) :=
      sum_nonneg fun v hv => mul_nonneg (hw v) (by exact_mod_cast g v (mem_range.mp hv))
    have e : ∑ v ∈ range 4, w v * ((r.1 : ℝ) * 16384 + r.2.1 * pv v + r.2.2 * qv v) =
        r.1 * 16384 * ∑ v ∈ range 4, w v + r.2.1 * ∑ v ∈ range 4, w v * pv v + r.2.2 * ∑ v ∈ range 4, w v * qv v := by
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
    rw [e, h1, hp, hq] at s
    linarith
  · exact rotRow_spec (hR.2 r hx) (List.all_eq_true.mp hr r hx) hb.x0 hb.x1 hb.y0 hb.y1 hb.z0 hb.z1

theorem loc_sound {T : List Region} {c : ℕ} (hT : ∀ R ∈ T, R.Small ∧ RegionOK R) (i p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 : ℕ) (d : Dom p0 p1 q0 q1 x0 x1 y0 y1 z0 z1)
    (h : loc T c i p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 = true) : BoxGood c p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 := by
  unfold loc at h
  split at h
  · induction T generalizing i with
    | nil => exact absurd h (by simp)
    | cons R T ih => match i with
      | 0 => exact locR_sound (hT R List.mem_cons_self).1 (hT R List.mem_cons_self).2 d h
      | i + 1 => exact ih (fun R hR => hT R (List.mem_cons_of_mem _ hR)) i h
  · exact absurd h (by simp)

/-! ### The tree -/

omit [Solid] in
theorem mid_le {x y : ℕ} (h : x ≤ y) : x ≤ mid x y ∧ mid x y ≤ y := by
  have : mid x y = (x + y) / 2 := Nat.shiftRight_one _
  omega

section
variable {sp : ℕ → BoxFn} {c : ℕ}

/-- What `run` proves. -/
def RunOK (c : ℕ) (rec : ℕ → (ℕ → Bool) → BoxFn) : Prop :=
  ∀ D k p0 p1 q0 q1 x0 x1 y0 y1 z0 z1, Dom p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 → rec D k p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 = true →
    (∃ D', k D' = true) ∧ BoxGood c p0 p1 q0 q1 x0 x1 y0 y1 z0 z1

theorem node_sound (hc : c < 4) (hsp : ∀ i p0 p1 q0 q1 x0 x1 y0 y1 z0 z1, Dom p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 → sp i p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 = true →
    BoxGood c p0 p1 q0 q1 x0 x1 y0 y1 z0 z1) {rec : ℕ → (ℕ → Bool) → BoxFn} (ih : RunOK c rec) : RunOK c (node sp c rec) := by
  intro D k p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 d h
  unfold node at h
  split at h
  · have m := mid_le d.p
    obtain ⟨⟨D', h2⟩, g1⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with p := m.1, p1 := m.2.trans d.p1 } h
    obtain ⟨hk', g2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with p := m.2 } h2
    refine ⟨hk', fun p q x y z hb => ?_⟩
    rcases lt_or_ge (16384 * (p + 1)) (mid p0 p1 : ℕ) with hl | hl
    · exact g1 p q x y z { hb with p1 := Or.inl hl }
    · exact g2 p q x y z { hb with p0 := hl }
  · have m := mid_le d.q
    obtain ⟨⟨D', h2⟩, g1⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with q := m.1, q1 := m.2.trans d.q1 } h
    obtain ⟨hk', g2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with q := m.2 } h2
    refine ⟨hk', fun p q x y z hb => ?_⟩
    rcases le_total (16384 * (q + 1)) (mid q0 q1 : ℕ) with hl | hl
    · exact g1 p q x y z { hb with q1 := hl }
    · exact g2 p q x y z { hb with q0 := hl }
  · have m := mid_le d.x
    obtain ⟨⟨D', h2⟩, g1⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with x := m.1, x1 := m.2.trans d.x1 } h
    obtain ⟨hk', g2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with x := m.2 } h2
    refine ⟨hk', fun p q x y z hb => ?_⟩
    rcases le_total (16384 * (x + 1)) (mid x0 x1 : ℕ) with hl | hl
    · exact g1 p q x y z { hb with x1 := hl }
    · exact g2 p q x y z { hb with x0 := hl }
  · have m := mid_le d.y
    obtain ⟨⟨D', h2⟩, g1⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with y := m.1, y1 := m.2.trans d.y1 } h
    obtain ⟨hk', g2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with y := m.2 } h2
    refine ⟨hk', fun p q x y z hb => ?_⟩
    rcases le_total (16384 * (y + 1)) (mid y0 y1 : ℕ) with hl | hl
    · exact g1 p q x y z { hb with y1 := hl }
    · exact g2 p q x y z { hb with y0 := hl }
  · have m := mid_le d.z
    obtain ⟨⟨D', h2⟩, g1⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with z := m.1, z1 := m.2.trans d.z1 } h
    obtain ⟨hk', g2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with z := m.2 } h2
    refine ⟨hk', fun p q x y z hb => ?_⟩
    rcases le_total (16384 * (z + 1)) (mid z0 z1 : ℕ) with hl | hl
    · exact g1 p q x y z { hb with z1 := hl }
    · exact g2 p q x y z { hb with z0 := hl }
  · obtain ⟨h1, pv, qv, hH, h2⟩ := leafA_spec hc d h
    exact ⟨h1, boxGood_of_leafOK hc hH h2⟩
  · obtain ⟨h1, pv, qv, hH, h2⟩ := leafB_spec hc d h
    exact ⟨h1, boxGood_of_leafOK hc hH h2⟩
  · split at h
    · -- `p ≤ q`
      simp only [Bool.and_eq_true] at h
      refine ⟨⟨_, h.2⟩, fun p q x y z hb hpq => ?_⟩
      exfalso
      have e1 : (p1 : ℝ) ≤ q0 := by exact_mod_cast Nat.le_of_ble_eq_true h.1.1
      have e2 : q0 + 1 ≤ 32768 := Nat.le_of_ble_eq_true h.1.2
      have e3 := Nat.le_of_ble_eq_true h.1.1
      rcases hb.p1 with hl | ⟨hl, _⟩
      · linarith [hb.q0]
      · omega
    · rw [Bool.and_eq_true] at h
      exact ⟨⟨_, h.2⟩, hsp _ _ _ _ _ _ _ _ _ _ _ d h.1⟩

/-- **The tree.** -/
theorem run_sound (hc : c < 4) (hsp : ∀ i p0 p1 q0 q1 x0 x1 y0 y1 z0 z1, Dom p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 → sp i p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 = true →
    BoxGood c p0 p1 q0 q1 x0 x1 y0 y1 z0 z1) : ∀ fuel, RunOK c (run sp c fuel)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (by simp [run])
  | n + 1 => node_sound hc hsp (run_sound hc hsp n)
end

/-! ### The whole domain -/

/-- The test of a whole root box. -/
def checkAt (T : List Region) (c fuel D : ℕ) : Bool := run (loc T c) c fuel D (fun D => Nat.beq D 0) 0 32768 0 32768 0 32768 0 32768 0 32768

/-- The claim for a root box. -/
def RootGood (c : ℕ) : Prop := BoxGood c 0 32768 0 32768 0 32768 0 32768 0 32768

theorem check_sound {T : List Region} {c fuel D : ℕ} (hc : c < 4) (hT : ∀ R ∈ T, R.Small ∧ RegionOK R) (h : checkAt T c fuel D = true) : RootGood c :=
  (run_sound hc (loc_sound hT) fuel _ _ _ _ _ _ _ _ _ _ _ _ (by constructor <;> norm_num) h).2

/-- **The four root boxes cover the domain.** -/
theorem allGood_of_roots (H : ∀ c < 4, RootGood c) : AllGood := by
  intro p q hq hqp hp c hc x y z hx hy hz
  have hx := abs_le.mp hx; have hy := abs_le.mp hy; have hz := abs_le.mp hz
  refine H c hc p q x y z ?_ hqp
  constructor <;> push_cast <;> first | linarith | exact Or.inr ⟨trivial, by linarith⟩

end CompactSeptopert

end
