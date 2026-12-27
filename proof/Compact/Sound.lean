module

public import Compact.LeafGap
public import Compact.Shift

@[expose] public section

/-!
# The checker is correct

`check_sound`: if `check` accepts a certificate for a box, the box is `Covered`.

`Covered.split` joins the halves of a box. So the certificate for a root box can be cut into parts: there is a theorem for each part, and they can be in different files.
-/

set_option linter.concreteInstances false -- `[Lane]` is a parameter without a type

namespace Compact

open scoped Matrix
open Kernel Finset

set_option exponentiation.threshold 100000

/-! ### The regions -/

namespace Kernel

theorem viewRow_spec [Lane] (ht : 90 < top) {n1 n2 : ℕ} {pv qv : ℕ → ℤ} (h1 : (n1 : ZMod M1) = P4 pv) (h2 : (n2 : ZMod M1) = P4 qv)
    (bp : ∀ v < 4, |pv v| ≤ 16384) (bq : ∀ v < 4, |qv v| ≤ 16384)
    {x : ℤ × ℤ × ℤ} (b0 : |x.1| ≤ 2 ^ 64) (b1 : |x.2.1| ≤ 2 ^ 64) (b2 : |x.2.2| ≤ 2 ^ 64) (h : viewRow n1 n2 x = true) :
    ∀ v < 4, 0 ≤ x.1 * 16384 + x.2.1 * pv v + x.2.2 * qv v := by
  intro v hv
  have hT : (2 : ℤ) ^ 90 ≤ 2 ^ top := pow_le_pow_right₀ (by norm_num) ht.le
  refine nn_spec (f := fun j v => if j = 0 then x.1 * 16384 + x.2.1 * pv v + x.2.2 * qv v else 0) ?_ (fun j _ v hv => ?_) h 0 (by norm_num) v hv
  · simp only [natAdd, natMul, Nat.cast_add, Nat.cast_mul, zn_cast, h1, h2, E4_cast]
    unfold P32 P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num; ring
  · have a := abs_le.mp b0; have c := abs_le.mp (abs_mul_le b1 (bp v hv)); have e := abs_le.mp (abs_mul_le b2 (bq v hv))
    split
    · rw [abs_lt]; constructor <;> linarith [a.1, a.2, c.1, c.2, e.1, e.2]
    · simp

theorem rotRow_spec {b : Box} {r : ℤ × ℤ × ℤ × ℤ} (hB : 0 ≤ r.2.2.2) (h : rotRow b r = true) {x y z : ℝ}
    (hx : (b.x0 : ℝ) ≤ 16384 * (x + 1)) (hx' : 16384 * (x + 1) ≤ b.x1) (hy : (b.y0 : ℝ) ≤ 16384 * (y + 1)) (hy' : 16384 * (y + 1) ≤ b.y1)
    (hz : (b.z0 : ℝ) ≤ 16384 * (z + 1)) (hz' : 16384 * (z + 1) ≤ b.z1) : |(r.1 : ℝ) * x + r.2.1 * y + r.2.2.1 * z| ≤ r.2.2.2 := by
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
      (x₀ := (b.x0 : ℝ) - 16384) (x₁ := (b.x1 : ℝ) - 16384) (y₀ := (b.y0 : ℝ) - 16384) (y₁ := (b.y1 : ℝ) - 16384) (z₀ := (b.z0 : ℝ) - 16384) (z₁ := (b.z1 : ℝ) - 16384)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (fun r hr => ?_)
    rcases hs with rfl | rfl <;> interval_cases r <;> norm_num <;> linarith
  have g1 := g 1 (Or.inl rfl); have g2 := g (-1) (Or.inr rfl)
  rw [abs_le]; constructor <;> linarith

theorem leastTerm_le (c : ℤ) {lo hi : ℕ} {x : ℝ} (h0 : (lo : ℝ) ≤ 16384 * (x + 1)) (h1 : 16384 * (x + 1) ≤ hi) : (leastTerm c lo hi : ℝ) ≤ 16384 * (c * x) := by
  match c with
  | .ofNat n =>
    have := mul_le_mul_of_nonneg_left h0 (show (0 : ℝ) ≤ (Int.ofNat n : ℤ) by rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact n.cast_nonneg)
    unfold leastTerm
    push_cast at this ⊢
    linarith
  | .negSucc n =>
    have := mul_le_mul_of_nonpos_left h1 (show ((Int.negSucc n : ℤ) : ℝ) ≤ 0 by exact_mod_cast (Int.negSucc_lt_zero n).le)
    unfold leastTerm
    rw [Int.cast_mul, Int.cast_sub]
    push_cast at this ⊢
    linarith

theorem mixedRow_spec {b : Box} {r : Pt × Pt} (h : mixedRow b r = true) {p q x y z : ℝ} (hb : InBox b p q x y z) :
    0 ≤ (r.1.1 : ℝ) + r.1.2.1 * p + r.1.2.2 * q + r.2.1 * x + r.2.2.1 * y + r.2.2.2 * z := by
  unfold mixedRow at h
  split at h
  next n e =>
    have e := congrArg (Int.cast (R := ℝ)) e
    simp only [Int.ofNat_eq_natCast] at e
    push_cast at e
    have := leastTerm_le r.1.2.1 hb.p0 hb.p1'
    have := leastTerm_le r.1.2.2 hb.q0 hb.q1
    have := leastTerm_le r.2.1 hb.x0 hb.x1
    have := leastTerm_le r.2.2.1 hb.y0 hb.y1
    have := leastTerm_le r.2.2.2 hb.z0 hb.z1
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  · exact absurd h (by simp)

end Kernel

section
variable {J : Type*} {V : J → Fin 3 → ℝ} {S : Symmetry} {b : Box}

/-- The numbers of the region are small enough for the test. -/
def Region.Small (R : Region) : Prop := (∀ x ∈ R.view, |x.1| ≤ 2 ^ 64 ∧ |x.2.1| ≤ 2 ^ 64 ∧ |x.2.2| ≤ 2 ^ 64) ∧ ∀ x ∈ R.rot, 0 ≤ x.2.2.2

theorem Region.small_of_test {R : Region} (h : smallRegion R = true) : R.Small := by
  unfold smallRegion at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have t : ∀ {x : ℤ}, Nat.ble x.natAbs (Nat.pow 2 64) = true → |x| ≤ 2 ^ 64 := fun h => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.le_of_ble_eq_true h
  exact ⟨fun x hx => ⟨t (h.1 x hx).1, t (h.1 x hx).2.1, t (h.1 x hx).2.2⟩, h.2⟩

theorem inRegion_sound [Lane] (ht : 90 < top) {sym : Bool} {R : Region} (hR : R.Small) (o : b.Ordered) (h : inRegion sym R b = true) {p q x y z : ℝ} (hb : InBox b p q x y z)
    (hs : sym = true → q ≤ p) : InRegion R p q (uv 0 1 x y z) := by
  unfold inRegion at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hr, hm⟩, hv⟩ := h
  obtain ⟨pv, qv, n1, n2, _, hv, hH, h1, h2, _⟩ := views_spec o hv
  refine ⟨fun r hx => ?_, fun r hx => ?_, fun r hx => mixedRow_spec (List.all_eq_true.mp hm r hx) hb⟩
  · obtain ⟨w, hw, h0, hp, hq⟩ := hH.hull (16384 * p) (16384 * q) (by linarith [hb.p0]) (by linarith [hb.p1']) (by linarith [hb.q0]) (by linarith [hb.q1])
      (fun h => by linarith [hs h])
    obtain ⟨c0, c1, c2⟩ := hR.1 r hx
    have g := viewRow_spec ht h1 h2 hH.bp hH.bq c0 c1 c2 (List.all_eq_true.mp hv r hx)
    have s : 0 ≤ ∑ v ∈ range 4, w v * ((r.1 : ℝ) * 16384 + r.2.1 * pv v + r.2.2 * qv v) :=
      sum_nonneg fun v hv => mul_nonneg (hw v) (by exact_mod_cast g v (mem_range.mp hv))
    have e : ∑ v ∈ range 4, w v * ((r.1 : ℝ) * 16384 + r.2.1 * pv v + r.2.2 * qv v) =
        r.1 * 16384 * ∑ v ∈ range 4, w v + r.2.1 * ∑ v ∈ range 4, w v * pv v + r.2.2 * ∑ v ∈ range 4, w v * qv v := by
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
    rw [e, h0, hp, hq] at s
    linarith
  · exact rotRow_spec (hR.2 r hx) (List.all_eq_true.mp hr r hx) hb.x0 hb.x1 hb.y0 hb.y1 hb.z0 hb.z1

theorem rowNeg_spec {r : Pt} {p q : ℕ} (h : rowNeg r p q = true) : (r.1 : ℝ) * 16384 + r.2.1 * (p - 16384) + r.2.2 * (q - 16384) < 0 := by
  unfold rowNeg at h
  split at h
  · exact absurd h (by simp)
  next n e =>
    have := congrArg (Int.cast (R := ℝ)) e
    push_cast [Int.cast_negSucc] at this
    rw [this]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

theorem outside_sound {p q x y z : ℝ} (h : outside S b = true) (hb : InBox b p q x y z) : ¬ S.View p q := fun hd => by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp only [Bool.and_eq_true] at h
    have e0 := hd.sorted h.1
    have e1 : (b.p1 : ℝ) ≤ b.q0 := by exact_mod_cast Nat.le_of_ble_eq_true h.2.1
    have e2 : b.q0 + 1 ≤ 32768 := Nat.le_of_ble_eq_true h.2.2
    have e3 : b.p1 ≤ b.q0 := Nat.le_of_ble_eq_true h.2.1
    rcases hb.p1 with hl | ⟨hl, _⟩
    · linarith [hb.q0]
    · omega
  · obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    -- the value is linear in `p` and in `q`
    have k : ∀ {a B x u v : ℝ}, u ≤ x → x ≤ v → a + B * u < 0 → a + B * v < 0 → a + B * x < 0 := fun {a B x u v} hu hv h h' => by
      rcases le_total 0 B with hB | hB
      · linarith [mul_le_mul_of_nonneg_left hv hB]
      · linarith [mul_le_mul_of_nonpos_left hu hB]
    have hp := hb.p0
    have hp' := hb.p1'
    have g : ∀ {s : ℕ}, rowNeg r b.p0 s = true → rowNeg r b.p1 s = true → (r.1 : ℝ) * 16384 + r.2.2 * (s - 16384) + r.2.1 * (16384 * p) < 0 := fun h h' =>
      k (u := b.p0 - 16384) (v := b.p1 - 16384) (by linarith) (by linarith) (by linarith [rowNeg_spec h]) (by linarith [rowNeg_spec h'])
    have := k (a := (r.1 : ℝ) * 16384 + r.2.1 * (16384 * p)) (B := r.2.2) (x := 16384 * q) (u := b.q0 - 16384) (v := b.q1 - 16384) (by linarith [hb.q0]) (by linarith [hb.q1])
      (by linarith [g h1 h3]) (by linarith [g h2 h4])
    linarith [hd.rows r hr]

theorem handled_sound [Lane] (ht : 90 < top) {T : List Region} {c : ℕ} (hT : ∀ R ∈ T, R.Small) (i : ℕ) (o : b.Ordered) (h : handled S T c i b = true) : Covered V S T c b := by
  unfold handled at h
  split at h
  · intro p q x y z hb hd _
    suffices ∃ R ∈ T, InRegion R p q (uv 0 1 x y z) from Or.inr ⟨rfl, this⟩
    induction T generalizing i with
    | nil => exact absurd h (by simp)
    | cons R T ih => match i with
      | 0 => exact ⟨R, List.mem_cons_self, inRegion_sound ht (hT R List.mem_cons_self) o h hb hd.1.sorted⟩
      | i + 1 =>
        obtain ⟨R', h1, h2⟩ := ih (fun R hR => hT R (List.mem_cons_of_mem _ hR)) i h
        exact ⟨R', List.mem_cons_of_mem _ h1, h2⟩
  · exact absurd h (by simp)

/-! ### The tree -/

theorem mid_le {x y : ℕ} (h : x ≤ y) : x ≤ Box.mid x y ∧ Box.mid x y ≤ y := by
  have : Box.mid x y = (x + y) / 2 := Nat.shiftRight_one _
  omega

theorem Box.Ordered.lo (o : b.Ordered) (i : ℕ) : (b.lo i).Ordered := by
  unfold Box.lo
  split
  exacts [{ o with p := (mid_le o.p).1, p1 := (mid_le o.p).2.trans o.p1 }, { o with q := (mid_le o.q).1, q1 := (mid_le o.q).2.trans o.q1 },
    { o with x := (mid_le o.x).1, x1 := (mid_le o.x).2.trans o.x1 }, { o with y := (mid_le o.y).1, y1 := (mid_le o.y).2.trans o.y1 },
    { o with z := (mid_le o.z).1, z1 := (mid_le o.z).2.trans o.z1 }]

theorem Box.Ordered.hi (o : b.Ordered) (i : ℕ) : (b.hi i).Ordered := by
  unfold Box.hi
  split
  exacts [{ o with p := (mid_le o.p).2 }, { o with q := (mid_le o.q).2 }, { o with x := (mid_le o.x).2 }, { o with y := (mid_le o.y).2 }, { o with z := (mid_le o.z).2 }]

theorem InBox.lo_or_hi {p q x y z : ℝ} (h : InBox b p q x y z) (i : ℕ) : InBox (b.lo i) p q x y z ∨ InBox (b.hi i) p q x y z := by
  unfold Box.lo Box.hi
  split
  · exact (lt_or_ge (16384 * (p + 1)) (Box.mid b.p0 b.p1 : ℕ)).imp (fun hl => { h with p1 := Or.inl hl }) fun hl => { h with p0 := hl }
  · exact (le_total (16384 * (q + 1)) (Box.mid b.q0 b.q1 : ℕ)).imp (fun hl => { h with q1 := hl }) fun hl => { h with q0 := hl }
  · exact (le_total (16384 * (x + 1)) (Box.mid b.x0 b.x1 : ℕ)).imp (fun hl => { h with x1 := hl }) fun hl => { h with x0 := hl }
  · exact (le_total (16384 * (y + 1)) (Box.mid b.y0 b.y1 : ℕ)).imp (fun hl => { h with y1 := hl }) fun hl => { h with y0 := hl }
  · exact (le_total (16384 * (z + 1)) (Box.mid b.z0 b.z1 : ℕ)).imp (fun hl => { h with z1 := hl }) fun hl => { h with z0 := hl }

/-- **A box is covered if its two halves are.** The axes 0 to 4 are `p`, `q`, `x`, `y`, `z`. -/
theorem Covered.split {T : List Region} {c : ℕ} (i : ℕ) (h0 : Covered V S T c (b.lo i)) (h1 : Covered V S T c (b.hi i)) : Covered V S T c b :=
  fun p q x y z hb => (hb.lo_or_hi i).elim (h0 p q x y z) (h1 p q x y z)

end

section
variable {P : Solid} {V : Fin P.pts.length → Fin 3 → ℝ} {S : Symmetry} {T : List Region} {c : ℕ}

/-- What `run` proves. -/
def RunOK (V : Fin P.pts.length → Fin 3 → ℝ) (S : Symmetry) (T : List Region) (c : ℕ) (rec : ℕ → (ℕ → Bool) → Box → Bool) : Prop :=
  ∀ D k b, b.Ordered → rec D k b = true → (∃ D', k D' = true) ∧ Covered V S T c b

theorem node_sound [Lane] (hP : P.DigitsOK) (hV : P.Between V) (hc : c < 4) (hT : ∀ R ∈ T, R.Small) {rec : ℕ → (ℕ → Bool) → Box → Bool}
    (ih : RunOK V S T c rec) : RunOK V S T c (node P S T c rec) := by
  intro D k b o h
  unfold node at h
  split at h
  · obtain ⟨h1, pv, qv, hH, h2⟩ := leafA_spec hP S.rad S.rad_le S.walls hc o h
    exact ⟨h1, (leafGap_of_leafOK hV hc hH h2).covered T⟩
  · obtain ⟨h1, pv, qv, hH, h2⟩ := leafB_spec hP hc o h
    exact ⟨h1, (leafGap_of_leafOK hV hc hH h2).covered T⟩
  · split at h
    · rw [Bool.and_eq_true] at h
      exact ⟨⟨_, h.2⟩, fun p q x y z hb hd => absurd hd.1 (outside_sound h.1 hb)⟩
    · rw [Bool.and_eq_true] at h
      exact ⟨⟨_, h.2⟩, handled_sound hP.lt_top hT _ o h.1⟩
  · obtain ⟨⟨D', h2⟩, g1⟩ := ih _ _ _ (o.lo _) h
    obtain ⟨hk, g2⟩ := ih _ _ _ (o.hi _) h2
    exact ⟨hk, g1.split _ g2⟩

theorem run_sound [Lane] (hP : P.DigitsOK) (hV : P.Between V) (hc : c < 4) (hT : ∀ R ∈ T, R.Small) : ∀ fuel, RunOK V S T c (run P S T c fuel)
  | 0 => fun _ _ _ _ h => absurd h (by simp [run])
  | n + 1 => node_sound hP hV hc hT (run_sound hP hV hc hT n)

/-- **The checker is correct**, for all solids between the lists of `P`. -/
theorem check_sound_between (hV : P.Between V) {b : Box} {fuel D : ℕ} (h : check P S T c b fuel D = true) : Covered V S T c b := by
  let _ : Lane := ⟨P.top⟩
  unfold check ordered at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hc, ho⟩, hT⟩, h⟩ := h
  have le : ∀ {m n : ℕ}, Nat.ble m n = true → m ≤ n := Nat.le_of_ble_eq_true
  exact (run_sound P.hm hV (Nat.le_of_ble_eq_true hc) (fun R hR => R.small_of_test (hT R hR)) fuel D _ b
    ⟨le ho.1.1.1.1.1, le ho.1.1.1.1.2, le ho.1.1.1.2.1, le ho.1.1.1.2.2, le ho.1.1.2.1, le ho.1.1.2.2, le ho.1.2.1, le ho.1.2.2, le ho.2.1, le ho.2.2⟩ h).2

/-- **The checker is correct**, for the solid itself. -/
theorem check_sound {b : Box} {fuel D : ℕ} (h : check P S T c b fuel D = true) : Covered P.vert S T c b := check_sound_between P.between_vert h

/-- The certificates of the four charts together. -/
theorem covered_of_checks {fuel D0 D1 D2 D3 : ℕ} (h0 : check P S T 0 root fuel D0 = true) (h1 : check P S T 1 root fuel D1 = true)
    (h2 : check P S T 2 root fuel D2 = true) (h3 : check P S T 3 root fuel D3 = true) : ∀ c < 4, Covered P.vert S T c root := fun c hc => by
  interval_cases c
  exacts [check_sound h0, check_sound h1, check_sound h2, check_sound h3]

/-- The result of the checker in a view chart, for the solid with the vertices `V`. -/
theorem covered_chart (hV : P.Between V) (i : Fin 3) {b : Box} {fuel D : ℕ}
    (h : check (P.chart i) S T c b fuel D = true) : Covered (fun j => V j ∘ shift i) S T c b :=
  (check_sound_between (hV.chart i) h).congr (finCongr (P.chart_length i).symm) fun _ => rfl

end

end Compact

end
