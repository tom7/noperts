module

public import Minimality.RobustUnimodal

@[expose] public section

/-!
# Robust unimodality of an explicit tuple, one four-point check per quadruple

`isRobustUnimodal_vec5` / `vec6`: a tuple of 5 or 6 reals is robustly unimodal if no increasing
quadruple of positions alternates weakly (`NoAlt`).  This replaces a brute force over all
rotations (`interval_cases`) by 5 or 15 small `linarith` goals.
-/

namespace Minimality

/-- The four values, in cyclic order, do not alternate weakly. -/
def NoAlt (x y z w : ℝ) : Prop :=
  ¬ (y ≤ x ∧ y ≤ z ∧ w ≤ x ∧ w ≤ z) ∧ ¬ (x ≤ y ∧ x ≤ w ∧ z ≤ y ∧ z ≤ w)

theorem NoAlt.rot {x y z w : ℝ} (h : NoAlt x y z w) : NoAlt y z w x :=
  ⟨fun ⟨a, b, c, d⟩ => h.2 ⟨c, d, a, b⟩, fun ⟨a, b, c, d⟩ => h.1 ⟨b, a, d, c⟩⟩

private theorem natCast_add_wrap {k : ℕ} [NeZero k] (B : ZMod k) {a : ℕ} (h : k ≤ B.val + a) :
    B + (a : ZMod k) = ((B.val + a - k : ℕ) : ZMod k) := by
  rw [Nat.cast_sub h, ZMod.natCast_self, sub_zero, Nat.cast_add, ZMod.natCast_zmod_val]

private theorem natCast_add_small {k : ℕ} [NeZero k] (B : ZMod k) (a : ℕ) :
    B + (a : ZMod k) = ((B.val + a : ℕ) : ZMod k) := by
  rw [Nat.cast_add, ZMod.natCast_zmod_val]

private theorem isRobustUnimodal_of_noAlt {k : ℕ} [NeZero k] (hk : 4 ≤ k) (z : ZMod k → ℝ)
    (h : ∀ p q r s : ℕ, p < q → q < r → r < s → s < k →
      NoAlt (z p) (z q) (z r) (z s)) : IsRobustUnimodal z := by
  have rot : ∀ (B : ZMod k) (a b c d : ℕ), a < b → b < c → c < d → d < k →
      NoAlt (z (B + a)) (z (B + b)) (z (B + c)) (z (B + d)) := by
    intro B a b c d hab hbc hcd hdk
    have hB := B.val_lt
    rcases lt_or_ge (B.val + d) k with hd | hd
    · rw [natCast_add_small B a, natCast_add_small B b, natCast_add_small B c,
        natCast_add_small B d]
      exact h _ _ _ _ (by omega) (by omega) (by omega) hd
    rw [natCast_add_wrap B hd]
    rcases lt_or_ge (B.val + c) k with hc | hc
    · rw [natCast_add_small B a, natCast_add_small B b, natCast_add_small B c]
      exact (h (B.val + d - k) (B.val + a) (B.val + b) (B.val + c) (by omega) (by omega)
        (by omega) hc).rot
    rw [natCast_add_wrap B hc]
    rcases lt_or_ge (B.val + b) k with hb | hb
    · rw [natCast_add_small B a, natCast_add_small B b]
      exact (h (B.val + c - k) (B.val + d - k) (B.val + a) (B.val + b) (by omega) (by omega)
        (by omega) hb).rot.rot
    rw [natCast_add_wrap B hb]
    rcases lt_or_ge (B.val + a) k with ha | ha
    · rw [natCast_add_small B a]
      exact (h (B.val + b - k) (B.val + c - k) (B.val + d - k) (B.val + a) (by omega) (by omega)
        (by omega) ha).rot.rot.rot
    rw [natCast_add_wrap B ha]
    exact h _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro B a b c d hab hbc hcd hdk ⟨h1, h2, h3, h4⟩
    exact (rot B a b c d hab hbc hcd hdk).1 ⟨h1.le, h2.le, h3.le, h4.le⟩
  · intro i j l hij hjl hil e1 e2
    have hi := i.val_lt
    have hj := j.val_lt
    have hl := l.val_lt
    have vij : i.val ≠ j.val := fun e => hij (ZMod.val_injective k e)
    have vjl : j.val ≠ l.val := fun e => hjl (ZMod.val_injective k e)
    have vil : i.val ≠ l.val := fun e => hil (ZMod.val_injective k e)
    obtain ⟨m, hm, mi, mj, ml⟩ : ∃ m, m < k ∧ m ≠ i.val ∧ m ≠ j.val ∧ m ≠ l.val := by
      by_contra hc
      push Not at hc
      have h0 := hc 0 (by omega)
      have h1 := hc 1 (by omega)
      have h2 := hc 2 (by omega)
      have h3 := hc 3 (by omega)
      omega
    -- the sorted quadruple has three entries equal to `z i`
    have key : ∀ p q r s : ℕ, p < q → q < r → r < s → s < k →
        (p = m ∨ z p = z i) → (q = m ∨ z q = z i) → (r = m ∨ z r = z i) → (s = m ∨ z s = z i) →
        (p = m ∨ q = m ∨ r = m ∨ s = m) → False := by
      intro p q r s hpq hqr hrs hsk vp vq vr vs hmem
      have hn := h p q r s hpq hqr hrs hsk
      have other : ∀ t : ℕ, t ≠ m → (t = m ∨ z t = z i) → z t = z i :=
        fun t ht v => v.resolve_left ht
      rcases hmem with e | e | e | e
      · have eq := other q (by omega) vq
        have er := other r (by omega) vr
        have es := other s (by omega) vs
        rcases le_total (z p) (z i) with c | c
        · exact hn.2 ⟨by rw [eq]; exact c, by rw [es]; exact c, by rw [er, eq], by rw [er, es]⟩
        · exact hn.1 ⟨by rw [eq]; exact c, by rw [eq, er], by rw [es]; exact c, by rw [es, er]⟩
      · have ep := other p (by omega) vp
        have er := other r (by omega) vr
        have es := other s (by omega) vs
        rcases le_total (z q) (z i) with c | c
        · exact hn.1 ⟨by rw [ep]; exact c, by rw [er]; exact c, by rw [es, ep], by rw [es, er]⟩
        · exact hn.2 ⟨by rw [ep]; exact c, by rw [ep, es], by rw [er]; exact c, by rw [er, es]⟩
      · have ep := other p (by omega) vp
        have eq := other q (by omega) vq
        have es := other s (by omega) vs
        rcases le_total (z r) (z i) with c | c
        · exact hn.2 ⟨by rw [ep, eq], by rw [ep, es], by rw [eq]; exact c, by rw [es]; exact c⟩
        · exact hn.1 ⟨by rw [eq, ep], by rw [eq]; exact c, by rw [es, ep], by rw [es]; exact c⟩
      · have ep := other p (by omega) vp
        have eq := other q (by omega) vq
        have er := other r (by omega) vr
        rcases le_total (z s) (z i) with c | c
        · exact hn.1 ⟨by rw [eq, ep], by rw [eq, er], by rw [ep]; exact c, by rw [er]; exact c⟩
        · exact hn.2 ⟨by rw [ep, eq], by rw [ep]; exact c, by rw [er, eq], by rw [er]; exact c⟩
    have vi : z (i.val : ZMod k) = z i := by rw [ZMod.natCast_zmod_val]
    have vj : z (j.val : ZMod k) = z i := by rw [ZMod.natCast_zmod_val, ← e1]
    have vl : z (l.val : ZMod k) = z i := by rw [ZMod.natCast_zmod_val, ← e2, ← e1]
    have val : ∀ t : ℕ, t = m ∨ t = i.val ∨ t = j.val ∨ t = l.val → t = m ∨ z t = z i := by
      rintro t (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr vi
      · exact Or.inr vj
      · exact Or.inr vl
    obtain ⟨p, q, r, s, hpq, hqr, hrs, hsk, mp, mq, mr, ms, mm⟩ : ∃ p q r s : ℕ,
        p < q ∧ q < r ∧ r < s ∧ s < k ∧
        (p = m ∨ p = i.val ∨ p = j.val ∨ p = l.val) ∧
        (q = m ∨ q = i.val ∨ q = j.val ∨ q = l.val) ∧
        (r = m ∨ r = i.val ∨ r = j.val ∨ r = l.val) ∧
        (s = m ∨ s = i.val ∨ s = j.val ∨ s = l.val) ∧
        (p = m ∨ q = m ∨ r = m ∨ s = m) := by
      have srt : ∀ a b c : ℕ, a < b → b < c → c < k → m ≠ a → m ≠ b → m ≠ c →
          ∃ p q r s : ℕ, p < q ∧ q < r ∧ r < s ∧ s < k ∧
          (p = m ∨ p = a ∨ p = b ∨ p = c) ∧ (q = m ∨ q = a ∨ q = b ∨ q = c) ∧
          (r = m ∨ r = a ∨ r = b ∨ r = c) ∧ (s = m ∨ s = a ∨ s = b ∨ s = c) ∧
          (p = m ∨ q = m ∨ r = m ∨ s = m) := by
        intro a b c hab hbc hck ma mb mc
        rcases lt_or_gt_of_ne ma with h1 | h1
        · exact ⟨m, a, b, c, h1, hab, hbc, hck, by simp, by simp, by simp, by simp, by simp⟩
        rcases lt_or_gt_of_ne mb with h2 | h2
        · exact ⟨a, m, b, c, h1, h2, hbc, hck, by simp, by simp, by simp, by simp, by simp⟩
        rcases lt_or_gt_of_ne mc with h3 | h3
        · exact ⟨a, b, m, c, hab, h2, h3, hck, by simp, by simp, by simp, by simp, by simp⟩
        exact ⟨a, b, c, m, hab, hbc, h3, hm, by simp, by simp, by simp, by simp, by simp⟩
      have go : ∀ a b c : ℕ, a < b → b < c → c < k →
          (a = i.val ∨ a = j.val ∨ a = l.val) → (b = i.val ∨ b = j.val ∨ b = l.val) →
          (c = i.val ∨ c = j.val ∨ c = l.val) →
          ∃ p q r s : ℕ, p < q ∧ q < r ∧ r < s ∧ s < k ∧
            (p = m ∨ p = i.val ∨ p = j.val ∨ p = l.val) ∧
            (q = m ∨ q = i.val ∨ q = j.val ∨ q = l.val) ∧
            (r = m ∨ r = i.val ∨ r = j.val ∨ r = l.val) ∧
            (s = m ∨ s = i.val ∨ s = j.val ∨ s = l.val) ∧
            (p = m ∨ q = m ∨ r = m ∨ s = m) := by
        intro a b c hab hbc hck wa wb wc
        have ne : ∀ t : ℕ, (t = i.val ∨ t = j.val ∨ t = l.val) → m ≠ t := by
          rintro t (rfl | rfl | rfl)
          exacts [mi, mj, ml]
        obtain ⟨p, q, r, s, o1, o2, o3, o4, w1, w2, w3, w4, w5⟩ :=
          srt a b c hab hbc hck (ne a wa) (ne b wb) (ne c wc)
        have lift : ∀ t : ℕ, (t = m ∨ t = a ∨ t = b ∨ t = c) →
            (t = m ∨ t = i.val ∨ t = j.val ∨ t = l.val) := by
          rintro t (rfl | rfl | rfl | rfl)
          exacts [Or.inl rfl, Or.inr wa, Or.inr wb, Or.inr wc]
        exact ⟨p, q, r, s, o1, o2, o3, o4, lift p w1, lift q w2, lift r w3, lift s w4, w5⟩
      rcases lt_or_gt_of_ne vij with c1 | c1 <;> rcases lt_or_gt_of_ne vjl with c2 | c2 <;>
        rcases lt_or_gt_of_ne vil with c3 | c3 <;> first
        | omega
        | exact go i.val j.val l.val c1 c2 hl (by simp) (by simp) (by simp)
        | exact go i.val l.val j.val c3 c2 hj (by simp) (by simp) (by simp)
        | exact go j.val i.val l.val c1 c3 hl (by simp) (by simp) (by simp)
        | exact go j.val l.val i.val c2 c3 hi (by simp) (by simp) (by simp)
        | exact go l.val i.val j.val c3 c1 hj (by simp) (by simp) (by simp)
        | exact go l.val j.val i.val c2 c1 hi (by simp) (by simp) (by simp)
    exact key p q r s hpq hqr hrs hsk (val p mp) (val q mq) (val r mr) (val s ms) mm
  · intro B a b c d hab hbc hcd hdk e
    have hn := rot B a b c d hab hbc hcd hdk
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · exact hn.2 ⟨h1.le, by linarith, e.ge, by linarith⟩
    · exact hn.1 ⟨h1.le, e.le, by linarith, h2.le⟩

theorem isRobustUnimodal_vec5 {v0 v1 v2 v3 v4 : ℝ}
    (h0123 : NoAlt v0 v1 v2 v3) (h0124 : NoAlt v0 v1 v2 v4) (h0134 : NoAlt v0 v1 v3 v4)
    (h0234 : NoAlt v0 v2 v3 v4) (h1234 : NoAlt v1 v2 v3 v4) :
    IsRobustUnimodal (k := 5) (fun i : ZMod 5 => ![v0, v1, v2, v3, v4] i) := by
  refine isRobustUnimodal_of_noAlt (by norm_num) _ fun p q r s hpq hqr hrs hsk => ?_
  have : s = 3 ∨ s = 4 := by omega
  rcases this with rfl | rfl
  · obtain ⟨rfl, rfl, rfl⟩ : p = 0 ∧ q = 1 ∧ r = 2 := by omega
    exact h0123
  · have : r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 1 := by omega
      exact h0124
    · have : q = 1 ∨ q = 2 := by omega
      rcases this with rfl | rfl
      · obtain rfl : p = 0 := by omega
        exact h0134
      · have : p = 0 ∨ p = 1 := by omega
        rcases this with rfl | rfl
        exacts [h0234, h1234]

theorem isRobustUnimodal_vec6 {v0 v1 v2 v3 v4 v5 : ℝ}
    (h0123 : NoAlt v0 v1 v2 v3) (h0124 : NoAlt v0 v1 v2 v4) (h0125 : NoAlt v0 v1 v2 v5)
    (h0134 : NoAlt v0 v1 v3 v4) (h0135 : NoAlt v0 v1 v3 v5) (h0145 : NoAlt v0 v1 v4 v5)
    (h0234 : NoAlt v0 v2 v3 v4) (h0235 : NoAlt v0 v2 v3 v5) (h0245 : NoAlt v0 v2 v4 v5)
    (h0345 : NoAlt v0 v3 v4 v5) (h1234 : NoAlt v1 v2 v3 v4) (h1235 : NoAlt v1 v2 v3 v5)
    (h1245 : NoAlt v1 v2 v4 v5) (h1345 : NoAlt v1 v3 v4 v5) (h2345 : NoAlt v2 v3 v4 v5) :
    IsRobustUnimodal (k := 6) (fun i : ZMod 6 => ![v0, v1, v2, v3, v4, v5] i) := by
  refine isRobustUnimodal_of_noAlt (by norm_num) _ fun p q r s hpq hqr hrs hsk => ?_
  have : s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases this with rfl | rfl | rfl
  · obtain ⟨rfl, rfl, rfl⟩ : p = 0 ∧ q = 1 ∧ r = 2 := by omega
    exact h0123
  · have : r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 1 := by omega
      exact h0124
    · have : q = 1 ∨ q = 2 := by omega
      rcases this with rfl | rfl
      · obtain rfl : p = 0 := by omega
        exact h0134
      · have : p = 0 ∨ p = 1 := by omega
        rcases this with rfl | rfl
        exacts [h0234, h1234]
  · have : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases this with rfl | rfl | rfl
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 1 := by omega
      exact h0125
    · have : q = 1 ∨ q = 2 := by omega
      rcases this with rfl | rfl
      · obtain rfl : p = 0 := by omega
        exact h0135
      · have : p = 0 ∨ p = 1 := by omega
        rcases this with rfl | rfl
        exacts [h0235, h1235]
    · have : q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases this with rfl | rfl | rfl
      · obtain rfl : p = 0 := by omega
        exact h0145
      · have : p = 0 ∨ p = 1 := by omega
        rcases this with rfl | rfl
        exacts [h0245, h1245]
      · have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
        rcases this with rfl | rfl | rfl
        exacts [h0345, h1345, h2345]

end Minimality
