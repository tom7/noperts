module

public import MinimalityExtra
public import MinimalityExtra.SlidingSides

/-!
# The lowest vertices of the front faces

Proofs of `ValleyIffLowestOnFrontFaces` and `AtMostOneValleyPerFrontFace`. The depth of a point is `⟪u, x⟫`. Let `p` be a corner of the outline,
and `q`, `s` its two neighbors. All vertices are in the angle at `p`, so `x - p = A (q - p) + B (s - p) + C u` with `A, B ≥ 0`, up to a positive factor. If
`x` is on a front face at `p`, then `C ≥ 0`, too. So if `q` and `s` are higher than `p`, then `x` is.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace FrontFaceMarks

/-- Cramer's rule for `y` in terms of `q`, `s` and `u`. -/
theorem cramer (q s u y : ℝ³) : det3 q s u • y = det3 y s u • q + det3 q y u • s + det3 q s y • u := by
  ext i
  fin_cases i <;> simp [det3] <;> ring

/-- `p` is a corner of the shadow with the neighbors `q` and `s`, both higher. Each other vertex `v` on a front face at `p` is higher, too. The face can be any plane that
touches the solid at `p`. -/
theorem lowest_of_valley {V : Finset ℝ³} {p q s u n v : ℝ³} (hq : q ∈ V) (hs : s ∈ V) (hD : 0 < det3 (q - p) (s - p) u)
    (h1 : 0 ≤ det3 (v - p) (s - p) u) (h2 : 0 ≤ det3 (q - p) (v - p) u) (hup : ⟪u, p⟫ < ⟪u, q⟫) (hus : ⟪u, p⟫ < ⟪u, s⟫)
    (hn : 0 < ⟪n, u⟫) (hmax : ∀ x ∈ V, ⟪n, x⟫ ≤ ⟪n, p⟫) (hv : ⟪n, v⟫ = ⟪n, p⟫) (hne : v ≠ p) : ⟪u, p⟫ < ⟪u, v⟫ := by
  have e := cramer (q - p) (s - p) u (v - p)
  have hu : u ≠ 0 := by rintro rfl; simp at hn
  have huu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  set A := det3 (v - p) (s - p) u
  set B := det3 (q - p) (v - p) u
  set C := det3 (q - p) (s - p) (v - p)
  set D := det3 (q - p) (s - p) u
  have en := congrArg (fun x => ⟪n, x⟫) e
  have eu := congrArg (fun x => ⟪u, x⟫) e
  simp only [inner_add_right, real_inner_smul_right] at en eu
  rw [inner_sub_right n v, hv, sub_self, mul_zero, inner_sub_right n q, inner_sub_right n s] at en
  rw [inner_sub_right u v, inner_sub_right u q, inner_sub_right u s] at eu
  have a1 := mul_nonneg h1 (sub_nonneg.2 (hmax q hq))
  have a2 := mul_nonneg h2 (sub_nonneg.2 (hmax s hs))
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (by linarith) hn
  have b1 := mul_nonneg h1 (sub_pos.2 hup).le
  have b2 := mul_nonneg h2 (sub_pos.2 hus).le
  have b3 := mul_nonneg hC huu.le
  by_contra! hle
  have b4 := mul_nonneg hD.le (sub_nonneg.2 hle)
  have z1 := (mul_eq_zero.1 (show A * (⟪u, q⟫ - ⟪u, p⟫) = 0 by linarith)).resolve_right (sub_pos.2 hup).ne'
  have z2 := (mul_eq_zero.1 (show B * (⟪u, s⟫ - ⟪u, p⟫) = 0 by linarith)).resolve_right (sub_pos.2 hus).ne'
  have z3 := (mul_eq_zero.1 (show C * ⟪u, u⟫ = 0 by linarith)).resolve_right huu.ne'
  rw [z1, z2, z3, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at e
  exact hne (sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left hD.ne'))

theorem det_shift (a p v u : ℝ³) : det3 (p - a) (v - a) u = det3 (v - p) (a - p) u := by simp only [det3, PiLp.sub_apply]; ring
theorem det_self (a p u : ℝ³) : det3 (p - a) (p - a) u = 0 := by simp only [det3, PiLp.sub_apply]; ring
theorem det_zero (a p u : ℝ³) : det3 (p - a) (a - a) u = 0 := by simp only [det3, PiLp.sub_apply]; ring

theorem side_nonneg {V : Finset ℝ³} {p q u : ℝ³} (h : IsStrictSide V p q u) {v : ℝ³} (hv : v ∈ V) : 0 ≤ det3 (q - p) (v - p) u := by
  by_cases h1 : v = p
  · rw [h1, det_zero]
  by_cases h2 : v = q
  · rw [h2, det_self]
  exact (h v hv h1 h2).le

theorem _root_.MinimalityExtra.valleyIffLowestOnFrontFaces : ValleyIffLowestOnFrontFaces := by
  intro V k r u ι n c f hk hinj hr hside hn hf m
  have : Fact (1 < k) := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  have h1 : (1 : ZMod k) ≠ 0 := one_ne_zero
  have h2 : (2 : ZMod k) ≠ 0 := fun h => by
    have h' : ((2 : ℕ) : ZMod k) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact absurd (Nat.le_of_dvd two_pos h') (by omega)
  have n1 : r (m - 1) ≠ r m := fun h => h1 (by linear_combination -(hinj h))
  have n2 : r (m - 1) ≠ r (m + 1) := fun h => h2 (by linear_combination -(hinj h))
  have n3 : r (m + 1) ≠ r m := fun h => h1 (by linear_combination hinj h)
  have hprev := hside (m - 1)
  have fprev := hf (m - 1)
  rw [sub_add_cancel] at hprev fprev
  constructor
  · rintro ⟨hq, hs⟩ i hi him v hv hne hvi
    refine lowest_of_valley (hr (m + 1)) (hr (m - 1)) (hside m _ (hr _) n1 n2) ?_ (side_nonneg (hside m) hv) hq hs hi
      (fun x hx => him ▸ hn i x hx) (hvi.trans him.symm) hne
    rw [← det_shift]
    exact side_nonneg hprev hv
  · intro h
    exact ⟨h _ (hf m).1 (hf m).2.1 _ (hr _) n3 (hf m).2.2, h _ fprev.1 fprev.2.2 _ (hr _) n1 fprev.2.1⟩

theorem _root_.MinimalityExtra.atMostOneValleyPerFrontFace : AtMostOneValleyPerFrontFace := by
  intro V k _ r u N n c f hk hinj hr hside hn hf
  have key := valleyIffLowestOnFrontFaces V k r u (Fin N) n c f hk hinj hr hside hn hf
  refine card_le_card_of_injOn f (fun m _ => by simpa using (hf m).1) fun m hm m' hm' he => ?_
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hm hm'
  by_contra hne
  have h1 := (key m).1 hm _ (hf m).1 (hf m).2.1 _ (hr m') (fun h => hne (hinj h).symm) (by rw [he]; exact (hf m').2.1)
  have h2 := (key m').1 hm' _ (hf m').1 (hf m').2.1 _ (hr m) (fun h => hne (hinj h)) (by rw [← he]; exact (hf m).2.1)
  exact lt_asymm h1 h2

end FrontFaceMarks

end MinimalityExtra

end
