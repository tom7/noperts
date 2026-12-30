module

public import Nopert7F.M7PolarProof

@[expose] public section

/-!
# M7 center polytope vertex cover and pointwise bounds (Task 17)

Proves that every point `(R, p, q)` satisfying the sorted M7 center polytope
inequalities from `7f/POLARS.md` §5:
```
0 ≤ q ≤ p ≤ R,    1/2 ≤ R + p + q ≤ 1,    78 * R ≤ 11 + 22 * (R + p + q)
```
lies in `convexHull ℝ (Set.range Nopert7F.M7PolarBounds.vert)`.

Combined with `Nopert7F.M7PolarProof`, this gives the direct pointwise bounds:
- `ep_ge_three_of_polytope`: `3 ≤ Ep (R, p, q)`
- `eq80f_ge_of_polytope`: `67 / 49 ≤ Eq80F (R, p, q)`
- `foot_F_neg_of_polytope`: `E(q) ≤ 0 → F(R, p, q) < 0`
-/

namespace Nopert7F.M7PolytopeCover

open Nopert7F.M7PolarBounds Nopert7F.M7PolarProof

/-- Membership in the closed sorted M7 center polytope. -/
def InPolytope (v : P3) : Prop :=
  0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1 ∧
    1 / 2 ≤ v.1 + v.2.1 + v.2.2 ∧ v.1 + v.2.1 + v.2.2 ≤ 1 ∧
    78 * v.1 ≤ 11 + 22 * (v.1 + v.2.1 + v.2.2)

private noncomputable abbrev H : Set P3 := convexHull ℝ (Set.range vert)

private theorem interp_eq {a b x : ℝ} (h : a < b) :
    (1 - (x - a) / (b - a)) * a + ((x - a) / (b - a)) * b = x := by
  have hd : b - a ≠ 0 := (sub_pos.mpr h).ne'
  field_simp [hd]; ring

private theorem mem_H (i : Fin 8) : vert i ∈ H :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

private theorem combo2_mem_H {a b : P3} (ha : a ∈ H) (hb : b ∈ H)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • a + t • b ∈ H :=
  convex_convexHull ℝ _ ha hb (by linarith) ht0 (by ring)

private theorem combo3_mem_H {a b c : P3} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    {w0 w1 w2 : ℝ} (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (hs : w0 + w1 + w2 = 1) :
    w0 • a + w1 • b + w2 • c ∈ H := by
  by_cases h01 : w0 + w1 = 0
  · have hw0 : w0 = 0 := by linarith
    have hw1 : w1 = 0 := by linarith
    have hw2 : w2 = 1 := by linarith
    rw [hw0, hw1, hw2]; simpa using hc
  · have hpos : 0 < w0 + w1 := lt_of_le_of_ne (by linarith) (Ne.symm h01)
    have hmid : (w0 / (w0 + w1)) • a + (w1 / (w0 + w1)) • b ∈ H :=
      convex_convexHull ℝ _ ha hb (div_nonneg h0 hpos.le) (div_nonneg h1 hpos.le)
        (by field_simp [hpos.ne'])
    have heq : (w0 + w1) • ((w0 / (w0 + w1)) • a + (w1 / (w0 + w1)) • b) + w2 • c =
        w0 • a + w1 • b + w2 • c := by
      have e0 : (w0 + w1) * (w0 / (w0 + w1)) = w0 := by field_simp [hpos.ne']
      have e1 : (w0 + w1) * (w1 / (w0 + w1)) = w1 := by field_simp [hpos.ne']
      simp only [smul_add, smul_smul, e0, e1]
    rw [← heq]
    exact convex_convexHull ℝ _ hmid hc hpos.le h2 hs

/-- The `p = q` face (`R = S/3` to `R = (11+22S)/78`, `1/2 ≤ S ≤ 1`) lies in `H`. -/
private theorem face_pq_mem_H {R S : ℝ}
    (hS0 : 1 / 2 ≤ S) (hS1 : S ≤ 1)
    (hRl : S / 3 ≤ R) (hRu : 78 * R ≤ 11 + 22 * S) :
    (R, (S - R) / 2, (S - R) / 2) ∈ H := by
  set t := 2 * S - 1
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hlo : (S / 3, S / 3, S / 3) ∈ H := by
    have heq : (1 - t) • vert 0 + t • vert 1 = (S / 3, S / 3, S / 3) := by
      ext <;> simp only [vert, t, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    rw [← heq]; exact combo2_mem_H (mem_H 0) (mem_H 1) ht0 ht1
  have hhi : ((11 + 22 * S) / 78, (56 * S - 11) / 156, (56 * S - 11) / 156) ∈ H := by
    have heq : (1 - t) • vert 5 + t • vert 6 =
        ((11 + 22 * S) / 78, (56 * S - 11) / 156, (56 * S - 11) / 156) := by
      ext <;> simp only [vert, t, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    rw [← heq]; exact combo2_mem_H (mem_H 5) (mem_H 6) ht0 ht1
  set den := (11 + 22 * S) / 78 - S / 3
  have hden : 0 < den := by dsimp only [den]; linarith
  set u := (R - S / 3) / den
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hden.le
  have hu1 : u ≤ 1 := (div_le_one hden).mpr (by dsimp only [den]; linarith)
  have heq : (1 - u) • (S / 3, S / 3, S / 3) +
      u • ((11 + 22 * S) / 78, (56 * S - 11) / 156, (56 * S - 11) / 156) =
      (R, (S - R) / 2, (S - R) / 2) := by
    have hR : (1 - u) * (S / 3) + u * ((11 + 22 * S) / 78) = R :=
      interp_eq (by linarith)
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · exact hR
    · linarith
    · linarith
  rw [← heq]; exact combo2_mem_H hlo hhi hu0 hu1

/-- The `p = R` face (`q = S - 2R ≥ 0`, `1/2 ≤ S ≤ 1`, `S/3 ≤ R ≤ (11+22S)/78`) lies in `H`. -/
private theorem face_pR_mem_H {R S : ℝ}
    (hS0 : 1 / 2 ≤ S) (hS1 : S ≤ 1)
    (hRl : S / 3 ≤ R) (hR2 : 2 * R ≤ S) (hRu : 78 * R ≤ 11 + 22 * S) :
    (R, R, S - 2 * R) ∈ H := by
  set t := 2 * S - 1
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hlo : (S / 3, S / 3, S / 3) ∈ H := by
    have heq : (1 - t) • vert 0 + t • vert 1 = (S / 3, S / 3, S / 3) := by
      ext <;> simp only [vert, t, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    rw [← heq]; exact combo2_mem_H (mem_H 0) (mem_H 1) ht0 ht1
  -- Upper edge splits at `S = 11/17` (vertex `3 = (11/34, 11/34, 0)`).
  by_cases hS_split : S ≤ 11 / 17
  · set s := (S - 1 / 2) / (11 / 17 - 1 / 2)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by norm_num)
    have hs1 : s ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 11 / 17 - 1 / 2)).mpr (by linarith)
    have hhi : (S / 2, S / 2, 0) ∈ H := by
      have heq : (1 - s) • vert 2 + s • vert 3 = (S / 2, S / 2, 0) := by
        ext <;> simp only [vert, s, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      rw [← heq]; exact combo2_mem_H (mem_H 2) (mem_H 3) hs0 hs1
    have hden : 0 < S / 2 - S / 3 := by linarith
    set u := (R - S / 3) / (S / 2 - S / 3)
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hden.le
    have hu1 : u ≤ 1 := (div_le_one hden).mpr (by linarith)
    have heq : (1 - u) • (S / 3, S / 3, S / 3) + u • (S / 2, S / 2, 0) = (R, R, S - 2 * R) := by
      have hR : (1 - u) * (S / 3) + u * (S / 2) = R := by
        simp only [u]; field_simp [hden.ne']; ring
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · exact hR
      · exact hR
      · linarith
    rw [← heq]; exact combo2_mem_H hlo hhi hu0 hu1
  · push Not at hS_split
    set s := (S - 11 / 17) / (1 - 11 / 17)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by norm_num)
    have hs1 : s ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 1 - 11 / 17)).mpr (by linarith)
    have hhi : ((11 + 22 * S) / 78, (11 + 22 * S) / 78, (17 * S - 11) / 39) ∈ H := by
      have heq : (1 - s) • vert 3 + s • vert 4 =
          ((11 + 22 * S) / 78, (11 + 22 * S) / 78, (17 * S - 11) / 39) := by
        ext <;> simp only [vert, s, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      rw [← heq]; exact combo2_mem_H (mem_H 3) (mem_H 4) hs0 hs1
    set den := (11 + 22 * S) / 78 - S / 3
    have hden : 0 < den := by dsimp only [den]; linarith
    set u := (R - S / 3) / den
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hden.le
    have hu1 : u ≤ 1 := (div_le_one hden).mpr (by dsimp only [den]; linarith)
    have heq : (1 - u) • (S / 3, S / 3, S / 3) +
        u • ((11 + 22 * S) / 78, (11 + 22 * S) / 78, (17 * S - 11) / 39) =
        (R, R, S - 2 * R) := by
      have hR : (1 - u) * (S / 3) + u * ((11 + 22 * S) / 78) = R :=
        interp_eq (by linarith)
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · exact hR
      · exact hR
      · linarith
    rw [← heq]; exact combo2_mem_H hlo hhi hu0 hu1

/-- The `q = 0` triangle `conv{vert 2, vert 3, vert 7}` lies in `H`. -/
private theorem face_q0_mem_H {R S : ℝ}
    (hS0 : 1 / 2 ≤ S) (hR2 : S ≤ 2 * R) (hRu : 78 * R ≤ 11 + 22 * S) :
    (R, S - R, 0) ∈ H := by
  -- Express `(R, S - R, 0)` as a barycentric combo of `vert 2, vert 3, vert 7`.
  -- Vertices in `(R, S)` coordinates:
  -- `vert 2`: `(1/4, 1/2)`
  -- `vert 3`: `(11/34, 11/17)`
  -- `vert 7`: `(11/39, 1/2)`
  set w1 := (S - 1 / 2) / (11 / 17 - 1 / 2)
  set w2 := (78 * R - 11 - 22 * S) / (-11 / 2) -- wait: compute exact barycentric coords!
  -- In `(R, S)`:
  -- `w1 * (11/17 - 1/2) = S - 1/2` => `w1 = (34*S - 17) / 5`
  -- `w2 * (11/39 - 1/4) + w1 * (11/34 - 1/4) = R - 1/4`
  -- `(11/39 - 1/4) = 5/156`, `(11/34 - 1/4) = 5/68`
  -- So `w2 = (156/5) * (R - 1/4 - (S - 1/2)/2) = (78/5) * (2*R - S)`!
  -- And `w0 = 1 - w1 - w2 = (11 + 22*S - 78*R) / (5/2) = (2/5) * (11 + 22*S - 78*R)`?
  -- Wait: check `w0 + w1 + w2`:
  -- `(34*S - 17)/5 + (156*R - 78*S)/5 = (156*R - 44*S - 17)/5`!
  -- So `w0 = (22 + 44*S - 156*R) / 5 = (2/5) * (11 + 22*S - 78*R)`!
  set a0 := (2 / 5 : ℝ) * (11 + 22 * S - 78 * R)
  set a1 := (34 * S - 17 : ℝ) / 5
  set a2 := (78 / 5 : ℝ) * (2 * R - S)
  have ha0 : 0 ≤ a0 := by dsimp only [a0]; linarith
  have ha1 : 0 ≤ a1 := by dsimp only [a1]; linarith
  have ha2 : 0 ≤ a2 := by dsimp only [a2]; linarith
  have hsum : a0 + a1 + a2 = 1 := by dsimp only [a0, a1, a2]; ring
  have heq : a0 • vert 2 + a1 • vert 3 + a2 • vert 7 = (R, S - R, 0) := by
    ext <;> simp only [a0, a1, a2, vert, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring
  rw [← heq]
  exact combo3_mem_H (mem_H 2) (mem_H 3) (mem_H 7) ha0 ha1 ha2 hsum

/-- **Every point of the sorted M7 center polytope lies in the convex hull of the
eight vertices `vert 0..7`.** -/
theorem mem_convexHull_of_inPolytope {v : P3} (hv : InPolytope v) :
    v ∈ convexHull ℝ (Set.range vert) := by
  obtain ⟨R, p, q⟩ := v
  obtain ⟨hq0, hqp, hpR, hS0, hS1, hRu⟩ := hv
  set S := R + p + q
  have hRl : S / 3 ≤ R := by linarith
  have hp_lo : (S - R) / 2 ≤ p := by linarith
  have hlow : (R, (S - R) / 2, (S - R) / 2) ∈ H := face_pq_mem_H hS0 hS1 hRl hRu
  by_cases hR2 : 2 * R ≤ S
  · have hhigh : (R, R, S - 2 * R) ∈ H := face_pR_mem_H hS0 hS1 hRl hR2 hRu
    by_cases hdeg : R = (S - R) / 2
    · have hp_eq : p = (S - R) / 2 := by linarith
      have hq_eq : q = (S - R) / 2 := by linarith
      rw [hp_eq, hq_eq]; exact hlow
    · have hden : 0 < R - (S - R) / 2 := lt_of_le_of_ne (by linarith) (Ne.symm (by intro h; apply hdeg; linarith))
      set t := (p - (S - R) / 2) / (R - (S - R) / 2)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      have heq : (1 - t) • (R, (S - R) / 2, (S - R) / 2) + t • (R, R, S - 2 * R) = (R, p, q) := by
        have hp_id : (1 - t) * ((S - R) / 2) + t * R = p :=
          interp_eq (by linarith)
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · ring
        · exact hp_id
        · linarith
      rw [← heq]; exact combo2_mem_H hlow hhigh ht0 ht1
  · push Not at hR2
    have hhigh : (R, S - R, 0) ∈ H := face_q0_mem_H hS0 hR2.le hRu
    have hden : 0 < (S - R) - (S - R) / 2 := by linarith
    set t := (p - (S - R) / 2) / ((S - R) - (S - R) / 2)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have heq : (1 - t) • (R, (S - R) / 2, (S - R) / 2) + t • (R, S - R, 0) = (R, p, q) := by
      have hp_id : (1 - t) * ((S - R) / 2) + t * (S - R) = p :=
        interp_eq (by linarith)
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · ring
      · exact hp_id
      · linarith
    rw [← heq]; exact combo2_mem_H hlow hhigh ht0 ht1

/-- Direct pointwise bound `3 ≤ Ep v` on the sorted M7 center polytope. -/
theorem ep_ge_three_of_polytope {v : P3} (hv : InPolytope v) : (3 : ℝ) ≤ Ep v :=
  ep_ge_three_on_hull (mem_convexHull_of_inPolytope hv)

/-- Direct pointwise bound `67/49 ≤ Eq80F v` on the sorted M7 center polytope. -/
theorem eq80f_ge_of_polytope {v : P3} (hv : InPolytope v) : (67 / 49 : ℝ) ≤ Eq80F v :=
  eq80f_ge_on_hull (mem_convexHull_of_inPolytope hv)

/-- In the kept pentagon branch (`E(q) ≤ 0`), `F(R, p, q) < 0` strictly. -/
theorem foot_F_neg_of_polytope {v : P3} (hv : InPolytope v)
    (hEq : E v.1 v.2.1 v.2.2 v.2.2 ≤ 0) :
    F v.1 v.2.1 v.2.2 < 0 :=
  foot_F_neg_of_Eq_nonpos (mem_convexHull_of_inPolytope hv) hEq

end Nopert7F.M7PolytopeCover
