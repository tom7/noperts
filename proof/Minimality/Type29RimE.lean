module

public import Minimality.Type29PRows

/-!
# Type 29: the rim 01465 at the edge 12

At the view `v = x2 - x1` the rim 01465 (facets 015 and 1456 on one side) can fail only if one of `z1 < z4`, `z4 < z6`, `z6 < z5` is false: `modesE`.
In the frame `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6` put `D = (1 - t) B + t C = (s + t - 1) (x1 - x4)`, `al = (1 - t) a + s n`, `be = t a - (s - 1) n`, `n = 1 - b - h`.  Three rows:

* `0 ≤ ⟪D, be U + al B⟫`: rim 0143 at the common direction of the facets 035 and 346;
* `0 ≤ ⟪x2 - x1, al B + be C⟫` and `0 ≤ ⟪x2 - x3, al B + be C⟫`: rim 1235 at the common direction of the facets 035 and 1456.

The first gives `z4 < z6` when `e < t k`; with the second, `z6 < z5`; the first and the third give `z1 < z4` when `t (k - 1) < e`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.RimE
open Minimality.H29.Edge34 Minimality.H29.RimX

def cycE : ZMod 5 → Fin 7 := ![0, 1, 4, 6, 5]
def upE : Finset (Fin 9) := {1, 5}
def dnE : Finset (Fin 9) := {0, 2, 3, 4, 6, 7, 8}

/-- The elimination behind `z1 < z4`: `T`, `q1`, `q` are the claim's negation, the row 1, 4 and the row 2, 3; `u = 1 - t`, `σ = s + t - 1`. -/
theorem elim14 {al bt be ga X Y k t u σ UB UC BB BC CC : ℝ} (hal : 0 < al) (hbt : 0 < bt) (hbe : 0 < be) (hga : 0 < ga) (hY : 0 < Y)
    (hk : 0 < k) (ht : 0 < t) (hu : 0 < u) (hσ : 0 < σ) (w1 : 0 < bt * u - t * al) (w2 : 0 ≤ be * Y - ga * X) (w3 : 0 < t * X - u * Y)
    (w4 : 0 ≤ Y * k + ga * (k - 1)) (hUB : UB ≤ 0) (hUC : UC ≤ 0) (hBC : BC ≤ 0) (hBB : 0 < BB) (hCC : 0 < CC)
    (T : 0 ≤ σ * k * (u * UB + t * UC) - be * (u * BB + t * BC) - ga * (u * BC + t * CC))
    (q1 : 0 ≤ bt * (u * UB + t * UC) + al * (u * BB + t * BC))
    (q : 0 ≤ σ * (k - 1) * (al * UB + bt * UC) + X * al * BB + (X * bt + Y * al) * BC + Y * bt * CC) : False := by
  have m1 : 0 ≤ Y * bt * u * be - ga * t * X * al := by
    have := add_nonneg (mul_nonneg (mul_nonneg w1.le hY.le) hbe.le) (mul_nonneg (mul_nonneg ht.le hal.le) w2)
    linarith
  rcases eq_or_lt_of_le hBC with hb | hb
  · rw [hb] at T
    linarith [mul_nonneg (mul_nonneg hσ.le hk.le) (add_nonneg (mul_nonneg hu.le (neg_nonneg.2 hUB)) (mul_nonneg ht.le (neg_nonneg.2 hUC))),
      mul_pos hbe (mul_pos hu hBB), mul_pos hga (mul_pos ht hCC)]
  · have t0 := mul_nonneg (mul_nonneg (mul_nonneg hal.le hY.le) (mul_pos hbt hu).le) T
    have t1 := mul_nonneg m1 q1
    have t2 := mul_nonneg (mul_nonneg (mul_nonneg hal.le hga.le) (mul_pos ht hu).le) q
    have t3 := mul_pos (mul_pos (mul_pos hal hga) (mul_pos w1 w3)) (neg_pos.2 hb)
    have u1 : 0 ≤ Y * bt * u * k + ga * t * al * (k - 1) := by
      have := add_nonneg (mul_nonneg (mul_nonneg w1.le hY.le) hk.le) (mul_nonneg (mul_nonneg ht.le hal.le) w4)
      linarith
    have t4 := mul_nonneg (mul_nonneg (mul_nonneg hσ.le hal.le) u1) (mul_nonneg hu.le (neg_nonneg.2 hUB))
    have t5 := mul_nonneg (mul_nonneg (mul_nonneg m1 hbt.le) hu.le) (neg_nonneg.2 hUB)
    have t6 := mul_nonneg (mul_nonneg (mul_nonneg m1 hbt.le) ht.le) (neg_nonneg.2 hUC)
    have t7 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hσ.le hal.le) (mul_pos hbt hu).le) (mul_nonneg ht.le w4)) (neg_nonneg.2 hUC)
    linarith

section geom
variable {x : Fin 7 → ℝ³}

/-- **Three statements for the ten failure modes of 01465**, at any view of the closed cone with a direction `d` into the open cone. -/
theorem modesE (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < (if i ∈ upE then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ (if i ∈ upE then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧
        0 < (if i ∈ upE then (1 : ℝ) else -1) * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) :
    let y := fun i => ⟪x i, Y N (v 0) (v 1) (v 2)⟫
    y 1 ≤ y 4 ∨ y 4 ≤ y 6 ∨ y 6 ≤ y 5 := by
  intro y
  obtain ⟨K, hK, hKi⟩ := exists_K _ _ hv
  have hlin : ∀ i, ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i =
      K * ffp a b h c e k s t (v 0) (v 1) (v 2) i + ffp a b h c e k s t (d 0) (d 1) (d 2) i := by
    intro i; fin_cases i <;> simp [ffp] <;> ring
  obtain ⟨B, b', c', d', h1, h2, h3, h4, hm⟩ := CertTree.rim_mode N hN L (m := 5) (by norm_num) (cyc := cycE) (by decide) (U := upE) (D := dnE)
    (by decide) (v := v) (I := ![K * v 0 + d 0, K * v 1 + d 1, K * v 2 + d 2])
    (fun i hi => by
      have h5 := hv i
      have h6 := hKi i
      simp only [hi, ite_true, one_mul] at h5 h6
      refine ⟨h5.elim le_of_lt And.left, ?_⟩
      show 0 < ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i
      rw [hlin]; exact h6)
    (fun i hi => by
      have hi' : i ∉ upE := by revert i; decide
      have h5 := hv i
      have h6 := hKi i
      simp only [hi', ite_false] at h5 h6
      refine ⟨by rcases h5 with h5 | h5 <;> linarith [h5], ?_⟩
      show ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i < 0
      rw [hlin]; linarith)
  have r1 := hm _ (List.mem_cons_self ..)
  have r2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have r3 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have r4 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  clear hm
  have r1 : y (cycE (B + b')) ≤ y (cycE B) := r1
  have r2 : y (cycE (B + b')) ≤ y (cycE (B + c')) := r2
  have r3 : y (cycE (B + d')) ≤ y (cycE B) := r3
  have r4 : y (cycE (B + d')) ≤ y (cycE (B + c')) := r4
  have key : ∀ B : ZMod 5, ∀ b' c' d' : Fin 5, 0 < b' → b' < c' → c' < d' →
      (cycE (B + (b' : ℕ)), cycE B, cycE (B + (c' : ℕ)), cycE (B + (d' : ℕ))) ∈
        ([(1, 0, 4, 6), (1, 0, 4, 5), (1, 0, 6, 5), (4, 0, 6, 5), (4, 1, 6, 5), (4, 1, 6, 0), (4, 1, 5, 0), (6, 1, 5, 0), (6, 4, 5, 0), (6, 4, 5, 1), (6, 4, 0, 1), (5, 4, 0, 1), (5, 6, 0, 1), (5, 6, 0, 4), (5, 6, 1, 4), (0, 6, 1, 4), (0, 5, 1, 4), (0, 5, 1, 6), (0, 5, 4, 6), (1, 5, 4, 6)] : List (Fin 7 × Fin 7 × Fin 7 × Fin 7)) := by decide
  have hq := key B ⟨b', by omega⟩ ⟨c', by omega⟩ ⟨d', h4⟩ h1 h2 h3
  simp only at hq
  generalize cycE (B + (b' : ℕ)) = p at *
  generalize cycE B = q at *
  generalize cycE (B + (c' : ℕ)) = r at *
  generalize cycE (B + (d' : ℕ)) = u at *
  clear key hv hKi hlin
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  clear_value y
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := hq <;>
    linarith

/-- **Region W6**: the cones of the three rims, and the signs of the coefficients of `x2 - x1`. -/
structure RegionW6 (a b h c e k s t : ℝ) : Prop where
  hk : h ≤ k
  hn : 1 < b + h
  hbe : 0 < s * k - (1 - t) * c - s * e
  hga : 0 < t * (k - c) - (1 - s) * e
  hte : e < t * k
  hE : t * (k - 1) < e
  hce : s * e ≤ t * c
  hbt : 0 < t * a - (s - 1) * (1 - b - h)
  hF3 : a * e - (1 - b - h) * c - a * k < 0
  han : 0 < a + (1 - b - h)
  g0 : 0 < (k * b + h * e) * (a * (s + t - 1)) + (k * a - h * c) * (t * (a + (1 - b - h))) - (a * e + b * c) * (t * a - (s - 1) * (1 - b - h))
  g1 : h * (s + t - 1) < t * a - (s - 1) * (1 - b - h)
  g2 : 0 < (b * (1 - k) + e * (1 - h)) * (a * (s + t - 1)) + (a * (1 - k) - c * (1 - h)) * (t * (a + (1 - b - h))) +
    (a * e + b * c) * (t * a - (s - 1) * (1 - b - h))
  g4 : 0 < k * (t * (a + (1 - b - h))) - e * (t * a - (s - 1) * (1 - b - h))

theorem w6_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c)
    (R : RegionW6 a b h c e k s t) : False := by
  obtain ⟨hk, hn, hbe, hga, hte, hE, hce, hbt, hF3, han, g0, g1, g2, g4⟩ := R
  have ha := H.ha
  have he := H.he
  have hh := H.hh
  have hs := H.hs
  have ht := H.ht
  have hk0 := H.hk
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hM : 0 < a * e + b * c := add_pos (mul_pos ha he) (mul_pos H.hb H.hc)
  have hZ := H.x0F4
  have hn' : 0 < -(1 - b - h) := by linarith
  have hal := H.x0F8
  -- the rows
  have r1 : 0 ≤ ⟪x 1 - x 4, Y N (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2)⟫ := by
    have q1 := mul_pos ha (sub_pos.2 g1)
    have q6 := mul_pos han H.x2F7
    have q8 := mul_pos hsg hal
    refine row_gen N hN ha2 hb0 L 0 (v := v37 a b h s t) (d := ![0, 0, 1]) (fun i => ?_) 1
    fin_cases i
    · left; simp [rimSgn, ffp, v37]; linarith
    · left; simp [rimSgn, ffp, v37]; linarith
    · left; simp [rimSgn, ffp, v37]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp, v37]; ring
      · simp [rimSgn, ffp]; exact ha
    · left; simp [rimSgn, ffp, v37]; linarith
    · left; simp [rimSgn, ffp, v37]; linarith
    · left; simp [rimSgn, ffp, v37]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp, v37]; ring
      · simp [rimSgn, ffp]; exact ht
    · left; simp [rimSgn, ffp, v37]; linarith
  have rA : ∀ j, 0 ≤ ⟪x (rimPair 1 j).1 - x (rimPair 1 j).2, Y N a (1 - b - h) 0⟫ := by
    have q0 := mul_pos hh H.x2F3
    have q0' := mul_nonneg (sub_nonneg.2 hk) ha.le
    have q1 := mul_pos hh ha
    have q2 := mul_nonneg (sub_nonneg.2 h1) H.x2F3.le
    have q4 := mul_pos hk0 hn'
    have q6 := mul_nonneg hn'.le (by linarith : 0 ≤ 1 + c - k)
    have q6' := mul_pos ha he
    refine row_gen N hN ha2 hb0 L 1 (v := ![a, 1 - b - h, 0]) (d := ![0, 0, -1]) (fun i => ?_)
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · simp [rimSgn, ffp]; linarith
      · simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; exact ha
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor <;> simp [rimSgn, ffp]
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
  have r21 : 0 ≤ ⟪x 2 - x 1, Y N a (1 - b - h) 0⟫ := by simpa [rimPair] using rA 0
  have r23 : 0 ≤ ⟪x 2 - x 3, Y N a (1 - b - h) 0⟫ := by simpa [rimPair] using rA 1
  -- the frame
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have v14 : (s + t - 1) • (x 1 - x 4) = (1 - t) • (x 4 - x 6) + t • (x 5 - x 6) := by
    rw [h46, h56, show x 1 - x 4 = -(x 4 - x 1) by abel]; module
  have v21 : (s + t - 1) • (x 2 - x 1) = ((s + t - 1) * k) • (x 3 - x 6) + (-(s * k - (1 - t) * c - s * e)) • (x 4 - x 6) +
      (-(t * (k - c) - (1 - s) * e)) • (x 5 - x 6) := by
    rw [h36, h46, h56, h2]; module
  have v23 : (s + t - 1) • (x 2 - x 3) = ((s + t - 1) * (k - 1)) • (x 3 - x 6) + ((1 - t) * c + s * e - s * k + s) • (x 4 - x 6) +
      (t * (1 + c - k) - (s - 1) * e) • (x 5 - x 6) := by
    rw [h36, h46, h56, show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, h2]; module
  have hYA : (s + t - 1) • Y N a (1 - b - h) 0 = ((1 - t) * a - s * b - s * h + s) • (x 4 - x 6) + (t * a - (s - 1) * (1 - b - h)) • (x 5 - x 6) := by
    have hY := frame_Y N L a (1 - b - h) 0
    have f8 : ffp a b h c e k s t a (1 - b - h) 0 8 = -((1 - t) * a - s * b - s * h + s) := by simp [ffp]; ring
    have f7 : ffp a b h c e k s t a (1 - b - h) 0 7 = -(t * a - (s - 1) * (1 - b - h)) := by simp [ffp]; ring
    rw [f8, f7] at hY
    rw [hY]; module
  have hY1 : (s + t - 1) • Y N (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2) =
      ((s + t - 1) * (t * a - (s - 1) * (1 - b - h))) • (x 3 - x 6) + ((s + t - 1) * ((1 - t) * a - s * b - s * h + s)) • (x 4 - x 6) := by
    have hY := frame_Y N L (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2)
    have f8 : ffp a b h c e k s t (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2) 8 = -((s + t - 1) * ((1 - t) * a - s * b - s * h + s)) := by
      simp [ffp, v37]; ring
    have f7 : ffp a b h c e k s t (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2) 7 = 0 := by simp [ffp, v37]; ring
    have f5 : v37 a b h s t 2 = -(t * a - (s - 1) * (1 - b - h)) := by simp [v37]; ring
    rw [hY, f8, f7, f5]; module
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hs2 := mul_pos hsg hsg
  -- the rows in the frame
  have q1 : 0 ≤ (t * a - (s - 1) * (1 - b - h)) * ((1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ + t * ⟪x 3 - x 6, x 5 - x 6⟫) +
      ((1 - t) * a - s * b - s * h + s) * ((1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫) := by
    refine nonneg_of_mul_nonneg_right ?_ hsg
    have p := mul_nonneg hs2.le r1
    have e1 : (s + t - 1) * (s + t - 1) * ⟪x 1 - x 4, Y N (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2)⟫ =
        ⟪(s + t - 1) • (x 1 - x 4), (s + t - 1) • Y N (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2)⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [e1, v14, hY1] at p
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at p
    rw [real_inner_comm (x 3 - x 6) (x 4 - x 6), real_inner_comm (x 3 - x 6) (x 5 - x 6), real_inner_comm (x 4 - x 6) (x 5 - x 6)] at p
    linarith
  have gv : ∀ z : ℝ³, (s + t - 1) * ⟪z, x 2 - x 1⟫ = (s + t - 1) * k * ⟪z, x 3 - x 6⟫ - (s * k - (1 - t) * c - s * e) * ⟪z, x 4 - x 6⟫ -
      (t * (k - c) - (1 - s) * e) * ⟪z, x 5 - x 6⟫ := by
    intro z
    rw [← real_inner_smul_right, v21, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have q21 : 0 ≤ ((1 - t) * a - s * b - s * h + s) * ⟪x 4 - x 6, x 2 - x 1⟫ + (t * a - (s - 1) * (1 - b - h)) * ⟪x 5 - x 6, x 2 - x 1⟫ := by
    have p := mul_nonneg hsg.le r21
    rw [← real_inner_smul_right, hYA, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 4 - x 6) (x 2 - x 1),
      real_inner_comm (x 5 - x 6) (x 2 - x 1)] at p
    exact p
  have q23 : 0 ≤ (s + t - 1) * (k - 1) * (((1 - t) * a - s * b - s * h + s) * ⟪x 3 - x 6, x 4 - x 6⟫ + (t * a - (s - 1) * (1 - b - h)) * ⟪x 3 - x 6, x 5 - x 6⟫) +
      ((1 - t) * c + s * e - s * k + s) * ((1 - t) * a - s * b - s * h + s) * ⟪x 4 - x 6, x 4 - x 6⟫ +
      (((1 - t) * c + s * e - s * k + s) * (t * a - (s - 1) * (1 - b - h)) + (t * (1 + c - k) - (s - 1) * e) * ((1 - t) * a - s * b - s * h + s)) * ⟪x 4 - x 6, x 5 - x 6⟫ +
      (t * (1 + c - k) - (s - 1) * e) * (t * a - (s - 1) * (1 - b - h)) * ⟪x 5 - x 6, x 5 - x 6⟫ := by
    have p := mul_nonneg hs2.le r23
    have e1 : (s + t - 1) * (s + t - 1) * ⟪x 2 - x 3, Y N a (1 - b - h) 0⟫ = ⟪(s + t - 1) • (x 2 - x 3), (s + t - 1) • Y N a (1 - b - h) 0⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [e1, v23, hYA] at p
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at p
    rw [real_inner_comm (x 4 - x 6) (x 5 - x 6)] at p
    linarith
  have hdu : (1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ + t * ⟪x 3 - x 6, x 5 - x 6⟫ ≤ 0 := by
    linarith [mul_nonneg ht0.le (neg_nonneg.2 hUB), mul_nonneg ht.le (neg_nonneg.2 hUC)]
  have hD : 0 ≤ (1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫ := by
    refine nonneg_of_mul_nonneg_right ?_ hal
    linarith [mul_nonneg hbt.le (neg_nonneg.2 hdu)]
  -- `z4 < z6`
  have s46 : ⟪x 4 - x 6, x 2 - x 1⟫ < 0 := by
    have p := gv (x 4 - x 6)
    rw [real_inner_comm (x 3 - x 6) (x 4 - x 6)] at p
    have p1 := mul_nonneg (mul_nonneg (mul_nonneg ht.le hsg.le) hk0.le) (neg_nonneg.2 hUB)
    have p2 := mul_nonneg hga.le hD
    have p3 := mul_pos (mul_pos hsg (sub_pos.2 hte)) hBB
    have p4 : t * ((s + t - 1) * ⟪x 4 - x 6, x 2 - x 1⟫) < 0 := by rw [p]; linarith
    by_contra hcon
    push Not at hcon
    linarith [mul_nonneg ht.le (mul_nonneg hsg.le hcon)]
  -- `z6 < z5`
  have s65 : 0 < ⟪x 5 - x 6, x 2 - x 1⟫ := by
    by_contra hcon
    push Not at hcon
    linarith [mul_nonneg hbt.le (neg_nonneg.2 hcon), mul_pos hal (neg_pos.2 s46)]
  -- `z1 < z4`
  have s14 : ⟪x 1 - x 4, x 2 - x 1⟫ < 0 := by
    have p : (s + t - 1) * ((s + t - 1) * ⟪x 1 - x 4, x 2 - x 1⟫) =
        (s + t - 1) * k * ((1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ + t * ⟪x 3 - x 6, x 5 - x 6⟫) -
        (s * k - (1 - t) * c - s * e) * ((1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫) -
        (t * (k - c) - (1 - s) * e) * ((1 - t) * ⟪x 4 - x 6, x 5 - x 6⟫ + t * ⟪x 5 - x 6, x 5 - x 6⟫) := by
      rw [← real_inner_smul_left, v14, inner_add_left, real_inner_smul_left, real_inner_smul_left, mul_add, mul_left_comm _ (1 - t), mul_left_comm _ t,
        gv, gv, real_inner_comm (x 3 - x 6) (x 4 - x 6), real_inner_comm (x 3 - x 6) (x 5 - x 6), real_inner_comm (x 4 - x 6) (x 5 - x 6)]
      ring
    by_contra hcon
    push Not at hcon
    have p0 := mul_nonneg hsg.le (mul_nonneg hsg.le hcon)
    rw [p] at p0
    refine elim14 hal hbt hbe hga H.x2F7 hk0 ht ht0 hsg ?_ ?_ ?_ ?_ hUB hUC hBC hBB hCC p0 q1 q23
    · linarith [mul_pos hn' hsg]
    · linarith [mul_nonneg hsg.le (sub_nonneg.2 hce)]
    · linarith [mul_pos hsg (by linarith : 0 < t + e - t * k)]
    · linarith
  -- the rim 01465
  have hm := modesE N hN L (v := ![-c, -e, k]) (d := ![0, 0, -1]) (fun i => by
    fin_cases i
    · right; constructor
      · refine le_of_eq ?_; simp [upE, ffp]; ring
      · simp [upE, ffp]; linarith
    · left; simp [upE, ffp]; linarith
    · left; simp [upE, ffp]; linarith
    · left; simp [upE, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [upE, ffp]; ring
      · simp [upE, ffp]; exact he
    · left; simp [upE, ffp]; exact hk0
    · left; simp [upE, ffp]; linarith
    · left; simp [upE, ffp]; linarith
    · left; simp [upE, ffp]; linarith)
  have hYv : Y N (-c) (-e) k = -(x 2 - x 1) := by rw [h2]; unfold Y; module
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hYv, inner_neg_right] at hm
  rw [inner_sub_left] at s46 s65 s14
  rcases hm with hm | hm | hm <;> linarith

/-- `RegionW6` in the letters of the normal form. -/
def RegionW6N (N : NF29 x) : Prop := RegionW6 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionW6_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (ht1 : N.t < 1) (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (R : RegionW6N N) : False :=
  w6_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) ht1 h1 (by linarith) R

end geom

/-- The open statement `PRows.StageGOpen29Q8` with one more hypothesis, the negation of `RegionW6N`. -/
def StageGOpen29Q9 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RegionW6N N → False

theorem stageGOpen29Q8_of_Q9 (hQ : StageGOpen29Q9) : PRows.StageGOpen29Q8 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5
    (fun R => regionW6_false N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.SlabH0.h0_le_one N hI hD) ha R)

end Minimality.H29.RimE
