module

public import CompactSeptopert.CellGap

@[expose] public section

/-!
# The leaves are correct

`BoxGood` is the claim for a box: each pose of the box in the chamber `q ≤ p` and in the cell is good. The integer inequalities of a leaf prove this claim (`boxGood_of_leafOK`,
`boxGood_of_outOK`).
-/

namespace CompactSeptopert

open scoped Matrix
open Kernel Finset

/-- The point `(p, q, a, b, r)` is in the box. The upper end for `p` belongs to the box only at the end of the domain. -/
structure InBox (p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : ℕ) (p q a b r : ℝ) : Prop where
  p0 : (p0 : ℝ) ≤ 16384 * (p + 1)
  p1 : 16384 * (p + 1) < p1 ∨ p1 = 32768 ∧ 16384 * (p + 1) ≤ p1
  q0 : (q0 : ℝ) ≤ 16384 * (q + 1)
  q1 : 16384 * (q + 1) ≤ q1
  a0 : (a0 : ℝ) ≤ 16384 * (a + 1)
  a1 : 16384 * (a + 1) ≤ a1
  b0 : (b0 : ℝ) ≤ 16384 * (b + 1)
  b1 : 16384 * (b + 1) ≤ b1
  r0 : (r0 : ℝ) ≤ 16384 * r
  r1 : 16384 * r ≤ r1

/-- The scalar part, and the factor of the vector part without its sign. -/
def tQ (kind : ℕ) (r : ℝ) : ℝ := if kind = 0 then 1 else r
def rQ (kind : ℕ) (r : ℝ) : ℝ := if kind = 0 then r else 1

/-- The claim for a box. -/
def BoxGood (f : Fin 3) (kind : ℕ) (neg : Bool) (p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : ℕ) : Prop :=
  ∀ p q a b r : ℝ, InBox p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 p q a b r → q ≤ p → Cell ![1, p, q] (tQ kind r) (((sg neg : ℝ) * rQ kind r) • ev f a b) →
    Good ![1, p, q] (tQ kind r) (((sg neg : ℝ) * rQ kind r) • ev f a b)

theorem corner_bound (σ : ℝ) (W : Fin 3 → Fin 3 → ℝ) (h x2 : ℝ) (y z : Fin 3 → ℝ) (e m : ℝ) {a₀ a₁ b₀ b₁ a b : ℝ} (T0 T1 R0 R1 : ℕ)
    (ha : a₀ ≤ a) (ha' : a ≤ a₁) (hb : b₀ ≤ b) (hb' : b ≤ b₁)
    (hF : ∀ j < 3, ∀ k < 4, ∀ c < 4, (T3 R0 R1 R0 R1 j : ℝ) * (((k % 2 : ℕ) : ℝ) * ((a₁ - a₀) ^ 2 * (W 1 1 - W 0 0 - W 2 2 - h)) +
        ((k / 2 : ℕ) : ℝ) * ((b₁ - b₀) ^ 2 * (W 2 2 - W 0 0 - W 1 1 - h))) + 4 * m ≤
      4 * formX σ W h x2 y z (T3 T0 T1 T0 T1 j) (T3 T0 T1 R0 R1 j) (T3 R0 R1 R0 R1 j) e (if c % 2 = 0 then a₀ else a₁) (if c < 2 then b₀ else b₁))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (α ^ 2 + β ^ 2 + α * β) * m ≤
      formX σ W h x2 y z ((α * T0 + β * T1) ^ 2) ((α * T0 + β * T1) * (α * R0 + β * R1)) ((α * R0 + β * R1) ^ 2) e a b := by
  have g := fun j hj => formX_box σ W h x2 y z _ _ _ e m (Nat.cast_nonneg _) ha ha' hb hb' (hF j hj)
  have g0 := g 0 (by norm_num); have g1 := g 1 (by norm_num); have g2 := g 2 (by norm_num)
  simp only [T3, Nat.cast_mul, Nat.cast_add] at g0 g1 g2
  exact formX_ray σ W h x2 y z e a b T0 R0 T1 R1 α β m hα hβ g0 g1 g2

/-- The pose in scaled and shifted coordinates. -/
theorem cN_eq {f : Fin 3} {pv qv : ℕ → ℤ} {w : ℕ → ℝ} {p q : ℝ} (h1 : ∑ v ∈ range 4, w v = 1) (hp : ∑ v ∈ range 4, w v * pv v = 16384 * p)
    (hq : ∑ v ∈ range 4, w v * qv v = 16384 * q) : cN w (nu f pv qv) = (16384 : ℝ) • rot f ![1, p, q] := by
  have h0 : cmb w (fun _ => 16384) = 16384 := by unfold cmb; rw [← sum_mul, h1]; norm_num
  funext i
  fin_cases f <;> fin_cases i <;> simp [cN, nu, rot] <;> first | exact h0 | exact hp | exact hq

section
variable {f : Fin 3} {kind p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : ℕ} {neg : Bool} {pv qv : ℕ → ℤ}

theorem sg_sq (neg : Bool) : ((sg neg : ℤ) : ℝ) ^ 2 = 1 := by cases neg <;> simp [sg]

/-- The data of a pose of the box: weights for the corner views and for the two ends. -/
theorem pose_data (hk : kind < 2) (hH : Hull p0 p1 q0 q1 pv qv) (d : Dom p0 p1 q0 q1 a0 a1 b0 b1 r0 r1) {p q a b r : ℝ} (hb : InBox p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 p q a b r)
    (hpq : q ≤ p) (hc : Cell ![1, p, q] (tQ kind r) (((sg neg : ℝ) * rQ kind r) • ev f a b)) :
    ∃ (w : ℕ → ℝ) (α β : ℝ), (∀ v, 0 ≤ w v) ∧ ∑ v ∈ range 4, w v = 1 ∧ 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧
      16384 * tQ kind r = α * (tE kind r0 : ℕ) + β * (tE kind r1 : ℕ) ∧ 16384 * rQ kind r = α * (rE kind r0 : ℕ) + β * (rE kind r1 : ℕ) ∧
      0 ≤ 16384 * tQ kind r ∧ 0 ≤ 16384 * rQ kind r ∧ (if kind = 0 then 16384 * tQ kind r = 16384 else 16384 * rQ kind r = 16384) ∧
      cmb w (fun v => qv v - pv v) ≤ 0 ∧ cN w (nu f pv qv) = (16384 : ℝ) • rot f ![1, p, q] ∧
      Cell (cN w (nu f pv qv)) (16384 * tQ kind r) (((sg neg : ℝ) * (16384 * rQ kind r)) • ev 0 (16384 * a / 16384) (16384 * b / 16384)) ∧
      (Good (cN w (nu f pv qv)) (16384 * tQ kind r) (((sg neg : ℝ) * (16384 * rQ kind r)) • ev 0 (16384 * a / 16384) (16384 * b / 16384)) →
        Good ![1, p, q] (tQ kind r) (((sg neg : ℝ) * rQ kind r) • ev f a b)) := by
  have hp1 : 16384 * (p + 1) ≤ p1 := by rcases hb.p1 with h | h; exacts [h.le, h.2]
  obtain ⟨w, hw, h1, hp, hq⟩ := hH.hull (16384 * p) (16384 * q) (by linarith [hb.p0]) (by linarith) (by linarith [hb.q0]) (by linarith [hb.q1]) (by linarith)
  obtain ⟨x, hx, hx', e⟩ := exists_lerp hb.r0 hb.r1
  have hN := cN_eq (f := f) h1 hp hq
  have eu : (16384 : ℝ) • rot f (((sg neg : ℝ) * rQ kind r) • ev f a b) = ((sg neg : ℝ) * (16384 * rQ kind r)) • ev 0 (16384 * a / 16384) (16384 * b / 16384) := by
    rw [rot_ev, smul_smul, show 16384 * a / 16384 = a by ring, show 16384 * b / 16384 = b by ring]; congr 1; ring
  have r00 : (0 : ℝ) ≤ r0 := Nat.cast_nonneg _
  refine ⟨w, 1 - x, x, hw, h1, by linarith, hx, by ring, ?_, ?_, ?_, ?_, ?_, ?_, hN, ?_, fun h => ?_⟩
  · unfold tQ tE; split
    · push_cast; ring
    · rw [e]; ring
  · unfold rQ rE; split
    · rw [e]; ring
    · push_cast; ring
  · unfold tQ; split
    · norm_num
    · linarith [hb.r0]
  · unfold rQ; split
    · linarith [hb.r0]
    · norm_num
  · unfold tQ rQ; split <;> norm_num
  · have : cmb w (fun v => qv v - pv v) = 16384 * q - 16384 * p := by
      rw [← hp, ← hq, ← sum_sub_distrib]; unfold cmb; exact sum_congr rfl fun v _ => by push_cast; ring
    rw [this]; linarith
  · rw [hN, ← eu]; exact (hc.rot f).scale (by norm_num)
  · rw [hN, ← eu] at h
    exact good_of_rot f (good_of_scale (by norm_num) (by norm_num) h)

theorem ca_real (a0 a1 c : ℕ) : ((ca a0 a1 c : ℤ) : ℝ) = if c % 2 = 0 then (a0 : ℝ) - 16384 else (a1 : ℝ) - 16384 := by unfold ca; split <;> push_cast <;> rfl
theorem cb_real (a0 a1 c : ℕ) : ((cb a0 a1 c : ℤ) : ℝ) = if c < 2 then (a0 : ℝ) - 16384 else (a1 : ℝ) - 16384 := by unfold cb; split <;> push_cast <;> rfl

theorem aff_half (y : Fin 3 → ℝ) (a b : ℝ) : aff y a b = 2 * (((1 / 2 : ℝ) • y) 0 + ((1 / 2 : ℝ) • y) 1 * a + ((1 / 2 : ℝ) • y) 2 * b) := by
  unfold aff; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem boxGood_of_outOK (hk : kind < 2) (hH : Hull p0 p1 q0 q1 pv qv) (d : Dom p0 p1 q0 q1 a0 a1 b0 b1 r0 r1) (h : OutOK f kind (sg neg) pv qv a0 a1 b0 b1 r0 r1) :
    BoxGood f kind neg p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 := by
  intro p q a b r hb hpq hc
  exfalso
  obtain ⟨μ, hμ, h⟩ := h
  obtain ⟨w, α, β, hw, h1, hα, hβ, hαβ, eT, eR, hT, hR, hkk, hch, _, hC, _⟩ := pose_data hk hH d hb hpq hc
  have hneg := ext_nonpos (kind := kind) hμ hw h1 hT hR hkk hch hC
  have hm : 1 / 4 ≤ (α ^ 2 + β ^ 2 + α * β) * (1 / 2) := by nlinarith [sq_nonneg (α - β)]
  have key : ∀ v < 4, 1 / 4 ≤ (16384 * tQ kind r) ^ 2 * (ex2 kind μ (nu f pv qv) (fun v => qv v - pv v) v : ℝ) +
      16384 * tQ kind r * (16384 * rQ kind r) * aff (yc kind (sg neg) μ (nu f pv qv) (fun v => qv v - pv v) v) (16384 * a) (16384 * b) +
      (16384 * rQ kind r) ^ 2 * aff (zc kind (sg neg) μ (nu f pv qv) (fun v => qv v - pv v) v) (16384 * a) (16384 * b) := by
    intro v hv
    have := corner_bound (sg neg) 0 0 (ex2 kind μ (nu f pv qv) (fun v => qv v - pv v) v) (yc kind (sg neg) μ (nu f pv qv) (fun v => qv v - pv v) v)
      (zc kind (sg neg) μ (nu f pv qv) (fun v => qv v - pv v) v) 16384 (1 / 2) (a := 16384 * a) (b := 16384 * b) (tE kind r0) (tE kind r1) (rE kind r0) (rE kind r1)
      (a₀ := (a0 : ℝ) - 16384) (a₁ := (a1 : ℝ) - 16384) (b₀ := (b0 : ℝ) - 16384) (b₁ := (b1 : ℝ) - 16384)
      (by linarith [hb.a0]) (by linarith [hb.a1]) (by linarith [hb.b0]) (by linarith [hb.b1]) (fun j hj k _ c hc => ?_) hα hβ
    · rw [← eT, ← eR] at this
      refine hm.trans (this.trans_eq ?_)
      simp [formX, form, aff]
    · have i := (Int.cast_le (R := ℝ)).mpr (h j hj c hc v hv)
      push_cast [exr_aff, exs_aff] at i
      rw [ca_real, cb_real] at i
      simp only [formX, form, Pi.zero_apply]
      unfold aff at i
      linarith
  have : 1 / 4 ≤ ∑ v ∈ range 4, w v * ((16384 * tQ kind r) ^ 2 * (ex2 kind μ (nu f pv qv) (fun v => qv v - pv v) v : ℝ) +
      16384 * tQ kind r * (16384 * rQ kind r) * aff (yc kind (sg neg) μ (nu f pv qv) (fun v => qv v - pv v) v) (16384 * a) (16384 * b) +
      (16384 * rQ kind r) ^ 2 * aff (zc kind (sg neg) μ (nu f pv qv) (fun v => qv v - pv v) v) (16384 * a) (16384 * b)) := by
    calc (1 : ℝ) / 4 = ∑ v ∈ range 4, w v * (1 / 4) := by rw [← sum_mul, h1]; ring
      _ ≤ _ := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (key v (mem_range.mp hv)) (hw v)
  linarith

/-- The vertex of contact `k`. -/
def cs (k : Fin 8) : Fin 7 := ⟨min k 6, by omega⟩

theorem vt_V (l : Fin 3) (k : Fin 8) : (vt l k : ℤ) = V (cs k) l + 7 := by revert l k; decide +kernel
theorem vt_V' (l : Fin 3) (j : Fin 7) : (vt l j : ℤ) = V j l + 7 := by revert l j; decide +kernel

theorem boxGood_of_leafOK (hk : kind < 2) (hH : Hull p0 p1 q0 q1 pv qv) (d : Dom p0 p1 q0 q1 a0 a1 b0 b1 r0 r1) (h : LeafOK f kind (sg neg) pv qv a0 a1 b0 b1 r0 r1) :
    BoxGood f kind neg p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 := by
  intro p q a b r hb hpq hc
  obtain ⟨μ, hμ, γ, hγ, ⟨i₀, hi₀, k₀, hk₀, hpos⟩, m, hm, h⟩ := h
  obtain ⟨w, α, β, hw, h1, hα, hβ, hαβ, eT, eR, hT, hR, hkk, hch, _, hC, hG⟩ := pose_data hk hH d hb hpq hc
  refine hG ?_
  have hneg := ext_nonpos (kind := kind) hμ hw h1 hT hR hkk hch hC
  set ν := nu f pv qv with hν
  let c : Fin 8 → Fin 3 → ℝ := fun k i => γ i k
  let N : ℕ → Fin 3 → ℝ := fun v i => ν i v
  have hd : ∀ v k i, (N v ⨯₃ c k) i = (dd ν γ i k v : ℝ) := by
    intro v k i; fin_cases i <;> simp [N, c, crossProduct, dd]
  have hN : cN w ν = ∑ v ∈ range 4, w v • N v := by
    funext i; simp [cN, cmb, N, Finset.sum_apply]
  have hdsum : ∀ i v, ∑ s ∈ range 8, dd ν γ i s v = 0 := by
    intro i v
    unfold dd; split <;> rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hγ, hγ] <;> ring
  have hdsum' : ∀ (i : ℕ) v, ∑ k : Fin 8, (dd ν γ i k v : ℝ) = 0 := by
    intro i v
    have := hdsum i v
    rw [Finset.sum_range] at this
    exact_mod_cast this
  refine good_of_gap c cs ?_ ?_ ?_
  · funext i
    have := hγ i
    rw [Finset.sum_range] at this
    simp only [c, Finset.sum_apply, Pi.zero_apply]
    exact_mod_cast this
  · -- a direction that is not 0
    refine ⟨⟨k₀, hk₀⟩, fun h0 => ?_⟩
    have h0' := congrFun h0 ⟨i₀, hi₀⟩
    rw [hN] at h0'
    have e : ((∑ v ∈ range 4, w v • N v) ⨯₃ c ⟨k₀, hk₀⟩) ⟨i₀, hi₀⟩ = ∑ v ∈ range 4, w v * (dd ν γ i₀ k₀ v : ℝ) := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hd]
    rw [e, Pi.zero_apply] at h0'
    have : (1 : ℝ) ≤ ∑ v ∈ range 4, w v * (dd ν γ i₀ k₀ v : ℝ) := by
      calc (1 : ℝ) = ∑ v ∈ range 4, w v * 1 := by simp [h1]
        _ ≤ _ := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (by exact_mod_cast hpos v (mem_range.mp hv)) (hw v)
    linarith
  · -- the gap
    set σ : ℝ := ((sg neg : ℤ) : ℝ) with hσ
    set T := 16384 * tQ kind r with hTd
    set R := 16384 * rQ kind r with hRd
    set U := (σ * R) • ev 0 (16384 * a / 16384) (16384 * b / 16384) with hU
    set X : ℕ → ℝ := fun v => T ^ 2 * (ex2 kind μ ν (fun v => qv v - pv v) v : ℝ) + T * R * aff (yc kind σ μ ν (fun v => qv v - pv v) v) (16384 * a) (16384 * b) +
      R ^ 2 * aff (zc kind σ μ ν (fun v => qv v - pv v) v) (16384 * a) (16384 * b) with hX
    have key : ∀ v < 4, 0 ≤ 16384 ^ 2 * gap c cs (N v) T U + 1 / 2 * X v := by
      intro v hv
      let W : Fin 3 → Fin 3 → ℝ := fun i l => (ww ν γ i l v : ℝ)
      let hh : ℝ := ((∑ s ∈ range 8, m s v : ℤ) : ℝ)
      have hW : ∀ i l, W i l = ∑ k, (N v ⨯₃ c k) i * vR (cs k) l := by
        intro i l
        have e : ∀ k : Fin 8, (N v ⨯₃ c k) i * vR (cs k) l = (dd ν γ i k v : ℝ) * (vt l k : ℝ) - 7 * (dd ν γ i k v : ℝ) := by
          intro k
          have : ((vt l k : ℕ) : ℝ) = (V (cs k) l : ℝ) + 7 := by exact_mod_cast vt_V l k
          rw [hd, this]; unfold vR; ring
        rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, ← mul_sum, hdsum', mul_zero, sub_zero]
        show ((ww ν γ i l v : ℤ) : ℝ) = _
        unfold ww; rw [Finset.sum_range]; push_cast; rfl
      have hhH : ∑ k, H (N v ⨯₃ c k) ≤ hh := by
        have e : ∀ k : Fin 8, H (N v ⨯₃ c k) ≤ (m k v : ℝ) - 7 * ((dd ν γ 0 k v : ℝ) + dd ν γ 1 k v + dd ν γ 2 k v) := by
          intro k
          refine H_le fun j => ?_
          have := (Int.cast_le (R := ℝ)).mpr (hm k k.2 v hv j (by omega))
          have e0 : ((vt 0 j : ℕ) : ℝ) = (V j 0 : ℝ) + 7 := by exact_mod_cast vt_V' 0 j
          have e1 : ((vt 1 j : ℕ) : ℝ) = (V j 1 : ℝ) + 7 := by exact_mod_cast vt_V' 1 j
          have e2 : ((vt 2 j : ℕ) : ℝ) = (V j 2 : ℝ) + 7 := by exact_mod_cast vt_V' 2 j
          push_cast at this
          rw [e0, e1, e2] at this
          simp only [dotProduct, Fin.sum_univ_three, hd, vR]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
          linarith
        refine (sum_le_sum fun k _ => e k).trans_eq ?_
        rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, hdsum', hdsum', hdsum']
        show _ = ((∑ s ∈ range 8, m s v : ℤ) : ℝ)
        rw [Finset.sum_range]; push_cast; ring
      have g := le_gap c cs (N v) W hh T (σ * R) 16384 (16384 * a) (16384 * b) hW hhH (by norm_num)
      have cb := corner_bound σ W hh (1 / 2 * (ex2 kind μ ν (fun v => qv v - pv v) v : ℝ)) ((1 / 2 : ℝ) • yc kind σ μ ν (fun v => qv v - pv v) v)
        ((1 / 2 : ℝ) • zc kind σ μ ν (fun v => qv v - pv v) v) 16384 0 (a := 16384 * a) (b := 16384 * b) (tE kind r0) (tE kind r1) (rE kind r0) (rE kind r1)
        (a₀ := (a0 : ℝ) - 16384) (a₁ := (a1 : ℝ) - 16384) (b₀ := (b0 : ℝ) - 16384) (b₁ := (b1 : ℝ) - 16384)
        (by linarith [hb.a0]) (by linarith [hb.a1]) (by linarith [hb.b0]) (by linarith [hb.b1]) (fun j hj k hk c hc => ?_) hα hβ
      · rw [← eT, ← eR, mul_zero] at cb
        have e1 : (σ * R) ^ 2 = R ^ 2 := by rw [mul_pow, hσ, sg_sq, one_mul]
        have e2 : T * (σ * R) = σ * (T * R) := by ring
        rw [e1, e2] at g
        have e3 : formX σ W hh (1 / 2 * (ex2 kind μ ν (fun v => qv v - pv v) v : ℝ)) ((1 / 2 : ℝ) • yc kind σ μ ν (fun v => qv v - pv v) v)
            ((1 / 2 : ℝ) • zc kind σ μ ν (fun v => qv v - pv v) v) (T ^ 2) (T * R) (R ^ 2) 16384 (16384 * a) (16384 * b) =
            form W hh (T ^ 2) (σ * (T * R)) (R ^ 2) 16384 (16384 * a) (16384 * b) + 1 / 2 * X v := by
          rw [hX]; dsimp only; rw [aff_half (yc _ _ _ _ _ _), aff_half (zc _ _ _ _ _ _)]; unfold formX; ring
        rw [e3] at cb
        linarith
      · have i := (Int.cast_le (R := ℝ)).mpr (h k hk j hj c hc v hv)
        rw [mul_zero, add_zero]
        have s1 : ((a1 - a0 : ℕ) : ℝ) = a1 - a0 := Nat.cast_sub d.a
        have s2 : ((b1 - b0 : ℕ) : ℝ) = b1 - b0 := Nat.cast_sub d.b
        simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Nat.cast_mul, s1, s2, exr_aff, exs_aff, Int.cast_ofNat] at i
        unfold cU cR cS at i
        simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_pow, Int.cast_ofNat] at i
        rw [ca_real, cb_real, aff_half (yc _ _ _ _ _ _), aff_half (zc _ _ _ _ _ _)] at i
        generalize (if c % 2 = 0 then (a0 : ℝ) - 16384 else (a1 : ℝ) - 16384) = A at i ⊢
        generalize (if c < 2 then (b0 : ℝ) - 16384 else (b1 : ℝ) - 16384) = B at i ⊢
        refine le_of_eq_of_le ?_ (i.trans_eq ?_)
        · simp only [W, hh, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; ring
        · simp only [formX, form, W, hh, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; ring
    have s := sum_nonneg fun v hv => mul_nonneg (hw v) (key v (mem_range.mp hv))
    have e : ∑ v ∈ range 4, w v * (16384 ^ 2 * gap c cs (N v) T U + 1 / 2 * X v) =
        16384 ^ 2 * ∑ v ∈ range 4, w v * gap c cs (N v) T U + 1 / 2 * ∑ v ∈ range 4, w v * X v := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
    rw [e] at s
    have gv := gap_view (range 4) w (fun v _ => hw v) N c cs T U
    rw [hN]
    linarith
end

end CompactSeptopert

end
