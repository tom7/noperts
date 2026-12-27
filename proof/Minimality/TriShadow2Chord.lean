module

public import Minimality.TriShadow2

@[expose] public section

/-!
# Lemma T over an edge with a general mixed tilt and points on the far side

`isRupert_triShadow2` with the tilt `-s α r1 + s β r2` (`α, β > 0`) and the
far-side test given as `TiltOK` (see `TriShadowChord.lean`).

`hasInwardMotion_triShadow2_gen_tilt` allows the far ends to tie, with three modes in place of
`s z_B < s z_A`; `hasInwardMotion_triShadow2_tilt` (here) and `isRupert_triShadow2_gen`
(`TriTie.lean`) are its special cases. It rests on one sequence fact
(`localMax_unique_of_run`): if every position of a cyclic sequence outside a run has a
strictly larger neighbour, and the run has no interior local minimum, the local maximum
is unique.
-/

namespace Minimality

open Finset Filter Topology
open scoped RealInnerProductSpace

/-- `vert_tiltOK` for the tilt `(-s α, s β)`. -/
theorem vert_tiltOK_tilt {s zp zq ay by' zy α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : 0 < s * (zq - zp)) (ha : 0 ≤ ay) (hb : 0 ≤ by') (hy : 0 < ay + by') :
    TiltOK 0 0 zp 0 0 zq ay by' zy (-s * α) (s * β) := by
  right; refine ⟨by ring, ?_⟩
  have : 0 < β * ay + α * by' := by
    rcases ha.lt_or_eq with ha | ha
    · linarith only [mul_pos hβ ha, mul_nonneg hα.le hb]
    · subst ha; nlinarith [mul_pos hα (show 0 < by' by linarith)]
  linarith only [mul_pos h this]

/-- **One concave run.** Positions `0, …, L` of a cyclic sequence form a run
with no interior local minimum, and every other position has a strictly larger
neighbour. Then the sequence has at most one strict local maximum. -/
theorem localMax_unique_of_run {K L : ℕ} [NeZero K] (w : ZMod K → ℝ)
    (hout : ∀ l : ℕ, L < l → l < K →
      w (l : ZMod K) < w ((l - 1 : ℕ) : ZMod K) ∨ w (l : ZMod K) < w ((l + 1 : ℕ) : ZMod K))
    (hconc : ∀ l : ℕ, 1 ≤ l → l < L →
      min (w ((l - 1 : ℕ) : ZMod K)) (w ((l + 1 : ℕ) : ZMod K)) < w (l : ZMod K)) :
    ∀ a b : ZMod K, w (a - 1) < w a → w (a + 1) < w a →
      w (b - 1) < w b → w (b + 1) < w b → a = b := by
  have hcast : ∀ a : ZMod K, ((a.val : ℕ) : ZMod K) = a := ZMod.natCast_zmod_val
  have hsub : ∀ l : ℕ, 1 ≤ l → ((l : ZMod K) - 1) = ((l - 1 : ℕ) : ZMod K) := by
    intro l hl; rw [Nat.cast_sub hl]; simp
  have hadd : ∀ l : ℕ, ((l : ZMod K) + 1) = ((l + 1 : ℕ) : ZMod K) := by intro l; simp
  -- a local maximum lies in the run
  have inrun' : ∀ l : ℕ, l < K → w ((l : ZMod K) - 1) < w (l : ZMod K) →
      w ((l : ZMod K) + 1) < w (l : ZMod K) → l ≤ L := by
    intro l hlK h1 h2
    by_contra hv; push Not at hv
    rw [hsub l (by omega)] at h1
    rw [hadd] at h2
    rcases hout l hv hlK with h | h <;> linarith
  have inrun : ∀ a : ZMod K, w (a - 1) < w a → w (a + 1) < w a → a.val ≤ L := by
    intro a h1 h2
    have ha := hcast a
    rw [← ha] at h1 h2
    exact inrun' a.val (ZMod.val_lt a) h1 h2
  -- two local maxima in the run would enclose an interior local minimum
  have key : ∀ p q : ℕ, p < q → q ≤ L →
      w ((p + 1 : ℕ) : ZMod K) < w (p : ZMod K) → w ((q - 1 : ℕ) : ZMod K) < w (q : ZMod K) → False := by
    intro p q hpq hqL hp hq
    obtain ⟨c, hc, hcmin⟩ := (Finset.Icc p q).exists_min_image (fun l : ℕ => w (l : ZMod K))
      ⟨p, Finset.mem_Icc.mpr ⟨le_rfl, hpq.le⟩⟩
    obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.mp hc
    have cp : c ≠ p := by
      rintro rfl
      exact absurd (hcmin (c + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (not_le.mpr hp)
    have cq : c ≠ q := by
      rintro rfl
      exact absurd (hcmin (c - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (not_le.mpr hq)
    have := hconc c (by omega) (by omega)
    have e1 := hcmin (c - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have e2 := hcmin (c + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [min_lt_iff] at this
    rcases this with h | h <;> linarith
  intro a b ha1 ha2 hb1 hb2
  have hav := inrun a ha1 ha2
  have hbv := inrun b hb1 hb2
  have ea := hcast a; have eb := hcast b
  have lmax : ∀ x : ZMod K, w (x - 1) < w x → w (x + 1) < w x →
      w ((x.val + 1 : ℕ) : ZMod K) < w (x.val : ZMod K) ∧
        (1 ≤ x.val → w ((x.val - 1 : ℕ) : ZMod K) < w (x.val : ZMod K)) := by
    intro x h1 h2
    have ex := hcast x
    refine ⟨by rw [← hadd, ex]; exact h2, fun h => by rw [← hsub _ h, ex]; exact h1⟩
  rcases lt_trichotomy a.val b.val with h | h | h
  · exact (key a.val b.val h hbv (lmax a ha1 ha2).1 ((lmax b hb1 hb2).2 (by omega))).elim
  · exact ZMod.val_injective K h
  · exact (key b.val a.val h hav (lmax b hb1 hb2).1 ((lmax a ha1 ha2).2 (by omega))).elim

/-- `localMax_unique_of_run` for a run starting at position `c`. -/
private theorem localMax_unique_of_run_shift {K L : ℕ} [NeZero K] (c : ℕ) (w : ZMod K → ℝ)
    (hout : ∀ l : ℕ, L < l → l < K →
      w ((c + l : ℕ) : ZMod K) < w ((c + l - 1 : ℕ) : ZMod K) ∨
        w ((c + l : ℕ) : ZMod K) < w ((c + l + 1 : ℕ) : ZMod K))
    (hconc : ∀ l : ℕ, 1 ≤ l → l < L →
      min (w ((c + l - 1 : ℕ) : ZMod K)) (w ((c + l + 1 : ℕ) : ZMod K)) < w ((c + l : ℕ) : ZMod K)) :
    ∀ a b : ZMod K, w (a - 1) < w a → w (a + 1) < w a →
      w (b - 1) < w b → w (b + 1) < w b → a = b := by
  set w' : ZMod K → ℝ := fun i => w (i + (c : ZMod K)) with hw'
  have shift : ∀ l : ℕ, w' (l : ZMod K) = w ((c + l : ℕ) : ZMod K) := by
    intro l; simp only [hw']; push_cast; ring_nf
  have shiftm : ∀ l : ℕ, 1 ≤ l → w' ((l - 1 : ℕ) : ZMod K) = w ((c + l - 1 : ℕ) : ZMod K) := by
    intro l hl; rw [shift]; congr 2; omega
  have shiftp : ∀ l : ℕ, w' ((l + 1 : ℕ) : ZMod K) = w ((c + l + 1 : ℕ) : ZMod K) := by
    intro l; rw [shift]; congr 2
  have h := localMax_unique_of_run w'
    (fun l h1 h2 => by rw [shiftm l (by omega), shiftp, shift]; exact hout l h1 h2)
    (fun l h1 h2 => by rw [shiftm l h1, shiftp, shift]; exact hconc l h1 h2)
  intro a b ha1 ha2 hb1 hb2
  have e : ∀ x : ZMod K, w' (x - (c : ZMod K)) = w x := fun x => by simp [hw']
  have := h (a - c) (b - c)
    (by rw [show a - (c : ZMod K) - 1 = (a - 1) - c by ring, e, e]; exact ha1)
    (by rw [show a - (c : ZMod K) + 1 = (a + 1) - c by ring, e, e]; exact ha2)
    (by rw [show b - (c : ZMod K) - 1 = (b - 1) - c by ring, e, e]; exact hb1)
    (by rw [show b - (c : ZMod K) + 1 = (b + 1) - c by ring, e, e]; exact hb2)
  exact sub_left_injective this

/-- The hypotheses of `localMax_unique_of_run_shift` for `s z` (run of length
`L` from position `c`), as an open, scale-invariant condition on `z`. -/
def RunSeq (K L c : ℕ) (s : ℝ) (z : ZMod K → ℝ) : Prop :=
  (∀ l ∈ Finset.Ioo L K, s * z ((c + l : ℕ) : ZMod K) < s * z ((c + l - 1 : ℕ) : ZMod K) ∨
      s * z ((c + l : ℕ) : ZMod K) < s * z ((c + l + 1 : ℕ) : ZMod K)) ∧
    (∀ l ∈ Finset.Ioo 0 L, s * z ((c + l - 1 : ℕ) : ZMod K) < s * z ((c + l : ℕ) : ZMod K) ∨
      s * z ((c + l + 1 : ℕ) : ZMod K) < s * z ((c + l : ℕ) : ZMod K))

theorem isOpen_runSeq (K L c : ℕ) (s : ℝ) : IsOpen {z | RunSeq K L c s z} := by
  have cc : ∀ a : ZMod K, Continuous fun z : ZMod K → ℝ => s * z a :=
    fun a => continuous_const.mul (continuous_apply a)
  have e : {z | RunSeq K L c s z} =
      (⋂ l ∈ Finset.Ioo L K, ({z : ZMod K → ℝ | s * z ((c + l : ℕ) : ZMod K) <
        s * z ((c + l - 1 : ℕ) : ZMod K)} ∪ {z | s * z ((c + l : ℕ) : ZMod K) <
        s * z ((c + l + 1 : ℕ) : ZMod K)})) ∩
      (⋂ l ∈ Finset.Ioo 0 L, ({z : ZMod K → ℝ | s * z ((c + l - 1 : ℕ) : ZMod K) <
        s * z ((c + l : ℕ) : ZMod K)} ∪ {z | s * z ((c + l + 1 : ℕ) : ZMod K) <
        s * z ((c + l : ℕ) : ZMod K)})) := by
    ext z; simp only [RunSeq, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
  rw [e]
  refine (isOpen_biInter_finset fun l _ => ?_).inter (isOpen_biInter_finset fun l _ => ?_)
  · exact (isOpen_lt (cc _) (cc _)).union (isOpen_lt (cc _) (cc _))
  · exact (isOpen_lt (cc _) (cc _)).union (isOpen_lt (cc _) (cc _))

theorem runSeq_smul {K L c : ℕ} {s : ℝ} {z : ZMod K → ℝ} {k : ℝ} (hk : 0 < k)
    (h : RunSeq K L c s z) : RunSeq K L c s (fun i => k * z i) := by
  have m : ∀ a b : ZMod K, s * z a < s * z b → s * (k * z a) < s * (k * z b) := by
    intro a b hab
    rw [show s * (k * z a) = k * (s * z a) by ring, show s * (k * z b) = k * (s * z b) by ring]
    exact mul_lt_mul_of_pos_left hab hk
  exact ⟨fun l hl => (h.1 l hl).imp (m _ _) (m _ _), fun l hl => (h.2 l hl).imp (m _ _) (m _ _)⟩

theorem runSeq_localMax {K L c : ℕ} [NeZero K] {s : ℝ} {z : ZMod K → ℝ}
    (h : RunSeq K L c s z) : ∀ a b : ZMod K, s * z (a - 1) < s * z a →
      s * z (a + 1) < s * z a → s * z (b - 1) < s * z b → s * z (b + 1) < s * z b → a = b :=
  localMax_unique_of_run_shift c (fun i => s * z i)
    (fun l h1 h2 => h.1 l (Finset.mem_Ioo.mpr ⟨h1, h2⟩))
    (fun l h1 h2 => min_lt_iff.mpr ((h.2 l (Finset.mem_Ioo.mpr ⟨by omega, h2⟩)).imp id id))

set_option maxHeartbeats 4000000 in
/-- **Lemma T over an edge, general mixed tilt, the tie allowed.** As `hasInwardMotion_triShadow2_tilt` with the modes of `isRupert_triShadow2_gen` in place of `s z_B < s z_A`. -/
theorem hasInwardMotion_triShadow2_gen_tilt (O r1 r2 : ℝ²) (hρ : 0 < cross2 r1 r2) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (s : ℝ) (hs : s = 1 ∨ s = -1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ca cz cb dz : ℕ → ℝ)
    (hca0 : ca 0 = 0) (hcb0 : cb 0 = 0) (hap : s * dz 0 < s * cz 0)
    (hca : ∀ l, l < m → ca l < ca (l + 1)) (hcb : ∀ l, l < n → cb l < cb (l + 1))
    (V : Finset ℝ³)
    (hC1V : ∀ l, l ≤ m → oblPt O r1 r2 (ca l) 0 (cz l) ∈ V)
    (hC2V : ∀ l, l ≤ n → oblPt O r1 r2 0 (cb l) (dz l) ∈ V)
    (hVc : ∀ y ∈ V, ∃ a b z, y = oblPt O r1 r2 a b z ∧ 0 ≤ a ∧ 0 ≤ b ∧
      (TiltOK (ca m) 0 (cz m) 0 (cb n) (dz n) a b z (-s * α) (s * β) ∨
        y = oblPt O r1 r2 (ca m) 0 (cz m) ∨ y = oblPt O r1 r2 0 (cb n) (dz n)) ∧
      (a = 0 → b = 0 → y = oblPt O r1 r2 (ca 0) 0 (cz 0) ∨ y = oblPt O r1 r2 0 (cb 0) (dz 0)) ∧
      (b = 0 → ∀ l, l < m → y ≠ oblPt O r1 r2 (ca l) 0 (cz l) →
        y ≠ oblPt O r1 r2 (ca (l + 1)) 0 (cz (l + 1)) →
        s * ((ca (l + 1) - ca l) * (z - cz l) - (cz (l + 1) - cz l) * (a - ca l)) < 0) ∧
      (a = 0 → ∀ l, l < n → y ≠ oblPt O r1 r2 0 (cb (l + 1)) (dz (l + 1)) →
        y ≠ oblPt O r1 r2 0 (cb l) (dz l) →
        s * ((cb l - cb (l + 1)) * (z - dz (l + 1)) - (dz l - dz (l + 1)) * (b - cb (l + 1))) < 0))
    (hmode : s * dz n < s * cz m ∨ (∀ l, l < m → s * cz l < s * cz (l + 1)) ∨
      (∀ j, j < n → s * dz (j + 1) < s * dz j)) : HasInwardMotion V := by
  have hNZ : NeZero (m + n + 2) := ⟨by omega⟩
  have hval : ∀ v : ℕ, v < m + n + 2 → ((v : ZMod (m + n + 2))).val = v := fun v hv => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv]
  set x : ZMod (m + n + 2) → ℝ³ := fun i => triPt2 O r1 r2 m n ca cz cb dz i.val with hx
  have hxC1 : ∀ v, v ≤ m → x (v : ZMod (m + n + 2)) = oblPt O r1 r2 (ca v) 0 (cz v) := by
    intro v hv; simp only [hx, hval v (by omega), triPt2, hv, ite_true]
  have hxC2 : ∀ l, l ≤ n → x ((m + n + 1 - l : ℕ) : ZMod (m + n + 2)) =
      oblPt O r1 r2 0 (cb l) (dz l) := by
    intro l hl
    simp only [hx, hval (m + n + 1 - l) (by omega), triPt2,
      show ¬ m + n + 1 - l ≤ m by omega, ite_false]
    rw [show m + n + 1 - (m + n + 1 - l) = l by omega]
  have hdepth : ∀ i : ZMod (m + n + 2), ⟪x i, ez⟫ = triZ2 m n cz dz i.val := by
    intro i; simp only [hx, triPt2, triZ2]; split_ifs <;> exact inner_oblPt_ez _ _ _ _ _ _
  -- monotonicity of the chains
  have mono : ∀ (f : ℕ → ℝ) (k : ℕ), (∀ l, l < k → f l < f (l + 1)) →
      ∀ i j, i < j → j ≤ k → f i < f j := by
    intro f k hf i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
      · exact lt_trans (ih h (by omega)) (hf j (by omega))
      · subst h; exact hf i (by omega)
  have hxV : ∀ i, x i ∈ V := by
    intro i; simp only [hx, triPt2]; split_ifs with h
    · exact hC1V _ h
    · exact hC2V _ (by have := ZMod.val_lt i; omega)
  -- distinct positions carry distinct points
  have hxinj : Function.Injective x := by
    intro i j he
    by_contra hij
    have hv : i.val ≠ j.val := fun h => hij (ZMod.val_injective _ h)
    have hi := ZMod.val_lt i; have hj := ZMod.val_lt j
    simp only [hx, triPt2] at he
    split_ifs at he with h1 h2 h2
    · have := (oblPt_inj hρ he).1
      rcases Nat.lt_or_gt_of_ne hv with h | h
      · exact absurd this (mono ca m hca _ _ h h2).ne
      · exact absurd this (mono ca m hca _ _ h h1).ne'
    · obtain ⟨ea, eb, ez'⟩ := oblPt_inj hρ he
      rcases Nat.eq_zero_or_pos (m + n + 1 - j.val) with h0 | h0
      · rcases Nat.eq_zero_or_pos i.val with hi0 | hi0
        · rw [hi0, h0] at ez'; rw [ez'] at hap; exact lt_irrefl _ hap
        · have := mono ca m hca 0 i.val hi0 h1; rw [hca0, ea] at this; linarith only [this]
      · have := mono cb n hcb 0 _ h0 (by omega); rw [hcb0] at this; linarith only [eb, this]
    · obtain ⟨ea, eb, ez'⟩ := oblPt_inj hρ he
      rcases Nat.eq_zero_or_pos (m + n + 1 - i.val) with h0 | h0
      · rcases Nat.eq_zero_or_pos j.val with hj0 | hj0
        · rw [hj0, h0] at ez'; rw [← ez'] at hap; exact lt_irrefl _ hap
        · have := mono ca m hca 0 j.val hj0 h2; rw [hca0, ← ea] at this; linarith only [this]
      · have := mono cb n hcb 0 _ h0 (by omega); rw [hcb0] at this; linarith only [eb, this]
    · have := (oblPt_inj hρ he).2.1
      rcases Nat.lt_or_gt_of_ne hv with h | h
      · exact absurd this (mono cb n hcb _ _ (by omega) (by omega)).ne'
      · exact absurd this (mono cb n hcb _ _ (by omega) (by omega)).ne
  -- the tilt
  set v : ℝ³ := oblPt 0 r1 r2 (-s * α) (s * β) 0 with hv
  have key : ∀ {ap bp zp aq bq zq ay by' zy : ℝ},
      TiltOK ap bp zp aq bq zq ay by' zy (-s * α) (s * β) →
      TiltSign (oblPt O r1 r2 aq bq zq - oblPt O r1 r2 ap bp zp)
        (oblPt O r1 r2 ay by' zy - oblPt O r1 r2 ap bp zp) ez v :=
    fun h => tiltSign_obl O r1 r2 hρ (-s * α) (s * β) h
  have side1 : ∀ {ap aq zp zq ay zy : ℝ}, s * ((aq - ap) * (zy - zp) - (zq - zp) * (ay - ap)) < 0 →
      TiltOK ap 0 zp aq 0 zq ay 0 zy (-s * α) (s * β) := by
    intro ap aq zp zq ay zy h
    apply tiltOK_side1_on
    rcases hs with rfl | rfl
    · left; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
  have side2 : ∀ {bp bq zp zq by' zy : ℝ},
      s * ((bq - bp) * (zy - zp) - (zq - zp) * (by' - bp)) < 0 →
      TiltOK 0 bp zp 0 bq zq 0 by' zy (-s * α) (s * β) := by
    intro bp bq zp zq by' zy h
    apply tiltOK_side2_on
    rcases hs with rfl | rfl
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩
  have tests : ∀ y ∈ V, ∀ i : ZMod (m + n + 2), y ≠ x i → y ≠ x (i + 1) →
      TiltSign (x (i + 1) - x i) (y - x i) ez v := by
    intro y hy i hyi hyi1
    obtain ⟨a, b, z, rfl, ha, hb, hin, hap0, hr1, hr2⟩ := hVc y hy
    obtain ⟨w, hwlt, rfl⟩ : ∃ w, w < m + n + 2 ∧ (w : ZMod (m + n + 2)) = i :=
      ⟨i.val, ZMod.val_lt i, ZMod.natCast_zmod_val i⟩
    have hsucc : ((w : ZMod (m + n + 2)) + 1) = ((w + 1 : ℕ) : ZMod (m + n + 2)) := by simp
    rw [hsucc] at hyi1 ⊢
    rcases Nat.lt_or_ge w m with h1 | h1
    · rw [hxC1 w h1.le] at hyi ⊢
      rw [hxC1 (w + 1) h1] at hyi1 ⊢
      apply key
      rcases hb.lt_or_eq with hb | hb
      · exact tiltOK_side1_off (hca _ h1) hb
      · subst hb; exact side1 (hr1 rfl _ h1 hyi hyi1)
    rcases Nat.lt_or_ge w (m + 1) with h2 | h2
    · have hwm : w = m := by omega
      subst w
      have e1 : x ((m + 1 : ℕ) : ZMod (m + n + 2)) = oblPt O r1 r2 0 (cb n) (dz n) := by
        rw [show m + 1 = m + n + 1 - n by omega, hxC2 n le_rfl]
      rw [hxC1 m le_rfl] at hyi ⊢
      rw [e1] at hyi1 ⊢
      apply key
      rcases hin with hin | hin | hin
      · exact hin
      · exact absurd hin hyi
      · exact absurd hin hyi1
    rcases Nat.lt_or_ge w (m + n + 1) with h3 | h3
    · -- a segment of `C2`, inward
      obtain ⟨l, hln, rfl⟩ : ∃ l, l < n ∧ m + n - l = w := ⟨m + n - w, by omega, by omega⟩
      rw [show m + n - l = m + n + 1 - (l + 1) by omega] at hyi hyi1 ⊢
      rw [hxC2 (l + 1) (by omega)] at hyi ⊢
      rw [show m + n + 1 - (l + 1) + 1 = m + n + 1 - l by omega, hxC2 l hln.le] at hyi1 ⊢
      apply key
      rcases ha.lt_or_eq with ha | ha
      · exact tiltOK_side2_off (hcb _ hln) ha
      · subst ha; exact side2 (hr2 rfl _ hln hyi hyi1)
    · -- the vertical edge from `C2 0` up to `C1 0`
      have hwk : w = m + n + 1 := by omega
      subst w
      rw [show m + n + 1 = m + n + 1 - 0 by omega] at hyi hyi1 ⊢
      rw [hxC2 0 (Nat.zero_le _)] at hyi ⊢
      have e1 : x ((m + n + 1 - 0 + 1 : ℕ) : ZMod (m + n + 2)) = oblPt O r1 r2 (ca 0) 0 (cz 0) := by
        rw [show m + n + 1 - 0 + 1 = m + n + 2 by omega, ZMod.natCast_self,
          show (0 : ZMod (m + n + 2)) = ((0 : ℕ) : ZMod (m + n + 2)) by simp]
        exact hxC1 0 (Nat.zero_le _)
      rw [e1] at hyi1 ⊢
      rw [hca0] at hyi1 ⊢; rw [hcb0] at hyi ⊢
      apply key
      apply vert_tiltOK_tilt hα hβ (by linarith) ha hb
      by_contra hpos
      have ha0 : a = 0 := by linarith only [ha, hb, hpos]
      have hb0 : b = 0 := by linarith only [ha, hb, hpos]
      rcases hap0 ha0 hb0 with e | e
      · rw [hca0] at e; exact hyi1 (by rw [← e, ha0, hb0])
      · rw [hcb0] at e; exact hyi (by rw [← e, ha0, hb0])
  have hcyc : ∀ i j : ZMod (m + n + 2), j ≠ i → j ≠ i + 1 →
      TiltSign (x (i + 1) - x i) (x j - x i) ez v := by
    intro i j h1 h2
    exact tests (x j) (hxV j) i (fun h => h1 (hxinj h)) (fun h => h2 (hxinj h))
  have hrest : ∀ y ∈ V, (∀ j, y ≠ x j) → ∀ i,
      TiltSign (x (i + 1) - x i) (y - x i) ez v :=
    fun y hy hyx i => tests y hy i (hyx i) (hyx (i + 1))
  -- the depths are unimodal
  set Z : ZMod (m + n + 2) → ℝ := fun i => triZ2 m n cz dz i.val with hZ
  have hZpos : ∀ l, l < m + n + 2 → Z (l : ZMod (m + n + 2)) = triZ2 m n cz dz l := by
    intro l hl; simp only [hZ, hval l hl]
  have hZ1 : ∀ l, l ≤ m → Z (l : ZMod (m + n + 2)) = cz l := by
    intro l hl; rw [hZpos l (by omega)]; simp [triZ2, hl]
  have hZ2 : ∀ l, m + 1 ≤ l → l ≤ m + n + 1 → Z (l : ZMod (m + n + 2)) = dz (m + n + 1 - l) := by
    intro l h1 h2; rw [hZpos l (by omega)]; simp [triZ2, show ¬ l ≤ m by omega]
  have hZk : Z ((m + n + 2 : ℕ) : ZMod (m + n + 2)) = cz 0 := by
    rw [ZMod.natCast_self, show (0 : ZMod (m + n + 2)) = ((0 : ℕ) : ZMod (m + n + 2)) by simp,
      hZ1 0 (Nat.zero_le _)]
  have coords1 : ∀ l, l ≤ m → ∀ j, j < m → oblPt O r1 r2 (ca l) 0 (cz l) ≠
      oblPt O r1 r2 (ca j) 0 (cz j) → oblPt O r1 r2 (ca l) 0 (cz l) ≠
      oblPt O r1 r2 (ca (j + 1)) 0 (cz (j + 1)) →
      s * ((ca (j + 1) - ca j) * (cz l - cz j) - (cz (j + 1) - cz j) * (ca l - ca j)) < 0 := by
    intro l hl j hj h1 h2
    obtain ⟨a, b, z, he, -, -, -, -, hr1, -⟩ := hVc _ (hC1V l hl)
    obtain ⟨ea, eb, ez'⟩ := oblPt_inj hρ he
    subst ea ez'
    exact hr1 eb.symm j hj (he ▸ h1) (he ▸ h2)
  have coords2 : ∀ l, l ≤ n → ∀ j, j < n → oblPt O r1 r2 0 (cb l) (dz l) ≠
      oblPt O r1 r2 0 (cb (j + 1)) (dz (j + 1)) → oblPt O r1 r2 0 (cb l) (dz l) ≠
      oblPt O r1 r2 0 (cb j) (dz j) →
      s * ((cb j - cb (j + 1)) * (dz l - dz (j + 1)) - (dz j - dz (j + 1)) * (cb l - cb (j + 1))) < 0 := by
    intro l hl j hj h1 h2
    obtain ⟨a, b, z, he, -, -, -, -, -, hr2⟩ := hVc _ (hC2V l hl)
    obtain ⟨ea, eb, ez'⟩ := oblPt_inj hρ he
    subst eb ez'
    exact hr2 ea.symm j hj (he ▸ h1) (he ▸ h2)
  have ne1 : ∀ i j, i ≤ m → j ≤ m → i ≠ j →
      oblPt O r1 r2 (ca i) 0 (cz i) ≠ oblPt O r1 r2 (ca j) 0 (cz j) := by
    intro i j hi hj hij he
    have := (oblPt_inj hρ he).1
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact absurd this (mono ca m hca i j h hj).ne
    · exact absurd this (mono ca m hca j i h hi).ne'
  have ne2 : ∀ i j, i ≤ n → j ≤ n → i ≠ j →
      oblPt O r1 r2 0 (cb i) (dz i) ≠ oblPt O r1 r2 0 (cb j) (dz j) := by
    intro i j hi hj hij he
    have := (oblPt_inj hρ he).2.1
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact absurd this (mono cb n hcb i j h hj).ne
    · exact absurd this (mono cb n hcb j i h hi).ne'
  -- the sequence lemma's hypotheses for `s Z` (strict, so they survive the tilt)
  have hconcZ : ∀ l : ℕ, 1 ≤ l → l < m → min (s * Z ((l - 1 : ℕ) : ZMod (m + n + 2)))
      (s * Z ((l + 1 : ℕ) : ZMod (m + n + 2))) < s * Z (l : ZMod (m + n + 2)) := by
    intro l h1 h2
    rw [hZ1 _ (by omega), hZ1 _ (by omega), hZ1 _ (by omega)]
    have hc := coords1 (l + 1) (by omega) (l - 1) (by omega)
      (ne1 _ _ (by omega) (by omega) (by omega))
      (by rw [show l - 1 + 1 = l by omega]; exact ne1 _ _ (by omega) (by omega) (by omega))
    rw [show l - 1 + 1 = l by omega] at hc
    have d1 := mono ca m hca (l - 1) l (by omega) (by omega)
    have d2 := mono ca m hca l (l + 1) (by omega) (by omega)
    by_contra hcon
    push Not at hcon
    rw [le_min_iff] at hcon
    linarith only [hc, mul_nonneg (sub_nonneg.mpr d1.le) (sub_nonneg.mpr (hcon.2)),
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hcon.1) (sub_nonpos.mpr d2.le)]
  have hconvZ : ∀ l : ℕ, m + 2 ≤ l → l ≤ m + (n + 1) → s * Z (l : ZMod (m + n + 2)) <
      max (s * Z ((l - 1 : ℕ) : ZMod (m + n + 2))) (s * Z ((l + 1 : ℕ) : ZMod (m + n + 2))) := by
    intro l h1 h2
    rcases Nat.lt_or_ge l (m + n + 1) with hl | hl
    · set j := m + n + 1 - l with hj
      have hj1 : 1 ≤ j := by omega
      have hjn : j < n := by omega
      rw [hZ2 l (by omega) (by omega), hZ2 (l - 1) (by omega) (by omega),
        hZ2 (l + 1) (by omega) (by omega), show m + n + 1 - (l - 1) = j + 1 by omega,
        show m + n + 1 - (l + 1) = j - 1 by omega]
      have hc := coords2 (j - 1) (by omega) j hjn
        (ne2 _ _ (by omega) (by omega) (by omega)) (ne2 _ _ (by omega) (by omega) (by omega))
      have e1 := mono cb n hcb j (j + 1) (by omega) (by omega)
      have e2 := mono cb n hcb (j - 1) j (by omega) (by omega)
      by_contra hcon
      push Not at hcon
      rw [max_le_iff] at hcon
      linarith only [hc, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr e1.le) (sub_nonpos.mpr hcon.2),
        mul_nonneg (sub_nonneg.mpr hcon.1) (sub_nonneg.mpr e2.le)]
    · have hl' : l = m + n + 1 := by omega
      subst hl'
      have e : ((m + n + 1 + 1 : ℕ) : ZMod (m + n + 2)) = ((m + n + 2 : ℕ) : ZMod (m + n + 2)) := rfl
      rw [hZ2 (m + n + 1) (by omega) le_rfl, show m + n + 1 - (m + n + 1) = 0 by omega, e, hZk]
      exact lt_max_of_lt_right hap
  have hw : ∀ v : ℕ, ((m + n + 2 + v : ℕ) : ZMod (m + n + 2)) = (v : ZMod (m + n + 2)) := by
    intro v; rw [Nat.cast_add, ZMod.natCast_self, zero_add]
  have hez : (ez : ℝ³) ≠ 0 := by
    intro h; have := congrArg (fun x : ℝ³ => x 2) h; simp [ez] at this
  have hrun : ∃ L c : ℕ, L < m + n + 2 ∧ RunSeq (m + n + 2) L c s Z := by
    rcases hmode with hAB | hinc | hFB
    · refine ⟨m, 0, by omega, fun l hl => ?_, fun l hl => ?_⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hl
        simp only [zero_add]
        rcases Nat.lt_or_ge l (m + 2) with h3 | h3
        · left
          obtain rfl : l = m + 1 := by omega
          rw [hZ2 (m + 1) (by omega) (by omega), show m + 1 - 1 = m by omega, hZ1 m le_rfl,
            show m + n + 1 - (m + 1) = n by omega]
          exact hAB
        · exact lt_max_iff.mp (hconvZ l h3 (by omega))
      · obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hl
        simp only [zero_add]
        exact min_lt_iff.mp (hconcZ l (by omega) h2)
    · refine ⟨1, m, by omega, fun l hl => ?_, fun l hl => ?_⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hl
        rcases Nat.lt_or_ge (m + l) (m + n + 2) with h3 | h3
        · exact lt_max_iff.mp (hconvZ (m + l) (by omega) (by omega))
        · right
          rw [show m + l = m + n + 2 + (m + l - (m + n + 2)) by omega,
            show m + n + 2 + (m + l - (m + n + 2)) + 1 = m + n + 2 + (m + l - (m + n + 2) + 1) by omega,
            hw, hw, hZ1 _ (by omega), hZ1 _ (by omega)]
          exact hinc _ (by omega)
      · obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hl; omega
    · refine ⟨m, 0, by omega, fun l hl => ?_, fun l hl => ?_⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hl
        simp only [zero_add]
        right
        rw [hZ2 l (by omega) (by omega)]
        rcases Nat.lt_or_ge l (m + n + 1) with h | h
        · rw [hZ2 (l + 1) (by omega) (by omega)]
          have := hFB (m + n - l) (by omega)
          rw [show m + n + 1 - (l + 1) = m + n - l by omega, show m + n + 1 - l = m + n - l + 1 by omega]
          exact this
        · obtain rfl : l = m + n + 1 := by omega
          have e : ((m + n + 1 + 1 : ℕ) : ZMod (m + n + 2)) = ((m + n + 2 : ℕ) : ZMod (m + n + 2)) := rfl
          rw [e, hZk, show m + n + 1 - (m + n + 1) = 0 by omega]
          exact hap
      · obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hl
        simp only [zero_add]
        exact min_lt_iff.mp (hconcZ l (by omega) h2)
  obtain ⟨L, c, -, hR⟩ := hrun
  exact hasInwardMotion_of_tilted_localMax V ez v hez (k := m + n + 2) (by omega) x hxV hcyc hrest s hs
    (RunSeq (m + n + 2) L c s) (isOpen_runSeq _ _ _ s) (fun z k hk hz => runSeq_smul hk hz)
    (by rw [show (fun i => ⟪x i, ez⟫) = Z from funext hdepth]; exact hR)
    (fun z hz => runSeq_localMax hz)

set_option maxHeartbeats 4000000 in
/-- **Lemma T over an edge, general mixed tilt.** -/
theorem hasInwardMotion_triShadow2_tilt (O r1 r2 : ℝ²) (hρ : 0 < cross2 r1 r2) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (s : ℝ) (hs : s = 1 ∨ s = -1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ca cz cb dz : ℕ → ℝ)
    (hca0 : ca 0 = 0) (hcb0 : cb 0 = 0) (hap : s * dz 0 < s * cz 0)
    (hca : ∀ l, l < m → ca l < ca (l + 1)) (hcb : ∀ l, l < n → cb l < cb (l + 1))
    (V : Finset ℝ³)
    (hC1V : ∀ l, l ≤ m → oblPt O r1 r2 (ca l) 0 (cz l) ∈ V)
    (hC2V : ∀ l, l ≤ n → oblPt O r1 r2 0 (cb l) (dz l) ∈ V)
    (hVc : ∀ y ∈ V, ∃ a b z, y = oblPt O r1 r2 a b z ∧ 0 ≤ a ∧ 0 ≤ b ∧
      (TiltOK (ca m) 0 (cz m) 0 (cb n) (dz n) a b z (-s * α) (s * β) ∨
        y = oblPt O r1 r2 (ca m) 0 (cz m) ∨ y = oblPt O r1 r2 0 (cb n) (dz n)) ∧
      (a = 0 → b = 0 → y = oblPt O r1 r2 (ca 0) 0 (cz 0) ∨ y = oblPt O r1 r2 0 (cb 0) (dz 0)) ∧
      (b = 0 → ∀ l, l < m → y ≠ oblPt O r1 r2 (ca l) 0 (cz l) →
        y ≠ oblPt O r1 r2 (ca (l + 1)) 0 (cz (l + 1)) →
        s * ((ca (l + 1) - ca l) * (z - cz l) - (cz (l + 1) - cz l) * (a - ca l)) < 0) ∧
      (a = 0 → ∀ l, l < n → y ≠ oblPt O r1 r2 0 (cb (l + 1)) (dz (l + 1)) →
        y ≠ oblPt O r1 r2 0 (cb l) (dz l) →
        s * ((cb l - cb (l + 1)) * (z - dz (l + 1)) - (dz l - dz (l + 1)) * (b - cb (l + 1))) < 0))
    (hAB : s * dz n < s * cz m) : HasInwardMotion V := by
  exact hasInwardMotion_triShadow2_gen_tilt O r1 r2 hρ hm hn s hs hα hβ ca cz cb dz hca0 hcb0 hap hca hcb V
    hC1V hC2V hVc (Or.inl hAB)

end Minimality

end
