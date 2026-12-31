module

public import MinimalityExtra.TransverseSection
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Perturbing a section plane with up to two prescribed depths (Task 41, §1)

Formalizes the exact affine-perturbation lemma from `7f/SYMMETRY.md` §1:

Suppose an affine depth function `f(x, y) = c₀ + g₁ * x + g₂ * y` over the
screen satisfies `lo i < f (p i) < hi i` for every corner `i` except at up to
two corners where it takes prescribed allowed values. If there are two
exceptions `e₁, e₂`, require `f (p e₁) ≠ f (p e₂)`.

1. `perturb_zero_exceptions`: Open-disk perturbation avoiding any finite set
   `D` of nonzero directions while preserving every strict slack `lo i < f (p i) < hi i`.
2. `perturb_one_exception`: Fix `f (p e)` exactly (`δ(x, y) = g₁*(x - x_e) + g₂*(y - y_e)`);
   the gradient `(g₁, g₂)` varies in an open disk, preserving all other strict
   slacks and avoiding every nonzero direction in `D`.
3. `perturb_two_exceptions`: Fix `f (p e₁)` and `f (p e₂)` exactly by adding
   a small multiple `t * n_⊥` of the normal to `p e₂ - p e₁`; the parameter
   `t` varies in an open interval, preserving both prescribed values (hence
   keeping them unequal!), preserving all other strict slacks, and avoiding
   every nonzero direction in `D` (since a direction parallel to `p e₂ - p e₁`
   already has nonzero slope by `f (p e₁) ≠ f (p e₂)`!).
-/

open Finset MinimalityExtra.TransverseSection

namespace MinimalityExtra.SectionTwoPrescribed

/-- Evaluate an affine function `(c₀, g₁, g₂)` at a 2D screen point `p`. -/
def evalAff (c₀ g₁ g₂ : ℝ) (p : ℝ × ℝ) : ℝ := c₀ + g₁ * p.1 + g₂ * p.2

/-- **One prescribed corner depth (`SYMMETRY.md` §1):**
Fix `f` at corner `e` and perturb the gradient `(g₁, g₂)` in a small disk so
every other corner stays strictly inside `(lo i, hi i)` and the new gradient
avoids every nonzero direction in `D`. -/
theorem perturb_one_exception {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ × ℝ) (lo hi : ι → ℝ) (e : ι)
    (c₀ g₁ g₂ : ℝ)
    (hstrict : ∀ i : ι, i ≠ e →
      lo i < evalAff c₀ g₁ g₂ (p i) ∧ evalAff c₀ g₁ g₂ (p i) < hi i)
    (D : Finset (ℝ × ℝ)) (hD : ∀ d ∈ D, d ≠ 0) :
    ∃ g₁' g₂' : ℝ,
      let c₀' := evalAff c₀ g₁ g₂ (p e) - g₁' * (p e).1 - g₂' * (p e).2
      evalAff c₀' g₁' g₂' (p e) = evalAff c₀ g₁ g₂ (p e) ∧
      (∀ i : ι, i ≠ e →
        lo i < evalAff c₀' g₁' g₂' (p i) ∧ evalAff c₀' g₁' g₂' (p i) < hi i) ∧
      (∀ d ∈ D, dot2 (g₁', g₂') d ≠ 0) := by
  classical
  -- Build strict slack constants at every non-exceptional corner.
  let slack : ι → ℝ := fun i =>
    if i = e then 1
    else min (evalAff c₀ g₁ g₂ (p i) - lo i) (hi i - evalAff c₀ g₁ g₂ (p i))
  have hslack : ∀ i : ι, 0 < slack i := fun i => by
    dsimp [slack]
    by_cases h : i = e
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact lt_min (by linarith [(hstrict i h).1]) (by linarith [(hstrict i h).2])
  -- Choose a small slope perturbation `dg` such that `|dg · (p i - p e)| < slack i`
  -- and `(g₁ + dg.1, g₂ + dg.2) · d ≠ 0` for every `d ∈ D`.
  let R : ι → ℝ := fun i => |(p i).1 - (p e).1| + |(p i).2 - (p e).2| + 1
  have hrad : ∃ ε : ℝ, 0 < ε ∧ ∀ i : ι, ε * R i < slack i := by
    by_cases hne : Nonempty ι
    · let r : ι → ℝ := fun i => slack i / R i
      have hr_pos : ∀ i, 0 < r i := fun i => div_pos (hslack i) (by positivity)
      let s := Finset.univ.image r
      have hs_ne : s.Nonempty := Finset.univ_nonempty.image r
      let m := s.min' hs_ne
      have hm_pos : 0 < m := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs_ne)
        dsimp [m]; rw [← hi]; exact hr_pos i
      refine ⟨m / 2, by linarith, fun i => ?_⟩
      have hRi : 0 < R i := by positivity
      have hle : m ≤ r i := Finset.min'_le s (r i) (Finset.mem_image_of_mem r (Finset.mem_univ i))
      have hlt : m / 2 < r i := by linarith
      exact (lt_div_iff₀ hRi).mp hlt
    · exact ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩
  obtain ⟨ε, hε, hbound⟩ := hrad
  -- Pick slope ratio `t' ∈ (0, 1)` so `d.1 + t' * d.2 ≠ 0` for every nonzero `d ∈ D`.
  let badT : Finset ℝ := D.image (fun d => -d.1 / d.2)
  let candT : Finset ℝ := (Finset.range (badT.card + 1)).image
    (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / ((badT.card + 2 : ℕ) : ℝ))
  have hinjT : Function.Injective
      (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / ((badT.card + 2 : ℕ) : ℝ)) := by
    intro a b hab
    have hd : (0 : ℝ) < ((badT.card + 2 : ℕ) : ℝ) := by positivity
    have h1 := (div_left_inj₀ hd.ne').mp hab
    have hnat : a + 1 = b + 1 := by exact_mod_cast h1
    omega
  have hcardT : badT.card < candT.card := by
    rw [Finset.card_image_of_injective _ hinjT, Finset.card_range]; omega
  obtain ⟨t', ht'_cand, ht'_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardT
  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp ht'_cand
  have hk'_lt : k' < badT.card + 1 := Finset.mem_range.mp hk'
  have hdT_pos : (0 : ℝ) < ((badT.card + 2 : ℕ) : ℝ) := by positivity
  set t' := ((k' + 1 : ℕ) : ℝ) / ((badT.card + 2 : ℕ) : ℝ)
  have ht'0 : 0 < t' := div_pos (by positivity) hdT_pos
  have ht'1 : t' < 1 := (div_lt_one hdT_pos).mpr (by exact_mod_cast (by omega : k' + 1 < badT.card + 2))
  let badS' : Finset ℝ := D.image (fun d => -dot2 (g₁, g₂) d / (d.1 + t' * d.2))
  let candS : Finset ℝ := (Finset.range (badS'.card + 1)).image
    (fun m : ℕ => ε * (((m + 1 : ℕ) : ℝ) / ((badS'.card + 2 : ℕ) : ℝ)))
  have hinjS : Function.Injective
      (fun m : ℕ => ε * (((m + 1 : ℕ) : ℝ) / ((badS'.card + 2 : ℕ) : ℝ))) := by
    intro a b hab
    have h1 := mul_left_cancel₀ hε.ne' hab
    have hd : (0 : ℝ) < ((badS'.card + 2 : ℕ) : ℝ) := by positivity
    have h2 := (div_left_inj₀ hd.ne').mp h1
    have hnat : a + 1 = b + 1 := by exact_mod_cast h2
    omega
  have hcardS : badS'.card < candS.card := by
    rw [Finset.card_image_of_injective _ hinjS, Finset.card_range]; omega
  obtain ⟨s, hs_cand, hs_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardS
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs_cand
  have hm_lt : m < badS'.card + 1 := Finset.mem_range.mp hm
  have hdS_pos : (0 : ℝ) < ((badS'.card + 2 : ℕ) : ℝ) := by positivity
  set s := ε * (((m + 1 : ℕ) : ℝ) / ((badS'.card + 2 : ℕ) : ℝ))
  have hs0 : 0 < s := mul_pos hε (div_pos (by positivity) hdS_pos)
  have hs_lt : s < ε := by
    have : (((m + 1 : ℕ) : ℝ) / ((badS'.card + 2 : ℕ) : ℝ)) < 1 :=
      (div_lt_one hdS_pos).mpr (by exact_mod_cast (by omega : m + 1 < badS'.card + 2))
    nlinarith
  refine ⟨g₁ + s, g₂ + s * t', ?_, ?_, ?_⟩
  · simp [evalAff]; ring
  · intro i h_ne
    have hdiff : evalAff (evalAff c₀ g₁ g₂ (p e) - (g₁ + s) * (p e).1 - (g₂ + s * t') * (p e).2)
        (g₁ + s) (g₂ + s * t') (p i) - evalAff c₀ g₁ g₂ (p i) =
        s * ((p i).1 - (p e).1) + (s * t') * ((p i).2 - (p e).2) := by
      simp [evalAff]; ring
    have h1 : |s * ((p i).1 - (p e).1)| ≤ ε * |(p i).1 - (p e).1| := by
      rw [abs_mul, abs_of_pos hs0]; exact mul_le_mul_of_nonneg_right hs_lt.le (abs_nonneg _)
    have h2 : |(s * t') * ((p i).2 - (p e).2)| ≤ ε * |(p i).2 - (p e).2| := by
      rw [abs_mul, abs_of_pos (mul_pos hs0 ht'0)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
    have hbd : ε * (|(p i).1 - (p e).1| + |(p i).2 - (p e).2| + 1) < slack i := hbound i
    have hsl : slack i = min (evalAff c₀ g₁ g₂ (p i) - lo i) (hi i - evalAff c₀ g₁ g₂ (p i)) := by
      dsimp only [slack]
      exact ite_eq_right_iff.mpr fun heq => (h_ne heq).elim
    have hsl1 : slack i ≤ evalAff c₀ g₁ g₂ (p i) - lo i := hsl ▸ min_le_left _ _
    have hsl2 : slack i ≤ hi i - evalAff c₀ g₁ g₂ (p i) := hsl ▸ min_le_right _ _
    have ha1 := le_abs_self (s * ((p i).1 - (p e).1))
    have ha1' := neg_abs_le (s * ((p i).1 - (p e).1))
    have ha2 := le_abs_self ((s * t') * ((p i).2 - (p e).2))
    have ha2' := neg_abs_le ((s * t') * ((p i).2 - (p e).2))
    constructor <;> linarith [abs_nonneg ((p i).1 - (p e).1), abs_nonneg ((p i).2 - (p e).2)]
  · intro d hd hzero
    have hdir_ne : d.1 + t' * d.2 ≠ 0 := by
      intro h0
      by_cases hd2 : d.2 = 0
      · have hd1 : d.1 = 0 := by rw [hd2, mul_zero, add_zero] at h0; exact h0
        exact hD d hd (Prod.ext hd1 hd2)
      · have ht_eq : t' = -d.1 / d.2 := by field_simp [hd2]; linarith
        exact ht'_not (ht_eq ▸ Finset.mem_image_of_mem _ hd)
    have hlin : dot2 (g₁, g₂) d + s * (d.1 + t' * d.2) = 0 := by
      simp [dot2] at hzero ⊢; linarith
    have hs_eq : s = -dot2 (g₁, g₂) d / (d.1 + t' * d.2) := by
      field_simp [hdir_ne]; linarith
    exact hs_not (hs_eq ▸ Finset.mem_image_of_mem _ hd)

/-- **Two prescribed corner depths (`SYMMETRY.md` §1):**
Fix `f` at two distinct corners `e₁, e₂` with `f (p e₁) ≠ f (p e₂)`, and
perturb along the perpendicular direction `n_⊥ = (-(p e₂ - p e₁).2, (p e₂ - p e₁).1)`:
`f_t(x) = f(x) + t * dot2 n_⊥ (x - p e₁)`.
Then `f_t` fixes both `p e₁` and `p e₂` exactly (so they stay unequal!),
preserves every other strict slack `(lo i, hi i)`, and its gradient avoids
every nonzero direction in `D`. -/
theorem perturb_two_exceptions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ × ℝ) (lo hi : ι → ℝ) (e₁ e₂ : ι)
    (c₀ g₁ g₂ : ℝ)
    (hneq : evalAff c₀ g₁ g₂ (p e₁) ≠ evalAff c₀ g₁ g₂ (p e₂))
    (hstrict : ∀ i : ι, i ≠ e₁ → i ≠ e₂ →
      lo i < evalAff c₀ g₁ g₂ (p i) ∧ evalAff c₀ g₁ g₂ (p i) < hi i)
    (D : Finset (ℝ × ℝ)) (hD : ∀ d ∈ D, d ≠ 0) :
    let v : ℝ × ℝ := ((p e₂).1 - (p e₁).1, (p e₂).2 - (p e₁).2)
    let np : ℝ × ℝ := (-v.2, v.1)
    ∃ t : ℝ,
      let g₁' := g₁ + t * np.1
      let g₂' := g₂ + t * np.2
      let c₀' := evalAff c₀ g₁ g₂ (p e₁) - g₁' * (p e₁).1 - g₂' * (p e₁).2
      evalAff c₀' g₁' g₂' (p e₁) = evalAff c₀ g₁ g₂ (p e₁) ∧
      evalAff c₀' g₁' g₂' (p e₂) = evalAff c₀ g₁ g₂ (p e₂) ∧
      (∀ i : ι, i ≠ e₁ → i ≠ e₂ →
        lo i < evalAff c₀' g₁' g₂' (p i) ∧ evalAff c₀' g₁' g₂' (p i) < hi i) ∧
      (∀ d ∈ D, dot2 (g₁', g₂') d ≠ 0) := by
  classical
  dsimp only
  set v : ℝ × ℝ := ((p e₂).1 - (p e₁).1, (p e₂).2 - (p e₁).2)
  set np : ℝ × ℝ := (-v.2, v.1)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : (p e₂).1 = (p e₁).1 := by
      have := congrArg Prod.fst h0; simp [v] at this; linarith
    have h2 : (p e₂).2 = (p e₁).2 := by
      have := congrArg Prod.snd h0; simp [v] at this; linarith
    exact hneq (by simp [evalAff, h1, h2])
  have hg_v_ne : dot2 (g₁, g₂) v ≠ 0 := by
    intro h0
    apply hneq
    simp [dot2, v] at h0
    simp [evalAff]; linarith
  let slack : ι → ℝ := fun i =>
    if i = e₁ ∨ i = e₂ then 1
    else min (evalAff c₀ g₁ g₂ (p i) - lo i) (hi i - evalAff c₀ g₁ g₂ (p i))
  have hslack : ∀ i : ι, 0 < slack i := fun i => by
    dsimp [slack]
    by_cases h : i = e₁ ∨ i = e₂
    · simp [h]
    · push Not at h
      simp only [h.1, h.2, or_self, ↓reduceIte]
      exact lt_min (by linarith [(hstrict i h.1 h.2).1]) (by linarith [(hstrict i h.1 h.2).2])
  let coeff : ι → ℝ := fun i => |np.1 * ((p i).1 - (p e₁).1) + np.2 * ((p i).2 - (p e₁).2)| + 1
  have hrad : ∃ ε : ℝ, 0 < ε ∧ ∀ i : ι, ε * coeff i < slack i := by
    by_cases hne : Nonempty ι
    · let r : ι → ℝ := fun i => slack i / coeff i
      have hr_pos : ∀ i, 0 < r i := fun i => div_pos (hslack i) (by positivity)
      let s := Finset.univ.image r
      have hs_ne : s.Nonempty := Finset.univ_nonempty.image r
      let m := s.min' hs_ne
      have hm_pos : 0 < m := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs_ne)
        dsimp [m]; rw [← hi]; exact hr_pos i
      refine ⟨m / 2, by linarith, fun i => ?_⟩
      have hci : 0 < coeff i := by positivity
      have hle : m ≤ r i := Finset.min'_le s (r i) (Finset.mem_image_of_mem r (Finset.mem_univ i))
      have hlt : m / 2 < r i := by linarith
      exact (lt_div_iff₀ hci).mp hlt
    · exact ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩
  obtain ⟨ε, hε, hbound⟩ := hrad
  let bad : Finset ℝ := D.image (fun d => -dot2 (g₁, g₂) d / dot2 np d)
  let cand : Finset ℝ := (Finset.range (bad.card + 1)).image
    (fun k : ℕ => ε * (((k + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ)))
  have hinj : Function.Injective
      (fun k : ℕ => ε * (((k + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ))) := by
    intro a b hab
    have h1 := mul_left_cancel₀ hε.ne' hab
    have hd : (0 : ℝ) < ((bad.card + 2 : ℕ) : ℝ) := by positivity
    have h2 := (div_left_inj₀ hd.ne').mp h1
    have hnat : a + 1 = b + 1 := by exact_mod_cast h2
    omega
  have hcard : bad.card < cand.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]; omega
  obtain ⟨t, ht_cand, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht_cand
  have hk_lt : k < bad.card + 1 := Finset.mem_range.mp hk
  have hd_pos : (0 : ℝ) < ((bad.card + 2 : ℕ) : ℝ) := by positivity
  set t := ε * (((k + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ))
  have ht0 : 0 < t := mul_pos hε (div_pos (by positivity) hd_pos)
  have ht_lt : t < ε := by
    have : (((k + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ)) < 1 :=
      (div_lt_one hd_pos).mpr (by exact_mod_cast (by omega : k + 1 < bad.card + 2))
    nlinarith
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · simp [evalAff]; ring
  · simp [evalAff]; ring
  · intro i hi1 hi2
    have hdiff : evalAff (evalAff c₀ g₁ g₂ (p e₁) - (g₁ + t * np.1) * (p e₁).1 - (g₂ + t * np.2) * (p e₁).2)
        (g₁ + t * np.1) (g₂ + t * np.2) (p i) - evalAff c₀ g₁ g₂ (p i) =
        t * (np.1 * ((p i).1 - (p e₁).1) + np.2 * ((p i).2 - (p e₁).2)) := by
      simp [evalAff]; ring
    have hbd : ε * coeff i < slack i := hbound i
    have hpos_val : |t * (np.1 * ((p i).1 - (p e₁).1) + np.2 * ((p i).2 - (p e₁).2))| ≤ ε * coeff i := by
      rw [abs_mul, abs_of_pos ht0]
      exact mul_le_mul ht_lt.le (by dsimp [coeff]; linarith) (abs_nonneg _) hε.le
    have hsl : slack i = min (evalAff c₀ g₁ g₂ (p i) - lo i) (hi i - evalAff c₀ g₁ g₂ (p i)) := by
      simp [slack, hi1, hi2]
    have hsl1 : slack i ≤ evalAff c₀ g₁ g₂ (p i) - lo i := hsl ▸ min_le_left _ _
    have hsl2 : slack i ≤ hi i - evalAff c₀ g₁ g₂ (p i) := hsl ▸ min_le_right _ _
    have ha1 := le_abs_self (t * (np.1 * ((p i).1 - (p e₁).1) + np.2 * ((p i).2 - (p e₁).2)))
    have ha2 := neg_abs_le (t * (np.1 * ((p i).1 - (p e₁).1) + np.2 * ((p i).2 - (p e₁).2)))
    constructor <;> linarith
  · intro d hd hzero
    by_cases hnp_zero : dot2 np d = 0
    · -- `d` is parallel to `v`, so `dot2 (g₁, g₂) d ≠ 0`!
      have hdet : v.1 * d.2 - v.2 * d.1 = 0 := by
        simp [dot2, np] at hnp_zero; linarith
      have hg_d_zero : dot2 (g₁, g₂) d = 0 := by
        simp [dot2] at hzero hnp_zero ⊢
        have ht_term : t * (np.1 * d.1 + np.2 * d.2) = 0 := by rw [hnp_zero, mul_zero]
        linarith
      have hpar : ∃ μ : ℝ, d = μ • v := by
        by_cases hv1 : v.1 = 0
        · have hv2 : v.2 ≠ 0 := fun h2 => hv_ne (Prod.ext hv1 h2)
          have hd1 : d.1 = 0 := by
            rw [hv1, zero_mul, zero_sub, neg_eq_zero] at hdet
            exact (mul_eq_zero.mp hdet).resolve_left hv2
          exact ⟨d.2 / v.2, Prod.ext (by simp [hv1, hd1]) (by simp; field_simp [hv2])⟩
        · exact ⟨d.1 / v.1, Prod.ext (by simp; field_simp [hv1])
            (by simp; field_simp [hv1]; linarith)⟩
      obtain ⟨μ, hμ⟩ := hpar
      have hμ_ne : μ ≠ 0 := by
        intro h0; subst h0; simp at hμ; exact hD d hd hμ
      have : μ * dot2 (g₁, g₂) v = 0 := by
        rw [hμ] at hg_d_zero
        have heq : dot2 (g₁, g₂) (μ • v) = μ * dot2 (g₁, g₂) v := by simp [dot2]; ring
        linarith
      exact hg_v_ne ((mul_eq_zero.mp this).resolve_left hμ_ne)
    · have ht_eq : t = -dot2 (g₁, g₂) d / dot2 np d := by
        have hlin : dot2 (g₁, g₂) d + t * dot2 np d = 0 := by
          simp [dot2] at hzero ⊢; linarith
        field_simp [hnp_zero]; linarith
      exact ht_not (ht_eq ▸ Finset.mem_image_of_mem _ hd)

end MinimalityExtra.SectionTwoPrescribed
