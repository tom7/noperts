module

public import Minimality.Unimodal

@[expose] public section

/-!
# The unimodal-silhouette criterion with ties: robustly unimodal rims

`hasHorizontalDoubleNormal_of_forces` asks for *distinct* cyclically unimodal
corner depths.  Here ties are allowed, as long as the depths are *robustly unimodal*: every
sufficiently small perturbation with distinct entries is unimodal.  For a cyclic sequence this
means:
* (R1) no two weak peaks: no positions `a, b, c, d` in cyclic order with `z a, z c` strictly
  above `z b, z d` (every superlevel set is a cyclic interval);
* (R2) no three equal entries;
* (R3) no level edge inside a monotone run.

`IsRobustUnimodal` states (R3) for any four positions in cyclic order (`z p < z a = z c < z q`
or the reverse), not only for adjacent `a, c`.  Under (R1) and (R2) the two forms are
equivalent (the entries between `a` and `c` would be a third equal entry), and this form is
closed under cyclic subsequences, which is what the force argument needs: the depths of the
forced corners form a cyclic subsequence of the rim.  For a triangle (R2) excludes the level
triangle, whose rim always has a horizontal double normal; this is the only place where
`IsRobustUnimodal` is stronger than the notion above.

* `IsCyclicUnimodal.isRobustUnimodal`: distinct unimodal depths are robustly unimodal;
  `isRobustUnimodal_three`: a triangle with not all depths equal;
  `isRobustUnimodal_of_single_tie`: a rim with exactly one tied
  pair that is robustly unimodal after breaking the tie either way;
  `isRobustUnimodal_of_tendsto`, `isRobustUnimodal_of_tendsto_single_tie`: limits (at the limit's
  own metric);
  `IsCcwPolygon.isRobustUnimodal_affine`: planar rims (a nonconstant affine depth on a
  strictly convex polygon).
* `CycBetween`, `IsRobustUnimodal.comp`: robust unimodality passes to cyclic subsequences;
  `IsCcwPolygon.cross2_fan_pos`, `IsCcwPolygon.cross2_pos_of_cycBetween`: corners of a
  strictly convex polygon in cyclic order are in counterclockwise order.
* (`deg_lemma_weak`, `forces_parallel_weak`: Steps 2–4 with weakly monotone runs, now in
  `CycSeq.lean`.)
* `hasHorizontalDoubleNormal_of_forces_robust` (polygon form): balanced corner
  forces on a strictly convex polygon with robustly unimodal depths give a horizontal double
  normal.
* `exists_firstOrderInward_of_robustUnimodal`, `isRupert_of_robustUnimodalView`: the explicit
  view forms, as for `hasHorizontalDoubleNormal_of_forces`.
-/

namespace Minimality

open scoped RealInnerProductSpace
open Finset

/-! ### Robust unimodality -/

/-- **Robust unimodality** of a cyclic sequence ((R1)–(R3)).  Positions
`B + a, B + b, B + c, B + d` with `a < b < c < d < k` are four distinct positions in cyclic
order. -/
structure IsRobustUnimodal {k : ℕ} (z : ZMod k → ℝ) : Prop where
  /-- (R1) no two weak peaks. -/
  noPeaks : ∀ (B : ZMod k) (a b c d : ℕ), a < b → b < c → c < d → d < k →
    ¬ (z (B + b) < z (B + a) ∧ z (B + b) < z (B + c) ∧ z (B + d) < z (B + a) ∧
      z (B + d) < z (B + c))
  /-- (R2) no three equal entries. -/
  noTriple : ∀ i j l : ZMod k, i ≠ j → j ≠ l → i ≠ l → z i = z j → z j = z l → False
  /-- (R3) no level pair strictly inside a monotone run. -/
  noLevelRun : ∀ (B : ZMod k) (a b c d : ℕ), a < b → b < c → c < d → d < k →
    z (B + b) = z (B + c) →
      ¬ (z (B + a) < z (B + b) ∧ z (B + c) < z (B + d)) ∧
      ¬ (z (B + b) < z (B + a) ∧ z (B + d) < z (B + c))

theorem zmod_add_natCast_wrap {k : ℕ} (B : ZMod k) {a b : ℕ} (_hab : a < b) (hbk : b ≤ k) :
    B + (b : ZMod k) + ((k - b + a : ℕ) : ZMod k) = B + a := by
  rw [Nat.cast_add, Nat.cast_sub hbk, ZMod.natCast_self]; ring

/-- (R1) in the other phase: no two weak peaks read from a valley. -/
theorem IsRobustUnimodal.noPeaks' {k : ℕ} {z : ZMod k → ℝ} (hz : IsRobustUnimodal z)
    (B : ZMod k) {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hdk : d < k) :
    ¬ (z (B + a) < z (B + b) ∧ z (B + c) < z (B + b) ∧ z (B + a) < z (B + d) ∧
      z (B + c) < z (B + d)) := by
  rintro ⟨h1, h2, h3, h4⟩
  have e1 := zmod_add_natCast_sub B hbc.le
  have e2 := zmod_add_natCast_sub B (hbc.trans hcd).le
  have e3 := zmod_add_natCast_wrap B hab (by omega : b ≤ k)
  refine hz.noPeaks (B + b) 0 (c - b) (d - b) (k - b + a) (by omega) (by omega) (by omega)
    (by omega) ?_
  rw [Nat.cast_zero, add_zero, e1, e2, e3]
  exact ⟨h2, by linarith, by linarith, h3⟩

/-! ### Cyclic order and cyclic subsequences -/

/-- `j` lies strictly between `i` and `l` going forward around `ZMod k` (`i, j, l` in cyclic
order, pairwise distinct). -/
def CycBetween {k : ℕ} (i j l : ZMod k) : Prop :=
  0 < (j - i).val ∧ (j - i).val < (l - i).val

private theorem zmod_val_add_natCast_sub {k : ℕ} [NeZero k] (B : ZMod k) {a b : ℕ} (hab : a ≤ b)
    (hbk : b < k) : (B + (b : ZMod k) - (B + a)).val = b - a := by
  rw [show B + (b : ZMod k) - (B + a) = ((b - a : ℕ) : ZMod k) by
    rw [Nat.cast_sub hab]; ring, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem cycBetween_of_lt {k : ℕ} [NeZero k] (B : ZMod k) {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hck : c < k) : CycBetween (B + (a : ZMod k)) (B + b) (B + c) := by
  unfold CycBetween
  rw [zmod_val_add_natCast_sub B hab.le (by omega), zmod_val_add_natCast_sub B (by omega) hck]
  omega

/-- **Fan triangles of a strictly convex polygon are positive**: corners `i, i + a, i + b`
(`0 < a < b < k`) are in counterclockwise order. -/
private theorem IsCcwPolygon.cross2_fan_pos {k : ℕ} [NeZero k] {p : ZMod k → ℝ²} (hp : IsCcwPolygon p)
    (i : ZMod k) {a b : ℕ} (ha : 0 < a) (hab : a < b) (hbk : b < k) :
    0 < cross2 (p (i + a) - p i) (p (i + b) - p i) := by
  have hk := hp.1
  set v : ℕ → ℝ² := fun m => p (i + m) - p i with hv
  have hne : ∀ m : ℕ, 0 < m → m < k → i + (m : ZMod k) ≠ i := fun m h1 h2 =>
    (ne_add_natCast h1 h2 i).symm
  -- consecutive fan triangles
  have hcons : ∀ m : ℕ, 1 ≤ m → m + 1 < k → 0 < cross2 (v m) (v (m + 1)) := by
    intro m h1 h2
    have := hp.2 (i + m) i (hne m (by omega) (by omega)).symm (by
      rw [add_assoc, ← Nat.cast_succ]; exact (hne (m + 1) (by omega) h2).symm)
    rw [add_assoc, ← Nat.cast_succ] at this
    have e : cross2 (v m) (v (m + 1)) =
        cross2 (p (i + ((m + 1 : ℕ) : ZMod k)) - p (i + m)) (p i - p (i + m)) := by
      simp only [hv, cross2, PiLp.sub_apply]; ring
    rw [e]; exact this
  -- every fan vector is strictly left of `d`
  have hlast : i + ((k - 1 : ℕ) : ZMod k) + 1 = i := by
    rw [add_assoc, show ((k - 1 : ℕ) : ZMod k) + 1 = ((k - 1 + 1 : ℕ) : ZMod k) by push_cast; ring,
      show k - 1 + 1 = k by omega, ZMod.natCast_self, add_zero]
  have hfirst : ∀ m : ℕ, 2 ≤ m → m < k → 0 < cross2 (v 1) (v m) := by
    intro m h1 h2
    have := hp.2 i (i + m) (hne m (by omega) h2) (by
      have := zmod_add_ne (k := k) h2 (show 1 < k by omega) (show m ≠ 1 by omega) i
      rwa [Nat.cast_one] at this)
    simpa [hv] using this
  have hlst : ∀ m : ℕ, 1 ≤ m → m < k - 1 → 0 < cross2 (v m) (v (k - 1)) := by
    intro m h1 h2
    have := hp.2 (i + ((k - 1 : ℕ) : ZMod k)) (i + m) (by
      intro h; have := add_left_cancel h
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : m < k),
        Nat.mod_eq_of_lt (by omega : k - 1 < k)] at this
      omega) (by rw [hlast]; exact hne m (by omega) (by omega))
    rw [hlast] at this
    have e : cross2 (v m) (v (k - 1)) =
        cross2 (p i - p (i + ((k - 1 : ℕ) : ZMod k)))
          (p (i + m) - p (i + ((k - 1 : ℕ) : ZMod k))) := by
      simp only [hv, cross2, PiLp.sub_apply]; ring
    rw [e]; exact this
  set d := v 1 - v (k - 1) with hd
  have hdpos : ∀ m : ℕ, 1 ≤ m → m ≤ k - 1 → 0 < cross2 d (v m) := by
    intro m h1 h2
    have e : cross2 d (v m) = cross2 (v 1) (v m) + cross2 (v m) (v (k - 1)) := by
      simp only [hd, cross2, PiLp.sub_apply]; ring
    rw [e]
    rcases eq_or_lt_of_le h1 with h | h
    · subst h
      have := hlst 1 le_rfl (by omega)
      rw [cross2_self]; linarith only [this]
    rcases eq_or_lt_of_le h2 with h' | h'
    · subst h'
      have := hfirst (k - 1) (by omega) (by omega)
      rw [cross2_self]; linarith only [this]
    linarith only [hfirst m (by omega) (by omega), hlst m (by omega) h']
  -- transitivity of the orientation inside the half-plane left of `d`
  have htrans : ∀ x y w : ℝ², 0 < cross2 d x → 0 < cross2 d y → 0 < cross2 d w →
      0 < cross2 x y → 0 < cross2 y w → 0 < cross2 x w := by
    intro x y w hx hy hw hxy hyw
    have id : cross2 x y * cross2 d w + cross2 y w * cross2 d x + cross2 w x * cross2 d y = 0 := by
      simp only [cross2]; ring
    have : cross2 w x * cross2 d y < 0 := by linarith only [id, mul_pos hxy hw, mul_pos hyw hx]
    have : cross2 w x < 0 := by
      by_contra hc; push Not at hc; linarith only [this, mul_nonneg hc hy.le]
    rw [cross2_comm]; linarith
  have key : ∀ n : ℕ, ∀ b, b = a + 1 + n → b < k → 0 < cross2 (v a) (v b) := by
    intro n
    induction n with
    | zero => intro b hb hbk; subst hb; exact hcons a ha (by omega)
    | succ n ih =>
      intro b hb hbk
      subst hb
      have h1 := ih (a + 1 + n) rfl (by omega)
      have h2 := hcons (a + 1 + n) (by omega) (by omega)
      exact htrans _ _ _ (hdpos a ha (by omega)) (hdpos _ (by omega) (by omega))
        (hdpos _ (by omega) (by omega)) h1 (by rwa [show a + 1 + (n + 1) = a + 1 + n + 1 by omega])
  exact key (b - a - 1) b (by omega) hbk

/-- Corners in cyclic order are in counterclockwise order. -/
theorem IsCcwPolygon.cross2_pos_of_cycBetween {k : ℕ} [NeZero k] {p : ZMod k → ℝ²}
    (hp : IsCcwPolygon p) {i j l : ZMod k} (h : CycBetween i j l) :
    0 < cross2 (p j - p i) (p l - p i) := by
  have := hp.cross2_fan_pos i h.1 h.2 (ZMod.val_lt _)
  simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using this

/-! ### The force argument with ties -/

/-- **The force argument with ties, polygon form.**  Forces in the normal cones of a
strictly convex counterclockwise polygon, not all zero, with zero sum, zero depth moment and zero
torque, at robustly unimodal depths, force a horizontal double normal. -/
theorem hasHorizontalDoubleNormal_of_forces_robust {k : ℕ} [NeZero k] (p : ZMod k → ℝ²)
    (z : ZMod k → ℝ) (hp : IsCcwPolygon p) (hz : IsRobustUnimodal z) (f : ZMod k → ℝ²)
    (hf : ∀ i, f i ∈ normalConeAt (convexHull ℝ (Set.range p)) (p i)) (hne : ∃ i, f i ≠ 0)
    (h1 : ∑ i, f i = 0) (h2 : ∑ i, z i • f i = 0) (h3 : ∑ i, cross2 (p i) (f i) = 0) :
    HasHorizontalDoubleNormal p z := by
  classical
  have hk := hp.1
  set Sup := univ.filter (fun i => f i ≠ 0) with hSup
  have hSupne : Sup.Nonempty := by
    obtain ⟨i, hi⟩ := hne; exact ⟨i, by simp [hSup, hi]⟩
  obtain ⟨B, hBS, hBmin⟩ := Sup.exists_min_image z hSupne
  obtain ⟨T₀, hTS, hTmax⟩ := Sup.exists_max_image z hSupne
  have hfB : f B ≠ 0 := (mem_filter.mp hBS).2
  have hfT : f T₀ ≠ 0 := (mem_filter.mp hTS).2
  have hpar : ∀ i, cross2 (f B) (f i) = 0 := by
    rcases eq_or_lt_of_le (hBmin T₀ hTS) with heq | hlt
    · -- all forced depths are equal: at most two forced corners, opposite forces
      have hall : ∀ i, f i ≠ 0 → z i = z B := fun i hi => by
        have e1 := hBmin i (by simp [hSup, hi])
        have e2 := hTmax i (by simp [hSup, hi])
        linarith
      by_contra hcon
      push Not at hcon
      obtain ⟨i, hi⟩ := hcon
      have hfi : f i ≠ 0 := fun h => hi (by simp [h, cross2])
      have hiB : i ≠ B := fun h => hi (by rw [h]; exact cross2_self _)
      obtain ⟨l, hlB, hli, hfl⟩ : ∃ l, l ≠ B ∧ l ≠ i ∧ f l ≠ 0 := by
        by_contra hno
        push Not at hno
        have hs : ∑ l, f l = f B + f i := by
          rw [← add_sum_erase _ _ (mem_univ B),
            ← add_sum_erase _ _ (mem_erase.mpr ⟨hiB, mem_univ i⟩),
            sum_eq_zero fun l hl => hno l (mem_erase.mp (mem_erase.mp hl).2).1
              (mem_erase.mp hl).1, add_zero]
        have : f i = -f B := by rw [h1] at hs; rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs.symm
        apply hi; rw [this, cross2_neg_right, cross2_self, neg_zero]
      exact hz.noTriple B i l hiB.symm (Ne.symm hli) (Ne.symm hlB) (hall i hfi).symm
        ((hall i hfi).trans (hall l hfl).symm)
    have hBT : B ≠ T₀ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    set T := (T₀ - B).val with hTdef
    have hT0 : 0 < T := by
      rw [hTdef]; exact (ZMod.val_pos).mpr (sub_ne_zero.mpr hBT.symm)
    have hTk : T < k := ZMod.val_lt _
    have hBT' : B + (T : ZMod k) = T₀ := by rw [hTdef, ZMod.natCast_zmod_val]; ring
    set g : ℕ → ℝ² := fun n => f (B + n) with hg
    set ζ : ℕ → ℝ := fun n => z (B + n) with hζ
    have hg0 : g 0 = f B := by simp [hg]
    have hgT : g T = f T₀ := by simp only [hg, hBT']
    have hζ0 : ζ 0 = z B := by simp [hζ]
    have hζT : ζ T = z T₀ := by simp only [hζ, hBT']
    have hζmin : ∀ a, g a ≠ 0 → ζ 0 ≤ ζ a := fun a ha => by
      rw [hζ0]; exact hBmin _ (by simpa [hSup] using ha)
    have hζmax : ∀ a, g a ≠ 0 → ζ a ≤ ζ T := fun a ha => by
      rw [hζT]; exact hTmax _ (by simpa [hSup] using ha)
    have hζ0T : ζ 0 < ζ T := by rw [hζ0, hζT]; exact hlt
    have hmod : ∀ n : ℕ, ζ (n % k) = ζ n := fun n => by simp only [hζ, ZMod.natCast_mod]
    have hgmod : ∀ n : ℕ, g (n % k) = g n := fun n => by simp only [hg, ZMod.natCast_mod]
    have hcore := forces_parallel_weak g ζ k T hT0 hTk (by rw [hg0]; exact hfB)
      (by rw [hgT]; exact hfT)
      (by rw [← sum_zmod_eq_sum_range f B]; exact h1)
      (by rw [← sum_zmod_eq_sum_range (fun i => z i • f i) B]; exact h2)
      (by
        intro a b hab hbT ha hb
        by_contra hc; push Not at hc
        have ha0 : 0 < a := by
          by_contra h0; have : a = 0 := by omega
          subst this; linarith [hζmin b hb]
        have hbT' : b < T := by
          by_contra h0; have : b = T := by omega
          subst this; linarith [hζmax a ha]
        exact hz.noPeaks' B ha0 hab hbT' hTk ⟨by linarith [hζmin b hb], hc, hζ0T,
          by linarith [hζmax a ha]⟩)
      (by
        intro a b hTa hab hbk ha hb
        by_contra hc; push Not at hc
        have haT : T < a := by
          by_contra h0; have : a = T := by omega
          subst this; linarith [hζmax b hb]
        exact hz.noPeaks' B hT0 haT hab hbk ⟨hζ0T, by linarith [hζmax b hb],
          by linarith [hζmin a ha], hc⟩)
      (fun a _ _ ha => hζmin a ha) hζ0T
      (by
        intro a b c hab hbc hck _ _ _ e1 e2
        exact hz.noTriple (B + a) (B + b) (B + c) (zmod_add_ne (by omega) (by omega) hab.ne B)
          (zmod_add_ne (by omega) (by omega) hbc.ne B)
          (zmod_add_ne (by omega) (by omega) (hab.trans hbc).ne B) e1 e2)
      (by
        intro a b c d hab hbc hcd hdk _ _ _ _ e
        rw [hmod]
        rcases lt_or_eq_of_le hdk with hdk | hdk'
        · exact hz.noLevelRun B a b c d hab hbc hcd hdk e
        rcases Nat.eq_zero_or_pos a with rfl | ha0
        · have hk0 : ζ d = ζ 0 := by rw [← hmod d, hdk', Nat.mod_self]
          rw [hk0]
          exact ⟨fun h => by linarith [h.1, h.2], fun h => by linarith only [e, h.1, h.2]⟩
        -- rotate so that the wrap-around position comes last
        have key := hz.noLevelRun (B + a) 0 (b - a) (c - a) (d - a) (by omega) (by omega)
          (by omega) (by omega)
        simp only [Nat.cast_zero, add_zero, zmod_add_natCast_sub B hab.le,
          zmod_add_natCast_sub B (hab.trans hbc).le,
          zmod_add_natCast_sub B (show a ≤ d by omega)] at key
        have key := key e
        exact ⟨fun h => key.1 ⟨h.1, h.2⟩, fun h => key.2 ⟨h.1, h.2⟩⟩)
      (fun D => hp.forces_SS hf B D)
      (by
        obtain ⟨j, hj, h1', h2'⟩ := hp.forces_oriented hf B
        exact ⟨j, hj, fun s a b => by rw [hg0]; exact h1' s a b,
          fun s a b => by rw [hg0]; exact h2' s a b⟩)
      (by
        obtain ⟨j, hj, h1', h2'⟩ := hp.forces_oriented hf T₀
        have hidx : ∀ s : ℕ, B + (((T + s) % k : ℕ) : ZMod k) = T₀ + (s : ZMod k) := fun s => by
          rw [ZMod.natCast_mod, Nat.cast_add, ← add_assoc, hBT']
        exact ⟨j, hj, fun s a b => by simp only [hg, hidx, hBT']; exact h1' s a b,
          fun s a b => by simp only [hg, hidx, hBT']; exact h2' s a b⟩)
    intro i
    have := hcore (i - B).val (ZMod.val_lt _)
    rwa [hg0, show g (i - B).val = f i by simp only [hg, ZMod.natCast_zmod_val]; ring_nf] at this
  have he2 : 0 < ‖f B‖ ^ 2 := by have := norm_pos_iff.mpr hfB; positivity
  refine hp.hdn_of_parallel z hf hfB (fun i => ⟪f B, f i⟫ / ‖f B‖ ^ 2) (fun i => ?_) (B := B)
    ?_ h1 h2 h3
  · have := norm_sq_smul_of_cross2 (v := f i) (e := f B) (by rw [cross2_comm, hpar i, neg_zero])
    apply smul_right_injective ℝ² he2.ne'
    simp only
    rw [this, smul_smul, mul_div_cancel₀ _ he2.ne']
  · simp only [real_inner_self_eq_norm_sq, div_self he2.ne']; exact one_pos

/-- **Robustly unimodal depths at an explicit standard view.**  The silhouette is the cycle `x`, every
other point of `V` projects into the interior of the shadow, the corner depths are robustly
unimodal (ties allowed), and there is no horizontal double normal.  Then some first-order motion
is strictly inward. -/
theorem exists_firstOrderInward_of_robustUnimodal (V : Finset ℝ³) {k : ℕ} [NeZero k]
    (x : ZMod k → ℝ³) (hxV : ∀ i, x i ∈ V) (hp : IsCcwPolygon (fun i => proj_xy (x i)))
    (hin : ∀ v ∈ V, (∀ i, v ≠ x i) →
      proj_xy v ∈ interior (convexHull ℝ (Set.range fun i => proj_xy (x i))))
    (hz : IsRobustUnimodal (fun i => x i 2))
    (hnd : ¬ HasHorizontalDoubleNormal (fun i => proj_xy (x i)) (fun i => x i 2)) :
    ∃ ω τ : ℝ³, FirstOrderInward V ω τ := by
  classical
  by_contra hno
  push Not at hno
  set p : ZMod k → ℝ² := fun i => proj_xy (x i) with hpdef
  set Q := convexHull ℝ (Set.range p) with hQdef
  have hSQ : proj_xy '' convexHull ℝ (V : Set ℝ³) = Q := by
    rw [show (proj_xy : ℝ³ → ℝ²) = projL from rfl, LinearMap.image_convexHull]
    apply le_antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨v, hv, rfl⟩
      by_cases hc : ∃ i, v = x i
      · obtain ⟨i, rfl⟩ := hc; exact subset_convexHull ℝ _ ⟨i, rfl⟩
      · push Not at hc; exact interior_subset (hin v hv hc)
    · apply convexHull_mono
      rintro _ ⟨i, rfl⟩; exact ⟨x i, hxV i, rfl⟩
  obtain ⟨f, hfN, ⟨v₀, hv₀, hf₀⟩, hE1, hE2, hE3⟩ :=
    exists_forces_of_not_firstOrderInward V (by rw [hSQ]; exact hp.interior_nonempty) hno
  rw [hSQ] at hfN
  have hzero : ∀ v ∈ V, (∀ i, v ≠ x i) → f v = 0 := fun v hv hc =>
    normalConeAt_eq_zero_of_mem_interior (hin v hv hc) (hfN v hv)
  have hxinj : Function.Injective x := fun i j h => hp.injective (by rw [hpdef]; dsimp only; rw [h])
  have himg : univ.image x ⊆ V := fun v hv => by
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv; exact hxV i
  have hred : ∀ {M : Type} [AddCommMonoid M] (G : ℝ³ → M), (∀ v, f v = 0 → G v = 0) →
      ∑ v ∈ V, G v = ∑ i, G (x i) := by
    intro M _ G hG
    rw [← sum_subset himg (fun v hv hni => hG v (hzero v hv fun i h => hni (by
      rw [h]; exact mem_image_of_mem x (mem_univ i)))), sum_image (fun i _ j _ h => hxinj h)]
  refine hnd (hasHorizontalDoubleNormal_of_forces_robust p (fun i => x i 2) hp hz (fun i => f (x i))
    (fun i => hfN (x i) (hxV i)) ?_ ?_ ?_ ?_)
  · by_contra hall; push Not at hall
    by_cases hc : ∃ i, v₀ = x i
    · obtain ⟨i, rfl⟩ := hc; exact hf₀ (hall i)
    · push Not at hc; exact hf₀ (hzero v₀ hv₀ hc)
  · rw [← hred f (fun v h => h)]; exact hE1
  · rw [← hred (fun v => v 2 • f v) (fun v h => by simp [h])]; exact hE2
  · rw [← hred (fun v => cross2 (proj_xy v) (f v)) (fun v h => by simp [h, cross2])]; exact hE3

end Minimality

end
