module

public import Minimality.Type24OffOB1IK0

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the K0 ∩ S3 piece without facet letters (job IMPK0B)

nopert229 notes/RESMAP-OFFOB1.md section IMPK0B.

IMPK0 (`Type24OffOB1IK0`) closed `kJ = 0 ∩ S3` by the e26 view `(x 2 - x 6, -N3, x 0 - x 4)` or its mirror, up to
the facet letters `126`, `236` up (level 2 `⟪N5, N3⟫ < 0`, `⟪N7, N3⟫ < 0`) and the level-1 tie `⟪x 0 - x 1,
x 2 - x 6⟫ = 0`.  Its rim certificate (`k0s3_rim`) uses level 1 only, so any level 2 that puts `0345` down and
`126`, `236` up gives the same rim.  **`K0S3View`**: the view `(x 2 - x 6, x 2 - x 3, N7)` does it from membership
alone: along `d = x 2 - x 6` the faces `0345` (S3), `126`, `236` are edge-on; at level 2 `x 2 - x 3` the face `0345`
is down (`2` off it, `3` on it), `126` up (`2` on it, `3` off it) and `236` still edge-on (it contains `2`, `3`);
level 3 `N7` puts `236` up.  The mirror is the same view of `x ∘ π24` (`(x 6 - x 2, x 6 - x 3, N7)` in `x`).
So the facet letters are not needed at all (`lexAny_of_k0s3`), and the K0 ∩ S3 leftover is the 0 / 1 tie.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0B
open Minimality.LexCell Minimality.T24.ViewGen

/-- The six clauses of `k0s3_rim` on the heights `φ v = ⟪x v, x 2 - x 6⟫` (and `φ 6 < φ 2`). -/
theorem k0s3_clauses (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (φ : ℕ → ℝ)
    (hφ : ∀ v : Fin 7, φ v.val = ⟪x v, x 2 - x 6⟫) :
    (φ 0 < φ 3 ∨ φ 0 < φ 1 ∨ φ 6 < φ 1) ∧ (φ 0 < φ 5 ∨ φ 3 < φ 5) ∧ (φ 3 < φ 0 ∨ φ 1 < φ 0 ∨ φ 1 < φ 2) ∧
      (φ 4 < φ 0 ∨ φ 4 < φ 3) ∧ (φ 5 < φ 0 ∨ φ 1 < φ 0 ∨ φ 1 < φ 2) ∧ (φ 0 < φ 4 ∨ φ 0 < φ 1 ∨ φ 6 < φ 1) ∧
      φ 6 < φ 2 := by
  obtain ⟨hσ, hdd, i4, i5, i45, e3⟩ := ik0_ids F hkJ hS3 h4 b3 hdec φ hφ
  set A := oblX0 x 4
  set σ := oblX2 x 4 + oblX6 x 4
  have hA1 : 0 ≤ A - 1 := by linarith
  have hst0 : 0 ≤ s + t := by linarith
  have K2 : φ 0 < φ 5 ∨ φ 3 < φ 5 := by
    by_contra hc; push Not at hc; obtain ⟨c1, c2⟩ := hc
    nlinarith [mul_le_mul_of_nonneg_left c1 (by linarith : (0 : ℝ) ≤ s + t - 1), mul_pos hs0 i45]
  have W2 : φ 4 < φ 0 ∨ φ 4 < φ 3 := by
    by_contra hc; push Not at hc; obtain ⟨c1, c2⟩ := hc
    nlinarith [mul_le_mul_of_nonneg_left c1 (by linarith : (0 : ℝ) ≤ s + t - 1), mul_pos ht0 i45]
  have V1 : φ 5 < φ 0 ∨ φ 1 < φ 0 ∨ φ 1 < φ 2 := by
    by_contra hc; push Not at hc; obtain ⟨c1, c2, c3⟩ := hc
    nlinarith [mul_nonneg hA1 (by linarith : (0 : ℝ) ≤ φ 1 - φ 0), mul_nonneg hσ.le (by linarith : (0 : ℝ) ≤ φ 1 - φ 2)]
  have V2 : φ 0 < φ 4 ∨ φ 0 < φ 1 ∨ φ 6 < φ 1 := by
    by_contra hc; push Not at hc; obtain ⟨c1, c2, c3⟩ := hc
    nlinarith [mul_nonneg hA1 (by linarith : (0 : ℝ) ≤ φ 0 - φ 1), mul_nonneg hσ.le (by linarith : (0 : ℝ) ≤ φ 6 - φ 1)]
  have K1 : φ 0 < φ 3 ∨ φ 0 < φ 1 ∨ φ 6 < φ 1 := by
    by_contra hc; push Not at hc; obtain ⟨c1, c2, c3⟩ := hc
    have e : φ 3 - φ 0 = (s + t) * (φ 4 - φ 0) + t * (φ 5 - φ 4) := by linear_combination e3
    nlinarith [mul_pos ht0 i45, mul_pos (by linarith : (0 : ℝ) < s + t) i4,
      mul_nonneg (mul_nonneg hst0 hA1) (by linarith : (0 : ℝ) ≤ φ 0 - φ 1),
      mul_nonneg (mul_nonneg hst0 hσ.le) (by linarith : (0 : ℝ) ≤ φ 6 - φ 1)]
  have W1 : φ 3 < φ 0 ∨ φ 1 < φ 0 ∨ φ 1 < φ 2 := by
    by_contra hc; push Not at hc; obtain ⟨c1, c2, c3⟩ := hc
    have e : φ 3 - φ 0 = (s + t) * (φ 5 - φ 0) - s * (φ 5 - φ 4) := by linear_combination e3
    nlinarith [mul_pos hs0 i45, mul_pos (by linarith : (0 : ℝ) < s + t) (neg_pos.2 i5),
      mul_nonneg (mul_nonneg hst0 hA1) (by linarith : (0 : ℝ) ≤ φ 1 - φ 0),
      mul_nonneg (mul_nonneg hst0 hσ.le) (by linarith : (0 : ℝ) ≤ φ 1 - φ 2)]
  exact ⟨K1, K2, W1, W2, V1, V2, by linarith⟩

/-- The e26 rim certificate of `k0s3_rim` for ANY two views whose level 1 is `x 2 - x 6` (main, rim `0 1 6 3 5`) and
`x 6 - x 2` (mirror, rim `0 1 2 3 4` = `π24` of it). -/
theorem k0s3_rimG (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ ≠ 0) (zM zW : ZMod 5 → ℝ × ℝ × ℝ)
    (hzM : ∀ i : ℕ, i < 5 → (zM i).1 = ⟪x (rimEB (i : ZMod 5)), x 2 - x 6⟫)
    (hzW : ∀ i : ℕ, i < 5 → (zW i).1 = ⟪x (Sym.pi24 (rimEB (i : ZMod 5))), x 6 - x 2⟫) :
    RobUniLex zM ∨ RobUniLex zW := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, ∀ v : Fin 7, φ v.val = ⟪x v, x 2 - x 6⟫ :=
    ⟨fun n => if h : n < 7 then ⟪x ⟨n, h⟩, x 2 - x 6⟫ else 0, fun v => by simp [v.isLt]⟩
  obtain ⟨K1, K2, W1, W2, V1, V2, -⟩ := k0s3_clauses F hkJ hS3 h4 b3 hs0 ht0 hst hdec φ hφ
  have hM : ∀ i j : ℕ, i < 5 → j < 5 → φ (rimMl.getD i 0) < φ (rimMl.getD j 0) → LexLt3 (zM i) (zM j) := by
    intro i j hi hj h
    apply lexLt3_of_fst
    rw [hzM i hi, hzM j hj, ← hφ, ← hφ, rimEB_val i hi, rimEB_val j hj]
    exact h
  have hW : ∀ i j : ℕ, i < 5 → j < 5 → φ (rimWl.getD j 0) < φ (rimWl.getD i 0) → LexLt3 (zW i) (zW j) := by
    intro i j hi hj h
    apply lexLt3_of_fst
    have n : ∀ v : Fin 7, ⟪x v, x 6 - x 2⟫ = -φ v.val := by
      intro v; rw [← neg_sub, inner_neg_right, hφ]
    rw [hzW i hi, hzW j hj, n, n, rimEB_pi_val i hi, rimEB_pi_val j hj]
    linarith
  rcases lt_or_gt_of_ne (show φ 0 ≠ φ 1 by
      intro e; apply h01; rw [inner_sub_left, ← hφ 0, ← hφ 1]; exact sub_eq_zero.2 e) with h | h
  · refine rim2_of_cnf φ _ _ hM hW [[(0, 1)], [(0, 5), (3, 5)], [(3, 0), (1, 0), (1, 2)], [(4, 0), (4, 3)],
      [(5, 0), (1, 0), (1, 2)]] ?_ cnf2_k0s3_lt
    exact ⟨h, K2, W1, W2, V1⟩
  · refine rim2_of_cnf φ _ _ hM hW [[(1, 0)], [(0, 3), (0, 1), (6, 1)], [(0, 5), (3, 5)], [(4, 0), (4, 3)],
      [(0, 4), (0, 1), (6, 1)]] ?_ cnf2_k0s3_gt
    exact ⟨h, K1, K2, W2, V2⟩

/-- The `K0S3View` levels `(x 2 - x 6, x 2 - x 3, N7)`. -/
def levK0S3 : Fin 3 → Lev := ![.pair 2 6, .pair 2 3, .nrm 7 true]

/-- The cell check of `K0S3View` (rim `0 1 6 3 5`, `0345` edge-on at level 1 by the S3 fact). -/
theorem k0s3View_cell : cellOK levK0S3 rimEB UEB DnEB [(3, 0, .zero)] [] = true := by decide

/-- **`K0S3View`: the K0 ∩ S3 piece closes off the 0 / 1 tie, with no facet letter** (corner `a4 ≥ 1`, frame sign
`a4 b5 > a5 b4`, a decomposition): the view `(x 2 - x 6, x 2 - x 3, N7)` or its mirror is a lex cell. -/
theorem lexAny_of_k0s3 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ ≠ 0) : Gen.LexAny F := by
  have hf : FacFacts F levK0S3 0 [(3, 0, .zero)] := by
    show ⟪F.N 3, x 2 - x 6⟫ = 0
    rw [F.inner_sub 3 2 6, hS3, sub_self]
  have hfs : FacFacts (Sym.sym24 F) levK0S3 0 [(3, 0, .zero)] := by
    show ⟪(Sym.sym24 F).N 3, (x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 6⟫ = 0
    have e : Sym.sig24 3 = 3 := by decide
    rw [(Sym.sym24 F).inner_sub 3 2 6]
    simp only [Sym.sym24_f, e, Function.comp_apply, Sym.pi24_2, Sym.pi24_6]
    rw [hS3, sub_self]
  rcases k0s3_rimG F hkJ hS3 h4 b3 hs0 ht0 hst hdec h01 (fun i => lexZ F levK0S3 0 (rimEB i))
      (fun i => lexZ (Sym.sym24 F) levK0S3 0 (rimEB i)) (fun _ _ => rfl)
      (fun i _ => by
        show ⟪(x ∘ Sym.pi24) (rimEB i), (x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 6⟫ = _
        simp only [Function.comp_apply, Sym.pi24_2, Sym.pi24_6]) with hR | hR
  · exact lexAny_of_view_R F levK0S3 0 rimEB UEB DnEB _ hf [] trivial k0s3View_cell hR
  · exact Sym.lexAny_sym F (lexAny_of_view_R (Sym.sym24 F) levK0S3 0 rimEB UEB DnEB _ hfs [] trivial
      k0s3View_cell hR)

/-! ### The 0 / 1 tie along `d` -/

/-- Pairs involving `0` copied to `1` (on the tie `φ 1 = φ 0`). -/
def mv01 (p : ℕ × ℕ) : ℕ × ℕ := (if p.1 = 0 then 1 else p.1, if p.2 = 0 then 1 else p.2)

/-- One choice on the tie: the main lex order breaks the `0 / 1` tie by the pair `pm`, the mirror lex order by `pw`
(read reversed, as the mirror's level 1 is `-φ`); inconsistent, or the main rim passes, or the mirror rim passes. -/
def ruT (pm pw : ℕ × ℕ) (R : List (ℕ × ℕ)) : Bool :=
  let E := R ++ R.map mv01
  let M := closeW 7 (pm :: E)
  let W := closeW 7 (pw :: E)
  M.any (fun p => p.1 == p.2) || W.any (fun p => p.1 == p.2) || pairsRU 5 (posPairs rimMl M) ||
    pairsRU 5 (posPairsRev rimWl W)

def cnfT (pm pw : ℕ × ℕ) (cls : List (List (ℕ × ℕ))) : Bool := (choices cls).all (ruT pm pw)

theorem rimMl_getD_01 : ∀ i : ℕ, i < 5 → (rimMl.getD i 0 = 1 → i = 1) ∧ (rimMl.getD i 0 = 0 → i = 0) := by
  decide

theorem rimWl_getD_01 : ∀ i : ℕ, i < 5 → (rimWl.getD i 0 = 1 → i = 1) ∧ (rimWl.getD i 0 = 0 → i = 0) := by
  decide

/-- The height order with one tied pair `m` broken: a strict order. -/
theorem tieOrd (φ : ℕ → ℝ) (m : ℕ × ℕ) (hm : φ m.1 = φ m.2) (hne : m.1 ≠ m.2) :
    (∀ a b c : ℕ, (φ a < φ b ∨ (a = m.1 ∧ b = m.2)) → (φ b < φ c ∨ (b = m.1 ∧ c = m.2)) →
      (φ a < φ c ∨ (a = m.1 ∧ c = m.2))) ∧ ∀ a : ℕ, ¬ (φ a < φ a ∨ (a = m.1 ∧ a = m.2)) := by
  refine ⟨?_, ?_⟩
  · rintro a b c (h1 | ⟨rfl, rfl⟩) (h2 | ⟨h3, rfl⟩)
    · exact Or.inl (lt_trans h1 h2)
    · subst h3; exact Or.inl (by rw [← hm]; exact h1)
    · exact Or.inl (by rw [hm]; exact h2)
    · exact absurd h3.symm hne
  · rintro a (h | ⟨rfl, h⟩)
    · exact lt_irrefl _ h
    · exact hne h

/-- **Two-rim certificate on the tie** `φ 1 = φ 0`: lex orders refining `φ` (main) and `-φ` (mirror), the main one
breaking the tie by `pm` (`1` below `0`: `(1, 0)`), the mirror one by `pw` (`1` below `0`: `(0, 1)`, read reversed);
clauses of strict pairs `φ a < φ b` with `cnfT pm pw = true` give one of the two `RobUniLex`. -/
theorem rimT_of_cnf (φ : ℕ → ℝ) (h10 : φ 1 = φ 0) (zM zW : ZMod 5 → ℝ × ℝ × ℝ) (g : Bool)
    (hM : ∀ i j : ℕ, i < 5 → j < 5 → φ (rimMl.getD i 0) < φ (rimMl.getD j 0) → LexLt3 (zM i) (zM j))
    (hW : ∀ i j : ℕ, i < 5 → j < 5 → φ (rimWl.getD j 0) < φ (rimWl.getD i 0) → LexLt3 (zW i) (zW j))
    (hM10 : cond g (LexLt3 (zM 1) (zM 0)) (LexLt3 (zM 0) (zM 1)))
    (hW10 : cond g (LexLt3 (zW 1) (zW 0)) (LexLt3 (zW 0) (zW 1)))
    (cls : List (List (ℕ × ℕ))) (h : CnfP (fun p : ℕ × ℕ => φ p.1 < φ p.2) cls)
    (hok : cnfT (cond g (1, 0) (0, 1)) (cond g (0, 1) (1, 0)) cls = true) :
    RobUniLex zM ∨ RobUniLex zW := by
  obtain ⟨ch, hch, hall⟩ := exists_choice h.forall
  have hmv : ∀ q : ℕ × ℕ, φ q.1 < φ q.2 → φ (mv01 q).1 < φ (mv01 q).2 := by
    intro q hq
    simp only [mv01]
    split_ifs with h1 h2 h2 <;> simp_all
  have hE : ∀ q ∈ ch ++ ch.map mv01, φ q.1 < φ q.2 := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hall q hq
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      exact hmv r (hall r hr)
  set pm : ℕ × ℕ := cond g (1, 0) (0, 1) with hpm
  set pw : ℕ × ℕ := cond g (0, 1) (1, 0) with hpw
  have hm1 : φ pm.1 = φ pm.2 ∧ pm.1 ≠ pm.2 := by cases g <;> simp [pm, h10]
  have hw1 : φ pw.1 = φ pw.2 ∧ pw.1 ≠ pw.2 := by cases g <;> simp [pw, h10]
  obtain ⟨trM, irM⟩ := tieOrd φ pm hm1.1 hm1.2
  obtain ⟨trW, irW⟩ := tieOrd φ pw hw1.1 hw1.2
  have hCM : ∀ q ∈ closeW 7 (pm :: (ch ++ ch.map mv01)), φ q.1 < φ q.2 ∨ (q.1 = pm.1 ∧ q.2 = pm.2) := by
    refine foldl_wStep_sound (P := fun a b => φ a < φ b ∨ (a = pm.1 ∧ b = pm.2)) trM (List.range 7) _
      (fun q hq => ?_)
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl (hE q hq)
  have hCW : ∀ q ∈ closeW 7 (pw :: (ch ++ ch.map mv01)), φ q.1 < φ q.2 ∨ (q.1 = pw.1 ∧ q.2 = pw.2) := by
    refine foldl_wStep_sound (P := fun a b => φ a < φ b ∨ (a = pw.1 ∧ b = pw.2)) trW (List.range 7) _
      (fun q hq => ?_)
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl (hE q hq)
  have hr := List.all_eq_true.1 hok ch hch
  simp only [ruT, Bool.or_eq_true] at hr
  rcases hr with ((hr | hr) | hr) | hr
  · obtain ⟨p, hp, hpp⟩ := List.any_eq_true.1 hr
    have := hCM p hp
    rw [beq_iff_eq.1 hpp] at this
    exact absurd this (irM _)
  · obtain ⟨p, hp, hpp⟩ := List.any_eq_true.1 hr
    have := hCW p hp
    rw [beq_iff_eq.1 hpp] at this
    exact absurd this (irW _)
  · refine Or.inl (robUniLex_of_pairs zM _ (fun p hp => ?_) hr)
    obtain ⟨h1, h2, hm⟩ := mem_posPairs hp
    rcases hCM _ hm with hl | ⟨ha, hb⟩
    · exact hM p.1 p.2 h1 h2 hl
    · cases g
      · rw [(rimMl_getD_01 _ h1).2 ha, (rimMl_getD_01 _ h2).1 hb]; exact_mod_cast hM10
      · rw [(rimMl_getD_01 _ h1).1 ha, (rimMl_getD_01 _ h2).2 hb]; exact_mod_cast hM10
  · refine Or.inr (robUniLex_of_pairs zW _ (fun p hp => ?_) hr)
    obtain ⟨h1, h2, hm⟩ := mem_posPairsRev hp
    rcases hCW _ hm with hl | ⟨ha, hb⟩
    · exact hW p.1 p.2 h1 h2 hl
    · cases g
      · rw [(rimWl_getD_01 _ h1).2 hb, (rimWl_getD_01 _ h2).1 ha]; exact_mod_cast hW10
      · rw [(rimWl_getD_01 _ h1).1 hb, (rimWl_getD_01 _ h2).2 ha]; exact_mod_cast hW10

/-- The tie certificate (the six clauses with `φ 1 = φ 0`, and `φ 6 < φ 2`). -/
theorem cnfT_k0s3 : cnfT (1, 0) (0, 1) [[(0, 3), (6, 0)], [(0, 5), (3, 5)], [(3, 0), (0, 2)], [(4, 0), (4, 3)],
    [(5, 0), (0, 2)], [(0, 4), (6, 0)], [(6, 2)]] = true := by decide

/-- Negative control: without the clause `5` above `0` or `3` the tie certificate fails. -/
example : cnfT (1, 0) (0, 1) [[(0, 3), (6, 0)], [(3, 0), (0, 2)], [(4, 0), (4, 3)], [(5, 0), (0, 2)], [(0, 4), (6, 0)],
    [(6, 2)]] = false := by decide

/-- The tie certificate with `0` below `1` in both views, given `0` not strictly between `6` and `2` along `d`. -/
theorem cnfT_k0s3_602 : cnfT (0, 1) (1, 0) [[(0, 3), (6, 0)], [(0, 5), (3, 5)], [(3, 0), (0, 2)], [(4, 0), (4, 3)],
    [(5, 0), (0, 2)], [(0, 4), (6, 0)], [(6, 2)], [(0, 6), (2, 0)]] = true := by decide

/-- Negative control: with `0` below `1` in both views the six clauses alone fail. -/
example : cnfT (0, 1) (1, 0) [[(0, 3), (6, 0)], [(0, 5), (3, 5)], [(3, 0), (0, 2)], [(4, 0), (4, 3)],
    [(5, 0), (0, 2)], [(0, 4), (6, 0)], [(6, 2)]] = false := by decide

/-- **`K0S3Tie`: on the 0 / 1 tie along `d` the view `K0S3View` still closes** when `1` is below `0` along
`x 2 - x 3` (`⟪x 0 - x 1, x 2 - x 3⟫ > 0`; at the tie this is also level 2 `x 6 - x 3` of the mirror), or `1` is above
`0` there and `0` is not strictly between `6` and `2` along `d`. -/
theorem lexAny_of_k0s3_tie (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0)
    (hL : 0 < ⟪x 0 - x 1, x 2 - x 3⟫ ∨ (⟪x 0 - x 1, x 2 - x 3⟫ < 0 ∧
      (⟪x 0, x 2 - x 6⟫ < ⟪x 6, x 2 - x 6⟫ ∨ ⟪x 2, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫))) : Gen.LexAny F := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, ∀ v : Fin 7, φ v.val = ⟪x v, x 2 - x 6⟫ :=
    ⟨fun n => if h : n < 7 then ⟪x ⟨n, h⟩, x 2 - x 6⟫ else 0, fun v => by simp [v.isLt]⟩
  obtain ⟨K1, K2, W1, W2, V1, V2, h62⟩ := k0s3_clauses F hkJ hS3 h4 b3 hs0 ht0 hst hdec φ hφ
  have h10 : φ 1 = φ 0 := by
    have := h01; rw [inner_sub_left, ← hφ 0, ← hφ 1] at this; simp only [Fin.val_zero, Fin.val_one] at this ⊢
    linarith
  have hf : FacFacts F levK0S3 0 [(3, 0, .zero)] := by
    show ⟪F.N 3, x 2 - x 6⟫ = 0
    rw [F.inner_sub 3 2 6, hS3, sub_self]
  have hfs : FacFacts (Sym.sym24 F) levK0S3 0 [(3, 0, .zero)] := by
    show ⟪(Sym.sym24 F).N 3, (x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 6⟫ = 0
    have e : Sym.sig24 3 = 3 := by decide
    rw [(Sym.sym24 F).inner_sub 3 2 6]
    simp only [Sym.sym24_f, e, Function.comp_apply, Sym.pi24_2, Sym.pi24_6]
    rw [hS3, sub_self]
  have hM : ∀ i j : ℕ, i < 5 → j < 5 → φ (rimMl.getD i 0) < φ (rimMl.getD j 0) →
      LexLt3 (lexZ F levK0S3 0 (rimEB i)) (lexZ F levK0S3 0 (rimEB j)) := by
    intro i j hi hj h
    apply lexLt3_of_fst
    show ⟪x (rimEB i), x 2 - x 6⟫ < ⟪x (rimEB j), x 2 - x 6⟫
    rw [← hφ, ← hφ, rimEB_val i hi, rimEB_val j hj]
    exact h
  have hW : ∀ i j : ℕ, i < 5 → j < 5 → φ (rimWl.getD j 0) < φ (rimWl.getD i 0) →
      LexLt3 (lexZ (Sym.sym24 F) levK0S3 0 (rimEB i)) (lexZ (Sym.sym24 F) levK0S3 0 (rimEB j)) := by
    intro i j hi hj h
    apply lexLt3_of_fst
    show ⟪(x ∘ Sym.pi24) (rimEB i), (x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 6⟫ <
      ⟪(x ∘ Sym.pi24) (rimEB j), (x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 6⟫
    have n : ∀ v : Fin 7, ⟪x v, x 6 - x 2⟫ = -φ v.val := by
      intro v; rw [← neg_sub, inner_neg_right, hφ]
    simp only [Function.comp_apply, Sym.pi24_2, Sym.pi24_6]
    rw [n, n, rimEB_pi_val i hi, rimEB_pi_val j hj]
    linarith
  have hC : CnfP (fun p : ℕ × ℕ => φ p.1 < φ p.2) [[(0, 3), (6, 0)], [(0, 5), (3, 5)], [(3, 0), (0, 2)],
      [(4, 0), (4, 3)], [(5, 0), (0, 2)], [(0, 4), (6, 0)], [(6, 2)]] := by
    refine ⟨?_, K2, ?_, W2, ?_, ?_, h62⟩
    · rcases K1 with h | h | h
      · exact Or.inl h
      · rw [h10] at h; exact absurd h (lt_irrefl _)
      · exact Or.inr (show φ 6 < φ 0 by rw [← h10]; exact h)
    · rcases W1 with h | h | h
      · exact Or.inl h
      · rw [h10] at h; exact absurd h (lt_irrefl _)
      · exact Or.inr (show φ 0 < φ 2 by rw [← h10]; exact h)
    · rcases V1 with h | h | h
      · exact Or.inl h
      · rw [h10] at h; exact absurd h (lt_irrefl _)
      · exact Or.inr (show φ 0 < φ 2 by rw [← h10]; exact h)
    · rcases V2 with h | h | h
      · exact Or.inl h
      · rw [h10] at h; exact absurd h (lt_irrefl _)
      · exact Or.inr (show φ 6 < φ 0 by rw [← h10]; exact h)
  have e2 : ∀ v w : Fin 7, ⟪x v, x 2 - x 3⟫ - ⟪x w, x 2 - x 3⟫ = ⟪x v - x w, x 2 - x 3⟫ := fun v w =>
    (inner_sub_left _ _ _).symm
  have e6 : ∀ v w : Fin 7, ⟪x v, x 6 - x 3⟫ - ⟪x w, x 6 - x 3⟫ = ⟪x v - x w, x 2 - x 3⟫ - ⟪x v - x w, x 2 - x 6⟫ :=
    fun v w => by rw [← inner_sub_left, ← inner_sub_right]; congr 1; abel
  have l1M : (lexZ F levK0S3 0 (rimEB 1)).1 = (lexZ F levK0S3 0 (rimEB 0)).1 := by
    show ⟪x 1, x 2 - x 6⟫ = ⟪x 0, x 2 - x 6⟫
    have := h01; rw [inner_sub_left] at this; linarith
  have l1W : (lexZ (Sym.sym24 F) levK0S3 0 (rimEB 1)).1 = (lexZ (Sym.sym24 F) levK0S3 0 (rimEB 0)).1 := by
    show ⟪x 1, x 6 - x 2⟫ = ⟪x 0, x 6 - x 2⟫
    have := h01
    rw [inner_sub_left] at this
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, inner_neg_right]; linarith
  have l2M : (lexZ F levK0S3 0 (rimEB 0)).2.1 - (lexZ F levK0S3 0 (rimEB 1)).2.1 = ⟪x 0 - x 1, x 2 - x 3⟫ :=
    e2 0 1
  have l2W : (lexZ (Sym.sym24 F) levK0S3 0 (rimEB 0)).2.1 - (lexZ (Sym.sym24 F) levK0S3 0 (rimEB 1)).2.1 =
      ⟪x 0 - x 1, x 2 - x 3⟫ := by
    show ⟪x 0, x 6 - x 3⟫ - ⟪x 1, x 6 - x 3⟫ = _
    rw [e6, h01, sub_zero]
  have lt2 : ∀ p q : ℝ × ℝ × ℝ, p.1 = q.1 → p.2.1 < q.2.1 → LexLt3 p q := fun p q h1 h2 =>
    Or.inr ⟨by linarith, Or.inl (by linarith)⟩
  rcases hL with hL | ⟨hL, h602⟩
  · rcases rimT_of_cnf φ h10 (fun i => lexZ F levK0S3 0 (rimEB i)) (fun i => lexZ (Sym.sym24 F) levK0S3 0 (rimEB i))
        true hM hW (lt2 _ _ l1M (by linarith)) (lt2 _ _ l1W (by linarith)) _ hC cnfT_k0s3 with hR | hR
    · exact lexAny_of_view_R F levK0S3 0 rimEB UEB DnEB _ hf [] trivial k0s3View_cell hR
    · exact Sym.lexAny_sym F (lexAny_of_view_R (Sym.sym24 F) levK0S3 0 rimEB UEB DnEB _ hfs [] trivial
        k0s3View_cell hR)
  · have hC' : CnfP (fun p : ℕ × ℕ => φ p.1 < φ p.2) [[(0, 3), (6, 0)], [(0, 5), (3, 5)], [(3, 0), (0, 2)],
        [(4, 0), (4, 3)], [(5, 0), (0, 2)], [(0, 4), (6, 0)], [(6, 2)], [(0, 6), (2, 0)]] := by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hC
      refine ⟨c1, c2, c3, c4, c5, c6, c7, ?_⟩
      show φ 0 < φ 6 ∨ φ 2 < φ 0
      have g0 : φ 0 = ⟪x 0, x 2 - x 6⟫ := hφ 0
      have g2 : φ 2 = ⟪x 2, x 2 - x 6⟫ := hφ 2
      have g6 : φ 6 = ⟪x 6, x 2 - x 6⟫ := hφ 6
      rw [g0, g2, g6]; exact h602
    rcases rimT_of_cnf φ h10 (fun i => lexZ F levK0S3 0 (rimEB i)) (fun i => lexZ (Sym.sym24 F) levK0S3 0 (rimEB i))
        false hM hW (lt2 _ _ l1M.symm (by linarith)) (lt2 _ _ l1W.symm (by linarith)) _ hC' cnfT_k0s3_602
      with hR | hR
    · exact lexAny_of_view_R F levK0S3 0 rimEB UEB DnEB _ hf [] trivial k0s3View_cell hR
    · exact Sym.lexAny_sym F (lexAny_of_view_R (Sym.sym24 F) levK0S3 0 rimEB UEB DnEB _ hfs [] trivial
        k0s3View_cell hR)

/-! ### The residue -/

/-- What a residue point satisfies on `kJ = 0 ∩ S3` after `K0S3View` / `K0S3Tie`: the 0 / 1 tie along `d`, then
`⟪x 0 - x 1, x 2 - x 3⟫ = 0`, or `< 0` with `0` between `6` and `2` along `d`; and the Bs view's conditions fail. -/
def K0S3Res (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) →
    ⟪x 0 - x 1, x 2 - x 6⟫ = 0 ∧
      (⟪x 0 - x 1, x 2 - x 3⟫ = 0 ∨ (⟪x 0 - x 1, x 2 - x 3⟫ < 0 ∧ ⟪x 6, x 2 - x 6⟫ ≤ ⟪x 0, x 2 - x 6⟫ ∧
        ⟪x 0, x 2 - x 6⟫ ≤ ⟪x 2, x 2 - x 6⟫)) ∧ ¬ BsCond F t

/-- **Off the lex cells the K0 ∩ S3 letters fail** (`lexAny_of_k0s3`, `lexAny_of_k0s3_tie`, `bsViewOK_of`). -/
theorem k0S3Res_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hL : ¬ Gen.LexAny F) :
    K0S3Res F t := by
  intro hkJ hS3
  have h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0 := by
    by_contra h
    exact hL (lexAny_of_k0s3 F hkJ hS3 h4 b3 hs0 ht0 hst hdec h)
  refine ⟨h01, ?_, fun hB => hL (lexAny_of_bsView F (bsViewOK_of F hs0 ht0 hdec hB))⟩
  rcases lt_trichotomy ⟪x 0 - x 1, x 2 - x 3⟫ 0 with h | h | h
  · refine Or.inr ⟨h, ?_, ?_⟩ <;> by_contra hc <;> push Not at hc
    · exact hL (lexAny_of_k0s3_tie F hkJ hS3 h4 b3 hs0 ht0 hst hdec h01 (Or.inr ⟨h, Or.inl hc⟩))
    · exact hL (lexAny_of_k0s3_tie F hkJ hS3 h4 b3 hs0 ht0 hst hdec h01 (Or.inr ⟨h, Or.inr hc⟩))
  · exact Or.inl h
  · exact absurd (lexAny_of_k0s3_tie F hkJ hS3 h4 b3 hs0 ht0 hst hdec h01 (Or.inl h)) hL

/-- `Q45ResWR11` with the K0 ∩ S3 letters of IMPK0B failing at a decomposition. -/
def Q45ResWR19 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR11 F ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    K0S3Res F t

/-- **`Q45ResWR11 ⊆ Q45ResWR19`** off the lex cells, under the corner and the frame sign. -/
theorem q45ResWR19_of_R11 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hL : ¬ Gen.LexAny F) (h : Q45ResWR11 F) :
    Q45ResWR19 F := by
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := h.2
  exact ⟨h, s, t, hs, ht, hst, hd, k0S3Res_of F h4 b3 hs ht hst hd hL⟩

/-- [OPEN] **The special piece after IMPK0B, Rupert form**: `OpenSpecialR11` with `Q45ResWR19` in place of
`Q45ResWR11` (equivalent to it: `openSpecialR19_iff_R11`). -/
def OpenSpecialR19 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR19 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR19 ↔ OpenSpecialR11` (`q45ResWR19_of_R11` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR19_iff_R11 : OpenSpecialR19 ↔ OpenSpecialR11 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR19_of_R11 h4 b3 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR19 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R19 (h : OpenSpecialR19) : OpenSpecialQU :=
  openSpecialQU_of_R11 (openSpecialR19_iff_R11.1 h)

/-- [PROVED] Generic + special (after IMPK0B) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R19 (h1 : OpenOB1) (h2 : OpenSpecialR19) : Open24Rupert :=
  open24Rupert_of_split_R11 h1 (openSpecialR19_iff_R11.1 h2)

end IK0B

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR19` (IMPK0B). -/
theorem open24Rupert_of_cellCoverEmpty28_R19 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR19) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R11 hN (OSpec.openSpecialR19_iff_R11.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR19`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R19 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR19) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R11 hN (OSpec.openSpecialR19_iff_R11.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR19`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R19 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR19) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R11 hN (OSpec.openSpecialR19_iff_R11.1 hS)

end Minimality.T24.Cell
