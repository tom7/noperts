module

public import MinimalityExtra.TricappedMiddleRange.LowerHalf
public import MinimalityExtra.TricappedMiddleRange.SystemOfTheSolid
public import MinimalityExtra.TricappedMiddleRange.UpperHalfDone
public import MinimalityExtra.TricappedMiddleRange.CaseOnePolynomial
public import MinimalityExtra.TricappedMiddleRange.CaseTwoPolynomial
public import MinimalityExtra.TricappedMiddleRange.CaseThree
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2

/-!
# The statement about six numbers holds, and what follows for the solids
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedSweep
  Minimality.LevelCornerRows Minimality.NextToAHubEdge Minimality.LevelCornerViews

open Minimality

namespace MinimalityExtra.TricappedMiddleRange

theorem s1Stmt : S1Stmt := by
  intro Y p H β c Z w V d E B i U k x t A I L D l N N₀ R q e δ M₀ F f j₀ σ H₀ m₀ J
  exact MinimalityExtra.TricappedMiddleRange.CaseOne.J_sub_pos

theorem s2Stmt : S2Stmt := by
  intro Y p H β c Z w V d E B i U k x t A I L D l N N₀ R q e δ M₀ F f j₀ σ H₀ Ea
  exact MinimalityExtra.TricappedMiddleRange.CaseTwo.S2

theorem s3Stmt : S3Stmt := by
  intro Y p H β c Z w V d E B i U k x t A I L D l N N₀ R q e δ M₀ F f j₀ σ H₀ Ea K₀ Fb Cb Qb
  exact MinimalityExtra.TricappedMiddleRange.CaseThree.S3

/-- **The system never has a solution.** -/
theorem noSolution : NoSolution := by
  intro b c h t alpha M B W R L
  rcases le_or_gt c (vbar b c h t alpha M) with cv | vc
  · exact no_solution_of_le B cv
  · exact no_solution_lower_half s1Stmt s2Stmt s3Stmt B vc

/-- **The tetrahedron with three caps in the normal order of the cap numbers**, if the corner `2` is high compared with
`3`, or if `(b₂₁ - d₂) b₃₁ ≤ d₃ b₂₁`. The second condition alone now settles every height of the corner `2`. -/
theorem isLocallyRupert_of_high_or_narrow (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ)
    (hS : ∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m)
    (k1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (k2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (k3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂)
    (h12 : b₁₂ ≤ d₁) (h13 : b₁₃ < d₁) (h23 : b₂₃ < d₂) (h3 : d₃ ≤ 1) (tie : b₁₂ < d₁ ∨ d₃ < 1) (one : 1 ≤ d₁) (two : 1 ≤ d₂)
    (cases : (let h := fun i => ⟪x 3 - x 0, x i - x 0⟫
        (1 + b₁₃) * (h 3 - h 2) ≤ h 3) ∨ (b₂₁ - d₂) * b₃₁ ≤ d₃ * b₂₁) :
    IsLocallyRupert (univ.image x) := by
  have landed := MinimalityExtra.tricappedMiddleCornerHighOrLowLocally x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂
    hS k1 k2 k3 h12 h13 h23 h3 tie one two
  rcases cases with high | narrow
  · exact landed (Or.inl high)
  by_cases low : ⟪x 3 - x 0, x 3 - x 0⟫ ≤ (1 + b₂₃) * (⟪x 3 - x 0, x 3 - x 0⟫ - ⟪x 3 - x 0, x 2 - x 0⟫)
  · exact landed (Or.inr ⟨low, narrow⟩)
  by_contra hN
  have hS' : TricappedViews.Solid x := hS
  obtain ⟨d, b, E, F, G, Fr⟩ := exists_frame hS'
  obtain ⟨e1, e2, e3⟩ := numbers Fr.T k1
  obtain ⟨e4, e5, e6⟩ := numbers Fr.T.rot.swap k2
  obtain ⟨e7, e8, e9⟩ := numbers Fr.T.rot k3
  have d10 : 0 < d₁ := e1 ▸ Fr.T.ci.d0
  have d20 : 0 < d₂ := e4 ▸ Fr.T.cj.d0
  have d30 : 0 < d₃ := e7 ▸ Fr.T.ck.d0
  have b210 : 0 < b₂₁ := e5 ▸ Fr.T.cj.b0
  have b310 : 0 < b₃₁ := e8 ▸ Fr.T.ck.b0
  have b320 : 0 < b₃₂ := e9 ▸ Fr.T.ck.b1
  have ik : d₁ * d₃ < b₁₃ * b₃₁ := by rw [e1, e3, e7, e8]; exact Fr.T.ik
  have jk : d₂ * d₃ < b₂₃ * b₃₂ := by rw [e4, e6, e7, e9]; exact Fr.T.jk
  have g12 : b 1 2 ≤ d 1 := by rw [← e1, ← e2]; exact h12
  have g23 : b 2 3 ≤ d 2 := by rw [← e4, ← e6]; exact h23.le
  have g3 : d 3 ≤ 1 := e7 ▸ h3
  have g3' : d 3 < 1 ∨ b 1 2 < d 1 := by rw [← e1, ← e2, ← e7]; exact tie.symm
  have fold : d₂ < b₂₁ := by rw [e4, e5]; exact lt_of_fold Fr g12
  obtain ⟨cb, pm⟩ := ViewsAlongAHubFace.guard hS' Fr hN g12 g23 g3 g3'
  rw [← e3, ← e6] at cb
  rw [← e4, ← e7, ← e8] at pm
  -- the letters
  obtain ⟨a, ha⟩ : ∃ a, a = b₁₂ / d₁ := ⟨_, rfl⟩
  obtain ⟨bb, hbb⟩ : ∃ bb, bb = b₁₃ / d₁ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b₂₃ / d₂ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = d₂ / b₂₁ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = d₃ / b₃₁ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = d₃ / b₃₂ := ⟨_, rfl⟩
  have f1 : a * d₁ = b₁₂ := by rw [ha]; field_simp
  have f2 : bb * d₁ = b₁₃ := by rw [hbb]; field_simp
  have f3 : c * d₂ = b₂₃ := by rw [hc]; field_simp
  have f4 : u * b₂₁ = d₂ := by rw [hu]; field_simp
  have f5 : p * b₃₁ = d₃ := by rw [hp]; field_simp
  have f7 : d₂ / u = b₂₁ := by rw [hu]; field_simp
  have f8 : d₃ / p = b₃₁ := by rw [hp]; field_simp
  have f9 : d₃ / q = b₃₂ := by rw [hq]; field_simp
  have u0 : 0 < u := hu ▸ div_pos d20 b210
  have p0 : 0 < p := hp ▸ div_pos d30 b310
  have q0 : 0 < q := hq ▸ div_pos d30 b320
  have u1 : u < 1 := by rw [hu]; exact (div_lt_one b210).2 fold
  have ua : u < a := by
    rw [hu, ha, div_lt_div_iff₀ b210 d10]
    have ij : d₁ * d₂ < b₁₂ * b₂₁ := by rw [e1, e2, e4, e5]; exact Fr.T.ij
    linarith
  have pb : p < bb := by
    rw [hp, hbb, div_lt_div_iff₀ b310 d10]; linarith
  have qc : q < c := by
    rw [hq, hc, div_lt_div_iff₀ b320 d20]; linarith
  have R : Range d₁ d₂ d₃ a bb c p q u := by
    refine ⟨one, two, d30, h3, u0, u1, ua, ?_, p0, pb, ?_, ?_, q0, qc, ?_, ?_, ?_⟩
    · rw [ha]; exact (div_le_one d10).2 h12
    · rw [hbb]; exact (div_lt_one d10).2 h13
    · refine lt_of_mul_lt_mul_left (a := b₃₁) ?_ b310.le
      have e : b₃₁ * (p * d₂) = d₂ * d₃ := by rw [← f5]; ring
      linarith
    · rw [hc]; exact (div_lt_one d20).2 h23
    · rw [f3, f2]; exact cb
    · rcases tie with t | t
      · exact Or.inl (by rw [ha]; exact (div_lt_one d10).2 t)
      · exact Or.inr t
  have H : Solid7 x d₁ d₂ d₃ a bb c p q u := ⟨hS', by rw [f1, f2]; exact k1, by rw [f7, f3]; exact k2, by rw [f8, f9]; exact k3⟩
  have hpu : 1 - u ≤ p := by
    refine le_of_mul_le_mul_right (a := b₃₁) ?_ b310
    have e : (1 - u) * b₃₁ * b₂₁ = (b₂₁ - d₂) * b₃₁ := by rw [← f4]; ring
    refine le_of_mul_le_mul_right ?_ b210
    rw [e, f5]; exact narrow
  refine hN (isLocallyRupert_of_noSolution noSolution H R hpu ?_)
  rw [f3, inner_sub_right]
  exact not_le.1 low

theorem _root_.MinimalityExtra.tricappedHighCornerOrLowCapLocally :
    MinimalityExtra.TricappedHighCornerOrLowCapLocally :=
  fun x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS k1 k2 k3 h12 h13 h23 h3 tie one two cases =>
    isLocallyRupert_of_high_or_narrow x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS k1 k2 k3 h12 h13 h23 h3 tie one two cases

/-! The hypotheses are satisfiable: the corner `2` is in the middle here (`h₃ = 25/16`, `h₃ - h₂ = 1`, between `3/2`
and `8/5`). -/
example : IsLocallyRupert (univ.image (exSolid !₂[1 / 5, 1, 3 / 4] !₂[0, 0, 3 / 4] !₂[1, 0, 3 / 4])) := by
  obtain ⟨c1, c2, c3, hS⟩ := exSolid_faces (l := !₂[1 / 5, 1, 3 / 4]) (m := !₂[0, 0, 3 / 4]) (w := !₂[1, 0, 3 / 4])
    (E := !₂[0, 1, 0]) (F := !₂[-1, -4 / 5, 4 / 3]) (G := !₂[1, -1 / 5, 0])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three])
  exact isLocallyRupert_of_high_or_narrow _ 1 (9 / 10) (3 / 5) 1 (5 / 4) (1 / 2) 1 (10 / 3) 5 hS c1 c2 c3 (by norm_num)
    (by norm_num) (by norm_num) le_rfl (Or.inl (by norm_num)) le_rfl le_rfl (Or.inr (by norm_num))

end MinimalityExtra.TricappedMiddleRange

