module

public import MinimalityExtra.BipyramidSweepRows
public import MinimalityExtra.PentagonalBipyramid.Statements2

/-!
# A bipyramid over a pentagon with a sweep through a face

Proof of `BipyramidWithSweepThroughFaceLocally`: for a solid with a good shape, the rows of four outlines contradict each other, whatever
the lengths and angles are.

- `contradiction`: the combination of the rows.
- `shape_isLocallyRupert`: the theorem for one solid.
- `sweepEx_isLocallyRupert`: a solid that satisfies all hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace SweepThroughAFace

open StoppedWall (Ring row_apices)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s1 R : ℝ}

/-- **The combination of the rows.** `X`, `D`, `E`, `N1`, `N2` are `⟪d1, g⟫`, `⟪d2, g⟫`, `⟪d1, d2⟫`, `⟪d1, d1⟫`, `⟪d2, d2⟫`. -/
theorem contradiction {X D E N1 N2 i q R M W al v w s De ρ : ℝ} (i1 : i < 1) (qi : q < i) (q0 : 0 < q) (R1 : 1 < R) (M0 : 0 < M) (W0 : 0 < W) (al0 : 0 <
    al) (v0 : 0 < v)
    (w0 : 0 < w) (s0 : 0 < s) (De0 : 0 < De) (hρ : ρ * (1 - i) = q) (ra : ρ * al < 1) (key : (1 + ρ) * (1 + ρ * w) * al * De ≤ (s - ρ * v) * (1 - ρ * al) *
        w * W)
    {L : ℝ} (L0 : 0 < L) (hL : v * W - De = (v + s) * L) (N20 : 0 < N2) (ind : 0 < N1 - 2 * ρ * E + ρ ^ 2 * N2)
    (six : 0 ≤ q * N2 - (1 - i) * E) {eps : ℝ} (eps0 : 0 < eps) (sixe : (1 - i) * E - q * N2 + eps * ((1 - i) * N1 - q * E) ≤ 0)
    (qb : 0 ≤ D - (R * D - i * E - q * N2)) (D0 : 0 ≤ D)
    (seven : 0 ≤ (1 - i) * (N1 + E - M * X) - q * (N2 + E - M * D))
    (eight : 0 ≤ w * (N1 + E - M * X) + (N2 + E - M * D) - W * (w * X + D))
    (nine : 0 ≤ v * E - s * N2 - (De + v * M) * D - al * v * N1 + al * s * E + al * (De + v * M) * X) : False := by
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have ρ0 : 0 < ρ := pos_of_mul_pos_left (hρ.symm ▸ q0) j0.le
  have six' : 0 < q * N2 - (1 - i) * E := by
    refine six.lt_of_ne fun h => ?_
    have h1 : (1 - i) * N1 - q * E ≤ 0 := by
      refine nonpos_of_mul_nonpos_right (a := eps) ?_ eps0
      linarith
    have e : E = ρ * N2 := by
      have h' : (1 - i) * (E - ρ * N2) = 0 := by linear_combination h - N2 * hρ
      exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left j0.ne')
    have h2 := mul_pos j0 ind
    have h3 : (1 - i) * (N1 - 2 * ρ * E + ρ ^ 2 * N2) = (1 - i) * N1 - q * E := by
      rw [e]; linear_combination (-(ρ * N2)) * hρ
    linarith
  have B0 : 0 < N2 + E := by
    by_contra! h
    have E0 : E < 0 := by linarith
    have h1 := mul_neg_of_pos_of_neg (sub_pos.2 qi) E0
    have h2 := mul_le_mul_of_nonneg_left (show N2 ≤ -E by linarith) q0.le
    have h3 := mul_nonneg (sub_pos.2 R1).le D0
    linarith
  have wW : 0 < w * W := mul_pos w0 W0
  obtain ⟨l0, hl0⟩ : ∃ l, l = al * De / (w * W) := ⟨_, rfl⟩
  have el0 : l0 * (w * W) = al * De := by rw [hl0, div_mul_cancel₀ _ wW.ne']
  have l00 : 0 < l0 := hl0 ▸ div_pos (mul_pos al0 De0) wW
  obtain ⟨l1, hl1⟩ : ∃ l, l = al * v - w * l0 := ⟨_, rfl⟩
  have l10 : 0 < l1 := by
    have h : l1 * W = al * ((v + s) * L) := by rw [hl1, ← hL]; linear_combination -el0
    have h' : 0 < l1 * W := h ▸ mul_pos al0 (mul_pos (add_pos v0 s0) L0)
    exact pos_of_mul_pos_left h' W0.le
  have jq : 0 < 1 - i + q := add_pos j0 q0
  obtain ⟨mu, hmu⟩ : ∃ l, l = (v + s) * (1 + al) / (1 - i + q) := ⟨_, rfl⟩
  have emu : mu * (1 - i + q) = (v + s) * (1 + al) := by rw [hmu, div_mul_cancel₀ _ jq.ne']
  have mu0 : 0 < mu := hmu ▸ div_pos (mul_pos (add_pos v0 s0) (add_pos one_pos al0)) jq
  obtain ⟨cB, hcB⟩ : ∃ l, l = s - mu * q + ρ * l1 - l0 := ⟨_, rfl⟩
  have cB0 : 0 ≤ cB := by
    have h1 : (1 + ρ) * (1 + ρ * w) * l0 ≤ (s - ρ * v) * (1 - ρ * al) := by
      refine le_of_mul_le_mul_right ?_ wW
      have e : (1 + ρ) * (1 + ρ * w) * l0 * (w * W) = (1 + ρ) * (1 + ρ * w) * al * De := by linear_combination (1 + ρ) * (1 + ρ * w) * el0
      rw [e]; linear_combination key
    have e : (1 + ρ) * cB = (s - ρ * v) * (1 - ρ * al) - (1 + ρ) * (1 + ρ * w) * l0 := by
      rw [hcB, hl1]
      have h2 : mu * q * (1 + ρ) = (v + s) * (1 + al) * ρ := by linear_combination ρ * emu - mu * hρ
      linear_combination -h2
    have h2 : 0 ≤ (1 + ρ) * cB := by linarith
    exact nonneg_of_mul_nonneg_right h2 (add_pos one_pos ρ0)
  obtain ⟨cD, hcD⟩ : ∃ l, l = (De + v * M) + (M + W) * l0 - ρ * M * l1 := ⟨_, rfl⟩
  have cD0 : 0 ≤ cD := by
    have h1 : l1 ≤ al * v := by rw [hl1]; linarith [mul_pos w0 l00]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos ρ0 M0).le
    have h3 := mul_nonneg (mul_pos v0 M0).le (sub_pos.2 ra).le
    have h4 := mul_pos (add_pos M0 W0) l00
    linarith
  have sum : (v * E - s * N2 - (De + v * M) * D - al * v * N1 + al * s * E + al * (De + v * M) * X) + mu * (q * N2 - (1 - i) * E) +
      l1 * ((N1 + E - M * X) - ρ * (N2 + E - M * D)) + l0 * (w * (N1 + E - M * X) + (N2 + E - M * D) - W * (w * X + D)) + cB * (N2 + E) + cD * D = 0 := by
    rw [hcB, hcD, hl1]
    linear_combination (-X) * el0 - E * emu
  have seven' : 0 ≤ (N1 + E - M * X) - ρ * (N2 + E - M * D) := by
    refine nonneg_of_mul_nonneg_right (a := 1 - i) ?_ j0
    have e : (1 - i) * ((N1 + E - M * X) - ρ * (N2 + E - M * D)) = (1 - i) * (N1 + E - M * X) - q * (N2 + E - M * D) := by
      linear_combination (-(N2 + E - M * D)) * hρ
    rw [e]; exact seven
  linarith [mul_pos mu0 six', mul_nonneg l10.le seven', mul_nonneg l00.le eight, mul_nonneg cB0 B0.le, mul_nonneg cD0 D0]

/-- The theorem for one solid. -/
theorem shape_isLocallyRupert (Sh : Shape x U V a b m i d f J c k s1 R) (ra : d / (b * (1 - i)) * (b * (1 - s1) / (R - (1 - c - k) / J)) < 1)
    (key : (1 + d / (b * (1 - i))) * (1 + d / (b * (1 - i)) * ((1 - J) * b / c)) * (b * (1 - s1) / (R - (1 - c - k) / J)) *
        ((1 - J) * b / c * R - J * b / c * (m - b * s1) - (J * b / c + (1 - J) * b / c) * s1) ≤
      (1 - 1 / c - d / (b * (1 - i)) * (J * b / c)) * (1 - d / (b * (1 - i)) * (b * (1 - s1) / (R - (1 - c - k) / J))) * ((1 - J) * b / c) *
        (b - m - (1 - c - k) / J)) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have Wr := Sh.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  obtain ⟨R1, an, H, s0, G, N, Vl⟩ := Sh.values
  have c0 := Sh.c0
  have d0 := Sh.d0
  have J1 := Sh.J1
  have J0 : 0 < J := i0.trans Sh.iJ
  have i1 : i < 1 := Sh.iJ.trans J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have s10 := Sh.s10
  have n0 := Sh.n0
  have s1l : s1 < 1 := Vl.ss.trans Vl.s01
  have bb : b ≠ 0 := b0.ne'
  have cc : c ≠ 0 := c0.ne'
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * Sh.hR - Sh.es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  obtain ⟨I, hI⟩ : ∃ I, I = (1 - c - k) / J := ⟨_, rfl⟩
  have JI : J * I = 1 - c - k := by rw [hI, mul_div_cancel₀ _ J0.ne']
  rw [← hI] at ra key
  have RI : 0 < R - I := by
    have h : J * (R - I) = R - 1 + c * (1 - s1) := by linear_combination -JI - eR
    exact pos_of_mul_pos_right (h ▸ add_pos (sub_pos.2 R1) (mul_pos c0 (sub_pos.2 s1l))) J0.le
  obtain ⟨al, hal⟩ : ∃ z, z = b * (1 - s1) / (R - I) := ⟨_, rfl⟩
  have eal : al * (R - I) = b * (1 - s1) := by rw [hal, div_mul_cancel₀ _ RI.ne']
  have al0 : 0 < al := hal ▸ div_pos (mul_pos b0 (sub_pos.2 s1l)) RI
  obtain ⟨ρ, hρ⟩ : ∃ z, z = d / (b * (1 - i)) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := hρ ▸ div_pos d0 (mul_pos b0 j0)
  obtain ⟨q, hq⟩ : ∃ z, z = d / b := ⟨_, rfl⟩
  have q0 : 0 < q := hq ▸ div_pos d0 b0
  have eρ : ρ * (1 - i) = q := by
    have := j0.ne'
    rw [hρ, hq]; field_simp
  rw [← hal, ← hρ] at ra key
  have W0 : 0 < b - m - I := by
    have h : 0 < J * (b - m - I) := by
      have h1 := mul_le_mul_of_nonneg_left Sh.bge J0.le
      have := Sh.km
      have := Sh.Jc
      linarith
    exact pos_of_mul_pos_right h J0.le
  have v0 : 0 < J * b / c := div_pos (mul_pos J0 b0) c0
  have w0 : 0 < (1 - J) * b / c := div_pos (mul_pos (sub_pos.2 J1) b0) c0
  have De0 : 0 < (1 - J) * b / c * R - J * b / c * (m - b * s1) - (J * b / c + (1 - J) * b / c) * s1 := by
    have e : (1 - J) * b / c * R - J * b / c * (m - b * s1) - (J * b / c + (1 - J) * b / c) * s1 = b / c * ((k - J * m) + s1 * (J * b + c - 1)) := by
      field_simp; linear_combination eR
    rw [e]
    refine mul_pos (div_pos b0 c0) (add_pos_of_pos_of_nonneg (sub_pos.2 Sh.km) (mul_nonneg s10.le ?_))
    have h1 := mul_le_mul_of_nonneg_left Sh.bge J0.le
    have := Sh.Jc
    linarith
  -- the inequality forces `1 < c`
  have s0' : 0 < 1 - 1 / c - ρ * (J * b / c) := by
    have h1 : 0 < (1 + ρ) * (1 + ρ * ((1 - J) * b / c)) * al * ((1 - J) * b / c * R - J * b / c * (m - b * s1) - (J * b / c + (1 - J) * b / c) * s1) :=
      mul_pos (mul_pos (mul_pos (add_pos one_pos ρ0) (add_pos one_pos (mul_pos ρ0 w0))) al0) De0
    have h2 := h1.trans_le key
    have h3 := pos_of_mul_pos_left h2 W0.le
    have h4 := pos_of_mul_pos_left h3 w0.le
    exact pos_of_mul_pos_left h4 (sub_pos.2 ra).le
  have s00 : 0 < 1 - 1 / c := (mul_pos ρ0 v0).trans (sub_pos.1 s0')
  have c1 : 1 < c := by
    have h : 1 / c < 1 := sub_pos.1 s00
    rwa [div_lt_one c0] at h
  have hL : (J * b / c) * (b - m - I) - ((1 - J) * b / c * R - J * b / c * (m - b * s1) - (J * b / c + (1 - J) * b / c) * s1) =
      (J * b / c + (1 - 1 / c)) * (b * (1 - s1)) := by
    field_simp
    linear_combination -JI - eR
  -- the rows
  have La : 0 < (1 - J) * f - (1 - i) * k := Sh.es ▸ mul_pos s10 (add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1)))
  have fd : (1 - i) * (1 - c - k) < J * (f - d) := by
    have h : J * (f - d) - (1 - i) * (1 - c - k) = J * ((1 - i) * ((R - I) * (1 - ρ * al))) := by
      have e : (1 - i) * ((R - I) * (1 - ρ * al)) = f - d - (1 - i) * I := by
        have h1 : (1 - i) * ρ * (al * (R - I)) = d * (1 - s1) := by
          rw [eal, mul_comm (1 - i), eρ, hq]; field_simp
        linear_combination Sh.hR - h1
      rw [e, ← JI]; ring
    have := mul_pos J0 (mul_pos j0 (mul_pos RI (sub_pos.2 ra)))
    linarith
  have r7 := row_apices Wr La Sh.km Sh.Jc Sh.bge fd hN
  obtain ⟨six, six0, qb, D0⟩ := rows_d2 Sh Vl R1 an hN
  have r8 := row_wall Sh Vl R1 c1 (hI ▸ W0) hN
  have r9 := row_sweep Sh Vl R1 an c1 al0 (hI ▸ eal) (hρ ▸ ra) hN
  rw [← hI] at r8
  obtain ⟨eps, sixe, eps0⟩ := (six.and self_mem_nhdsWithin).exists
  change (0 : ℝ) < eps at eps0
  -- in the basis `d1`, `d2`, `g`
  obtain ⟨d1, h1⟩ : ∃ z, z = view x (-1) 0 R := ⟨_, rfl⟩
  obtain ⟨d2, h2⟩ : ∃ z, z = view x 0 b (-(b * s1)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ z, z = x 6 - x 3 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ z, z = R + m - b * s1 := ⟨_, rfl⟩
  have M0 : 0 < M := by linarith
  have ep : x 5 - x 3 = R • g - d1 := by
    rw [h1, view, hg]; module
  have ee : x 4 - x 3 = b⁻¹ • d2 + s1 • g := by
    have e : d2 = b • (x 4 - x 3) - (b * s1) • g := by
      rw [h2, view, hg]; module
    rw [e, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ bb, inv_mul_cancel_left₀ bb, one_smul, sub_add_cancel]
  have sd : ∀ p q : Fin 7, x p - x q = (x p - x 3) - (x q - x 3) := fun p q => by rw [sub_sub_sub_cancel_right]
  have eB : x 1 - x 3 = R • g - i • d1 - q • d2 := by
    rw [Sh.hB, ep, ee, ← hg, hq]
    match_scalars
    · linear_combination -Sh.hR
    · ring
    · ring
  have eA : x 0 - x 3 = R • g - J • d1 + (c / b) • d2 := by
    rw [Sh.hA, ep, ee, ← hg]
    match_scalars
    · linear_combination -eR
    · ring
    · ring
  have eu : (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) = M • g - d1 - d2 := by
    rw [ep, ee, ← hg, hM]
    match_scalars
    · ring
    · ring
    · field_simp
  have eC : x 2 - x 3 = a⁻¹ • (M • g - d1 - d2) := by
    rw [← eu, eq_inv_smul_iff₀ a0.ne']
    conv_rhs => rw [Sh.hm]
    module
  -- nonzero views
  have ne : ∀ {n v : ℝ³}, ⟪n, v⟫ < 0 → 0 < ⟪v, v⟫ := fun h => real_inner_self_pos.2 fun e => by
    rw [e, inner_zero_right] at h
    exact lt_irrefl _ h
  have N20 : 0 < ⟪d2, d2⟫ := by
    refine ne (n := V 2) ?_
    rw [h2]; refine view_neg Vl.v2 ?_
    rw [div_self bb]; norm_num
  have ind : 0 < ⟪d1, d1⟫ - 2 * ρ * ⟪d1, d2⟫ + ρ ^ 2 * ⟪d2, d2⟫ := by
    have e : ⟪d1, d1⟫ - 2 * ρ * ⟪d1, d2⟫ + ρ ^ 2 * ⟪d2, d2⟫ = ⟪d1 - ρ • d2, d1 - ρ • d2⟫ := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm d1 d2]; ring
    have v : d1 - ρ • d2 = view x (-1) (-(ρ * b)) (R + ρ * (b * s1)) := by
      rw [h1, h2, view, view, view]; module
    have pos : 0 < ⟪V 3, d1 - ρ • d2⟫ := by
      rw [v]; exact view_pos Vl.v3 (by norm_num)
    rw [e]
    exact real_inner_self_pos.2 (ne_zero_of_pos pos)
  -- the rows in this basis
  have vw : ∀ eps : ℝ, view x (-eps) b (eps * R - b * s1) = d2 + eps • d1 := fun eps => by
    rw [h1, h2, view, view, view]; module
  have v8 : view x 1 (-b) (b - I) = (M + (b - m - I)) • g - d1 - d2 := by
    have e : view x 1 (-b) (b - I) = ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) + (b - m - I) • g := by
      rw [view, hg]; module
    rw [e, eu]; module
  have v9 : view x al b (-(b * s1 + al * R)) = d2 - al • d1 := by
    rw [h1, h2, view, view, view]; module
  have gen : ∀ X Y : ℝ³, ⟪X, Y⟫ = ⟪Y, X⟫ := fun X Y => real_inner_comm _ _
  rw [vw eps, sd 5 1, ep, eB] at sixe
  rw [← h2, sd 5 1, ep, eB] at six0
  rw [← h2, sd 6 1, ← hg, eB] at qb
  rw [← h2, ← hg] at D0
  rw [v8, sd 5 0, ep, eA] at r8
  rw [v9, sd 4 0, ee, eA] at r9
  rw [sd 1 5, sd 3 2, sub_self, zero_sub, eB, ep, eC] at r7
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_right, real_inner_smul_left, real_inner_smul_right, gen d2 d1, gen
      g d1, gen g d2]
    at sixe six0 qb D0 r7 r8 r9
  refine contradiction (X := ⟪d1, g⟫) (D := ⟪d2, g⟫) (E := ⟪d1, d2⟫) (N1 := ⟪d1, d1⟫) (N2 := ⟪d2, d2⟫) (q := q) (M := M) i1 ?_ q0 R1 M0 W0 al0 v0 w0 s00
    De0 eρ ra key (mul_pos b0 (sub_pos.2 s1l)) hL N20 ind ?_ eps0 ?_ ?_ D0 ?_ ?_ ?_
  · rw [hq, div_lt_iff₀ b0]; exact di
  · linear_combination six0
  · linear_combination sixe
  · linear_combination qb
  · have h : 0 ≤ a⁻¹ * ((1 - i) * (⟪d1, d1⟫ + ⟪d1, d2⟫ - M * ⟪d1, g⟫) - q * (⟪d2, d2⟫ + ⟪d1, d2⟫ - M * ⟪d2, g⟫)) := by
      linear_combination r7
    exact nonneg_of_mul_nonneg_right h (inv_pos.2 a0)
  · have h : 0 ≤ c / b * ((1 - J) * b / c * (⟪d1, d1⟫ + ⟪d1, d2⟫ - M * ⟪d1, g⟫) + (⟪d2, d2⟫ + ⟪d1, d2⟫ - M * ⟪d2, g⟫) -
        (b - m - I) * ((1 - J) * b / c * ⟪d1, g⟫ + ⟪d2, g⟫)) := by
      refine r8.trans_eq ?_
      field_simp; ring
    exact nonneg_of_mul_nonneg_right h (div_pos c0 b0)
  · have h : 0 ≤ c / b * (J * b / c * ⟪d1, d2⟫ - (1 - 1 / c) * ⟪d2, d2⟫ -
        ((1 - J) * b / c * R - J * b / c * (m - b * s1) - (J * b / c + (1 - J) * b / c) * s1 + J * b / c * M) * ⟪d2, g⟫ -
        al * (J * b / c) * ⟪d1, d1⟫ + al * (1 - 1 / c) * ⟪d1, d2⟫ +
        al * ((1 - J) * b / c * R - J * b / c * (m - b * s1) - (J * b / c + (1 - J) * b / c) * s1 + J * b / c * M) * ⟪d1, g⟫) := by
      refine r9.trans_eq ?_
      rw [hM]; field_simp; ring
    exact nonneg_of_mul_nonneg_right h (div_pos c0 b0)

end SweepThroughAFace

open SweepThroughAFace in
theorem bipyramidWithSweepThroughFaceLocally : BipyramidWithSweepThroughFaceLocally := by
  intro x U V a b m i d f J c k s1 R a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB d0 iJ J1 es s10 n0 bge Jc km K hR last ρ v w α s W Δ ra key A
  have c0 : 0 < c := by linarith
  have Wr : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  have Sh : Shape (fun j => A (x j)) (fun j => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U j)) (fun j => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V j))
      a b m i d f J c k s1 R :=
    { toRing := Wr.map A, es := es, s10 := s10, n0 := n0, bge := bge, Jc := Jc, km := km, K := K, hR := hR, last := last }
  exact shape_isLocallyRupert Sh ra key

namespace SweepThroughAFace

/-! ### An example -/

/-- The solid with `p`, `e`, `g` the unit vectors and `J = 1/5`, `c = 5`, `k = 381/500`, `i = 3/20`, `d = 4/5`, `f = 99/80`, `a = 6`, `b = 10`, `m = 16/5`. -/
noncomputable def sweepX : Fin 7 → ℝ³ :=
  ![!₂[1/5, 5, 381/500], !₂[3/20, -4/5, 99/80], !₂[1/6, -5/3, 8/15], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

noncomputable def sweepU : Fin 5 → ℝ³ :=
  ![!₂[139/100, 7/100, 1], !₂[1, (16/5 * (900/1963) + 1 - 6) / 10, 900/1963], !₂[0, -8/25, -1], !₂[0, 0, -1], !₂[1, 1, -700/127]]

noncomputable def sweepV : Fin 5 → ℝ³ := ![!₂[-767/700, 16/175, 1], !₂[-923/140, -263/280, 1], !₂[-1, -1/10, 0], !₂[-1, 0, 0], !₂[-2381/100, 1, 1]]

theorem sweep_normal {t : Finset (Fin 7)} {n : ℝ³} {v : ℝ} (h : ∀ j, (j ∈ t → ⟪n, sweepX j⟫ = v) ∧ (j ∉ t → ⟪n, sweepX j⟫ < v)) : IsOuterNormal sweepX t n :=
  fun i hi j => by
    rw [(h i).1 hi]; exact h j

/-- The solid `sweepX` satisfies all hypotheses of `BipyramidWithSweepThroughFaceLocally`, with `s1 = 7/100` and `R = 139/100`. -/
theorem sweepEx_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (sweepX j)) := by
  refine bipyramidWithSweepThroughFaceLocally sweepX sweepU sweepV 6 10 (16/5) (3/20) (4/5) (99/80) (1/5) 5 (381/500) (7/100) (139/100)
    ?u0 ?u1 ?u2 ?u3 ?u4 ?v0 ?v1 ?v2 ?v3 ?v4 ?hm ?hA ?hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) A
  case u0 =>
    refine sweep_normal (v := 139/100) fun j => ?_
    fin_cases j <;> norm_num [sweepX, sweepU, PiLp.inner_apply, Fin.sum_univ_three]
  case u1 =>
    refine sweep_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sweepX, sweepU, PiLp.inner_apply, Fin.sum_univ_three]
  case u2 =>
    refine sweep_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [sweepX, sweepU, PiLp.inner_apply, Fin.sum_univ_three]
  case u3 =>
    refine sweep_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [sweepX, sweepU, PiLp.inner_apply, Fin.sum_univ_three]
  case u4 =>
    refine sweep_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sweepX, sweepU, PiLp.inner_apply, Fin.sum_univ_three]
  case v0 =>
    refine sweep_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sweepX, sweepV, PiLp.inner_apply, Fin.sum_univ_three]
  case v1 =>
    refine sweep_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sweepX, sweepV, PiLp.inner_apply, Fin.sum_univ_three]
  case v2 =>
    refine sweep_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [sweepX, sweepV, PiLp.inner_apply, Fin.sum_univ_three]
  case v3 =>
    refine sweep_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [sweepX, sweepV, PiLp.inner_apply, Fin.sum_univ_three]
  case v4 =>
    refine sweep_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sweepX, sweepV, PiLp.inner_apply, Fin.sum_univ_three]
  case hm =>
    ext l
    fin_cases l <;> norm_num [sweepX]
  case hA =>
    ext l
    fin_cases l <;> norm_num [sweepX]
  case hB =>
    ext l
    fin_cases l <;> norm_num [sweepX]

end SweepThroughAFace

end MinimalityExtra
