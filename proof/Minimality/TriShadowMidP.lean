module

public import Minimality.TriShadowMid

@[expose] public section

/-!
# Lemma T with a middle vertex tied with the first far end

`isRupert_triShadow_mid` assumes the middle vertex `M` strictly below the far end `P` of the
first chain.  When the two tie in depth (the rectangle of FEWER-FACES-PROOFS.md Proposition 24.12,
`P` and `M` the tops of the two vertical far edges), the cycle is read with `M` as the last vertex
of the first chain: `TriSeq (m + 1) n`.  This needs `P` above its chain predecessor, which holds
for a triangle face, the case treated here.
-/

namespace Minimality

open Finset Filter Topology
open scoped RealInnerProductSpace

set_option maxHeartbeats 4000000 in
/-- **Lemma T in the oblique frame, general mixed tilt, with a middle vertex tied with the first
far end** (the rectangle of FEWER-FACES-PROOFS.md Proposition 24.12, first face a triangle).  As
`isRupert_triShadow_mid`, but the middle vertex `M` is allowed to tie with, or even lie above,
the far end `P` of the first chain: the cycle is then read as the chain `C1, M` followed by `C2`
reversed, `P` being a vertex of the first (concave) chain, which needs `P` above its predecessor
(`hPrev`, the sector in which the far end of the triangle is the top of the face).  Then the
depths along the cycle satisfy `TriSeq (m + 1) n`, whatever the order of `s z_M` and `s z_P`. -/
theorem isRupert_triShadow_midP (O r1 r2 : ℝ²) (hρ : 0 < cross2 r1 r2) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (s : ℝ) (hs : s = 1 ∨ s = -1) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (ca cz cb dz : ℕ → ℝ)
    (hca0 : ca 0 = 0) (hcb0 : cb 0 = 0) (hdz0 : dz 0 = cz 0)
    (hca : ∀ l, l < m → ca l < ca (l + 1)) (hcb : ∀ l, l < n → cb l < cb (l + 1))
    (V : Finset ℝ³) (aM bM zM : ℝ) (hMV : oblPt O r1 r2 aM bM zM ∈ V)
    (hM1 : ∀ l, l ≤ m → oblPt O r1 r2 aM bM zM ≠ oblPt O r1 r2 (ca l) 0 (cz l))
    (hM2 : ∀ l, l ≤ n → oblPt O r1 r2 aM bM zM ≠ oblPt O r1 r2 0 (cb l) (dz l))
    (hC1V : ∀ l, l ≤ m → oblPt O r1 r2 (ca l) 0 (cz l) ∈ V)
    (hC2V : ∀ l, l ≤ n → oblPt O r1 r2 0 (cb l) (dz l) ∈ V)
    (hVc : ∀ y ∈ V, ∃ a b z, y = oblPt O r1 r2 a b z ∧ 0 ≤ a ∧ 0 ≤ b ∧
      (TiltOK (ca m) 0 (cz m) aM bM zM a b z (-s * α) (s * β) ∨
        y = oblPt O r1 r2 (ca m) 0 (cz m) ∨ y = oblPt O r1 r2 aM bM zM) ∧
      (TiltOK aM bM zM 0 (cb n) (dz n) a b z (-s * α) (s * β) ∨
        y = oblPt O r1 r2 aM bM zM ∨ y = oblPt O r1 r2 0 (cb n) (dz n)) ∧
      (b = 0 → ∀ l, l < m → y ≠ oblPt O r1 r2 (ca l) 0 (cz l) →
        y ≠ oblPt O r1 r2 (ca (l + 1)) 0 (cz (l + 1)) →
        s * ((ca (l + 1) - ca l) * (z - cz l) - (cz (l + 1) - cz l) * (a - ca l)) < 0) ∧
      (a = 0 → ∀ l, l < n → y ≠ oblPt O r1 r2 0 (cb (l + 1)) (dz (l + 1)) →
        y ≠ oblPt O r1 r2 0 (cb l) (dz l) →
        s * ((cb l - cb (l + 1)) * (z - dz (l + 1)) - (dz l - dz (l + 1)) * (b - cb (l + 1))) < 0))
    (hMQ : s * dz n < s * zM) (hPrev : s * cz (m - 1) < s * cz m) : IsRupert V := by
  obtain ⟨Z, hZ1, hZM, hZ2, -, hconcZ, hconvZ, fin⟩ := triShadow_mid_core O r1 r2 hρ
    (K := m + 1 + n + 1) (by omega) hm hn s hs hα hβ ca cz cb dz hca0 hcb0 hdz0 hca hcb V aM bM zM
    hMV hM1 hM2 hC1V hC2V hVc
  have hT : TriSeq (m + 1) n s Z := by
    refine ⟨fun l hl => ?_, fun l hl => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hl
      rcases Nat.lt_or_ge l m with h3 | h3
      · exact min_lt_iff.mp (hconcZ l (by omega) h3)
      · have hlm : l = m := by omega
        subst hlm
        left
        rw [hZ1 (l - 1) (by omega), hZ1 l le_rfl]
        exact hPrev
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hl
      exact lt_max_iff.mp (hconvZ l (by omega) (by omega))
    · rw [hZM, show m + 1 + 1 = m + 2 by omega, hZ2 (m + 2) le_rfl (by omega),
        show m + n + 2 - (m + 2) = n by omega]
      exact hMQ
  exact fin (TriSeq (m + 1) n s) (isOpen_triSeq (m + 1) n s) (fun z c hc hz => triSeq_smul hc hz)
    (fun z hz => triSeq_localMax (by omega) hn hz) hT

end Minimality

end
