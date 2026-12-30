module

public import MinimalityExtra.TricappedMiddleRange.CaseTwoPolynomial
public import MinimalityExtra.TricappedMiddleRange.CaseThreeDefinitions
public import MinimalityExtra.TricappedMiddleRange.CaseThreeCertificates5
public import MinimalityExtra.TricappedMiddleRange.CaseThreeCertificates6
public import MinimalityExtra.TricappedMiddleRange.CaseThreeCertificates7
public import MinimalityExtra.TricappedMiddleRange.CaseThreeCertificates4
public import MinimalityExtra.TricappedMiddleRange.CaseThreeCertificates2

/-!
# The third case: certificates for leaf `U1`
-/

@[expose] public section

namespace MinimalityExtra.TricappedMiddleRange.CaseThree

open PosCert PosCert.PE

theorem U1 {m H β c Z w δ p x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hδ : 0 ≤ δ)
    (ep : p = 1 - 1) (ex : x = m + δ)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gD : 0 ≤ rD A V i β H c Z w (x - p))
    (gbc : 0 ≤ rb x t A L V k H c Z p) :
    0 ≤ rW x t A V k U B β H c Z w m p := by
  have gm : 0 ≤ m := hm
  have hL1 : 0 < L := by rw [eL, eV]; linarith
  have gpn : 0 ≤ x - m := by linarith
  rcases le_total w β with hwβ | hwβ
  · have s0 : 0 ≤ β - w := by linarith
    have es : β = (β - w) + w := by ring
    rcases le_total c H with h_hc | h_hc
    · have ghc : 0 ≤ H - c := by linarith
      rcases le_total H m with h_mH | h_mH
      · have gmH : 0 ≤ m - H := by linarith
        exact U1BhcmH.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq
           gqe ghc gbc gmH
      · have gHm : 0 ≤ H - m := by linarith
        exact U1BhcHm.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq
           gqe ghc gbc gHm
    · have gch : 0 ≤ c - H := by linarith
      exact U1Bch.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq gqe
         gch gbc
  · have s0 : 0 ≤ w - β := by linarith
    have es : w = β + (w - β) := by ring
    rcases le_total c H with h_hc | h_hc
    · have ghc : 0 ≤ H - c := by linarith
      rcases le_total H m with h_mH | h_mH
      · have gmH : 0 ≤ m - H := by linarith
        exact U1WhcmH.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq
           gqe ghc gbc gmH gs
      · have gHm : 0 ≤ H - m := by linarith
        exact U1WhcHm.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq
           gqe ghc gbc gHm gs
    · have gch : 0 ≤ c - H := by linarith
      rcases le_total H m with h_mH | h_mH
      · have gmH : 0 ≤ m - H := by linarith
        exact U1WchmH.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq
           gqe gch gbc gmH gs
      · have gHm : 0 ≤ H - m := by linarith
        exact U1WchHm.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq
           gqe gch gbc gHm gs

end MinimalityExtra.TricappedMiddleRange.CaseThree
