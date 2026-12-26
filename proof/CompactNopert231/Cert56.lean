module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 56 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_225 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22400, 22464, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xcbae6bad3ba98117d0fb14001417904edd176ba5de5493890a35a50eaa0bc8277688ea71ed1afdcf96ed5e25cd09e40bb8c40455b95690ac1d2aa80bc8276714146e159b627a1eda6cdccaa13c81747158a3385336e26d0f24b39aaa1585e413a7811d5ec68b019f9247213690bc8275ab5bbb30f49144556d625c05e413ab2bd37680566d8c788c579ff4ed6f2082ef5e40ca2c66012921add9f9217904ecd1969f0d9b5cd546e855c05e413ad1c5dd0e25226502a79e4388648f105de3114670b4907355416d0b3d998b23c4175292fd17b069b452f4b9f7f579a790417485e1b9eb717a69c5a99d61ca154f2082ecf342a7a591cbe956aaea9ce44f205d6b197378777e5a8b1e691a22913c817717b9fe22efe5945879d22221d09e40bac4ba254fe7c2e1a974d297c33d36f2082efa05bd1eb7a2355dceb91e20bad666723d55dc4c48c0f224c44ba13c81759594a4a19c8a06b5ce730f2082ea3c52b4b50eda3637eb32c823c41767b7000dc18a685a7c7b5c325ca0bc827580d7aac371bd4699bc4e8797904174e0091c74e4535262c6e7a83217904ec0a9fb3748acca902bb6f15ccbc820bad1)
    (by decide +kernel)

theorem part_0_0_226 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22400, 22464, 16392, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2d29e5b3c5e963e61edede31a186c4f205d)
    (by decide +kernel)

theorem part_0_0_227 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22400, 22464, 16384, 16392, 16368, 16376, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4fd14e00f73f304beb0f41f2d7882ef419a4178d5da830190f48f6f33f770ca9a948b23c41760)
    (by decide +kernel)

theorem part_0_0_228 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22400, 22464, 16384, 16392, 16376, 16384, 16368, 16376⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xab44b97ae8b6a67a0acde8efe47dc605ed13b80e6479ab8e2d8498cb1bb331d4687904175e00469169c5d4093aeaa75c74a13c81748)
    (by decide +kernel)

end CompactNopert231

end
