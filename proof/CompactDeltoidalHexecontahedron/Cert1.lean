module

public import CompactDeltoidalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 1 of 25

Written by `search/compact/write-lean.cc`.
-/

namespace CompactDeltoidalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosaFull regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x1e8a7c000e16)
    (by decide +kernel)

theorem part_0_2 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosaFull regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xf4562380189e)
    (by decide +kernel)

theorem part_0_3 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosaFull regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 0, 8192⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xf456200019e)
    (by decide +kernel)

theorem part_0_4 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosaFull regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 12288, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3f6d762d0e36474b36a6c6d2779380102b65438b4269b5d27668f0729b2b4d126d855d9400106d1c4e4bc9a61749d21cdb67117fa354b693a220d4470136d92acb28d6f0e0da4efa008099a1e08de89d89e58706d2767f606bb8344709e2791ad45c2179b692b64b2505dab8116ac067b3c217653a26ca81995a5873c1276040041b635d27aab8f918adb4ba4ec4cf2c1a7c269b5d27793b4ef1b453d3549b69775dd61ff3d1e45aa41b8e1be01e1c1b4829bef1f8028461e76693670600105c83869c381b3d4b4c67c292a5c4b1fe8185f1b5ca41a655d5e1c1b5c0963b00108ce7070e06c600209a07a2c0008164b52b2d4d58d26da5dd103d1600040b345e7058426f1585ec0145f08d60ddbaac9a610bcdbb000020da884f666c900105c4b0f45000012d03d1400040b2)
    (by decide +kernel)

theorem part_0_5 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosaFull regions 0 ⟨16384, 24576, 16384, 24576, 8192, 12288, 12288, 16384, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3eaec408534300802ee195c9530256001004c572427e5d85f1759f21c548c09db637c6309b5559901006c8384a575999caaa8b80401f0be930a9a240200d85268a8b146cd0969831da0ab0700080160642a7e9b9b032d02dc33ab33063b562558365159aac1b260200d9314566ab06ba792ac1b31ddae722ac2eae3624cb51b98ba94422b0d2eaa52fca77b207565156d85dd1234089dbb5046985d57488d555465dba05b645d5747169734493939bc7b273461a5527533db72596eb554fc21d313606a0050bb6d30acb9466bb46812237d6a22ad8b6c8d2eec9aa774b0b66936d30eed44449b3a200104c3e44bb46d5aec55123c5126da61d10339a3b334e66c1790595ca361cbf67600824ec79497cba309b48576c488082361613691c0c001171083d1400010b4)
    (by decide +kernel)

end CompactDeltoidalHexecontahedron

end
