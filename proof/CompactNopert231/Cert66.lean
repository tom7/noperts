module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 66 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_279 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22528, 22784, 16384, 16416, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d066905e35751893f76b5df89dcea224396bc41761adb24de30ab0133fdaff0327993bd22eb8738cd217a952dd19b42d735bd736d6bda418836ccfbd49bc4155ded8bc8255430107fc3fc9853a7ca949a297ff0c069ede2a76f8f69061966c3c5b840bc6ac031ff4ff66046b56aaa21a4c39b71a257ff9f863da4186599e7a937882ab8479c2a36616a6a68266cf602f20dd57eae8b553586caccf20c2e90fdececa3714479061744)
    (by decide +kernel)

theorem part_0_0_280 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22528, 22784, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xd09323cd8025ffc7fe5b5eb29663942e18943d85d409e023b1d7b4830cb014ff6feeb1fd576900de8f6556cbd8e94636f6906195afdf5d1b49cd6ece679061745dac7cf99d260063ffa7fecf346458c4477bb9175e17070ded206580b3fd5fdcbc2dcad6d0f24c9b9f8b47efb53dec7b4830cab3b5a0c94cb3c7459e4185d09a30a8151ba55c2ae55de4185d06023fe7f8a97d9dd20b092cb6332c634529ed20c32cf4a6eb313c8aa7a126479b00acffaaff70cf77847d4138a334daa72b62ffb2ffd4ff38deab5afb2ccbef690620dbc70519414bad5e6236cb2731a88f185d8055ff67fbd93fc9ba9122df16a357e9b30b48a677d7b4830cad425d49dd9fbc7ad20deab6cb4a790417701144f472317b8dc1aae54913c8175a9789da15ae5b70d52530f2082eeb212c3e934bded4f2b85d4e4a4d89e40bb1acacd03fdb0b6669575be93242f20dd07a45095933699b2da6dc6f205d10093feeff8b5797304e288fa3672646393b49ec919af6904197365a3bb52f33c71d3a4d037902e8e85299d2a6ed9946f205d13e3db68c6f22a994bd57e40669e6abc9e77906174ff20216ad8dab579061748)
    (by decide +kernel)

theorem part_0_0_281 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19840, 22528, 22784, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x43c1adec786cf20553f3a4d94902562cc19c621a194f20c2e98f22f02252fb06bd5bbc830ba0dedb9820e9396198bcfe9d97906174de17012618dab57906174137ea702c5ea763cea6779061762659e9a971b12d750cf20c2eb89afdbc95159e40aa6b82f02917b0d9599e4185dec655b3b9212b59ac17906ebf5684e322daadcdd4feb1d6f3417906e964cda63a64a54ab0517790617419f2dc6abb0bf757679061762e331436cb89b58a55f71bc81759)
    (by decide +kernel)

theorem part_0_0_282 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22528, 22656, 16384, 16400, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d066905e357cb0a87261751a990666e7590bc83766c3c5b840bc6ae0098b20b2b78f4bad39c732478c2ec2a5fd7c36af5ebdb95aef20c2e860d8ab3863a268c1a0779061742afb786abb0bf757679061744)
    (by decide +kernel)

theorem part_0_0_283 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22528, 22656, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x684991e6fc20002cd786e6adad36f44f0a1bc8177d29bacc4f22a9e84991e6af76f5a3c32680d1c04fe1e4185d5ae8b347786e66c6a2779041762fd72aca8f20954ca0db438e65b0748b318e5192f20c2e8)
    (by decide +kernel)

end CompactNopert231

end
