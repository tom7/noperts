module

public import CompactSnubDodecahedron.Solid

@[expose] public section

/-!
# The certificate, file 6 of 24

Written by `search/compact/write-lean.cc`.
-/

namespace CompactSnubDodecahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_13 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xf973efb7a0d140b7a1f781a13e5395d83ddf0161b09b2e89a8830b7b96108b723302a6070c16d42a0aad64c7fd2efb9a02b5b032a575ebb71180489ad7e343e14a8ecf1ad92816d8ad2025d9a9a1c86c60e37aae96361cc2dce6107921eb6dc8cdfdd5ddf340743adc4b1d421bb2bbbea80f0604d9a0ec6008b3927322f8fe3040b9bee7736169238542df155f164e62cb96c16ebaae4f0584765e8f580b9dd5f8930b735ae5f6da7a050b9415f2f7aa15066a07de2abbeb4a8e59278f6a86eaa2a15d97a36f55bcd47c315c376ad8ee0ef5c354b188cace6a05ceeaf1bfb7b85c9c1505dca985583aa16cbad1d05c138fbac29078daa8b84f31ab8588c4ef756b816e4cd478757be710c0b4e503b2736d2ce1d201ddebab2edc99ae6b45500def55d16cfef95b0d133eacda9a4b36e077bdeaca9ccdb11ce7b4b48547209052bbecbaa18571a1d49b56ca793784d538a1f7b2ef04417262baa74903d61bc5a3859321b2eb8ad07c44685e5ca06eedf36484a5546a877886ef459aa9428942805612e1b21df38872db7fa4fba6e929c56e7b40374c190b2c3ff1f32e0d8f89338e0e4f7caa1caa55b58b6e2e4a2639ddb17641b9a605c3ef95d656d744cced0353e91acc9c182eb724057d01cd5cf5b0750237cf78a048768b4a4a9f2806ab31f90a85d5e502558f740b18272b12aa9b0d03504b400913597ed625e0904ccd64ecd4c7cb4482eff24d2b134933e6fceab5cdeb832826347c87cb40ac3905cdbee895c4d15f2bc505a90e83019d57cdde2a9204b98cb5e0981b42635d57738cd55cd10fbd03c1afd92ae6bad1b71b2ad2a0777aae8f66ab8327bcd595899a5a44f5797bc1501d09d1549d4e78493bbd725e0104c7145327d921aa996d068d76955a3a0bace596aad4c0bda5df0104c4076302059b5207633083da7327561a32437bc4379d2135ea29e04d1f78aa1bdc485c587619cc416b65b7db703ce0a740f3c70be6e221b072a9fb95b8c18f1d16c8509c765f1de2a921cac364f68854962b1926fdbc806eae37d7554c4715c3d9771fb79576d62ca93a9b11369b25ba1e8e4b633c1540795c929bdab71e314ef340778fd86c3e41d8c0816711)
    (by decide +kernel)

theorem part_0_14 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3b189819e)
    (by decide +kernel)

theorem part_0_15 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x1d874c0cf3bbbd2ee6a19f2c8acc84daeb54dafa7b687efb1cef9418399db52ab82c989ca79c21fb5873a94a7354c4a6856211e9a677a35323284a2712e94ca7b36a5e1254e0762c0459c6ebcf32ce13c0a1776d8ec4731bd92b6c3ea1db618ed3bc236e4185ddb63b1754e686849591ede909d9269c830ed79585d6e30d3bf3c627ba5036b5e36569f406ad5c6f1d0ddb101d0ec5808b3ec1433d9450b6c55840b476f5b04617772b5bf6105ddcacea61cd4aa8585cab4b484be771c6aae852b6f606f5eadd49a3bb0c76de67774aae5a4199b0fed90dba939d4b28696771c6aab257de224a969517665b6be347646c5f1eed54e0ad75966b4ef5836616938f04ef15c718778aa04b088179b08166e480bbf2909dd18ae4429352c650297992f5702526fb6d61e7092ce4e34ac9b5822b2116703b16022ce7937736aab6b96a31f6d873bd0345adb461ef49cec92b7b73a29795b845fa3a770156f50aedc8f0c0db135d9812ea52bb78cc3376c4076081e8fd11f88c2ee857d5ea180acdeef735d7c885b9bcd3b1a1653216e8dad17cc1778a004b2341f47a080002349521bfe489d886517f016fadd44bd03f7090c616f706ebe6000f8e850b70d56a40507627083cef881e127a09bd0af883de2fbae61db62b2e11468deddf56dcb0998762f083cb296d60c3ded57b00e73d99b081f743eecb3e0045a889f5f51d651c5669dee0dd88908d6d187f3a3f73cac6417270f021f66b02172103b12102cd1103b0f88f91e61d877c570f2)
    (by decide +kernel)

theorem part_0_16 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_17 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7631f1616)
    (by decide +kernel)

theorem part_0_18 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 0, 8192⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3b198819e)
    (by decide +kernel)

end CompactSnubDodecahedron

end
