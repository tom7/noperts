module

public import CompactNopert231.Cert1
public import CompactNopert231.Cert2
public import CompactNopert231.Cert3
public import CompactNopert231.Cert4
public import CompactNopert231.Cert5
public import CompactNopert231.Cert6
public import CompactNopert231.Cert7
public import CompactNopert231.Cert8
public import CompactNopert231.Cert9
public import CompactNopert231.Cert10
public import CompactNopert231.Cert11
public import CompactNopert231.Cert12
public import CompactNopert231.Cert13
public import CompactNopert231.Cert14
public import CompactNopert231.Cert15
public import CompactNopert231.Cert16
public import CompactNopert231.Cert17
public import CompactNopert231.Cert18
public import CompactNopert231.Cert19
public import CompactNopert231.Cert20
public import CompactNopert231.Cert21
public import CompactNopert231.Cert22
public import CompactNopert231.Cert23
public import CompactNopert231.Cert24
public import CompactNopert231.Cert25
public import CompactNopert231.Cert26
public import CompactNopert231.Cert27
public import CompactNopert231.Cert28
public import CompactNopert231.Cert29
public import CompactNopert231.Cert30
public import CompactNopert231.Cert31
public import CompactNopert231.Cert32
public import CompactNopert231.Cert33
public import CompactNopert231.Cert34
public import CompactNopert231.Cert35
public import CompactNopert231.Cert36
public import CompactNopert231.Cert37
public import CompactNopert231.Cert38
public import CompactNopert231.Cert39
public import CompactNopert231.Cert40
public import CompactNopert231.Cert41
public import CompactNopert231.Cert42
public import CompactNopert231.Cert43
public import CompactNopert231.Cert44
public import CompactNopert231.Cert45
public import CompactNopert231.Cert46
public import CompactNopert231.Cert47
public import CompactNopert231.Cert48
public import CompactNopert231.Cert49
public import CompactNopert231.Cert50
public import CompactNopert231.Cert51
public import CompactNopert231.Cert52
public import CompactNopert231.Cert53
public import CompactNopert231.Cert54
public import CompactNopert231.Cert55
public import CompactNopert231.Cert56
public import CompactNopert231.Cert57
public import CompactNopert231.Cert58
public import CompactNopert231.Cert59
public import CompactNopert231.Cert60
public import CompactNopert231.Cert61
public import CompactNopert231.Cert62
public import CompactNopert231.Cert63
public import CompactNopert231.Cert64
public import CompactNopert231.Cert65
public import CompactNopert231.Cert66
public import CompactNopert231.Cert67
public import CompactNopert231.Cert68
public import CompactNopert231.Cert69
public import CompactNopert231.Cert70
public import CompactNopert231.Cert71
public import CompactNopert231.Cert72
public import CompactNopert231.Cert73
public import CompactNopert231.Cert74
public import CompactNopert231.Cert75
public import CompactNopert231.Cert76
public import CompactNopert231.Cert77
public import CompactNopert231.Cert78
public import CompactNopert231.Cert79
public import CompactNopert231.Cert80
public import CompactNopert231.Cert81
public import CompactNopert231.Cert82
public import CompactNopert231.Cert83
public import CompactNopert231.Cert84
public import CompactNopert231.Cert85
public import CompactNopert231.Cert86
public import CompactNopert231.Cert87
public import CompactNopert231.Cert88
public import CompactNopert231.Cert89
public import CompactNopert231.Cert90
public import CompactNopert231.Cert91
public import CompactNopert231.Cert92
public import CompactNopert231.Cert93
public import CompactNopert231.Cert94
public import CompactNopert231.Cert95
public import CompactNopert231.Cert96
public import CompactNopert231.Cert97
public import CompactNopert231.Cert98
public import CompactNopert231.Cert99
public import CompactNopert231.Cert100
public import CompactNopert231.Cert101
public import CompactNopert231.Cert102
public import CompactNopert231.Cert103
public import CompactNopert231.Cert104
public import CompactNopert231.Cert105
public import CompactNopert231.Cert106
public import CompactNopert231.Cert107
public import CompactNopert231.Cert108
public import CompactNopert231.Cert109
public import CompactNopert231.Cert110
public import CompactNopert231.Cert111
public import CompactNopert231.Cert112
public import CompactNopert231.Cert113
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The certificate

Each fit is the identity or in one of the `regions`. The files `Cert1.lean`, … have the trees of boxes, cut into parts; here the parts are joined.

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

theorem cover_0_0 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 root :=
  (.split 0
    (.split 1
      (.split 2
        (.split 3
          (part_0_0_1 hV)
          (part_0_0_2 hV))
        (.split 3
          (part_0_0_3 hV)
          (part_0_0_4 hV)))
      (.split 2
        (.split 3
          (.split 4
            (.split 0
              (.split 1
                (part_0_0_5 hV)
                (part_0_0_6 hV))
              (.split 1
                (part_0_0_7 hV)
                (part_0_0_8 hV)))
            (.split 0
              (part_0_0_9 hV)
              (.split 1
                (.split 2
                  (part_0_0_10 hV)
                  (.split 3
                    (part_0_0_11 hV)
                    (.split 4
                      (.split 0
                        (part_0_0_12 hV)
                        (.split 2
                          (part_0_0_13 hV)
                          (.split 4
                            (.split 2
                              (part_0_0_14 hV)
                              (.split 3
                                (part_0_0_15 hV)
                                (.split 4
                                  (.split 2
                                    (part_0_0_16 hV)
                                    (.split 0
                                      (.split 3
                                        (part_0_0_17 hV)
                                        (.split 4
                                          (.split 1
                                            (part_0_0_18 hV)
                                            (.split 3
                                              (part_0_0_19 hV)
                                              (.split 1
                                                (part_0_0_20 hV)
                                                (part_0_0_21 hV))))
                                          (part_0_0_22 hV)))
                                      (part_0_0_23 hV)))
                                  (part_0_0_24 hV))))
                            (part_0_0_25 hV))))
                      (part_0_0_26 hV))))
                (.split 2
                  (part_0_0_27 hV)
                  (.split 3
                    (part_0_0_28 hV)
                    (.split 4
                      (.split 0
                        (part_0_0_29 hV)
                        (.split 2
                          (part_0_0_30 hV)
                          (.split 4
                            (.split 4
                              (.split 2
                                (part_0_0_31 hV)
                                (.split 3
                                  (part_0_0_32 hV)
                                  (.split 4
                                    (part_0_0_33 hV)
                                    (part_0_0_34 hV))))
                              (part_0_0_35 hV))
                            (part_0_0_36 hV))))
                      (part_0_0_37 hV)))))))
          (.split 4
            (.split 0
              (part_0_0_38 hV)
              (part_0_0_39 hV))
            (.split 0
              (part_0_0_40 hV)
              (.split 1
                (part_0_0_41 hV)
                (part_0_0_42 hV)))))
        (.split 3
          (.split 4
            (.split 0
              (part_0_0_43 hV)
              (.split 1
                (.split 2
                  (.split 3
                    (part_0_0_44 hV)
                    (.split 4
                      (part_0_0_45 hV)
                      (.split 0
                        (part_0_0_46 hV)
                        (part_0_0_47 hV))))
                  (part_0_0_48 hV))
                (.split 2
                  (.split 3
                    (part_0_0_49 hV)
                    (.split 4
                      (part_0_0_50 hV)
                      (.split 0
                        (part_0_0_51 hV)
                        (part_0_0_52 hV))))
                  (part_0_0_53 hV))))
            (.split 0
              (part_0_0_54 hV)
              (.split 1
                (part_0_0_55 hV)
                (part_0_0_56 hV))))
          (.split 4
            (.split 0
              (part_0_0_57 hV)
              (.split 1
                (part_0_0_58 hV)
                (part_0_0_59 hV)))
            (.split 0
              (part_0_0_60 hV)
              (part_0_0_61 hV))))))
    (.split 1
      (.split 2
        (.split 3
          (part_0_0_62 hV)
          (.split 4
            (part_0_0_63 hV)
            (part_0_0_64 hV)))
        (.split 3
          (part_0_0_65 hV)
          (part_0_0_66 hV)))
      (.split 2
        (.split 3
          (.split 4
            (.split 0
              (.split 1
                (part_0_0_67 hV)
                (part_0_0_68 hV))
              (part_0_0_69 hV))
            (.split 0
              (.split 1
                (.split 2
                  (part_0_0_70 hV)
                  (.split 3
                    (part_0_0_71 hV)
                    (.split 4
                      (.split 0
                        (part_0_0_72 hV)
                        (part_0_0_73 hV))
                      (part_0_0_74 hV))))
                (.split 2
                  (part_0_0_75 hV)
                  (part_0_0_76 hV)))
              (part_0_0_77 hV)))
          (.split 4
            (.split 0
              (part_0_0_78 hV)
              (part_0_0_79 hV))
            (.split 0
              (.split 1
                (part_0_0_80 hV)
                (part_0_0_81 hV))
              (part_0_0_82 hV))))
        (.split 3
          (.split 4
            (.split 0
              (.split 1
                (.split 2
                  (.split 3
                    (part_0_0_83 hV)
                    (.split 4
                      (part_0_0_84 hV)
                      (.split 0
                        (.split 2
                          (.split 4
                            (part_0_0_85 hV)
                            (.split 2
                              (.split 4
                                (part_0_0_86 hV)
                                (.split 3
                                  (part_0_0_87 hV)
                                  (.split 2
                                    (.split 0
                                      (part_0_0_88 hV)
                                      (.split 4
                                        (part_0_0_89 hV)
                                        (.split 3
                                          (part_0_0_90 hV)
                                          (.split 3
                                            (part_0_0_91 hV)
                                            (.split 1
                                              (part_0_0_92 hV)
                                              (.split 2
                                                (.split 3
                                                  (part_0_0_93 hV)
                                                  (.split 1
                                                    (.split 4
                                                      (part_0_0_94 hV)
                                                      (.split 2
                                                        (.split 3
                                                          (part_0_0_95 hV)
                                                          (.split 4
                                                            (part_0_0_96 hV)
                                                            (.split 0
                                                              (part_0_0_97 hV)
                                                              (.split 1
                                                                (part_0_0_98 hV)
                                                                (.split 2
                                                                  (.split 3
                                                                    (part_0_0_99 hV)
                                                                    (.split 4
                                                                      (part_0_0_100 hV)
                                                                      (.split 0
                                                                        (.split 1
                                                                          (part_0_0_101 hV)
                                                                          (.split 2
                                                                            (.split 3
                                                                              (part_0_0_102 hV)
                                                                              (.split 4
                                                                                (part_0_0_103 hV)
                                                                                (.split 0
                                                                                  (part_0_0_104 hV)
                                                                                  (.split 1
                                                                                    (part_0_0_105 hV)
                                                                                    (.split 2
                                                                                      (.split 3
                                                                                        (part_0_0_106 hV)
                                                                                        (.split 4
                                                                                          (part_0_0_107 hV)
                                                                                          (.split 0
                                                                                            (part_0_0_108 hV)
                                                                                            (part_0_0_109 hV))))
                                                                                      (part_0_0_110 hV))))))
                                                                            (part_0_0_111 hV)))
                                                                        (.split 0
                                                                          (.split 1
                                                                            (part_0_0_112 hV)
                                                                            (.split 3
                                                                              (part_0_0_113 hV)
                                                                              (.split 2
                                                                                (.split 4
                                                                                  (part_0_0_114 hV)
                                                                                  (.split 1
                                                                                    (.split 2
                                                                                      (.split 3
                                                                                        (part_0_0_115 hV)
                                                                                        (.split 4
                                                                                          (part_0_0_116 hV)
                                                                                          (.split 0
                                                                                            (part_0_0_117 hV)
                                                                                            (part_0_0_118 hV))))
                                                                                      (part_0_0_119 hV))
                                                                                    (.split 0
                                                                                      (.split 2
                                                                                        (.split 3
                                                                                          (part_0_0_120 hV)
                                                                                          (.split 4
                                                                                            (part_0_0_121 hV)
                                                                                            (.split 0
                                                                                              (.split 1
                                                                                                (part_0_0_122 hV)
                                                                                                (.split 2
                                                                                                  (.split 3
                                                                                                    (part_0_0_123 hV)
                                                                                                    (.split 4
                                                                                                      (part_0_0_124 hV)
                                                                                                      (.split 1
                                                                                                        (part_0_0_125 hV)
                                                                                                        (.split 2
                                                                                                          (.split 3
                                                                                                            (part_0_0_126 hV)
                                                                                                            (.split 4
                                                                                                              (part_0_0_127 hV)
                                                                                                              (.split 0
                                                                                                                (part_0_0_128 hV)
                                                                                                                (.split 1
                                                                                                                  (part_0_0_129 hV)
                                                                                                                  (.split 2
                                                                                                                    (.split 3
                                                                                                                      (part_0_0_130 hV)
                                                                                                                      (.split 4
                                                                                                                        (part_0_0_131 hV)
                                                                                                                        (.split 0
                                                                                                                          (part_0_0_132 hV)
                                                                                                                          (.split 0
                                                                                                                            (part_0_0_133 hV)
                                                                                                                            (part_0_0_134 hV)))))
                                                                                                                    (part_0_0_135 hV))))))
                                                                                                          (part_0_0_136 hV)))))
                                                                                                  (part_0_0_137 hV)))
                                                                                              (.split 1
                                                                                                (.split 2
                                                                                                  (.split 3
                                                                                                    (part_0_0_138 hV)
                                                                                                    (.split 4
                                                                                                      (part_0_0_139 hV)
                                                                                                      (.split 1
                                                                                                        (part_0_0_140 hV)
                                                                                                        (part_0_0_141 hV))))
                                                                                                  (part_0_0_142 hV))
                                                                                                (.split 0
                                                                                                  (.split 3
                                                                                                    (part_0_0_143 hV)
                                                                                                    (.split 2
                                                                                                      (.split 4
                                                                                                        (part_0_0_144 hV)
                                                                                                        (.split 1
                                                                                                          (.split 2
                                                                                                            (.split 3
                                                                                                              (part_0_0_145 hV)
                                                                                                              (.split 4
                                                                                                                (part_0_0_146 hV)
                                                                                                                (.split 0
                                                                                                                  (part_0_0_147 hV)
                                                                                                                  (part_0_0_148 hV))))
                                                                                                            (part_0_0_149 hV))
                                                                                                          (part_0_0_150 hV)))
                                                                                                      (part_0_0_151 hV)))
                                                                                                  (part_0_0_152 hV))))))
                                                                                        (part_0_0_153 hV))
                                                                                      (part_0_0_154 hV))))
                                                                                (part_0_0_155 hV))))
                                                                          (part_0_0_156 hV)))))
                                                                  (part_0_0_157 hV))))))
                                                        (part_0_0_158 hV)))
                                                    (.split 4
                                                      (part_0_0_159 hV)
                                                      (.split 3
                                                        (part_0_0_160 hV)
                                                        (.split 2
                                                          (.split 0
                                                            (.split 0
                                                              (part_0_0_161 hV)
                                                              (part_0_0_162 hV))
                                                            (.split 4
                                                              (part_0_0_163 hV)
                                                              (.split 1
                                                                (.split 3
                                                                  (part_0_0_164 hV)
                                                                  (.split 2
                                                                    (.split 4
                                                                      (part_0_0_165 hV)
                                                                      (.split 1
                                                                        (.split 0
                                                                          (.split 3
                                                                            (part_0_0_166 hV)
                                                                            (.split 2
                                                                              (.split 4
                                                                                (part_0_0_167 hV)
                                                                                (.split 0
                                                                                  (part_0_0_168 hV)
                                                                                  (.split 1
                                                                                    (.split 2
                                                                                      (.split 3
                                                                                        (part_0_0_169 hV)
                                                                                        (.split 4
                                                                                          (part_0_0_170 hV)
                                                                                          (.split 0
                                                                                            (part_0_0_171 hV)
                                                                                            (.split 1
                                                                                              (part_0_0_172 hV)
                                                                                              (.split 3
                                                                                                (part_0_0_173 hV)
                                                                                                (.split 2
                                                                                                  (.split 4
                                                                                                    (part_0_0_174 hV)
                                                                                                    (part_0_0_175 hV))
                                                                                                  (part_0_0_176 hV)))))))
                                                                                      (part_0_0_177 hV))
                                                                                    (.split 3
                                                                                      (part_0_0_178 hV)
                                                                                      (.split 2
                                                                                        (.split 4
                                                                                          (part_0_0_179 hV)
                                                                                          (.split 0
                                                                                            (part_0_0_180 hV)
                                                                                            (.split 1
                                                                                              (.split 3
                                                                                                (part_0_0_181 hV)
                                                                                                (.split 4
                                                                                                  (part_0_0_182 hV)
                                                                                                  (part_0_0_183 hV)))
                                                                                              (part_0_0_184 hV))))
                                                                                        (part_0_0_185 hV))))))
                                                                              (part_0_0_186 hV)))
                                                                          (.split 1
                                                                            (.split 0
                                                                              (.split 4
                                                                                (part_0_0_187 hV)
                                                                                (.split 0
                                                                                  (.split 0
                                                                                    (.split 3
                                                                                      (part_0_0_188 hV)
                                                                                      (.split 2
                                                                                        (.split 2
                                                                                          (.split 3
                                                                                            (part_0_0_189 hV)
                                                                                            (.split 4
                                                                                              (part_0_0_190 hV)
                                                                                              (.split 1
                                                                                                (.split 2
                                                                                                  (.split 3
                                                                                                    (part_0_0_191 hV)
                                                                                                    (.split 4
                                                                                                      (part_0_0_192 hV)
                                                                                                      (.split 1
                                                                                                        (.split 2
                                                                                                          (.split 3
                                                                                                            (part_0_0_193 hV)
                                                                                                            (.split 4
                                                                                                              (part_0_0_194 hV)
                                                                                                              (.split 0
                                                                                                                (part_0_0_195 hV)
                                                                                                                (.split 1
                                                                                                                  (.split 2
                                                                                                                    (.split 3
                                                                                                                      (part_0_0_196 hV)
                                                                                                                      (.split 4
                                                                                                                        (part_0_0_197 hV)
                                                                                                                        (.split 0
                                                                                                                          (part_0_0_198 hV)
                                                                                                                          (.split 1
                                                                                                                            (part_0_0_199 hV)
                                                                                                                            (part_0_0_200 hV)))))
                                                                                                                    (part_0_0_201 hV))
                                                                                                                  (.split 2
                                                                                                                    (.split 3
                                                                                                                      (part_0_0_202 hV)
                                                                                                                      (.split 4
                                                                                                                        (part_0_0_203 hV)
                                                                                                                        (.split 0
                                                                                                                          (.split 1
                                                                                                                            (part_0_0_204 hV)
                                                                                                                            (part_0_0_205 hV))
                                                                                                                          (part_0_0_206 hV))))
                                                                                                                    (part_0_0_207 hV))))))
                                                                                                          (part_0_0_208 hV))
                                                                                                        (.split 2
                                                                                                          (.split 3
                                                                                                            (part_0_0_209 hV)
                                                                                                            (.split 4
                                                                                                              (part_0_0_210 hV)
                                                                                                              (.split 0
                                                                                                                (part_0_0_211 hV)
                                                                                                                (part_0_0_212 hV))))
                                                                                                          (part_0_0_213 hV)))))
                                                                                                  (part_0_0_214 hV))
                                                                                                (.split 0
                                                                                                  (.split 2
                                                                                                    (.split 3
                                                                                                      (part_0_0_215 hV)
                                                                                                      (.split 4
                                                                                                        (part_0_0_216 hV)
                                                                                                        (.split 1
                                                                                                          (.split 2
                                                                                                            (.split 3
                                                                                                              (part_0_0_217 hV)
                                                                                                              (.split 4
                                                                                                                (part_0_0_218 hV)
                                                                                                                (part_0_0_219 hV)))
                                                                                                            (part_0_0_220 hV))
                                                                                                          (part_0_0_221 hV))))
                                                                                                    (part_0_0_222 hV))
                                                                                                  (part_0_0_223 hV)))))
                                                                                          (part_0_0_224 hV))
                                                                                        (part_0_0_225 hV)))
                                                                                    (part_0_0_226 hV))
                                                                                  (part_0_0_227 hV)))
                                                                              (part_0_0_228 hV))
                                                                            (part_0_0_229 hV)))
                                                                        (.split 0
                                                                          (.split 3
                                                                            (part_0_0_230 hV)
                                                                            (.split 2
                                                                              (.split 4
                                                                                (part_0_0_231 hV)
                                                                                (.split 1
                                                                                  (.split 0
                                                                                    (part_0_0_232 hV)
                                                                                    (.split 3
                                                                                      (part_0_0_233 hV)
                                                                                      (.split 2
                                                                                        (.split 4
                                                                                          (part_0_0_234 hV)
                                                                                          (.split 1
                                                                                            (part_0_0_235 hV)
                                                                                            (part_0_0_236 hV)))
                                                                                        (part_0_0_237 hV))))
                                                                                  (.split 0
                                                                                    (part_0_0_238 hV)
                                                                                    (part_0_0_239 hV))))
                                                                              (part_0_0_240 hV)))
                                                                          (part_0_0_241 hV))))
                                                                    (part_0_0_242 hV)))
                                                                (.split 0
                                                                  (.split 2
                                                                    (.split 3
                                                                      (part_0_0_243 hV)
                                                                      (.split 4
                                                                        (part_0_0_244 hV)
                                                                        (.split 1
                                                                          (.split 3
                                                                            (part_0_0_245 hV)
                                                                            (.split 2
                                                                              (.split 0
                                                                                (.split 4
                                                                                  (part_0_0_246 hV)
                                                                                  (.split 1
                                                                                    (part_0_0_247 hV)
                                                                                    (part_0_0_248 hV)))
                                                                                (part_0_0_249 hV))
                                                                              (part_0_0_250 hV)))
                                                                          (part_0_0_251 hV))))
                                                                    (part_0_0_252 hV))
                                                                  (part_0_0_253 hV)))))
                                                          (part_0_0_254 hV))))))
                                                (part_0_0_255 hV)))))))
                                    (part_0_0_256 hV))))
                              (part_0_0_257 hV)))
                          (part_0_0_258 hV))
                        (part_0_0_259 hV))))
                  (part_0_0_260 hV))
                (.split 2
                  (.split 3
                    (part_0_0_261 hV)
                    (part_0_0_262 hV))
                  (part_0_0_263 hV)))
              (.split 1
                (part_0_0_264 hV)
                (part_0_0_265 hV)))
            (.split 0
              (.split 1
                (.split 2
                  (.split 3
                    (part_0_0_266 hV)
                    (part_0_0_267 hV))
                  (part_0_0_268 hV))
                (part_0_0_269 hV))
              (part_0_0_270 hV)))
          (.split 4
            (.split 0
              (.split 1
                (part_0_0_271 hV)
                (part_0_0_272 hV))
              (part_0_0_273 hV))
            (.split 0
              (.split 1
                (part_0_0_274 hV)
                (part_0_0_275 hV))
              (part_0_0_276 hV)))))))

theorem cover_0_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 1 root :=
  (.split 0
    (.split 1
      (.split 2
        (part_0_1_1 hV)
        (part_0_1_2 hV))
      (.split 2
        (.split 3
          (.split 4
            (.split 0
              (part_0_1_3 hV)
              (part_0_1_4 hV))
            (.split 0
              (part_0_1_5 hV)
              (part_0_1_6 hV)))
          (.split 4
            (part_0_1_7 hV)
            (part_0_1_8 hV)))
        (.split 3
          (.split 4
            (.split 0
              (part_0_1_9 hV)
              (part_0_1_10 hV))
            (.split 0
              (part_0_1_11 hV)
              (part_0_1_12 hV)))
          (.split 4
            (.split 0
              (part_0_1_13 hV)
              (part_0_1_14 hV))
            (.split 0
              (part_0_1_15 hV)
              (part_0_1_16 hV))))))
    (.split 1
      (.split 2
        (part_0_1_17 hV)
        (part_0_1_18 hV))
      (.split 2
        (.split 3
          (.split 4
            (.split 0
              (part_0_1_19 hV)
              (part_0_1_20 hV))
            (.split 0
              (part_0_1_21 hV)
              (part_0_1_22 hV)))
          (.split 4
            (.split 0
              (part_0_1_23 hV)
              (part_0_1_24 hV))
            (.split 0
              (part_0_1_25 hV)
              (part_0_1_26 hV))))
        (.split 3
          (.split 4
            (part_0_1_27 hV)
            (.split 0
              (part_0_1_28 hV)
              (part_0_1_29 hV)))
          (.split 4
            (.split 0
              (.split 1
                (part_0_1_30 hV)
                (part_0_1_31 hV))
              (part_0_1_32 hV))
            (.split 0
              (part_0_1_33 hV)
              (part_0_1_34 hV)))))))

theorem cover_0_2 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 2 root :=
  (.split 0
    (.split 1
      (.split 2
        (part_0_2_1 hV)
        (part_0_2_2 hV))
      (.split 2
        (.split 3
          (.split 4
            (part_0_2_3 hV)
            (part_0_2_4 hV))
          (.split 4
            (part_0_2_5 hV)
            (.split 0
              (part_0_2_6 hV)
              (part_0_2_7 hV))))
        (.split 3
          (.split 4
            (part_0_2_8 hV)
            (part_0_2_9 hV))
          (.split 4
            (part_0_2_10 hV)
            (part_0_2_11 hV)))))
    (.split 1
      (.split 2
        (part_0_2_12 hV)
        (part_0_2_13 hV))
      (.split 2
        (.split 3
          (.split 4
            (part_0_2_14 hV)
            (part_0_2_15 hV))
          (.split 4
            (part_0_2_16 hV)
            (part_0_2_17 hV)))
        (.split 3
          (.split 4
            (part_0_2_18 hV)
            (.split 0
              (part_0_2_19 hV)
              (part_0_2_20 hV)))
          (.split 4
            (part_0_2_21 hV)
            (part_0_2_22 hV))))))

theorem cover_0_3 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 3 root :=
  (part_0_3_1 hV)

theorem cover_1_0 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 1) (.c5 1) regions 0 root :=
  (part_1_0_1 hV)

theorem cover_1_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 1) (.c5 1) regions 1 root :=
  (part_1_1_1 hV)

theorem cover_1_2 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 1) (.c5 1) regions 2 root :=
  (part_1_2_1 hV)

theorem cover_1_3 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 1) (.c5 1) regions 3 root :=
  (part_1_3_1 hV)

theorem cover_2_0 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 root :=
  (.split 0
    (.split 1
      (.split 2
        (.split 3
          (part_2_0_1 hV)
          (part_2_0_2 hV))
        (.split 3
          (part_2_0_3 hV)
          (part_2_0_4 hV)))
      (.split 2
        (.split 3
          (part_2_0_5 hV)
          (part_2_0_6 hV))
        (.split 3
          (part_2_0_7 hV)
          (part_2_0_8 hV))))
    (.split 1
      (.split 2
        (.split 3
          (.split 4
            (.split 0
              (.split 1
                (part_2_0_9 hV)
                (.split 2
                  (part_2_0_10 hV)
                  (.split 3
                    (part_2_0_11 hV)
                    (part_2_0_12 hV))))
              (.split 1
                (part_2_0_13 hV)
                (.split 2
                  (part_2_0_14 hV)
                  (.split 3
                    (part_2_0_15 hV)
                    (part_2_0_16 hV)))))
            (.split 0
              (.split 1
                (part_2_0_17 hV)
                (.split 2
                  (part_2_0_18 hV)
                  (.split 3
                    (part_2_0_19 hV)
                    (part_2_0_20 hV))))
              (.split 1
                (part_2_0_21 hV)
                (part_2_0_22 hV))))
          (.split 4
            (.split 0
              (.split 1
                (part_2_0_23 hV)
                (.split 2
                  (part_2_0_24 hV)
                  (.split 3
                    (.split 4
                      (part_2_0_25 hV)
                      (part_2_0_26 hV))
                    (part_2_0_27 hV))))
              (.split 1
                (part_2_0_28 hV)
                (.split 2
                  (part_2_0_29 hV)
                  (.split 3
                    (.split 4
                      (part_2_0_30 hV)
                      (.split 0
                        (part_2_0_31 hV)
                        (part_2_0_32 hV)))
                    (part_2_0_33 hV)))))
            (.split 0
              (.split 1
                (part_2_0_34 hV)
                (.split 2
                  (part_2_0_35 hV)
                  (.split 3
                    (part_2_0_36 hV)
                    (part_2_0_37 hV))))
              (.split 1
                (part_2_0_38 hV)
                (part_2_0_39 hV)))))
        (.split 3
          (.split 4
            (.split 0
              (.split 1
                (part_2_0_40 hV)
                (.split 2
                  (.split 3
                    (part_2_0_41 hV)
                    (.split 4
                      (part_2_0_42 hV)
                      (part_2_0_43 hV)))
                  (part_2_0_44 hV)))
              (.split 1
                (part_2_0_45 hV)
                (.split 2
                  (.split 3
                    (part_2_0_46 hV)
                    (.split 4
                      (part_2_0_47 hV)
                      (part_2_0_48 hV)))
                  (part_2_0_49 hV))))
            (.split 0
              (.split 1
                (part_2_0_50 hV)
                (.split 2
                  (.split 3
                    (part_2_0_51 hV)
                    (.split 4
                      (part_2_0_52 hV)
                      (part_2_0_53 hV)))
                  (part_2_0_54 hV)))
              (.split 1
                (part_2_0_55 hV)
                (part_2_0_56 hV))))
          (.split 4
            (.split 0
              (.split 1
                (part_2_0_57 hV)
                (.split 2
                  (.split 3
                    (part_2_0_58 hV)
                    (part_2_0_59 hV))
                  (part_2_0_60 hV)))
              (.split 1
                (part_2_0_61 hV)
                (part_2_0_62 hV)))
            (.split 0
              (.split 1
                (part_2_0_63 hV)
                (.split 2
                  (.split 3
                    (part_2_0_64 hV)
                    (part_2_0_65 hV))
                  (part_2_0_66 hV)))
              (.split 1
                (part_2_0_67 hV)
                (part_2_0_68 hV))))))
      (.split 2
        (.split 3
          (.split 4
            (.split 0
              (.split 1
                (.split 2
                  (part_2_0_69 hV)
                  (.split 3
                    (part_2_0_70 hV)
                    (part_2_0_71 hV)))
                (part_2_0_72 hV))
              (.split 1
                (part_2_0_73 hV)
                (part_2_0_74 hV)))
            (.split 0
              (.split 1
                (.split 2
                  (part_2_0_75 hV)
                  (.split 3
                    (part_2_0_76 hV)
                    (part_2_0_77 hV)))
                (part_2_0_78 hV))
              (.split 1
                (part_2_0_79 hV)
                (part_2_0_80 hV))))
          (.split 4
            (.split 0
              (.split 1
                (.split 2
                  (part_2_0_81 hV)
                  (.split 3
                    (.split 4
                      (part_2_0_82 hV)
                      (part_2_0_83 hV))
                    (part_2_0_84 hV)))
                (part_2_0_85 hV))
              (.split 1
                (.split 2
                  (part_2_0_86 hV)
                  (.split 3
                    (part_2_0_87 hV)
                    (part_2_0_88 hV)))
                (part_2_0_89 hV)))
            (.split 0
              (.split 1
                (.split 2
                  (part_2_0_90 hV)
                  (.split 3
                    (part_2_0_91 hV)
                    (part_2_0_92 hV)))
                (part_2_0_93 hV))
              (.split 1
                (.split 2
                  (part_2_0_94 hV)
                  (.split 3
                    (part_2_0_95 hV)
                    (part_2_0_96 hV)))
                (part_2_0_97 hV)))))
        (.split 3
          (.split 4
            (.split 0
              (.split 1
                (.split 2
                  (.split 3
                    (part_2_0_98 hV)
                    (.split 4
                      (part_2_0_99 hV)
                      (part_2_0_100 hV)))
                  (part_2_0_101 hV))
                (part_2_0_102 hV))
              (.split 1
                (.split 2
                  (.split 3
                    (part_2_0_103 hV)
                    (.split 4
                      (part_2_0_104 hV)
                      (part_2_0_105 hV)))
                  (part_2_0_106 hV))
                (part_2_0_107 hV)))
            (.split 0
              (.split 1
                (.split 2
                  (.split 3
                    (part_2_0_108 hV)
                    (part_2_0_109 hV))
                  (part_2_0_110 hV))
                (part_2_0_111 hV))
              (.split 1
                (part_2_0_112 hV)
                (part_2_0_113 hV))))
          (.split 4
            (.split 0
              (.split 1
                (.split 2
                  (.split 3
                    (part_2_0_114 hV)
                    (part_2_0_115 hV))
                  (part_2_0_116 hV))
                (part_2_0_117 hV))
              (.split 1
                (.split 2
                  (.split 3
                    (part_2_0_118 hV)
                    (part_2_0_119 hV))
                  (part_2_0_120 hV))
                (part_2_0_121 hV)))
            (.split 0
              (.split 1
                (.split 2
                  (.split 3
                    (part_2_0_122 hV)
                    (part_2_0_123 hV))
                  (part_2_0_124 hV))
                (part_2_0_125 hV))
              (.split 1
                (part_2_0_126 hV)
                (part_2_0_127 hV))))))))

theorem cover_2_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 1 root :=
  (part_2_1_1 hV)

theorem cover_2_2 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 root :=
  (.split 0
    (.split 1
      (.split 2
        (part_2_2_1 hV)
        (part_2_2_2 hV))
      (.split 2
        (part_2_2_3 hV)
        (part_2_2_4 hV)))
    (.split 1
      (.split 2
        (.split 3
          (.split 4
            (.split 0
              (part_2_2_5 hV)
              (part_2_2_6 hV))
            (.split 0
              (part_2_2_7 hV)
              (part_2_2_8 hV)))
          (.split 4
            (.split 0
              (part_2_2_9 hV)
              (.split 1
                (part_2_2_10 hV)
                (part_2_2_11 hV)))
            (.split 0
              (part_2_2_12 hV)
              (part_2_2_13 hV))))
        (.split 3
          (.split 4
            (.split 0
              (part_2_2_14 hV)
              (.split 1
                (part_2_2_15 hV)
                (part_2_2_16 hV)))
            (.split 0
              (part_2_2_17 hV)
              (part_2_2_18 hV)))
          (.split 4
            (.split 0
              (part_2_2_19 hV)
              (part_2_2_20 hV))
            (.split 0
              (part_2_2_21 hV)
              (.split 1
                (part_2_2_22 hV)
                (.split 2
                  (.split 3
                    (part_2_2_23 hV)
                    (part_2_2_24 hV))
                  (part_2_2_25 hV)))))))
      (.split 2
        (.split 3
          (.split 4
            (.split 0
              (part_2_2_26 hV)
              (part_2_2_27 hV))
            (.split 0
              (part_2_2_28 hV)
              (part_2_2_29 hV)))
          (.split 4
            (.split 0
              (part_2_2_30 hV)
              (part_2_2_31 hV))
            (.split 0
              (part_2_2_32 hV)
              (part_2_2_33 hV))))
        (.split 3
          (.split 4
            (.split 0
              (part_2_2_34 hV)
              (part_2_2_35 hV))
            (.split 0
              (part_2_2_36 hV)
              (.split 1
                (part_2_2_37 hV)
                (part_2_2_38 hV))))
          (.split 4
            (.split 0
              (part_2_2_39 hV)
              (part_2_2_40 hV))
            (.split 0
              (part_2_2_41 hV)
              (.split 1
                (.split 2
                  (.split 3
                    (part_2_2_42 hV)
                    (part_2_2_43 hV))
                  (part_2_2_44 hV))
                (part_2_2_45 hV))))))))

theorem cover_2_3 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 root :=
  (.split 0
    (.split 1
      (.split 2
        (part_2_3_1 hV)
        (part_2_3_2 hV))
      (.split 2
        (part_2_3_3 hV)
        (part_2_3_4 hV)))
    (.split 1
      (.split 2
        (.split 3
          (.split 4
            (.split 0
              (part_2_3_5 hV)
              (part_2_3_6 hV))
            (.split 0
              (part_2_3_7 hV)
              (part_2_3_8 hV)))
          (.split 4
            (.split 0
              (part_2_3_9 hV)
              (part_2_3_10 hV))
            (.split 0
              (.split 1
                (part_2_3_11 hV)
                (.split 2
                  (part_2_3_12 hV)
                  (.split 3
                    (part_2_3_13 hV)
                    (part_2_3_14 hV))))
              (.split 1
                (part_2_3_15 hV)
                (.split 2
                  (part_2_3_16 hV)
                  (.split 3
                    (part_2_3_17 hV)
                    (part_2_3_18 hV)))))))
        (.split 3
          (.split 4
            (.split 0
              (part_2_3_19 hV)
              (part_2_3_20 hV))
            (.split 0
              (part_2_3_21 hV)
              (part_2_3_22 hV)))
          (.split 4
            (.split 0
              (part_2_3_23 hV)
              (part_2_3_24 hV))
            (part_2_3_25 hV))))
      (.split 2
        (.split 3
          (.split 4
            (.split 0
              (part_2_3_26 hV)
              (part_2_3_27 hV))
            (.split 0
              (part_2_3_28 hV)
              (.split 1
                (part_2_3_29 hV)
                (part_2_3_30 hV))))
          (.split 4
            (.split 0
              (part_2_3_31 hV)
              (part_2_3_32 hV))
            (.split 0
              (part_2_3_33 hV)
              (part_2_3_34 hV))))
        (.split 3
          (.split 4
            (.split 0
              (part_2_3_35 hV)
              (part_2_3_36 hV))
            (.split 0
              (part_2_3_37 hV)
              (.split 1
                (part_2_3_38 hV)
                (part_2_3_39 hV))))
          (.split 4
            (.split 0
              (part_2_3_40 hV)
              (part_2_3_41 hV))
            (.split 0
              (part_2_3_42 hV)
              (part_2_3_43 hV)))))))

/-- **All root boxes are covered.** -/
theorem covered {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : ∀ i : Fin 3, ∀ c < 4, Covered (fun j => V j ∘ shift i) (.c5 i) regions c root := by
  intro i c hc
  fin_cases i <;> interval_cases c
  exacts [cover_0_0 hV, cover_0_1 hV, cover_0_2 hV, cover_0_3 hV, cover_1_0 hV, cover_1_1 hV, cover_1_2 hV, cover_1_3 hV, cover_2_0 hV, cover_2_1 hV, cover_2_2 hV, cover_2_3 hV]

end CompactNopert231

end
