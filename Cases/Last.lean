import Cases.Cov
import Cases.J1_1
import Cases.J1_2
import Cases.J1_5
import Cases.J1_6
import Cases.J1_7
import Cases.J1_8
import Cases.J1_9
import Cases.J1_11
import Cases.J1_12
import Cases.J1_13
import Cases.J1_14
import Cases.J1_15
import Cases.J1_16
import Cases.J1_17
import Cases.J1_18
import Cases.J1_19
import Cases.J1_20
import Cases.J1_21
import Cases.J1_22
import Cases.J1_23
import Cases.J1_24
import Cases.J1_25
import Cases.J1_26
import Cases.J1_27
import Cases.J1_28
import Cases.J1_29
import Cases.J1_30
import Cases.J1_400
import Cases.J1_500
import Cases.J1_501
import Cases.J1_502
import Cases.J1_1100
import Cases.J1_11020100
import Cases.J1_11020101
import Cases.J1_11020200
import Cases.J1_11020300
import Cases.J1_11020301
import Cases.J1_11020400
import Cases.J1_11020401
import Cases.J1_11020402
import Cases.J1_11020403
import Cases.J1_11020404
import Cases.J1_402010100
import Cases.J1_402010200
import Cases.J1_504030100
import Cases.J1_504030300
import Cases.J1_504050100
import Cases.J1_504050101
import Cases.J1_504050102
import Cases.J1_504050200
import Cases.J1_504050300
import Cases.J1_504050301
import Cases.J1_504050303
import Cases.J1_504050400
import Cases.J1_504050500
import Cases.J1_504050501
import Cases.J1_504050502
import Cases.J1_504050503
import Cases.J1_10101010100
import Cases.J1_10101010101
import Cases.J1_50403020100
import Cases.J1_50403020101
import Cases.J1_50405030300
import Cases.J1_50405030301
import Cases.J1_50405030302
import Cases.J1_5040101010100
import Cases.J1_5040101020100
import Cases.J1_5040101020200
import Cases.J1_5040102010100
import Cases.J1_5040102010101
import Cases.J1_5040102020100
import Cases.J1_5040102020101
import Cases.J1_5040102020102
import Cases.J1_5040102020103
import Cases.J1_5040201010100
import Cases.J1_5040201010200
import Cases.J1_50404010101010100
import Cases.J1_50404010101010101
import Cases.X0
import Cases.X1
import Cases.X2
import Cases.X3
import Cases.X4
import Cases.X5
import Cases.X6
import Cases.X7
import Cases.X8
import Cases.X9
import Cases.X10
import Cases.X11
import Cases.X12
import Cases.X13
import Cases.X14
import Cases.X15
import Cases.X16
import Cases.X17
import Cases.X18
import Cases.X19
import Cases.X20
import Cases.X21
import Cases.X22
import AlmanacDefs
import K8.Bound
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem all1 : ∀ l ∈ [p1_1, p1_2, p1_5, p1_6, p1_7, p1_8, p1_9, p1_11, p1_12, p1_13, p1_14, p1_15, p1_16, p1_17, p1_18, p1_19, p1_20, p1_21, p1_22, p1_23, p1_24, p1_25, p1_26, p1_27, p1_28, p1_29, p1_30, p1_400, p1_500, p1_501, p1_502, p1_1100, p1_11020100, p1_11020101, p1_11020200, p1_11020300, p1_11020301, p1_11020400, p1_11020401, p1_11020402, p1_11020403, p1_11020404, p1_402010100, p1_402010200, p1_504030100, p1_504030300, p1_504050100, p1_504050101, p1_504050102, p1_504050200, p1_504050300, p1_504050301, p1_504050303, p1_504050400, p1_504050500, p1_504050501, p1_504050502, p1_504050503, p1_10101010100, p1_10101010101, p1_50403020100, p1_50403020101, p1_50405030300, p1_50405030301, p1_50405030302, p1_5040101010100, p1_5040101020100, p1_5040101020200, p1_5040102010100, p1_5040102010101, p1_5040102020100, p1_5040102020101, p1_5040102020102, p1_5040102020103, p1_5040201010100, p1_5040201010200, p1_50404010101010100, p1_50404010101010101, px1_15, px1_9, px1_6, px1_201, px1_60, px1_162, px1_214, px1_229, px1_50, px1_255, px1_115, px1_166, px1_4, px1_211, px1_139, px1_241, px1_92, px1_33, px1_244, px1_117, px1_204, px1_188, px1_238, px1_87, px1_1, px1_69, px1_64, px1_56, px1_196, px1_59, px1_151, px1_95, px1_179, px1_70, px1_205, px1_104, px1_110, px1_170, px1_63, px1_226, px1_72, px1_134, px1_231, px1_143, px1_135, px1_237, px1_129, px1_86, px1_187, px1_130, px1_16, px1_178, px1_55, px1_250, px1_124, px1_88, px1_114, px1_103, px1_54, px1_189, px1_203, px1_120, px1_144, px1_2, px1_32, px1_141, px1_152, px1_225, px1_245, px1_111, px1_224, px1_84, px1_76, px1_77, px1_150, px1_105, px1_195, px1_172, px1_154, px1_61, px1_96, px1_10, px1_235, px1_8, px1_249, px1_49, px1_14, px1_5, px1_91, px1_108, px1_253, px1_12, px1_30, px1_199, px1_62, px1_58, px1_45, px1_251, px1_164, px1_113, px1_157, px1_149, px1_127, px1_174, px1_57, px1_230, px1_109, px1_168, px1_146, px1_132, px1_202, px1_53, px1_220, px1_26, px1_198, px1_116, px1_51, px1_210, px1_83, px1_160, px1_137, px1_42, px1_48, px1_35, px1_183, px1_140, px1_254, px1_159, px1_212, px1_85, px1_138, px1_177, px1_24, px1_158, px1_173, px1_119, px1_3, px1_191, px1_184, px1_176, px1_37, px1_73, px1_228, px1_34, px1_145, px1_193, px1_121, px1_90, px1_133, px1_41, px1_247, px1_38, px1_207, px1_7, px1_190, px1_68, px1_232, px1_239, px1_171, px1_66, px1_22, px1_222, px1_27, px1_40, px1_81, px1_136, px1_21, px1_100, px1_148, px1_218, px1_102, px1_71, px1_175, px1_208, px1_192, px1_240, px1_197, px1_200, px1_94, px1_44, px1_243, px1_47, px1_118, px1_11, px1_112, px1_213, px1_223, px1_99, px1_234, px1_20, px1_219, px1_156, px1_28, px1_248, px1_65, px1_46, px1_215, px1_39, px1_101, px1_181, px1_122, px1_167, px1_52, px1_123, px1_186, px1_185, px1_246, px1_216, px1_13, px1_89, px1_125, px1_209, px1_74, px1_180, px1_75, px1_153, px1_169, px1_194, px1_25, px1_128, px1_43, px1_236, px1_0, px1_23, px1_36, px1_97, px1_106, px1_206, px1_147, px1_182, px1_155, px1_18, px1_131, px1_165, px1_93, px1_217, px1_67, px1_79, px1_80, px1_161, px1_19, px1_163, px1_17, px1_221, px1_142, px1_233, px1_82, px1_227, px1_252, px1_31, px1_78, px1_107, px1_242, px1_98, px1_29, px1_126, px1_256], Dead 769 451 (fun k => 1 ≤ k) l := (fa_cons d1_1 (fa_cons d1_2 (fa_cons d1_5 (fa_cons d1_6 (fa_cons d1_7 (fa_cons d1_8 (fa_cons d1_9 (fa_cons d1_11 (fa_cons d1_12 (fa_cons d1_13 (fa_cons d1_14 (fa_cons d1_15 (fa_cons d1_16 (fa_cons d1_17 (fa_cons d1_18 (fa_cons d1_19 (fa_cons d1_20 (fa_cons d1_21 (fa_cons d1_22 (fa_cons d1_23 (fa_cons d1_24 (fa_cons d1_25 (fa_cons d1_26 (fa_cons d1_27 (fa_cons d1_28 (fa_cons d1_29 (fa_cons d1_30 (fa_cons d1_400 (fa_cons d1_500 (fa_cons d1_501 (fa_cons d1_502 (fa_cons d1_1100 (fa_cons d1_11020100 (fa_cons d1_11020101 (fa_cons d1_11020200 (fa_cons d1_11020300 (fa_cons d1_11020301 (fa_cons d1_11020400 (fa_cons d1_11020401 (fa_cons d1_11020402 (fa_cons d1_11020403 (fa_cons d1_11020404 (fa_cons d1_402010100 (fa_cons d1_402010200 (fa_cons d1_504030100 (fa_cons d1_504030300 (fa_cons d1_504050100 (fa_cons d1_504050101 (fa_cons d1_504050102 (fa_cons d1_504050200 (fa_cons d1_504050300 (fa_cons d1_504050301 (fa_cons d1_504050303 (fa_cons d1_504050400 (fa_cons d1_504050500 (fa_cons d1_504050501 (fa_cons d1_504050502 (fa_cons d1_504050503 (fa_cons d1_10101010100 (fa_cons d1_10101010101 (fa_cons d1_50403020100 (fa_cons d1_50403020101 (fa_cons d1_50405030300 (fa_cons d1_50405030301 (fa_cons d1_50405030302 (fa_cons d1_5040101010100 (fa_cons d1_5040101020100 (fa_cons d1_5040101020200 (fa_cons d1_5040102010100 (fa_cons d1_5040102010101 (fa_cons d1_5040102020100 (fa_cons d1_5040102020101 (fa_cons d1_5040102020102 (fa_cons d1_5040102020103 (fa_cons d1_5040201010100 (fa_cons d1_5040201010200 (fa_cons d1_50404010101010100 (fa_cons d1_50404010101010101 (fa_cons dx1_15 (fa_cons dx1_9 (fa_cons dx1_6 (fa_cons dx1_201 (fa_cons dx1_60 (fa_cons dx1_162 (fa_cons dx1_214 (fa_cons dx1_229 (fa_cons dx1_50 (fa_cons dx1_255 (fa_cons dx1_115 (fa_cons dx1_166 (fa_cons dx1_4 (fa_cons dx1_211 (fa_cons dx1_139 (fa_cons dx1_241 (fa_cons dx1_92 (fa_cons dx1_33 (fa_cons dx1_244 (fa_cons dx1_117 (fa_cons dx1_204 (fa_cons dx1_188 (fa_cons dx1_238 (fa_cons dx1_87 (fa_cons dx1_1 (fa_cons dx1_69 (fa_cons dx1_64 (fa_cons dx1_56 (fa_cons dx1_196 (fa_cons dx1_59 (fa_cons dx1_151 (fa_cons dx1_95 (fa_cons dx1_179 (fa_cons dx1_70 (fa_cons dx1_205 (fa_cons dx1_104 (fa_cons dx1_110 (fa_cons dx1_170 (fa_cons dx1_63 (fa_cons dx1_226 (fa_cons dx1_72 (fa_cons dx1_134 (fa_cons dx1_231 (fa_cons dx1_143 (fa_cons dx1_135 (fa_cons dx1_237 (fa_cons dx1_129 (fa_cons dx1_86 (fa_cons dx1_187 (fa_cons dx1_130 (fa_cons dx1_16 (fa_cons dx1_178 (fa_cons dx1_55 (fa_cons dx1_250 (fa_cons dx1_124 (fa_cons dx1_88 (fa_cons dx1_114 (fa_cons dx1_103 (fa_cons dx1_54 (fa_cons dx1_189 (fa_cons dx1_203 (fa_cons dx1_120 (fa_cons dx1_144 (fa_cons dx1_2 (fa_cons dx1_32 (fa_cons dx1_141 (fa_cons dx1_152 (fa_cons dx1_225 (fa_cons dx1_245 (fa_cons dx1_111 (fa_cons dx1_224 (fa_cons dx1_84 (fa_cons dx1_76 (fa_cons dx1_77 (fa_cons dx1_150 (fa_cons dx1_105 (fa_cons dx1_195 (fa_cons dx1_172 (fa_cons dx1_154 (fa_cons dx1_61 (fa_cons dx1_96 (fa_cons dx1_10 (fa_cons dx1_235 (fa_cons dx1_8 (fa_cons dx1_249 (fa_cons dx1_49 (fa_cons dx1_14 (fa_cons dx1_5 (fa_cons dx1_91 (fa_cons dx1_108 (fa_cons dx1_253 (fa_cons dx1_12 (fa_cons dx1_30 (fa_cons dx1_199 (fa_cons dx1_62 (fa_cons dx1_58 (fa_cons dx1_45 (fa_cons dx1_251 (fa_cons dx1_164 (fa_cons dx1_113 (fa_cons dx1_157 (fa_cons dx1_149 (fa_cons dx1_127 (fa_cons dx1_174 (fa_cons dx1_57 (fa_cons dx1_230 (fa_cons dx1_109 (fa_cons dx1_168 (fa_cons dx1_146 (fa_cons dx1_132 (fa_cons dx1_202 (fa_cons dx1_53 (fa_cons dx1_220 (fa_cons dx1_26 (fa_cons dx1_198 (fa_cons dx1_116 (fa_cons dx1_51 (fa_cons dx1_210 (fa_cons dx1_83 (fa_cons dx1_160 (fa_cons dx1_137 (fa_cons dx1_42 (fa_cons dx1_48 (fa_cons dx1_35 (fa_cons dx1_183 (fa_cons dx1_140 (fa_cons dx1_254 (fa_cons dx1_159 (fa_cons dx1_212 (fa_cons dx1_85 (fa_cons dx1_138 (fa_cons dx1_177 (fa_cons dx1_24 (fa_cons dx1_158 (fa_cons dx1_173 (fa_cons dx1_119 (fa_cons dx1_3 (fa_cons dx1_191 (fa_cons dx1_184 (fa_cons dx1_176 (fa_cons dx1_37 (fa_cons dx1_73 (fa_cons dx1_228 (fa_cons dx1_34 (fa_cons dx1_145 (fa_cons dx1_193 (fa_cons dx1_121 (fa_cons dx1_90 (fa_cons dx1_133 (fa_cons dx1_41 (fa_cons dx1_247 (fa_cons dx1_38 (fa_cons dx1_207 (fa_cons dx1_7 (fa_cons dx1_190 (fa_cons dx1_68 (fa_cons dx1_232 (fa_cons dx1_239 (fa_cons dx1_171 (fa_cons dx1_66 (fa_cons dx1_22 (fa_cons dx1_222 (fa_cons dx1_27 (fa_cons dx1_40 (fa_cons dx1_81 (fa_cons dx1_136 (fa_cons dx1_21 (fa_cons dx1_100 (fa_cons dx1_148 (fa_cons dx1_218 (fa_cons dx1_102 (fa_cons dx1_71 (fa_cons dx1_175 (fa_cons dx1_208 (fa_cons dx1_192 (fa_cons dx1_240 (fa_cons dx1_197 (fa_cons dx1_200 (fa_cons dx1_94 (fa_cons dx1_44 (fa_cons dx1_243 (fa_cons dx1_47 (fa_cons dx1_118 (fa_cons dx1_11 (fa_cons dx1_112 (fa_cons dx1_213 (fa_cons dx1_223 (fa_cons dx1_99 (fa_cons dx1_234 (fa_cons dx1_20 (fa_cons dx1_219 (fa_cons dx1_156 (fa_cons dx1_28 (fa_cons dx1_248 (fa_cons dx1_65 (fa_cons dx1_46 (fa_cons dx1_215 (fa_cons dx1_39 (fa_cons dx1_101 (fa_cons dx1_181 (fa_cons dx1_122 (fa_cons dx1_167 (fa_cons dx1_52 (fa_cons dx1_123 (fa_cons dx1_186 (fa_cons dx1_185 (fa_cons dx1_246 (fa_cons dx1_216 (fa_cons dx1_13 (fa_cons dx1_89 (fa_cons dx1_125 (fa_cons dx1_209 (fa_cons dx1_74 (fa_cons dx1_180 (fa_cons dx1_75 (fa_cons dx1_153 (fa_cons dx1_169 (fa_cons dx1_194 (fa_cons dx1_25 (fa_cons dx1_128 (fa_cons dx1_43 (fa_cons dx1_236 (fa_cons dx1_0 (fa_cons dx1_23 (fa_cons dx1_36 (fa_cons dx1_97 (fa_cons dx1_106 (fa_cons dx1_206 (fa_cons dx1_147 (fa_cons dx1_182 (fa_cons dx1_155 (fa_cons dx1_18 (fa_cons dx1_131 (fa_cons dx1_165 (fa_cons dx1_93 (fa_cons dx1_217 (fa_cons dx1_67 (fa_cons dx1_79 (fa_cons dx1_80 (fa_cons dx1_161 (fa_cons dx1_19 (fa_cons dx1_163 (fa_cons dx1_17 (fa_cons dx1_221 (fa_cons dx1_142 (fa_cons dx1_233 (fa_cons dx1_82 (fa_cons dx1_227 (fa_cons dx1_252 (fa_cons dx1_31 (fa_cons dx1_78 (fa_cons dx1_107 (fa_cons dx1_242 (fa_cons dx1_98 (fa_cons dx1_29 (fa_cons dx1_126 (fa_cons dx1_256 fa_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem no1 (F : List (List R)) (h : Counter 769 F reps) : ¬ (1 ≤ F.length) :=
  no_chains (Q := fun k => 1 ≤ k) (by decide) (covF_ok cv1) (by intro k h; have : (1:Int) ≤ k := (by exact_mod_cast h); norm_num; omega) hT1 all1 F h
theorem lower (w : List (Fin 8)) (h : SuperpermutationBounds.Covers w) : 46134 ≤ w.length := by
  refine bound (D := 48) (by decide) ?_ w h
  intro F c
  by_contra ne
  rcases (show 1 ≤ F.length by omega) with e
  · exact no1 F c e
theorem almanac_lower : Almanac.LowerBoundAt 8 46134 := by
  intro w h
  apply lower w
  intro p hp hn
  obtain ⟨u, v, he⟩ := h p hn hp
  exact ⟨u, v, he.symm⟩
end K8
