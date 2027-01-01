import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee411 : and (gapC PR201 1150 1040 U201 0 158) (leftC 71 PR261 1150 1026 U261 1026 [] 2147483647) = true := by decide +kernel
theorem g201_0 : gapC PR201 1150 1040 U201 0 158 = true := (and_t.mp ee411).1
theorem l261_0 : leftC 71 PR261 1150 1026 U261 1026 [] 2147483647 = true := (and_t.mp ee411).2
theorem ee387 : and (gapC PR305 1150 1129 U305 314 238) (gapC PR233 1150 1085 U233 833 7) = true := by decide +kernel
theorem g305_314 : gapC PR305 1150 1129 U305 314 238 = true := (and_t.mp ee387).1
theorem g233_833 : gapC PR233 1150 1085 U233 833 7 = true := (and_t.mp ee387).2
theorem ee1082 : and (smallC 136 71 360 1 true p227 [([], 4294967295)] PR227 1150 971 0 U227 98 294 130695 3677) (gapC PR82 1150 1148 U82 482 358) = true := by decide +kernel
theorem s227 : smallC 136 71 360 1 true p227 [([], 4294967295)] PR227 1150 971 0 U227 98 294 130695 3677 = true := (and_t.mp ee1082).1
theorem g82_482 : gapC PR82 1150 1148 U82 482 358 = true := (and_t.mp ee1082).2
theorem ee1008 : and (gapC PR399 1150 1148 U399 530 310) (gapC PR599 1150 1144 U599 666 174) = true := by decide +kernel
theorem g399_530 : gapC PR399 1150 1148 U399 530 310 = true := (and_t.mp ee1008).1
theorem g599_666 : gapC PR599 1150 1144 U599 666 174 = true := (and_t.mp ee1008).2
theorem g610_516 : gapC PR610 1150 1149 U610 516 15 = true := by decide +kernel
end N7
