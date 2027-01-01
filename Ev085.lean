import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1130 : and (rightsC 71 360 PR366 1150 1017 U366 40 3082 876 [([], 4294967295)]) (and (smallC 136 71 360 1 true p342 [([], 4294967295)] PR342 1150 841 0 U342 48 4787 129198 6194) (and (rightsC 71 360 PR24 1150 1042 U24 161 1923 1862 [([], 4294967295)]) (gapC PR391 1150 1051 U391 693 147))) = true := by decide +kernel
theorem r366_0 : rightsC 71 360 PR366 1150 1017 U366 40 3082 876 [([], 4294967295)] = true := (and_t.mp ee1130).1
theorem s342 : smallC 136 71 360 1 true p342 [([], 4294967295)] PR342 1150 841 0 U342 48 4787 129198 6194 = true := (and_t.mp (and_t.mp ee1130).2).1
theorem r24_0 : rightsC 71 360 PR24 1150 1042 U24 161 1923 1862 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp ee1130).2).2).1
theorem g391_693 : gapC PR391 1150 1051 U391 693 147 = true := (and_t.mp (and_t.mp (and_t.mp ee1130).2).2).2
theorem ee817 : and (gapC PR215 1066 1065 U215 288 2) (leftC 71 PR136 1150 1108 U136 1108 [] 2147483647) = true := by decide +kernel
theorem g215_288 : gapC PR215 1066 1065 U215 288 2 = true := (and_t.mp ee817).1
theorem l136_0 : leftC 71 PR136 1150 1108 U136 1108 [] 2147483647 = true := (and_t.mp ee817).2
theorem ee1072 : and (rightsC 71 360 PR438 1090 993 U438 190 1838 4154 [([], 4294967295)]) (rightsC 71 360 PR335 1150 1085 U335 211 2149 1278 [([], 4294967295)]) = true := by decide +kernel
theorem r438_0 : rightsC 71 360 PR438 1090 993 U438 190 1838 4154 [([], 4294967295)] = true := (and_t.mp ee1072).1
theorem r335_0 : rightsC 71 360 PR335 1150 1085 U335 211 2149 1278 [([], 4294967295)] = true := (and_t.mp ee1072).2
theorem g180_0 : gapC PR180 1150 1038 U180 0 516 = true := by decide +kernel
theorem g53_416 : gapC PR53 1150 1143 U53 416 353 = true := by decide +kernel
end N7
