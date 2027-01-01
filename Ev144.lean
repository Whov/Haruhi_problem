import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee58 : and (gapC PR146 1150 1064 U146 0 631) (leftC 71 PR338 1150 987 U338 987 [] 2147483647) = true := by decide +kernel
theorem g146_0 : gapC PR146 1150 1064 U146 0 631 = true := (and_t.mp ee58).1
theorem l338_0 : leftC 71 PR338 1150 987 U338 987 [] 2147483647 = true := (and_t.mp ee58).2
theorem ee331 : and (gapC PR415 1150 1149 U415 361 64) (leftC 71 PR264 1150 1030 U264 1030 [] 2147483647) = true := by decide +kernel
theorem g415_361 : gapC PR415 1150 1149 U415 361 64 = true := (and_t.mp ee331).1
theorem l264_0 : leftC 71 PR264 1150 1030 U264 1030 [] 2147483647 = true := (and_t.mp ee331).2
theorem ee671 : and (gapC PR448 1150 1022 U448 0 840) (leftC 71 PR303 1150 1149 U303 1149 [] 2147483647) = true := by decide +kernel
theorem g448_0 : gapC PR448 1150 1022 U448 0 840 = true := (and_t.mp ee671).1
theorem l303_0 : leftC 71 PR303 1150 1149 U303 1149 [] 2147483647 = true := (and_t.mp ee671).2
theorem ee934 : and (rightsC 71 360 PR316 1150 1001 U316 190 2075 486 [([], 4294967295)]) (gapC PR612 1150 1224 U612 20 10) = true := by decide +kernel
theorem r316_0 : rightsC 71 360 PR316 1150 1001 U316 190 2075 486 [([], 4294967295)] = true := (and_t.mp ee934).1
theorem g612_20 : gapC PR612 1150 1224 U612 20 10 = true := (and_t.mp ee934).2
theorem g205_0 : gapC PR205 1150 1147 U205 0 251 = true := by decide +kernel
end N7
