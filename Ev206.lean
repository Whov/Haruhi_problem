import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee572 : and (gapC PR303 1150 1149 U303 144 36) (leftC 71 PR125 1150 1084 U125 1084 [] 2147483647) = true := by decide +kernel
theorem g303_144 : gapC PR303 1150 1149 U303 144 36 = true := (and_t.mp ee572).1
theorem l125_0 : leftC 71 PR125 1150 1084 U125 1084 [] 2147483647 = true := (and_t.mp ee572).2
theorem ee922 : and (smallC 136 71 360 1 true p173 [([], 4294967295)] PR173 1150 1061 0 U173 48 2342 131206 4406) (smallC 136 71 360 1 true p186 [([], 4294967295)] PR186 982 781 0 U186 185 4596 107274 1528) = true := by decide +kernel
theorem s173 : smallC 136 71 360 1 true p173 [([], 4294967295)] PR173 1150 1061 0 U173 48 2342 131206 4406 = true := (and_t.mp ee922).1
theorem s186 : smallC 136 71 360 1 true p186 [([], 4294967295)] PR186 982 781 0 U186 185 4596 107274 1528 = true := (and_t.mp ee922).2
theorem ee970 : and (smallC 136 71 360 1 true p202 [([], 4294967295)] PR202 1150 1026 0 U202 119 1008 132590 2987) (smallC 136 71 360 1 true p175 [([], 4294967295)] PR175 1066 925 0 U175 127 2690 119443 3007) = true := by decide +kernel
theorem s202 : smallC 136 71 360 1 true p202 [([], 4294967295)] PR202 1150 1026 0 U202 119 1008 132590 2987 = true := (and_t.mp ee970).1
theorem s175 : smallC 136 71 360 1 true p175 [([], 4294967295)] PR175 1066 925 0 U175 127 2690 119443 3007 = true := (and_t.mp ee970).2
theorem ee508 : and (gapC PR11 1150 1111 U11 0 204) (leftC 71 PR163 1150 1057 U163 1057 [] 2147483647) = true := by decide +kernel
theorem g11_0 : gapC PR11 1150 1111 U11 0 204 = true := (and_t.mp ee508).1
theorem l163_0 : leftC 71 PR163 1150 1057 U163 1057 [] 2147483647 = true := (and_t.mp ee508).2
theorem g373_296 : gapC PR373 1150 1149 U373 296 121 = true := by decide +kernel
end N7
