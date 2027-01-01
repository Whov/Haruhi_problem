import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee366 : and (gapC PR599 1150 1144 U599 300 132) (leftC 71 PR36 1150 981 U36 981 [] 2147483647) = true := by decide +kernel
theorem g599_300 : gapC PR599 1150 1144 U599 300 132 = true := (and_t.mp ee366).1
theorem l36_0 : leftC 71 PR36 1150 981 U36 981 [] 2147483647 = true := (and_t.mp ee366).2
theorem ee812 : and (smallC 136 71 360 1 true p392 [([], 4294967295)] PR392 1150 997 0 U392 140 327 133951 2747) (rightsC 71 360 PR394 1150 1007 U394 119 2201 492 [([], 4294967295)]) = true := by decide +kernel
theorem s392 : smallC 136 71 360 1 true p392 [([], 4294967295)] PR392 1150 997 0 U392 140 327 133951 2747 = true := (and_t.mp ee812).1
theorem r394_0 : rightsC 71 360 PR394 1150 1007 U394 119 2201 492 [([], 4294967295)] = true := (and_t.mp ee812).2
theorem ee778 : and (gapC PR612 1150 1224 U612 366 6) (rightsC 71 360 PR338 1150 987 U338 190 2303 1278 [([], 4294967295)]) = true := by decide +kernel
theorem g612_366 : gapC PR612 1150 1224 U612 366 6 = true := (and_t.mp ee778).1
theorem r338_0 : rightsC 71 360 PR338 1150 987 U338 190 2303 1278 [([], 4294967295)] = true := (and_t.mp ee778).2
theorem ee818 : and (smallC 136 71 360 1 true p289 [([], 4294967295)] PR289 1150 1034 0 U289 169 182 130719 3716) (smallC 136 71 360 1 true p90 [([], 4294967295)] PR90 1150 840 0 U90 235 4708 124413 1778) = true := by decide +kernel
theorem s289 : smallC 136 71 360 1 true p289 [([], 4294967295)] PR289 1150 1034 0 U289 169 182 130719 3716 = true := (and_t.mp ee818).1
theorem s90 : smallC 136 71 360 1 true p90 [([], 4294967295)] PR90 1150 840 0 U90 235 4708 124413 1778 = true := (and_t.mp ee818).2
theorem g612_408 : gapC PR612 1150 1224 U612 408 11 = true := by decide +kernel
end N7
