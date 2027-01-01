import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1125 : and (rightsC 71 360 PR218 1150 1137 U218 211 2386 4398 [([], 4294967295)]) (and (gapC PR177 1150 1024 U177 514 326) (rightsC 71 360 PR543 1150 1058 U543 182 1500 968 [([], 4294967295)])) = true := by decide +kernel
theorem r218_0 : rightsC 71 360 PR218 1150 1137 U218 211 2386 4398 [([], 4294967295)] = true := (and_t.mp ee1125).1
theorem g177_514 : gapC PR177 1150 1024 U177 514 326 = true := (and_t.mp (and_t.mp ee1125).2).1
theorem r543_0 : rightsC 71 360 PR543 1150 1058 U543 182 1500 968 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee1125).2).2
theorem ee901 : and (rightsC 71 360 PR53 1150 1143 U53 161 2044 1584 [([], 4294967295)]) (gapC PR301 1150 1080 U301 641 199) = true := by decide +kernel
theorem r53_0 : rightsC 71 360 PR53 1150 1143 U53 161 2044 1584 [([], 4294967295)] = true := (and_t.mp ee901).1
theorem g301_641 : gapC PR301 1150 1080 U301 641 199 = true := (and_t.mp ee901).2
theorem ee953 : and (gapC PR348 1150 1073 U348 420 420) (smallC 136 71 360 1 true p360 [([], 4294967295)] PR360 1066 800 0 U360 98 4965 122015 2442) = true := by decide +kernel
theorem g348_420 : gapC PR348 1150 1073 U348 420 420 = true := (and_t.mp ee953).1
theorem s360 : smallC 136 71 360 1 true p360 [([], 4294967295)] PR360 1066 800 0 U360 98 4965 122015 2442 = true := (and_t.mp ee953).2
theorem g112_0 : gapC PR112 1150 1129 U112 0 547 = true := by decide +kernel
theorem g572_0 : gapC PR572 1150 1145 U572 0 374 = true := by decide +kernel
theorem g612_552 : gapC PR612 1150 1224 U612 552 8 = true := by decide +kernel
end N7
