import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1180 : and (deadC 71 360 p703 U703 136 1044) (and (deadC 71 360 p721 U721 136 1044) (and (deadC 71 360 p822 U822 1 406) (and (deadC 71 360 p872 U872 111 1429) (and (deadC 71 360 p1064 U1064 12 4747) (and (deadC 71 360 p1087 U1087 12 4747) (and (deadC 71 360 p739 U739 220 472) (and (deadC 71 360 p849 U849 27 4194) (and (deadC 71 360 p1056 U1056 51 2845) (and (deadC 71 360 p1079 U1079 51 2845) (and (deadC 71 360 p728 U728 64 853) (deadC 71 360 p1068 U1068 162 1175))))))))))) = true := by decide +kernel
theorem s703 : deadC 71 360 p703 U703 136 1044 = true := (and_t.mp ee1180).1
theorem s721 : deadC 71 360 p721 U721 136 1044 = true := (and_t.mp (and_t.mp ee1180).2).1
theorem s822 : deadC 71 360 p822 U822 1 406 = true := (and_t.mp (and_t.mp (and_t.mp ee1180).2).2).1
theorem s872 : deadC 71 360 p872 U872 111 1429 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1180).2).2).2).1
theorem s1064 : deadC 71 360 p1064 U1064 12 4747 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1180).2).2).2).2).1
theorem s1087 : deadC 71 360 p1087 U1087 12 4747 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1180).2).2).2).2).2).1
theorem s739 : deadC 71 360 p739 U739 220 472 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1180).2).2).2).2).2).2).1
theorem s849 : deadC 71 360 p849 U849 27 4194 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1180).2).2).2).2).2).2).2).1
theorem s1056 : deadC 71 360 p1056 U1056 51 2845 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1180).2).2).2).2).2).2).2).2).1
theorem s1079 : deadC 71 360 p1079 U1079 51 2845 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1180).2).2).2).2).2).2).2).2).2).1
theorem s728 : deadC 71 360 p728 U728 64 853 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1180).2).2).2).2).2).2).2).2).2).2).1
theorem s1068 : deadC 71 360 p1068 U1068 162 1175 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1180).2).2).2).2).2).2).2).2).2).2).2
theorem ee1060 : and (rightsC 71 360 PR132 1150 1104 U132 111 2567 3084 [([], 4294967295)]) (rightsC 71 360 PR81 1066 1064 U81 182 2453 3768 [([], 4294967295)]) = true := by decide +kernel
theorem r132_0 : rightsC 71 360 PR132 1150 1104 U132 111 2567 3084 [([], 4294967295)] = true := (and_t.mp ee1060).1
theorem r81_0 : rightsC 71 360 PR81 1066 1064 U81 182 2453 3768 [([], 4294967295)] = true := (and_t.mp ee1060).2
theorem ee942 : and (rightsC 71 360 PR214 1150 1076 U214 190 2814 1734 [([], 4294967295)]) (rightsC 71 360 PR147 1150 1042 U147 182 2638 3052 [([], 4294967295)]) = true := by decide +kernel
theorem r214_0 : rightsC 71 360 PR214 1150 1076 U214 190 2814 1734 [([], 4294967295)] = true := (and_t.mp ee942).1
theorem r147_0 : rightsC 71 360 PR147 1150 1042 U147 182 2638 3052 [([], 4294967295)] = true := (and_t.mp ee942).2
theorem g28_430 : gapC PR28 1150 1149 U28 430 389 = true := by decide +kernel
theorem g233_0 : gapC PR233 1150 1085 U233 0 384 = true := by decide +kernel
end N7
