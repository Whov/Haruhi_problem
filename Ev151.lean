import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee368 : and (gapC PR570 1150 1149 U570 128 47) (leftC 71 PR219 1150 1069 U219 1069 [] 2147483647) = true := by decide +kernel
theorem g570_128 : gapC PR570 1150 1149 U570 128 47 = true := (and_t.mp ee368).1
theorem l219_0 : leftC 71 PR219 1150 1069 U219 1069 [] 2147483647 = true := (and_t.mp ee368).2
theorem ee409 : and (gapC PR225 1150 1142 U225 140 124) (leftC 71 PR45 1150 1028 U45 1028 [] 2147483647) = true := by decide +kernel
theorem g225_140 : gapC PR225 1150 1142 U225 140 124 = true := (and_t.mp ee409).1
theorem l45_0 : leftC 71 PR45 1150 1028 U45 1028 [] 2147483647 = true := (and_t.mp ee409).2
theorem ee862 : and (smallC 136 71 360 1 true p535 [([], 4294967295)] PR535 1150 971 0 U535 169 1742 131559 2813) (gapC PR364 1150 1147 U364 766 74) = true := by decide +kernel
theorem s535 : smallC 136 71 360 1 true p535 [([], 4294967295)] PR535 1150 971 0 U535 169 1742 131559 2813 = true := (and_t.mp ee862).1
theorem g364_766 : gapC PR364 1150 1147 U364 766 74 = true := (and_t.mp ee862).2
theorem ee773 : and (gapC PR477 1150 1067 U477 468 372) (rightsC 71 360 PR18 1150 989 U18 140 2060 156 [([], 4294967295)]) = true := by decide +kernel
theorem g477_468 : gapC PR477 1150 1067 U477 468 372 = true := (and_t.mp ee773).1
theorem r18_0 : rightsC 71 360 PR18 1150 989 U18 140 2060 156 [([], 4294967295)] = true := (and_t.mp ee773).2
theorem g485_0 : gapC PR485 1066 971 U485 0 313 = true := by decide +kernel
end N7
