module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 14848 through 15359

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes29 : Array ℕ := #[
  0x4da6db6db4da6dc6db6db49b6db4db6da69b4c24d369a69a49a49c8d37247236db91b6db6da6db6da6dc4d34da49369a,
  0x71b6dc8924da6db6e36e369b7136db8db6d46db9226e371b4db51b69389c7228e449b69c69a89c6924820a48d249c6db,
  0x6d369b49269b4d34db6d36db6da6dc72491391289c9248da6db8dc91a49b4946d36db4db69b71a6db6db4db6db4e36d3,
  0x6db71b6db6c36dc71b6c41126db8a471a71b4db8db6db6dc69b8db8db6e29237248e38db49a4924e351a91269a49a51a]

noncomputable def test29 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes29 (i % 512))

private theorem run0 : Between test29 14848 14864 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test29 14864 14880 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test29 14880 14896 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test29 14896 14912 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test29 14912 14928 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test29 14928 14944 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test29 14944 14960 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test29 14960 14976 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test29 14976 14992 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test29 14992 15008 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test29 15008 15024 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test29 15024 15040 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test29 15040 15056 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test29 15056 15072 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test29 15072 15088 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test29 15088 15104 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test29 15104 15120 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test29 15120 15136 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test29 15136 15152 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test29 15152 15168 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test29 15168 15184 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test29 15184 15200 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test29 15200 15216 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test29 15216 15232 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test29 15232 15248 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test29 15248 15264 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test29 15264 15280 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test29 15280 15296 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test29 15296 15312 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test29 15312 15328 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test29 15328 15344 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test29 15344 15360 :=
  between_of_check (by decide +kernel)

theorem part29 : Between test29 14848 15360 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
