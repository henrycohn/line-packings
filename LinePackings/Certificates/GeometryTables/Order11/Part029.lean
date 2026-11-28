module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 14848 through 15359

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes29 : Array ℕ := #[
  0x69a6836da49a69a49364825900001001240201000b24a28b6d12d92db4824db6db6c96db6982db6db6cb2db6db6db6d2,
  0x6034924136924926da6da6d369b6db6da6d34d369b61a6926d169249849b41849a0920026936036d20936184924926d3,
  0x6da69861a6d36986980924924d249309a6c269b09249a49a4d34da49a6da49a6d341269a4d241249249a4924100d36d2,
  0x21b6db6d34800120136db4da49369b61b0db09865a6c36da41205b24b6da4934d340301a6db4db4db6da6db6d36d3012]

noncomputable def test29 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes29 (i % 512))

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

end LinePackings.Certificates.GeometryTables.Order11
