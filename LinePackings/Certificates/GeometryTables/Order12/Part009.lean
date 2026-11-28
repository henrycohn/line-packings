module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 4608 through 5119

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes9 : Array ℕ := #[
  0x6db6db6e36db6db6dc6db6db6db6db7236e46db6db6db6db6db6db6da6db6db6db8db6db6db6db6db6db6db6db6db6db,
  0x6db6db6db6da6db6db6db6db6db71c91c6d36dc6db6db8db6db6db6db6d36c36db6db6db6db6db6db6db6db71b6e36db,
  0x6db6db6db6db6db6db6db6db6d81236db6db6db6db6db6db71b6db6db6e491b6db6db6db6db6db6db6db6dc6db6db6db,
  0x6db6db6db6db8db6db6db6db6db6dc91b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db8db6db]

noncomputable def test9 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes9 (i % 512))

private theorem run0 : Between test9 4608 4624 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test9 4624 4640 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test9 4640 4656 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test9 4656 4672 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test9 4672 4688 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test9 4688 4704 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test9 4704 4720 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test9 4720 4736 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test9 4736 4752 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test9 4752 4768 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test9 4768 4784 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test9 4784 4800 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test9 4800 4816 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test9 4816 4832 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test9 4832 4848 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test9 4848 4864 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test9 4864 4880 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test9 4880 4896 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test9 4896 4912 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test9 4912 4928 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test9 4928 4944 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test9 4944 4960 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test9 4960 4976 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test9 4976 4992 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test9 4992 5008 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test9 5008 5024 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test9 5024 5040 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test9 5040 5056 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test9 5056 5072 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test9 5072 5088 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test9 5088 5104 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test9 5104 5120 :=
  between_of_check (by decide +kernel)

theorem part9 : Between test9 4608 5120 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
