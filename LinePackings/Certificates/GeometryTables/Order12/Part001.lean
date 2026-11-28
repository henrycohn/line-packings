module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 512 through 1023

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes1 : Array ℕ := #[
  0x6da6db4db6d36da6db6d36db6db6db6db8db8db6db6db6db6db6db6db6db6db6db6db49b7136db6dc6db6dc6db6db6db,
  0x8d38db4d36da6d36d249b4db6e371b6da4db6db6db6db6db6db69a6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
  0x6d34db69b6db6db6db6db6db6da7238d36d249c69b69b4e28136e36db6dc6db6db69a6d249a6d38db6db6db6e36db4e4,
  0x6937249238da6db4e269a6e36db6db4d48da6db8dc6db6db6e46db71b6dc6dc91b6db6db91b6db69b69b6db6db71b6db]

noncomputable def test1 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes1 (i % 512))

private theorem run0 : Between test1 512 528 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test1 528 544 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test1 544 560 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test1 560 576 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test1 576 592 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test1 592 608 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test1 608 624 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test1 624 640 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test1 640 656 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test1 656 672 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test1 672 688 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test1 688 704 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test1 704 720 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test1 720 736 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test1 736 752 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test1 752 768 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test1 768 784 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test1 784 800 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test1 800 816 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test1 816 832 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test1 832 848 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test1 848 864 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test1 864 880 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test1 880 896 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test1 896 912 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test1 912 928 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test1 928 944 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test1 944 960 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test1 960 976 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test1 976 992 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test1 992 1008 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test1 1008 1024 :=
  between_of_check (by decide +kernel)

theorem part1 : Between test1 512 1024 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
