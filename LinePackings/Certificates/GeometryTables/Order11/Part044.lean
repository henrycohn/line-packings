module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 22528 through 23039

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes44 : Array ℕ := #[
  0x824c22912124024914894924920000824014492802020124d848349028909020201009269a492083001082692492400,
  0x2802d901945869341200a6920014400124c04924930924d24d249349b49249249b6db6534026926820c245b60369a692,
  0x4c00000000000000000892120902832192ca00000248040069300000000045165a4d34d24da4d34936db6db6db600000,
  0x69249b4904006d861201a4096c945349b6db4db6db6db6db6db6db6d941b61b49001b6db6cb45b65b4d04106d8211200]

noncomputable def test44 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes44 (i % 512))

private theorem run0 : Between test44 22528 22544 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test44 22544 22560 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test44 22560 22576 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test44 22576 22592 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test44 22592 22608 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test44 22608 22624 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test44 22624 22640 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test44 22640 22656 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test44 22656 22672 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test44 22672 22688 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test44 22688 22704 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test44 22704 22720 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test44 22720 22736 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test44 22736 22752 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test44 22752 22768 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test44 22768 22784 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test44 22784 22800 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test44 22800 22816 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test44 22816 22832 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test44 22832 22848 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test44 22848 22864 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test44 22864 22880 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test44 22880 22896 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test44 22896 22912 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test44 22912 22928 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test44 22928 22944 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test44 22944 22960 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test44 22960 22976 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test44 22976 22992 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test44 22992 23008 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test44 23008 23024 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test44 23024 23040 :=
  between_of_check (by decide +kernel)

theorem part44 : Between test44 22528 23040 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
