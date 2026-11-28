module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 12288 through 12799

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes24 : Array ℕ := #[
  0x825805964a49244b45241849a6db4d24db6da4db6900924d369a4920936d34d24d369b69264b2c925a4d04cb6db6d2,
  0x6da4c36da6924db69269249249b4c96d301301260349269804924921b2db4c16c924924121a64921b2d304b619203400,
  0x69b61920b6494c144b24b6db49b24a4596d224225324b65b6594516d34934d869b6db4db6db6d36926926db6936db69a,
  0x6db6da61209209a4924924924924d249369b4d24d84924d24904926da49249269269b4924db4d96932516032db65b01a]

noncomputable def test24 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes24 (i % 512))

private theorem run0 : Between test24 12288 12304 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test24 12304 12320 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test24 12320 12336 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test24 12336 12352 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test24 12352 12368 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test24 12368 12384 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test24 12384 12400 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test24 12400 12416 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test24 12416 12432 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test24 12432 12448 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test24 12448 12464 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test24 12464 12480 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test24 12480 12496 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test24 12496 12512 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test24 12512 12528 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test24 12528 12544 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test24 12544 12560 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test24 12560 12576 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test24 12576 12592 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test24 12592 12608 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test24 12608 12624 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test24 12624 12640 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test24 12640 12656 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test24 12656 12672 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test24 12672 12688 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test24 12688 12704 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test24 12704 12720 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test24 12720 12736 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test24 12736 12752 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test24 12752 12768 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test24 12768 12784 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test24 12784 12800 :=
  between_of_check (by decide +kernel)

theorem part24 : Between test24 12288 12800 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
