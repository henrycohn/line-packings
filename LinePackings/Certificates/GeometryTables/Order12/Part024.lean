module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 12288 through 12799

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes24 : Array ℕ := #[
  0x69b6db6db6db6d36db6db6db6db6db6db6dc8dc6db6dc8db8dc6db8db6db6d36db6d86da6db6db6db4db69b6db4db6db,
  0x6d36db6db6db6db6db6db6dc8db6db4db6db4db6db6db6db6db6db4db6db6db6db6db6db6db6db69a6db6da6db6db4db,
  0x6dc6db6d311271a6da6924a369b6db6d36da71b6db6db4db6d26926da7236db6db6db6db6db6da6db6db6db6db6db6db,
  0x6db6da6db6e36db6da69b4e46da6db6db4db6d34934e36e371b4d24d489b6db6936e469c6d36e36e36db6db6db69b69b]

noncomputable def test24 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes24 (i % 512))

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

end LinePackings.Certificates.GeometryTables.Order12
