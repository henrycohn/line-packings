module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 35328 through 35839

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes69 : Array ℕ := #[
  0x40024349241041249249209001209000001249249009001249249249249041269a4924800820120124824c04d3402490,
  0x49048041001309348048001200049009240209040008248249249209249009249009001001008008040048200009a,
  0x4900900100120124000024824924824120104824926984024006804924800000100000000800000104004000120d34da,
  0x104804024900904100824120900000124800104900820800000000c0410000010412000480092483490092412482]

noncomputable def test69 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes69 (i % 512))

private theorem run0 : Between test69 35328 35344 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test69 35344 35360 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test69 35360 35376 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test69 35376 35392 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test69 35392 35408 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test69 35408 35424 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test69 35424 35440 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test69 35440 35456 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test69 35456 35472 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test69 35472 35488 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test69 35488 35504 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test69 35504 35520 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test69 35520 35536 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test69 35536 35552 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test69 35552 35568 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test69 35568 35584 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test69 35584 35600 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test69 35600 35616 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test69 35616 35632 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test69 35632 35648 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test69 35648 35664 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test69 35664 35680 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test69 35680 35696 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test69 35696 35712 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test69 35712 35728 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test69 35728 35744 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test69 35744 35760 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test69 35760 35776 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test69 35776 35792 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test69 35792 35808 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test69 35808 35824 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test69 35824 35840 :=
  between_of_check (by decide +kernel)

theorem part69 : Between test69 35328 35840 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
