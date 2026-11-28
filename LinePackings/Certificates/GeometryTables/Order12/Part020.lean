module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 10240 through 10751

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes20 : Array ℕ := #[
  0x6db71b6db6db6db6db6db6dc6d34db6db6db6db6db8db6db6db6db6db4db6db6db6db6dc6dc6dc89a6db4db6db71b6e3,
  0x6db6db6db69249b71b6da4db6db6db8c44e34dc6dc69b71b6db6db6da6d36dc4dc81b6db6db8db6dc6da6db6db6db6db,
  0x6dc8db6db0db4d801369b6d86db6db6db6db6db6db8db6db6dc6db6da4db6db6db6db6db6db71b6db6db6db6db6db6db,
  0x6db49b6db6db6db69b6db6db6db6db8da71c6db6e44d36e36db6db6db6db8d36db6db6e34e26dc7236e36db6db4db6d3]

noncomputable def test20 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes20 (i % 512))

private theorem run0 : Between test20 10240 10256 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test20 10256 10272 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test20 10272 10288 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test20 10288 10304 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test20 10304 10320 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test20 10320 10336 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test20 10336 10352 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test20 10352 10368 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test20 10368 10384 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test20 10384 10400 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test20 10400 10416 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test20 10416 10432 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test20 10432 10448 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test20 10448 10464 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test20 10464 10480 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test20 10480 10496 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test20 10496 10512 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test20 10512 10528 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test20 10528 10544 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test20 10544 10560 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test20 10560 10576 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test20 10576 10592 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test20 10592 10608 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test20 10608 10624 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test20 10624 10640 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test20 10640 10656 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test20 10656 10672 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test20 10672 10688 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test20 10688 10704 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test20 10704 10720 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test20 10720 10736 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test20 10736 10752 :=
  between_of_check (by decide +kernel)

theorem part20 : Between test20 10240 10752 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
