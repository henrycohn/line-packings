module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 16384 through 16895

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes32 : Array ℕ := #[
  0x6d36db6db6936d96c96db69b4db6db6d24996934db6d36db6936d36994d800064b29b6db6d265b6db6db6db6db6d96db,
  0x69a4cb2c92596cb45b69b6da4cb6d36db4db6d36db6db6d26db6da49b6db6db6db6db71b4c96592936936db6da49b6db,
  0x4db6d36036d94d06836db6da69269b4db6db6d369b4db6da6036db6db6d869b4db61b6010002000d36d86db2db4d32d2,
  0x6db6da6da6db4db6db4db4c24d36db6d36d36db69b6db4db4d80006db6db6db6db69b4db6da4db6926d34da69a6db6d3]

noncomputable def test32 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes32 (i % 512))

private theorem run0 : Between test32 16384 16400 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test32 16400 16416 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test32 16416 16432 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test32 16432 16448 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test32 16448 16464 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test32 16464 16480 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test32 16480 16496 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test32 16496 16512 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test32 16512 16528 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test32 16528 16544 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test32 16544 16560 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test32 16560 16576 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test32 16576 16592 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test32 16592 16608 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test32 16608 16624 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test32 16624 16640 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test32 16640 16656 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test32 16656 16672 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test32 16672 16688 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test32 16688 16704 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test32 16704 16720 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test32 16720 16736 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test32 16736 16752 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test32 16752 16768 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test32 16768 16784 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test32 16784 16800 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test32 16800 16816 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test32 16816 16832 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test32 16832 16848 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test32 16848 16864 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test32 16864 16880 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test32 16880 16896 :=
  between_of_check (by decide +kernel)

theorem part32 : Between test32 16384 16896 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
