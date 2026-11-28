module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 14336 through 14847

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes28 : Array ℕ := #[
  0x69b6da6db7226d36dc7138a31234934c44936d362252269269a6db9238d44d34db4db6824d369b6da6d371249a6a48d3,
  0x69849a6da6926db8e34928d34a26924904a011369b6a48dc69b4d24d36db69a69a4939246da4db8da4e36936db6a36da,
  0x4db51a69269b69a49a6db6db6db71b69b6db6d34db6db6da69b6e30a39238dc7146d26d34936da69a4926924d208249b,
  0x6db4db69b4924da49a4d341269a6db6db6d269b6db6d34db6db69b6dc6db6db6dc6d80006da6db92369b6db69b6db6db]

noncomputable def test28 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes28 (i % 512))

private theorem run0 : Between test28 14336 14352 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test28 14352 14368 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test28 14368 14384 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test28 14384 14400 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test28 14400 14416 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test28 14416 14432 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test28 14432 14448 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test28 14448 14464 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test28 14464 14480 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test28 14480 14496 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test28 14496 14512 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test28 14512 14528 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test28 14528 14544 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test28 14544 14560 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test28 14560 14576 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test28 14576 14592 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test28 14592 14608 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test28 14608 14624 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test28 14624 14640 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test28 14640 14656 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test28 14656 14672 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test28 14672 14688 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test28 14688 14704 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test28 14704 14720 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test28 14720 14736 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test28 14736 14752 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test28 14752 14768 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test28 14768 14784 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test28 14784 14800 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test28 14800 14816 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test28 14816 14832 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test28 14832 14848 :=
  between_of_check (by decide +kernel)

theorem part28 : Between test28 14336 14848 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
