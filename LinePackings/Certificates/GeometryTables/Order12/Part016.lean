module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 8192 through 8703

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes16 : Array ℕ := #[
  0x6db6db6db6db6db6db6db6db49349369849b4d369369b6db6db69b6db6d36db71a4d36e34db6db6db4db4db6db6db6db,
  0x6db4936db6db6db6db6db6db6db6db6db6d24db6db6db71b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db,
  0x6db6db6db4db6db6db6db6db8d469b4d371b71b8db4d36d249a6db6db69b6db6d36db4934da6db6db6da6db6e36db8db,
  0x6db4db6db6da6db6d36db6d891c4db6e36e36db71b6db6db6db6d36db6db6db6db6da6db6db6db6db6db8e46db6db6db]

noncomputable def test16 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes16 (i % 512))

private theorem run0 : Between test16 8192 8208 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test16 8208 8224 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test16 8224 8240 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test16 8240 8256 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test16 8256 8272 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test16 8272 8288 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test16 8288 8304 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test16 8304 8320 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test16 8320 8336 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test16 8336 8352 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test16 8352 8368 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test16 8368 8384 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test16 8384 8400 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test16 8400 8416 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test16 8416 8432 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test16 8432 8448 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test16 8448 8464 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test16 8464 8480 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test16 8480 8496 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test16 8496 8512 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test16 8512 8528 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test16 8528 8544 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test16 8544 8560 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test16 8560 8576 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test16 8576 8592 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test16 8592 8608 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test16 8608 8624 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test16 8624 8640 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test16 8640 8656 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test16 8656 8672 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test16 8672 8688 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test16 8688 8704 :=
  between_of_check (by decide +kernel)

theorem part16 : Between test16 8192 8704 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
