module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 29696 through 30207

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes58 : Array ℕ := #[
  0x4924000004029104926925128a24a249249a4934db4a28924924904905249229234824da4924924db6da69a492492492,
  0x1225140a21029144924924924924924924924924921124124824924920820924024848a2500492492492498924923492,
  0x4944a24001248140944929224948c29101229209224e408049291489a5124824848920929249148d20904947148d2912,
  0x71b6e36da4da6db6db6db6db6e36db6db6e36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d36db6e36db012]

noncomputable def test58 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes58 (i % 512))

private theorem run0 : Between test58 29696 29712 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test58 29712 29728 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test58 29728 29744 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test58 29744 29760 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test58 29760 29776 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test58 29776 29792 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test58 29792 29808 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test58 29808 29824 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test58 29824 29840 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test58 29840 29856 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test58 29856 29872 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test58 29872 29888 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test58 29888 29904 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test58 29904 29920 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test58 29920 29936 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test58 29936 29952 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test58 29952 29968 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test58 29968 29984 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test58 29984 30000 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test58 30000 30016 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test58 30016 30032 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test58 30032 30048 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test58 30048 30064 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test58 30064 30080 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test58 30080 30096 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test58 30096 30112 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test58 30112 30128 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test58 30128 30144 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test58 30144 30160 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test58 30160 30176 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test58 30176 30192 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test58 30192 30208 :=
  between_of_check (by decide +kernel)

theorem part58 : Between test58 29696 30208 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
