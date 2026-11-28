module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 11264 through 11775

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes22 : Array ℕ := #[
  0x49a69b6d26da4db0936036db6d26096d96c30db2036cb0c02db2592db6db6db45b6db6d36db6d96db6db6db6db6db6db,
  0x4036db21b6db6db6db6db6db44b44b65a64b0c365b6d361a6db4c949b6934db4d36936db6db6db6d34da4d269369b6d2,
  0x49b61a4db6db6db6db6db4da4d24d26d26da6936db6db6db6db65b6d92db6db69a45a4936da4db6db49848949365b49b,
  0x6934d369b4d80404d26934da6db4930d369b69b4db04145b6db64b6da4d24d369249249369a4936c94d10cb6db69b6db]

noncomputable def test22 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes22 (i % 512))

private theorem run0 : Between test22 11264 11280 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test22 11280 11296 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test22 11296 11312 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test22 11312 11328 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test22 11328 11344 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test22 11344 11360 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test22 11360 11376 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test22 11376 11392 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test22 11392 11408 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test22 11408 11424 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test22 11424 11440 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test22 11440 11456 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test22 11456 11472 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test22 11472 11488 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test22 11488 11504 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test22 11504 11520 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test22 11520 11536 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test22 11536 11552 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test22 11552 11568 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test22 11568 11584 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test22 11584 11600 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test22 11600 11616 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test22 11616 11632 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test22 11632 11648 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test22 11648 11664 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test22 11664 11680 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test22 11680 11696 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test22 11696 11712 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test22 11712 11728 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test22 11728 11744 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test22 11744 11760 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test22 11760 11776 :=
  between_of_check (by decide +kernel)

theorem part22 : Between test22 11264 11776 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
