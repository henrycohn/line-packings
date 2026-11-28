module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 5120 through 5631

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes10 : Array ℕ := #[
  0x41000008208249208249b4db69b6926da6db6db69a4d369a4db69269b6da69269a4d34da4936da4db4db6db693492692,
  0x400293400000011600492491492492492492492092492490492492492452492492492492492492492492492000092080,
  0x49b6db49a6d34924d36d34c168924b48b25b68a49a6592cb25b6da4932936d269b4d94da69369b6da6d1249290000010,
  0x6d34db0d26d24d24924924980d04100922536d324064929969b69a2894db2494824880924492494ca2924ca49b6d22d2]

noncomputable def test10 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes10 (i % 512))

private theorem run0 : Between test10 5120 5136 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test10 5136 5152 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test10 5152 5168 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test10 5168 5184 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test10 5184 5200 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test10 5200 5216 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test10 5216 5232 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test10 5232 5248 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test10 5248 5264 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test10 5264 5280 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test10 5280 5296 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test10 5296 5312 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test10 5312 5328 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test10 5328 5344 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test10 5344 5360 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test10 5360 5376 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test10 5376 5392 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test10 5392 5408 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test10 5408 5424 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test10 5424 5440 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test10 5440 5456 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test10 5456 5472 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test10 5472 5488 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test10 5488 5504 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test10 5504 5520 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test10 5520 5536 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test10 5536 5552 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test10 5552 5568 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test10 5568 5584 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test10 5584 5600 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test10 5600 5616 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test10 5616 5632 :=
  between_of_check (by decide +kernel)

theorem part10 : Between test10 5120 5632 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
