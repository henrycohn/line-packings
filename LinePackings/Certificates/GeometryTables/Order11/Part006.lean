module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 3072 through 3583

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes6 : Array ℕ := #[
  0x69b6db6da4020930d24934d86d369b49a69b4db0db69b6d249249249248201049249269009a6d249b6db6936d24d24d3,
  0x2db65b6c301a2c92ca24a4d14d101241269249a41249249369841b6db6db6db6926db6d16db69a4db6db6db6db6db6db,
  0x25200b6da6da6db6da6db6db6db6db6db65b6db6524db69b6db6db6db6db6db6db4d36db6db6db6db6db6db6db6db0d9,
  0x49b6db4d00936db0986db6d84da4db6db2492cb49a6136db69a69269a64924b6db4926db6d92cb4926da69a242481009]

noncomputable def test6 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes6 (i % 512))

private theorem run0 : Between test6 3072 3088 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test6 3088 3104 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test6 3104 3120 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test6 3120 3136 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test6 3136 3152 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test6 3152 3168 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test6 3168 3184 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test6 3184 3200 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test6 3200 3216 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test6 3216 3232 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test6 3232 3248 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test6 3248 3264 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test6 3264 3280 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test6 3280 3296 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test6 3296 3312 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test6 3312 3328 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test6 3328 3344 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test6 3344 3360 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test6 3360 3376 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test6 3376 3392 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test6 3392 3408 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test6 3408 3424 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test6 3424 3440 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test6 3440 3456 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test6 3456 3472 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test6 3472 3488 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test6 3488 3504 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test6 3504 3520 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test6 3520 3536 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test6 3536 3552 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test6 3552 3568 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test6 3568 3584 :=
  between_of_check (by decide +kernel)

theorem part6 : Between test6 3072 3584 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
