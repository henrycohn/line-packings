module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 3072 through 3583

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes6 : Array ℕ := #[
  0x6dc6e39238db6dc6db7249249249246e372391b6db9238e36e49246db8dc91c8dc72471b71c9249236db6db6e46db6dc,
  0x8db6db6db6db7236db6e371b9246e371b6db8dc71b6db72471b7236db6dc71b6db6dc6db9246dc6dc8db6dc6db6e3923,
  0x8db8e46e38db9238e39238db9248e492492372492491c6db71c6e491b6e46db6db6db71c6e36db6db6db71c8dc6e4924,
  0x92371c6db6dc6dc6e46db6db71b71c92371b6db71b71b6e49238e36e48e36dc6db71b6db8db6db6db6db71c7237248db]

noncomputable def test6 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes6 (i % 512))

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

end LinePackings.Certificates.GeometryTables.Order12
