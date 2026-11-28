module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 4096 through 4607

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes8 : Array ℕ := #[
  0x9239238dc71c6db8db8db71b9238238e48db6db6e36db6db6db6e36db91b6db6db6db6db8db71b6dc71c91b6e46db8db,
  0x91c71b8e39238e36db6e38db6db6e492371c8dc72371c9249249247249248e46e391c9249249239249248e491c91c724,
  0x92471c72472471c71c91c91c72371b6dc71c92492492491c91c92471b9248db6e472491c9248e47249249236db6e391c,
  0x71b6e38db6db6db6db6dc8db6db69a6db6db69b6db6db6db6db8db6db6db6db6db6db6da6db6db6db6dc924924924924]

noncomputable def test8 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes8 (i % 512))

private theorem run0 : Between test8 4096 4112 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test8 4112 4128 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test8 4128 4144 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test8 4144 4160 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test8 4160 4176 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test8 4176 4192 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test8 4192 4208 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test8 4208 4224 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test8 4224 4240 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test8 4240 4256 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test8 4256 4272 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test8 4272 4288 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test8 4288 4304 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test8 4304 4320 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test8 4320 4336 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test8 4336 4352 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test8 4352 4368 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test8 4368 4384 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test8 4384 4400 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test8 4400 4416 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test8 4416 4432 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test8 4432 4448 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test8 4448 4464 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test8 4464 4480 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test8 4480 4496 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test8 4496 4512 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test8 4512 4528 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test8 4528 4544 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test8 4544 4560 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test8 4560 4576 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test8 4576 4592 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test8 4592 4608 :=
  between_of_check (by decide +kernel)

theorem part8 : Between test8 4096 4608 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
