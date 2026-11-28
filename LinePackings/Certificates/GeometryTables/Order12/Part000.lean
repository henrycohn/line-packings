module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 0 through 511

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes0 : Array ℕ := #[
  0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dc6e36db6db6db6db6db6db6db6db6db6db6db6db,
  0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6e391b6db6e36db6e36e371b6db6db6db6db8db6db6db6db,
  0x6db6db6db6db6e46db6db7236db6db6db6db6dc6db6db8db6db0db6db6dc6db8db6db6db6db6db6db6db6db6db6db6db,
  0x71b71b6db6db6db6e371b6da6db6db4db6db69b6db6db6db6db6db6db6db6db6db6db69b6db6db6db6db6db6db6db6db]

noncomputable def test0 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes0 (i % 512))

private theorem run0 : Between test0 0 16 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test0 16 32 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test0 32 48 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test0 48 64 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test0 64 80 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test0 80 96 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test0 96 112 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test0 112 128 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test0 128 144 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test0 144 160 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test0 160 176 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test0 176 192 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test0 192 208 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test0 208 224 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test0 224 240 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test0 240 256 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test0 256 272 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test0 272 288 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test0 288 304 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test0 304 320 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test0 320 336 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test0 336 352 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test0 352 368 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test0 368 384 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test0 384 400 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test0 400 416 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test0 416 432 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test0 432 448 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test0 448 464 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test0 464 480 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test0 480 496 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test0 496 512 :=
  between_of_check (by decide +kernel)

theorem part0 : Between test0 0 512 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
