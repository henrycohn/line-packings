module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 10752 through 11263

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes21 : Array ℕ := #[
  0x6e34dc89b6db4d249a49c91b69b71b6dc6db6dc69b0006da6db6dc6db6db6db6db4db49b71b6db6c00e08934db6db6db,
  0x6da49369b6d24d369b6d36db69a6db69b6db6db4936db4db69b4934d369b6db69b6db4dc6db8db6db6db8db6dc6db4da,
  0x6db6db6db6db6db6da6db6db69a6926db6d36db4db71b6d36da6db6db6db4db8dc6db6db71b6db71b6db6da6dc6db4db,
  0x6db6db4db4d24936d36da69b6da69b49049369849a6db4db69b6da6da4936d36db6da6db4db6da6db6db6d36db6db6db]

noncomputable def test21 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes21 (i % 512))

private theorem run0 : Between test21 10752 10768 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test21 10768 10784 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test21 10784 10800 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test21 10800 10816 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test21 10816 10832 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test21 10832 10848 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test21 10848 10864 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test21 10864 10880 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test21 10880 10896 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test21 10896 10912 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test21 10912 10928 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test21 10928 10944 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test21 10944 10960 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test21 10960 10976 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test21 10976 10992 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test21 10992 11008 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test21 11008 11024 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test21 11024 11040 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test21 11040 11056 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test21 11056 11072 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test21 11072 11088 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test21 11088 11104 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test21 11104 11120 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test21 11120 11136 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test21 11136 11152 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test21 11152 11168 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test21 11168 11184 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test21 11184 11200 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test21 11200 11216 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test21 11216 11232 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test21 11232 11248 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test21 11248 11264 :=
  between_of_check (by decide +kernel)

theorem part21 : Between test21 10752 11264 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
