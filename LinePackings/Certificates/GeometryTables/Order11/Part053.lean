module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 27136 through 27647

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes53 : Array ℕ := #[
  0x6db4d349a00349b6900900924d24800d04d269200269b0824924934924d249249249249369249b0936934924936d0600,
  0x49369a4da0924004db69b6906d269b6d20900000000000004104d2000000400490482492092002012400000480000080,
  0x104104924924124924124124c24930820924924900804004926d24924800126004920000124900806184d269b482412,
  0x834924936124d84024924900900926d24d249a49249249249201248001048240269249041a4934924904da402492090]

noncomputable def test53 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes53 (i % 512))

private theorem run0 : Between test53 27136 27152 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test53 27152 27168 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test53 27168 27184 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test53 27184 27200 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test53 27200 27216 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test53 27216 27232 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test53 27232 27248 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test53 27248 27264 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test53 27264 27280 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test53 27280 27296 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test53 27296 27312 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test53 27312 27328 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test53 27328 27344 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test53 27344 27360 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test53 27360 27376 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test53 27376 27392 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test53 27392 27408 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test53 27408 27424 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test53 27424 27440 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test53 27440 27456 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test53 27456 27472 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test53 27472 27488 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test53 27488 27504 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test53 27504 27520 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test53 27520 27536 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test53 27536 27552 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test53 27552 27568 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test53 27568 27584 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test53 27584 27600 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test53 27600 27616 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test53 27616 27632 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test53 27632 27648 :=
  between_of_check (by decide +kernel)

theorem part53 : Between test53 27136 27648 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
