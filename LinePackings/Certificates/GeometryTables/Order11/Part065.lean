module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 33280 through 33791

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes65 : Array ℕ := #[
  0x48040341341b4000092000486804004400c02124924c24d309000101348000a48209209a692008400402040088010412,
  0x4d04c00c26ca4934d308a4c00100124920124800000000000000000022000400484900102124100934430434d2690092,
  0x1a0106000020004014934412902124924d22126000d101000249840001000000269248209309041b0004d0601241202,
  0x104a4904914924c240361021a0024000000000984d301860060269200260900008000869a4120824d904b0d3080492]

noncomputable def test65 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes65 (i % 512))

private theorem run0 : Between test65 33280 33296 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test65 33296 33312 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test65 33312 33328 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test65 33328 33344 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test65 33344 33360 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test65 33360 33376 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test65 33376 33392 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test65 33392 33408 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test65 33408 33424 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test65 33424 33440 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test65 33440 33456 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test65 33456 33472 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test65 33472 33488 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test65 33488 33504 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test65 33504 33520 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test65 33520 33536 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test65 33536 33552 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test65 33552 33568 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test65 33568 33584 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test65 33584 33600 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test65 33600 33616 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test65 33616 33632 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test65 33632 33648 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test65 33648 33664 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test65 33664 33680 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test65 33680 33696 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test65 33696 33712 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test65 33712 33728 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test65 33728 33744 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test65 33744 33760 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test65 33760 33776 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test65 33776 33792 :=
  between_of_check (by decide +kernel)

theorem part65 : Between test65 33280 33792 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
