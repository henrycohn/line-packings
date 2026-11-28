module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 19456 through 19967

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes38 : Array ℕ := #[
  0x6da4db6da4db69a71c91b71b6936db4da69b6db69a6db4db69b69b6db4db6db69b6e49244d36dc6e491c8e4924924924,
  0x6db69b6db6db6db6db71b6db91b6dc71b6db71b6db91b9238dc9236e371b6db6db6db4db6db6db6db6d36db71b4d36db,
  0x6048d86db7136db6db6e26db69b49389b6db6db6db6e36db71b71b71b92491c6db8db6d86db6db6db6db6da6db6db6db,
  0x6db6db6db69b6db4db6db6db6db6db6db6db6db6db9249248e39239247239248e38e491c91b8dc6dc6db6db8db6db6db]

noncomputable def test38 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes38 (i % 512))

private theorem run0 : Between test38 19456 19472 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test38 19472 19488 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test38 19488 19504 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test38 19504 19520 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test38 19520 19536 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test38 19536 19552 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test38 19552 19568 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test38 19568 19584 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test38 19584 19600 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test38 19600 19616 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test38 19616 19632 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test38 19632 19648 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test38 19648 19664 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test38 19664 19680 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test38 19680 19696 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test38 19696 19712 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test38 19712 19728 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test38 19728 19744 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test38 19744 19760 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test38 19760 19776 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test38 19776 19792 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test38 19792 19808 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test38 19808 19824 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test38 19824 19840 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test38 19840 19856 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test38 19856 19872 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test38 19872 19888 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test38 19888 19904 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test38 19904 19920 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test38 19920 19936 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test38 19936 19952 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test38 19952 19968 :=
  between_of_check (by decide +kernel)

theorem part38 : Between test38 19456 19968 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
