module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 19456 through 19967

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes38 : Array ℕ := #[
  0x4d26d34d34db65960b2d14d149249149a49a69345b4d34d269a4d26d86c249a0d20920034102d06900480d96d9249208,
  0x4514d249249269241a4d269b49a6d840349a6900d34926d26126da6da49b4000d249a01309308249349849b69b4db493,
  0x49924b6d36d36da49a49b6da6802d32db4d34d04936db4d269249b4d241208b6934db69a0926db6c245000269a648212,
  0x4936924924924924d24d240240269249249a4d300a04a4906c845b69b2da49249a6d265b4d048969b4920926936cb2d3]

noncomputable def test38 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes38 (i % 512))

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

end LinePackings.Certificates.GeometryTables.Order11
