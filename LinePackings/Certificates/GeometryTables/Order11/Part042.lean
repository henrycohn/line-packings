module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 21504 through 22015

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes42 : Array ℕ := #[
  0x61269248209a0830c340009825001840049a4804db4d32980024100102924100924124da4904d26d349248049b690090,
  0x29240049349b6c248049a4134d34000800130db49269a4934924da6db2db0124124936924924934da6db6db602000692,
  0x6986924892520000802524d249a4536d36db6104da4926924db4d249249340241260009129148200000001201269a499,
  0x4924936d369b4db6d36d269248949241249269b4924926934db09b6c20494824030db41a65841a69a0016db4804c22c8]

noncomputable def test42 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes42 (i % 512))

private theorem run0 : Between test42 21504 21520 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test42 21520 21536 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test42 21536 21552 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test42 21552 21568 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test42 21568 21584 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test42 21584 21600 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test42 21600 21616 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test42 21616 21632 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test42 21632 21648 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test42 21648 21664 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test42 21664 21680 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test42 21680 21696 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test42 21696 21712 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test42 21712 21728 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test42 21728 21744 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test42 21744 21760 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test42 21760 21776 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test42 21776 21792 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test42 21792 21808 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test42 21808 21824 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test42 21824 21840 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test42 21840 21856 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test42 21856 21872 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test42 21872 21888 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test42 21888 21904 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test42 21904 21920 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test42 21920 21936 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test42 21936 21952 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test42 21952 21968 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test42 21968 21984 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test42 21984 22000 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test42 22000 22016 :=
  between_of_check (by decide +kernel)

theorem part42 : Between test42 21504 22016 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
