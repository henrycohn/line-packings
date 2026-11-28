module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 32768 through 33279

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes64 : Array ℕ := #[
  0x49269a48008040249a4924db49b4d209849261308369009249349369b49a6d349a69869009809a0934120026d0418093,
  0x9041309249368369248209061249249a0020184124900020024d04920904924126104834d30986104c249369249249a,
  0x6c060261249a6d20d240049249a61b4984000000c34d0012480480082000000002082482002012012412492492402092,
  0x4824124824000004920026004900020d04804000000d24c24004800006820d2410082003092498000092692498092403]

noncomputable def test64 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes64 (i % 512))

private theorem run0 : Between test64 32768 32784 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test64 32784 32800 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test64 32800 32816 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test64 32816 32832 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test64 32832 32848 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test64 32848 32864 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test64 32864 32880 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test64 32880 32896 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test64 32896 32912 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test64 32912 32928 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test64 32928 32944 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test64 32944 32960 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test64 32960 32976 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test64 32976 32992 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test64 32992 33008 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test64 33008 33024 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test64 33024 33040 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test64 33040 33056 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test64 33056 33072 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test64 33072 33088 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test64 33088 33104 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test64 33104 33120 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test64 33120 33136 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test64 33136 33152 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test64 33152 33168 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test64 33168 33184 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test64 33184 33200 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test64 33200 33216 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test64 33216 33232 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test64 33232 33248 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test64 33248 33264 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test64 33264 33280 :=
  between_of_check (by decide +kernel)

theorem part64 : Between test64 32768 33280 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
