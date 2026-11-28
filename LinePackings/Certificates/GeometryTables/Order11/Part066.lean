module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 33792 through 34303

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes66 : Array ℕ := #[
  0x20a61020a4986d30926106806980836da08269a69b6134404c165b01369309b0992db480200000050000000040000000,
  0x2904c049249a6126900020000006826104c00830482c00000000004c201000000261301a6982cb0000024c0090293081,
  0x49249249a4900024104924080124c24d24924934924924924980026d841209849b69009265248201049a4080424002c9,
  0x984000d801b6100104836926980d00126c00920000904004c20c24800190824824000024c04916d26c0402482492492]

noncomputable def test66 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes66 (i % 512))

private theorem run0 : Between test66 33792 33808 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test66 33808 33824 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test66 33824 33840 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test66 33840 33856 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test66 33856 33872 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test66 33872 33888 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test66 33888 33904 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test66 33904 33920 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test66 33920 33936 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test66 33936 33952 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test66 33952 33968 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test66 33968 33984 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test66 33984 34000 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test66 34000 34016 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test66 34016 34032 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test66 34032 34048 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test66 34048 34064 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test66 34064 34080 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test66 34080 34096 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test66 34096 34112 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test66 34112 34128 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test66 34128 34144 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test66 34144 34160 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test66 34160 34176 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test66 34176 34192 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test66 34192 34208 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test66 34208 34224 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test66 34224 34240 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test66 34240 34256 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test66 34256 34272 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test66 34272 34288 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test66 34288 34304 :=
  between_of_check (by decide +kernel)

theorem part66 : Between test66 33792 34304 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
