module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 36864 through 37288

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes72 : Array ℕ := #[
  0x12480000410412410080092482412600000000012002482490410012482400012010412440012082490080002492400,
  0x80092012410000000010012000480490402480010082482090412092490492090080412400490080412080080,
  0x6d12da69369a65b4db6db6db6db6db6db65b6db6db6db6db6db6db0036d269b65b6db6db6db6db4db6c36db6c0000000,
  0x20db6d869b69a6c10124d00d96d0098]

noncomputable def test72 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes72 (i % 512))

private theorem run0 : Between test72 36864 36880 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test72 36880 36896 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test72 36896 36912 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test72 36912 36928 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test72 36928 36944 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test72 36944 36960 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test72 36960 36976 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test72 36976 36992 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test72 36992 37008 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test72 37008 37024 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test72 37024 37040 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test72 37040 37056 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test72 37056 37072 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test72 37072 37088 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test72 37088 37104 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test72 37104 37120 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test72 37120 37136 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test72 37136 37152 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test72 37152 37168 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test72 37168 37184 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test72 37184 37200 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test72 37200 37216 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test72 37216 37232 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test72 37232 37248 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test72 37248 37264 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test72 37264 37280 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test72 37280 37289 :=
  between_of_check (by decide +kernel)

theorem part72 : Between test72 36864 37289 :=
  (Between.join (Between.join (Between.join (Between.join run0 (Between.join run1 run2)) (Between.join run3 (Between.join run4 run5))) (Between.join (Between.join run6 (Between.join run7 run8)) (Between.join (Between.join run9 run10) (Between.join run11 run12)))) (Between.join (Between.join (Between.join run13 (Between.join run14 run15)) (Between.join (Between.join run16 run17) (Between.join run18 run19))) (Between.join (Between.join run20 (Between.join run21 run22)) (Between.join (Between.join run23 run24) (Between.join run25 run26)))))

end LinePackings.Certificates.GeometryTables.Order11
