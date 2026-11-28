module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Catalogue geometry on 10-line indices 1024 through 1535

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order10
open Census.PackedDisk

def modes2 : Array ℕ := #[
  0x9200249049209201001248241200037249188180e36e49180237248dc72402492071c92482492412471b900023104924,
  0x8632d992480012410c9009230236c08248db7201048e48d8124024800004924924800900100120020004800920124924,
  0x9208009247249249190401048e400484904c0239210e00212400000588e485c81b6240248c011c90091b60b003209824,
  0x6da69b61b6d36db6dc92492492492490110825b82491c90310b20802460491b71b6d966492480090002481c123124020]

noncomputable def test2 (i : ℕ) := checkCode (N := 10) (by decide) (entry tab10 i) (codeAt modes2 (i % 512))

private theorem run0 : Between test2 1024 1040 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test2 1040 1056 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test2 1056 1072 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test2 1072 1088 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test2 1088 1104 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test2 1104 1120 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test2 1120 1136 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test2 1136 1152 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test2 1152 1168 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test2 1168 1184 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test2 1184 1200 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test2 1200 1216 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test2 1216 1232 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test2 1232 1248 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test2 1248 1264 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test2 1264 1280 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test2 1280 1296 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test2 1296 1312 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test2 1312 1328 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test2 1328 1344 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test2 1344 1360 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test2 1360 1376 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test2 1376 1392 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test2 1392 1408 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test2 1408 1424 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test2 1424 1440 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test2 1440 1456 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test2 1456 1472 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test2 1472 1488 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test2 1488 1504 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test2 1504 1520 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test2 1520 1536 :=
  between_of_check (by decide +kernel)

theorem part2 : Between test2 1024 1536 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order10
