module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 1024 through 1535

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes2 : Array ℕ := #[
  0x91a8d349b4928135224da72492471b4db40369a4da6d34da4da6d249249369a4936d26da6d34da6db71b6db6db010694,
  0x6924db69b4d34db69b6e349b4db69b4db71389a69289b4db69349369b89b71b4db49b6d36d84238db8db8c36e34a44d4,
  0x4d20180a24e471b69b6db6db6db6da6db6c24936d28925245044934124935246db69b6d34926c46db6db6da6d38db49a,
  0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6e36db6db6db6e36d8524482]

noncomputable def test2 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes2 (i % 512))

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

end LinePackings.Certificates.GeometryTables.Order12
