module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 25088 through 25599

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes49 : Array ℕ := #[
  0x2d26c949a48b6db2514892524926924936db41a49041248249a4924d24d849249a49069b69b6db4db492402080493602,
  0x4db0da6532d20926524d32db6db4db6db6db69b6db64964948800269a4d249261b48a69a49368a4d24806d96c3649690,
  0x6db4d248009248249b6c92986c36000d269a6d14430c08c269a6db6d06cb6d86db4920804004800d241b0d00c2418603,
  0x924c20020126814936db6cb6da49009229260049349b4a36d20900006d84000004004d30004910d36d32db6cb6c36db]

noncomputable def test49 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes49 (i % 512))

private theorem run0 : Between test49 25088 25104 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test49 25104 25120 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test49 25120 25136 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test49 25136 25152 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test49 25152 25168 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test49 25168 25184 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test49 25184 25200 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test49 25200 25216 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test49 25216 25232 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test49 25232 25248 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test49 25248 25264 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test49 25264 25280 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test49 25280 25296 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test49 25296 25312 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test49 25312 25328 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test49 25328 25344 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test49 25344 25360 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test49 25360 25376 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test49 25376 25392 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test49 25392 25408 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test49 25408 25424 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test49 25424 25440 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test49 25440 25456 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test49 25456 25472 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test49 25472 25488 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test49 25488 25504 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test49 25504 25520 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test49 25520 25536 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test49 25536 25552 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test49 25552 25568 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test49 25568 25584 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test49 25584 25600 :=
  between_of_check (by decide +kernel)

theorem part49 : Between test49 25088 25600 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
