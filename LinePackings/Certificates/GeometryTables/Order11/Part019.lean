module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 9728 through 10239

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes19 : Array ℕ := #[
  0x4db6da49249209b4db4906db6da6d20db4d849a6db6c06db6c36d869b6da6db6db6db69b69b25a4536db6db6db61b6db,
  0x6124024c24c24120024524924882124924492492d049249249349249249224a4024124914924924924d84904034036db,
  0x61241b6526db4db6d249325b6536da6da6d36d369809869b6d36cb2536db6db6db6d96db6db6db2db6d96d26db6922db,
  0x6db0db6530da24825a6996cb2cb2586db6d860b6924db4c26db6db6c92db6804c36c801b2c06d36024c30ca49b2db6db]

noncomputable def test19 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes19 (i % 512))

private theorem run0 : Between test19 9728 9744 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test19 9744 9760 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test19 9760 9776 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test19 9776 9792 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test19 9792 9808 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test19 9808 9824 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test19 9824 9840 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test19 9840 9856 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test19 9856 9872 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test19 9872 9888 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test19 9888 9904 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test19 9904 9920 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test19 9920 9936 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test19 9936 9952 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test19 9952 9968 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test19 9968 9984 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test19 9984 10000 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test19 10000 10016 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test19 10016 10032 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test19 10032 10048 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test19 10048 10064 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test19 10064 10080 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test19 10080 10096 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test19 10096 10112 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test19 10112 10128 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test19 10128 10144 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test19 10144 10160 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test19 10160 10176 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test19 10176 10192 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test19 10192 10208 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test19 10208 10224 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test19 10224 10240 :=
  between_of_check (by decide +kernel)

theorem part19 : Between test19 9728 10240 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
