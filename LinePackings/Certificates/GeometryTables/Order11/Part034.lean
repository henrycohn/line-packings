module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 17408 through 17919

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes34 : Array ℕ := #[
  0x6920db6db69a01201a2db6db6db6db6db6db6db69b6d36db6db6db4db6db6db6db6db25b6db6db6d36d34db6db6db6db,
  0x6d34da49b6db6db6db6d36db6db4da6db6db6db6db6cb4536d269b6db6db4db4d26d26d265b29b6d265a2d36db6da6d2,
  0x6132db4d96db6db4db6596db4db69b6d369b6da69a6db2cb4d34db6d269b68b6cb6db6db24b6db6da6db6db6db45b4da,
  0x4da6db6da6d34d20db69b6d369b6d26d24924d36904924db69249249a4d34da6d00036134d20d324001b09209b69a419]

noncomputable def test34 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes34 (i % 512))

private theorem run0 : Between test34 17408 17424 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test34 17424 17440 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test34 17440 17456 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test34 17456 17472 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test34 17472 17488 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test34 17488 17504 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test34 17504 17520 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test34 17520 17536 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test34 17536 17552 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test34 17552 17568 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test34 17568 17584 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test34 17584 17600 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test34 17600 17616 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test34 17616 17632 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test34 17632 17648 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test34 17648 17664 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test34 17664 17680 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test34 17680 17696 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test34 17696 17712 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test34 17712 17728 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test34 17728 17744 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test34 17744 17760 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test34 17760 17776 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test34 17776 17792 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test34 17792 17808 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test34 17808 17824 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test34 17824 17840 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test34 17840 17856 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test34 17856 17872 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test34 17872 17888 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test34 17888 17904 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test34 17904 17920 :=
  between_of_check (by decide +kernel)

theorem part34 : Between test34 17408 17920 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
