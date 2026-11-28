module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 11776 through 12287

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes23 : Array ℕ := #[
  0x6db6db69b6db6db6db6da6db6db6da6db6d36d26db6db6db6db6db6db6d36db6db6db6db6db6db6db6db6db6db6db6db,
  0x6db6db6db6db6da6db69b69a6936db6db6db6db6d36d36db6da6db6db6db6db6db6db6db6db6db6db69b6db6db6db6db,
  0x6db6db6db6db6db6db6db6db6db4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db8db6db6db8db6db6db4db6db,
  0x6d36d36db6db6db6db6db6db6db6db6db69b69b6db4db6db4dc6db6db49b6db6db6db6db71b6db6db6db6db6db6db6db]

noncomputable def test23 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes23 (i % 512))

private theorem run0 : Between test23 11776 11792 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test23 11792 11808 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test23 11808 11824 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test23 11824 11840 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test23 11840 11856 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test23 11856 11872 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test23 11872 11888 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test23 11888 11904 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test23 11904 11920 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test23 11920 11936 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test23 11936 11952 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test23 11952 11968 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test23 11968 11984 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test23 11984 12000 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test23 12000 12016 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test23 12016 12032 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test23 12032 12048 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test23 12048 12064 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test23 12064 12080 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test23 12080 12096 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test23 12096 12112 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test23 12112 12128 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test23 12128 12144 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test23 12144 12160 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test23 12160 12176 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test23 12176 12192 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test23 12192 12208 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test23 12208 12224 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test23 12224 12240 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test23 12240 12256 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test23 12256 12272 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test23 12272 12288 :=
  between_of_check (by decide +kernel)

theorem part23 : Between test23 11776 12288 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
