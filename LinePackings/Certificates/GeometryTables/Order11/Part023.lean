module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 11776 through 12287

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes23 : Array ℕ := #[
  0x48a08a44a24208a4924924926922010824934900924d149068249249029269b6c36d90d26d369b49b6da4d04db6c00db,
  0xdb2596db4cb60328805a48a4096d369a09260b2d12094090534934da24b04300368b6db4c900b25109228a482008410,
  0xd209249049a6924902916d34d24d26826db6da6936db69b6db6da6db0000db65248b4d349b69a4db60b6c36db4d16c0,
  0x4d340004b49a4d049269b6924c20004d169a49241241b6594db6db65360101164061069a00021045a49a492083259282]

noncomputable def test23 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes23 (i % 512))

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

end LinePackings.Certificates.GeometryTables.Order11
