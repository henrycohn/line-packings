module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 7680 through 8191

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes15 : Array ℕ := #[
  0x48a69128964a2d24504ca49249369a64964969a65a49a4934da69b2536d36d34804db6db29b6db6db0026da6514992c8,
  0x49201249000a4d269349249b6da4ca4d249a0924d345b48a29128a492490410412492482492493490499090490010002,
  0x4da6db6db6db6da6db6db69369b6db69b4db6d26db6db6db6da2d24da4d36db6d26db69340a250002012492493010410,
  0x6932db4da69b6db6db6db6db4124924926106db6db6db61b6db6db69a4514db6db6904004936db6db6da4926c349b69b]

noncomputable def test15 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes15 (i % 512))

private theorem run0 : Between test15 7680 7696 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test15 7696 7712 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test15 7712 7728 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test15 7728 7744 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test15 7744 7760 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test15 7760 7776 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test15 7776 7792 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test15 7792 7808 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test15 7808 7824 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test15 7824 7840 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test15 7840 7856 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test15 7856 7872 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test15 7872 7888 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test15 7888 7904 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test15 7904 7920 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test15 7920 7936 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test15 7936 7952 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test15 7952 7968 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test15 7968 7984 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test15 7984 8000 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test15 8000 8016 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test15 8016 8032 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test15 8032 8048 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test15 8048 8064 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test15 8064 8080 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test15 8080 8096 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test15 8096 8112 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test15 8112 8128 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test15 8128 8144 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test15 8144 8160 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test15 8160 8176 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test15 8176 8192 :=
  between_of_check (by decide +kernel)

theorem part15 : Between test15 7680 8192 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
