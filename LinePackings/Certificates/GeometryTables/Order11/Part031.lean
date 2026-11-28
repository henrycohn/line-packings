module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 15872 through 16383

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes31 : Array ℕ := #[
  0x4d86db69b6d809b6d36db6db6db6db69b69b6db6da6db6da6d36da4db60009b6d36d36db2db6db6db2db6db6db61861b,
  0x2db65b6db6db6d809b6c32892936da49269a6da6da69a4d249b6db6924d24db4e36db6d36db4db6db6d34930d36c36db,
  0x6db6db6db0db6d96db6db6db65b6cb6da69b6db6196db4db4db21b4db6cb6db4db6db6d86db6db6d34d36db6504916cb,
  0x6db6596db6db6db6db6cb4cb6db6c16c36cb65a6c34db0002d96db6d34d244929b6da61b6936d36da4c360b6d16cb65b]

noncomputable def test31 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes31 (i % 512))

private theorem run0 : Between test31 15872 15888 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test31 15888 15904 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test31 15904 15920 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test31 15920 15936 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test31 15936 15952 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test31 15952 15968 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test31 15968 15984 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test31 15984 16000 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test31 16000 16016 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test31 16016 16032 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test31 16032 16048 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test31 16048 16064 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test31 16064 16080 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test31 16080 16096 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test31 16096 16112 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test31 16112 16128 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test31 16128 16144 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test31 16144 16160 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test31 16160 16176 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test31 16176 16192 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test31 16192 16208 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test31 16208 16224 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test31 16224 16240 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test31 16240 16256 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test31 16256 16272 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test31 16272 16288 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test31 16288 16304 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test31 16304 16320 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test31 16320 16336 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test31 16336 16352 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test31 16352 16368 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test31 16368 16384 :=
  between_of_check (by decide +kernel)

theorem part31 : Between test31 15872 16384 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
