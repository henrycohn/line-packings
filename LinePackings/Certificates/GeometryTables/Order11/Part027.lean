module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 13824 through 14335

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes27 : Array ℕ := #[
  0x49b41249041249a4d34926926934934d249a49241369369a49b69a4db4db4d349241269a6d924a60001009201049a080,
  0x64b24949b6934d36d349b4d36d24924036db6db6c04d26da6da61249269b6d36db49349340049a4906904db6da61341a,
  0x134d369b4da4936d20120000934134c24904826da6024da6db4da6d34db4da6da6d369b6db4d86804026da6db4db6c3,
  0x6db6d26db6db69b6db6db6db6db69b6db0d309269a6934db0924da4db4926d86db4d24d36c06d369869b0d24d2612402]

noncomputable def test27 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes27 (i % 512))

private theorem run0 : Between test27 13824 13840 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test27 13840 13856 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test27 13856 13872 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test27 13872 13888 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test27 13888 13904 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test27 13904 13920 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test27 13920 13936 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test27 13936 13952 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test27 13952 13968 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test27 13968 13984 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test27 13984 14000 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test27 14000 14016 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test27 14016 14032 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test27 14032 14048 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test27 14048 14064 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test27 14064 14080 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test27 14080 14096 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test27 14096 14112 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test27 14112 14128 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test27 14128 14144 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test27 14144 14160 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test27 14160 14176 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test27 14176 14192 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test27 14192 14208 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test27 14208 14224 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test27 14224 14240 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test27 14240 14256 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test27 14256 14272 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test27 14272 14288 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test27 14288 14304 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test27 14304 14320 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test27 14320 14336 :=
  between_of_check (by decide +kernel)

theorem part27 : Between test27 13824 14336 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
