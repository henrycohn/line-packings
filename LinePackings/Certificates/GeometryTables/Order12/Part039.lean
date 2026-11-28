module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 19968 through 20479

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes39 : Array ℕ := #[
  0x69a6da4db6d249371c8db69b69a49a4db4db6e39236db6db4da71c91b92391c72492391c91c71b71b6db6d86db6db69b,
  0x6936da6db6d34db4db6dc6e38e47249248e392472391c92472492492492491c8dc9248e392471c9249249239248d80db,
  0x92491b6d26e492449a4d24924938d369b4d37249248db71b6db4d369b6db9236db09b69b8db6936dc7226d36e489b6db,
  0x49b71801249b6da6da6dc6e36926d24926a37249239246db91c9248d24924949249249249249238d24927126d24936d4]

noncomputable def test39 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes39 (i % 512))

private theorem run0 : Between test39 19968 19984 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test39 19984 20000 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test39 20000 20016 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test39 20016 20032 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test39 20032 20048 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test39 20048 20064 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test39 20064 20080 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test39 20080 20096 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test39 20096 20112 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test39 20112 20128 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test39 20128 20144 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test39 20144 20160 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test39 20160 20176 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test39 20176 20192 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test39 20192 20208 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test39 20208 20224 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test39 20224 20240 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test39 20240 20256 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test39 20256 20272 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test39 20272 20288 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test39 20288 20304 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test39 20304 20320 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test39 20320 20336 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test39 20336 20352 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test39 20352 20368 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test39 20368 20384 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test39 20384 20400 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test39 20400 20416 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test39 20416 20432 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test39 20432 20448 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test39 20448 20464 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test39 20464 20480 :=
  between_of_check (by decide +kernel)

theorem part39 : Between test39 19968 20480 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
