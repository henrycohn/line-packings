module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 12800 through 13311

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes25 : Array ℕ := #[
  0x71b6db6db6db6db6db6db6db6db6db6db69389b6926db6db6d26db6db6d36db6db6936da6da4936936db6db6db6db69a,
  0x6db69b6db69b69b6db6d369a49b4d251b69b69b6db69b6db6db6db6da6db8db6db6db6db6db6db6db6db6d36db6db6db,
  0x6da69b6db4d361269269a4db6db6db6db4d36db6db69271b69b6e36d269a69269b69a69271b6db6da6db6936db6db6e3,
  0x6dc6db6da6da69269a6db6e36d34d24d26d38db6db6db71b6db71b4db6db6db6db4d36db4db6db6da69b69a6d209349a]

noncomputable def test25 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes25 (i % 512))

private theorem run0 : Between test25 12800 12816 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test25 12816 12832 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test25 12832 12848 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test25 12848 12864 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test25 12864 12880 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test25 12880 12896 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test25 12896 12912 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test25 12912 12928 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test25 12928 12944 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test25 12944 12960 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test25 12960 12976 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test25 12976 12992 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test25 12992 13008 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test25 13008 13024 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test25 13024 13040 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test25 13040 13056 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test25 13056 13072 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test25 13072 13088 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test25 13088 13104 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test25 13104 13120 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test25 13120 13136 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test25 13136 13152 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test25 13152 13168 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test25 13168 13184 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test25 13184 13200 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test25 13200 13216 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test25 13216 13232 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test25 13232 13248 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test25 13248 13264 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test25 13264 13280 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test25 13280 13296 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test25 13296 13312 :=
  between_of_check (by decide +kernel)

theorem part25 : Between test25 12800 13312 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
