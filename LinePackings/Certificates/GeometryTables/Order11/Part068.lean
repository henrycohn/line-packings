module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 34816 through 35327

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes68 : Array ℕ := #[
  0x49b69b4d38804d161249b6d34924934926d269a49249a69a6806924926d260009b4d84826d349249a6d269a61a002690,
  0xda4934d26934db6db69b6c26d36c36d249b6d14822936c249a00349249249249349a6d069a61a69b49249269369b49a,
  0x41069201200309a4924da49249a4984c001349249309b0da4900926924db4da4c000809249a4d209249a6da6c2010400,
  0x49801b0926da49209269a6020120920000024924980820124904826d34d04924c241040109269a492092092612000080]

noncomputable def test68 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes68 (i % 512))

private theorem run0 : Between test68 34816 34832 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test68 34832 34848 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test68 34848 34864 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test68 34864 34880 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test68 34880 34896 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test68 34896 34912 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test68 34912 34928 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test68 34928 34944 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test68 34944 34960 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test68 34960 34976 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test68 34976 34992 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test68 34992 35008 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test68 35008 35024 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test68 35024 35040 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test68 35040 35056 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test68 35056 35072 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test68 35072 35088 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test68 35088 35104 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test68 35104 35120 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test68 35120 35136 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test68 35136 35152 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test68 35152 35168 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test68 35168 35184 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test68 35184 35200 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test68 35200 35216 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test68 35216 35232 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test68 35232 35248 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test68 35248 35264 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test68 35264 35280 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test68 35280 35296 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test68 35296 35312 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test68 35312 35328 :=
  between_of_check (by decide +kernel)

theorem part68 : Between test68 34816 35328 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
