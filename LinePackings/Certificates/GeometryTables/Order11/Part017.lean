module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 8704 through 9215

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes17 : Array ℕ := #[
  0x4d24d36d809249208225041b4d26c26d24820924da49241241048a0824830800000096d34db4c00d30db61a412402492,
  0x9a6db6d30db4126db6d844840000924309349124948a49048925249009009225225209269a69369a6934c269968a492,
  0x348029b09b6d249a6984024826926d84db4986db6d36db4924500800930034900534d84db4034c36db6c24824d24da,
  0x4804c80490020180034c249001008249b4d26d36d164b6da00104125b6da4d20826db4db6db6404d26d969b0db60001a]

noncomputable def test17 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes17 (i % 512))

private theorem run0 : Between test17 8704 8720 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test17 8720 8736 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test17 8736 8752 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test17 8752 8768 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test17 8768 8784 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test17 8784 8800 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test17 8800 8816 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test17 8816 8832 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test17 8832 8848 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test17 8848 8864 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test17 8864 8880 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test17 8880 8896 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test17 8896 8912 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test17 8912 8928 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test17 8928 8944 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test17 8944 8960 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test17 8960 8976 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test17 8976 8992 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test17 8992 9008 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test17 9008 9024 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test17 9024 9040 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test17 9040 9056 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test17 9056 9072 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test17 9072 9088 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test17 9088 9104 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test17 9104 9120 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test17 9120 9136 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test17 9136 9152 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test17 9152 9168 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test17 9168 9184 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test17 9184 9200 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test17 9200 9216 :=
  between_of_check (by decide +kernel)

theorem part17 : Between test17 8704 9216 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
