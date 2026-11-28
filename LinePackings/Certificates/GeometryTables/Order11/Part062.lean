module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 31744 through 32255

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes62 : Array ℕ := #[
  0x248208009000200008000049000048000108040200000005000248001200241249349049849009009a012482493492,
  0x49000248241048249029001169124140a24001249248800009249044249248a492412442000092012492002492493691,
  0x4804020122520004900024924824912480d24914922124924900924920924924984924924924924024924924d2492692,
  0x4924d86c26d24934106580da6934934924930936936c24900000004924924130126d26824130004020034d241349a002]

noncomputable def test62 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes62 (i % 512))

private theorem run0 : Between test62 31744 31760 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test62 31760 31776 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test62 31776 31792 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test62 31792 31808 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test62 31808 31824 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test62 31824 31840 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test62 31840 31856 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test62 31856 31872 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test62 31872 31888 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test62 31888 31904 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test62 31904 31920 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test62 31920 31936 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test62 31936 31952 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test62 31952 31968 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test62 31968 31984 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test62 31984 32000 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test62 32000 32016 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test62 32016 32032 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test62 32032 32048 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test62 32048 32064 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test62 32064 32080 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test62 32080 32096 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test62 32096 32112 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test62 32112 32128 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test62 32128 32144 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test62 32144 32160 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test62 32160 32176 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test62 32176 32192 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test62 32192 32208 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test62 32208 32224 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test62 32224 32240 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test62 32240 32256 :=
  between_of_check (by decide +kernel)

theorem part62 : Between test62 31744 32256 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
