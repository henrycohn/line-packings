module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 35840 through 36351

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes70 : Array ℕ := #[
  0x410010492492480000000000000000000000000082400000000000410482002490480092492000400412400280080010,
  0x4924c0490492492492090092412410082451000082492492482012012492092000012092492092492492492490000400,
  0x69249a6800124930804da4126924924d369269269800a402000012000002000080092492490080602410482410000090,
  0x20000000041000000241001249269240260249209b0926824804936934804d24924920124800930d0488000090482492]

noncomputable def test70 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes70 (i % 512))

private theorem run0 : Between test70 35840 35856 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test70 35856 35872 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test70 35872 35888 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test70 35888 35904 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test70 35904 35920 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test70 35920 35936 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test70 35936 35952 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test70 35952 35968 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test70 35968 35984 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test70 35984 36000 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test70 36000 36016 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test70 36016 36032 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test70 36032 36048 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test70 36048 36064 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test70 36064 36080 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test70 36080 36096 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test70 36096 36112 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test70 36112 36128 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test70 36128 36144 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test70 36144 36160 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test70 36160 36176 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test70 36176 36192 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test70 36192 36208 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test70 36208 36224 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test70 36224 36240 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test70 36240 36256 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test70 36256 36272 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test70 36272 36288 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test70 36288 36304 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test70 36304 36320 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test70 36320 36336 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test70 36336 36352 :=
  between_of_check (by decide +kernel)

theorem part70 : Between test70 35840 36352 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
