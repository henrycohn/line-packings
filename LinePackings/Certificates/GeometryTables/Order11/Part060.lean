module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 30720 through 31231

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes60 : Array ℕ := #[
  0x49249a49249249a4934d249049249a49269349a0024926936104924900924924924920004900d2410212000002492002,
  0x4924920120924924934900024924126920124924000912da4924d269b44a4924926124934520414924c9280492492492,
  0x220000001200000049041000000000a49249248240000201049249841041249248249049349a491212492492400000,
  0x4c24934c100000208a4910084c049a008010000409292402080090000010491082410000002080410492092498493400]

noncomputable def test60 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes60 (i % 512))

private theorem run0 : Between test60 30720 30736 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test60 30736 30752 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test60 30752 30768 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test60 30768 30784 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test60 30784 30800 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test60 30800 30816 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test60 30816 30832 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test60 30832 30848 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test60 30848 30864 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test60 30864 30880 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test60 30880 30896 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test60 30896 30912 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test60 30912 30928 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test60 30928 30944 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test60 30944 30960 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test60 30960 30976 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test60 30976 30992 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test60 30992 31008 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test60 31008 31024 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test60 31024 31040 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test60 31040 31056 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test60 31056 31072 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test60 31072 31088 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test60 31088 31104 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test60 31104 31120 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test60 31120 31136 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test60 31136 31152 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test60 31152 31168 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test60 31168 31184 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test60 31184 31200 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test60 31200 31216 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test60 31216 31232 :=
  between_of_check (by decide +kernel)

theorem part60 : Between test60 30720 31232 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
