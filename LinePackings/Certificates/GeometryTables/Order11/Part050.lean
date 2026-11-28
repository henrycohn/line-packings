module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 25600 through 26111

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes50 : Array ℕ := #[
  0x900184924120124d248049208269008309a0924d121141225224a45249128b2d249929b61049a4d368b251652090000,
  0x4184804800000804924904920904804004824104924904980d34d26100020404904904924d200001249249249249a400,
  0x6024492da4da0820980000026d96000000024026120820d8000042600008093002480018040611011200082610482448,
  0x4c108a4034d24822904c24884d10010500124832d24934904da6ca0030004d269b0084880826430000010890022482c9]

noncomputable def test50 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes50 (i % 512))

private theorem run0 : Between test50 25600 25616 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test50 25616 25632 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test50 25632 25648 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test50 25648 25664 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test50 25664 25680 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test50 25680 25696 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test50 25696 25712 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test50 25712 25728 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test50 25728 25744 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test50 25744 25760 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test50 25760 25776 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test50 25776 25792 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test50 25792 25808 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test50 25808 25824 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test50 25824 25840 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test50 25840 25856 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test50 25856 25872 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test50 25872 25888 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test50 25888 25904 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test50 25904 25920 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test50 25920 25936 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test50 25936 25952 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test50 25952 25968 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test50 25968 25984 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test50 25984 26000 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test50 26000 26016 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test50 26016 26032 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test50 26032 26048 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test50 26048 26064 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test50 26064 26080 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test50 26080 26096 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test50 26096 26112 :=
  between_of_check (by decide +kernel)

theorem part50 : Between test50 25600 26112 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
