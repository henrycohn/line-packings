module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 24576 through 25087

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes48 : Array ℕ := #[
  0x9249149149124a291c89c8dc72249251249249449a4924d26d269291251249a9246926d38d36d24926924948e44924d2,
  0x9248124948026928a491b8924945145149249124944927124da4926a44924da41249b50492492492492492491c924924,
  0x49a69a4924d249a4924a24924d36a349b69a49a8927204e491252349252249a4db69a4000924048904d251249a424493,
  0x8944924924d24924934d24d272289289249349249a6924d392369249249b49349391a49249b69b693492492492492492]

noncomputable def test48 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes48 (i % 512))

private theorem run0 : Between test48 24576 24592 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test48 24592 24608 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test48 24608 24624 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test48 24624 24640 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test48 24640 24656 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test48 24656 24672 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test48 24672 24688 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test48 24688 24704 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test48 24704 24720 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test48 24720 24736 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test48 24736 24752 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test48 24752 24768 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test48 24768 24784 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test48 24784 24800 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test48 24800 24816 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test48 24816 24832 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test48 24832 24848 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test48 24848 24864 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test48 24864 24880 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test48 24880 24896 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test48 24896 24912 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test48 24912 24928 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test48 24928 24944 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test48 24944 24960 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test48 24960 24976 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test48 24976 24992 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test48 24992 25008 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test48 25008 25024 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test48 25024 25040 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test48 25040 25056 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test48 25056 25072 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test48 25072 25088 :=
  between_of_check (by decide +kernel)

theorem part48 : Between test48 24576 25088 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
