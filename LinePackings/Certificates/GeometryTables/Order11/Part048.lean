module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 24576 through 25087

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes48 : Array ℕ := #[
  0x2d249a0024936190d94136db49a48924048360311b2916120514194126936da09241a61a49228000349b49b44a2db4db,
  0x69a6c069b6d809349a4824924d34934db6c24da6da69849a6924da6da0092526032c12010114504924ca492012492289,
  0x4184120000904034da49341b6024024926d34926924d26da6926c24d249349269a4d24924924d24d2490092492402492,
  0x69b0004924920924924da4926d36d34934924d369a4d26926d249249249240009201249a4936da6db6db6db4db6c0000]

noncomputable def test48 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes48 (i % 512))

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

end LinePackings.Certificates.GeometryTables.Order11
