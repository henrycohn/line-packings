module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 18432 through 18943

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes36 : Array ℕ := #[
  0x41049249a6026824d041a49249241049249208068369260209a4924920824926da4934da6c34d80824026000d84ca41a,
  0x6820db68369b6920104d20da69349269800009b68261a49369a49a4c0002400012400492092492002092412492092492,
  0x6822136c36926d800a09269a40001009965201a6d341869b4d00092d909009349a61a6924924934924d34d24d2600093,
  0x1b6820930d369a69a4da69009a2d301b4d96d009205121248849b0134d30da4d30da4d36900824d00904980906c9099]

noncomputable def test36 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes36 (i % 512))

private theorem run0 : Between test36 18432 18448 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test36 18448 18464 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test36 18464 18480 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test36 18480 18496 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test36 18496 18512 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test36 18512 18528 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test36 18528 18544 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test36 18544 18560 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test36 18560 18576 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test36 18576 18592 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test36 18592 18608 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test36 18608 18624 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test36 18624 18640 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test36 18640 18656 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test36 18656 18672 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test36 18672 18688 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test36 18688 18704 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test36 18704 18720 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test36 18720 18736 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test36 18736 18752 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test36 18752 18768 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test36 18768 18784 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test36 18784 18800 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test36 18800 18816 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test36 18816 18832 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test36 18832 18848 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test36 18848 18864 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test36 18864 18880 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test36 18880 18896 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test36 18896 18912 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test36 18912 18928 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test36 18928 18944 :=
  between_of_check (by decide +kernel)

theorem part36 : Between test36 18432 18944 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
