module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 31232 through 31743

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes61 : Array ℕ := #[
  0x804924924804824104920824106104930824912920124d2490490492492092492680480493412410008490492498492,
  0x924924824924c00124920000924904d2612000010000092482482442008008408000208480000011000000008490000,
  0x4934104800924924004920000000800800100000100000924104824924120924924924920924926d2492492480482492,
  0x49801249b0924904924000004124924004100004c000049249808240049249248a69349249241201241249249a492492]

noncomputable def test61 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes61 (i % 512))

private theorem run0 : Between test61 31232 31248 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test61 31248 31264 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test61 31264 31280 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test61 31280 31296 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test61 31296 31312 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test61 31312 31328 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test61 31328 31344 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test61 31344 31360 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test61 31360 31376 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test61 31376 31392 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test61 31392 31408 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test61 31408 31424 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test61 31424 31440 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test61 31440 31456 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test61 31456 31472 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test61 31472 31488 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test61 31488 31504 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test61 31504 31520 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test61 31520 31536 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test61 31536 31552 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test61 31552 31568 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test61 31568 31584 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test61 31584 31600 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test61 31600 31616 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test61 31616 31632 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test61 31632 31648 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test61 31648 31664 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test61 31664 31680 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test61 31680 31696 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test61 31696 31712 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test61 31712 31728 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test61 31728 31744 :=
  between_of_check (by decide +kernel)

theorem part61 : Between test61 31232 31744 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
