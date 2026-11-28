module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.Bounds

/-! # Gram checks for row 29512 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_10_gram1_run : box29512_10_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram0_left

private def box29512_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram0_left 0 0 0 8 (118224929257558) false).map Grid.toRows)
private def box29512_10_gram1_left : Option (Grid 12) := box29512_10_gram1_leftRows.map Grid.ofRows
private theorem box29512_10_gram1_left_eq : splitChild? row29512Orientation.signs box29512_10_gram0_left 0 0 0 8 (118224929257558) false = box29512_10_gram1_left := by decide +kernel

private def box29512_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram0_left 0 0 0 8 (118224929257558) true).map Grid.toRows)
private def box29512_10_gram1_right : Option (Grid 12) := box29512_10_gram1_rightRows.map Grid.ofRows
private theorem box29512_10_gram1_right_eq : splitChild? row29512Orientation.signs box29512_10_gram0_left 0 0 0 8 (118224929257558) true = box29512_10_gram1_right := by decide +kernel

private theorem box29512_10_gram2_run : box29512_10_gram1_left.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram1_left :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram1_left

private def box29512_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram1_left 0 0 4 8 (-161990188302143) false).map Grid.toRows)
private def box29512_10_gram2_left : Option (Grid 12) := box29512_10_gram2_leftRows.map Grid.ofRows
private theorem box29512_10_gram2_left_eq : splitChild? row29512Orientation.signs box29512_10_gram1_left 0 0 4 8 (-161990188302143) false = box29512_10_gram2_left := by decide +kernel

private def box29512_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram1_left 0 0 4 8 (-161990188302143) true).map Grid.toRows)
private def box29512_10_gram2_right : Option (Grid 12) := box29512_10_gram2_rightRows.map Grid.ofRows
private theorem box29512_10_gram2_right_eq : splitChild? row29512Orientation.signs box29512_10_gram1_left 0 0 4 8 (-161990188302143) true = box29512_10_gram2_right := by decide +kernel

private def box29512_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram2_left.bind (run row29512Orientation.signs 17 0x804383a0a098a985a98485a395839483954190418340843054a885a3948380438340))).map Grid.toRows)
private def box29512_10_gram3_run0 : Option (Grid 12) := box29512_10_gram3_run0Rows.map Grid.ofRows
private theorem box29512_10_gram3_run0_eq : (box29512_10_gram2_left.bind (run row29512Orientation.signs 17 0x804383a0a098a985a98485a395839483954190418340843054a885a3948380438340)) = box29512_10_gram3_run0 := by decide +kernel

private theorem box29512_10_gram3_run : box29512_10_gram2_left.bind (run row29512Orientation.signs 17 0x804383a0a098a985a98485a395839483954190418340843054a885a3948380438340) = box29512_10_gram3_run0 :=
  box29512_10_gram3_run0_eq

def box29512_10_gram3 : Tree 12 := .close 17 0x804383a0a098a985a98485a395839483954190418340843054a885a3948380438340
private theorem box29512_10_gram3_checked : box29512_10_gram3.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram3_run (by decide +kernel)

private theorem box29512_10_gram4_run : box29512_10_gram2_right.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram2_right :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram2_right

private def box29512_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram2_right 0 0 0 8 (79968913061978) false).map Grid.toRows)
private def box29512_10_gram4_left : Option (Grid 12) := box29512_10_gram4_leftRows.map Grid.ofRows
private theorem box29512_10_gram4_left_eq : splitChild? row29512Orientation.signs box29512_10_gram2_right 0 0 0 8 (79968913061978) false = box29512_10_gram4_left := by decide +kernel

private def box29512_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram2_right 0 0 0 8 (79968913061978) true).map Grid.toRows)
private def box29512_10_gram4_right : Option (Grid 12) := box29512_10_gram4_rightRows.map Grid.ofRows
private theorem box29512_10_gram4_right_eq : splitChild? row29512Orientation.signs box29512_10_gram2_right 0 0 0 8 (79968913061978) true = box29512_10_gram4_right := by decide +kernel

private def box29512_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720))).map Grid.toRows)
private def box29512_10_gram5_run0 : Option (Grid 12) := box29512_10_gram5_run0Rows.map Grid.ofRows
private theorem box29512_10_gram5_run0_eq : (box29512_10_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720)) = box29512_10_gram5_run0 := by decide +kernel

private theorem box29512_10_gram5_run : box29512_10_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720) = box29512_10_gram5_run0 :=
  box29512_10_gram5_run0_eq

def box29512_10_gram5 : Tree 12 := .close 3 0x847087408720
private theorem box29512_10_gram5_checked : box29512_10_gram5.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram5_run (by decide +kernel)

private def box29512_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram4_right.bind (run row29512Orientation.signs 2 0xa7848720))).map Grid.toRows)
private def box29512_10_gram6_run0 : Option (Grid 12) := box29512_10_gram6_run0Rows.map Grid.ofRows
private theorem box29512_10_gram6_run0_eq : (box29512_10_gram4_right.bind (run row29512Orientation.signs 2 0xa7848720)) = box29512_10_gram6_run0 := by decide +kernel

private theorem box29512_10_gram6_run : box29512_10_gram4_right.bind (run row29512Orientation.signs 2 0xa7848720) = box29512_10_gram6_run0 :=
  box29512_10_gram6_run0_eq

private def box29512_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram6_run0 0 0 4 8 (-139059443395828) false).map Grid.toRows)
private def box29512_10_gram6_left : Option (Grid 12) := box29512_10_gram6_leftRows.map Grid.ofRows
private theorem box29512_10_gram6_left_eq : splitChild? row29512Orientation.signs box29512_10_gram6_run0 0 0 4 8 (-139059443395828) false = box29512_10_gram6_left := by decide +kernel

private def box29512_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram6_run0 0 0 4 8 (-139059443395828) true).map Grid.toRows)
private def box29512_10_gram6_right : Option (Grid 12) := box29512_10_gram6_rightRows.map Grid.ofRows
private theorem box29512_10_gram6_right_eq : splitChild? row29512Orientation.signs box29512_10_gram6_run0 0 0 4 8 (-139059443395828) true = box29512_10_gram6_right := by decide +kernel

private def box29512_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram6_left.bind (run row29512Orientation.signs 3 0xa874a7808740))).map Grid.toRows)
private def box29512_10_gram7_run0 : Option (Grid 12) := box29512_10_gram7_run0Rows.map Grid.ofRows
private theorem box29512_10_gram7_run0_eq : (box29512_10_gram6_left.bind (run row29512Orientation.signs 3 0xa874a7808740)) = box29512_10_gram7_run0 := by decide +kernel

private theorem box29512_10_gram7_run : box29512_10_gram6_left.bind (run row29512Orientation.signs 3 0xa874a7808740) = box29512_10_gram7_run0 :=
  box29512_10_gram7_run0_eq

def box29512_10_gram7 : Tree 12 := .close 3 0xa874a7808740
private theorem box29512_10_gram7_checked : box29512_10_gram7.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram7_run (by decide +kernel)

private def box29512_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram6_right.bind (run row29512Orientation.signs 3 0xa874a7808740))).map Grid.toRows)
private def box29512_10_gram8_run0 : Option (Grid 12) := box29512_10_gram8_run0Rows.map Grid.ofRows
private theorem box29512_10_gram8_run0_eq : (box29512_10_gram6_right.bind (run row29512Orientation.signs 3 0xa874a7808740)) = box29512_10_gram8_run0 := by decide +kernel

private theorem box29512_10_gram8_run : box29512_10_gram6_right.bind (run row29512Orientation.signs 3 0xa874a7808740) = box29512_10_gram8_run0 :=
  box29512_10_gram8_run0_eq

def box29512_10_gram8 : Tree 12 := .close 3 0xa874a7808740
private theorem box29512_10_gram8_checked : box29512_10_gram8.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram8_run (by decide +kernel)

def box29512_10_gram6 : Tree 12 := .split 2 0xa7848720 4 8 (-139059443395828) box29512_10_gram7 box29512_10_gram8
private theorem box29512_10_gram6_checked : box29512_10_gram6.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram6_run box29512_10_gram6_left_eq box29512_10_gram6_right_eq box29512_10_gram7_checked box29512_10_gram8_checked

def box29512_10_gram4 : Tree 12 := .split 0 0x0 0 8 (79968913061978) box29512_10_gram5 box29512_10_gram6
private theorem box29512_10_gram4_checked : box29512_10_gram4.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram4_run box29512_10_gram4_left_eq box29512_10_gram4_right_eq box29512_10_gram5_checked box29512_10_gram6_checked

def box29512_10_gram2 : Tree 12 := .split 0 0x0 4 8 (-161990188302143) box29512_10_gram3 box29512_10_gram4
private theorem box29512_10_gram2_checked : box29512_10_gram2.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram2_run box29512_10_gram2_left_eq box29512_10_gram2_right_eq box29512_10_gram3_checked box29512_10_gram4_checked

private theorem box29512_10_gram9_run : box29512_10_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram1_right

private def box29512_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram1_right 0 0 4 8 (-161990188302143) false).map Grid.toRows)
private def box29512_10_gram9_left : Option (Grid 12) := box29512_10_gram9_leftRows.map Grid.ofRows
private theorem box29512_10_gram9_left_eq : splitChild? row29512Orientation.signs box29512_10_gram1_right 0 0 4 8 (-161990188302143) false = box29512_10_gram9_left := by decide +kernel

private def box29512_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram1_right 0 0 4 8 (-161990188302143) true).map Grid.toRows)
private def box29512_10_gram9_right : Option (Grid 12) := box29512_10_gram9_rightRows.map Grid.ofRows
private theorem box29512_10_gram9_right_eq : splitChild? row29512Orientation.signs box29512_10_gram1_right 0 0 4 8 (-161990188302143) true = box29512_10_gram9_right := by decide +kernel

private def box29512_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram9_left.bind (run row29512Orientation.signs 32 0x64b994a86498b497a986967497836472427097407340649894837082803296817681967187613280618581a48374a174978361837632734071406385819485a394837082803242a8639887a4a784908483748740))).map Grid.toRows)
private def box29512_10_gram10_run0 : Option (Grid 12) := box29512_10_gram10_run0Rows.map Grid.ofRows
private theorem box29512_10_gram10_run0_eq : (box29512_10_gram9_left.bind (run row29512Orientation.signs 32 0x64b994a86498b497a986967497836472427097407340649894837082803296817681967187613280618581a48374a174978361837632734071406385819485a394837082803242a8639887a4a784908483748740)) = box29512_10_gram10_run0 := by decide +kernel

private def box29512_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram10_run0.bind (run row29512Orientation.signs 10 0x64b994a86498b497a98696749783647242709740))).map Grid.toRows)
private def box29512_10_gram10_run32 : Option (Grid 12) := box29512_10_gram10_run32Rows.map Grid.ofRows
private theorem box29512_10_gram10_run32_eq : (box29512_10_gram10_run0.bind (run row29512Orientation.signs 10 0x64b994a86498b497a98696749783647242709740)) = box29512_10_gram10_run32 := by decide +kernel

private theorem box29512_10_gram10_run : box29512_10_gram9_left.bind (run row29512Orientation.signs 42 0x64b994a86498b497a986967497836472427097407340649894837082803296817681967187613280618581a48374a174978361837632734071406385819485a394837082803242a8639887a4a784908483748740) = box29512_10_gram10_run32 :=
  run_from_eq row29512Orientation.signs 32 10 0x64b994a86498b497a986967497836472427097407340649894837082803296817681967187613280618581a48374a174978361837632734071406385819485a394837082803242a8639887a4a784908483748740 box29512_10_gram10_run0_eq (box29512_10_gram10_run32_eq)

def box29512_10_gram10 : Tree 12 := .close 42 0x64b994a86498b497a986967497836472427097407340649894837082803296817681967187613280618581a48374a174978361837632734071406385819485a394837082803242a8639887a4a784908483748740
private theorem box29512_10_gram10_checked : box29512_10_gram10.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram10_run (by decide +kernel)

private theorem box29512_10_gram11_run : box29512_10_gram9_right.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram9_right :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram9_right

private def box29512_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram9_right 0 0 0 8 (163038303686166) false).map Grid.toRows)
private def box29512_10_gram11_left : Option (Grid 12) := box29512_10_gram11_leftRows.map Grid.ofRows
private theorem box29512_10_gram11_left_eq : splitChild? row29512Orientation.signs box29512_10_gram9_right 0 0 0 8 (163038303686166) false = box29512_10_gram11_left := by decide +kernel

private def box29512_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram9_right 0 0 0 8 (163038303686166) true).map Grid.toRows)
private def box29512_10_gram11_right : Option (Grid 12) := box29512_10_gram11_rightRows.map Grid.ofRows
private theorem box29512_10_gram11_right_eq : splitChild? row29512Orientation.signs box29512_10_gram9_right 0 0 0 8 (163038303686166) true = box29512_10_gram11_right := by decide +kernel

private def box29512_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram11_left.bind (run row29512Orientation.signs 2 0x81308340))).map Grid.toRows)
private def box29512_10_gram12_run0 : Option (Grid 12) := box29512_10_gram12_run0Rows.map Grid.ofRows
private theorem box29512_10_gram12_run0_eq : (box29512_10_gram11_left.bind (run row29512Orientation.signs 2 0x81308340)) = box29512_10_gram12_run0 := by decide +kernel

private theorem box29512_10_gram12_run : box29512_10_gram11_left.bind (run row29512Orientation.signs 2 0x81308340) = box29512_10_gram12_run0 :=
  box29512_10_gram12_run0_eq

private def box29512_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram12_run0 0 0 4 8 (-139059443395828) false).map Grid.toRows)
private def box29512_10_gram12_left : Option (Grid 12) := box29512_10_gram12_leftRows.map Grid.ofRows
private theorem box29512_10_gram12_left_eq : splitChild? row29512Orientation.signs box29512_10_gram12_run0 0 0 4 8 (-139059443395828) false = box29512_10_gram12_left := by decide +kernel

private def box29512_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram12_run0 0 0 4 8 (-139059443395828) true).map Grid.toRows)
private def box29512_10_gram12_right : Option (Grid 12) := box29512_10_gram12_rightRows.map Grid.ofRows
private theorem box29512_10_gram12_right_eq : splitChild? row29512Orientation.signs box29512_10_gram12_run0 0 0 4 8 (-139059443395828) true = box29512_10_gram12_right := by decide +kernel

private def box29512_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram12_left.bind (run row29512Orientation.signs 7 0x81a4a17485a385a4a784a2848374))).map Grid.toRows)
private def box29512_10_gram13_run0 : Option (Grid 12) := box29512_10_gram13_run0Rows.map Grid.ofRows
private theorem box29512_10_gram13_run0_eq : (box29512_10_gram12_left.bind (run row29512Orientation.signs 7 0x81a4a17485a385a4a784a2848374)) = box29512_10_gram13_run0 := by decide +kernel

private theorem box29512_10_gram13_run : box29512_10_gram12_left.bind (run row29512Orientation.signs 7 0x81a4a17485a385a4a784a2848374) = box29512_10_gram13_run0 :=
  box29512_10_gram13_run0_eq

private def box29512_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram13_run0 0 0 0 8 (140631616471862) false).map Grid.toRows)
private def box29512_10_gram13_left : Option (Grid 12) := box29512_10_gram13_leftRows.map Grid.ofRows
private theorem box29512_10_gram13_left_eq : splitChild? row29512Orientation.signs box29512_10_gram13_run0 0 0 0 8 (140631616471862) false = box29512_10_gram13_left := by decide +kernel

private def box29512_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram13_run0 0 0 0 8 (140631616471862) true).map Grid.toRows)
private def box29512_10_gram13_right : Option (Grid 12) := box29512_10_gram13_rightRows.map Grid.ofRows
private theorem box29512_10_gram13_right_eq : splitChild? row29512Orientation.signs box29512_10_gram13_run0 0 0 0 8 (140631616471862) true = box29512_10_gram13_right := by decide +kernel

private def box29512_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram13_left.bind (run row29512Orientation.signs 7 0x80a4a084a0545043548181408130))).map Grid.toRows)
private def box29512_10_gram14_run0 : Option (Grid 12) := box29512_10_gram14_run0Rows.map Grid.ofRows
private theorem box29512_10_gram14_run0_eq : (box29512_10_gram13_left.bind (run row29512Orientation.signs 7 0x80a4a084a0545043548181408130)) = box29512_10_gram14_run0 := by decide +kernel

private theorem box29512_10_gram14_run : box29512_10_gram13_left.bind (run row29512Orientation.signs 7 0x80a4a084a0545043548181408130) = box29512_10_gram14_run0 :=
  box29512_10_gram14_run0_eq

def box29512_10_gram14 : Tree 12 := .close 7 0x80a4a084a0545043548181408130
private theorem box29512_10_gram14_checked : box29512_10_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram14_run (by decide +kernel)

private def box29512_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram13_right.bind (run row29512Orientation.signs 26 0x867187407140708287918761618580a4a08485a376815381a341a04161a581a4a184a1322130a68585a3a2833280834081408130))).map Grid.toRows)
private def box29512_10_gram15_run0 : Option (Grid 12) := box29512_10_gram15_run0Rows.map Grid.ofRows
private theorem box29512_10_gram15_run0_eq : (box29512_10_gram13_right.bind (run row29512Orientation.signs 26 0x867187407140708287918761618580a4a08485a376815381a341a04161a581a4a184a1322130a68585a3a2833280834081408130)) = box29512_10_gram15_run0 := by decide +kernel

private theorem box29512_10_gram15_run : box29512_10_gram13_right.bind (run row29512Orientation.signs 26 0x867187407140708287918761618580a4a08485a376815381a341a04161a581a4a184a1322130a68585a3a2833280834081408130) = box29512_10_gram15_run0 :=
  box29512_10_gram15_run0_eq

def box29512_10_gram15 : Tree 12 := .close 26 0x867187407140708287918761618580a4a08485a376815381a341a04161a581a4a184a1322130a68585a3a2833280834081408130
private theorem box29512_10_gram15_checked : box29512_10_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram15_run (by decide +kernel)

def box29512_10_gram13 : Tree 12 := .split 7 0x81a4a17485a385a4a784a2848374 0 8 (140631616471862) box29512_10_gram14 box29512_10_gram15
private theorem box29512_10_gram13_checked : box29512_10_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram13_run box29512_10_gram13_left_eq box29512_10_gram13_right_eq box29512_10_gram14_checked box29512_10_gram15_checked

private def box29512_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram12_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_10_gram16_run0 : Option (Grid 12) := box29512_10_gram16_run0Rows.map Grid.ofRows
private theorem box29512_10_gram16_run0_eq : (box29512_10_gram12_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_10_gram16_run0 := by decide +kernel

private theorem box29512_10_gram16_run : box29512_10_gram12_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_10_gram16_run0 :=
  box29512_10_gram16_run0_eq

private def box29512_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram16_run0 0 0 0 8 (140631616471862) false).map Grid.toRows)
private def box29512_10_gram16_left : Option (Grid 12) := box29512_10_gram16_leftRows.map Grid.ofRows
private theorem box29512_10_gram16_left_eq : splitChild? row29512Orientation.signs box29512_10_gram16_run0 0 0 0 8 (140631616471862) false = box29512_10_gram16_left := by decide +kernel

private def box29512_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram16_run0 0 0 0 8 (140631616471862) true).map Grid.toRows)
private def box29512_10_gram16_right : Option (Grid 12) := box29512_10_gram16_rightRows.map Grid.ofRows
private theorem box29512_10_gram16_right_eq : splitChild? row29512Orientation.signs box29512_10_gram16_run0 0 0 0 8 (140631616471862) true = box29512_10_gram16_right := by decide +kernel

private def box29512_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram16_left.bind (run row29512Orientation.signs 4 0x70a4a784a0848740))).map Grid.toRows)
private def box29512_10_gram17_run0 : Option (Grid 12) := box29512_10_gram17_run0Rows.map Grid.ofRows
private theorem box29512_10_gram17_run0_eq : (box29512_10_gram16_left.bind (run row29512Orientation.signs 4 0x70a4a784a0848740)) = box29512_10_gram17_run0 := by decide +kernel

private theorem box29512_10_gram17_run : box29512_10_gram16_left.bind (run row29512Orientation.signs 4 0x70a4a784a0848740) = box29512_10_gram17_run0 :=
  box29512_10_gram17_run0_eq

def box29512_10_gram17 : Tree 12 := .close 4 0x70a4a784a0848740
private theorem box29512_10_gram17_checked : box29512_10_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram17_run (by decide +kernel)

private def box29512_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram16_right.bind (run row29512Orientation.signs 32 0x865485a354a3647254a176816481645184a083a04280a3408340a1408140618581a480a4a08485a354a184a0a340834061a585a480a4a084a041a18481a4a1322130a283328083408140))).map Grid.toRows)
private def box29512_10_gram18_run0 : Option (Grid 12) := box29512_10_gram18_run0Rows.map Grid.ofRows
private theorem box29512_10_gram18_run0_eq : (box29512_10_gram16_right.bind (run row29512Orientation.signs 32 0x865485a354a3647254a176816481645184a083a04280a3408340a1408140618581a480a4a08485a354a184a0a340834061a585a480a4a084a041a18481a4a1322130a283328083408140)) = box29512_10_gram18_run0 := by decide +kernel

private def box29512_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram18_run0.bind (run row29512Orientation.signs 5 0x865485a354a3647254a1))).map Grid.toRows)
private def box29512_10_gram18_run32 : Option (Grid 12) := box29512_10_gram18_run32Rows.map Grid.ofRows
private theorem box29512_10_gram18_run32_eq : (box29512_10_gram18_run0.bind (run row29512Orientation.signs 5 0x865485a354a3647254a1)) = box29512_10_gram18_run32 := by decide +kernel

private theorem box29512_10_gram18_run : box29512_10_gram16_right.bind (run row29512Orientation.signs 37 0x865485a354a3647254a176816481645184a083a04280a3408340a1408140618581a480a4a08485a354a184a0a340834061a585a480a4a084a041a18481a4a1322130a283328083408140) = box29512_10_gram18_run32 :=
  run_from_eq row29512Orientation.signs 32 5 0x865485a354a3647254a176816481645184a083a04280a3408340a1408140618581a480a4a08485a354a184a0a340834061a585a480a4a084a041a18481a4a1322130a283328083408140 box29512_10_gram18_run0_eq (box29512_10_gram18_run32_eq)

def box29512_10_gram18 : Tree 12 := .close 37 0x865485a354a3647254a176816481645184a083a04280a3408340a1408140618581a480a4a08485a354a184a0a340834061a585a480a4a084a041a18481a4a1322130a283328083408140
private theorem box29512_10_gram18_checked : box29512_10_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram18_run (by decide +kernel)

def box29512_10_gram16 : Tree 12 := .split 1 0xa284 0 8 (140631616471862) box29512_10_gram17 box29512_10_gram18
private theorem box29512_10_gram16_checked : box29512_10_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram16_run box29512_10_gram16_left_eq box29512_10_gram16_right_eq box29512_10_gram17_checked box29512_10_gram18_checked

def box29512_10_gram12 : Tree 12 := .split 2 0x81308340 4 8 (-139059443395828) box29512_10_gram13 box29512_10_gram16
private theorem box29512_10_gram12_checked : box29512_10_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram12_run box29512_10_gram12_left_eq box29512_10_gram12_right_eq box29512_10_gram13_checked box29512_10_gram16_checked

private def box29512_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram11_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_10_gram19_run0 : Option (Grid 12) := box29512_10_gram19_run0Rows.map Grid.ofRows
private theorem box29512_10_gram19_run0_eq : (box29512_10_gram11_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_10_gram19_run0 := by decide +kernel

private theorem box29512_10_gram19_run : box29512_10_gram11_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_10_gram19_run0 :=
  box29512_10_gram19_run0_eq

private def box29512_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram19_run0 0 0 4 8 (-139059443395828) false).map Grid.toRows)
private def box29512_10_gram19_left : Option (Grid 12) := box29512_10_gram19_leftRows.map Grid.ofRows
private theorem box29512_10_gram19_left_eq : splitChild? row29512Orientation.signs box29512_10_gram19_run0 0 0 4 8 (-139059443395828) false = box29512_10_gram19_left := by decide +kernel

private def box29512_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram19_run0 0 0 4 8 (-139059443395828) true).map Grid.toRows)
private def box29512_10_gram19_right : Option (Grid 12) := box29512_10_gram19_rightRows.map Grid.ofRows
private theorem box29512_10_gram19_right_eq : splitChild? row29512Orientation.signs box29512_10_gram19_run0 0 0 4 8 (-139059443395828) true = box29512_10_gram19_right := by decide +kernel

private def box29512_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram19_left.bind (run row29512Orientation.signs 8 0x8194943085a4a2849084948187408140))).map Grid.toRows)
private def box29512_10_gram20_run0 : Option (Grid 12) := box29512_10_gram20_run0Rows.map Grid.ofRows
private theorem box29512_10_gram20_run0_eq : (box29512_10_gram19_left.bind (run row29512Orientation.signs 8 0x8194943085a4a2849084948187408140)) = box29512_10_gram20_run0 := by decide +kernel

private theorem box29512_10_gram20_run : box29512_10_gram19_left.bind (run row29512Orientation.signs 8 0x8194943085a4a2849084948187408140) = box29512_10_gram20_run0 :=
  box29512_10_gram20_run0_eq

private def box29512_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram20_run0 0 0 0 8 (185444990900470) false).map Grid.toRows)
private def box29512_10_gram20_left : Option (Grid 12) := box29512_10_gram20_leftRows.map Grid.ofRows
private theorem box29512_10_gram20_left_eq : splitChild? row29512Orientation.signs box29512_10_gram20_run0 0 0 0 8 (185444990900470) false = box29512_10_gram20_left := by decide +kernel

private def box29512_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram20_run0 0 0 0 8 (185444990900470) true).map Grid.toRows)
private def box29512_10_gram20_right : Option (Grid 12) := box29512_10_gram20_rightRows.map Grid.ofRows
private theorem box29512_10_gram20_right_eq : splitChild? row29512Orientation.signs box29512_10_gram20_run0 0 0 0 8 (185444990900470) true = box29512_10_gram20_right := by decide +kernel

private def box29512_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram20_left.bind (run row29512Orientation.signs 11 0x618561a5a184a1322130632085a3a283328083408140))).map Grid.toRows)
private def box29512_10_gram21_run0 : Option (Grid 12) := box29512_10_gram21_run0Rows.map Grid.ofRows
private theorem box29512_10_gram21_run0_eq : (box29512_10_gram20_left.bind (run row29512Orientation.signs 11 0x618561a5a184a1322130632085a3a283328083408140)) = box29512_10_gram21_run0 := by decide +kernel

private theorem box29512_10_gram21_run : box29512_10_gram20_left.bind (run row29512Orientation.signs 11 0x618561a5a184a1322130632085a3a283328083408140) = box29512_10_gram21_run0 :=
  box29512_10_gram21_run0_eq

private def box29512_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram21_run0 0 0 4 8 (-150524815848986) false).map Grid.toRows)
private def box29512_10_gram21_left : Option (Grid 12) := box29512_10_gram21_leftRows.map Grid.ofRows
private theorem box29512_10_gram21_left_eq : splitChild? row29512Orientation.signs box29512_10_gram21_run0 0 0 4 8 (-150524815848986) false = box29512_10_gram21_left := by decide +kernel

private def box29512_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram21_run0 0 0 4 8 (-150524815848986) true).map Grid.toRows)
private def box29512_10_gram21_right : Option (Grid 12) := box29512_10_gram21_rightRows.map Grid.ofRows
private theorem box29512_10_gram21_right_eq : splitChild? row29512Orientation.signs box29512_10_gram21_run0 0 0 4 8 (-150524815848986) true = box29512_10_gram21_right := by decide +kernel

private def box29512_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram21_left.bind (run row29512Orientation.signs 32 0x80628671607160416431647064b963b9b497b3976385618581946094837485a37082608286726472617287916491429197819681768153819671876192804270974073407140943091302130649861858194908485a3218370828791768194813280874083408140))).map Grid.toRows)
private def box29512_10_gram22_run0 : Option (Grid 12) := box29512_10_gram22_run0Rows.map Grid.ofRows
private theorem box29512_10_gram22_run0_eq : (box29512_10_gram21_left.bind (run row29512Orientation.signs 32 0x80628671607160416431647064b963b9b497b3976385618581946094837485a37082608286726472617287916491429197819681768153819671876192804270974073407140943091302130649861858194908485a3218370828791768194813280874083408140)) = box29512_10_gram22_run0 := by decide +kernel

private def box29512_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram22_run0.bind (run row29512Orientation.signs 20 0x80628671607160416431647064b963b9b497b3976385618581946094837485a37082608286726472))).map Grid.toRows)
private def box29512_10_gram22_run32 : Option (Grid 12) := box29512_10_gram22_run32Rows.map Grid.ofRows
private theorem box29512_10_gram22_run32_eq : (box29512_10_gram22_run0.bind (run row29512Orientation.signs 20 0x80628671607160416431647064b963b9b497b3976385618581946094837485a37082608286726472)) = box29512_10_gram22_run32 := by decide +kernel

private theorem box29512_10_gram22_run : box29512_10_gram21_left.bind (run row29512Orientation.signs 52 0x80628671607160416431647064b963b9b497b3976385618581946094837485a37082608286726472617287916491429197819681768153819671876192804270974073407140943091302130649861858194908485a3218370828791768194813280874083408140) = box29512_10_gram22_run32 :=
  run_from_eq row29512Orientation.signs 32 20 0x80628671607160416431647064b963b9b497b3976385618581946094837485a37082608286726472617287916491429197819681768153819671876192804270974073407140943091302130649861858194908485a3218370828791768194813280874083408140 box29512_10_gram22_run0_eq (box29512_10_gram22_run32_eq)

def box29512_10_gram22 : Tree 12 := .close 52 0x80628671607160416431647064b963b9b497b3976385618581946094837485a37082608286726472617287916491429197819681768153819671876192804270974073407140943091302130649861858194908485a3218370828791768194813280874083408140
private theorem box29512_10_gram22_checked : box29512_10_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram22_run (by decide +kernel)

private def box29512_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram21_right.bind (run row29512Orientation.signs 32 0x96b797b696817681967186719761762197408740714061a587a47082a672617287919781968196718761a74097407140213061a521837082a67297817681876161a5a68587a4a283a67232a0a740a1407140a084a041a1847082879176818140))).map Grid.toRows)
private def box29512_10_gram23_run0 : Option (Grid 12) := box29512_10_gram23_run0Rows.map Grid.ofRows
private theorem box29512_10_gram23_run0_eq : (box29512_10_gram21_right.bind (run row29512Orientation.signs 32 0x96b797b696817681967186719761762197408740714061a587a47082a672617287919781968196718761a74097407140213061a521837082a67297817681876161a5a68587a4a283a67232a0a740a1407140a084a041a1847082879176818140)) = box29512_10_gram23_run0 := by decide +kernel

private def box29512_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram23_run0.bind (run row29512Orientation.signs 16 0x96b797b696817681967186719761762197408740714061a587a47082a6726172))).map Grid.toRows)
private def box29512_10_gram23_run32 : Option (Grid 12) := box29512_10_gram23_run32Rows.map Grid.ofRows
private theorem box29512_10_gram23_run32_eq : (box29512_10_gram23_run0.bind (run row29512Orientation.signs 16 0x96b797b696817681967186719761762197408740714061a587a47082a6726172)) = box29512_10_gram23_run32 := by decide +kernel

private theorem box29512_10_gram23_run : box29512_10_gram21_right.bind (run row29512Orientation.signs 48 0x96b797b696817681967186719761762197408740714061a587a47082a672617287919781968196718761a74097407140213061a521837082a67297817681876161a5a68587a4a283a67232a0a740a1407140a084a041a1847082879176818140) = box29512_10_gram23_run32 :=
  run_from_eq row29512Orientation.signs 32 16 0x96b797b696817681967186719761762197408740714061a587a47082a672617287919781968196718761a74097407140213061a521837082a67297817681876161a5a68587a4a283a67232a0a740a1407140a084a041a1847082879176818140 box29512_10_gram23_run0_eq (box29512_10_gram23_run32_eq)

def box29512_10_gram23 : Tree 12 := .close 48 0x96b797b696817681967186719761762197408740714061a587a47082a672617287919781968196718761a74097407140213061a521837082a67297817681876161a5a68587a4a283a67232a0a740a1407140a084a041a1847082879176818140
private theorem box29512_10_gram23_checked : box29512_10_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram23_run (by decide +kernel)

def box29512_10_gram21 : Tree 12 := .split 11 0x618561a5a184a1322130632085a3a283328083408140 4 8 (-150524815848986) box29512_10_gram22 box29512_10_gram23
private theorem box29512_10_gram21_checked : box29512_10_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram21_run box29512_10_gram21_left_eq box29512_10_gram21_right_eq box29512_10_gram22_checked box29512_10_gram23_checked

private def box29512_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram20_right.bind (run row29512Orientation.signs 2 0x80438320))).map Grid.toRows)
private def box29512_10_gram24_run0 : Option (Grid 12) := box29512_10_gram24_run0Rows.map Grid.ofRows
private theorem box29512_10_gram24_run0_eq : (box29512_10_gram20_right.bind (run row29512Orientation.signs 2 0x80438320)) = box29512_10_gram24_run0 := by decide +kernel

private theorem box29512_10_gram24_run : box29512_10_gram20_right.bind (run row29512Orientation.signs 2 0x80438320) = box29512_10_gram24_run0 :=
  box29512_10_gram24_run0_eq

def box29512_10_gram24 : Tree 12 := .close 2 0x80438320
private theorem box29512_10_gram24_checked : box29512_10_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram24_run (by decide +kernel)

def box29512_10_gram20 : Tree 12 := .split 8 0x8194943085a4a2849084948187408140 0 8 (185444990900470) box29512_10_gram21 box29512_10_gram24
private theorem box29512_10_gram20_checked : box29512_10_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram20_run box29512_10_gram20_left_eq box29512_10_gram20_right_eq box29512_10_gram21_checked box29512_10_gram24_checked

private def box29512_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram19_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_10_gram25_run0 : Option (Grid 12) := box29512_10_gram25_run0Rows.map Grid.ofRows
private theorem box29512_10_gram25_run0_eq : (box29512_10_gram19_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_10_gram25_run0 := by decide +kernel

private theorem box29512_10_gram25_run : box29512_10_gram19_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_10_gram25_run0 :=
  box29512_10_gram25_run0_eq

private def box29512_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram25_run0 0 0 0 8 (185444990900470) false).map Grid.toRows)
private def box29512_10_gram25_left : Option (Grid 12) := box29512_10_gram25_leftRows.map Grid.ofRows
private theorem box29512_10_gram25_left_eq : splitChild? row29512Orientation.signs box29512_10_gram25_run0 0 0 0 8 (185444990900470) false = box29512_10_gram25_left := by decide +kernel

private def box29512_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram25_run0 0 0 0 8 (185444990900470) true).map Grid.toRows)
private def box29512_10_gram25_right : Option (Grid 12) := box29512_10_gram25_rightRows.map Grid.ofRows
private theorem box29512_10_gram25_right_eq : splitChild? row29512Orientation.signs box29512_10_gram25_run0 0 0 0 8 (185444990900470) true = box29512_10_gram25_right := by decide +kernel

private def box29512_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram25_left.bind (run row29512Orientation.signs 7 0xa28381302130a284428032808340))).map Grid.toRows)
private def box29512_10_gram26_run0 : Option (Grid 12) := box29512_10_gram26_run0Rows.map Grid.ofRows
private theorem box29512_10_gram26_run0_eq : (box29512_10_gram25_left.bind (run row29512Orientation.signs 7 0xa28381302130a284428032808340)) = box29512_10_gram26_run0 := by decide +kernel

private theorem box29512_10_gram26_run : box29512_10_gram25_left.bind (run row29512Orientation.signs 7 0xa28381302130a284428032808340) = box29512_10_gram26_run0 :=
  box29512_10_gram26_run0_eq

private def box29512_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram26_run0 0 0 4 8 (-127594070942670) false).map Grid.toRows)
private def box29512_10_gram26_left : Option (Grid 12) := box29512_10_gram26_leftRows.map Grid.ofRows
private theorem box29512_10_gram26_left_eq : splitChild? row29512Orientation.signs box29512_10_gram26_run0 0 0 4 8 (-127594070942670) false = box29512_10_gram26_left := by decide +kernel

private def box29512_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram26_run0 0 0 4 8 (-127594070942670) true).map Grid.toRows)
private def box29512_10_gram26_right : Option (Grid 12) := box29512_10_gram26_rightRows.map Grid.ofRows
private theorem box29512_10_gram26_right_eq : splitChild? row29512Orientation.signs box29512_10_gram26_run0 0 0 4 8 (-127594070942670) true = box29512_10_gram26_right := by decide +kernel

private def box29512_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram26_left.bind (run row29512Orientation.signs 16 0x6451618754818740618587a485a3a740a084a04161a585a4a184a13283408140))).map Grid.toRows)
private def box29512_10_gram27_run0 : Option (Grid 12) := box29512_10_gram27_run0Rows.map Grid.ofRows
private theorem box29512_10_gram27_run0_eq : (box29512_10_gram26_left.bind (run row29512Orientation.signs 16 0x6451618754818740618587a485a3a740a084a04161a585a4a184a13283408140)) = box29512_10_gram27_run0 := by decide +kernel

private theorem box29512_10_gram27_run : box29512_10_gram26_left.bind (run row29512Orientation.signs 16 0x6451618754818740618587a485a3a740a084a04161a585a4a184a13283408140) = box29512_10_gram27_run0 :=
  box29512_10_gram27_run0_eq

private def box29512_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram27_run0 0 0 0 8 (174241647293318) false).map Grid.toRows)
private def box29512_10_gram27_left : Option (Grid 12) := box29512_10_gram27_leftRows.map Grid.ofRows
private theorem box29512_10_gram27_left_eq : splitChild? row29512Orientation.signs box29512_10_gram27_run0 0 0 0 8 (174241647293318) false = box29512_10_gram27_left := by decide +kernel

private def box29512_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram27_run0 0 0 0 8 (174241647293318) true).map Grid.toRows)
private def box29512_10_gram27_right : Option (Grid 12) := box29512_10_gram27_rightRows.map Grid.ofRows
private theorem box29512_10_gram27_right_eq : splitChild? row29512Orientation.signs box29512_10_gram27_run0 0 0 0 8 (174241647293318) true = box29512_10_gram27_right := by decide +kernel

private def box29512_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram27_left.bind (run row29512Orientation.signs 11 0xa410a165a684a1846184a08464727681648142808140))).map Grid.toRows)
private def box29512_10_gram28_run0 : Option (Grid 12) := box29512_10_gram28_run0Rows.map Grid.ofRows
private theorem box29512_10_gram28_run0_eq : (box29512_10_gram27_left.bind (run row29512Orientation.signs 11 0xa410a165a684a1846184a08464727681648142808140)) = box29512_10_gram28_run0 := by decide +kernel

private theorem box29512_10_gram28_run : box29512_10_gram27_left.bind (run row29512Orientation.signs 11 0xa410a165a684a1846184a08464727681648142808140) = box29512_10_gram28_run0 :=
  box29512_10_gram28_run0_eq

def box29512_10_gram28 : Tree 12 := .close 11 0xa410a165a684a1846184a08464727681648142808140
private theorem box29512_10_gram28_checked : box29512_10_gram28.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram28_run (by decide +kernel)

private def box29512_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram27_right.bind (run row29512Orientation.signs 18 0x817661a5a165a6726172a740874071402130a685a2832183708276813280874083408140))).map Grid.toRows)
private def box29512_10_gram29_run0 : Option (Grid 12) := box29512_10_gram29_run0Rows.map Grid.ofRows
private theorem box29512_10_gram29_run0_eq : (box29512_10_gram27_right.bind (run row29512Orientation.signs 18 0x817661a5a165a6726172a740874071402130a685a2832183708276813280874083408140)) = box29512_10_gram29_run0 := by decide +kernel

private theorem box29512_10_gram29_run : box29512_10_gram27_right.bind (run row29512Orientation.signs 18 0x817661a5a165a6726172a740874071402130a685a2832183708276813280874083408140) = box29512_10_gram29_run0 :=
  box29512_10_gram29_run0_eq

def box29512_10_gram29 : Tree 12 := .close 18 0x817661a5a165a6726172a740874071402130a685a2832183708276813280874083408140
private theorem box29512_10_gram29_checked : box29512_10_gram29.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram29_run (by decide +kernel)

def box29512_10_gram27 : Tree 12 := .split 16 0x6451618754818740618587a485a3a740a084a04161a585a4a184a13283408140 0 8 (174241647293318) box29512_10_gram28 box29512_10_gram29
private theorem box29512_10_gram27_checked : box29512_10_gram27.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram27_run box29512_10_gram27_left_eq box29512_10_gram27_right_eq box29512_10_gram28_checked box29512_10_gram29_checked

private def box29512_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram26_right.bind (run row29512Orientation.signs 15 0x618764a561a5a68587a454a1a740a340a14085a4a084a041a184a1328140))).map Grid.toRows)
private def box29512_10_gram30_run0 : Option (Grid 12) := box29512_10_gram30_run0Rows.map Grid.ofRows
private theorem box29512_10_gram30_run0_eq : (box29512_10_gram26_right.bind (run row29512Orientation.signs 15 0x618764a561a5a68587a454a1a740a340a14085a4a084a041a184a1328140)) = box29512_10_gram30_run0 := by decide +kernel

private theorem box29512_10_gram30_run : box29512_10_gram26_right.bind (run row29512Orientation.signs 15 0x618764a561a5a68587a454a1a740a340a14085a4a084a041a184a1328140) = box29512_10_gram30_run0 :=
  box29512_10_gram30_run0_eq

private def box29512_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram30_run0 0 0 0 8 (174241647293318) false).map Grid.toRows)
private def box29512_10_gram30_left : Option (Grid 12) := box29512_10_gram30_leftRows.map Grid.ofRows
private theorem box29512_10_gram30_left_eq : splitChild? row29512Orientation.signs box29512_10_gram30_run0 0 0 0 8 (174241647293318) false = box29512_10_gram30_left := by decide +kernel

private def box29512_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram30_run0 0 0 0 8 (174241647293318) true).map Grid.toRows)
private def box29512_10_gram30_right : Option (Grid 12) := box29512_10_gram30_rightRows.map Grid.ofRows
private theorem box29512_10_gram30_right_eq : splitChild? row29512Orientation.signs box29512_10_gram30_run0 0 0 0 8 (174241647293318) true = box29512_10_gram30_right := by decide +kernel

private def box29512_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram30_left.bind (run row29512Orientation.signs 10 0xa410a165a6846184a08464727681648142808140))).map Grid.toRows)
private def box29512_10_gram31_run0 : Option (Grid 12) := box29512_10_gram31_run0Rows.map Grid.ofRows
private theorem box29512_10_gram31_run0_eq : (box29512_10_gram30_left.bind (run row29512Orientation.signs 10 0xa410a165a6846184a08464727681648142808140)) = box29512_10_gram31_run0 := by decide +kernel

private theorem box29512_10_gram31_run : box29512_10_gram30_left.bind (run row29512Orientation.signs 10 0xa410a165a6846184a08464727681648142808140) = box29512_10_gram31_run0 :=
  box29512_10_gram31_run0_eq

def box29512_10_gram31 : Tree 12 := .close 10 0xa410a165a6846184a08464727681648142808140
private theorem box29512_10_gram31_checked : box29512_10_gram31.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram31_run (by decide +kernel)

private def box29512_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram30_right.bind (run row29512Orientation.signs 31 0x86718741718661a5a165a6848672768164818761a65161a5a68476816481a65161a5a672a6516185a284618485a3a2836472768164814280874083408140))).map Grid.toRows)
private def box29512_10_gram32_run0 : Option (Grid 12) := box29512_10_gram32_run0Rows.map Grid.ofRows
private theorem box29512_10_gram32_run0_eq : (box29512_10_gram30_right.bind (run row29512Orientation.signs 31 0x86718741718661a5a165a6848672768164818761a65161a5a68476816481a65161a5a672a6516185a284618485a3a2836472768164814280874083408140)) = box29512_10_gram32_run0 := by decide +kernel

private theorem box29512_10_gram32_run : box29512_10_gram30_right.bind (run row29512Orientation.signs 31 0x86718741718661a5a165a6848672768164818761a65161a5a68476816481a65161a5a672a6516185a284618485a3a2836472768164814280874083408140) = box29512_10_gram32_run0 :=
  box29512_10_gram32_run0_eq

def box29512_10_gram32 : Tree 12 := .close 31 0x86718741718661a5a165a6848672768164818761a65161a5a68476816481a65161a5a672a6516185a284618485a3a2836472768164814280874083408140
private theorem box29512_10_gram32_checked : box29512_10_gram32.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram32_run (by decide +kernel)

def box29512_10_gram30 : Tree 12 := .split 15 0x618764a561a5a68587a454a1a740a340a14085a4a084a041a184a1328140 0 8 (174241647293318) box29512_10_gram31 box29512_10_gram32
private theorem box29512_10_gram30_checked : box29512_10_gram30.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram30_run box29512_10_gram30_left_eq box29512_10_gram30_right_eq box29512_10_gram31_checked box29512_10_gram32_checked

def box29512_10_gram26 : Tree 12 := .split 7 0xa28381302130a284428032808340 4 8 (-127594070942670) box29512_10_gram27 box29512_10_gram30
private theorem box29512_10_gram26_checked : box29512_10_gram26.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram26_run box29512_10_gram26_left_eq box29512_10_gram26_right_eq box29512_10_gram27_checked box29512_10_gram30_checked

private def box29512_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram25_right.bind (run row29512Orientation.signs 5 0x2130a283328083408320))).map Grid.toRows)
private def box29512_10_gram33_run0 : Option (Grid 12) := box29512_10_gram33_run0Rows.map Grid.ofRows
private theorem box29512_10_gram33_run0_eq : (box29512_10_gram25_right.bind (run row29512Orientation.signs 5 0x2130a283328083408320)) = box29512_10_gram33_run0 := by decide +kernel

private theorem box29512_10_gram33_run : box29512_10_gram25_right.bind (run row29512Orientation.signs 5 0x2130a283328083408320) = box29512_10_gram33_run0 :=
  box29512_10_gram33_run0_eq

private def box29512_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram33_run0 0 0 4 8 (-127594070942670) false).map Grid.toRows)
private def box29512_10_gram33_left : Option (Grid 12) := box29512_10_gram33_leftRows.map Grid.ofRows
private theorem box29512_10_gram33_left_eq : splitChild? row29512Orientation.signs box29512_10_gram33_run0 0 0 4 8 (-127594070942670) false = box29512_10_gram33_left := by decide +kernel

private def box29512_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram33_run0 0 0 4 8 (-127594070942670) true).map Grid.toRows)
private def box29512_10_gram33_right : Option (Grid 12) := box29512_10_gram33_rightRows.map Grid.ofRows
private theorem box29512_10_gram33_right_eq : splitChild? row29512Orientation.signs box29512_10_gram33_run0 0 0 4 8 (-127594070942670) true = box29512_10_gram33_right := by decide +kernel

private def box29512_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram33_left.bind (run row29512Orientation.signs 20 0xa098a984a932853280329281943092309130213032109084a2832183a13281329481874083408140))).map Grid.toRows)
private def box29512_10_gram34_run0 : Option (Grid 12) := box29512_10_gram34_run0Rows.map Grid.ofRows
private theorem box29512_10_gram34_run0_eq : (box29512_10_gram33_left.bind (run row29512Orientation.signs 20 0xa098a984a932853280329281943092309130213032109084a2832183a13281329481874083408140)) = box29512_10_gram34_run0 := by decide +kernel

private theorem box29512_10_gram34_run : box29512_10_gram33_left.bind (run row29512Orientation.signs 20 0xa098a984a932853280329281943092309130213032109084a2832183a13281329481874083408140) = box29512_10_gram34_run0 :=
  box29512_10_gram34_run0_eq

private def box29512_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram34_run0 0 0 0 8 (194760851088172) false).map Grid.toRows)
private def box29512_10_gram34_left : Option (Grid 12) := box29512_10_gram34_leftRows.map Grid.ofRows
private theorem box29512_10_gram34_left_eq : splitChild? row29512Orientation.signs box29512_10_gram34_run0 0 0 0 8 (194760851088172) false = box29512_10_gram34_left := by decide +kernel

private def box29512_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram34_run0 0 0 0 8 (194760851088172) true).map Grid.toRows)
private def box29512_10_gram34_right : Option (Grid 12) := box29512_10_gram34_rightRows.map Grid.ofRows
private theorem box29512_10_gram34_right_eq : splitChild? row29512Orientation.signs box29512_10_gram34_run0 0 0 0 8 (194760851088172) true = box29512_10_gram34_right := by decide +kernel

private def box29512_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram34_left.bind (run row29512Orientation.signs 25 0x62717621714061a5a165a1847082a672617276818721a74021306185a08485a3a2832183a083708287913280834081408130))).map Grid.toRows)
private def box29512_10_gram35_run0 : Option (Grid 12) := box29512_10_gram35_run0Rows.map Grid.ofRows
private theorem box29512_10_gram35_run0_eq : (box29512_10_gram34_left.bind (run row29512Orientation.signs 25 0x62717621714061a5a165a1847082a672617276818721a74021306185a08485a3a2832183a083708287913280834081408130)) = box29512_10_gram35_run0 := by decide +kernel

private theorem box29512_10_gram35_run : box29512_10_gram34_left.bind (run row29512Orientation.signs 25 0x62717621714061a5a165a1847082a672617276818721a74021306185a08485a3a2832183a083708287913280834081408130) = box29512_10_gram35_run0 :=
  box29512_10_gram35_run0_eq

def box29512_10_gram35 : Tree 12 := .close 25 0x62717621714061a5a165a1847082a672617276818721a74021306185a08485a3a2832183a083708287913280834081408130
private theorem box29512_10_gram35_checked : box29512_10_gram35.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram35_run (by decide +kernel)

private def box29512_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram34_right.bind (run row29512Orientation.signs 2 0x80438320))).map Grid.toRows)
private def box29512_10_gram36_run0 : Option (Grid 12) := box29512_10_gram36_run0Rows.map Grid.ofRows
private theorem box29512_10_gram36_run0_eq : (box29512_10_gram34_right.bind (run row29512Orientation.signs 2 0x80438320)) = box29512_10_gram36_run0 := by decide +kernel

private theorem box29512_10_gram36_run : box29512_10_gram34_right.bind (run row29512Orientation.signs 2 0x80438320) = box29512_10_gram36_run0 :=
  box29512_10_gram36_run0_eq

def box29512_10_gram36 : Tree 12 := .close 2 0x80438320
private theorem box29512_10_gram36_checked : box29512_10_gram36.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram36_run (by decide +kernel)

def box29512_10_gram34 : Tree 12 := .split 20 0xa098a984a932853280329281943092309130213032109084a2832183a13281329481874083408140 0 8 (194760851088172) box29512_10_gram35 box29512_10_gram36
private theorem box29512_10_gram34_checked : box29512_10_gram34.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram34_run box29512_10_gram34_left_eq box29512_10_gram34_right_eq box29512_10_gram35_checked box29512_10_gram36_checked

private theorem box29512_10_gram37_run : box29512_10_gram33_right.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram33_right :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram33_right

private def box29512_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram33_right 0 0 0 8 (196648334507622) false).map Grid.toRows)
private def box29512_10_gram37_left : Option (Grid 12) := box29512_10_gram37_leftRows.map Grid.ofRows
private theorem box29512_10_gram37_left_eq : splitChild? row29512Orientation.signs box29512_10_gram33_right 0 0 0 8 (196648334507622) false = box29512_10_gram37_left := by decide +kernel

private def box29512_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram33_right 0 0 0 8 (196648334507622) true).map Grid.toRows)
private def box29512_10_gram37_right : Option (Grid 12) := box29512_10_gram37_rightRows.map Grid.ofRows
private theorem box29512_10_gram37_right_eq : splitChild? row29512Orientation.signs box29512_10_gram33_right 0 0 0 8 (196648334507622) true = box29512_10_gram37_right := by decide +kernel

private def box29512_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram37_left.bind (run row29512Orientation.signs 23 0x708287407082874070828740708264326381a0318740632061a5a685a18487428532a13242803280834081408130))).map Grid.toRows)
private def box29512_10_gram38_run0 : Option (Grid 12) := box29512_10_gram38_run0Rows.map Grid.ofRows
private theorem box29512_10_gram38_run0_eq : (box29512_10_gram37_left.bind (run row29512Orientation.signs 23 0x708287407082874070828740708264326381a0318740632061a5a685a18487428532a13242803280834081408130)) = box29512_10_gram38_run0 := by decide +kernel

private theorem box29512_10_gram38_run : box29512_10_gram37_left.bind (run row29512Orientation.signs 23 0x708287407082874070828740708264326381a0318740632061a5a685a18487428532a13242803280834081408130) = box29512_10_gram38_run0 :=
  box29512_10_gram38_run0_eq

private def box29512_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram38_run0 0 0 4 8 (-121861384716091) false).map Grid.toRows)
private def box29512_10_gram38_left : Option (Grid 12) := box29512_10_gram38_leftRows.map Grid.ofRows
private theorem box29512_10_gram38_left_eq : splitChild? row29512Orientation.signs box29512_10_gram38_run0 0 0 4 8 (-121861384716091) false = box29512_10_gram38_left := by decide +kernel

private def box29512_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram38_run0 0 0 4 8 (-121861384716091) true).map Grid.toRows)
private def box29512_10_gram38_right : Option (Grid 12) := box29512_10_gram38_rightRows.map Grid.ofRows
private theorem box29512_10_gram38_right_eq : splitChild? row29512Orientation.signs box29512_10_gram38_run0 0 0 4 8 (-121861384716091) true = box29512_10_gram38_right := by decide +kernel

private def box29512_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram38_left.bind (run row29512Orientation.signs 30 0x8310817661a5a165a67261727681a651a74087407140213061a5a684a284a1846184a084a28321837082867264727681648142803280874083408140))).map Grid.toRows)
private def box29512_10_gram39_run0 : Option (Grid 12) := box29512_10_gram39_run0Rows.map Grid.ofRows
private theorem box29512_10_gram39_run0_eq : (box29512_10_gram38_left.bind (run row29512Orientation.signs 30 0x8310817661a5a165a67261727681a651a74087407140213061a5a684a284a1846184a084a28321837082867264727681648142803280874083408140)) = box29512_10_gram39_run0 := by decide +kernel

private theorem box29512_10_gram39_run : box29512_10_gram38_left.bind (run row29512Orientation.signs 30 0x8310817661a5a165a67261727681a651a74087407140213061a5a684a284a1846184a084a28321837082867264727681648142803280874083408140) = box29512_10_gram39_run0 :=
  box29512_10_gram39_run0_eq

def box29512_10_gram39 : Tree 12 := .close 30 0x8310817661a5a165a67261727681a651a74087407140213061a5a684a284a1846184a084a28321837082867264727681648142803280874083408140
private theorem box29512_10_gram39_checked : box29512_10_gram39.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram39_run (by decide +kernel)

private def box29512_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram38_right.bind (run row29512Orientation.signs 32 0x8761874171407186817661a5a165a684768461847082867276816481a6518740714061a5a685a684a184618485a3708286726472768164814280874081407140))).map Grid.toRows)
private def box29512_10_gram40_run0 : Option (Grid 12) := box29512_10_gram40_run0Rows.map Grid.ofRows
private theorem box29512_10_gram40_run0_eq : (box29512_10_gram38_right.bind (run row29512Orientation.signs 32 0x8761874171407186817661a5a165a684768461847082867276816481a6518740714061a5a685a684a184618485a3708286726472768164814280874081407140)) = box29512_10_gram40_run0 := by decide +kernel

private theorem box29512_10_gram40_run : box29512_10_gram38_right.bind (run row29512Orientation.signs 32 0x8761874171407186817661a5a165a684768461847082867276816481a6518740714061a5a685a684a184618485a3708286726472768164814280874081407140) = box29512_10_gram40_run0 :=
  box29512_10_gram40_run0_eq

def box29512_10_gram40 : Tree 12 := .close 32 0x8761874171407186817661a5a165a684768461847082867276816481a6518740714061a5a685a684a184618485a3708286726472768164814280874081407140
private theorem box29512_10_gram40_checked : box29512_10_gram40.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram40_run (by decide +kernel)

def box29512_10_gram38 : Tree 12 := .split 23 0x708287407082874070828740708264326381a0318740632061a5a685a18487428532a13242803280834081408130 4 8 (-121861384716091) box29512_10_gram39 box29512_10_gram40
private theorem box29512_10_gram38_checked : box29512_10_gram38.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram38_run box29512_10_gram38_left_eq box29512_10_gram38_right_eq box29512_10_gram39_checked box29512_10_gram40_checked

private def box29512_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram37_right.bind (run row29512Orientation.signs 32 0x3180817661a5a165a684a18486726172813280327681648187217140813021303210648761a5a165a184837421837082a6728672617281328032768164818721a74083407340814071408130213032106185a784a08485a3a2832183708286728032768187218340814081302130321061a5a685a1842183874381438532a132803232808740834081408320))).map Grid.toRows)
private def box29512_10_gram41_run0 : Option (Grid 12) := box29512_10_gram41_run0Rows.map Grid.ofRows
private theorem box29512_10_gram41_run0_eq : (box29512_10_gram37_right.bind (run row29512Orientation.signs 32 0x3180817661a5a165a684a18486726172813280327681648187217140813021303210648761a5a165a184837421837082a6728672617281328032768164818721a74083407340814071408130213032106185a784a08485a3a2832183708286728032768187218340814081302130321061a5a685a1842183874381438532a132803232808740834081408320)) = box29512_10_gram41_run0 := by decide +kernel

private def box29512_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram41_run0.bind (run row29512Orientation.signs 32 0x3180817661a5a165a684a18486726172813280327681648187217140813021303210648761a5a165a184837421837082a6728672617281328032768164818721a74083407340814071408130))).map Grid.toRows)
private def box29512_10_gram41_run32 : Option (Grid 12) := box29512_10_gram41_run32Rows.map Grid.ofRows
private theorem box29512_10_gram41_run32_eq : (box29512_10_gram41_run0.bind (run row29512Orientation.signs 32 0x3180817661a5a165a684a18486726172813280327681648187217140813021303210648761a5a165a184837421837082a6728672617281328032768164818721a74083407340814071408130)) = box29512_10_gram41_run32 := by decide +kernel

private def box29512_10_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram41_run32.bind (run row29512Orientation.signs 6 0x3180817661a5a165a684a184))).map Grid.toRows)
private def box29512_10_gram41_run64 : Option (Grid 12) := box29512_10_gram41_run64Rows.map Grid.ofRows
private theorem box29512_10_gram41_run64_eq : (box29512_10_gram41_run32.bind (run row29512Orientation.signs 6 0x3180817661a5a165a684a184)) = box29512_10_gram41_run64 := by decide +kernel

private theorem box29512_10_gram41_run : box29512_10_gram37_right.bind (run row29512Orientation.signs 70 0x3180817661a5a165a684a18486726172813280327681648187217140813021303210648761a5a165a184837421837082a6728672617281328032768164818721a74083407340814071408130213032106185a784a08485a3a2832183708286728032768187218340814081302130321061a5a685a1842183874381438532a132803232808740834081408320) = box29512_10_gram41_run64 :=
  run_from_eq row29512Orientation.signs 32 38 0x3180817661a5a165a684a18486726172813280327681648187217140813021303210648761a5a165a184837421837082a6728672617281328032768164818721a74083407340814071408130213032106185a784a08485a3a2832183708286728032768187218340814081302130321061a5a685a1842183874381438532a132803232808740834081408320 box29512_10_gram41_run0_eq (run_from_eq row29512Orientation.signs 32 6 0x3180817661a5a165a684a18486726172813280327681648187217140813021303210648761a5a165a184837421837082a6728672617281328032768164818721a74083407340814071408130 box29512_10_gram41_run32_eq (box29512_10_gram41_run64_eq))

def box29512_10_gram41 : Tree 12 := .close 70 0x3180817661a5a165a684a18486726172813280327681648187217140813021303210648761a5a165a184837421837082a6728672617281328032768164818721a74083407340814071408130213032106185a784a08485a3a2832183708286728032768187218340814081302130321061a5a685a1842183874381438532a132803232808740834081408320
private theorem box29512_10_gram41_checked : box29512_10_gram41.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram41_run (by decide +kernel)

def box29512_10_gram37 : Tree 12 := .split 0 0x0 0 8 (196648334507622) box29512_10_gram38 box29512_10_gram41
private theorem box29512_10_gram37_checked : box29512_10_gram37.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram37_run box29512_10_gram37_left_eq box29512_10_gram37_right_eq box29512_10_gram38_checked box29512_10_gram41_checked

def box29512_10_gram33 : Tree 12 := .split 5 0x2130a283328083408320 4 8 (-127594070942670) box29512_10_gram34 box29512_10_gram37
private theorem box29512_10_gram33_checked : box29512_10_gram33.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram33_run box29512_10_gram33_left_eq box29512_10_gram33_right_eq box29512_10_gram34_checked box29512_10_gram37_checked

def box29512_10_gram25 : Tree 12 := .split 1 0xa284 0 8 (185444990900470) box29512_10_gram26 box29512_10_gram33
private theorem box29512_10_gram25_checked : box29512_10_gram25.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram25_run box29512_10_gram25_left_eq box29512_10_gram25_right_eq box29512_10_gram26_checked box29512_10_gram33_checked

def box29512_10_gram19 : Tree 12 := .split 1 0x8320 4 8 (-139059443395828) box29512_10_gram20 box29512_10_gram25
private theorem box29512_10_gram19_checked : box29512_10_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram19_run box29512_10_gram19_left_eq box29512_10_gram19_right_eq box29512_10_gram20_checked box29512_10_gram25_checked

def box29512_10_gram11 : Tree 12 := .split 0 0x0 0 8 (163038303686166) box29512_10_gram12 box29512_10_gram19
private theorem box29512_10_gram11_checked : box29512_10_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram11_run box29512_10_gram11_left_eq box29512_10_gram11_right_eq box29512_10_gram12_checked box29512_10_gram19_checked

def box29512_10_gram9 : Tree 12 := .split 0 0x0 4 8 (-161990188302143) box29512_10_gram10 box29512_10_gram11
private theorem box29512_10_gram9_checked : box29512_10_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram9_run box29512_10_gram9_left_eq box29512_10_gram9_right_eq box29512_10_gram10_checked box29512_10_gram11_checked

def box29512_10_gram1 : Tree 12 := .split 0 0x0 0 8 (118224929257558) box29512_10_gram2 box29512_10_gram9
theorem box29512_10_gram1_checked : box29512_10_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram1_run box29512_10_gram1_left_eq box29512_10_gram1_right_eq box29512_10_gram2_checked box29512_10_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
