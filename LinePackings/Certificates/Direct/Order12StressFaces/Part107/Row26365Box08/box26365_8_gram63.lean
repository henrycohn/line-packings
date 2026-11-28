module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.Bounds

/-! # Gram checks for row 26365 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram1_right.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_8_gram63_run0 : Option (Grid 12) := box26365_8_gram63_run0Rows.map Grid.ofRows
private theorem box26365_8_gram63_run0_eq : (box26365_8_gram1_right.bind (run row26365Orientation.signs 1 0x8462)) = box26365_8_gram63_run0 := by decide +kernel

private theorem box26365_8_gram63_run : box26365_8_gram1_right.bind (run row26365Orientation.signs 1 0x8462) = box26365_8_gram63_run0 :=
  box26365_8_gram63_run0_eq

private def box26365_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram63_run0 0 0 2 9 (-160892363325204) false).map Grid.toRows)
private def box26365_8_gram63_left : Option (Grid 12) := box26365_8_gram63_leftRows.map Grid.ofRows
private theorem box26365_8_gram63_left_eq : splitChild? row26365Orientation.signs box26365_8_gram63_run0 0 0 2 9 (-160892363325204) false = box26365_8_gram63_left := by decide +kernel

private def box26365_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram63_run0 0 0 2 9 (-160892363325204) true).map Grid.toRows)
private def box26365_8_gram63_right : Option (Grid 12) := box26365_8_gram63_rightRows.map Grid.ofRows
private theorem box26365_8_gram63_right_eq : splitChild? row26365Orientation.signs box26365_8_gram63_run0 0 0 2 9 (-160892363325204) true = box26365_8_gram63_right := by decide +kernel

private theorem box26365_8_gram64_run : box26365_8_gram63_left.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram63_left :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram63_left

private def box26365_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram63_left 0 0 2 4 (-67729913239151) false).map Grid.toRows)
private def box26365_8_gram64_left : Option (Grid 12) := box26365_8_gram64_leftRows.map Grid.ofRows
private theorem box26365_8_gram64_left_eq : splitChild? row26365Orientation.signs box26365_8_gram63_left 0 0 2 4 (-67729913239151) false = box26365_8_gram64_left := by decide +kernel

private def box26365_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram63_left 0 0 2 4 (-67729913239151) true).map Grid.toRows)
private def box26365_8_gram64_right : Option (Grid 12) := box26365_8_gram64_rightRows.map Grid.ofRows
private theorem box26365_8_gram64_right_eq : splitChild? row26365Orientation.signs box26365_8_gram63_left 0 0 2 4 (-67729913239151) true = box26365_8_gram64_right := by decide +kernel

private theorem box26365_8_gram65_run : box26365_8_gram64_left.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram64_left :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram64_left

private def box26365_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram64_left 0 0 2 9 (-184002584813056) false).map Grid.toRows)
private def box26365_8_gram65_left : Option (Grid 12) := box26365_8_gram65_leftRows.map Grid.ofRows
private theorem box26365_8_gram65_left_eq : splitChild? row26365Orientation.signs box26365_8_gram64_left 0 0 2 9 (-184002584813056) false = box26365_8_gram65_left := by decide +kernel

private def box26365_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram64_left 0 0 2 9 (-184002584813056) true).map Grid.toRows)
private def box26365_8_gram65_right : Option (Grid 12) := box26365_8_gram65_rightRows.map Grid.ofRows
private theorem box26365_8_gram65_right_eq : splitChild? row26365Orientation.signs box26365_8_gram64_left 0 0 2 9 (-184002584813056) true = box26365_8_gram65_right := by decide +kernel

private def box26365_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram65_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_8_gram66_run0 : Option (Grid 12) := box26365_8_gram66_run0Rows.map Grid.ofRows
private theorem box26365_8_gram66_run0_eq : (box26365_8_gram65_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_8_gram66_run0 := by decide +kernel

private theorem box26365_8_gram66_run : box26365_8_gram65_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_8_gram66_run0 :=
  box26365_8_gram66_run0_eq

private def box26365_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram66_run0 0 0 2 4 (-88317750059766) false).map Grid.toRows)
private def box26365_8_gram66_left : Option (Grid 12) := box26365_8_gram66_leftRows.map Grid.ofRows
private theorem box26365_8_gram66_left_eq : splitChild? row26365Orientation.signs box26365_8_gram66_run0 0 0 2 4 (-88317750059766) false = box26365_8_gram66_left := by decide +kernel

private def box26365_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram66_run0 0 0 2 4 (-88317750059766) true).map Grid.toRows)
private def box26365_8_gram66_right : Option (Grid 12) := box26365_8_gram66_rightRows.map Grid.ofRows
private theorem box26365_8_gram66_right_eq : splitChild? row26365Orientation.signs box26365_8_gram66_run0 0 0 2 4 (-88317750059766) true = box26365_8_gram66_right := by decide +kernel

private def box26365_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram66_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b972b54265a15421b980b48021408420b120b2875293b483b08232413280218098408740824087208420b287a186a165804252618061846061209042604290726072a8428742764270427492))).map Grid.toRows)
private def box26365_8_gram67_run0 : Option (Grid 12) := box26365_8_gram67_run0Rows.map Grid.ofRows
private theorem box26365_8_gram67_run0_eq : (box26365_8_gram66_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b972b54265a15421b980b48021408420b120b2875293b483b08232413280218098408740824087208420b287a186a165804252618061846061209042604290726072a8428742764270427492)) = box26365_8_gram67_run0 := by decide +kernel

private def box26365_8_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram67_run0.bind (run row26365Orientation.signs 10 0x21b8b297b1a5a165b972b54265a15421b980b480))).map Grid.toRows)
private def box26365_8_gram67_run32 : Option (Grid 12) := box26365_8_gram67_run32Rows.map Grid.ofRows
private theorem box26365_8_gram67_run32_eq : (box26365_8_gram67_run0.bind (run row26365Orientation.signs 10 0x21b8b297b1a5a165b972b54265a15421b980b480)) = box26365_8_gram67_run32 := by decide +kernel

private theorem box26365_8_gram67_run : box26365_8_gram66_left.bind (run row26365Orientation.signs 42 0x21b8b297b1a5a165b972b54265a15421b980b48021408420b120b2875293b483b08232413280218098408740824087208420b287a186a165804252618061846061209042604290726072a8428742764270427492) = box26365_8_gram67_run32 :=
  run_from_eq row26365Orientation.signs 32 10 0x21b8b297b1a5a165b972b54265a15421b980b48021408420b120b2875293b483b08232413280218098408740824087208420b287a186a165804252618061846061209042604290726072a8428742764270427492 box26365_8_gram67_run0_eq (box26365_8_gram67_run32_eq)

def box26365_8_gram67 : Tree 12 := .close 42 0x21b8b297b1a5a165b972b54265a15421b980b48021408420b120b2875293b483b08232413280218098408740824087208420b287a186a165804252618061846061209042604290726072a8428742764270427492
private theorem box26365_8_gram67_checked : box26365_8_gram67.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram66_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram67_run (by decide +kernel)

private def box26365_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram66_right.bind (run row26365Orientation.signs 10 0x8072874082408430804374927082846280427042))).map Grid.toRows)
private def box26365_8_gram68_run0 : Option (Grid 12) := box26365_8_gram68_run0Rows.map Grid.ofRows
private theorem box26365_8_gram68_run0_eq : (box26365_8_gram66_right.bind (run row26365Orientation.signs 10 0x8072874082408430804374927082846280427042)) = box26365_8_gram68_run0 := by decide +kernel

private theorem box26365_8_gram68_run : box26365_8_gram66_right.bind (run row26365Orientation.signs 10 0x8072874082408430804374927082846280427042) = box26365_8_gram68_run0 :=
  box26365_8_gram68_run0_eq

def box26365_8_gram68 : Tree 12 := .close 10 0x8072874082408430804374927082846280427042
private theorem box26365_8_gram68_checked : box26365_8_gram68.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram66_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram68_run (by decide +kernel)

def box26365_8_gram66 : Tree 12 := .split 1 0x7492 2 4 (-88317750059766) box26365_8_gram67 box26365_8_gram68
private theorem box26365_8_gram66_checked : box26365_8_gram66.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram65_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram66_run box26365_8_gram66_left_eq box26365_8_gram66_right_eq box26365_8_gram67_checked box26365_8_gram68_checked

private def box26365_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram65_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_8_gram69_run0 : Option (Grid 12) := box26365_8_gram69_run0Rows.map Grid.ofRows
private theorem box26365_8_gram69_run0_eq : (box26365_8_gram65_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_8_gram69_run0 := by decide +kernel

private theorem box26365_8_gram69_run : box26365_8_gram65_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_8_gram69_run0 :=
  box26365_8_gram69_run0_eq

private def box26365_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram69_run0 0 0 2 4 (-88317750059766) false).map Grid.toRows)
private def box26365_8_gram69_left : Option (Grid 12) := box26365_8_gram69_leftRows.map Grid.ofRows
private theorem box26365_8_gram69_left_eq : splitChild? row26365Orientation.signs box26365_8_gram69_run0 0 0 2 4 (-88317750059766) false = box26365_8_gram69_left := by decide +kernel

private def box26365_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram69_run0 0 0 2 4 (-88317750059766) true).map Grid.toRows)
private def box26365_8_gram69_right : Option (Grid 12) := box26365_8_gram69_rightRows.map Grid.ofRows
private theorem box26365_8_gram69_right_eq : splitChild? row26365Orientation.signs box26365_8_gram69_run0 0 0 2 4 (-88317750059766) true = box26365_8_gram69_right := by decide +kernel

private def box26365_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram69_left.bind (run row26365Orientation.signs 32 0xb1a5a165b182b54265a152a1a2615421b480b297b1a6a1865293b4838143b382b0823241a821b9803280984082402140842080425491806184602160a165b0a46194a0646593b48390426042914091306310a297b28787b290726072a742874276427042b287749287429642))).map Grid.toRows)
private def box26365_8_gram70_run0 : Option (Grid 12) := box26365_8_gram70_run0Rows.map Grid.ofRows
private theorem box26365_8_gram70_run0_eq : (box26365_8_gram69_left.bind (run row26365Orientation.signs 32 0xb1a5a165b182b54265a152a1a2615421b480b297b1a6a1865293b4838143b382b0823241a821b9803280984082402140842080425491806184602160a165b0a46194a0646593b48390426042914091306310a297b28787b290726072a742874276427042b287749287429642)) = box26365_8_gram70_run0 := by decide +kernel

private def box26365_8_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram70_run0.bind (run row26365Orientation.signs 22 0xb1a5a165b182b54265a152a1a2615421b480b297b1a6a1865293b4838143b382b0823241a821b98032809840))).map Grid.toRows)
private def box26365_8_gram70_run32 : Option (Grid 12) := box26365_8_gram70_run32Rows.map Grid.ofRows
private theorem box26365_8_gram70_run32_eq : (box26365_8_gram70_run0.bind (run row26365Orientation.signs 22 0xb1a5a165b182b54265a152a1a2615421b480b297b1a6a1865293b4838143b382b0823241a821b98032809840)) = box26365_8_gram70_run32 := by decide +kernel

private theorem box26365_8_gram70_run : box26365_8_gram69_left.bind (run row26365Orientation.signs 54 0xb1a5a165b182b54265a152a1a2615421b480b297b1a6a1865293b4838143b382b0823241a821b9803280984082402140842080425491806184602160a165b0a46194a0646593b48390426042914091306310a297b28787b290726072a742874276427042b287749287429642) = box26365_8_gram70_run32 :=
  run_from_eq row26365Orientation.signs 32 22 0xb1a5a165b182b54265a152a1a2615421b480b297b1a6a1865293b4838143b382b0823241a821b9803280984082402140842080425491806184602160a165b0a46194a0646593b48390426042914091306310a297b28787b290726072a742874276427042b287749287429642 box26365_8_gram70_run0_eq (box26365_8_gram70_run32_eq)

def box26365_8_gram70 : Tree 12 := .close 54 0xb1a5a165b182b54265a152a1a2615421b480b297b1a6a1865293b4838143b382b0823241a821b9803280984082402140842080425491806184602160a165b0a46194a0646593b48390426042914091306310a297b28787b290726072a742874276427042b287749287429642
private theorem box26365_8_gram70_checked : box26365_8_gram70.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram69_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram70_run (by decide +kernel)

private def box26365_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram69_right.bind (run row26365Orientation.signs 14 0x80428061847082708740843087206074804374928462764280427042))).map Grid.toRows)
private def box26365_8_gram71_run0 : Option (Grid 12) := box26365_8_gram71_run0Rows.map Grid.ofRows
private theorem box26365_8_gram71_run0_eq : (box26365_8_gram69_right.bind (run row26365Orientation.signs 14 0x80428061847082708740843087206074804374928462764280427042)) = box26365_8_gram71_run0 := by decide +kernel

private theorem box26365_8_gram71_run : box26365_8_gram69_right.bind (run row26365Orientation.signs 14 0x80428061847082708740843087206074804374928462764280427042) = box26365_8_gram71_run0 :=
  box26365_8_gram71_run0_eq

def box26365_8_gram71 : Tree 12 := .close 14 0x80428061847082708740843087206074804374928462764280427042
private theorem box26365_8_gram71_checked : box26365_8_gram71.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram69_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram71_run (by decide +kernel)

def box26365_8_gram69 : Tree 12 := .split 1 0x7492 2 4 (-88317750059766) box26365_8_gram70 box26365_8_gram71
private theorem box26365_8_gram69_checked : box26365_8_gram69.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram65_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram69_run box26365_8_gram69_left_eq box26365_8_gram69_right_eq box26365_8_gram70_checked box26365_8_gram71_checked

def box26365_8_gram65 : Tree 12 := .split 0 0x0 2 9 (-184002584813056) box26365_8_gram66 box26365_8_gram69
private theorem box26365_8_gram65_checked : box26365_8_gram65.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram64_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram65_run box26365_8_gram65_left_eq box26365_8_gram65_right_eq box26365_8_gram66_checked box26365_8_gram69_checked

private def box26365_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram64_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_8_gram72_run0 : Option (Grid 12) := box26365_8_gram72_run0Rows.map Grid.ofRows
private theorem box26365_8_gram72_run0_eq : (box26365_8_gram64_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_8_gram72_run0 := by decide +kernel

private theorem box26365_8_gram72_run : box26365_8_gram64_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_8_gram72_run0 :=
  box26365_8_gram72_run0_eq

def box26365_8_gram72 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_8_gram72_checked : box26365_8_gram72.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram72_run (by decide +kernel)

def box26365_8_gram64 : Tree 12 := .split 0 0x0 2 4 (-67729913239151) box26365_8_gram65 box26365_8_gram72
private theorem box26365_8_gram64_checked : box26365_8_gram64.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram64_run box26365_8_gram64_left_eq box26365_8_gram64_right_eq box26365_8_gram65_checked box26365_8_gram72_checked

private theorem box26365_8_gram73_run : box26365_8_gram63_right.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram63_right :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram63_right

private def box26365_8_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram63_right 0 0 2 4 (-67729913239151) false).map Grid.toRows)
private def box26365_8_gram73_left : Option (Grid 12) := box26365_8_gram73_leftRows.map Grid.ofRows
private theorem box26365_8_gram73_left_eq : splitChild? row26365Orientation.signs box26365_8_gram63_right 0 0 2 4 (-67729913239151) false = box26365_8_gram73_left := by decide +kernel

private def box26365_8_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram63_right 0 0 2 4 (-67729913239151) true).map Grid.toRows)
private def box26365_8_gram73_right : Option (Grid 12) := box26365_8_gram73_rightRows.map Grid.ofRows
private theorem box26365_8_gram73_right_eq : splitChild? row26365Orientation.signs box26365_8_gram63_right 0 0 2 4 (-67729913239151) true = box26365_8_gram73_right := by decide +kernel

private def box26365_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram73_left.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_8_gram74_run0 : Option (Grid 12) := box26365_8_gram74_run0Rows.map Grid.ofRows
private theorem box26365_8_gram74_run0_eq : (box26365_8_gram73_left.bind (run row26365Orientation.signs 1 0x8462)) = box26365_8_gram74_run0 := by decide +kernel

private theorem box26365_8_gram74_run : box26365_8_gram73_left.bind (run row26365Orientation.signs 1 0x8462) = box26365_8_gram74_run0 :=
  box26365_8_gram74_run0_eq

private def box26365_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram74_run0 0 0 2 9 (-137782141837352) false).map Grid.toRows)
private def box26365_8_gram74_left : Option (Grid 12) := box26365_8_gram74_leftRows.map Grid.ofRows
private theorem box26365_8_gram74_left_eq : splitChild? row26365Orientation.signs box26365_8_gram74_run0 0 0 2 9 (-137782141837352) false = box26365_8_gram74_left := by decide +kernel

private def box26365_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram74_run0 0 0 2 9 (-137782141837352) true).map Grid.toRows)
private def box26365_8_gram74_right : Option (Grid 12) := box26365_8_gram74_rightRows.map Grid.ofRows
private theorem box26365_8_gram74_right_eq : splitChild? row26365Orientation.signs box26365_8_gram74_run0 0 0 2 9 (-137782141837352) true = box26365_8_gram74_right := by decide +kernel

private def box26365_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram74_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_8_gram75_run0 : Option (Grid 12) := box26365_8_gram75_run0Rows.map Grid.ofRows
private theorem box26365_8_gram75_run0_eq : (box26365_8_gram74_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_8_gram75_run0 := by decide +kernel

private theorem box26365_8_gram75_run : box26365_8_gram74_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_8_gram75_run0 :=
  box26365_8_gram75_run0_eq

private def box26365_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram75_run0 0 0 2 4 (-88317750059766) false).map Grid.toRows)
private def box26365_8_gram75_left : Option (Grid 12) := box26365_8_gram75_leftRows.map Grid.ofRows
private theorem box26365_8_gram75_left_eq : splitChild? row26365Orientation.signs box26365_8_gram75_run0 0 0 2 4 (-88317750059766) false = box26365_8_gram75_left := by decide +kernel

private def box26365_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram75_run0 0 0 2 4 (-88317750059766) true).map Grid.toRows)
private def box26365_8_gram75_right : Option (Grid 12) := box26365_8_gram75_rightRows.map Grid.ofRows
private theorem box26365_8_gram75_right_eq : splitChild? row26365Orientation.signs box26365_8_gram75_run0 0 0 2 4 (-88317750059766) true = box26365_8_gram75_right := by decide +kernel

private theorem box26365_8_gram76_run : box26365_8_gram75_left.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram75_left :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram75_left

private def box26365_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram75_left 0 0 2 9 (-149337252581278) false).map Grid.toRows)
private def box26365_8_gram76_left : Option (Grid 12) := box26365_8_gram76_leftRows.map Grid.ofRows
private theorem box26365_8_gram76_left_eq : splitChild? row26365Orientation.signs box26365_8_gram75_left 0 0 2 9 (-149337252581278) false = box26365_8_gram76_left := by decide +kernel

private def box26365_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram75_left 0 0 2 9 (-149337252581278) true).map Grid.toRows)
private def box26365_8_gram76_right : Option (Grid 12) := box26365_8_gram76_rightRows.map Grid.ofRows
private theorem box26365_8_gram76_right_eq : splitChild? row26365Orientation.signs box26365_8_gram75_left 0 0 2 9 (-149337252581278) true = box26365_8_gram76_right := by decide +kernel

private def box26365_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram76_left.bind (run row26365Orientation.signs 7 0x9420904290419130907270427492))).map Grid.toRows)
private def box26365_8_gram77_run0 : Option (Grid 12) := box26365_8_gram77_run0Rows.map Grid.ofRows
private theorem box26365_8_gram77_run0_eq : (box26365_8_gram76_left.bind (run row26365Orientation.signs 7 0x9420904290419130907270427492)) = box26365_8_gram77_run0 := by decide +kernel

private theorem box26365_8_gram77_run : box26365_8_gram76_left.bind (run row26365Orientation.signs 7 0x9420904290419130907270427492) = box26365_8_gram77_run0 :=
  box26365_8_gram77_run0_eq

def box26365_8_gram77 : Tree 12 := .close 7 0x9420904290419130907270427492
private theorem box26365_8_gram77_checked : box26365_8_gram77.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram76_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram77_run (by decide +kernel)

private def box26365_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram76_right.bind (run row26365Orientation.signs 8 0x70929072704270647692749260929642))).map Grid.toRows)
private def box26365_8_gram78_run0 : Option (Grid 12) := box26365_8_gram78_run0Rows.map Grid.ofRows
private theorem box26365_8_gram78_run0_eq : (box26365_8_gram76_right.bind (run row26365Orientation.signs 8 0x70929072704270647692749260929642)) = box26365_8_gram78_run0 := by decide +kernel

private theorem box26365_8_gram78_run : box26365_8_gram76_right.bind (run row26365Orientation.signs 8 0x70929072704270647692749260929642) = box26365_8_gram78_run0 :=
  box26365_8_gram78_run0_eq

def box26365_8_gram78 : Tree 12 := .close 8 0x70929072704270647692749260929642
private theorem box26365_8_gram78_checked : box26365_8_gram78.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram76_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram78_run (by decide +kernel)

def box26365_8_gram76 : Tree 12 := .split 0 0x0 2 9 (-149337252581278) box26365_8_gram77 box26365_8_gram78
private theorem box26365_8_gram76_checked : box26365_8_gram76.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram75_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram76_run box26365_8_gram76_left_eq box26365_8_gram76_right_eq box26365_8_gram77_checked box26365_8_gram78_checked

private def box26365_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram75_right.bind (run row26365Orientation.signs 16 0x8042806184708270874082408430872060748043749270828462764280427042))).map Grid.toRows)
private def box26365_8_gram79_run0 : Option (Grid 12) := box26365_8_gram79_run0Rows.map Grid.ofRows
private theorem box26365_8_gram79_run0_eq : (box26365_8_gram75_right.bind (run row26365Orientation.signs 16 0x8042806184708270874082408430872060748043749270828462764280427042)) = box26365_8_gram79_run0 := by decide +kernel

private theorem box26365_8_gram79_run : box26365_8_gram75_right.bind (run row26365Orientation.signs 16 0x8042806184708270874082408430872060748043749270828462764280427042) = box26365_8_gram79_run0 :=
  box26365_8_gram79_run0_eq

def box26365_8_gram79 : Tree 12 := .close 16 0x8042806184708270874082408430872060748043749270828462764280427042
private theorem box26365_8_gram79_checked : box26365_8_gram79.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram75_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram79_run (by decide +kernel)

def box26365_8_gram75 : Tree 12 := .split 1 0x7492 2 4 (-88317750059766) box26365_8_gram76 box26365_8_gram79
private theorem box26365_8_gram75_checked : box26365_8_gram75.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram74_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram75_run box26365_8_gram75_left_eq box26365_8_gram75_right_eq box26365_8_gram76_checked box26365_8_gram79_checked

private def box26365_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram74_right.bind (run row26365Orientation.signs 4 0x7492609290729642))).map Grid.toRows)
private def box26365_8_gram80_run0 : Option (Grid 12) := box26365_8_gram80_run0Rows.map Grid.ofRows
private theorem box26365_8_gram80_run0_eq : (box26365_8_gram74_right.bind (run row26365Orientation.signs 4 0x7492609290729642)) = box26365_8_gram80_run0 := by decide +kernel

private theorem box26365_8_gram80_run : box26365_8_gram74_right.bind (run row26365Orientation.signs 4 0x7492609290729642) = box26365_8_gram80_run0 :=
  box26365_8_gram80_run0_eq

private def box26365_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram80_run0 0 0 2 4 (-88317750059766) false).map Grid.toRows)
private def box26365_8_gram80_left : Option (Grid 12) := box26365_8_gram80_leftRows.map Grid.ofRows
private theorem box26365_8_gram80_left_eq : splitChild? row26365Orientation.signs box26365_8_gram80_run0 0 0 2 4 (-88317750059766) false = box26365_8_gram80_left := by decide +kernel

private def box26365_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram80_run0 0 0 2 4 (-88317750059766) true).map Grid.toRows)
private def box26365_8_gram80_right : Option (Grid 12) := box26365_8_gram80_rightRows.map Grid.ofRows
private theorem box26365_8_gram80_right_eq : splitChild? row26365Orientation.signs box26365_8_gram80_run0 0 0 2 4 (-88317750059766) true = box26365_8_gram80_right := by decide +kernel

private def box26365_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram80_left.bind (run row26365Orientation.signs 10 0x7240742070967492609290727062964276429042))).map Grid.toRows)
private def box26365_8_gram81_run0 : Option (Grid 12) := box26365_8_gram81_run0Rows.map Grid.ofRows
private theorem box26365_8_gram81_run0_eq : (box26365_8_gram80_left.bind (run row26365Orientation.signs 10 0x7240742070967492609290727062964276429042)) = box26365_8_gram81_run0 := by decide +kernel

private theorem box26365_8_gram81_run : box26365_8_gram80_left.bind (run row26365Orientation.signs 10 0x7240742070967492609290727062964276429042) = box26365_8_gram81_run0 :=
  box26365_8_gram81_run0_eq

def box26365_8_gram81 : Tree 12 := .close 10 0x7240742070967492609290727062964276429042
private theorem box26365_8_gram81_checked : box26365_8_gram81.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram80_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram81_run (by decide +kernel)

private def box26365_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram80_right.bind (run row26365Orientation.signs 6 0x706476927492709260929042))).map Grid.toRows)
private def box26365_8_gram82_run0 : Option (Grid 12) := box26365_8_gram82_run0Rows.map Grid.ofRows
private theorem box26365_8_gram82_run0_eq : (box26365_8_gram80_right.bind (run row26365Orientation.signs 6 0x706476927492709260929042)) = box26365_8_gram82_run0 := by decide +kernel

private theorem box26365_8_gram82_run : box26365_8_gram80_right.bind (run row26365Orientation.signs 6 0x706476927492709260929042) = box26365_8_gram82_run0 :=
  box26365_8_gram82_run0_eq

def box26365_8_gram82 : Tree 12 := .close 6 0x706476927492709260929042
private theorem box26365_8_gram82_checked : box26365_8_gram82.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram80_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram82_run (by decide +kernel)

def box26365_8_gram80 : Tree 12 := .split 4 0x7492609290729642 2 4 (-88317750059766) box26365_8_gram81 box26365_8_gram82
private theorem box26365_8_gram80_checked : box26365_8_gram80.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram74_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram80_run box26365_8_gram80_left_eq box26365_8_gram80_right_eq box26365_8_gram81_checked box26365_8_gram82_checked

def box26365_8_gram74 : Tree 12 := .split 1 0x8462 2 9 (-137782141837352) box26365_8_gram75 box26365_8_gram80
private theorem box26365_8_gram74_checked : box26365_8_gram74.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram73_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram74_run box26365_8_gram74_left_eq box26365_8_gram74_right_eq box26365_8_gram75_checked box26365_8_gram80_checked

private def box26365_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram73_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_8_gram83_run0 : Option (Grid 12) := box26365_8_gram83_run0Rows.map Grid.ofRows
private theorem box26365_8_gram83_run0_eq : (box26365_8_gram73_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_8_gram83_run0 := by decide +kernel

private theorem box26365_8_gram83_run : box26365_8_gram73_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_8_gram83_run0 :=
  box26365_8_gram83_run0_eq

def box26365_8_gram83 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_8_gram83_checked : box26365_8_gram83.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram73_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram83_run (by decide +kernel)

def box26365_8_gram73 : Tree 12 := .split 0 0x0 2 4 (-67729913239151) box26365_8_gram74 box26365_8_gram83
private theorem box26365_8_gram73_checked : box26365_8_gram73.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram63_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram73_run box26365_8_gram73_left_eq box26365_8_gram73_right_eq box26365_8_gram74_checked box26365_8_gram83_checked

def box26365_8_gram63 : Tree 12 := .split 1 0x8462 2 9 (-160892363325204) box26365_8_gram64 box26365_8_gram73
theorem box26365_8_gram63_checked : box26365_8_gram63.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram63_run box26365_8_gram63_left_eq box26365_8_gram63_right_eq box26365_8_gram64_checked box26365_8_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
