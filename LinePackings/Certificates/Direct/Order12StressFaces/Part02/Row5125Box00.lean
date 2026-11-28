module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box5125_0_start : Option (Grid 12) := box5125_0_startRows.map Grid.ofRows
private theorem box5125_0_start_eq : (some (angleStart row5125Pattern row5125Cuts (203787883138514, 204157319045446))) = box5125_0_start := by decide +kernel

private def box5125_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_start.bind (run row5125Orientation.signs 8 0x326121303210326140312130321043713261217021303210ba75a17351637143))).map Grid.toRows)
private def box5125_0_gram0_run0 : Option (Grid 12) := box5125_0_gram0_run0Rows.map Grid.ofRows
private theorem box5125_0_gram0_run0_eq : (box5125_0_start.bind (run row5125Orientation.signs 8 0x326121303210326140312130321043713261217021303210ba75a17351637143)) = box5125_0_gram0_run0 := by decide +kernel

private def box5125_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram0_run0.bind (run row5125Orientation.signs 8 0x32612130321032614031213032104371))).map Grid.toRows)
private def box5125_0_gram0_run8 : Option (Grid 12) := box5125_0_gram0_run8Rows.map Grid.ofRows
private theorem box5125_0_gram0_run8_eq : (box5125_0_gram0_run0.bind (run row5125Orientation.signs 8 0x32612130321032614031213032104371)) = box5125_0_gram0_run8 := by decide +kernel

private theorem box5125_0_gram0_run : box5125_0_start.bind (run row5125Orientation.signs 16 0x326121303210326140312130321043713261217021303210ba75a17351637143) = box5125_0_gram0_run8 :=
  run_from_eq row5125Orientation.signs 8 8 0x326121303210326140312130321043713261217021303210ba75a17351637143 box5125_0_gram0_run0_eq (box5125_0_gram0_run8_eq)

private def box5125_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram0_run8 0 0 6 9 (-108883598559678) false).map Grid.toRows)
private def box5125_0_gram0_left : Option (Grid 12) := box5125_0_gram0_leftRows.map Grid.ofRows
private theorem box5125_0_gram0_left_eq : splitChild? row5125Orientation.signs box5125_0_gram0_run8 0 0 6 9 (-108883598559678) false = box5125_0_gram0_left := by decide +kernel

private def box5125_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram0_run8 0 0 6 9 (-108883598559678) true).map Grid.toRows)
private def box5125_0_gram0_right : Option (Grid 12) := box5125_0_gram0_rightRows.map Grid.ofRows
private theorem box5125_0_gram0_right_eq : splitChild? row5125Orientation.signs box5125_0_gram0_run8 0 0 6 9 (-108883598559678) true = box5125_0_gram0_right := by decide +kernel

private def box5125_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram0_left.bind (run row5125Orientation.signs 6 0x2130713243713210a6957132))).map Grid.toRows)
private def box5125_0_gram1_run0 : Option (Grid 12) := box5125_0_gram1_run0Rows.map Grid.ofRows
private theorem box5125_0_gram1_run0_eq : (box5125_0_gram0_left.bind (run row5125Orientation.signs 6 0x2130713243713210a6957132)) = box5125_0_gram1_run0 := by decide +kernel

private theorem box5125_0_gram1_run : box5125_0_gram0_left.bind (run row5125Orientation.signs 6 0x2130713243713210a6957132) = box5125_0_gram1_run0 :=
  box5125_0_gram1_run0_eq

private def box5125_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram1_run0 0 0 10 11 (95919316689618) false).map Grid.toRows)
private def box5125_0_gram1_left : Option (Grid 12) := box5125_0_gram1_leftRows.map Grid.ofRows
private theorem box5125_0_gram1_left_eq : splitChild? row5125Orientation.signs box5125_0_gram1_run0 0 0 10 11 (95919316689618) false = box5125_0_gram1_left := by decide +kernel

private def box5125_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram1_run0 0 0 10 11 (95919316689618) true).map Grid.toRows)
private def box5125_0_gram1_right : Option (Grid 12) := box5125_0_gram1_rightRows.map Grid.ofRows
private theorem box5125_0_gram1_right_eq : splitChild? row5125Orientation.signs box5125_0_gram1_run0 0 0 10 11 (95919316689618) true = box5125_0_gram1_right := by decide +kernel

private def box5125_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram1_left.bind (run row5125Orientation.signs 3 0x659776b9b7a5))).map Grid.toRows)
private def box5125_0_gram2_run0 : Option (Grid 12) := box5125_0_gram2_run0Rows.map Grid.ofRows
private theorem box5125_0_gram2_run0_eq : (box5125_0_gram1_left.bind (run row5125Orientation.signs 3 0x659776b9b7a5)) = box5125_0_gram2_run0 := by decide +kernel

private theorem box5125_0_gram2_run : box5125_0_gram1_left.bind (run row5125Orientation.signs 3 0x659776b9b7a5) = box5125_0_gram2_run0 :=
  box5125_0_gram2_run0_eq

private def box5125_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram2_run0 0 0 6 9 (-156520458802562) false).map Grid.toRows)
private def box5125_0_gram2_left : Option (Grid 12) := box5125_0_gram2_leftRows.map Grid.ofRows
private theorem box5125_0_gram2_left_eq : splitChild? row5125Orientation.signs box5125_0_gram2_run0 0 0 6 9 (-156520458802562) false = box5125_0_gram2_left := by decide +kernel

private def box5125_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram2_run0 0 0 6 9 (-156520458802562) true).map Grid.toRows)
private def box5125_0_gram2_right : Option (Grid 12) := box5125_0_gram2_rightRows.map Grid.ofRows
private theorem box5125_0_gram2_right_eq : splitChild? row5125Orientation.signs box5125_0_gram2_run0 0 0 6 9 (-156520458802562) true = box5125_0_gram2_right := by decide +kernel

private def box5125_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram2_left.bind (run row5125Orientation.signs 6 0x76b9b7a9ba97b79676a5a695))).map Grid.toRows)
private def box5125_0_gram3_run0 : Option (Grid 12) := box5125_0_gram3_run0Rows.map Grid.ofRows
private theorem box5125_0_gram3_run0_eq : (box5125_0_gram2_left.bind (run row5125Orientation.signs 6 0x76b9b7a9ba97b79676a5a695)) = box5125_0_gram3_run0 := by decide +kernel

private theorem box5125_0_gram3_run : box5125_0_gram2_left.bind (run row5125Orientation.signs 6 0x76b9b7a9ba97b79676a5a695) = box5125_0_gram3_run0 :=
  box5125_0_gram3_run0_eq

def box5125_0_gram3 : Tree 12 := .close 6 0x76b9b7a9ba97b79676a5a695
private theorem box5125_0_gram3_checked : box5125_0_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_0_gram3_run (by decide +kernel)

private def box5125_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram2_right.bind (run row5125Orientation.signs 8 0x816464738172876187ba86ba76b964b9b7a976a9b4a982a6ba9696a5a6b9a69776b9))).map Grid.toRows)
private def box5125_0_gram4_run0 : Option (Grid 12) := box5125_0_gram4_run0Rows.map Grid.ofRows
private theorem box5125_0_gram4_run0_eq : (box5125_0_gram2_right.bind (run row5125Orientation.signs 8 0x816464738172876187ba86ba76b964b9b7a976a9b4a982a6ba9696a5a6b9a69776b9)) = box5125_0_gram4_run0 := by decide +kernel

private def box5125_0_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram4_run0.bind (run row5125Orientation.signs 8 0x816464738172876187ba86ba76b964b9b7a9))).map Grid.toRows)
private def box5125_0_gram4_run8 : Option (Grid 12) := box5125_0_gram4_run8Rows.map Grid.ofRows
private theorem box5125_0_gram4_run8_eq : (box5125_0_gram4_run0.bind (run row5125Orientation.signs 8 0x816464738172876187ba86ba76b964b9b7a9)) = box5125_0_gram4_run8 := by decide +kernel

private def box5125_0_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram4_run8.bind (run row5125Orientation.signs 1 0x8164))).map Grid.toRows)
private def box5125_0_gram4_run16 : Option (Grid 12) := box5125_0_gram4_run16Rows.map Grid.ofRows
private theorem box5125_0_gram4_run16_eq : (box5125_0_gram4_run8.bind (run row5125Orientation.signs 1 0x8164)) = box5125_0_gram4_run16 := by decide +kernel

private theorem box5125_0_gram4_run : box5125_0_gram2_right.bind (run row5125Orientation.signs 17 0x816464738172876187ba86ba76b964b9b7a976a9b4a982a6ba9696a5a6b9a69776b9) = box5125_0_gram4_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x816464738172876187ba86ba76b964b9b7a976a9b4a982a6ba9696a5a6b9a69776b9 box5125_0_gram4_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x816464738172876187ba86ba76b964b9b7a9 box5125_0_gram4_run8_eq (box5125_0_gram4_run16_eq))

def box5125_0_gram4 : Tree 12 := .close 17 0x816464738172876187ba86ba76b964b9b7a976a9b4a982a6ba9696a5a6b9a69776b9
private theorem box5125_0_gram4_checked : box5125_0_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box5125_0_gram4_run (by decide +kernel)

def box5125_0_gram2 : Tree 12 := .split 3 0x659776b9b7a5 6 9 (-156520458802562) box5125_0_gram3 box5125_0_gram4
private theorem box5125_0_gram2_checked : box5125_0_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_0_gram2_run box5125_0_gram2_left_eq box5125_0_gram2_right_eq box5125_0_gram3_checked box5125_0_gram4_checked

private def box5125_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram1_right.bind (run row5125Orientation.signs 8 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8))).map Grid.toRows)
private def box5125_0_gram5_run0 : Option (Grid 12) := box5125_0_gram5_run0Rows.map Grid.ofRows
private theorem box5125_0_gram5_run0_eq : (box5125_0_gram1_right.bind (run row5125Orientation.signs 8 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8)) = box5125_0_gram5_run0 := by decide +kernel

private def box5125_0_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram5_run0.bind (run row5125Orientation.signs 3 0x742042104295))).map Grid.toRows)
private def box5125_0_gram5_run8 : Option (Grid 12) := box5125_0_gram5_run8Rows.map Grid.ofRows
private theorem box5125_0_gram5_run8_eq : (box5125_0_gram5_run0.bind (run row5125Orientation.signs 3 0x742042104295)) = box5125_0_gram5_run8 := by decide +kernel

private theorem box5125_0_gram5_run : box5125_0_gram1_right.bind (run row5125Orientation.signs 11 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8) = box5125_0_gram5_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8 box5125_0_gram5_run0_eq (box5125_0_gram5_run8_eq)

def box5125_0_gram5 : Tree 12 := .close 11 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8
private theorem box5125_0_gram5_checked : box5125_0_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_0_gram5_run (by decide +kernel)

def box5125_0_gram1 : Tree 12 := .split 6 0x2130713243713210a6957132 10 11 (95919316689618) box5125_0_gram2 box5125_0_gram5
private theorem box5125_0_gram1_checked : box5125_0_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_0_gram1_run box5125_0_gram1_left_eq box5125_0_gram1_right_eq box5125_0_gram2_checked box5125_0_gram5_checked

private def box5125_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram0_right.bind (run row5125Orientation.signs 8 0x4210a69740717621517371326032321021303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5125_0_gram6_run0 : Option (Grid 12) := box5125_0_gram6_run0Rows.map Grid.ofRows
private theorem box5125_0_gram6_run0_eq : (box5125_0_gram0_right.bind (run row5125Orientation.signs 8 0x4210a69740717621517371326032321021303210326121303210326121303210326121303210)) = box5125_0_gram6_run0 := by decide +kernel

private def box5125_0_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram6_run0.bind (run row5125Orientation.signs 8 0x4210a697407176215173713260323210213032103261))).map Grid.toRows)
private def box5125_0_gram6_run8 : Option (Grid 12) := box5125_0_gram6_run8Rows.map Grid.ofRows
private theorem box5125_0_gram6_run8_eq : (box5125_0_gram6_run0.bind (run row5125Orientation.signs 8 0x4210a697407176215173713260323210213032103261)) = box5125_0_gram6_run8 := by decide +kernel

private def box5125_0_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram6_run8.bind (run row5125Orientation.signs 3 0x4210a6974071))).map Grid.toRows)
private def box5125_0_gram6_run16 : Option (Grid 12) := box5125_0_gram6_run16Rows.map Grid.ofRows
private theorem box5125_0_gram6_run16_eq : (box5125_0_gram6_run8.bind (run row5125Orientation.signs 3 0x4210a6974071)) = box5125_0_gram6_run16 := by decide +kernel

private theorem box5125_0_gram6_run : box5125_0_gram0_right.bind (run row5125Orientation.signs 19 0x4210a69740717621517371326032321021303210326121303210326121303210326121303210) = box5125_0_gram6_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0x4210a69740717621517371326032321021303210326121303210326121303210326121303210 box5125_0_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 3 0x4210a697407176215173713260323210213032103261 box5125_0_gram6_run8_eq (box5125_0_gram6_run16_eq))

private def box5125_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram6_run16 0 0 10 11 (95919316689618) false).map Grid.toRows)
private def box5125_0_gram6_left : Option (Grid 12) := box5125_0_gram6_leftRows.map Grid.ofRows
private theorem box5125_0_gram6_left_eq : splitChild? row5125Orientation.signs box5125_0_gram6_run16 0 0 10 11 (95919316689618) false = box5125_0_gram6_left := by decide +kernel

private def box5125_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram6_run16 0 0 10 11 (95919316689618) true).map Grid.toRows)
private def box5125_0_gram6_right : Option (Grid 12) := box5125_0_gram6_rightRows.map Grid.ofRows
private theorem box5125_0_gram6_right_eq : splitChild? row5125Orientation.signs box5125_0_gram6_run16 0 0 10 11 (95919316689618) true = box5125_0_gram6_right := by decide +kernel

private def box5125_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram6_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_0_gram7_run0 : Option (Grid 12) := box5125_0_gram7_run0Rows.map Grid.ofRows
private theorem box5125_0_gram7_run0_eq : (box5125_0_gram6_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_0_gram7_run0 := by decide +kernel

private theorem box5125_0_gram7_run : box5125_0_gram6_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_0_gram7_run0 :=
  box5125_0_gram7_run0_eq

private def box5125_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram7_run0 0 0 6 9 (-61246738316794) false).map Grid.toRows)
private def box5125_0_gram7_left : Option (Grid 12) := box5125_0_gram7_leftRows.map Grid.ofRows
private theorem box5125_0_gram7_left_eq : splitChild? row5125Orientation.signs box5125_0_gram7_run0 0 0 6 9 (-61246738316794) false = box5125_0_gram7_left := by decide +kernel

private def box5125_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram7_run0 0 0 6 9 (-61246738316794) true).map Grid.toRows)
private def box5125_0_gram7_right : Option (Grid 12) := box5125_0_gram7_rightRows.map Grid.ofRows
private theorem box5125_0_gram7_right_eq : splitChild? row5125Orientation.signs box5125_0_gram7_run0 0 0 6 9 (-61246738316794) true = box5125_0_gram7_right := by decide +kernel

private def box5125_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram7_left.bind (run row5125Orientation.signs 3 0x65a9a6b9a695))).map Grid.toRows)
private def box5125_0_gram8_run0 : Option (Grid 12) := box5125_0_gram8_run0Rows.map Grid.ofRows
private theorem box5125_0_gram8_run0_eq : (box5125_0_gram7_left.bind (run row5125Orientation.signs 3 0x65a9a6b9a695)) = box5125_0_gram8_run0 := by decide +kernel

private theorem box5125_0_gram8_run : box5125_0_gram7_left.bind (run row5125Orientation.signs 3 0x65a9a6b9a695) = box5125_0_gram8_run0 :=
  box5125_0_gram8_run0_eq

private def box5125_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram8_run0 0 0 10 11 (54764597381764) false).map Grid.toRows)
private def box5125_0_gram8_left : Option (Grid 12) := box5125_0_gram8_leftRows.map Grid.ofRows
private theorem box5125_0_gram8_left_eq : splitChild? row5125Orientation.signs box5125_0_gram8_run0 0 0 10 11 (54764597381764) false = box5125_0_gram8_left := by decide +kernel

private def box5125_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram8_run0 0 0 10 11 (54764597381764) true).map Grid.toRows)
private def box5125_0_gram8_right : Option (Grid 12) := box5125_0_gram8_rightRows.map Grid.ofRows
private theorem box5125_0_gram8_right_eq : splitChild? row5125Orientation.signs box5125_0_gram8_run0 0 0 10 11 (54764597381764) true = box5125_0_gram8_right := by decide +kernel

private def box5125_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram8_left.bind (run row5125Orientation.signs 8 0x51b651a6a1b5b1655194b1848174a693b1738172827182ba74b965a993a7a197b48791a6a396b3769376a2658174817287ba82baa6b976b9b7a9b5a9))).map Grid.toRows)
private def box5125_0_gram9_run0 : Option (Grid 12) := box5125_0_gram9_run0Rows.map Grid.ofRows
private theorem box5125_0_gram9_run0_eq : (box5125_0_gram8_left.bind (run row5125Orientation.signs 8 0x51b651a6a1b5b1655194b1848174a693b1738172827182ba74b965a993a7a197b48791a6a396b3769376a2658174817287ba82baa6b976b9b7a9b5a9)) = box5125_0_gram9_run0 := by decide +kernel

private def box5125_0_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram9_run0.bind (run row5125Orientation.signs 8 0x51b651a6a1b5b1655194b1848174a693b1738172827182ba74b965a993a7a197b48791a6a396b3769376a265))).map Grid.toRows)
private def box5125_0_gram9_run8 : Option (Grid 12) := box5125_0_gram9_run8Rows.map Grid.ofRows
private theorem box5125_0_gram9_run8_eq : (box5125_0_gram9_run0.bind (run row5125Orientation.signs 8 0x51b651a6a1b5b1655194b1848174a693b1738172827182ba74b965a993a7a197b48791a6a396b3769376a265)) = box5125_0_gram9_run8 := by decide +kernel

private def box5125_0_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram9_run8.bind (run row5125Orientation.signs 8 0x51b651a6a1b5b1655194b1848174a693b1738172827182ba74b965a9))).map Grid.toRows)
private def box5125_0_gram9_run16 : Option (Grid 12) := box5125_0_gram9_run16Rows.map Grid.ofRows
private theorem box5125_0_gram9_run16_eq : (box5125_0_gram9_run8.bind (run row5125Orientation.signs 8 0x51b651a6a1b5b1655194b1848174a693b1738172827182ba74b965a9)) = box5125_0_gram9_run16 := by decide +kernel

private def box5125_0_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram9_run16.bind (run row5125Orientation.signs 6 0x51b651a6a1b5b1655194b184))).map Grid.toRows)
private def box5125_0_gram9_run24 : Option (Grid 12) := box5125_0_gram9_run24Rows.map Grid.ofRows
private theorem box5125_0_gram9_run24_eq : (box5125_0_gram9_run16.bind (run row5125Orientation.signs 6 0x51b651a6a1b5b1655194b184)) = box5125_0_gram9_run24 := by decide +kernel

private theorem box5125_0_gram9_run : box5125_0_gram8_left.bind (run row5125Orientation.signs 30 0x51b651a6a1b5b1655194b1848174a693b1738172827182ba74b965a993a7a197b48791a6a396b3769376a2658174817287ba82baa6b976b9b7a9b5a9) = box5125_0_gram9_run24 :=
  run_from_eq row5125Orientation.signs 8 22 0x51b651a6a1b5b1655194b1848174a693b1738172827182ba74b965a993a7a197b48791a6a396b3769376a2658174817287ba82baa6b976b9b7a9b5a9 box5125_0_gram9_run0_eq (run_from_eq row5125Orientation.signs 8 14 0x51b651a6a1b5b1655194b1848174a693b1738172827182ba74b965a993a7a197b48791a6a396b3769376a265 box5125_0_gram9_run8_eq (run_from_eq row5125Orientation.signs 8 6 0x51b651a6a1b5b1655194b1848174a693b1738172827182ba74b965a9 box5125_0_gram9_run16_eq (box5125_0_gram9_run24_eq)))

def box5125_0_gram9 : Tree 12 := .close 30 0x51b651a6a1b5b1655194b1848174a693b1738172827182ba74b965a993a7a197b48791a6a396b3769376a2658174817287ba82baa6b976b9b7a9b5a9
private theorem box5125_0_gram9_checked : box5125_0_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box5125_0_gram9_run (by decide +kernel)

private def box5125_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram8_right.bind (run row5125Orientation.signs 8 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b19481949184b1a9b396a196987581659184817293b7a19791a687b5a6b586b582b59875b26587ba85ba76b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_0_gram10_run0 : Option (Grid 12) := box5125_0_gram10_run0Rows.map Grid.ofRows
private theorem box5125_0_gram10_run0_eq : (box5125_0_gram8_right.bind (run row5125Orientation.signs 8 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b19481949184b1a9b396a196987581659184817293b7a19791a687b5a6b586b582b59875b26587ba85ba76b9b7a9b5a9b4a9)) = box5125_0_gram10_run0 := by decide +kernel

private def box5125_0_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram10_run0.bind (run row5125Orientation.signs 8 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b19481949184b1a9b396a196987581659184817293b7a19791a687b5a6b586b582b5))).map Grid.toRows)
private def box5125_0_gram10_run8 : Option (Grid 12) := box5125_0_gram10_run8Rows.map Grid.ofRows
private theorem box5125_0_gram10_run8_eq : (box5125_0_gram10_run0.bind (run row5125Orientation.signs 8 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b19481949184b1a9b396a196987581659184817293b7a19791a687b5a6b586b582b5)) = box5125_0_gram10_run8 := by decide +kernel

private def box5125_0_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram10_run8.bind (run row5125Orientation.signs 8 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b19481949184b1a9b396a196987581659184))).map Grid.toRows)
private def box5125_0_gram10_run16 : Option (Grid 12) := box5125_0_gram10_run16Rows.map Grid.ofRows
private theorem box5125_0_gram10_run16_eq : (box5125_0_gram10_run8.bind (run row5125Orientation.signs 8 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b19481949184b1a9b396a196987581659184)) = box5125_0_gram10_run16 := by decide +kernel

private def box5125_0_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram10_run16.bind (run row5125Orientation.signs 8 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b194))).map Grid.toRows)
private def box5125_0_gram10_run24 : Option (Grid 12) := box5125_0_gram10_run24Rows.map Grid.ofRows
private theorem box5125_0_gram10_run24_eq : (box5125_0_gram10_run16.bind (run row5125Orientation.signs 8 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b194)) = box5125_0_gram10_run24 := by decide +kernel

private def box5125_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram10_run24.bind (run row5125Orientation.signs 8 0xb185b175817551b353b271b251b2b372b172))).map Grid.toRows)
private def box5125_0_gram10_run32 : Option (Grid 12) := box5125_0_gram10_run32Rows.map Grid.ofRows
private theorem box5125_0_gram10_run32_eq : (box5125_0_gram10_run24.bind (run row5125Orientation.signs 8 0xb185b175817551b353b271b251b2b372b172)) = box5125_0_gram10_run32 := by decide +kernel

private def box5125_0_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram10_run32.bind (run row5125Orientation.signs 1 0xb185))).map Grid.toRows)
private def box5125_0_gram10_run40 : Option (Grid 12) := box5125_0_gram10_run40Rows.map Grid.ofRows
private theorem box5125_0_gram10_run40_eq : (box5125_0_gram10_run32.bind (run row5125Orientation.signs 1 0xb185)) = box5125_0_gram10_run40 := by decide +kernel

private theorem box5125_0_gram10_run : box5125_0_gram8_right.bind (run row5125Orientation.signs 41 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b19481949184b1a9b396a196987581659184817293b7a19791a687b5a6b586b582b59875b26587ba85ba76b9b7a9b5a9b4a9) = box5125_0_gram10_run40 :=
  run_from_eq row5125Orientation.signs 8 33 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b19481949184b1a9b396a196987581659184817293b7a19791a687b5a6b586b582b59875b26587ba85ba76b9b7a9b5a9b4a9 box5125_0_gram10_run0_eq (run_from_eq row5125Orientation.signs 8 25 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b19481949184b1a9b396a196987581659184817293b7a19791a687b5a6b586b582b5 box5125_0_gram10_run8_eq (run_from_eq row5125Orientation.signs 8 17 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b19481949184b1a9b396a196987581659184 box5125_0_gram10_run16_eq (run_from_eq row5125Orientation.signs 8 9 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b194 box5125_0_gram10_run24_eq (run_from_eq row5125Orientation.signs 8 1 0xb185b175817551b353b271b251b2b372b172 box5125_0_gram10_run32_eq (box5125_0_gram10_run40_eq)))))

def box5125_0_gram10 : Tree 12 := .close 41 0xb185b175817551b353b271b251b2b372b172b271b261b1a951a771b6a196b365b19481949184b1a9b396a196987581659184817293b7a19791a687b5a6b586b582b59875b26587ba85ba76b9b7a9b5a9b4a9
private theorem box5125_0_gram10_checked : box5125_0_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_0_gram10_run (by decide +kernel)

def box5125_0_gram8 : Tree 12 := .split 3 0x65a9a6b9a695 10 11 (54764597381764) box5125_0_gram9 box5125_0_gram10
private theorem box5125_0_gram8_checked : box5125_0_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box5125_0_gram8_run box5125_0_gram8_left_eq box5125_0_gram8_right_eq box5125_0_gram9_checked box5125_0_gram10_checked

private def box5125_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram7_right.bind (run row5125Orientation.signs 8 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a693706376a993a7a396a69393a7a396429593a7a396926193a7a39693a7a39693a7a39693a7a396936191a6a6b964b9a6979163))).map Grid.toRows)
private def box5125_0_gram11_run0 : Option (Grid 12) := box5125_0_gram11_run0Rows.map Grid.ofRows
private theorem box5125_0_gram11_run0_eq : (box5125_0_gram7_right.bind (run row5125Orientation.signs 8 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a693706376a993a7a396a69393a7a396429593a7a396926193a7a39693a7a39693a7a39693a7a396936191a6a6b964b9a6979163)) = box5125_0_gram11_run0 := by decide +kernel

private def box5125_0_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram11_run0.bind (run row5125Orientation.signs 8 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a693706376a993a7a396a69393a7a396429593a7a396926193a7a39693a7a39693a7a396))).map Grid.toRows)
private def box5125_0_gram11_run8 : Option (Grid 12) := box5125_0_gram11_run8Rows.map Grid.ofRows
private theorem box5125_0_gram11_run8_eq : (box5125_0_gram11_run0.bind (run row5125Orientation.signs 8 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a693706376a993a7a396a69393a7a396429593a7a396926193a7a39693a7a39693a7a396)) = box5125_0_gram11_run8 := by decide +kernel

private def box5125_0_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram11_run8.bind (run row5125Orientation.signs 8 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a693706376a993a7a396a69393a7a396429593a7))).map Grid.toRows)
private def box5125_0_gram11_run16 : Option (Grid 12) := box5125_0_gram11_run16Rows.map Grid.ofRows
private theorem box5125_0_gram11_run16_eq : (box5125_0_gram11_run8.bind (run row5125Orientation.signs 8 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a693706376a993a7a396a69393a7a396429593a7)) = box5125_0_gram11_run16 := by decide +kernel

private def box5125_0_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram11_run16.bind (run row5125Orientation.signs 8 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a6937063))).map Grid.toRows)
private def box5125_0_gram11_run24 : Option (Grid 12) := box5125_0_gram11_run24Rows.map Grid.ofRows
private theorem box5125_0_gram11_run24_eq : (box5125_0_gram11_run16.bind (run row5125Orientation.signs 8 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a6937063)) = box5125_0_gram11_run24 := by decide +kernel

private def box5125_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram11_run24.bind (run row5125Orientation.signs 7 0x93a7a39640314321427093a7a396))).map Grid.toRows)
private def box5125_0_gram11_run32 : Option (Grid 12) := box5125_0_gram11_run32Rows.map Grid.ofRows
private theorem box5125_0_gram11_run32_eq : (box5125_0_gram11_run24.bind (run row5125Orientation.signs 7 0x93a7a39640314321427093a7a396)) = box5125_0_gram11_run32 := by decide +kernel

private theorem box5125_0_gram11_run : box5125_0_gram7_right.bind (run row5125Orientation.signs 39 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a693706376a993a7a396a69393a7a396429593a7a396926193a7a39693a7a39693a7a39693a7a396936191a6a6b964b9a6979163) = box5125_0_gram11_run32 :=
  run_from_eq row5125Orientation.signs 8 31 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a693706376a993a7a396a69393a7a396429593a7a396926193a7a39693a7a39693a7a39693a7a396936191a6a6b964b9a6979163 box5125_0_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 23 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a693706376a993a7a396a69393a7a396429593a7a396926193a7a39693a7a39693a7a396 box5125_0_gram11_run8_eq (run_from_eq row5125Orientation.signs 8 15 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a693706376a993a7a396a69393a7a396429593a7 box5125_0_gram11_run16_eq (run_from_eq row5125Orientation.signs 8 7 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a6937063 box5125_0_gram11_run24_eq (box5125_0_gram11_run32_eq))))

private def box5125_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram11_run32 0 0 10 11 (54764597381764) false).map Grid.toRows)
private def box5125_0_gram11_left : Option (Grid 12) := box5125_0_gram11_leftRows.map Grid.ofRows
private theorem box5125_0_gram11_left_eq : splitChild? row5125Orientation.signs box5125_0_gram11_run32 0 0 10 11 (54764597381764) false = box5125_0_gram11_left := by decide +kernel

private def box5125_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_0_gram11_run32 0 0 10 11 (54764597381764) true).map Grid.toRows)
private def box5125_0_gram11_right : Option (Grid 12) := box5125_0_gram11_rightRows.map Grid.ofRows
private theorem box5125_0_gram11_right_eq : splitChild? row5125Orientation.signs box5125_0_gram11_run32 0 0 10 11 (54764597381764) true = box5125_0_gram11_right := by decide +kernel

private def box5125_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram11_left.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b173706381724072714240317621652143214270213074b976a954a993a7b4874287a496a396329592748274a693645282718241427087bab7a9b5a993a7a396))).map Grid.toRows)
private def box5125_0_gram12_run0 : Option (Grid 12) := box5125_0_gram12_run0Rows.map Grid.ofRows
private theorem box5125_0_gram12_run0_eq : (box5125_0_gram11_left.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b173706381724072714240317621652143214270213074b976a954a993a7b4874287a496a396329592748274a693645282718241427087bab7a9b5a993a7a396)) = box5125_0_gram12_run0 := by decide +kernel

private def box5125_0_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram12_run0.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b173706381724072714240317621652143214270213074b976a954a993a7b4874287a496a396329592748274a6936452))).map Grid.toRows)
private def box5125_0_gram12_run8 : Option (Grid 12) := box5125_0_gram12_run8Rows.map Grid.ofRows
private theorem box5125_0_gram12_run8_eq : (box5125_0_gram12_run0.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b173706381724072714240317621652143214270213074b976a954a993a7b4874287a496a396329592748274a6936452)) = box5125_0_gram12_run8 := by decide +kernel

private def box5125_0_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram12_run8.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b173706381724072714240317621652143214270213074b976a954a993a7b487))).map Grid.toRows)
private def box5125_0_gram12_run16 : Option (Grid 12) := box5125_0_gram12_run16Rows.map Grid.ofRows
private theorem box5125_0_gram12_run16_eq : (box5125_0_gram12_run8.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b173706381724072714240317621652143214270213074b976a954a993a7b487)) = box5125_0_gram12_run16 := by decide +kernel

private def box5125_0_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram12_run16.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b1737063817240727142403176216521))).map Grid.toRows)
private def box5125_0_gram12_run24 : Option (Grid 12) := box5125_0_gram12_run24Rows.map Grid.ofRows
private theorem box5125_0_gram12_run24_eq : (box5125_0_gram12_run16.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b1737063817240727142403176216521)) = box5125_0_gram12_run24 := by decide +kernel

private def box5125_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram12_run24.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493))).map Grid.toRows)
private def box5125_0_gram12_run32 : Option (Grid 12) := box5125_0_gram12_run32Rows.map Grid.ofRows
private theorem box5125_0_gram12_run32_eq : (box5125_0_gram12_run24.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493)) = box5125_0_gram12_run32 := by decide +kernel

private def box5125_0_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram12_run32.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265))).map Grid.toRows)
private def box5125_0_gram12_run40 : Option (Grid 12) := box5125_0_gram12_run40Rows.map Grid.ofRows
private theorem box5125_0_gram12_run40_eq : (box5125_0_gram12_run32.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265)) = box5125_0_gram12_run40 := by decide +kernel

private def box5125_0_gram12_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram12_run40.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b2614031))).map Grid.toRows)
private def box5125_0_gram12_run48 : Option (Grid 12) := box5125_0_gram12_run48Rows.map Grid.ofRows
private theorem box5125_0_gram12_run48_eq : (box5125_0_gram12_run40.bind (run row5125Orientation.signs 8 0xb0545493b06354b2b4725062b352b0526052b3426032b2614031)) = box5125_0_gram12_run48 := by decide +kernel

private def box5125_0_gram12_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram12_run48.bind (run row5125Orientation.signs 5 0xb0545493b06354b2b472))).map Grid.toRows)
private def box5125_0_gram12_run56 : Option (Grid 12) := box5125_0_gram12_run56Rows.map Grid.ofRows
private theorem box5125_0_gram12_run56_eq : (box5125_0_gram12_run48.bind (run row5125Orientation.signs 5 0xb0545493b06354b2b472)) = box5125_0_gram12_run56 := by decide +kernel

private theorem box5125_0_gram12_run : box5125_0_gram11_left.bind (run row5125Orientation.signs 61 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b173706381724072714240317621652143214270213074b976a954a993a7b4874287a496a396329592748274a693645282718241427087bab7a9b5a993a7a396) = box5125_0_gram12_run56 :=
  run_from_eq row5125Orientation.signs 8 53 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b173706381724072714240317621652143214270213074b976a954a993a7b4874287a496a396329592748274a693645282718241427087bab7a9b5a993a7a396 box5125_0_gram12_run0_eq (run_from_eq row5125Orientation.signs 8 45 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b173706381724072714240317621652143214270213074b976a954a993a7b4874287a496a396329592748274a6936452 box5125_0_gram12_run8_eq (run_from_eq row5125Orientation.signs 8 37 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b173706381724072714240317621652143214270213074b976a954a993a7b487 box5125_0_gram12_run16_eq (run_from_eq row5125Orientation.signs 8 29 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b1737063817240727142403176216521 box5125_0_gram12_run24_eq (run_from_eq row5125Orientation.signs 8 21 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493 box5125_0_gram12_run32_eq (run_from_eq row5125Orientation.signs 8 13 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265 box5125_0_gram12_run40_eq (run_from_eq row5125Orientation.signs 8 5 0xb0545493b06354b2b4725062b352b0526052b3426032b2614031 box5125_0_gram12_run48_eq (box5125_0_gram12_run56_eq)))))))

def box5125_0_gram12 : Tree 12 := .close 61 0xb0545493b06354b2b4725062b352b0526052b3426032b26140314321427021303210b2a84287a295b265b1849274827432748174507465935493b173706381724072714240317621652143214270213074b976a954a993a7b4874287a496a396329592748274a693645282718241427087bab7a9b5a993a7a396
private theorem box5125_0_gram12_checked : box5125_0_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box5125_0_gram12_run (by decide +kernel)

private def box5125_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram11_right.bind (run row5125Orientation.signs 7 0x964164b9b4a8a496a69364526521))).map Grid.toRows)
private def box5125_0_gram13_run0 : Option (Grid 12) := box5125_0_gram13_run0Rows.map Grid.ofRows
private theorem box5125_0_gram13_run0_eq : (box5125_0_gram11_right.bind (run row5125Orientation.signs 7 0x964164b9b4a8a496a69364526521)) = box5125_0_gram13_run0 := by decide +kernel

private theorem box5125_0_gram13_run : box5125_0_gram11_right.bind (run row5125Orientation.signs 7 0x964164b9b4a8a496a69364526521) = box5125_0_gram13_run0 :=
  box5125_0_gram13_run0_eq

def box5125_0_gram13 : Tree 12 := .close 7 0x964164b9b4a8a496a69364526521
private theorem box5125_0_gram13_checked : box5125_0_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box5125_0_gram13_run (by decide +kernel)

def box5125_0_gram11 : Tree 12 := .split 39 0x93a7a39640314321427093a7a3967063407276a965a993a7a396a693706376a993a7a396a69393a7a396429593a7a396926193a7a39693a7a39693a7a39693a7a396936191a6a6b964b9a6979163 10 11 (54764597381764) box5125_0_gram12 box5125_0_gram13
private theorem box5125_0_gram11_checked : box5125_0_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box5125_0_gram11_run box5125_0_gram11_left_eq box5125_0_gram11_right_eq box5125_0_gram12_checked box5125_0_gram13_checked

def box5125_0_gram7 : Tree 12 := .split 1 0xb7a5 6 9 (-61246738316794) box5125_0_gram8 box5125_0_gram11
private theorem box5125_0_gram7_checked : box5125_0_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box5125_0_gram7_run box5125_0_gram7_left_eq box5125_0_gram7_right_eq box5125_0_gram8_checked box5125_0_gram11_checked

private def box5125_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram6_right.bind (run row5125Orientation.signs 8 0x9574547274524251427074a954a9a4b854b7706376b9b7a9b4a9b4a8))).map Grid.toRows)
private def box5125_0_gram14_run0 : Option (Grid 12) := box5125_0_gram14_run0Rows.map Grid.ofRows
private theorem box5125_0_gram14_run0_eq : (box5125_0_gram6_right.bind (run row5125Orientation.signs 8 0x9574547274524251427074a954a9a4b854b7706376b9b7a9b4a9b4a8)) = box5125_0_gram14_run0 := by decide +kernel

private def box5125_0_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_0_gram14_run0.bind (run row5125Orientation.signs 6 0x9574547274524251427074a9))).map Grid.toRows)
private def box5125_0_gram14_run8 : Option (Grid 12) := box5125_0_gram14_run8Rows.map Grid.ofRows
private theorem box5125_0_gram14_run8_eq : (box5125_0_gram14_run0.bind (run row5125Orientation.signs 6 0x9574547274524251427074a9)) = box5125_0_gram14_run8 := by decide +kernel

private theorem box5125_0_gram14_run : box5125_0_gram6_right.bind (run row5125Orientation.signs 14 0x9574547274524251427074a954a9a4b854b7706376b9b7a9b4a9b4a8) = box5125_0_gram14_run8 :=
  run_from_eq row5125Orientation.signs 8 6 0x9574547274524251427074a954a9a4b854b7706376b9b7a9b4a9b4a8 box5125_0_gram14_run0_eq (box5125_0_gram14_run8_eq)

def box5125_0_gram14 : Tree 12 := .close 14 0x9574547274524251427074a954a9a4b854b7706376b9b7a9b4a9b4a8
private theorem box5125_0_gram14_checked : box5125_0_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box5125_0_gram14_run (by decide +kernel)

def box5125_0_gram6 : Tree 12 := .split 19 0x4210a69740717621517371326032321021303210326121303210326121303210326121303210 10 11 (95919316689618) box5125_0_gram7 box5125_0_gram14
private theorem box5125_0_gram6_checked : box5125_0_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_0_gram6_run box5125_0_gram6_left_eq box5125_0_gram6_right_eq box5125_0_gram7_checked box5125_0_gram14_checked

def box5125_0_gram0 : Tree 12 := .split 16 0x326121303210326140312130321043713261217021303210ba75a17351637143 6 9 (-108883598559678) box5125_0_gram1 box5125_0_gram6
private theorem box5125_0_gram0_checked : box5125_0_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_0_start = true :=
  Tree.checkToFrom_split_eq box5125_0_gram0_run box5125_0_gram0_left_eq box5125_0_gram0_right_eq box5125_0_gram1_checked box5125_0_gram6_checked

def box5125_0 : CoherenceTree 12 := .box box5125_0_gram0

theorem box5125_0_checked : box5125_0.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box5125_0_gram0)
    box5125_0_start_eq box5125_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
