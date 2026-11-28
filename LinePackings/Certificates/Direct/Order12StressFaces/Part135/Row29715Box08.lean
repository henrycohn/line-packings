module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29715 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29715_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29715Pattern row29715Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box29715_8_start : Option (Grid 12) := box29715_8_startRows.map Grid.ofRows
private theorem box29715_8_start_eq : (some (angleStart row29715Pattern row29715Cuts (207112806300908, 207482242207841))) = box29715_8_start := by decide +kernel

private def box29715_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_start.bind (run row29715Orientation.signs 5 0x213043919486b4a5a470))).map Grid.toRows)
private def box29715_8_gram0_run0 : Option (Grid 12) := box29715_8_gram0_run0Rows.map Grid.ofRows
private theorem box29715_8_gram0_run0_eq : (box29715_8_start.bind (run row29715Orientation.signs 5 0x213043919486b4a5a470)) = box29715_8_gram0_run0 := by decide +kernel

private theorem box29715_8_gram0_run : box29715_8_start.bind (run row29715Orientation.signs 5 0x213043919486b4a5a470) = box29715_8_gram0_run0 :=
  box29715_8_gram0_run0_eq

private def box29715_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram0_run0 0 0 2 4 (-108879055895321) false).map Grid.toRows)
private def box29715_8_gram0_left : Option (Grid 12) := box29715_8_gram0_leftRows.map Grid.ofRows
private theorem box29715_8_gram0_left_eq : splitChild? row29715Orientation.signs box29715_8_gram0_run0 0 0 2 4 (-108879055895321) false = box29715_8_gram0_left := by decide +kernel

private def box29715_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram0_run0 0 0 2 4 (-108879055895321) true).map Grid.toRows)
private def box29715_8_gram0_right : Option (Grid 12) := box29715_8_gram0_rightRows.map Grid.ofRows
private theorem box29715_8_gram0_right_eq : splitChild? row29715Orientation.signs box29715_8_gram0_run0 0 0 2 4 (-108879055895321) true = box29715_8_gram0_right := by decide +kernel

private def box29715_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram0_left.bind (run row29715Orientation.signs 1 0x2140))).map Grid.toRows)
private def box29715_8_gram1_run0 : Option (Grid 12) := box29715_8_gram1_run0Rows.map Grid.ofRows
private theorem box29715_8_gram1_run0_eq : (box29715_8_gram0_left.bind (run row29715Orientation.signs 1 0x2140)) = box29715_8_gram1_run0 := by decide +kernel

private theorem box29715_8_gram1_run : box29715_8_gram0_left.bind (run row29715Orientation.signs 1 0x2140) = box29715_8_gram1_run0 :=
  box29715_8_gram1_run0_eq

private def box29715_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram1_run0 0 0 1 2 (81098863809791) false).map Grid.toRows)
private def box29715_8_gram1_left : Option (Grid 12) := box29715_8_gram1_leftRows.map Grid.ofRows
private theorem box29715_8_gram1_left_eq : splitChild? row29715Orientation.signs box29715_8_gram1_run0 0 0 1 2 (81098863809791) false = box29715_8_gram1_left := by decide +kernel

private def box29715_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram1_run0 0 0 1 2 (81098863809791) true).map Grid.toRows)
private def box29715_8_gram1_right : Option (Grid 12) := box29715_8_gram1_rightRows.map Grid.ofRows
private theorem box29715_8_gram1_right_eq : splitChild? row29715Orientation.signs box29715_8_gram1_run0 0 0 1 2 (81098863809791) true = box29715_8_gram1_right := by decide +kernel

private def box29715_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram1_left.bind (run row29715Orientation.signs 1 0x5241))).map Grid.toRows)
private def box29715_8_gram2_run0 : Option (Grid 12) := box29715_8_gram2_run0Rows.map Grid.ofRows
private theorem box29715_8_gram2_run0_eq : (box29715_8_gram1_left.bind (run row29715Orientation.signs 1 0x5241)) = box29715_8_gram2_run0 := by decide +kernel

private theorem box29715_8_gram2_run : box29715_8_gram1_left.bind (run row29715Orientation.signs 1 0x5241) = box29715_8_gram2_run0 :=
  box29715_8_gram2_run0_eq

private def box29715_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram2_run0 0 0 2 4 (-140247714355557) false).map Grid.toRows)
private def box29715_8_gram2_left : Option (Grid 12) := box29715_8_gram2_leftRows.map Grid.ofRows
private theorem box29715_8_gram2_left_eq : splitChild? row29715Orientation.signs box29715_8_gram2_run0 0 0 2 4 (-140247714355557) false = box29715_8_gram2_left := by decide +kernel

private def box29715_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram2_run0 0 0 2 4 (-140247714355557) true).map Grid.toRows)
private def box29715_8_gram2_right : Option (Grid 12) := box29715_8_gram2_rightRows.map Grid.ofRows
private theorem box29715_8_gram2_right_eq : splitChild? row29715Orientation.signs box29715_8_gram2_run0 0 0 2 4 (-140247714355557) true = box29715_8_gram2_right := by decide +kernel

private def box29715_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram2_left.bind (run row29715Orientation.signs 2 0x61426042))).map Grid.toRows)
private def box29715_8_gram3_run0 : Option (Grid 12) := box29715_8_gram3_run0Rows.map Grid.ofRows
private theorem box29715_8_gram3_run0_eq : (box29715_8_gram2_left.bind (run row29715Orientation.signs 2 0x61426042)) = box29715_8_gram3_run0 := by decide +kernel

private theorem box29715_8_gram3_run : box29715_8_gram2_left.bind (run row29715Orientation.signs 2 0x61426042) = box29715_8_gram3_run0 :=
  box29715_8_gram3_run0_eq

private def box29715_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram3_run0 0 0 1 2 (52208135335852) false).map Grid.toRows)
private def box29715_8_gram3_left : Option (Grid 12) := box29715_8_gram3_leftRows.map Grid.ofRows
private theorem box29715_8_gram3_left_eq : splitChild? row29715Orientation.signs box29715_8_gram3_run0 0 0 1 2 (52208135335852) false = box29715_8_gram3_left := by decide +kernel

private def box29715_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram3_run0 0 0 1 2 (52208135335852) true).map Grid.toRows)
private def box29715_8_gram3_right : Option (Grid 12) := box29715_8_gram3_rightRows.map Grid.ofRows
private theorem box29715_8_gram3_right_eq : splitChild? row29715Orientation.signs box29715_8_gram3_run0 0 0 1 2 (52208135335852) true = box29715_8_gram3_right := by decide +kernel

private def box29715_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram3_left.bind (run row29715Orientation.signs 6 0x815485218572874242515241))).map Grid.toRows)
private def box29715_8_gram4_run0 : Option (Grid 12) := box29715_8_gram4_run0Rows.map Grid.ofRows
private theorem box29715_8_gram4_run0_eq : (box29715_8_gram3_left.bind (run row29715Orientation.signs 6 0x815485218572874242515241)) = box29715_8_gram4_run0 := by decide +kernel

private theorem box29715_8_gram4_run : box29715_8_gram3_left.bind (run row29715Orientation.signs 6 0x815485218572874242515241) = box29715_8_gram4_run0 :=
  box29715_8_gram4_run0_eq

private def box29715_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram4_run0 0 0 1 2 (37762771098883) false).map Grid.toRows)
private def box29715_8_gram4_left : Option (Grid 12) := box29715_8_gram4_leftRows.map Grid.ofRows
private theorem box29715_8_gram4_left_eq : splitChild? row29715Orientation.signs box29715_8_gram4_run0 0 0 1 2 (37762771098883) false = box29715_8_gram4_left := by decide +kernel

private def box29715_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram4_run0 0 0 1 2 (37762771098883) true).map Grid.toRows)
private def box29715_8_gram4_right : Option (Grid 12) := box29715_8_gram4_rightRows.map Grid.ofRows
private theorem box29715_8_gram4_right_eq : splitChild? row29715Orientation.signs box29715_8_gram4_run0 0 0 1 2 (37762771098883) true = box29715_8_gram4_right := by decide +kernel

private def box29715_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram4_left.bind (run row29715Orientation.signs 32 0xb3878396b87583757584b7a38673857387537382b891b7813281532183ba73ba83b9b3a852b68154a8729132b891b291b7819281b8218521b321a8b983b9b3658154a253a952913292b1b891b2919281b8219521852153216310a275b265b16576848154718285727152874242515241852161203210))).map Grid.toRows)
private def box29715_8_gram5_run0 : Option (Grid 12) := box29715_8_gram5_run0Rows.map Grid.ofRows
private theorem box29715_8_gram5_run0_eq : (box29715_8_gram4_left.bind (run row29715Orientation.signs 32 0xb3878396b87583757584b7a38673857387537382b891b7813281532183ba73ba83b9b3a852b68154a8729132b891b291b7819281b8218521b321a8b983b9b3658154a253a952913292b1b891b2919281b8219521852153216310a275b265b16576848154718285727152874242515241852161203210)) = box29715_8_gram5_run0 := by decide +kernel

private def box29715_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram5_run0.bind (run row29715Orientation.signs 27 0xb3878396b87583757584b7a38673857387537382b891b7813281532183ba73ba83b9b3a852b68154a8729132b891b291b7819281b821))).map Grid.toRows)
private def box29715_8_gram5_run32 : Option (Grid 12) := box29715_8_gram5_run32Rows.map Grid.ofRows
private theorem box29715_8_gram5_run32_eq : (box29715_8_gram5_run0.bind (run row29715Orientation.signs 27 0xb3878396b87583757584b7a38673857387537382b891b7813281532183ba73ba83b9b3a852b68154a8729132b891b291b7819281b821)) = box29715_8_gram5_run32 := by decide +kernel

private theorem box29715_8_gram5_run : box29715_8_gram4_left.bind (run row29715Orientation.signs 59 0xb3878396b87583757584b7a38673857387537382b891b7813281532183ba73ba83b9b3a852b68154a8729132b891b291b7819281b8218521b321a8b983b9b3658154a253a952913292b1b891b2919281b8219521852153216310a275b265b16576848154718285727152874242515241852161203210) = box29715_8_gram5_run32 :=
  run_from_eq row29715Orientation.signs 32 27 0xb3878396b87583757584b7a38673857387537382b891b7813281532183ba73ba83b9b3a852b68154a8729132b891b291b7819281b8218521b321a8b983b9b3658154a253a952913292b1b891b2919281b8219521852153216310a275b265b16576848154718285727152874242515241852161203210 box29715_8_gram5_run0_eq (box29715_8_gram5_run32_eq)

def box29715_8_gram5 : Tree 12 := .close 59 0xb3878396b87583757584b7a38673857387537382b891b7813281532183ba73ba83b9b3a852b68154a8729132b891b291b7819281b8218521b321a8b983b9b3658154a253a952913292b1b891b2919281b8219521852153216310a275b265b16576848154718285727152874242515241852161203210
private theorem box29715_8_gram5_checked : box29715_8_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box29715_8_gram5_run (by decide +kernel)

private def box29715_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram4_right.bind (run row29715Orientation.signs 8 0x705475a3735240515241532150213210))).map Grid.toRows)
private def box29715_8_gram6_run0 : Option (Grid 12) := box29715_8_gram6_run0Rows.map Grid.ofRows
private theorem box29715_8_gram6_run0_eq : (box29715_8_gram4_right.bind (run row29715Orientation.signs 8 0x705475a3735240515241532150213210)) = box29715_8_gram6_run0 := by decide +kernel

private theorem box29715_8_gram6_run : box29715_8_gram4_right.bind (run row29715Orientation.signs 8 0x705475a3735240515241532150213210) = box29715_8_gram6_run0 :=
  box29715_8_gram6_run0_eq

def box29715_8_gram6 : Tree 12 := .close 8 0x705475a3735240515241532150213210
private theorem box29715_8_gram6_checked : box29715_8_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box29715_8_gram6_run (by decide +kernel)

def box29715_8_gram4 : Tree 12 := .split 6 0x815485218572874242515241 1 2 (37762771098883) box29715_8_gram5 box29715_8_gram6
private theorem box29715_8_gram4_checked : box29715_8_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box29715_8_gram4_run box29715_8_gram4_left_eq box29715_8_gram4_right_eq box29715_8_gram5_checked box29715_8_gram6_checked

private def box29715_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram3_right.bind (run row29715Orientation.signs 1 0x5142))).map Grid.toRows)
private def box29715_8_gram7_run0 : Option (Grid 12) := box29715_8_gram7_run0Rows.map Grid.ofRows
private theorem box29715_8_gram7_run0_eq : (box29715_8_gram3_right.bind (run row29715Orientation.signs 1 0x5142)) = box29715_8_gram7_run0 := by decide +kernel

private theorem box29715_8_gram7_run : box29715_8_gram3_right.bind (run row29715Orientation.signs 1 0x5142) = box29715_8_gram7_run0 :=
  box29715_8_gram7_run0_eq

def box29715_8_gram7 : Tree 12 := .close 1 0x5142
private theorem box29715_8_gram7_checked : box29715_8_gram7.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box29715_8_gram7_run (by decide +kernel)

def box29715_8_gram3 : Tree 12 := .split 2 0x61426042 1 2 (52208135335852) box29715_8_gram4 box29715_8_gram7
private theorem box29715_8_gram3_checked : box29715_8_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box29715_8_gram3_run box29715_8_gram3_left_eq box29715_8_gram3_right_eq box29715_8_gram4_checked box29715_8_gram7_checked

private def box29715_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram2_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_8_gram8_run0 : Option (Grid 12) := box29715_8_gram8_run0Rows.map Grid.ofRows
private theorem box29715_8_gram8_run0_eq : (box29715_8_gram2_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_8_gram8_run0 := by decide +kernel

private theorem box29715_8_gram8_run : box29715_8_gram2_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_8_gram8_run0 :=
  box29715_8_gram8_run0_eq

private def box29715_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram8_run0 0 0 1 2 (52208135335852) false).map Grid.toRows)
private def box29715_8_gram8_left : Option (Grid 12) := box29715_8_gram8_leftRows.map Grid.ofRows
private theorem box29715_8_gram8_left_eq : splitChild? row29715Orientation.signs box29715_8_gram8_run0 0 0 1 2 (52208135335852) false = box29715_8_gram8_left := by decide +kernel

private def box29715_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram8_run0 0 0 1 2 (52208135335852) true).map Grid.toRows)
private def box29715_8_gram8_right : Option (Grid 12) := box29715_8_gram8_rightRows.map Grid.ofRows
private theorem box29715_8_gram8_right_eq : splitChild? row29715Orientation.signs box29715_8_gram8_run0 0 0 1 2 (52208135335852) true = box29715_8_gram8_right := by decide +kernel

private theorem box29715_8_gram9_run : box29715_8_gram8_left.bind (run row29715Orientation.signs 0 0x0) = box29715_8_gram8_left :=
  run_from_zero row29715Orientation.signs 0 box29715_8_gram8_left

private def box29715_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram8_left 0 0 2 4 (-124563385125439) false).map Grid.toRows)
private def box29715_8_gram9_left : Option (Grid 12) := box29715_8_gram9_leftRows.map Grid.ofRows
private theorem box29715_8_gram9_left_eq : splitChild? row29715Orientation.signs box29715_8_gram8_left 0 0 2 4 (-124563385125439) false = box29715_8_gram9_left := by decide +kernel

private def box29715_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram8_left 0 0 2 4 (-124563385125439) true).map Grid.toRows)
private def box29715_8_gram9_right : Option (Grid 12) := box29715_8_gram9_rightRows.map Grid.ofRows
private theorem box29715_8_gram9_right_eq : splitChild? row29715Orientation.signs box29715_8_gram8_left 0 0 2 4 (-124563385125439) true = box29715_8_gram9_right := by decide +kernel

private def box29715_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram9_left.bind (run row29715Orientation.signs 5 0x71828742614260425241))).map Grid.toRows)
private def box29715_8_gram10_run0 : Option (Grid 12) := box29715_8_gram10_run0Rows.map Grid.ofRows
private theorem box29715_8_gram10_run0_eq : (box29715_8_gram9_left.bind (run row29715Orientation.signs 5 0x71828742614260425241)) = box29715_8_gram10_run0 := by decide +kernel

private theorem box29715_8_gram10_run : box29715_8_gram9_left.bind (run row29715Orientation.signs 5 0x71828742614260425241) = box29715_8_gram10_run0 :=
  box29715_8_gram10_run0_eq

private def box29715_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram10_run0 0 0 1 2 (37762771098883) false).map Grid.toRows)
private def box29715_8_gram10_left : Option (Grid 12) := box29715_8_gram10_leftRows.map Grid.ofRows
private theorem box29715_8_gram10_left_eq : splitChild? row29715Orientation.signs box29715_8_gram10_run0 0 0 1 2 (37762771098883) false = box29715_8_gram10_left := by decide +kernel

private def box29715_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram10_run0 0 0 1 2 (37762771098883) true).map Grid.toRows)
private def box29715_8_gram10_right : Option (Grid 12) := box29715_8_gram10_rightRows.map Grid.ofRows
private theorem box29715_8_gram10_right_eq : splitChild? row29715Orientation.signs box29715_8_gram10_run0 0 0 1 2 (37762771098883) true = box29715_8_gram10_right := by decide +kernel

private def box29715_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram10_left.bind (run row29715Orientation.signs 32 0x7254756376b263927352754292b1b291928142515321b7a0631073ba52b63296b365b265b16581746392619271827082b062913280b1b891b291b7819281b26153216021639852b6b165817461927182b0629132b891b29192818321b021b2658174714252416321632061203210))).map Grid.toRows)
private def box29715_8_gram11_run0 : Option (Grid 12) := box29715_8_gram11_run0Rows.map Grid.ofRows
private theorem box29715_8_gram11_run0_eq : (box29715_8_gram10_left.bind (run row29715Orientation.signs 32 0x7254756376b263927352754292b1b291928142515321b7a0631073ba52b63296b365b265b16581746392619271827082b062913280b1b891b291b7819281b26153216021639852b6b165817461927182b0629132b891b29192818321b021b2658174714252416321632061203210)) = box29715_8_gram11_run0 := by decide +kernel

private def box29715_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram11_run0.bind (run row29715Orientation.signs 23 0x7254756376b263927352754292b1b291928142515321b7a0631073ba52b63296b365b265b1658174639261927182))).map Grid.toRows)
private def box29715_8_gram11_run32 : Option (Grid 12) := box29715_8_gram11_run32Rows.map Grid.ofRows
private theorem box29715_8_gram11_run32_eq : (box29715_8_gram11_run0.bind (run row29715Orientation.signs 23 0x7254756376b263927352754292b1b291928142515321b7a0631073ba52b63296b365b265b1658174639261927182)) = box29715_8_gram11_run32 := by decide +kernel

private theorem box29715_8_gram11_run : box29715_8_gram10_left.bind (run row29715Orientation.signs 55 0x7254756376b263927352754292b1b291928142515321b7a0631073ba52b63296b365b265b16581746392619271827082b062913280b1b891b291b7819281b26153216021639852b6b165817461927182b0629132b891b29192818321b021b2658174714252416321632061203210) = box29715_8_gram11_run32 :=
  run_from_eq row29715Orientation.signs 32 23 0x7254756376b263927352754292b1b291928142515321b7a0631073ba52b63296b365b265b16581746392619271827082b062913280b1b891b291b7819281b26153216021639852b6b165817461927182b0629132b891b29192818321b021b2658174714252416321632061203210 box29715_8_gram11_run0_eq (box29715_8_gram11_run32_eq)

def box29715_8_gram11 : Tree 12 := .close 55 0x7254756376b263927352754292b1b291928142515321b7a0631073ba52b63296b365b265b16581746392619271827082b062913280b1b891b291b7819281b26153216021639852b6b165817461927182b0629132b891b29192818321b021b2658174714252416321632061203210
private theorem box29715_8_gram11_checked : box29715_8_gram11.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box29715_8_gram11_run (by decide +kernel)

private def box29715_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram10_right.bind (run row29715Orientation.signs 7 0x715475a373827182832153213210))).map Grid.toRows)
private def box29715_8_gram12_run0 : Option (Grid 12) := box29715_8_gram12_run0Rows.map Grid.ofRows
private theorem box29715_8_gram12_run0_eq : (box29715_8_gram10_right.bind (run row29715Orientation.signs 7 0x715475a373827182832153213210)) = box29715_8_gram12_run0 := by decide +kernel

private theorem box29715_8_gram12_run : box29715_8_gram10_right.bind (run row29715Orientation.signs 7 0x715475a373827182832153213210) = box29715_8_gram12_run0 :=
  box29715_8_gram12_run0_eq

def box29715_8_gram12 : Tree 12 := .close 7 0x715475a373827182832153213210
private theorem box29715_8_gram12_checked : box29715_8_gram12.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box29715_8_gram12_run (by decide +kernel)

def box29715_8_gram10 : Tree 12 := .split 5 0x71828742614260425241 1 2 (37762771098883) box29715_8_gram11 box29715_8_gram12
private theorem box29715_8_gram10_checked : box29715_8_gram10.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box29715_8_gram10_run box29715_8_gram10_left_eq box29715_8_gram10_right_eq box29715_8_gram11_checked box29715_8_gram12_checked

private def box29715_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram9_right.bind (run row29715Orientation.signs 15 0x514252b6b265b291928152b681747182b2919281b2658174718287425241))).map Grid.toRows)
private def box29715_8_gram13_run0 : Option (Grid 12) := box29715_8_gram13_run0Rows.map Grid.ofRows
private theorem box29715_8_gram13_run0_eq : (box29715_8_gram9_right.bind (run row29715Orientation.signs 15 0x514252b6b265b291928152b681747182b2919281b2658174718287425241)) = box29715_8_gram13_run0 := by decide +kernel

private theorem box29715_8_gram13_run : box29715_8_gram9_right.bind (run row29715Orientation.signs 15 0x514252b6b265b291928152b681747182b2919281b2658174718287425241) = box29715_8_gram13_run0 :=
  box29715_8_gram13_run0_eq

def box29715_8_gram13 : Tree 12 := .close 15 0x514252b6b265b291928152b681747182b2919281b2658174718287425241
private theorem box29715_8_gram13_checked : box29715_8_gram13.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box29715_8_gram13_run (by decide +kernel)

def box29715_8_gram9 : Tree 12 := .split 0 0x0 2 4 (-124563385125439) box29715_8_gram10 box29715_8_gram13
private theorem box29715_8_gram9_checked : box29715_8_gram9.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box29715_8_gram9_run box29715_8_gram9_left_eq box29715_8_gram9_right_eq box29715_8_gram10_checked box29715_8_gram13_checked

private def box29715_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram8_right.bind (run row29715Orientation.signs 12 0x4372432173a543828372532173a573825241832153213210))).map Grid.toRows)
private def box29715_8_gram14_run0 : Option (Grid 12) := box29715_8_gram14_run0Rows.map Grid.ofRows
private theorem box29715_8_gram14_run0_eq : (box29715_8_gram8_right.bind (run row29715Orientation.signs 12 0x4372432173a543828372532173a573825241832153213210)) = box29715_8_gram14_run0 := by decide +kernel

private theorem box29715_8_gram14_run : box29715_8_gram8_right.bind (run row29715Orientation.signs 12 0x4372432173a543828372532173a573825241832153213210) = box29715_8_gram14_run0 :=
  box29715_8_gram14_run0_eq

def box29715_8_gram14 : Tree 12 := .close 12 0x4372432173a543828372532173a573825241832153213210
private theorem box29715_8_gram14_checked : box29715_8_gram14.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box29715_8_gram14_run (by decide +kernel)

def box29715_8_gram8 : Tree 12 := .split 1 0x8742 1 2 (52208135335852) box29715_8_gram9 box29715_8_gram14
private theorem box29715_8_gram8_checked : box29715_8_gram8.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box29715_8_gram8_run box29715_8_gram8_left_eq box29715_8_gram8_right_eq box29715_8_gram9_checked box29715_8_gram14_checked

def box29715_8_gram2 : Tree 12 := .split 1 0x5241 2 4 (-140247714355557) box29715_8_gram3 box29715_8_gram8
private theorem box29715_8_gram2_checked : box29715_8_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box29715_8_gram2_run box29715_8_gram2_left_eq box29715_8_gram2_right_eq box29715_8_gram3_checked box29715_8_gram8_checked

private def box29715_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram1_right.bind (run row29715Orientation.signs 16 0x312032a773a5a2757584a2537382874285324251534152418321432121303210))).map Grid.toRows)
private def box29715_8_gram15_run0 : Option (Grid 12) := box29715_8_gram15_run0Rows.map Grid.ofRows
private theorem box29715_8_gram15_run0_eq : (box29715_8_gram1_right.bind (run row29715Orientation.signs 16 0x312032a773a5a2757584a2537382874285324251534152418321432121303210)) = box29715_8_gram15_run0 := by decide +kernel

private theorem box29715_8_gram15_run : box29715_8_gram1_right.bind (run row29715Orientation.signs 16 0x312032a773a5a2757584a2537382874285324251534152418321432121303210) = box29715_8_gram15_run0 :=
  box29715_8_gram15_run0_eq

def box29715_8_gram15 : Tree 12 := .close 16 0x312032a773a5a2757584a2537382874285324251534152418321432121303210
private theorem box29715_8_gram15_checked : box29715_8_gram15.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_8_gram15_run (by decide +kernel)

def box29715_8_gram1 : Tree 12 := .split 1 0x2140 1 2 (81098863809791) box29715_8_gram2 box29715_8_gram15
private theorem box29715_8_gram1_checked : box29715_8_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_8_gram1_run box29715_8_gram1_left_eq box29715_8_gram1_right_eq box29715_8_gram2_checked box29715_8_gram15_checked

private def box29715_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram0_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_8_gram16_run0 : Option (Grid 12) := box29715_8_gram16_run0Rows.map Grid.ofRows
private theorem box29715_8_gram16_run0_eq : (box29715_8_gram0_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_8_gram16_run0 := by decide +kernel

private theorem box29715_8_gram16_run : box29715_8_gram0_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_8_gram16_run0 :=
  box29715_8_gram16_run0_eq

private def box29715_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram16_run0 0 0 1 2 (88332935587362) false).map Grid.toRows)
private def box29715_8_gram16_left : Option (Grid 12) := box29715_8_gram16_leftRows.map Grid.ofRows
private theorem box29715_8_gram16_left_eq : splitChild? row29715Orientation.signs box29715_8_gram16_run0 0 0 1 2 (88332935587362) false = box29715_8_gram16_left := by decide +kernel

private def box29715_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram16_run0 0 0 1 2 (88332935587362) true).map Grid.toRows)
private def box29715_8_gram16_right : Option (Grid 12) := box29715_8_gram16_rightRows.map Grid.ofRows
private theorem box29715_8_gram16_right_eq : splitChild? row29715Orientation.signs box29715_8_gram16_run0 0 0 1 2 (88332935587362) true = box29715_8_gram16_right := by decide +kernel

private theorem box29715_8_gram17_run : box29715_8_gram16_left.bind (run row29715Orientation.signs 0 0x0) = box29715_8_gram16_left :=
  run_from_zero row29715Orientation.signs 0 box29715_8_gram16_left

private def box29715_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram16_left 0 0 2 4 (-66098231378618) false).map Grid.toRows)
private def box29715_8_gram17_left : Option (Grid 12) := box29715_8_gram17_leftRows.map Grid.ofRows
private theorem box29715_8_gram17_left_eq : splitChild? row29715Orientation.signs box29715_8_gram16_left 0 0 2 4 (-66098231378618) false = box29715_8_gram17_left := by decide +kernel

private def box29715_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram16_left 0 0 2 4 (-66098231378618) true).map Grid.toRows)
private def box29715_8_gram17_right : Option (Grid 12) := box29715_8_gram17_rightRows.map Grid.ofRows
private theorem box29715_8_gram17_right_eq : splitChild? row29715Orientation.signs box29715_8_gram16_left 0 0 2 4 (-66098231378618) true = box29715_8_gram17_right := by decide +kernel

private theorem box29715_8_gram18_run : box29715_8_gram17_left.bind (run row29715Orientation.signs 0 0x0) = box29715_8_gram17_left :=
  run_from_zero row29715Orientation.signs 0 box29715_8_gram17_left

private def box29715_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram17_left 0 0 1 2 (55825171224638) false).map Grid.toRows)
private def box29715_8_gram18_left : Option (Grid 12) := box29715_8_gram18_leftRows.map Grid.ofRows
private theorem box29715_8_gram18_left_eq : splitChild? row29715Orientation.signs box29715_8_gram17_left 0 0 1 2 (55825171224638) false = box29715_8_gram18_left := by decide +kernel

private def box29715_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram17_left 0 0 1 2 (55825171224638) true).map Grid.toRows)
private def box29715_8_gram18_right : Option (Grid 12) := box29715_8_gram18_rightRows.map Grid.ofRows
private theorem box29715_8_gram18_right_eq : splitChild? row29715Orientation.signs box29715_8_gram17_left 0 0 1 2 (55825171224638) true = box29715_8_gram18_right := by decide +kernel

private def box29715_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram18_left.bind (run row29715Orientation.signs 12 0x52b6b26552b6b26552b6b26552b6b26552b6b26571825241))).map Grid.toRows)
private def box29715_8_gram19_run0 : Option (Grid 12) := box29715_8_gram19_run0Rows.map Grid.ofRows
private theorem box29715_8_gram19_run0_eq : (box29715_8_gram18_left.bind (run row29715Orientation.signs 12 0x52b6b26552b6b26552b6b26552b6b26552b6b26571825241)) = box29715_8_gram19_run0 := by decide +kernel

private theorem box29715_8_gram19_run : box29715_8_gram18_left.bind (run row29715Orientation.signs 12 0x52b6b26552b6b26552b6b26552b6b26552b6b26571825241) = box29715_8_gram19_run0 :=
  box29715_8_gram19_run0_eq

private def box29715_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram19_run0 0 0 2 4 (-87488643636970) false).map Grid.toRows)
private def box29715_8_gram19_left : Option (Grid 12) := box29715_8_gram19_leftRows.map Grid.ofRows
private theorem box29715_8_gram19_left_eq : splitChild? row29715Orientation.signs box29715_8_gram19_run0 0 0 2 4 (-87488643636970) false = box29715_8_gram19_left := by decide +kernel

private def box29715_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram19_run0 0 0 2 4 (-87488643636970) true).map Grid.toRows)
private def box29715_8_gram19_right : Option (Grid 12) := box29715_8_gram19_rightRows.map Grid.ofRows
private theorem box29715_8_gram19_right_eq : splitChild? row29715Orientation.signs box29715_8_gram19_run0 0 0 2 4 (-87488643636970) true = box29715_8_gram19_right := by decide +kernel

private def box29715_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram19_left.bind (run row29715Orientation.signs 15 0x542121b952b6b265b152928152b681747182b291928181748742714292b1))).map Grid.toRows)
private def box29715_8_gram20_run0 : Option (Grid 12) := box29715_8_gram20_run0Rows.map Grid.ofRows
private theorem box29715_8_gram20_run0_eq : (box29715_8_gram19_left.bind (run row29715Orientation.signs 15 0x542121b952b6b265b152928152b681747182b291928181748742714292b1)) = box29715_8_gram20_run0 := by decide +kernel

private theorem box29715_8_gram20_run : box29715_8_gram19_left.bind (run row29715Orientation.signs 15 0x542121b952b6b265b152928152b681747182b291928181748742714292b1) = box29715_8_gram20_run0 :=
  box29715_8_gram20_run0_eq

def box29715_8_gram20 : Tree 12 := .close 15 0x542121b952b6b265b152928152b681747182b291928181748742714292b1
private theorem box29715_8_gram20_checked : box29715_8_gram20.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box29715_8_gram20_run (by decide +kernel)

private def box29715_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram19_right.bind (run row29715Orientation.signs 31 0x9261924121b921b8b19861989486918664b5b265817471b28672b472b15276426142b8919281b821b42152b664b5b265768481746152874271425241b421))).map Grid.toRows)
private def box29715_8_gram21_run0 : Option (Grid 12) := box29715_8_gram21_run0Rows.map Grid.ofRows
private theorem box29715_8_gram21_run0_eq : (box29715_8_gram19_right.bind (run row29715Orientation.signs 31 0x9261924121b921b8b19861989486918664b5b265817471b28672b472b15276426142b8919281b821b42152b664b5b265768481746152874271425241b421)) = box29715_8_gram21_run0 := by decide +kernel

private theorem box29715_8_gram21_run : box29715_8_gram19_right.bind (run row29715Orientation.signs 31 0x9261924121b921b8b19861989486918664b5b265817471b28672b472b15276426142b8919281b821b42152b664b5b265768481746152874271425241b421) = box29715_8_gram21_run0 :=
  box29715_8_gram21_run0_eq

def box29715_8_gram21 : Tree 12 := .close 31 0x9261924121b921b8b19861989486918664b5b265817471b28672b472b15276426142b8919281b821b42152b664b5b265768481746152874271425241b421
private theorem box29715_8_gram21_checked : box29715_8_gram21.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box29715_8_gram21_run (by decide +kernel)

def box29715_8_gram19 : Tree 12 := .split 12 0x52b6b26552b6b26552b6b26552b6b26552b6b26571825241 2 4 (-87488643636970) box29715_8_gram20 box29715_8_gram21
private theorem box29715_8_gram19_checked : box29715_8_gram19.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box29715_8_gram19_run box29715_8_gram19_left_eq box29715_8_gram19_right_eq box29715_8_gram20_checked box29715_8_gram21_checked

private def box29715_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram18_right.bind (run row29715Orientation.signs 4 0x8032832163203210))).map Grid.toRows)
private def box29715_8_gram22_run0 : Option (Grid 12) := box29715_8_gram22_run0Rows.map Grid.ofRows
private theorem box29715_8_gram22_run0_eq : (box29715_8_gram18_right.bind (run row29715Orientation.signs 4 0x8032832163203210)) = box29715_8_gram22_run0 := by decide +kernel

private theorem box29715_8_gram22_run : box29715_8_gram18_right.bind (run row29715Orientation.signs 4 0x8032832163203210) = box29715_8_gram22_run0 :=
  box29715_8_gram22_run0_eq

private def box29715_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram22_run0 0 0 2 4 (-87488643636970) false).map Grid.toRows)
private def box29715_8_gram22_left : Option (Grid 12) := box29715_8_gram22_leftRows.map Grid.ofRows
private theorem box29715_8_gram22_left_eq : splitChild? row29715Orientation.signs box29715_8_gram22_run0 0 0 2 4 (-87488643636970) false = box29715_8_gram22_left := by decide +kernel

private def box29715_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_8_gram22_run0 0 0 2 4 (-87488643636970) true).map Grid.toRows)
private def box29715_8_gram22_right : Option (Grid 12) := box29715_8_gram22_rightRows.map Grid.ofRows
private theorem box29715_8_gram22_right_eq : splitChild? row29715Orientation.signs box29715_8_gram22_run0 0 0 2 4 (-87488643636970) true = box29715_8_gram22_right := by decide +kernel

private def box29715_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram22_left.bind (run row29715Orientation.signs 32 0x8653854343828672536287327632853253215210639852b6839673a543a5b26563a450a48374a453a04386726372437276427632405153215021a47063ba52b673a5b2657684a0437082a6426342804287324051b32153215021a470a64052b68396b265a274a453a2535243a043504370824372634280424051a47063ba52b673a5b2655243a043504343724031b32153215021a64052b673a5b2655243a04343725321432152734382837273a55321a4707382708287427642804260425241))).map Grid.toRows)
private def box29715_8_gram23_run0 : Option (Grid 12) := box29715_8_gram23_run0Rows.map Grid.ofRows
private theorem box29715_8_gram23_run0_eq : (box29715_8_gram22_left.bind (run row29715Orientation.signs 32 0x8653854343828672536287327632853253215210639852b6839673a543a5b26563a450a48374a453a04386726372437276427632405153215021a47063ba52b673a5b2657684a0437082a6426342804287324051b32153215021a470a64052b68396b265a274a453a2535243a043504370824372634280424051a47063ba52b673a5b2655243a043504343724031b32153215021a64052b673a5b2655243a04343725321432152734382837273a55321a4707382708287427642804260425241)) = box29715_8_gram23_run0 := by decide +kernel

private def box29715_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram23_run0.bind (run row29715Orientation.signs 32 0x8653854343828672536287327632853253215210639852b6839673a543a5b26563a450a48374a453a04386726372437276427632405153215021a47063ba52b673a5b2657684a0437082a6426342804287324051b32153215021a470a64052b68396b265a274a453a2535243a043504370824372634280424051a47063ba52b6))).map Grid.toRows)
private def box29715_8_gram23_run32 : Option (Grid 12) := box29715_8_gram23_run32Rows.map Grid.ofRows
private theorem box29715_8_gram23_run32_eq : (box29715_8_gram23_run0.bind (run row29715Orientation.signs 32 0x8653854343828672536287327632853253215210639852b6839673a543a5b26563a450a48374a453a04386726372437276427632405153215021a47063ba52b673a5b2657684a0437082a6426342804287324051b32153215021a470a64052b68396b265a274a453a2535243a043504370824372634280424051a47063ba52b6)) = box29715_8_gram23_run32 := by decide +kernel

private def box29715_8_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram23_run32.bind (run row29715Orientation.signs 32 0x8653854343828672536287327632853253215210639852b6839673a543a5b26563a450a48374a453a04386726372437276427632405153215021a47063ba52b6))).map Grid.toRows)
private def box29715_8_gram23_run64 : Option (Grid 12) := box29715_8_gram23_run64Rows.map Grid.ofRows
private theorem box29715_8_gram23_run64_eq : (box29715_8_gram23_run32.bind (run row29715Orientation.signs 32 0x8653854343828672536287327632853253215210639852b6839673a543a5b26563a450a48374a453a04386726372437276427632405153215021a47063ba52b6)) = box29715_8_gram23_run64 := by decide +kernel

private theorem box29715_8_gram23_run : box29715_8_gram22_left.bind (run row29715Orientation.signs 96 0x8653854343828672536287327632853253215210639852b6839673a543a5b26563a450a48374a453a04386726372437276427632405153215021a47063ba52b673a5b2657684a0437082a6426342804287324051b32153215021a470a64052b68396b265a274a453a2535243a043504370824372634280424051a47063ba52b673a5b2655243a043504343724031b32153215021a64052b673a5b2655243a04343725321432152734382837273a55321a4707382708287427642804260425241) = box29715_8_gram23_run64 :=
  run_from_eq row29715Orientation.signs 32 64 0x8653854343828672536287327632853253215210639852b6839673a543a5b26563a450a48374a453a04386726372437276427632405153215021a47063ba52b673a5b2657684a0437082a6426342804287324051b32153215021a470a64052b68396b265a274a453a2535243a043504370824372634280424051a47063ba52b673a5b2655243a043504343724031b32153215021a64052b673a5b2655243a04343725321432152734382837273a55321a4707382708287427642804260425241 box29715_8_gram23_run0_eq (run_from_eq row29715Orientation.signs 32 32 0x8653854343828672536287327632853253215210639852b6839673a543a5b26563a450a48374a453a04386726372437276427632405153215021a47063ba52b673a5b2657684a0437082a6426342804287324051b32153215021a470a64052b68396b265a274a453a2535243a043504370824372634280424051a47063ba52b6 box29715_8_gram23_run32_eq (box29715_8_gram23_run64_eq))

def box29715_8_gram23 : Tree 12 := .close 96 0x8653854343828672536287327632853253215210639852b6839673a543a5b26563a450a48374a453a04386726372437276427632405153215021a47063ba52b673a5b2657684a0437082a6426342804287324051b32153215021a470a64052b68396b265a274a453a2535243a043504370824372634280424051a47063ba52b673a5b2655243a043504343724031b32153215021a64052b673a5b2655243a04343725321432152734382837273a55321a4707382708287427642804260425241
private theorem box29715_8_gram23_checked : box29715_8_gram23.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box29715_8_gram23_run (by decide +kernel)

private def box29715_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram22_right.bind (run row29715Orientation.signs 32 0x9186618585748174715475a371b27382873285325321713052b683967382708286728042763263ba839673a5b265a672b321532163ba52b6b265a253a67286727642b321532152b6b2657684a2538742634252414321))).map Grid.toRows)
private def box29715_8_gram24_run0 : Option (Grid 12) := box29715_8_gram24_run0Rows.map Grid.ofRows
private theorem box29715_8_gram24_run0_eq : (box29715_8_gram22_right.bind (run row29715Orientation.signs 32 0x9186618585748174715475a371b27382873285325321713052b683967382708286728042763263ba839673a5b265a672b321532163ba52b6b265a253a67286727642b321532152b6b2657684a2538742634252414321)) = box29715_8_gram24_run0 := by decide +kernel

private def box29715_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram24_run0.bind (run row29715Orientation.signs 11 0x9186618585748174715475a371b27382873285325321))).map Grid.toRows)
private def box29715_8_gram24_run32 : Option (Grid 12) := box29715_8_gram24_run32Rows.map Grid.ofRows
private theorem box29715_8_gram24_run32_eq : (box29715_8_gram24_run0.bind (run row29715Orientation.signs 11 0x9186618585748174715475a371b27382873285325321)) = box29715_8_gram24_run32 := by decide +kernel

private theorem box29715_8_gram24_run : box29715_8_gram22_right.bind (run row29715Orientation.signs 43 0x9186618585748174715475a371b27382873285325321713052b683967382708286728042763263ba839673a5b265a672b321532163ba52b6b265a253a67286727642b321532152b6b2657684a2538742634252414321) = box29715_8_gram24_run32 :=
  run_from_eq row29715Orientation.signs 32 11 0x9186618585748174715475a371b27382873285325321713052b683967382708286728042763263ba839673a5b265a672b321532163ba52b6b265a253a67286727642b321532152b6b2657684a2538742634252414321 box29715_8_gram24_run0_eq (box29715_8_gram24_run32_eq)

def box29715_8_gram24 : Tree 12 := .close 43 0x9186618585748174715475a371b27382873285325321713052b683967382708286728042763263ba839673a5b265a672b321532163ba52b6b265a253a67286727642b321532152b6b2657684a2538742634252414321
private theorem box29715_8_gram24_checked : box29715_8_gram24.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box29715_8_gram24_run (by decide +kernel)

def box29715_8_gram22 : Tree 12 := .split 4 0x8032832163203210 2 4 (-87488643636970) box29715_8_gram23 box29715_8_gram24
private theorem box29715_8_gram22_checked : box29715_8_gram22.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box29715_8_gram22_run box29715_8_gram22_left_eq box29715_8_gram22_right_eq box29715_8_gram23_checked box29715_8_gram24_checked

def box29715_8_gram18 : Tree 12 := .split 0 0x0 1 2 (55825171224638) box29715_8_gram19 box29715_8_gram22
private theorem box29715_8_gram18_checked : box29715_8_gram18.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box29715_8_gram18_run box29715_8_gram18_left_eq box29715_8_gram18_right_eq box29715_8_gram19_checked box29715_8_gram22_checked

private def box29715_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram17_right.bind (run row29715Orientation.signs 3 0x874242878742))).map Grid.toRows)
private def box29715_8_gram25_run0 : Option (Grid 12) := box29715_8_gram25_run0Rows.map Grid.ofRows
private theorem box29715_8_gram25_run0_eq : (box29715_8_gram17_right.bind (run row29715Orientation.signs 3 0x874242878742)) = box29715_8_gram25_run0 := by decide +kernel

private theorem box29715_8_gram25_run : box29715_8_gram17_right.bind (run row29715Orientation.signs 3 0x874242878742) = box29715_8_gram25_run0 :=
  box29715_8_gram25_run0_eq

def box29715_8_gram25 : Tree 12 := .close 3 0x874242878742
private theorem box29715_8_gram25_checked : box29715_8_gram25.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box29715_8_gram25_run (by decide +kernel)

def box29715_8_gram17 : Tree 12 := .split 0 0x0 2 4 (-66098231378618) box29715_8_gram18 box29715_8_gram25
private theorem box29715_8_gram17_checked : box29715_8_gram17.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box29715_8_gram17_run box29715_8_gram17_left_eq box29715_8_gram17_right_eq box29715_8_gram18_checked box29715_8_gram25_checked

private def box29715_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_8_gram16_right.bind (run row29715Orientation.signs 21 0x715475a373827132832153212130321052b673a5b2937382832153212130321052b6b293928121303210))).map Grid.toRows)
private def box29715_8_gram26_run0 : Option (Grid 12) := box29715_8_gram26_run0Rows.map Grid.ofRows
private theorem box29715_8_gram26_run0_eq : (box29715_8_gram16_right.bind (run row29715Orientation.signs 21 0x715475a373827132832153212130321052b673a5b2937382832153212130321052b6b293928121303210)) = box29715_8_gram26_run0 := by decide +kernel

private theorem box29715_8_gram26_run : box29715_8_gram16_right.bind (run row29715Orientation.signs 21 0x715475a373827132832153212130321052b673a5b2937382832153212130321052b6b293928121303210) = box29715_8_gram26_run0 :=
  box29715_8_gram26_run0_eq

def box29715_8_gram26 : Tree 12 := .close 21 0x715475a373827132832153212130321052b673a5b2937382832153212130321052b6b293928121303210
private theorem box29715_8_gram26_checked : box29715_8_gram26.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box29715_8_gram26_run (by decide +kernel)

def box29715_8_gram16 : Tree 12 := .split 1 0x8742 1 2 (88332935587362) box29715_8_gram17 box29715_8_gram26
private theorem box29715_8_gram16_checked : box29715_8_gram16.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_8_gram16_run box29715_8_gram16_left_eq box29715_8_gram16_right_eq box29715_8_gram17_checked box29715_8_gram26_checked

def box29715_8_gram0 : Tree 12 := .split 5 0x213043919486b4a5a470 2 4 (-108879055895321) box29715_8_gram1 box29715_8_gram16
private theorem box29715_8_gram0_checked : box29715_8_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_8_start = true :=
  Tree.checkToFrom_split_eq box29715_8_gram0_run box29715_8_gram0_left_eq box29715_8_gram0_right_eq box29715_8_gram1_checked box29715_8_gram16_checked

def box29715_8 : CoherenceTree 12 := .box box29715_8_gram0

theorem box29715_8_checked : box29715_8.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box29715_8_gram0)
    box29715_8_start_eq box29715_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
