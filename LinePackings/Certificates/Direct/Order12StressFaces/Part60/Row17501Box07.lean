module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17501 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17501_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17501Pattern row17501Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box17501_7_start : Option (Grid 12) := box17501_7_startRows.map Grid.ofRows
private theorem box17501_7_start_eq : (some (angleStart row17501Pattern row17501Cuts (206373934487043, 206743370393976))) = box17501_7_start := by decide +kernel

private def box17501_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_start.bind (run row17501Orientation.signs 4 0x4031709597a54265))).map Grid.toRows)
private def box17501_7_gram0_run0 : Option (Grid 12) := box17501_7_gram0_run0Rows.map Grid.ofRows
private theorem box17501_7_gram0_run0_eq : (box17501_7_start.bind (run row17501Orientation.signs 4 0x4031709597a54265)) = box17501_7_gram0_run0 := by decide +kernel

private theorem box17501_7_gram0_run : box17501_7_start.bind (run row17501Orientation.signs 4 0x4031709597a54265) = box17501_7_gram0_run0 :=
  box17501_7_gram0_run0_eq

private def box17501_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram0_run0 0 0 3 6 (-113944985933378) false).map Grid.toRows)
private def box17501_7_gram0_left : Option (Grid 12) := box17501_7_gram0_leftRows.map Grid.ofRows
private theorem box17501_7_gram0_left_eq : splitChild? row17501Orientation.signs box17501_7_gram0_run0 0 0 3 6 (-113944985933378) false = box17501_7_gram0_left := by decide +kernel

private def box17501_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram0_run0 0 0 3 6 (-113944985933378) true).map Grid.toRows)
private def box17501_7_gram0_right : Option (Grid 12) := box17501_7_gram0_rightRows.map Grid.ofRows
private theorem box17501_7_gram0_right_eq : splitChild? row17501Orientation.signs box17501_7_gram0_run0 0 0 3 6 (-113944985933378) true = box17501_7_gram0_right := by decide +kernel

private def box17501_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram0_left.bind (run row17501Orientation.signs 1 0x3260))).map Grid.toRows)
private def box17501_7_gram1_run0 : Option (Grid 12) := box17501_7_gram1_run0Rows.map Grid.ofRows
private theorem box17501_7_gram1_run0_eq : (box17501_7_gram0_left.bind (run row17501Orientation.signs 1 0x3260)) = box17501_7_gram1_run0 := by decide +kernel

private theorem box17501_7_gram1_run : box17501_7_gram0_left.bind (run row17501Orientation.signs 1 0x3260) = box17501_7_gram1_run0 :=
  box17501_7_gram1_run0_eq

private def box17501_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram1_run0 0 0 2 3 (78040691734400) false).map Grid.toRows)
private def box17501_7_gram1_left : Option (Grid 12) := box17501_7_gram1_leftRows.map Grid.ofRows
private theorem box17501_7_gram1_left_eq : splitChild? row17501Orientation.signs box17501_7_gram1_run0 0 0 2 3 (78040691734400) false = box17501_7_gram1_left := by decide +kernel

private def box17501_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram1_run0 0 0 2 3 (78040691734400) true).map Grid.toRows)
private def box17501_7_gram1_right : Option (Grid 12) := box17501_7_gram1_rightRows.map Grid.ofRows
private theorem box17501_7_gram1_right_eq : splitChild? row17501Orientation.signs box17501_7_gram1_run0 0 0 2 3 (78040691734400) true = box17501_7_gram1_right := by decide +kernel

private theorem box17501_7_gram2_run : box17501_7_gram1_left.bind (run row17501Orientation.signs 0 0x0) = box17501_7_gram1_left :=
  run_from_zero row17501Orientation.signs 0 box17501_7_gram1_left

private def box17501_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram1_left 0 0 3 6 (-160344178163677) false).map Grid.toRows)
private def box17501_7_gram2_left : Option (Grid 12) := box17501_7_gram2_leftRows.map Grid.ofRows
private theorem box17501_7_gram2_left_eq : splitChild? row17501Orientation.signs box17501_7_gram1_left 0 0 3 6 (-160344178163677) false = box17501_7_gram2_left := by decide +kernel

private def box17501_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram1_left 0 0 3 6 (-160344178163677) true).map Grid.toRows)
private def box17501_7_gram2_right : Option (Grid 12) := box17501_7_gram2_rightRows.map Grid.ofRows
private theorem box17501_7_gram2_right_eq : splitChild? row17501Orientation.signs box17501_7_gram1_left 0 0 3 6 (-160344178163677) true = box17501_7_gram2_right := by decide +kernel

private theorem box17501_7_gram3_run : box17501_7_gram2_left.bind (run row17501Orientation.signs 0 0x0) = box17501_7_gram2_left :=
  run_from_zero row17501Orientation.signs 0 box17501_7_gram2_left

private def box17501_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram2_left 0 0 2 3 (47161013687959) false).map Grid.toRows)
private def box17501_7_gram3_left : Option (Grid 12) := box17501_7_gram3_leftRows.map Grid.ofRows
private theorem box17501_7_gram3_left_eq : splitChild? row17501Orientation.signs box17501_7_gram2_left 0 0 2 3 (47161013687959) false = box17501_7_gram3_left := by decide +kernel

private def box17501_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram2_left 0 0 2 3 (47161013687959) true).map Grid.toRows)
private def box17501_7_gram3_right : Option (Grid 12) := box17501_7_gram3_rightRows.map Grid.ofRows
private theorem box17501_7_gram3_right_eq : splitChild? row17501Orientation.signs box17501_7_gram2_left 0 0 2 3 (47161013687959) true = box17501_7_gram3_right := by decide +kernel

private def box17501_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram3_left.bind (run row17501Orientation.signs 5 0x53626132803221307320))).map Grid.toRows)
private def box17501_7_gram4_run0 : Option (Grid 12) := box17501_7_gram4_run0Rows.map Grid.ofRows
private theorem box17501_7_gram4_run0_eq : (box17501_7_gram3_left.bind (run row17501Orientation.signs 5 0x53626132803221307320)) = box17501_7_gram4_run0 := by decide +kernel

private theorem box17501_7_gram4_run : box17501_7_gram3_left.bind (run row17501Orientation.signs 5 0x53626132803221307320) = box17501_7_gram4_run0 :=
  box17501_7_gram4_run0_eq

private def box17501_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram4_run0 0 0 3 6 (-183543774278827) false).map Grid.toRows)
private def box17501_7_gram4_left : Option (Grid 12) := box17501_7_gram4_leftRows.map Grid.ofRows
private theorem box17501_7_gram4_left_eq : splitChild? row17501Orientation.signs box17501_7_gram4_run0 0 0 3 6 (-183543774278827) false = box17501_7_gram4_left := by decide +kernel

private def box17501_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram4_run0 0 0 3 6 (-183543774278827) true).map Grid.toRows)
private def box17501_7_gram4_right : Option (Grid 12) := box17501_7_gram4_rightRows.map Grid.ofRows
private theorem box17501_7_gram4_right_eq : splitChild? row17501Orientation.signs box17501_7_gram4_run0 0 0 3 6 (-183543774278827) true = box17501_7_gram4_right := by decide +kernel

private def box17501_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram4_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_7_gram5_run0 : Option (Grid 12) := box17501_7_gram5_run0Rows.map Grid.ofRows
private theorem box17501_7_gram5_run0_eq : (box17501_7_gram4_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_7_gram5_run0 := by decide +kernel

private theorem box17501_7_gram5_run : box17501_7_gram4_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_7_gram5_run0 :=
  box17501_7_gram5_run0_eq

def box17501_7_gram5 : Tree 12 := .close 1 0x6130
private theorem box17501_7_gram5_checked : box17501_7_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box17501_7_gram5_run (by decide +kernel)

private def box17501_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram4_right.bind (run row17501Orientation.signs 15 0x43b6538673954265853264b1b68153868532538661939180859680939863))).map Grid.toRows)
private def box17501_7_gram6_run0 : Option (Grid 12) := box17501_7_gram6_run0Rows.map Grid.ofRows
private theorem box17501_7_gram6_run0_eq : (box17501_7_gram4_right.bind (run row17501Orientation.signs 15 0x43b6538673954265853264b1b68153868532538661939180859680939863)) = box17501_7_gram6_run0 := by decide +kernel

private theorem box17501_7_gram6_run : box17501_7_gram4_right.bind (run row17501Orientation.signs 15 0x43b6538673954265853264b1b68153868532538661939180859680939863) = box17501_7_gram6_run0 :=
  box17501_7_gram6_run0_eq

private def box17501_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram6_run0 0 0 2 3 (34153807580369) false).map Grid.toRows)
private def box17501_7_gram6_left : Option (Grid 12) := box17501_7_gram6_leftRows.map Grid.ofRows
private theorem box17501_7_gram6_left_eq : splitChild? row17501Orientation.signs box17501_7_gram6_run0 0 0 2 3 (34153807580369) false = box17501_7_gram6_left := by decide +kernel

private def box17501_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram6_run0 0 0 2 3 (34153807580369) true).map Grid.toRows)
private def box17501_7_gram6_right : Option (Grid 12) := box17501_7_gram6_rightRows.map Grid.ofRows
private theorem box17501_7_gram6_right_eq : splitChild? row17501Orientation.signs box17501_7_gram6_run0 0 0 2 3 (34153807580369) true = box17501_7_gram6_right := by decide +kernel

private def box17501_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram6_left.bind (run row17501Orientation.signs 32 0x87b18721213032b821b8719882b7b2a7918797a5ba7474a3b283a24373827182b37287327532743287b1b2a7739597534253a24373827182ba4287b14321a253425387b2b28143217120b287a3954253536281327132703243212130))).map Grid.toRows)
private def box17501_7_gram7_run0 : Option (Grid 12) := box17501_7_gram7_run0Rows.map Grid.ofRows
private theorem box17501_7_gram7_run0_eq : (box17501_7_gram6_left.bind (run row17501Orientation.signs 32 0x87b18721213032b821b8719882b7b2a7918797a5ba7474a3b283a24373827182b37287327532743287b1b2a7739597534253a24373827182ba4287b14321a253425387b2b28143217120b287a3954253536281327132703243212130)) = box17501_7_gram7_run0 := by decide +kernel

private def box17501_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram7_run0.bind (run row17501Orientation.signs 14 0x87b18721213032b821b8719882b7b2a7918797a5ba7474a3b283a243))).map Grid.toRows)
private def box17501_7_gram7_run32 : Option (Grid 12) := box17501_7_gram7_run32Rows.map Grid.ofRows
private theorem box17501_7_gram7_run32_eq : (box17501_7_gram7_run0.bind (run row17501Orientation.signs 14 0x87b18721213032b821b8719882b7b2a7918797a5ba7474a3b283a243)) = box17501_7_gram7_run32 := by decide +kernel

private theorem box17501_7_gram7_run : box17501_7_gram6_left.bind (run row17501Orientation.signs 46 0x87b18721213032b821b8719882b7b2a7918797a5ba7474a3b283a24373827182b37287327532743287b1b2a7739597534253a24373827182ba4287b14321a253425387b2b28143217120b287a3954253536281327132703243212130) = box17501_7_gram7_run32 :=
  run_from_eq row17501Orientation.signs 32 14 0x87b18721213032b821b8719882b7b2a7918797a5ba7474a3b283a24373827182b37287327532743287b1b2a7739597534253a24373827182ba4287b14321a253425387b2b28143217120b287a3954253536281327132703243212130 box17501_7_gram7_run0_eq (box17501_7_gram7_run32_eq)

def box17501_7_gram7 : Tree 12 := .close 46 0x87b18721213032b821b8719882b7b2a7918797a5ba7474a3b283a24373827182b37287327532743287b1b2a7739597534253a24373827182ba4287b14321a253425387b2b28143217120b287a3954253536281327132703243212130
private theorem box17501_7_gram7_checked : box17501_7_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box17501_7_gram7_run (by decide +kernel)

private def box17501_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram6_right.bind (run row17501Orientation.signs 2 0x83628230))).map Grid.toRows)
private def box17501_7_gram8_run0 : Option (Grid 12) := box17501_7_gram8_run0Rows.map Grid.ofRows
private theorem box17501_7_gram8_run0_eq : (box17501_7_gram6_right.bind (run row17501Orientation.signs 2 0x83628230)) = box17501_7_gram8_run0 := by decide +kernel

private theorem box17501_7_gram8_run : box17501_7_gram6_right.bind (run row17501Orientation.signs 2 0x83628230) = box17501_7_gram8_run0 :=
  box17501_7_gram8_run0_eq

def box17501_7_gram8 : Tree 12 := .close 2 0x83628230
private theorem box17501_7_gram8_checked : box17501_7_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box17501_7_gram8_run (by decide +kernel)

def box17501_7_gram6 : Tree 12 := .split 15 0x43b6538673954265853264b1b68153868532538661939180859680939863 2 3 (34153807580369) box17501_7_gram7 box17501_7_gram8
private theorem box17501_7_gram6_checked : box17501_7_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box17501_7_gram6_run box17501_7_gram6_left_eq box17501_7_gram6_right_eq box17501_7_gram7_checked box17501_7_gram8_checked

def box17501_7_gram4 : Tree 12 := .split 5 0x53626132803221307320 3 6 (-183543774278827) box17501_7_gram5 box17501_7_gram6
private theorem box17501_7_gram4_checked : box17501_7_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box17501_7_gram4_run box17501_7_gram4_left_eq box17501_7_gram4_right_eq box17501_7_gram5_checked box17501_7_gram6_checked

private def box17501_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram3_right.bind (run row17501Orientation.signs 1 0x6032))).map Grid.toRows)
private def box17501_7_gram9_run0 : Option (Grid 12) := box17501_7_gram9_run0Rows.map Grid.ofRows
private theorem box17501_7_gram9_run0_eq : (box17501_7_gram3_right.bind (run row17501Orientation.signs 1 0x6032)) = box17501_7_gram9_run0 := by decide +kernel

private theorem box17501_7_gram9_run : box17501_7_gram3_right.bind (run row17501Orientation.signs 1 0x6032) = box17501_7_gram9_run0 :=
  box17501_7_gram9_run0_eq

def box17501_7_gram9 : Tree 12 := .close 1 0x6032
private theorem box17501_7_gram9_checked : box17501_7_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box17501_7_gram9_run (by decide +kernel)

def box17501_7_gram3 : Tree 12 := .split 0 0x0 2 3 (47161013687959) box17501_7_gram4 box17501_7_gram9
private theorem box17501_7_gram3_checked : box17501_7_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box17501_7_gram3_run box17501_7_gram3_left_eq box17501_7_gram3_right_eq box17501_7_gram4_checked box17501_7_gram9_checked

private theorem box17501_7_gram10_run : box17501_7_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_7_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_7_gram2_right

private def box17501_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram2_right 0 0 2 3 (49593646603590) false).map Grid.toRows)
private def box17501_7_gram10_left : Option (Grid 12) := box17501_7_gram10_leftRows.map Grid.ofRows
private theorem box17501_7_gram10_left_eq : splitChild? row17501Orientation.signs box17501_7_gram2_right 0 0 2 3 (49593646603590) false = box17501_7_gram10_left := by decide +kernel

private def box17501_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram2_right 0 0 2 3 (49593646603590) true).map Grid.toRows)
private def box17501_7_gram10_right : Option (Grid 12) := box17501_7_gram10_rightRows.map Grid.ofRows
private theorem box17501_7_gram10_right_eq : splitChild? row17501Orientation.signs box17501_7_gram2_right 0 0 2 3 (49593646603590) true = box17501_7_gram10_right := by decide +kernel

private def box17501_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram10_left.bind (run row17501Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17501_7_gram11_run0 : Option (Grid 12) := box17501_7_gram11_run0Rows.map Grid.ofRows
private theorem box17501_7_gram11_run0_eq : (box17501_7_gram10_left.bind (run row17501Orientation.signs 1 0x2130)) = box17501_7_gram11_run0 := by decide +kernel

private theorem box17501_7_gram11_run : box17501_7_gram10_left.bind (run row17501Orientation.signs 1 0x2130) = box17501_7_gram11_run0 :=
  box17501_7_gram11_run0_eq

private def box17501_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram11_run0 0 0 3 6 (-137144582048528) false).map Grid.toRows)
private def box17501_7_gram11_left : Option (Grid 12) := box17501_7_gram11_leftRows.map Grid.ofRows
private theorem box17501_7_gram11_left_eq : splitChild? row17501Orientation.signs box17501_7_gram11_run0 0 0 3 6 (-137144582048528) false = box17501_7_gram11_left := by decide +kernel

private def box17501_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram11_run0 0 0 3 6 (-137144582048528) true).map Grid.toRows)
private def box17501_7_gram11_right : Option (Grid 12) := box17501_7_gram11_rightRows.map Grid.ofRows
private theorem box17501_7_gram11_right_eq : splitChild? row17501Orientation.signs box17501_7_gram11_run0 0 0 3 6 (-137144582048528) true = box17501_7_gram11_right := by decide +kernel

private def box17501_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram11_left.bind (run row17501Orientation.signs 4 0x6193859692839863))).map Grid.toRows)
private def box17501_7_gram12_run0 : Option (Grid 12) := box17501_7_gram12_run0Rows.map Grid.ofRows
private theorem box17501_7_gram12_run0_eq : (box17501_7_gram11_left.bind (run row17501Orientation.signs 4 0x6193859692839863)) = box17501_7_gram12_run0 := by decide +kernel

private theorem box17501_7_gram12_run : box17501_7_gram11_left.bind (run row17501Orientation.signs 4 0x6193859692839863) = box17501_7_gram12_run0 :=
  box17501_7_gram12_run0_eq

private def box17501_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram12_run0 0 0 2 3 (35370124038185) false).map Grid.toRows)
private def box17501_7_gram12_left : Option (Grid 12) := box17501_7_gram12_leftRows.map Grid.ofRows
private theorem box17501_7_gram12_left_eq : splitChild? row17501Orientation.signs box17501_7_gram12_run0 0 0 2 3 (35370124038185) false = box17501_7_gram12_left := by decide +kernel

private def box17501_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram12_run0 0 0 2 3 (35370124038185) true).map Grid.toRows)
private def box17501_7_gram12_right : Option (Grid 12) := box17501_7_gram12_rightRows.map Grid.ofRows
private theorem box17501_7_gram12_right_eq : splitChild? row17501Orientation.signs box17501_7_gram12_run0 0 0 2 3 (35370124038185) true = box17501_7_gram12_right := by decide +kernel

private def box17501_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram12_left.bind (run row17501Orientation.signs 32 0x9173738287b17198918797a59783738271828732753287b17382718287b1718287b1718287b187b2b2a7ba42a24371204253713270324321a39573954253536243215386853242b14381b281842153865362813221307320))).map Grid.toRows)
private def box17501_7_gram13_run0 : Option (Grid 12) := box17501_7_gram13_run0Rows.map Grid.ofRows
private theorem box17501_7_gram13_run0_eq : (box17501_7_gram12_left.bind (run row17501Orientation.signs 32 0x9173738287b17198918797a59783738271828732753287b17382718287b1718287b1718287b187b2b2a7ba42a24371204253713270324321a39573954253536243215386853242b14381b281842153865362813221307320)) = box17501_7_gram13_run0 := by decide +kernel

private def box17501_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram13_run0.bind (run row17501Orientation.signs 12 0x9173738287b17198918797a59783738271828732753287b1))).map Grid.toRows)
private def box17501_7_gram13_run32 : Option (Grid 12) := box17501_7_gram13_run32Rows.map Grid.ofRows
private theorem box17501_7_gram13_run32_eq : (box17501_7_gram13_run0.bind (run row17501Orientation.signs 12 0x9173738287b17198918797a59783738271828732753287b1)) = box17501_7_gram13_run32 := by decide +kernel

private theorem box17501_7_gram13_run : box17501_7_gram12_left.bind (run row17501Orientation.signs 44 0x9173738287b17198918797a59783738271828732753287b17382718287b1718287b1718287b187b2b2a7ba42a24371204253713270324321a39573954253536243215386853242b14381b281842153865362813221307320) = box17501_7_gram13_run32 :=
  run_from_eq row17501Orientation.signs 32 12 0x9173738287b17198918797a59783738271828732753287b17382718287b1718287b1718287b187b2b2a7ba42a24371204253713270324321a39573954253536243215386853242b14381b281842153865362813221307320 box17501_7_gram13_run0_eq (box17501_7_gram13_run32_eq)

def box17501_7_gram13 : Tree 12 := .close 44 0x9173738287b17198918797a59783738271828732753287b17382718287b1718287b1718287b187b2b2a7ba42a24371204253713270324321a39573954253536243215386853242b14381b281842153865362813221307320
private theorem box17501_7_gram13_checked : box17501_7_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box17501_7_gram13_run (by decide +kernel)

private def box17501_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram12_right.bind (run row17501Orientation.signs 12 0x82b78792b281826192318193619392839163918261322130))).map Grid.toRows)
private def box17501_7_gram14_run0 : Option (Grid 12) := box17501_7_gram14_run0Rows.map Grid.ofRows
private theorem box17501_7_gram14_run0_eq : (box17501_7_gram12_right.bind (run row17501Orientation.signs 12 0x82b78792b281826192318193619392839163918261322130)) = box17501_7_gram14_run0 := by decide +kernel

private theorem box17501_7_gram14_run : box17501_7_gram12_right.bind (run row17501Orientation.signs 12 0x82b78792b281826192318193619392839163918261322130) = box17501_7_gram14_run0 :=
  box17501_7_gram14_run0_eq

def box17501_7_gram14 : Tree 12 := .close 12 0x82b78792b281826192318193619392839163918261322130
private theorem box17501_7_gram14_checked : box17501_7_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box17501_7_gram14_run (by decide +kernel)

def box17501_7_gram12 : Tree 12 := .split 4 0x6193859692839863 2 3 (35370124038185) box17501_7_gram13 box17501_7_gram14
private theorem box17501_7_gram12_checked : box17501_7_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box17501_7_gram12_run box17501_7_gram12_left_eq box17501_7_gram12_right_eq box17501_7_gram13_checked box17501_7_gram14_checked

private def box17501_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram11_right.bind (run row17501Orientation.signs 12 0xb28751626193918080328296538692638596809692839863))).map Grid.toRows)
private def box17501_7_gram15_run0 : Option (Grid 12) := box17501_7_gram15_run0Rows.map Grid.ofRows
private theorem box17501_7_gram15_run0_eq : (box17501_7_gram11_right.bind (run row17501Orientation.signs 12 0xb28751626193918080328296538692638596809692839863)) = box17501_7_gram15_run0 := by decide +kernel

private theorem box17501_7_gram15_run : box17501_7_gram11_right.bind (run row17501Orientation.signs 12 0xb28751626193918080328296538692638596809692839863) = box17501_7_gram15_run0 :=
  box17501_7_gram15_run0_eq

private def box17501_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram15_run0 0 0 2 3 (35370124038185) false).map Grid.toRows)
private def box17501_7_gram15_left : Option (Grid 12) := box17501_7_gram15_leftRows.map Grid.ofRows
private theorem box17501_7_gram15_left_eq : splitChild? row17501Orientation.signs box17501_7_gram15_run0 0 0 2 3 (35370124038185) false = box17501_7_gram15_left := by decide +kernel

private def box17501_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram15_run0 0 0 2 3 (35370124038185) true).map Grid.toRows)
private def box17501_7_gram15_right : Option (Grid 12) := box17501_7_gram15_rightRows.map Grid.ofRows
private theorem box17501_7_gram15_right_eq : splitChild? row17501Orientation.signs box17501_7_gram15_run0 0 0 2 3 (35370124038185) true = box17501_7_gram15_right := by decide +kernel

private def box17501_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram15_left.bind (run row17501Orientation.signs 32 0x975353a27382a352753287b1a2b78296ba95739571a4b98392837453b3827382a1827182b972a872b5327432813287b1b28143217120a2b7b287829673a5ba9587957095a893b9839283a253425387b2b38273827182b972b53285328132503242b14381b2818296a395926384b2536281322130))).map Grid.toRows)
private def box17501_7_gram16_run0 : Option (Grid 12) := box17501_7_gram16_run0Rows.map Grid.ofRows
private theorem box17501_7_gram16_run0_eq : (box17501_7_gram15_left.bind (run row17501Orientation.signs 32 0x975353a27382a352753287b1a2b78296ba95739571a4b98392837453b3827382a1827182b972a872b5327432813287b1b28143217120a2b7b287829673a5ba9587957095a893b9839283a253425387b2b38273827182b972b53285328132503242b14381b2818296a395926384b2536281322130)) = box17501_7_gram16_run0 := by decide +kernel

private def box17501_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram16_run0.bind (run row17501Orientation.signs 26 0x975353a27382a352753287b1a2b78296ba95739571a4b98392837453b3827382a1827182b972a872b5327432813287b1b2814321))).map Grid.toRows)
private def box17501_7_gram16_run32 : Option (Grid 12) := box17501_7_gram16_run32Rows.map Grid.ofRows
private theorem box17501_7_gram16_run32_eq : (box17501_7_gram16_run0.bind (run row17501Orientation.signs 26 0x975353a27382a352753287b1a2b78296ba95739571a4b98392837453b3827382a1827182b972a872b5327432813287b1b2814321)) = box17501_7_gram16_run32 := by decide +kernel

private theorem box17501_7_gram16_run : box17501_7_gram15_left.bind (run row17501Orientation.signs 58 0x975353a27382a352753287b1a2b78296ba95739571a4b98392837453b3827382a1827182b972a872b5327432813287b1b28143217120a2b7b287829673a5ba9587957095a893b9839283a253425387b2b38273827182b972b53285328132503242b14381b2818296a395926384b2536281322130) = box17501_7_gram16_run32 :=
  run_from_eq row17501Orientation.signs 32 26 0x975353a27382a352753287b1a2b78296ba95739571a4b98392837453b3827382a1827182b972a872b5327432813287b1b28143217120a2b7b287829673a5ba9587957095a893b9839283a253425387b2b38273827182b972b53285328132503242b14381b2818296a395926384b2536281322130 box17501_7_gram16_run0_eq (box17501_7_gram16_run32_eq)

def box17501_7_gram16 : Tree 12 := .close 58 0x975353a27382a352753287b1a2b78296ba95739571a4b98392837453b3827382a1827182b972a872b5327432813287b1b28143217120a2b7b287829673a5ba9587957095a893b9839283a253425387b2b38273827182b972b53285328132503242b14381b2818296a395926384b2536281322130
private theorem box17501_7_gram16_checked : box17501_7_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box17501_7_gram16_run (by decide +kernel)

private def box17501_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram15_right.bind (run row17501Orientation.signs 32 0xa4324321a2b7ba95a395b9834253b382b972b5625362b681b2818261b321532143219860532061204210b287819361939283916387b29182516261328032b2814031432150212130))).map Grid.toRows)
private def box17501_7_gram17_run0 : Option (Grid 12) := box17501_7_gram17_run0Rows.map Grid.ofRows
private theorem box17501_7_gram17_run0_eq : (box17501_7_gram15_right.bind (run row17501Orientation.signs 32 0xa4324321a2b7ba95a395b9834253b382b972b5625362b681b2818261b321532143219860532061204210b287819361939283916387b29182516261328032b2814031432150212130)) = box17501_7_gram17_run0 := by decide +kernel

private def box17501_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram17_run0.bind (run row17501Orientation.signs 4 0xa4324321a2b7ba95))).map Grid.toRows)
private def box17501_7_gram17_run32 : Option (Grid 12) := box17501_7_gram17_run32Rows.map Grid.ofRows
private theorem box17501_7_gram17_run32_eq : (box17501_7_gram17_run0.bind (run row17501Orientation.signs 4 0xa4324321a2b7ba95)) = box17501_7_gram17_run32 := by decide +kernel

private theorem box17501_7_gram17_run : box17501_7_gram15_right.bind (run row17501Orientation.signs 36 0xa4324321a2b7ba95a395b9834253b382b972b5625362b681b2818261b321532143219860532061204210b287819361939283916387b29182516261328032b2814031432150212130) = box17501_7_gram17_run32 :=
  run_from_eq row17501Orientation.signs 32 4 0xa4324321a2b7ba95a395b9834253b382b972b5625362b681b2818261b321532143219860532061204210b287819361939283916387b29182516261328032b2814031432150212130 box17501_7_gram17_run0_eq (box17501_7_gram17_run32_eq)

def box17501_7_gram17 : Tree 12 := .close 36 0xa4324321a2b7ba95a395b9834253b382b972b5625362b681b2818261b321532143219860532061204210b287819361939283916387b29182516261328032b2814031432150212130
private theorem box17501_7_gram17_checked : box17501_7_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box17501_7_gram17_run (by decide +kernel)

def box17501_7_gram15 : Tree 12 := .split 12 0xb28751626193918080328296538692638596809692839863 2 3 (35370124038185) box17501_7_gram16 box17501_7_gram17
private theorem box17501_7_gram15_checked : box17501_7_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box17501_7_gram15_run box17501_7_gram15_left_eq box17501_7_gram15_right_eq box17501_7_gram16_checked box17501_7_gram17_checked

def box17501_7_gram11 : Tree 12 := .split 1 0x2130 3 6 (-137144582048528) box17501_7_gram12 box17501_7_gram15
private theorem box17501_7_gram11_checked : box17501_7_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box17501_7_gram11_run box17501_7_gram11_left_eq box17501_7_gram11_right_eq box17501_7_gram12_checked box17501_7_gram15_checked

private def box17501_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130))).map Grid.toRows)
private def box17501_7_gram18_run0 : Option (Grid 12) := box17501_7_gram18_run0Rows.map Grid.ofRows
private theorem box17501_7_gram18_run0_eq : (box17501_7_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130)) = box17501_7_gram18_run0 := by decide +kernel

private theorem box17501_7_gram18_run : box17501_7_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130) = box17501_7_gram18_run0 :=
  box17501_7_gram18_run0_eq

def box17501_7_gram18 : Tree 12 := .close 6 0x304140212130324143212130
private theorem box17501_7_gram18_checked : box17501_7_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box17501_7_gram18_run (by decide +kernel)

def box17501_7_gram10 : Tree 12 := .split 0 0x0 2 3 (49593646603590) box17501_7_gram11 box17501_7_gram18
private theorem box17501_7_gram10_checked : box17501_7_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_7_gram10_run box17501_7_gram10_left_eq box17501_7_gram10_right_eq box17501_7_gram11_checked box17501_7_gram18_checked

def box17501_7_gram2 : Tree 12 := .split 0 0x0 3 6 (-160344178163677) box17501_7_gram3 box17501_7_gram10
private theorem box17501_7_gram2_checked : box17501_7_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_7_gram2_run box17501_7_gram2_left_eq box17501_7_gram2_right_eq box17501_7_gram3_checked box17501_7_gram10_checked

private def box17501_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320))).map Grid.toRows)
private def box17501_7_gram19_run0 : Option (Grid 12) := box17501_7_gram19_run0Rows.map Grid.ofRows
private theorem box17501_7_gram19_run0_eq : (box17501_7_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320)) = box17501_7_gram19_run0 := by decide +kernel

private theorem box17501_7_gram19_run : box17501_7_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320) = box17501_7_gram19_run0 :=
  box17501_7_gram19_run0_eq

def box17501_7_gram19 : Tree 12 := .close 4 0x3241432121304320
private theorem box17501_7_gram19_checked : box17501_7_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_7_gram19_run (by decide +kernel)

def box17501_7_gram1 : Tree 12 := .split 1 0x3260 2 3 (78040691734400) box17501_7_gram2 box17501_7_gram19
private theorem box17501_7_gram1_checked : box17501_7_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_7_gram1_run box17501_7_gram1_left_eq box17501_7_gram1_right_eq box17501_7_gram2_checked box17501_7_gram19_checked

private def box17501_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram0_right.bind (run row17501Orientation.signs 2 0x80969863))).map Grid.toRows)
private def box17501_7_gram20_run0 : Option (Grid 12) := box17501_7_gram20_run0Rows.map Grid.ofRows
private theorem box17501_7_gram20_run0_eq : (box17501_7_gram0_right.bind (run row17501Orientation.signs 2 0x80969863)) = box17501_7_gram20_run0 := by decide +kernel

private theorem box17501_7_gram20_run : box17501_7_gram0_right.bind (run row17501Orientation.signs 2 0x80969863) = box17501_7_gram20_run0 :=
  box17501_7_gram20_run0_eq

private def box17501_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram20_run0 0 0 2 3 (80074197697831) false).map Grid.toRows)
private def box17501_7_gram20_left : Option (Grid 12) := box17501_7_gram20_leftRows.map Grid.ofRows
private theorem box17501_7_gram20_left_eq : splitChild? row17501Orientation.signs box17501_7_gram20_run0 0 0 2 3 (80074197697831) false = box17501_7_gram20_left := by decide +kernel

private def box17501_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram20_run0 0 0 2 3 (80074197697831) true).map Grid.toRows)
private def box17501_7_gram20_right : Option (Grid 12) := box17501_7_gram20_rightRows.map Grid.ofRows
private theorem box17501_7_gram20_right_eq : splitChild? row17501Orientation.signs box17501_7_gram20_run0 0 0 2 3 (80074197697831) true = box17501_7_gram20_right := by decide +kernel

private def box17501_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram20_left.bind (run row17501Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box17501_7_gram21_run0 : Option (Grid 12) := box17501_7_gram21_run0Rows.map Grid.ofRows
private theorem box17501_7_gram21_run0_eq : (box17501_7_gram20_left.bind (run row17501Orientation.signs 2 0x61202130)) = box17501_7_gram21_run0 := by decide +kernel

private theorem box17501_7_gram21_run : box17501_7_gram20_left.bind (run row17501Orientation.signs 2 0x61202130) = box17501_7_gram21_run0 :=
  box17501_7_gram21_run0_eq

private def box17501_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram21_run0 0 0 3 6 (-67545793703079) false).map Grid.toRows)
private def box17501_7_gram21_left : Option (Grid 12) := box17501_7_gram21_leftRows.map Grid.ofRows
private theorem box17501_7_gram21_left_eq : splitChild? row17501Orientation.signs box17501_7_gram21_run0 0 0 3 6 (-67545793703079) false = box17501_7_gram21_left := by decide +kernel

private def box17501_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram21_run0 0 0 3 6 (-67545793703079) true).map Grid.toRows)
private def box17501_7_gram21_right : Option (Grid 12) := box17501_7_gram21_rightRows.map Grid.ofRows
private theorem box17501_7_gram21_right_eq : splitChild? row17501Orientation.signs box17501_7_gram21_run0 0 0 3 6 (-67545793703079) true = box17501_7_gram21_right := by decide +kernel

private def box17501_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram21_left.bind (run row17501Orientation.signs 2 0x80969863))).map Grid.toRows)
private def box17501_7_gram22_run0 : Option (Grid 12) := box17501_7_gram22_run0Rows.map Grid.ofRows
private theorem box17501_7_gram22_run0_eq : (box17501_7_gram21_left.bind (run row17501Orientation.signs 2 0x80969863)) = box17501_7_gram22_run0 := by decide +kernel

private theorem box17501_7_gram22_run : box17501_7_gram21_left.bind (run row17501Orientation.signs 2 0x80969863) = box17501_7_gram22_run0 :=
  box17501_7_gram22_run0_eq

private def box17501_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram22_run0 0 0 2 3 (50610399585305) false).map Grid.toRows)
private def box17501_7_gram22_left : Option (Grid 12) := box17501_7_gram22_leftRows.map Grid.ofRows
private theorem box17501_7_gram22_left_eq : splitChild? row17501Orientation.signs box17501_7_gram22_run0 0 0 2 3 (50610399585305) false = box17501_7_gram22_left := by decide +kernel

private def box17501_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram22_run0 0 0 2 3 (50610399585305) true).map Grid.toRows)
private def box17501_7_gram22_right : Option (Grid 12) := box17501_7_gram22_rightRows.map Grid.ofRows
private theorem box17501_7_gram22_right_eq : splitChild? row17501Orientation.signs box17501_7_gram22_run0 0 0 2 3 (50610399585305) true = box17501_7_gram22_right := by decide +kernel

private def box17501_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram22_left.bind (run row17501Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17501_7_gram23_run0 : Option (Grid 12) := box17501_7_gram23_run0Rows.map Grid.ofRows
private theorem box17501_7_gram23_run0_eq : (box17501_7_gram22_left.bind (run row17501Orientation.signs 1 0x2130)) = box17501_7_gram23_run0 := by decide +kernel

private theorem box17501_7_gram23_run : box17501_7_gram22_left.bind (run row17501Orientation.signs 1 0x2130) = box17501_7_gram23_run0 :=
  box17501_7_gram23_run0_eq

private def box17501_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram23_run0 0 0 3 6 (-90745389818229) false).map Grid.toRows)
private def box17501_7_gram23_left : Option (Grid 12) := box17501_7_gram23_leftRows.map Grid.ofRows
private theorem box17501_7_gram23_left_eq : splitChild? row17501Orientation.signs box17501_7_gram23_run0 0 0 3 6 (-90745389818229) false = box17501_7_gram23_left := by decide +kernel

private def box17501_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_7_gram23_run0 0 0 3 6 (-90745389818229) true).map Grid.toRows)
private def box17501_7_gram23_right : Option (Grid 12) := box17501_7_gram23_rightRows.map Grid.ofRows
private theorem box17501_7_gram23_right_eq : splitChild? row17501Orientation.signs box17501_7_gram23_run0 0 0 3 6 (-90745389818229) true = box17501_7_gram23_right := by decide +kernel

private def box17501_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram23_left.bind (run row17501Orientation.signs 16 0x1063615221655162615221606130619360838063918080969083803280969863))).map Grid.toRows)
private def box17501_7_gram24_run0 : Option (Grid 12) := box17501_7_gram24_run0Rows.map Grid.ofRows
private theorem box17501_7_gram24_run0_eq : (box17501_7_gram23_left.bind (run row17501Orientation.signs 16 0x1063615221655162615221606130619360838063918080969083803280969863)) = box17501_7_gram24_run0 := by decide +kernel

private theorem box17501_7_gram24_run : box17501_7_gram23_left.bind (run row17501Orientation.signs 16 0x1063615221655162615221606130619360838063918080969083803280969863) = box17501_7_gram24_run0 :=
  box17501_7_gram24_run0_eq

def box17501_7_gram24 : Tree 12 := .close 16 0x1063615221655162615221606130619360838063918080969083803280969863
private theorem box17501_7_gram24_checked : box17501_7_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box17501_7_gram24_run (by decide +kernel)

private def box17501_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram23_right.bind (run row17501Orientation.signs 4 0x6152216061306183))).map Grid.toRows)
private def box17501_7_gram25_run0 : Option (Grid 12) := box17501_7_gram25_run0Rows.map Grid.ofRows
private theorem box17501_7_gram25_run0_eq : (box17501_7_gram23_right.bind (run row17501Orientation.signs 4 0x6152216061306183)) = box17501_7_gram25_run0 := by decide +kernel

private theorem box17501_7_gram25_run : box17501_7_gram23_right.bind (run row17501Orientation.signs 4 0x6152216061306183) = box17501_7_gram25_run0 :=
  box17501_7_gram25_run0_eq

def box17501_7_gram25 : Tree 12 := .close 4 0x6152216061306183
private theorem box17501_7_gram25_checked : box17501_7_gram25.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box17501_7_gram25_run (by decide +kernel)

def box17501_7_gram23 : Tree 12 := .split 1 0x2130 3 6 (-90745389818229) box17501_7_gram24 box17501_7_gram25
private theorem box17501_7_gram23_checked : box17501_7_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box17501_7_gram23_run box17501_7_gram23_left_eq box17501_7_gram23_right_eq box17501_7_gram24_checked box17501_7_gram25_checked

private def box17501_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram22_right.bind (run row17501Orientation.signs 6 0x806280323241432182302130))).map Grid.toRows)
private def box17501_7_gram26_run0 : Option (Grid 12) := box17501_7_gram26_run0Rows.map Grid.ofRows
private theorem box17501_7_gram26_run0_eq : (box17501_7_gram22_right.bind (run row17501Orientation.signs 6 0x806280323241432182302130)) = box17501_7_gram26_run0 := by decide +kernel

private theorem box17501_7_gram26_run : box17501_7_gram22_right.bind (run row17501Orientation.signs 6 0x806280323241432182302130) = box17501_7_gram26_run0 :=
  box17501_7_gram26_run0_eq

def box17501_7_gram26 : Tree 12 := .close 6 0x806280323241432182302130
private theorem box17501_7_gram26_checked : box17501_7_gram26.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box17501_7_gram26_run (by decide +kernel)

def box17501_7_gram22 : Tree 12 := .split 2 0x80969863 2 3 (50610399585305) box17501_7_gram23 box17501_7_gram26
private theorem box17501_7_gram22_checked : box17501_7_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box17501_7_gram22_run box17501_7_gram22_left_eq box17501_7_gram22_right_eq box17501_7_gram23_checked box17501_7_gram26_checked

private def box17501_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram21_right.bind (run row17501Orientation.signs 3 0x603161306183))).map Grid.toRows)
private def box17501_7_gram27_run0 : Option (Grid 12) := box17501_7_gram27_run0Rows.map Grid.ofRows
private theorem box17501_7_gram27_run0_eq : (box17501_7_gram21_right.bind (run row17501Orientation.signs 3 0x603161306183)) = box17501_7_gram27_run0 := by decide +kernel

private theorem box17501_7_gram27_run : box17501_7_gram21_right.bind (run row17501Orientation.signs 3 0x603161306183) = box17501_7_gram27_run0 :=
  box17501_7_gram27_run0_eq

def box17501_7_gram27 : Tree 12 := .close 3 0x603161306183
private theorem box17501_7_gram27_checked : box17501_7_gram27.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box17501_7_gram27_run (by decide +kernel)

def box17501_7_gram21 : Tree 12 := .split 2 0x61202130 3 6 (-67545793703079) box17501_7_gram22 box17501_7_gram27
private theorem box17501_7_gram21_checked : box17501_7_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box17501_7_gram21_run box17501_7_gram21_left_eq box17501_7_gram21_right_eq box17501_7_gram22_checked box17501_7_gram27_checked

private def box17501_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_7_gram20_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_7_gram28_run0 : Option (Grid 12) := box17501_7_gram28_run0Rows.map Grid.ofRows
private theorem box17501_7_gram28_run0_eq : (box17501_7_gram20_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_7_gram28_run0 := by decide +kernel

private theorem box17501_7_gram28_run : box17501_7_gram20_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_7_gram28_run0 :=
  box17501_7_gram28_run0_eq

def box17501_7_gram28 : Tree 12 := .close 1 0x8230
private theorem box17501_7_gram28_checked : box17501_7_gram28.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box17501_7_gram28_run (by decide +kernel)

def box17501_7_gram20 : Tree 12 := .split 2 0x80969863 2 3 (80074197697831) box17501_7_gram21 box17501_7_gram28
private theorem box17501_7_gram20_checked : box17501_7_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_7_gram20_run box17501_7_gram20_left_eq box17501_7_gram20_right_eq box17501_7_gram21_checked box17501_7_gram28_checked

def box17501_7_gram0 : Tree 12 := .split 4 0x4031709597a54265 3 6 (-113944985933378) box17501_7_gram1 box17501_7_gram20
private theorem box17501_7_gram0_checked : box17501_7_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_7_start = true :=
  Tree.checkToFrom_split_eq box17501_7_gram0_run box17501_7_gram0_left_eq box17501_7_gram0_right_eq box17501_7_gram1_checked box17501_7_gram20_checked

def box17501_7 : CoherenceTree 12 := .box box17501_7_gram0

theorem box17501_7_checked : box17501_7.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box17501_7_gram0)
    box17501_7_start_eq box17501_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
