module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.Bounds

/-! # Gram checks for row 30129 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_11_gram45_run : box30129_11_gram3_right.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram3_right :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram3_right

private def box30129_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram3_right 0 0 4 5 (73370335857619) false).map Grid.toRows)
private def box30129_11_gram45_left : Option (Grid 12) := box30129_11_gram45_leftRows.map Grid.ofRows
private theorem box30129_11_gram45_left_eq : splitChild? row30129Orientation.signs box30129_11_gram3_right 0 0 4 5 (73370335857619) false = box30129_11_gram45_left := by decide +kernel

private def box30129_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram3_right 0 0 4 5 (73370335857619) true).map Grid.toRows)
private def box30129_11_gram45_right : Option (Grid 12) := box30129_11_gram45_rightRows.map Grid.ofRows
private theorem box30129_11_gram45_right_eq : splitChild? row30129Orientation.signs box30129_11_gram3_right 0 0 4 5 (73370335857619) true = box30129_11_gram45_right := by decide +kernel

private def box30129_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram45_left.bind (run row30129Orientation.signs 13 0xb784b754875474b9b487b784b75487545491b495b48575949154))).map Grid.toRows)
private def box30129_11_gram46_run0 : Option (Grid 12) := box30129_11_gram46_run0Rows.map Grid.ofRows
private theorem box30129_11_gram46_run0_eq : (box30129_11_gram45_left.bind (run row30129Orientation.signs 13 0xb784b754875474b9b487b784b75487545491b495b48575949154)) = box30129_11_gram46_run0 := by decide +kernel

private theorem box30129_11_gram46_run : box30129_11_gram45_left.bind (run row30129Orientation.signs 13 0xb784b754875474b9b487b784b75487545491b495b48575949154) = box30129_11_gram46_run0 :=
  box30129_11_gram46_run0_eq

def box30129_11_gram46 : Tree 12 := .close 13 0xb784b754875474b9b487b784b75487545491b495b48575949154
private theorem box30129_11_gram46_checked : box30129_11_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram46_run (by decide +kernel)

private theorem box30129_11_gram47_run : box30129_11_gram45_right.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram45_right :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram45_right

private def box30129_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram45_right 0 0 2 8 (-172913095737228) false).map Grid.toRows)
private def box30129_11_gram47_left : Option (Grid 12) := box30129_11_gram47_leftRows.map Grid.ofRows
private theorem box30129_11_gram47_left_eq : splitChild? row30129Orientation.signs box30129_11_gram45_right 0 0 2 8 (-172913095737228) false = box30129_11_gram47_left := by decide +kernel

private def box30129_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram45_right 0 0 2 8 (-172913095737228) true).map Grid.toRows)
private def box30129_11_gram47_right : Option (Grid 12) := box30129_11_gram47_rightRows.map Grid.ofRows
private theorem box30129_11_gram47_right_eq : splitChild? row30129Orientation.signs box30129_11_gram45_right 0 0 2 8 (-172913095737228) true = box30129_11_gram47_right := by decide +kernel

private def box30129_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram47_left.bind (run row30129Orientation.signs 4 0x8652658285628652))).map Grid.toRows)
private def box30129_11_gram48_run0 : Option (Grid 12) := box30129_11_gram48_run0Rows.map Grid.ofRows
private theorem box30129_11_gram48_run0_eq : (box30129_11_gram47_left.bind (run row30129Orientation.signs 4 0x8652658285628652)) = box30129_11_gram48_run0 := by decide +kernel

private theorem box30129_11_gram48_run : box30129_11_gram47_left.bind (run row30129Orientation.signs 4 0x8652658285628652) = box30129_11_gram48_run0 :=
  box30129_11_gram48_run0_eq

private def box30129_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram48_run0 0 0 4 5 (95243459325047) false).map Grid.toRows)
private def box30129_11_gram48_left : Option (Grid 12) := box30129_11_gram48_leftRows.map Grid.ofRows
private theorem box30129_11_gram48_left_eq : splitChild? row30129Orientation.signs box30129_11_gram48_run0 0 0 4 5 (95243459325047) false = box30129_11_gram48_left := by decide +kernel

private def box30129_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram48_run0 0 0 4 5 (95243459325047) true).map Grid.toRows)
private def box30129_11_gram48_right : Option (Grid 12) := box30129_11_gram48_rightRows.map Grid.ofRows
private theorem box30129_11_gram48_right_eq : splitChild? row30129Orientation.signs box30129_11_gram48_run0 0 0 4 5 (95243459325047) true = box30129_11_gram48_right := by decide +kernel

private theorem box30129_11_gram49_run : box30129_11_gram48_left.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram48_left :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram48_left

private def box30129_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram48_left 0 0 5 8 (-65927161683757) false).map Grid.toRows)
private def box30129_11_gram49_left : Option (Grid 12) := box30129_11_gram49_leftRows.map Grid.ofRows
private theorem box30129_11_gram49_left_eq : splitChild? row30129Orientation.signs box30129_11_gram48_left 0 0 5 8 (-65927161683757) false = box30129_11_gram49_left := by decide +kernel

private def box30129_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram48_left 0 0 5 8 (-65927161683757) true).map Grid.toRows)
private def box30129_11_gram49_right : Option (Grid 12) := box30129_11_gram49_rightRows.map Grid.ofRows
private theorem box30129_11_gram49_right_eq : splitChild? row30129Orientation.signs box30129_11_gram48_left 0 0 5 8 (-65927161683757) true = box30129_11_gram49_right := by decide +kernel

private def box30129_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram49_left.bind (run row30129Orientation.signs 6 0x856265b886b5658286526582))).map Grid.toRows)
private def box30129_11_gram50_run0 : Option (Grid 12) := box30129_11_gram50_run0Rows.map Grid.ofRows
private theorem box30129_11_gram50_run0_eq : (box30129_11_gram49_left.bind (run row30129Orientation.signs 6 0x856265b886b5658286526582)) = box30129_11_gram50_run0 := by decide +kernel

private theorem box30129_11_gram50_run : box30129_11_gram49_left.bind (run row30129Orientation.signs 6 0x856265b886b5658286526582) = box30129_11_gram50_run0 :=
  box30129_11_gram50_run0_eq

def box30129_11_gram50 : Tree 12 := .close 6 0x856265b886b5658286526582
private theorem box30129_11_gram50_checked : box30129_11_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram50_run (by decide +kernel)

private def box30129_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram49_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_11_gram51_run0 : Option (Grid 12) := box30129_11_gram51_run0Rows.map Grid.ofRows
private theorem box30129_11_gram51_run0_eq : (box30129_11_gram49_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_11_gram51_run0 := by decide +kernel

private theorem box30129_11_gram51_run : box30129_11_gram49_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_11_gram51_run0 :=
  box30129_11_gram51_run0_eq

def box30129_11_gram51 : Tree 12 := .close 2 0x856265b8
private theorem box30129_11_gram51_checked : box30129_11_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram51_run (by decide +kernel)

def box30129_11_gram49 : Tree 12 := .split 0 0x0 5 8 (-65927161683757) box30129_11_gram50 box30129_11_gram51
private theorem box30129_11_gram49_checked : box30129_11_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram49_run box30129_11_gram49_left_eq box30129_11_gram49_right_eq box30129_11_gram50_checked box30129_11_gram51_checked

private theorem box30129_11_gram52_run : box30129_11_gram48_right.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram48_right :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram48_right

private def box30129_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram48_right 0 0 5 8 (-65927161683757) false).map Grid.toRows)
private def box30129_11_gram52_left : Option (Grid 12) := box30129_11_gram52_leftRows.map Grid.ofRows
private theorem box30129_11_gram52_left_eq : splitChild? row30129Orientation.signs box30129_11_gram48_right 0 0 5 8 (-65927161683757) false = box30129_11_gram52_left := by decide +kernel

private def box30129_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram48_right 0 0 5 8 (-65927161683757) true).map Grid.toRows)
private def box30129_11_gram52_right : Option (Grid 12) := box30129_11_gram52_rightRows.map Grid.ofRows
private theorem box30129_11_gram52_right_eq : splitChild? row30129Orientation.signs box30129_11_gram48_right 0 0 5 8 (-65927161683757) true = box30129_11_gram52_right := by decide +kernel

private def box30129_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram52_left.bind (run row30129Orientation.signs 6 0x856265b886b5658286526582))).map Grid.toRows)
private def box30129_11_gram53_run0 : Option (Grid 12) := box30129_11_gram53_run0Rows.map Grid.ofRows
private theorem box30129_11_gram53_run0_eq : (box30129_11_gram52_left.bind (run row30129Orientation.signs 6 0x856265b886b5658286526582)) = box30129_11_gram53_run0 := by decide +kernel

private theorem box30129_11_gram53_run : box30129_11_gram52_left.bind (run row30129Orientation.signs 6 0x856265b886b5658286526582) = box30129_11_gram53_run0 :=
  box30129_11_gram53_run0_eq

def box30129_11_gram53 : Tree 12 := .close 6 0x856265b886b5658286526582
private theorem box30129_11_gram53_checked : box30129_11_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram53_run (by decide +kernel)

private def box30129_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram52_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_11_gram54_run0 : Option (Grid 12) := box30129_11_gram54_run0Rows.map Grid.ofRows
private theorem box30129_11_gram54_run0_eq : (box30129_11_gram52_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_11_gram54_run0 := by decide +kernel

private theorem box30129_11_gram54_run : box30129_11_gram52_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_11_gram54_run0 :=
  box30129_11_gram54_run0_eq

def box30129_11_gram54 : Tree 12 := .close 2 0x856265b8
private theorem box30129_11_gram54_checked : box30129_11_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram54_run (by decide +kernel)

def box30129_11_gram52 : Tree 12 := .split 0 0x0 5 8 (-65927161683757) box30129_11_gram53 box30129_11_gram54
private theorem box30129_11_gram52_checked : box30129_11_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram52_run box30129_11_gram52_left_eq box30129_11_gram52_right_eq box30129_11_gram53_checked box30129_11_gram54_checked

def box30129_11_gram48 : Tree 12 := .split 4 0x8652658285628652 4 5 (95243459325047) box30129_11_gram49 box30129_11_gram52
private theorem box30129_11_gram48_checked : box30129_11_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram48_run box30129_11_gram48_left_eq box30129_11_gram48_right_eq box30129_11_gram49_checked box30129_11_gram52_checked

private def box30129_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram47_right.bind (run row30129Orientation.signs 4 0x6582865265828652))).map Grid.toRows)
private def box30129_11_gram55_run0 : Option (Grid 12) := box30129_11_gram55_run0Rows.map Grid.ofRows
private theorem box30129_11_gram55_run0_eq : (box30129_11_gram47_right.bind (run row30129Orientation.signs 4 0x6582865265828652)) = box30129_11_gram55_run0 := by decide +kernel

private theorem box30129_11_gram55_run : box30129_11_gram47_right.bind (run row30129Orientation.signs 4 0x6582865265828652) = box30129_11_gram55_run0 :=
  box30129_11_gram55_run0_eq

private def box30129_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram55_run0 0 0 5 8 (-55445285149240) false).map Grid.toRows)
private def box30129_11_gram55_left : Option (Grid 12) := box30129_11_gram55_leftRows.map Grid.ofRows
private theorem box30129_11_gram55_left_eq : splitChild? row30129Orientation.signs box30129_11_gram55_run0 0 0 5 8 (-55445285149240) false = box30129_11_gram55_left := by decide +kernel

private def box30129_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram55_run0 0 0 5 8 (-55445285149240) true).map Grid.toRows)
private def box30129_11_gram55_right : Option (Grid 12) := box30129_11_gram55_rightRows.map Grid.ofRows
private theorem box30129_11_gram55_right_eq : splitChild? row30129Orientation.signs box30129_11_gram55_run0 0 0 5 8 (-55445285149240) true = box30129_11_gram55_right := by decide +kernel

private def box30129_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram55_left.bind (run row30129Orientation.signs 2 0x86b56582))).map Grid.toRows)
private def box30129_11_gram56_run0 : Option (Grid 12) := box30129_11_gram56_run0Rows.map Grid.ofRows
private theorem box30129_11_gram56_run0_eq : (box30129_11_gram55_left.bind (run row30129Orientation.signs 2 0x86b56582)) = box30129_11_gram56_run0 := by decide +kernel

private theorem box30129_11_gram56_run : box30129_11_gram55_left.bind (run row30129Orientation.signs 2 0x86b56582) = box30129_11_gram56_run0 :=
  box30129_11_gram56_run0_eq

private def box30129_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram56_run0 0 0 4 5 (95243459325047) false).map Grid.toRows)
private def box30129_11_gram56_left : Option (Grid 12) := box30129_11_gram56_leftRows.map Grid.ofRows
private theorem box30129_11_gram56_left_eq : splitChild? row30129Orientation.signs box30129_11_gram56_run0 0 0 4 5 (95243459325047) false = box30129_11_gram56_left := by decide +kernel

private def box30129_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram56_run0 0 0 4 5 (95243459325047) true).map Grid.toRows)
private def box30129_11_gram56_right : Option (Grid 12) := box30129_11_gram56_rightRows.map Grid.ofRows
private theorem box30129_11_gram56_right_eq : splitChild? row30129Orientation.signs box30129_11_gram56_run0 0 0 4 5 (95243459325047) true = box30129_11_gram56_right := by decide +kernel

private def box30129_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram56_left.bind (run row30129Orientation.signs 9 0x86b5658286b56582865286b5b48591546582))).map Grid.toRows)
private def box30129_11_gram57_run0 : Option (Grid 12) := box30129_11_gram57_run0Rows.map Grid.ofRows
private theorem box30129_11_gram57_run0_eq : (box30129_11_gram56_left.bind (run row30129Orientation.signs 9 0x86b5658286b56582865286b5b48591546582)) = box30129_11_gram57_run0 := by decide +kernel

private theorem box30129_11_gram57_run : box30129_11_gram56_left.bind (run row30129Orientation.signs 9 0x86b5658286b56582865286b5b48591546582) = box30129_11_gram57_run0 :=
  box30129_11_gram57_run0_eq

private def box30129_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram57_run0 0 0 2 8 (-155259086594989) false).map Grid.toRows)
private def box30129_11_gram57_left : Option (Grid 12) := box30129_11_gram57_leftRows.map Grid.ofRows
private theorem box30129_11_gram57_left_eq : splitChild? row30129Orientation.signs box30129_11_gram57_run0 0 0 2 8 (-155259086594989) false = box30129_11_gram57_left := by decide +kernel

private def box30129_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram57_run0 0 0 2 8 (-155259086594989) true).map Grid.toRows)
private def box30129_11_gram57_right : Option (Grid 12) := box30129_11_gram57_rightRows.map Grid.ofRows
private theorem box30129_11_gram57_right_eq : splitChild? row30129Orientation.signs box30129_11_gram57_run0 0 0 2 8 (-155259086594989) true = box30129_11_gram57_right := by decide +kernel

private def box30129_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram57_left.bind (run row30129Orientation.signs 6 0x865265b886b5658285628652))).map Grid.toRows)
private def box30129_11_gram58_run0 : Option (Grid 12) := box30129_11_gram58_run0Rows.map Grid.ofRows
private theorem box30129_11_gram58_run0_eq : (box30129_11_gram57_left.bind (run row30129Orientation.signs 6 0x865265b886b5658285628652)) = box30129_11_gram58_run0 := by decide +kernel

private theorem box30129_11_gram58_run : box30129_11_gram57_left.bind (run row30129Orientation.signs 6 0x865265b886b5658285628652) = box30129_11_gram58_run0 :=
  box30129_11_gram58_run0_eq

def box30129_11_gram58 : Tree 12 := .close 6 0x865265b886b5658285628652
private theorem box30129_11_gram58_checked : box30129_11_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram58_run (by decide +kernel)

private def box30129_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram57_right.bind (run row30129Orientation.signs 32 0x6073604260814071704142b8b2867185b46587647564816471647654615470638062406286528152615260526451502161ba64b8b1a686b57195ba85a685b48575a4b1942154658285626152425186b54285b185a46521947654a68265828562865264b842b8b28686b5a6856485b285a2856582))).map Grid.toRows)
private def box30129_11_gram59_run0 : Option (Grid 12) := box30129_11_gram59_run0Rows.map Grid.ofRows
private theorem box30129_11_gram59_run0_eq : (box30129_11_gram57_right.bind (run row30129Orientation.signs 32 0x6073604260814071704142b8b2867185b46587647564816471647654615470638062406286528152615260526451502161ba64b8b1a686b57195ba85a685b48575a4b1942154658285626152425186b54285b185a46521947654a68265828562865264b842b8b28686b5a6856485b285a2856582)) = box30129_11_gram59_run0 := by decide +kernel

private def box30129_11_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram59_run0.bind (run row30129Orientation.signs 26 0x6073604260814071704142b8b2867185b46587647564816471647654615470638062406286528152615260526451502161ba64b8))).map Grid.toRows)
private def box30129_11_gram59_run32 : Option (Grid 12) := box30129_11_gram59_run32Rows.map Grid.ofRows
private theorem box30129_11_gram59_run32_eq : (box30129_11_gram59_run0.bind (run row30129Orientation.signs 26 0x6073604260814071704142b8b2867185b46587647564816471647654615470638062406286528152615260526451502161ba64b8)) = box30129_11_gram59_run32 := by decide +kernel

private theorem box30129_11_gram59_run : box30129_11_gram57_right.bind (run row30129Orientation.signs 58 0x6073604260814071704142b8b2867185b46587647564816471647654615470638062406286528152615260526451502161ba64b8b1a686b57195ba85a685b48575a4b1942154658285626152425186b54285b185a46521947654a68265828562865264b842b8b28686b5a6856485b285a2856582) = box30129_11_gram59_run32 :=
  run_from_eq row30129Orientation.signs 32 26 0x6073604260814071704142b8b2867185b46587647564816471647654615470638062406286528152615260526451502161ba64b8b1a686b57195ba85a685b48575a4b1942154658285626152425186b54285b185a46521947654a68265828562865264b842b8b28686b5a6856485b285a2856582 box30129_11_gram59_run0_eq (box30129_11_gram59_run32_eq)

def box30129_11_gram59 : Tree 12 := .close 58 0x6073604260814071704142b8b2867185b46587647564816471647654615470638062406286528152615260526451502161ba64b8b1a686b57195ba85a685b48575a4b1942154658285626152425186b54285b185a46521947654a68265828562865264b842b8b28686b5a6856485b285a2856582
private theorem box30129_11_gram59_checked : box30129_11_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram59_run (by decide +kernel)

def box30129_11_gram57 : Tree 12 := .split 9 0x86b5658286b56582865286b5b48591546582 2 8 (-155259086594989) box30129_11_gram58 box30129_11_gram59
private theorem box30129_11_gram57_checked : box30129_11_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram57_run box30129_11_gram57_left_eq box30129_11_gram57_right_eq box30129_11_gram58_checked box30129_11_gram59_checked

private def box30129_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram56_right.bind (run row30129Orientation.signs 13 0x86b565828652425186b52194658242b886b5b485b26591546582))).map Grid.toRows)
private def box30129_11_gram60_run0 : Option (Grid 12) := box30129_11_gram60_run0Rows.map Grid.ofRows
private theorem box30129_11_gram60_run0_eq : (box30129_11_gram56_right.bind (run row30129Orientation.signs 13 0x86b565828652425186b52194658242b886b5b485b26591546582)) = box30129_11_gram60_run0 := by decide +kernel

private theorem box30129_11_gram60_run : box30129_11_gram56_right.bind (run row30129Orientation.signs 13 0x86b565828652425186b52194658242b886b5b485b26591546582) = box30129_11_gram60_run0 :=
  box30129_11_gram60_run0_eq

private def box30129_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram60_run0 0 0 2 8 (-155259086594989) false).map Grid.toRows)
private def box30129_11_gram60_left : Option (Grid 12) := box30129_11_gram60_leftRows.map Grid.ofRows
private theorem box30129_11_gram60_left_eq : splitChild? row30129Orientation.signs box30129_11_gram60_run0 0 0 2 8 (-155259086594989) false = box30129_11_gram60_left := by decide +kernel

private def box30129_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram60_run0 0 0 2 8 (-155259086594989) true).map Grid.toRows)
private def box30129_11_gram60_right : Option (Grid 12) := box30129_11_gram60_rightRows.map Grid.ofRows
private theorem box30129_11_gram60_right_eq : splitChild? row30129Orientation.signs box30129_11_gram60_run0 0 0 2 8 (-155259086594989) true = box30129_11_gram60_right := by decide +kernel

private def box30129_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram60_left.bind (run row30129Orientation.signs 6 0x865265b886b5658285628652))).map Grid.toRows)
private def box30129_11_gram61_run0 : Option (Grid 12) := box30129_11_gram61_run0Rows.map Grid.ofRows
private theorem box30129_11_gram61_run0_eq : (box30129_11_gram60_left.bind (run row30129Orientation.signs 6 0x865265b886b5658285628652)) = box30129_11_gram61_run0 := by decide +kernel

private theorem box30129_11_gram61_run : box30129_11_gram60_left.bind (run row30129Orientation.signs 6 0x865265b886b5658285628652) = box30129_11_gram61_run0 :=
  box30129_11_gram61_run0_eq

def box30129_11_gram61 : Tree 12 := .close 6 0x865265b886b5658285628652
private theorem box30129_11_gram61_checked : box30129_11_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram61_run (by decide +kernel)

private def box30129_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram60_right.bind (run row30129Orientation.signs 26 0x6541612061ba64b8b1a686b5ba85a6856085b194658250828062865261528052605250212194a682658242b8b28686b5b2856582))).map Grid.toRows)
private def box30129_11_gram62_run0 : Option (Grid 12) := box30129_11_gram62_run0Rows.map Grid.ofRows
private theorem box30129_11_gram62_run0_eq : (box30129_11_gram60_right.bind (run row30129Orientation.signs 26 0x6541612061ba64b8b1a686b5ba85a6856085b194658250828062865261528052605250212194a682658242b8b28686b5b2856582)) = box30129_11_gram62_run0 := by decide +kernel

private theorem box30129_11_gram62_run : box30129_11_gram60_right.bind (run row30129Orientation.signs 26 0x6541612061ba64b8b1a686b5ba85a6856085b194658250828062865261528052605250212194a682658242b8b28686b5b2856582) = box30129_11_gram62_run0 :=
  box30129_11_gram62_run0_eq

def box30129_11_gram62 : Tree 12 := .close 26 0x6541612061ba64b8b1a686b5ba85a6856085b194658250828062865261528052605250212194a682658242b8b28686b5b2856582
private theorem box30129_11_gram62_checked : box30129_11_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram62_run (by decide +kernel)

def box30129_11_gram60 : Tree 12 := .split 13 0x86b565828652425186b52194658242b886b5b485b26591546582 2 8 (-155259086594989) box30129_11_gram61 box30129_11_gram62
private theorem box30129_11_gram60_checked : box30129_11_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram60_run box30129_11_gram60_left_eq box30129_11_gram60_right_eq box30129_11_gram61_checked box30129_11_gram62_checked

def box30129_11_gram56 : Tree 12 := .split 2 0x86b56582 4 5 (95243459325047) box30129_11_gram57 box30129_11_gram60
private theorem box30129_11_gram56_checked : box30129_11_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram56_run box30129_11_gram56_left_eq box30129_11_gram56_right_eq box30129_11_gram57_checked box30129_11_gram60_checked

private def box30129_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram55_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_11_gram63_run0 : Option (Grid 12) := box30129_11_gram63_run0Rows.map Grid.ofRows
private theorem box30129_11_gram63_run0_eq : (box30129_11_gram55_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_11_gram63_run0 := by decide +kernel

private theorem box30129_11_gram63_run : box30129_11_gram55_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_11_gram63_run0 :=
  box30129_11_gram63_run0_eq

def box30129_11_gram63 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_11_gram63_checked : box30129_11_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram63_run (by decide +kernel)

def box30129_11_gram55 : Tree 12 := .split 4 0x6582865265828652 5 8 (-55445285149240) box30129_11_gram56 box30129_11_gram63
private theorem box30129_11_gram55_checked : box30129_11_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram47_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram55_run box30129_11_gram55_left_eq box30129_11_gram55_right_eq box30129_11_gram56_checked box30129_11_gram63_checked

def box30129_11_gram47 : Tree 12 := .split 0 0x0 2 8 (-172913095737228) box30129_11_gram48 box30129_11_gram55
private theorem box30129_11_gram47_checked : box30129_11_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram47_run box30129_11_gram47_left_eq box30129_11_gram47_right_eq box30129_11_gram48_checked box30129_11_gram55_checked

def box30129_11_gram45 : Tree 12 := .split 0 0x0 4 5 (73370335857619) box30129_11_gram46 box30129_11_gram47
theorem box30129_11_gram45_checked : box30129_11_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram45_run box30129_11_gram45_left_eq box30129_11_gram45_right_eq box30129_11_gram46_checked box30129_11_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
