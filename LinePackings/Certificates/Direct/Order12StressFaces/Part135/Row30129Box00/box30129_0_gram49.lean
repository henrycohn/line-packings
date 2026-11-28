module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00.Bounds

/-! # Gram checks for row 30129 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041))).map Grid.toRows)
private def box30129_0_gram49_run0 : Option (Grid 12) := box30129_0_gram49_run0Rows.map Grid.ofRows
private theorem box30129_0_gram49_run0_eq : (box30129_0_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041)) = box30129_0_gram49_run0 := by decide +kernel

private theorem box30129_0_gram49_run : box30129_0_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041) = box30129_0_gram49_run0 :=
  box30129_0_gram49_run0_eq

private def box30129_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram49_run0 0 0 2 8 (-125473212053849) false).map Grid.toRows)
private def box30129_0_gram49_left : Option (Grid 12) := box30129_0_gram49_leftRows.map Grid.ofRows
private theorem box30129_0_gram49_left_eq : splitChild? row30129Orientation.signs box30129_0_gram49_run0 0 0 2 8 (-125473212053849) false = box30129_0_gram49_left := by decide +kernel

private def box30129_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram49_run0 0 0 2 8 (-125473212053849) true).map Grid.toRows)
private def box30129_0_gram49_right : Option (Grid 12) := box30129_0_gram49_rightRows.map Grid.ofRows
private theorem box30129_0_gram49_right_eq : splitChild? row30129Orientation.signs box30129_0_gram49_run0 0 0 2 8 (-125473212053849) true = box30129_0_gram49_right := by decide +kernel

private theorem box30129_0_gram50_run : box30129_0_gram49_left.bind (run row30129Orientation.signs 0 0x0) = box30129_0_gram49_left :=
  run_from_zero row30129Orientation.signs 0 box30129_0_gram49_left

private def box30129_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram49_left 0 0 5 8 (-78516463634980) false).map Grid.toRows)
private def box30129_0_gram50_left : Option (Grid 12) := box30129_0_gram50_leftRows.map Grid.ofRows
private theorem box30129_0_gram50_left_eq : splitChild? row30129Orientation.signs box30129_0_gram49_left 0 0 5 8 (-78516463634980) false = box30129_0_gram50_left := by decide +kernel

private def box30129_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram49_left 0 0 5 8 (-78516463634980) true).map Grid.toRows)
private def box30129_0_gram50_right : Option (Grid 12) := box30129_0_gram50_rightRows.map Grid.ofRows
private theorem box30129_0_gram50_right_eq : splitChild? row30129Orientation.signs box30129_0_gram49_left 0 0 5 8 (-78516463634980) true = box30129_0_gram50_right := by decide +kernel

private def box30129_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram50_left.bind (run row30129Orientation.signs 1 0xb485))).map Grid.toRows)
private def box30129_0_gram51_run0 : Option (Grid 12) := box30129_0_gram51_run0Rows.map Grid.ofRows
private theorem box30129_0_gram51_run0_eq : (box30129_0_gram50_left.bind (run row30129Orientation.signs 1 0xb485)) = box30129_0_gram51_run0 := by decide +kernel

private theorem box30129_0_gram51_run : box30129_0_gram50_left.bind (run row30129Orientation.signs 1 0xb485) = box30129_0_gram51_run0 :=
  box30129_0_gram51_run0_eq

private def box30129_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram51_run0 0 0 2 8 (-164815265549648) false).map Grid.toRows)
private def box30129_0_gram51_left : Option (Grid 12) := box30129_0_gram51_leftRows.map Grid.ofRows
private theorem box30129_0_gram51_left_eq : splitChild? row30129Orientation.signs box30129_0_gram51_run0 0 0 2 8 (-164815265549648) false = box30129_0_gram51_left := by decide +kernel

private def box30129_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram51_run0 0 0 2 8 (-164815265549648) true).map Grid.toRows)
private def box30129_0_gram51_right : Option (Grid 12) := box30129_0_gram51_rightRows.map Grid.ofRows
private theorem box30129_0_gram51_right_eq : splitChild? row30129Orientation.signs box30129_0_gram51_run0 0 0 2 8 (-164815265549648) true = box30129_0_gram51_right := by decide +kernel

private def box30129_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram51_left.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_0_gram52_run0 : Option (Grid 12) := box30129_0_gram52_run0Rows.map Grid.ofRows
private theorem box30129_0_gram52_run0_eq : (box30129_0_gram51_left.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_0_gram52_run0 := by decide +kernel

private theorem box30129_0_gram52_run : box30129_0_gram51_left.bind (run row30129Orientation.signs 2 0x65828652) = box30129_0_gram52_run0 :=
  box30129_0_gram52_run0_eq

private def box30129_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram52_run0 0 0 4 5 (148464086662799) false).map Grid.toRows)
private def box30129_0_gram52_left : Option (Grid 12) := box30129_0_gram52_leftRows.map Grid.ofRows
private theorem box30129_0_gram52_left_eq : splitChild? row30129Orientation.signs box30129_0_gram52_run0 0 0 4 5 (148464086662799) false = box30129_0_gram52_left := by decide +kernel

private def box30129_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram52_run0 0 0 4 5 (148464086662799) true).map Grid.toRows)
private def box30129_0_gram52_right : Option (Grid 12) := box30129_0_gram52_rightRows.map Grid.ofRows
private theorem box30129_0_gram52_right_eq : splitChild? row30129Orientation.signs box30129_0_gram52_run0 0 0 4 5 (148464086662799) true = box30129_0_gram52_right := by decide +kernel

private theorem box30129_0_gram53_run : box30129_0_gram52_left.bind (run row30129Orientation.signs 0 0x0) = box30129_0_gram52_left :=
  run_from_zero row30129Orientation.signs 0 box30129_0_gram52_left

private def box30129_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram52_left 0 0 5 8 (-108920503626352) false).map Grid.toRows)
private def box30129_0_gram53_left : Option (Grid 12) := box30129_0_gram53_leftRows.map Grid.ofRows
private theorem box30129_0_gram53_left_eq : splitChild? row30129Orientation.signs box30129_0_gram52_left 0 0 5 8 (-108920503626352) false = box30129_0_gram53_left := by decide +kernel

private def box30129_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram52_left 0 0 5 8 (-108920503626352) true).map Grid.toRows)
private def box30129_0_gram53_right : Option (Grid 12) := box30129_0_gram53_rightRows.map Grid.ofRows
private theorem box30129_0_gram53_right_eq : splitChild? row30129Orientation.signs box30129_0_gram52_left 0 0 5 8 (-108920503626352) true = box30129_0_gram53_right := by decide +kernel

private def box30129_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram53_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_0_gram54_run0 : Option (Grid 12) := box30129_0_gram54_run0Rows.map Grid.ofRows
private theorem box30129_0_gram54_run0_eq : (box30129_0_gram53_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_0_gram54_run0 := by decide +kernel

private theorem box30129_0_gram54_run : box30129_0_gram53_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_0_gram54_run0 :=
  box30129_0_gram54_run0_eq

def box30129_0_gram54 : Tree 12 := .close 1 0x8054
private theorem box30129_0_gram54_checked : box30129_0_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram53_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram54_run (by decide +kernel)

private def box30129_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram53_right.bind (run row30129Orientation.signs 6 0x8054856265b886b565828652))).map Grid.toRows)
private def box30129_0_gram55_run0 : Option (Grid 12) := box30129_0_gram55_run0Rows.map Grid.ofRows
private theorem box30129_0_gram55_run0_eq : (box30129_0_gram53_right.bind (run row30129Orientation.signs 6 0x8054856265b886b565828652)) = box30129_0_gram55_run0 := by decide +kernel

private theorem box30129_0_gram55_run : box30129_0_gram53_right.bind (run row30129Orientation.signs 6 0x8054856265b886b565828652) = box30129_0_gram55_run0 :=
  box30129_0_gram55_run0_eq

def box30129_0_gram55 : Tree 12 := .close 6 0x8054856265b886b565828652
private theorem box30129_0_gram55_checked : box30129_0_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram55_run (by decide +kernel)

def box30129_0_gram53 : Tree 12 := .split 0 0x0 5 8 (-108920503626352) box30129_0_gram54 box30129_0_gram55
private theorem box30129_0_gram53_checked : box30129_0_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram52_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram53_run box30129_0_gram53_left_eq box30129_0_gram53_right_eq box30129_0_gram54_checked box30129_0_gram55_checked

private def box30129_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram52_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_0_gram56_run0 : Option (Grid 12) := box30129_0_gram56_run0Rows.map Grid.ofRows
private theorem box30129_0_gram56_run0_eq : (box30129_0_gram52_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_0_gram56_run0 := by decide +kernel

private theorem box30129_0_gram56_run : box30129_0_gram52_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_0_gram56_run0 :=
  box30129_0_gram56_run0_eq

def box30129_0_gram56 : Tree 12 := .close 1 0x8054
private theorem box30129_0_gram56_checked : box30129_0_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram52_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram56_run (by decide +kernel)

def box30129_0_gram52 : Tree 12 := .split 2 0x65828652 4 5 (148464086662799) box30129_0_gram53 box30129_0_gram56
private theorem box30129_0_gram52_checked : box30129_0_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram51_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram52_run box30129_0_gram52_left_eq box30129_0_gram52_right_eq box30129_0_gram53_checked box30129_0_gram56_checked

private def box30129_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram51_right.bind (run row30129Orientation.signs 2 0xb2656582))).map Grid.toRows)
private def box30129_0_gram57_run0 : Option (Grid 12) := box30129_0_gram57_run0Rows.map Grid.ofRows
private theorem box30129_0_gram57_run0_eq : (box30129_0_gram51_right.bind (run row30129Orientation.signs 2 0xb2656582)) = box30129_0_gram57_run0 := by decide +kernel

private theorem box30129_0_gram57_run : box30129_0_gram51_right.bind (run row30129Orientation.signs 2 0xb2656582) = box30129_0_gram57_run0 :=
  box30129_0_gram57_run0_eq

private def box30129_0_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram57_run0 0 0 4 5 (148464086662799) false).map Grid.toRows)
private def box30129_0_gram57_left : Option (Grid 12) := box30129_0_gram57_leftRows.map Grid.ofRows
private theorem box30129_0_gram57_left_eq : splitChild? row30129Orientation.signs box30129_0_gram57_run0 0 0 4 5 (148464086662799) false = box30129_0_gram57_left := by decide +kernel

private def box30129_0_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram57_run0 0 0 4 5 (148464086662799) true).map Grid.toRows)
private def box30129_0_gram57_right : Option (Grid 12) := box30129_0_gram57_rightRows.map Grid.ofRows
private theorem box30129_0_gram57_right_eq : splitChild? row30129Orientation.signs box30129_0_gram57_run0 0 0 4 5 (148464086662799) true = box30129_0_gram57_right := by decide +kernel

private def box30129_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram57_left.bind (run row30129Orientation.signs 8 0xb294425121944251219442b8b1949154))).map Grid.toRows)
private def box30129_0_gram58_run0 : Option (Grid 12) := box30129_0_gram58_run0Rows.map Grid.ofRows
private theorem box30129_0_gram58_run0_eq : (box30129_0_gram57_left.bind (run row30129Orientation.signs 8 0xb294425121944251219442b8b1949154)) = box30129_0_gram58_run0 := by decide +kernel

private theorem box30129_0_gram58_run : box30129_0_gram57_left.bind (run row30129Orientation.signs 8 0xb294425121944251219442b8b1949154) = box30129_0_gram58_run0 :=
  box30129_0_gram58_run0_eq

private def box30129_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram58_run0 0 0 5 8 (-108920503626352) false).map Grid.toRows)
private def box30129_0_gram58_left : Option (Grid 12) := box30129_0_gram58_leftRows.map Grid.ofRows
private theorem box30129_0_gram58_left_eq : splitChild? row30129Orientation.signs box30129_0_gram58_run0 0 0 5 8 (-108920503626352) false = box30129_0_gram58_left := by decide +kernel

private def box30129_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram58_run0 0 0 5 8 (-108920503626352) true).map Grid.toRows)
private def box30129_0_gram58_right : Option (Grid 12) := box30129_0_gram58_rightRows.map Grid.ofRows
private theorem box30129_0_gram58_right_eq : splitChild? row30129Orientation.signs box30129_0_gram58_run0 0 0 5 8 (-108920503626352) true = box30129_0_gram58_right := by decide +kernel

private def box30129_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram58_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_0_gram59_run0 : Option (Grid 12) := box30129_0_gram59_run0Rows.map Grid.ofRows
private theorem box30129_0_gram59_run0_eq : (box30129_0_gram58_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_0_gram59_run0 := by decide +kernel

private theorem box30129_0_gram59_run : box30129_0_gram58_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_0_gram59_run0 :=
  box30129_0_gram59_run0_eq

def box30129_0_gram59 : Tree 12 := .close 1 0x8054
private theorem box30129_0_gram59_checked : box30129_0_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram58_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram59_run (by decide +kernel)

private def box30129_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram58_right.bind (run row30129Orientation.signs 32 0x645165416450612021ba64b886b560b5a265b054b0624062b05260525042a6b140515041b29465824062615264b842b886b5a6856485b26560546582614250424251405121ba64b842b886b56485b265b29465825042425121ba42b8a6b586b5ba85a285b185b26565828652))).map Grid.toRows)
private def box30129_0_gram60_run0 : Option (Grid 12) := box30129_0_gram60_run0Rows.map Grid.ofRows
private theorem box30129_0_gram60_run0_eq : (box30129_0_gram58_right.bind (run row30129Orientation.signs 32 0x645165416450612021ba64b886b560b5a265b054b0624062b05260525042a6b140515041b29465824062615264b842b886b5a6856485b26560546582614250424251405121ba64b842b886b56485b265b29465825042425121ba42b8a6b586b5ba85a285b185b26565828652)) = box30129_0_gram60_run0 := by decide +kernel

private def box30129_0_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram60_run0.bind (run row30129Orientation.signs 22 0x645165416450612021ba64b886b560b5a265b054b0624062b05260525042a6b140515041b294658240626152))).map Grid.toRows)
private def box30129_0_gram60_run32 : Option (Grid 12) := box30129_0_gram60_run32Rows.map Grid.ofRows
private theorem box30129_0_gram60_run32_eq : (box30129_0_gram60_run0.bind (run row30129Orientation.signs 22 0x645165416450612021ba64b886b560b5a265b054b0624062b05260525042a6b140515041b294658240626152)) = box30129_0_gram60_run32 := by decide +kernel

private theorem box30129_0_gram60_run : box30129_0_gram58_right.bind (run row30129Orientation.signs 54 0x645165416450612021ba64b886b560b5a265b054b0624062b05260525042a6b140515041b29465824062615264b842b886b5a6856485b26560546582614250424251405121ba64b842b886b56485b265b29465825042425121ba42b8a6b586b5ba85a285b185b26565828652) = box30129_0_gram60_run32 :=
  run_from_eq row30129Orientation.signs 32 22 0x645165416450612021ba64b886b560b5a265b054b0624062b05260525042a6b140515041b29465824062615264b842b886b5a6856485b26560546582614250424251405121ba64b842b886b56485b265b29465825042425121ba42b8a6b586b5ba85a285b185b26565828652 box30129_0_gram60_run0_eq (box30129_0_gram60_run32_eq)

def box30129_0_gram60 : Tree 12 := .close 54 0x645165416450612021ba64b886b560b5a265b054b0624062b05260525042a6b140515041b29465824062615264b842b886b5a6856485b26560546582614250424251405121ba64b842b886b56485b265b29465825042425121ba42b8a6b586b5ba85a285b185b26565828652
private theorem box30129_0_gram60_checked : box30129_0_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram58_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram60_run (by decide +kernel)

def box30129_0_gram58 : Tree 12 := .split 8 0xb294425121944251219442b8b1949154 5 8 (-108920503626352) box30129_0_gram59 box30129_0_gram60
private theorem box30129_0_gram58_checked : box30129_0_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram57_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram58_run box30129_0_gram58_left_eq box30129_0_gram58_right_eq box30129_0_gram59_checked box30129_0_gram60_checked

private def box30129_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram57_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_0_gram61_run0 : Option (Grid 12) := box30129_0_gram61_run0Rows.map Grid.ofRows
private theorem box30129_0_gram61_run0_eq : (box30129_0_gram57_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_0_gram61_run0 := by decide +kernel

private theorem box30129_0_gram61_run : box30129_0_gram57_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_0_gram61_run0 :=
  box30129_0_gram61_run0_eq

def box30129_0_gram61 : Tree 12 := .close 1 0x8054
private theorem box30129_0_gram61_checked : box30129_0_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram57_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram61_run (by decide +kernel)

def box30129_0_gram57 : Tree 12 := .split 2 0xb2656582 4 5 (148464086662799) box30129_0_gram58 box30129_0_gram61
private theorem box30129_0_gram57_checked : box30129_0_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram51_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram57_run box30129_0_gram57_left_eq box30129_0_gram57_right_eq box30129_0_gram58_checked box30129_0_gram61_checked

def box30129_0_gram51 : Tree 12 := .split 1 0xb485 2 8 (-164815265549648) box30129_0_gram52 box30129_0_gram57
private theorem box30129_0_gram51_checked : box30129_0_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram50_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram51_run box30129_0_gram51_left_eq box30129_0_gram51_right_eq box30129_0_gram52_checked box30129_0_gram57_checked

private def box30129_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram50_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_0_gram62_run0 : Option (Grid 12) := box30129_0_gram62_run0Rows.map Grid.ofRows
private theorem box30129_0_gram62_run0_eq : (box30129_0_gram50_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_0_gram62_run0 := by decide +kernel

private theorem box30129_0_gram62_run : box30129_0_gram50_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_0_gram62_run0 :=
  box30129_0_gram62_run0_eq

private def box30129_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram62_run0 0 0 4 5 (157739010438956) false).map Grid.toRows)
private def box30129_0_gram62_left : Option (Grid 12) := box30129_0_gram62_leftRows.map Grid.ofRows
private theorem box30129_0_gram62_left_eq : splitChild? row30129Orientation.signs box30129_0_gram62_run0 0 0 4 5 (157739010438956) false = box30129_0_gram62_left := by decide +kernel

private def box30129_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram62_run0 0 0 4 5 (157739010438956) true).map Grid.toRows)
private def box30129_0_gram62_right : Option (Grid 12) := box30129_0_gram62_rightRows.map Grid.ofRows
private theorem box30129_0_gram62_right_eq : splitChild? row30129Orientation.signs box30129_0_gram62_run0 0 0 4 5 (157739010438956) true = box30129_0_gram62_right := by decide +kernel

private theorem box30129_0_gram63_run : box30129_0_gram62_left.bind (run row30129Orientation.signs 0 0x0) = box30129_0_gram62_left :=
  run_from_zero row30129Orientation.signs 0 box30129_0_gram62_left

private def box30129_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram62_left 0 0 2 8 (-164815265549648) false).map Grid.toRows)
private def box30129_0_gram63_left : Option (Grid 12) := box30129_0_gram63_leftRows.map Grid.ofRows
private theorem box30129_0_gram63_left_eq : splitChild? row30129Orientation.signs box30129_0_gram62_left 0 0 2 8 (-164815265549648) false = box30129_0_gram63_left := by decide +kernel

private def box30129_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram62_left 0 0 2 8 (-164815265549648) true).map Grid.toRows)
private def box30129_0_gram63_right : Option (Grid 12) := box30129_0_gram63_rightRows.map Grid.ofRows
private theorem box30129_0_gram63_right_eq : splitChild? row30129Orientation.signs box30129_0_gram62_left 0 0 2 8 (-164815265549648) true = box30129_0_gram63_right := by decide +kernel

private def box30129_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram63_left.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_0_gram64_run0 : Option (Grid 12) := box30129_0_gram64_run0Rows.map Grid.ofRows
private theorem box30129_0_gram64_run0_eq : (box30129_0_gram63_left.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_0_gram64_run0 := by decide +kernel

private theorem box30129_0_gram64_run : box30129_0_gram63_left.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_0_gram64_run0 :=
  box30129_0_gram64_run0_eq

def box30129_0_gram64 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_0_gram64_checked : box30129_0_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram63_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram64_run (by decide +kernel)

private def box30129_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram63_right.bind (run row30129Orientation.signs 8 0x865265b886b565828562865286b56582))).map Grid.toRows)
private def box30129_0_gram65_run0 : Option (Grid 12) := box30129_0_gram65_run0Rows.map Grid.ofRows
private theorem box30129_0_gram65_run0_eq : (box30129_0_gram63_right.bind (run row30129Orientation.signs 8 0x865265b886b565828562865286b56582)) = box30129_0_gram65_run0 := by decide +kernel

private theorem box30129_0_gram65_run : box30129_0_gram63_right.bind (run row30129Orientation.signs 8 0x865265b886b565828562865286b56582) = box30129_0_gram65_run0 :=
  box30129_0_gram65_run0_eq

def box30129_0_gram65 : Tree 12 := .close 8 0x865265b886b565828562865286b56582
private theorem box30129_0_gram65_checked : box30129_0_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram63_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram65_run (by decide +kernel)

def box30129_0_gram63 : Tree 12 := .split 0 0x0 2 8 (-164815265549648) box30129_0_gram64 box30129_0_gram65
private theorem box30129_0_gram63_checked : box30129_0_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram62_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram63_run box30129_0_gram63_left_eq box30129_0_gram63_right_eq box30129_0_gram64_checked box30129_0_gram65_checked

private theorem box30129_0_gram66_run : box30129_0_gram62_right.bind (run row30129Orientation.signs 0 0x0) = box30129_0_gram62_right :=
  run_from_zero row30129Orientation.signs 0 box30129_0_gram62_right

private def box30129_0_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram62_right 0 0 2 8 (-164815265549648) false).map Grid.toRows)
private def box30129_0_gram66_left : Option (Grid 12) := box30129_0_gram66_leftRows.map Grid.ofRows
private theorem box30129_0_gram66_left_eq : splitChild? row30129Orientation.signs box30129_0_gram62_right 0 0 2 8 (-164815265549648) false = box30129_0_gram66_left := by decide +kernel

private def box30129_0_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram62_right 0 0 2 8 (-164815265549648) true).map Grid.toRows)
private def box30129_0_gram66_right : Option (Grid 12) := box30129_0_gram66_rightRows.map Grid.ofRows
private theorem box30129_0_gram66_right_eq : splitChild? row30129Orientation.signs box30129_0_gram62_right 0 0 2 8 (-164815265549648) true = box30129_0_gram66_right := by decide +kernel

private def box30129_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram66_left.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_0_gram67_run0 : Option (Grid 12) := box30129_0_gram67_run0Rows.map Grid.ofRows
private theorem box30129_0_gram67_run0_eq : (box30129_0_gram66_left.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_0_gram67_run0 := by decide +kernel

private theorem box30129_0_gram67_run : box30129_0_gram66_left.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_0_gram67_run0 :=
  box30129_0_gram67_run0_eq

def box30129_0_gram67 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_0_gram67_checked : box30129_0_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram66_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram67_run (by decide +kernel)

private def box30129_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram66_right.bind (run row30129Orientation.signs 8 0x865265b886b565828562865286b56582))).map Grid.toRows)
private def box30129_0_gram68_run0 : Option (Grid 12) := box30129_0_gram68_run0Rows.map Grid.ofRows
private theorem box30129_0_gram68_run0_eq : (box30129_0_gram66_right.bind (run row30129Orientation.signs 8 0x865265b886b565828562865286b56582)) = box30129_0_gram68_run0 := by decide +kernel

private theorem box30129_0_gram68_run : box30129_0_gram66_right.bind (run row30129Orientation.signs 8 0x865265b886b565828562865286b56582) = box30129_0_gram68_run0 :=
  box30129_0_gram68_run0_eq

def box30129_0_gram68 : Tree 12 := .close 8 0x865265b886b565828562865286b56582
private theorem box30129_0_gram68_checked : box30129_0_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram66_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram68_run (by decide +kernel)

def box30129_0_gram66 : Tree 12 := .split 0 0x0 2 8 (-164815265549648) box30129_0_gram67 box30129_0_gram68
private theorem box30129_0_gram66_checked : box30129_0_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram62_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram66_run box30129_0_gram66_left_eq box30129_0_gram66_right_eq box30129_0_gram67_checked box30129_0_gram68_checked

def box30129_0_gram62 : Tree 12 := .split 1 0x8652 4 5 (157739010438956) box30129_0_gram63 box30129_0_gram66
private theorem box30129_0_gram62_checked : box30129_0_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram50_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram62_run box30129_0_gram62_left_eq box30129_0_gram62_right_eq box30129_0_gram63_checked box30129_0_gram66_checked

def box30129_0_gram50 : Tree 12 := .split 0 0x0 5 8 (-78516463634980) box30129_0_gram51 box30129_0_gram62
private theorem box30129_0_gram50_checked : box30129_0_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram49_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram50_run box30129_0_gram50_left_eq box30129_0_gram50_right_eq box30129_0_gram51_checked box30129_0_gram62_checked

private theorem box30129_0_gram69_run : box30129_0_gram49_right.bind (run row30129Orientation.signs 0 0x0) = box30129_0_gram49_right :=
  run_from_zero row30129Orientation.signs 0 box30129_0_gram49_right

private def box30129_0_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram49_right 0 0 5 8 (-78516463634980) false).map Grid.toRows)
private def box30129_0_gram69_left : Option (Grid 12) := box30129_0_gram69_leftRows.map Grid.ofRows
private theorem box30129_0_gram69_left_eq : splitChild? row30129Orientation.signs box30129_0_gram49_right 0 0 5 8 (-78516463634980) false = box30129_0_gram69_left := by decide +kernel

private def box30129_0_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram49_right 0 0 5 8 (-78516463634980) true).map Grid.toRows)
private def box30129_0_gram69_right : Option (Grid 12) := box30129_0_gram69_rightRows.map Grid.ofRows
private theorem box30129_0_gram69_right_eq : splitChild? row30129Orientation.signs box30129_0_gram49_right 0 0 5 8 (-78516463634980) true = box30129_0_gram69_right := by decide +kernel

private def box30129_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram69_left.bind (run row30129Orientation.signs 4 0xb2a521a5b485a285))).map Grid.toRows)
private def box30129_0_gram70_run0 : Option (Grid 12) := box30129_0_gram70_run0Rows.map Grid.ofRows
private theorem box30129_0_gram70_run0_eq : (box30129_0_gram69_left.bind (run row30129Orientation.signs 4 0xb2a521a5b485a285)) = box30129_0_gram70_run0 := by decide +kernel

private theorem box30129_0_gram70_run : box30129_0_gram69_left.bind (run row30129Orientation.signs 4 0xb2a521a5b485a285) = box30129_0_gram70_run0 :=
  box30129_0_gram70_run0_eq

private def box30129_0_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram70_run0 0 0 2 8 (-86131158558051) false).map Grid.toRows)
private def box30129_0_gram70_left : Option (Grid 12) := box30129_0_gram70_leftRows.map Grid.ofRows
private theorem box30129_0_gram70_left_eq : splitChild? row30129Orientation.signs box30129_0_gram70_run0 0 0 2 8 (-86131158558051) false = box30129_0_gram70_left := by decide +kernel

private def box30129_0_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram70_run0 0 0 2 8 (-86131158558051) true).map Grid.toRows)
private def box30129_0_gram70_right : Option (Grid 12) := box30129_0_gram70_rightRows.map Grid.ofRows
private theorem box30129_0_gram70_right_eq : splitChild? row30129Orientation.signs box30129_0_gram70_run0 0 0 2 8 (-86131158558051) true = box30129_0_gram70_right := by decide +kernel

private def box30129_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram70_left.bind (run row30129Orientation.signs 1 0x42b8))).map Grid.toRows)
private def box30129_0_gram71_run0 : Option (Grid 12) := box30129_0_gram71_run0Rows.map Grid.ofRows
private theorem box30129_0_gram71_run0_eq : (box30129_0_gram70_left.bind (run row30129Orientation.signs 1 0x42b8)) = box30129_0_gram71_run0 := by decide +kernel

private theorem box30129_0_gram71_run : box30129_0_gram70_left.bind (run row30129Orientation.signs 1 0x42b8) = box30129_0_gram71_run0 :=
  box30129_0_gram71_run0_eq

private def box30129_0_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram71_run0 0 0 4 5 (148464086662799) false).map Grid.toRows)
private def box30129_0_gram71_left : Option (Grid 12) := box30129_0_gram71_leftRows.map Grid.ofRows
private theorem box30129_0_gram71_left_eq : splitChild? row30129Orientation.signs box30129_0_gram71_run0 0 0 4 5 (148464086662799) false = box30129_0_gram71_left := by decide +kernel

private def box30129_0_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram71_run0 0 0 4 5 (148464086662799) true).map Grid.toRows)
private def box30129_0_gram71_right : Option (Grid 12) := box30129_0_gram71_rightRows.map Grid.ofRows
private theorem box30129_0_gram71_right_eq : splitChild? row30129Orientation.signs box30129_0_gram71_run0 0 0 4 5 (148464086662799) true = box30129_0_gram71_right := by decide +kernel

private def box30129_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram71_left.bind (run row30129Orientation.signs 29 0xb842425142b8b498b265215465829842854242b8b26586b26582b562b28486b2425142b82198b2849842425181b5b294b1942194985491544251))).map Grid.toRows)
private def box30129_0_gram72_run0 : Option (Grid 12) := box30129_0_gram72_run0Rows.map Grid.ofRows
private theorem box30129_0_gram72_run0_eq : (box30129_0_gram71_left.bind (run row30129Orientation.signs 29 0xb842425142b8b498b265215465829842854242b8b26586b26582b562b28486b2425142b82198b2849842425181b5b294b1942194985491544251)) = box30129_0_gram72_run0 := by decide +kernel

private theorem box30129_0_gram72_run : box30129_0_gram71_left.bind (run row30129Orientation.signs 29 0xb842425142b8b498b265215465829842854242b8b26586b26582b562b28486b2425142b82198b2849842425181b5b294b1942194985491544251) = box30129_0_gram72_run0 :=
  box30129_0_gram72_run0_eq

def box30129_0_gram72 : Tree 12 := .close 29 0xb842425142b8b498b265215465829842854242b8b26586b26582b562b28486b2425142b82198b2849842425181b5b294b1942194985491544251
private theorem box30129_0_gram72_checked : box30129_0_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram71_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram72_run (by decide +kernel)

private def box30129_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram71_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_0_gram73_run0 : Option (Grid 12) := box30129_0_gram73_run0Rows.map Grid.ofRows
private theorem box30129_0_gram73_run0_eq : (box30129_0_gram71_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_0_gram73_run0 := by decide +kernel

private theorem box30129_0_gram73_run : box30129_0_gram71_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_0_gram73_run0 :=
  box30129_0_gram73_run0_eq

def box30129_0_gram73 : Tree 12 := .close 1 0x8054
private theorem box30129_0_gram73_checked : box30129_0_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram71_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram73_run (by decide +kernel)

def box30129_0_gram71 : Tree 12 := .split 1 0x42b8 4 5 (148464086662799) box30129_0_gram72 box30129_0_gram73
private theorem box30129_0_gram71_checked : box30129_0_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram70_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram71_run box30129_0_gram71_left_eq box30129_0_gram71_right_eq box30129_0_gram72_checked box30129_0_gram73_checked

private def box30129_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram70_right.bind (run row30129Orientation.signs 4 0x21a5a28542859852))).map Grid.toRows)
private def box30129_0_gram74_run0 : Option (Grid 12) := box30129_0_gram74_run0Rows.map Grid.ofRows
private theorem box30129_0_gram74_run0_eq : (box30129_0_gram70_right.bind (run row30129Orientation.signs 4 0x21a5a28542859852)) = box30129_0_gram74_run0 := by decide +kernel

private theorem box30129_0_gram74_run : box30129_0_gram70_right.bind (run row30129Orientation.signs 4 0x21a5a28542859852) = box30129_0_gram74_run0 :=
  box30129_0_gram74_run0_eq

private def box30129_0_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram74_run0 0 0 4 5 (148464086662799) false).map Grid.toRows)
private def box30129_0_gram74_left : Option (Grid 12) := box30129_0_gram74_leftRows.map Grid.ofRows
private theorem box30129_0_gram74_left_eq : splitChild? row30129Orientation.signs box30129_0_gram74_run0 0 0 4 5 (148464086662799) false = box30129_0_gram74_left := by decide +kernel

private def box30129_0_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram74_run0 0 0 4 5 (148464086662799) true).map Grid.toRows)
private def box30129_0_gram74_right : Option (Grid 12) := box30129_0_gram74_rightRows.map Grid.ofRows
private theorem box30129_0_gram74_right_eq : splitChild? row30129Orientation.signs box30129_0_gram74_run0 0 0 4 5 (148464086662799) true = box30129_0_gram74_right := by decide +kernel

private def box30129_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram74_left.bind (run row30129Orientation.signs 11 0xb9849842425142b8219881b5b285b194915485424251))).map Grid.toRows)
private def box30129_0_gram75_run0 : Option (Grid 12) := box30129_0_gram75_run0Rows.map Grid.ofRows
private theorem box30129_0_gram75_run0_eq : (box30129_0_gram74_left.bind (run row30129Orientation.signs 11 0xb9849842425142b8219881b5b285b194915485424251)) = box30129_0_gram75_run0 := by decide +kernel

private theorem box30129_0_gram75_run : box30129_0_gram74_left.bind (run row30129Orientation.signs 11 0xb9849842425142b8219881b5b285b194915485424251) = box30129_0_gram75_run0 :=
  box30129_0_gram75_run0_eq

def box30129_0_gram75 : Tree 12 := .close 11 0xb9849842425142b8219881b5b285b194915485424251
private theorem box30129_0_gram75_checked : box30129_0_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram74_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram75_run (by decide +kernel)

private def box30129_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram74_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_0_gram76_run0 : Option (Grid 12) := box30129_0_gram76_run0Rows.map Grid.ofRows
private theorem box30129_0_gram76_run0_eq : (box30129_0_gram74_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_0_gram76_run0 := by decide +kernel

private theorem box30129_0_gram76_run : box30129_0_gram74_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_0_gram76_run0 :=
  box30129_0_gram76_run0_eq

def box30129_0_gram76 : Tree 12 := .close 1 0x8054
private theorem box30129_0_gram76_checked : box30129_0_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram74_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram76_run (by decide +kernel)

def box30129_0_gram74 : Tree 12 := .split 4 0x21a5a28542859852 4 5 (148464086662799) box30129_0_gram75 box30129_0_gram76
private theorem box30129_0_gram74_checked : box30129_0_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram70_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram74_run box30129_0_gram74_left_eq box30129_0_gram74_right_eq box30129_0_gram75_checked box30129_0_gram76_checked

def box30129_0_gram70 : Tree 12 := .split 4 0xb2a521a5b485a285 2 8 (-86131158558051) box30129_0_gram71 box30129_0_gram74
private theorem box30129_0_gram70_checked : box30129_0_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram69_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram70_run box30129_0_gram70_left_eq box30129_0_gram70_right_eq box30129_0_gram71_checked box30129_0_gram74_checked

private theorem box30129_0_gram77_run : box30129_0_gram69_right.bind (run row30129Orientation.signs 0 0x0) = box30129_0_gram69_right :=
  run_from_zero row30129Orientation.signs 0 box30129_0_gram69_right

private def box30129_0_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram69_right 0 0 4 5 (157739010438956) false).map Grid.toRows)
private def box30129_0_gram77_left : Option (Grid 12) := box30129_0_gram77_leftRows.map Grid.ofRows
private theorem box30129_0_gram77_left_eq : splitChild? row30129Orientation.signs box30129_0_gram69_right 0 0 4 5 (157739010438956) false = box30129_0_gram77_left := by decide +kernel

private def box30129_0_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram69_right 0 0 4 5 (157739010438956) true).map Grid.toRows)
private def box30129_0_gram77_right : Option (Grid 12) := box30129_0_gram77_rightRows.map Grid.ofRows
private theorem box30129_0_gram77_right_eq : splitChild? row30129Orientation.signs box30129_0_gram69_right 0 0 4 5 (157739010438956) true = box30129_0_gram77_right := by decide +kernel

private def box30129_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram77_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_0_gram78_run0 : Option (Grid 12) := box30129_0_gram78_run0Rows.map Grid.ofRows
private theorem box30129_0_gram78_run0_eq : (box30129_0_gram77_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_0_gram78_run0 := by decide +kernel

private theorem box30129_0_gram78_run : box30129_0_gram77_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_0_gram78_run0 :=
  box30129_0_gram78_run0_eq

private def box30129_0_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram78_run0 0 0 2 8 (-86131158558051) false).map Grid.toRows)
private def box30129_0_gram78_left : Option (Grid 12) := box30129_0_gram78_leftRows.map Grid.ofRows
private theorem box30129_0_gram78_left_eq : splitChild? row30129Orientation.signs box30129_0_gram78_run0 0 0 2 8 (-86131158558051) false = box30129_0_gram78_left := by decide +kernel

private def box30129_0_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram78_run0 0 0 2 8 (-86131158558051) true).map Grid.toRows)
private def box30129_0_gram78_right : Option (Grid 12) := box30129_0_gram78_rightRows.map Grid.ofRows
private theorem box30129_0_gram78_right_eq : splitChild? row30129Orientation.signs box30129_0_gram78_run0 0 0 2 8 (-86131158558051) true = box30129_0_gram78_right := by decide +kernel

private def box30129_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram78_left.bind (run row30129Orientation.signs 7 0x86b5658286b5658286b565828652))).map Grid.toRows)
private def box30129_0_gram79_run0 : Option (Grid 12) := box30129_0_gram79_run0Rows.map Grid.ofRows
private theorem box30129_0_gram79_run0_eq : (box30129_0_gram78_left.bind (run row30129Orientation.signs 7 0x86b5658286b5658286b565828652)) = box30129_0_gram79_run0 := by decide +kernel

private theorem box30129_0_gram79_run : box30129_0_gram78_left.bind (run row30129Orientation.signs 7 0x86b5658286b5658286b565828652) = box30129_0_gram79_run0 :=
  box30129_0_gram79_run0_eq

private def box30129_0_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram79_run0 0 0 5 8 (-46063170854445) false).map Grid.toRows)
private def box30129_0_gram79_left : Option (Grid 12) := box30129_0_gram79_leftRows.map Grid.ofRows
private theorem box30129_0_gram79_left_eq : splitChild? row30129Orientation.signs box30129_0_gram79_run0 0 0 5 8 (-46063170854445) false = box30129_0_gram79_left := by decide +kernel

private def box30129_0_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram79_run0 0 0 5 8 (-46063170854445) true).map Grid.toRows)
private def box30129_0_gram79_right : Option (Grid 12) := box30129_0_gram79_rightRows.map Grid.ofRows
private theorem box30129_0_gram79_right_eq : splitChild? row30129Orientation.signs box30129_0_gram79_run0 0 0 5 8 (-46063170854445) true = box30129_0_gram79_right := by decide +kernel

private def box30129_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram79_left.bind (run row30129Orientation.signs 32 0x654164b8619886b581a49682b482a482b5628152984296426142425164b842b8b28421546152b451425142b886b5b2652194b1a26582b152425121ba42b886b5ba85b485a485b285a285b185b26598546582))).map Grid.toRows)
private def box30129_0_gram80_run0 : Option (Grid 12) := box30129_0_gram80_run0Rows.map Grid.ofRows
private theorem box30129_0_gram80_run0_eq : (box30129_0_gram79_left.bind (run row30129Orientation.signs 32 0x654164b8619886b581a49682b482a482b5628152984296426142425164b842b8b28421546152b451425142b886b5b2652194b1a26582b152425121ba42b886b5ba85b485a485b285a285b185b26598546582)) = box30129_0_gram80_run0 := by decide +kernel

private def box30129_0_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram80_run0.bind (run row30129Orientation.signs 9 0x654164b8619886b581a49682b482a482b562))).map Grid.toRows)
private def box30129_0_gram80_run32 : Option (Grid 12) := box30129_0_gram80_run32Rows.map Grid.ofRows
private theorem box30129_0_gram80_run32_eq : (box30129_0_gram80_run0.bind (run row30129Orientation.signs 9 0x654164b8619886b581a49682b482a482b562)) = box30129_0_gram80_run32 := by decide +kernel

private theorem box30129_0_gram80_run : box30129_0_gram79_left.bind (run row30129Orientation.signs 41 0x654164b8619886b581a49682b482a482b5628152984296426142425164b842b8b28421546152b451425142b886b5b2652194b1a26582b152425121ba42b886b5ba85b485a485b285a285b185b26598546582) = box30129_0_gram80_run32 :=
  run_from_eq row30129Orientation.signs 32 9 0x654164b8619886b581a49682b482a482b5628152984296426142425164b842b8b28421546152b451425142b886b5b2652194b1a26582b152425121ba42b886b5ba85b485a485b285a285b185b26598546582 box30129_0_gram80_run0_eq (box30129_0_gram80_run32_eq)

def box30129_0_gram80 : Tree 12 := .close 41 0x654164b8619886b581a49682b482a482b5628152984296426142425164b842b8b28421546152b451425142b886b5b2652194b1a26582b152425121ba42b886b5ba85b485a485b285a285b185b26598546582
private theorem box30129_0_gram80_checked : box30129_0_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram79_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram80_run (by decide +kernel)

private def box30129_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram79_right.bind (run row30129Orientation.signs 3 0x865265b88652))).map Grid.toRows)
private def box30129_0_gram81_run0 : Option (Grid 12) := box30129_0_gram81_run0Rows.map Grid.ofRows
private theorem box30129_0_gram81_run0_eq : (box30129_0_gram79_right.bind (run row30129Orientation.signs 3 0x865265b88652)) = box30129_0_gram81_run0 := by decide +kernel

private theorem box30129_0_gram81_run : box30129_0_gram79_right.bind (run row30129Orientation.signs 3 0x865265b88652) = box30129_0_gram81_run0 :=
  box30129_0_gram81_run0_eq

def box30129_0_gram81 : Tree 12 := .close 3 0x865265b88652
private theorem box30129_0_gram81_checked : box30129_0_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram79_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram81_run (by decide +kernel)

def box30129_0_gram79 : Tree 12 := .split 7 0x86b5658286b5658286b565828652 5 8 (-46063170854445) box30129_0_gram80 box30129_0_gram81
private theorem box30129_0_gram79_checked : box30129_0_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram78_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram79_run box30129_0_gram79_left_eq box30129_0_gram79_right_eq box30129_0_gram80_checked box30129_0_gram81_checked

private def box30129_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram78_right.bind (run row30129Orientation.signs 11 0x86b5658286b5b265658286b5658286b5658286b56582))).map Grid.toRows)
private def box30129_0_gram82_run0 : Option (Grid 12) := box30129_0_gram82_run0Rows.map Grid.ofRows
private theorem box30129_0_gram82_run0_eq : (box30129_0_gram78_right.bind (run row30129Orientation.signs 11 0x86b5658286b5b265658286b5658286b5658286b56582)) = box30129_0_gram82_run0 := by decide +kernel

private theorem box30129_0_gram82_run : box30129_0_gram78_right.bind (run row30129Orientation.signs 11 0x86b5658286b5b265658286b5658286b5658286b56582) = box30129_0_gram82_run0 :=
  box30129_0_gram82_run0_eq

private def box30129_0_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram82_run0 0 0 5 8 (-46063170854445) false).map Grid.toRows)
private def box30129_0_gram82_left : Option (Grid 12) := box30129_0_gram82_leftRows.map Grid.ofRows
private theorem box30129_0_gram82_left_eq : splitChild? row30129Orientation.signs box30129_0_gram82_run0 0 0 5 8 (-46063170854445) false = box30129_0_gram82_left := by decide +kernel

private def box30129_0_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram82_run0 0 0 5 8 (-46063170854445) true).map Grid.toRows)
private def box30129_0_gram82_right : Option (Grid 12) := box30129_0_gram82_rightRows.map Grid.ofRows
private theorem box30129_0_gram82_right_eq : splitChild? row30129Orientation.signs box30129_0_gram82_run0 0 0 5 8 (-46063170854445) true = box30129_0_gram82_right := by decide +kernel

private def box30129_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram82_left.bind (run row30129Orientation.signs 14 0xb49898b4b4829842425121ba42b8ba85b485b285a285b2656582b152))).map Grid.toRows)
private def box30129_0_gram83_run0 : Option (Grid 12) := box30129_0_gram83_run0Rows.map Grid.ofRows
private theorem box30129_0_gram83_run0_eq : (box30129_0_gram82_left.bind (run row30129Orientation.signs 14 0xb49898b4b4829842425121ba42b8ba85b485b285a285b2656582b152)) = box30129_0_gram83_run0 := by decide +kernel

private theorem box30129_0_gram83_run : box30129_0_gram82_left.bind (run row30129Orientation.signs 14 0xb49898b4b4829842425121ba42b8ba85b485b285a285b2656582b152) = box30129_0_gram83_run0 :=
  box30129_0_gram83_run0_eq

def box30129_0_gram83 : Tree 12 := .close 14 0xb49898b4b4829842425121ba42b8ba85b485b285a285b2656582b152
private theorem box30129_0_gram83_checked : box30129_0_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram82_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram83_run (by decide +kernel)

private def box30129_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram82_right.bind (run row30129Orientation.signs 7 0x42b8b451b152b265658286b5b285))).map Grid.toRows)
private def box30129_0_gram84_run0 : Option (Grid 12) := box30129_0_gram84_run0Rows.map Grid.ofRows
private theorem box30129_0_gram84_run0_eq : (box30129_0_gram82_right.bind (run row30129Orientation.signs 7 0x42b8b451b152b265658286b5b285)) = box30129_0_gram84_run0 := by decide +kernel

private theorem box30129_0_gram84_run : box30129_0_gram82_right.bind (run row30129Orientation.signs 7 0x42b8b451b152b265658286b5b285) = box30129_0_gram84_run0 :=
  box30129_0_gram84_run0_eq

private def box30129_0_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram84_run0 0 0 4 5 (134529856135711) false).map Grid.toRows)
private def box30129_0_gram84_left : Option (Grid 12) := box30129_0_gram84_leftRows.map Grid.ofRows
private theorem box30129_0_gram84_left_eq : splitChild? row30129Orientation.signs box30129_0_gram84_run0 0 0 4 5 (134529856135711) false = box30129_0_gram84_left := by decide +kernel

private def box30129_0_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram84_run0 0 0 4 5 (134529856135711) true).map Grid.toRows)
private def box30129_0_gram84_right : Option (Grid 12) := box30129_0_gram84_rightRows.map Grid.ofRows
private theorem box30129_0_gram84_right_eq : splitChild? row30129Orientation.signs box30129_0_gram84_run0 0 0 4 5 (134529856135711) true = box30129_0_gram84_right := by decide +kernel

private def box30129_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram84_left.bind (run row30129Orientation.signs 6 0x542142b8b485219491544251))).map Grid.toRows)
private def box30129_0_gram85_run0 : Option (Grid 12) := box30129_0_gram85_run0Rows.map Grid.ofRows
private theorem box30129_0_gram85_run0_eq : (box30129_0_gram84_left.bind (run row30129Orientation.signs 6 0x542142b8b485219491544251)) = box30129_0_gram85_run0 := by decide +kernel

private theorem box30129_0_gram85_run : box30129_0_gram84_left.bind (run row30129Orientation.signs 6 0x542142b8b485219491544251) = box30129_0_gram85_run0 :=
  box30129_0_gram85_run0_eq

def box30129_0_gram85 : Tree 12 := .close 6 0x542142b8b485219491544251
private theorem box30129_0_gram85_checked : box30129_0_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram84_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram85_run (by decide +kernel)

private def box30129_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram84_right.bind (run row30129Orientation.signs 9 0x425142b8218581a421949154b451a4514251))).map Grid.toRows)
private def box30129_0_gram86_run0 : Option (Grid 12) := box30129_0_gram86_run0Rows.map Grid.ofRows
private theorem box30129_0_gram86_run0_eq : (box30129_0_gram84_right.bind (run row30129Orientation.signs 9 0x425142b8218581a421949154b451a4514251)) = box30129_0_gram86_run0 := by decide +kernel

private theorem box30129_0_gram86_run : box30129_0_gram84_right.bind (run row30129Orientation.signs 9 0x425142b8218581a421949154b451a4514251) = box30129_0_gram86_run0 :=
  box30129_0_gram86_run0_eq

def box30129_0_gram86 : Tree 12 := .close 9 0x425142b8218581a421949154b451a4514251
private theorem box30129_0_gram86_checked : box30129_0_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram84_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram86_run (by decide +kernel)

def box30129_0_gram84 : Tree 12 := .split 7 0x42b8b451b152b265658286b5b285 4 5 (134529856135711) box30129_0_gram85 box30129_0_gram86
private theorem box30129_0_gram84_checked : box30129_0_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram82_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram84_run box30129_0_gram84_left_eq box30129_0_gram84_right_eq box30129_0_gram85_checked box30129_0_gram86_checked

def box30129_0_gram82 : Tree 12 := .split 11 0x86b5658286b5b265658286b5658286b5658286b56582 5 8 (-46063170854445) box30129_0_gram83 box30129_0_gram84
private theorem box30129_0_gram82_checked : box30129_0_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram78_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram82_run box30129_0_gram82_left_eq box30129_0_gram82_right_eq box30129_0_gram83_checked box30129_0_gram84_checked

def box30129_0_gram78 : Tree 12 := .split 2 0xb1949154 2 8 (-86131158558051) box30129_0_gram79 box30129_0_gram82
private theorem box30129_0_gram78_checked : box30129_0_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram77_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram78_run box30129_0_gram78_left_eq box30129_0_gram78_right_eq box30129_0_gram79_checked box30129_0_gram82_checked

private def box30129_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram77_right.bind (run row30129Orientation.signs 17 0x42515041215040515041405150414051504187a475a481a471a49154a45140515041))).map Grid.toRows)
private def box30129_0_gram87_run0 : Option (Grid 12) := box30129_0_gram87_run0Rows.map Grid.ofRows
private theorem box30129_0_gram87_run0_eq : (box30129_0_gram77_right.bind (run row30129Orientation.signs 17 0x42515041215040515041405150414051504187a475a481a471a49154a45140515041)) = box30129_0_gram87_run0 := by decide +kernel

private theorem box30129_0_gram87_run : box30129_0_gram77_right.bind (run row30129Orientation.signs 17 0x42515041215040515041405150414051504187a475a481a471a49154a45140515041) = box30129_0_gram87_run0 :=
  box30129_0_gram87_run0_eq

private def box30129_0_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram87_run0 0 0 2 8 (-86131158558051) false).map Grid.toRows)
private def box30129_0_gram87_left : Option (Grid 12) := box30129_0_gram87_leftRows.map Grid.ofRows
private theorem box30129_0_gram87_left_eq : splitChild? row30129Orientation.signs box30129_0_gram87_run0 0 0 2 8 (-86131158558051) false = box30129_0_gram87_left := by decide +kernel

private def box30129_0_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram87_run0 0 0 2 8 (-86131158558051) true).map Grid.toRows)
private def box30129_0_gram87_right : Option (Grid 12) := box30129_0_gram87_rightRows.map Grid.ofRows
private theorem box30129_0_gram87_right_eq : splitChild? row30129Orientation.signs box30129_0_gram87_run0 0 0 2 8 (-86131158558051) true = box30129_0_gram87_right := by decide +kernel

private def box30129_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram87_left.bind (run row30129Orientation.signs 8 0x86b5658286b5658286b5658286528052))).map Grid.toRows)
private def box30129_0_gram88_run0 : Option (Grid 12) := box30129_0_gram88_run0Rows.map Grid.ofRows
private theorem box30129_0_gram88_run0_eq : (box30129_0_gram87_left.bind (run row30129Orientation.signs 8 0x86b5658286b5658286b5658286528052)) = box30129_0_gram88_run0 := by decide +kernel

private theorem box30129_0_gram88_run : box30129_0_gram87_left.bind (run row30129Orientation.signs 8 0x86b5658286b5658286b5658286528052) = box30129_0_gram88_run0 :=
  box30129_0_gram88_run0_eq

private def box30129_0_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram88_run0 0 0 5 8 (-46063170854445) false).map Grid.toRows)
private def box30129_0_gram88_left : Option (Grid 12) := box30129_0_gram88_leftRows.map Grid.ofRows
private theorem box30129_0_gram88_left_eq : splitChild? row30129Orientation.signs box30129_0_gram88_run0 0 0 5 8 (-46063170854445) false = box30129_0_gram88_left := by decide +kernel

private def box30129_0_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram88_run0 0 0 5 8 (-46063170854445) true).map Grid.toRows)
private def box30129_0_gram88_right : Option (Grid 12) := box30129_0_gram88_rightRows.map Grid.ofRows
private theorem box30129_0_gram88_right_eq : splitChild? row30129Orientation.signs box30129_0_gram88_run0 0 0 5 8 (-46063170854445) true = box30129_0_gram88_right := by decide +kernel

private def box30129_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram88_left.bind (run row30129Orientation.signs 32 0x721070a870a4a074706340626052a0b150b1a0814251a04176a471a421a4b184b0848154b1a2a6826582b0628062a652b15281526052425164b842b82198548686b572a5ba85b485a4856485b285a285b2659184985481546582))).map Grid.toRows)
private def box30129_0_gram89_run0 : Option (Grid 12) := box30129_0_gram89_run0Rows.map Grid.ofRows
private theorem box30129_0_gram89_run0_eq : (box30129_0_gram88_left.bind (run row30129Orientation.signs 32 0x721070a870a4a074706340626052a0b150b1a0814251a04176a471a421a4b184b0848154b1a2a6826582b0628062a652b15281526052425164b842b82198548686b572a5ba85b485a4856485b285a285b2659184985481546582)) = box30129_0_gram89_run0 := by decide +kernel

private def box30129_0_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram89_run0.bind (run row30129Orientation.signs 13 0x721070a870a4a074706340626052a0b150b1a0814251a04176a4))).map Grid.toRows)
private def box30129_0_gram89_run32 : Option (Grid 12) := box30129_0_gram89_run32Rows.map Grid.ofRows
private theorem box30129_0_gram89_run32_eq : (box30129_0_gram89_run0.bind (run row30129Orientation.signs 13 0x721070a870a4a074706340626052a0b150b1a0814251a04176a4)) = box30129_0_gram89_run32 := by decide +kernel

private theorem box30129_0_gram89_run : box30129_0_gram88_left.bind (run row30129Orientation.signs 45 0x721070a870a4a074706340626052a0b150b1a0814251a04176a471a421a4b184b0848154b1a2a6826582b0628062a652b15281526052425164b842b82198548686b572a5ba85b485a4856485b285a285b2659184985481546582) = box30129_0_gram89_run32 :=
  run_from_eq row30129Orientation.signs 32 13 0x721070a870a4a074706340626052a0b150b1a0814251a04176a471a421a4b184b0848154b1a2a6826582b0628062a652b15281526052425164b842b82198548686b572a5ba85b485a4856485b285a285b2659184985481546582 box30129_0_gram89_run0_eq (box30129_0_gram89_run32_eq)

def box30129_0_gram89 : Tree 12 := .close 45 0x721070a870a4a074706340626052a0b150b1a0814251a04176a471a421a4b184b0848154b1a2a6826582b0628062a652b15281526052425164b842b82198548686b572a5ba85b485a4856485b285a285b2659184985481546582
private theorem box30129_0_gram89_checked : box30129_0_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram88_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram89_run (by decide +kernel)

private def box30129_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram88_right.bind (run row30129Orientation.signs 3 0x865265b88652))).map Grid.toRows)
private def box30129_0_gram90_run0 : Option (Grid 12) := box30129_0_gram90_run0Rows.map Grid.ofRows
private theorem box30129_0_gram90_run0_eq : (box30129_0_gram88_right.bind (run row30129Orientation.signs 3 0x865265b88652)) = box30129_0_gram90_run0 := by decide +kernel

private theorem box30129_0_gram90_run : box30129_0_gram88_right.bind (run row30129Orientation.signs 3 0x865265b88652) = box30129_0_gram90_run0 :=
  box30129_0_gram90_run0_eq

def box30129_0_gram90 : Tree 12 := .close 3 0x865265b88652
private theorem box30129_0_gram90_checked : box30129_0_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram88_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram90_run (by decide +kernel)

def box30129_0_gram88 : Tree 12 := .split 8 0x86b5658286b5658286b5658286528052 5 8 (-46063170854445) box30129_0_gram89 box30129_0_gram90
private theorem box30129_0_gram88_checked : box30129_0_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram87_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram88_run box30129_0_gram88_left_eq box30129_0_gram88_right_eq box30129_0_gram89_checked box30129_0_gram90_checked

private def box30129_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram87_right.bind (run row30129Orientation.signs 14 0x86b5658286b5658286b5658286b5658286b5658286b5658286b56582))).map Grid.toRows)
private def box30129_0_gram91_run0 : Option (Grid 12) := box30129_0_gram91_run0Rows.map Grid.ofRows
private theorem box30129_0_gram91_run0_eq : (box30129_0_gram87_right.bind (run row30129Orientation.signs 14 0x86b5658286b5658286b5658286b5658286b5658286b5658286b56582)) = box30129_0_gram91_run0 := by decide +kernel

private theorem box30129_0_gram91_run : box30129_0_gram87_right.bind (run row30129Orientation.signs 14 0x86b5658286b5658286b5658286b5658286b5658286b5658286b56582) = box30129_0_gram91_run0 :=
  box30129_0_gram91_run0_eq

private def box30129_0_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram91_run0 0 0 5 8 (-46063170854445) false).map Grid.toRows)
private def box30129_0_gram91_left : Option (Grid 12) := box30129_0_gram91_leftRows.map Grid.ofRows
private theorem box30129_0_gram91_left_eq : splitChild? row30129Orientation.signs box30129_0_gram91_run0 0 0 5 8 (-46063170854445) false = box30129_0_gram91_left := by decide +kernel

private def box30129_0_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram91_run0 0 0 5 8 (-46063170854445) true).map Grid.toRows)
private def box30129_0_gram91_right : Option (Grid 12) := box30129_0_gram91_rightRows.map Grid.ofRows
private theorem box30129_0_gram91_right_eq : splitChild? row30129Orientation.signs box30129_0_gram91_run0 0 0 5 8 (-46063170854445) true = box30129_0_gram91_right := by decide +kernel

private def box30129_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram91_left.bind (run row30129Orientation.signs 12 0x21a521a4a14242a14251a2412198a485a285428598548154))).map Grid.toRows)
private def box30129_0_gram92_run0 : Option (Grid 12) := box30129_0_gram92_run0Rows.map Grid.ofRows
private theorem box30129_0_gram92_run0_eq : (box30129_0_gram91_left.bind (run row30129Orientation.signs 12 0x21a521a4a14242a14251a2412198a485a285428598548154)) = box30129_0_gram92_run0 := by decide +kernel

private theorem box30129_0_gram92_run : box30129_0_gram91_left.bind (run row30129Orientation.signs 12 0x21a521a4a14242a14251a2412198a485a285428598548154) = box30129_0_gram92_run0 :=
  box30129_0_gram92_run0_eq

def box30129_0_gram92 : Tree 12 := .close 12 0x21a521a4a14242a14251a2412198a485a285428598548154
private theorem box30129_0_gram92_checked : box30129_0_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram91_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram92_run (by decide +kernel)

private def box30129_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram91_right.bind (run row30129Orientation.signs 32 0xa07470636052a0b150b1a071405171a0b085b065b184a08470635082806281528052605250b1a0712150b085b05280525041b184b4514051b18470635082b0628062b1527685608586b5b265658286b5ba85b2856582865281528052))).map Grid.toRows)
private def box30129_0_gram93_run0 : Option (Grid 12) := box30129_0_gram93_run0Rows.map Grid.ofRows
private theorem box30129_0_gram93_run0_eq : (box30129_0_gram91_right.bind (run row30129Orientation.signs 32 0xa07470636052a0b150b1a071405171a0b085b065b184a08470635082806281528052605250b1a0712150b085b05280525041b184b4514051b18470635082b0628062b1527685608586b5b265658286b5ba85b2856582865281528052)) = box30129_0_gram93_run0 := by decide +kernel

private def box30129_0_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram93_run0.bind (run row30129Orientation.signs 14 0xa07470636052a0b150b1a071405171a0b085b065b184a08470635082))).map Grid.toRows)
private def box30129_0_gram93_run32 : Option (Grid 12) := box30129_0_gram93_run32Rows.map Grid.ofRows
private theorem box30129_0_gram93_run32_eq : (box30129_0_gram93_run0.bind (run row30129Orientation.signs 14 0xa07470636052a0b150b1a071405171a0b085b065b184a08470635082)) = box30129_0_gram93_run32 := by decide +kernel

private theorem box30129_0_gram93_run : box30129_0_gram91_right.bind (run row30129Orientation.signs 46 0xa07470636052a0b150b1a071405171a0b085b065b184a08470635082806281528052605250b1a0712150b085b05280525041b184b4514051b18470635082b0628062b1527685608586b5b265658286b5ba85b2856582865281528052) = box30129_0_gram93_run32 :=
  run_from_eq row30129Orientation.signs 32 14 0xa07470636052a0b150b1a071405171a0b085b065b184a08470635082806281528052605250b1a0712150b085b05280525041b184b4514051b18470635082b0628062b1527685608586b5b265658286b5ba85b2856582865281528052 box30129_0_gram93_run0_eq (box30129_0_gram93_run32_eq)

def box30129_0_gram93 : Tree 12 := .close 46 0xa07470636052a0b150b1a071405171a0b085b065b184a08470635082806281528052605250b1a0712150b085b05280525041b184b4514051b18470635082b0628062b1527685608586b5b265658286b5ba85b2856582865281528052
private theorem box30129_0_gram93_checked : box30129_0_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram91_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram93_run (by decide +kernel)

def box30129_0_gram91 : Tree 12 := .split 14 0x86b5658286b5658286b5658286b5658286b5658286b5658286b56582 5 8 (-46063170854445) box30129_0_gram92 box30129_0_gram93
private theorem box30129_0_gram91_checked : box30129_0_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram87_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram91_run box30129_0_gram91_left_eq box30129_0_gram91_right_eq box30129_0_gram92_checked box30129_0_gram93_checked

def box30129_0_gram87 : Tree 12 := .split 17 0x42515041215040515041405150414051504187a475a481a471a49154a45140515041 2 8 (-86131158558051) box30129_0_gram88 box30129_0_gram91
private theorem box30129_0_gram87_checked : box30129_0_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram77_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram87_run box30129_0_gram87_left_eq box30129_0_gram87_right_eq box30129_0_gram88_checked box30129_0_gram91_checked

def box30129_0_gram77 : Tree 12 := .split 0 0x0 4 5 (157739010438956) box30129_0_gram78 box30129_0_gram87
private theorem box30129_0_gram77_checked : box30129_0_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram69_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram77_run box30129_0_gram77_left_eq box30129_0_gram77_right_eq box30129_0_gram78_checked box30129_0_gram87_checked

def box30129_0_gram69 : Tree 12 := .split 0 0x0 5 8 (-78516463634980) box30129_0_gram70 box30129_0_gram77
private theorem box30129_0_gram69_checked : box30129_0_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram49_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram69_run box30129_0_gram69_left_eq box30129_0_gram69_right_eq box30129_0_gram70_checked box30129_0_gram77_checked

def box30129_0_gram49 : Tree 12 := .split 2 0xb4855041 2 8 (-125473212053849) box30129_0_gram50 box30129_0_gram69
theorem box30129_0_gram49_checked : box30129_0_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram49_run box30129_0_gram49_left_eq box30129_0_gram49_right_eq box30129_0_gram50_checked box30129_0_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
