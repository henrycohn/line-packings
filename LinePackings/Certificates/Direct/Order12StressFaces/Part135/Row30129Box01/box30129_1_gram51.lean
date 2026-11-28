module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box01.Bounds

/-! # Gram checks for row 30129 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041))).map Grid.toRows)
private def box30129_1_gram51_run0 : Option (Grid 12) := box30129_1_gram51_run0Rows.map Grid.ofRows
private theorem box30129_1_gram51_run0_eq : (box30129_1_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041)) = box30129_1_gram51_run0 := by decide +kernel

private theorem box30129_1_gram51_run : box30129_1_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041) = box30129_1_gram51_run0 :=
  box30129_1_gram51_run0_eq

private def box30129_1_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram51_run0 0 0 2 8 (-126506814609016) false).map Grid.toRows)
private def box30129_1_gram51_left : Option (Grid 12) := box30129_1_gram51_leftRows.map Grid.ofRows
private theorem box30129_1_gram51_left_eq : splitChild? row30129Orientation.signs box30129_1_gram51_run0 0 0 2 8 (-126506814609016) false = box30129_1_gram51_left := by decide +kernel

private def box30129_1_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram51_run0 0 0 2 8 (-126506814609016) true).map Grid.toRows)
private def box30129_1_gram51_right : Option (Grid 12) := box30129_1_gram51_rightRows.map Grid.ofRows
private theorem box30129_1_gram51_right_eq : splitChild? row30129Orientation.signs box30129_1_gram51_run0 0 0 2 8 (-126506814609016) true = box30129_1_gram51_right := by decide +kernel

private theorem box30129_1_gram52_run : box30129_1_gram51_left.bind (run row30129Orientation.signs 0 0x0) = box30129_1_gram51_left :=
  run_from_zero row30129Orientation.signs 0 box30129_1_gram51_left

private def box30129_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram51_left 0 0 5 8 (-79141623271361) false).map Grid.toRows)
private def box30129_1_gram52_left : Option (Grid 12) := box30129_1_gram52_leftRows.map Grid.ofRows
private theorem box30129_1_gram52_left_eq : splitChild? row30129Orientation.signs box30129_1_gram51_left 0 0 5 8 (-79141623271361) false = box30129_1_gram52_left := by decide +kernel

private def box30129_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram51_left 0 0 5 8 (-79141623271361) true).map Grid.toRows)
private def box30129_1_gram52_right : Option (Grid 12) := box30129_1_gram52_rightRows.map Grid.ofRows
private theorem box30129_1_gram52_right_eq : splitChild? row30129Orientation.signs box30129_1_gram51_left 0 0 5 8 (-79141623271361) true = box30129_1_gram52_right := by decide +kernel

private def box30129_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram52_left.bind (run row30129Orientation.signs 1 0xb485))).map Grid.toRows)
private def box30129_1_gram53_run0 : Option (Grid 12) := box30129_1_gram53_run0Rows.map Grid.ofRows
private theorem box30129_1_gram53_run0_eq : (box30129_1_gram52_left.bind (run row30129Orientation.signs 1 0xb485)) = box30129_1_gram53_run0 := by decide +kernel

private theorem box30129_1_gram53_run : box30129_1_gram52_left.bind (run row30129Orientation.signs 1 0xb485) = box30129_1_gram53_run0 :=
  box30129_1_gram53_run0_eq

private def box30129_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram53_run0 0 0 2 8 (-165516784780698) false).map Grid.toRows)
private def box30129_1_gram53_left : Option (Grid 12) := box30129_1_gram53_leftRows.map Grid.ofRows
private theorem box30129_1_gram53_left_eq : splitChild? row30129Orientation.signs box30129_1_gram53_run0 0 0 2 8 (-165516784780698) false = box30129_1_gram53_left := by decide +kernel

private def box30129_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram53_run0 0 0 2 8 (-165516784780698) true).map Grid.toRows)
private def box30129_1_gram53_right : Option (Grid 12) := box30129_1_gram53_rightRows.map Grid.ofRows
private theorem box30129_1_gram53_right_eq : splitChild? row30129Orientation.signs box30129_1_gram53_run0 0 0 2 8 (-165516784780698) true = box30129_1_gram53_right := by decide +kernel

private def box30129_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram53_left.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_1_gram54_run0 : Option (Grid 12) := box30129_1_gram54_run0Rows.map Grid.ofRows
private theorem box30129_1_gram54_run0_eq : (box30129_1_gram53_left.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_1_gram54_run0 := by decide +kernel

private theorem box30129_1_gram54_run : box30129_1_gram53_left.bind (run row30129Orientation.signs 2 0x65828652) = box30129_1_gram54_run0 :=
  box30129_1_gram54_run0_eq

private def box30129_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram54_run0 0 0 4 5 (148197179128053) false).map Grid.toRows)
private def box30129_1_gram54_left : Option (Grid 12) := box30129_1_gram54_leftRows.map Grid.ofRows
private theorem box30129_1_gram54_left_eq : splitChild? row30129Orientation.signs box30129_1_gram54_run0 0 0 4 5 (148197179128053) false = box30129_1_gram54_left := by decide +kernel

private def box30129_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram54_run0 0 0 4 5 (148197179128053) true).map Grid.toRows)
private def box30129_1_gram54_right : Option (Grid 12) := box30129_1_gram54_rightRows.map Grid.ofRows
private theorem box30129_1_gram54_right_eq : splitChild? row30129Orientation.signs box30129_1_gram54_run0 0 0 4 5 (148197179128053) true = box30129_1_gram54_right := by decide +kernel

private theorem box30129_1_gram55_run : box30129_1_gram54_left.bind (run row30129Orientation.signs 0 0x0) = box30129_1_gram54_left :=
  run_from_zero row30129Orientation.signs 0 box30129_1_gram54_left

private def box30129_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram54_left 0 0 5 8 (-109204936526827) false).map Grid.toRows)
private def box30129_1_gram55_left : Option (Grid 12) := box30129_1_gram55_leftRows.map Grid.ofRows
private theorem box30129_1_gram55_left_eq : splitChild? row30129Orientation.signs box30129_1_gram54_left 0 0 5 8 (-109204936526827) false = box30129_1_gram55_left := by decide +kernel

private def box30129_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram54_left 0 0 5 8 (-109204936526827) true).map Grid.toRows)
private def box30129_1_gram55_right : Option (Grid 12) := box30129_1_gram55_rightRows.map Grid.ofRows
private theorem box30129_1_gram55_right_eq : splitChild? row30129Orientation.signs box30129_1_gram54_left 0 0 5 8 (-109204936526827) true = box30129_1_gram55_right := by decide +kernel

private def box30129_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram55_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_1_gram56_run0 : Option (Grid 12) := box30129_1_gram56_run0Rows.map Grid.ofRows
private theorem box30129_1_gram56_run0_eq : (box30129_1_gram55_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_1_gram56_run0 := by decide +kernel

private theorem box30129_1_gram56_run : box30129_1_gram55_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_1_gram56_run0 :=
  box30129_1_gram56_run0_eq

def box30129_1_gram56 : Tree 12 := .close 1 0x8054
private theorem box30129_1_gram56_checked : box30129_1_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram55_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram56_run (by decide +kernel)

private def box30129_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram55_right.bind (run row30129Orientation.signs 9 0x865265b886b56582865265b886b565828652))).map Grid.toRows)
private def box30129_1_gram57_run0 : Option (Grid 12) := box30129_1_gram57_run0Rows.map Grid.ofRows
private theorem box30129_1_gram57_run0_eq : (box30129_1_gram55_right.bind (run row30129Orientation.signs 9 0x865265b886b56582865265b886b565828652)) = box30129_1_gram57_run0 := by decide +kernel

private theorem box30129_1_gram57_run : box30129_1_gram55_right.bind (run row30129Orientation.signs 9 0x865265b886b56582865265b886b565828652) = box30129_1_gram57_run0 :=
  box30129_1_gram57_run0_eq

def box30129_1_gram57 : Tree 12 := .close 9 0x865265b886b56582865265b886b565828652
private theorem box30129_1_gram57_checked : box30129_1_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram55_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram57_run (by decide +kernel)

def box30129_1_gram55 : Tree 12 := .split 0 0x0 5 8 (-109204936526827) box30129_1_gram56 box30129_1_gram57
private theorem box30129_1_gram55_checked : box30129_1_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram54_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram55_run box30129_1_gram55_left_eq box30129_1_gram55_right_eq box30129_1_gram56_checked box30129_1_gram57_checked

private def box30129_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram54_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_1_gram58_run0 : Option (Grid 12) := box30129_1_gram58_run0Rows.map Grid.ofRows
private theorem box30129_1_gram58_run0_eq : (box30129_1_gram54_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_1_gram58_run0 := by decide +kernel

private theorem box30129_1_gram58_run : box30129_1_gram54_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_1_gram58_run0 :=
  box30129_1_gram58_run0_eq

def box30129_1_gram58 : Tree 12 := .close 1 0x8054
private theorem box30129_1_gram58_checked : box30129_1_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram54_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram58_run (by decide +kernel)

def box30129_1_gram54 : Tree 12 := .split 2 0x65828652 4 5 (148197179128053) box30129_1_gram55 box30129_1_gram58
private theorem box30129_1_gram54_checked : box30129_1_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram53_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram54_run box30129_1_gram54_left_eq box30129_1_gram54_right_eq box30129_1_gram55_checked box30129_1_gram58_checked

private def box30129_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram53_right.bind (run row30129Orientation.signs 3 0x42b8b2656582))).map Grid.toRows)
private def box30129_1_gram59_run0 : Option (Grid 12) := box30129_1_gram59_run0Rows.map Grid.ofRows
private theorem box30129_1_gram59_run0_eq : (box30129_1_gram53_right.bind (run row30129Orientation.signs 3 0x42b8b2656582)) = box30129_1_gram59_run0 := by decide +kernel

private theorem box30129_1_gram59_run : box30129_1_gram53_right.bind (run row30129Orientation.signs 3 0x42b8b2656582) = box30129_1_gram59_run0 :=
  box30129_1_gram59_run0_eq

private def box30129_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram59_run0 0 0 4 5 (148197179128053) false).map Grid.toRows)
private def box30129_1_gram59_left : Option (Grid 12) := box30129_1_gram59_leftRows.map Grid.ofRows
private theorem box30129_1_gram59_left_eq : splitChild? row30129Orientation.signs box30129_1_gram59_run0 0 0 4 5 (148197179128053) false = box30129_1_gram59_left := by decide +kernel

private def box30129_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram59_run0 0 0 4 5 (148197179128053) true).map Grid.toRows)
private def box30129_1_gram59_right : Option (Grid 12) := box30129_1_gram59_rightRows.map Grid.ofRows
private theorem box30129_1_gram59_right_eq : splitChild? row30129Orientation.signs box30129_1_gram59_run0 0 0 4 5 (148197179128053) true = box30129_1_gram59_right := by decide +kernel

private def box30129_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram59_left.bind (run row30129Orientation.signs 11 0xb29442b8b294425142b8b29421944251b19421949154))).map Grid.toRows)
private def box30129_1_gram60_run0 : Option (Grid 12) := box30129_1_gram60_run0Rows.map Grid.ofRows
private theorem box30129_1_gram60_run0_eq : (box30129_1_gram59_left.bind (run row30129Orientation.signs 11 0xb29442b8b294425142b8b29421944251b19421949154)) = box30129_1_gram60_run0 := by decide +kernel

private theorem box30129_1_gram60_run : box30129_1_gram59_left.bind (run row30129Orientation.signs 11 0xb29442b8b294425142b8b29421944251b19421949154) = box30129_1_gram60_run0 :=
  box30129_1_gram60_run0_eq

private def box30129_1_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram60_run0 0 0 5 8 (-109204936526827) false).map Grid.toRows)
private def box30129_1_gram60_left : Option (Grid 12) := box30129_1_gram60_leftRows.map Grid.ofRows
private theorem box30129_1_gram60_left_eq : splitChild? row30129Orientation.signs box30129_1_gram60_run0 0 0 5 8 (-109204936526827) false = box30129_1_gram60_left := by decide +kernel

private def box30129_1_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram60_run0 0 0 5 8 (-109204936526827) true).map Grid.toRows)
private def box30129_1_gram60_right : Option (Grid 12) := box30129_1_gram60_rightRows.map Grid.ofRows
private theorem box30129_1_gram60_right_eq : splitChild? row30129Orientation.signs box30129_1_gram60_run0 0 0 5 8 (-109204936526827) true = box30129_1_gram60_right := by decide +kernel

private def box30129_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram60_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_1_gram61_run0 : Option (Grid 12) := box30129_1_gram61_run0Rows.map Grid.ofRows
private theorem box30129_1_gram61_run0_eq : (box30129_1_gram60_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_1_gram61_run0 := by decide +kernel

private theorem box30129_1_gram61_run : box30129_1_gram60_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_1_gram61_run0 :=
  box30129_1_gram61_run0_eq

def box30129_1_gram61 : Tree 12 := .close 1 0x8054
private theorem box30129_1_gram61_checked : box30129_1_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram60_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram61_run (by decide +kernel)

private def box30129_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram60_right.bind (run row30129Orientation.signs 32 0x5461645165416450612021ba64b886b560b5b265a265b054b0624062b0526052a6b140515041b294b1a265824062615264b842b886b5a6856485b2656054658261425042405164b842b886b56485b265b29465825042425121ba42b8a6b586b5ba85a285b26565828652))).map Grid.toRows)
private def box30129_1_gram62_run0 : Option (Grid 12) := box30129_1_gram62_run0Rows.map Grid.ofRows
private theorem box30129_1_gram62_run0_eq : (box30129_1_gram60_right.bind (run row30129Orientation.signs 32 0x5461645165416450612021ba64b886b560b5b265a265b054b0624062b0526052a6b140515041b294b1a265824062615264b842b886b5a6856485b2656054658261425042405164b842b886b56485b265b29465825042425121ba42b8a6b586b5ba85a285b26565828652)) = box30129_1_gram62_run0 := by decide +kernel

private def box30129_1_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram62_run0.bind (run row30129Orientation.signs 21 0x5461645165416450612021ba64b886b560b5b265a265b054b0624062b0526052a6b140515041b294b1a2))).map Grid.toRows)
private def box30129_1_gram62_run32 : Option (Grid 12) := box30129_1_gram62_run32Rows.map Grid.ofRows
private theorem box30129_1_gram62_run32_eq : (box30129_1_gram62_run0.bind (run row30129Orientation.signs 21 0x5461645165416450612021ba64b886b560b5b265a265b054b0624062b0526052a6b140515041b294b1a2)) = box30129_1_gram62_run32 := by decide +kernel

private theorem box30129_1_gram62_run : box30129_1_gram60_right.bind (run row30129Orientation.signs 53 0x5461645165416450612021ba64b886b560b5b265a265b054b0624062b0526052a6b140515041b294b1a265824062615264b842b886b5a6856485b2656054658261425042405164b842b886b56485b265b29465825042425121ba42b8a6b586b5ba85a285b26565828652) = box30129_1_gram62_run32 :=
  run_from_eq row30129Orientation.signs 32 21 0x5461645165416450612021ba64b886b560b5b265a265b054b0624062b0526052a6b140515041b294b1a265824062615264b842b886b5a6856485b2656054658261425042405164b842b886b56485b265b29465825042425121ba42b8a6b586b5ba85a285b26565828652 box30129_1_gram62_run0_eq (box30129_1_gram62_run32_eq)

def box30129_1_gram62 : Tree 12 := .close 53 0x5461645165416450612021ba64b886b560b5b265a265b054b0624062b0526052a6b140515041b294b1a265824062615264b842b886b5a6856485b2656054658261425042405164b842b886b56485b265b29465825042425121ba42b8a6b586b5ba85a285b26565828652
private theorem box30129_1_gram62_checked : box30129_1_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram60_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram62_run (by decide +kernel)

def box30129_1_gram60 : Tree 12 := .split 11 0xb29442b8b294425142b8b29421944251b19421949154 5 8 (-109204936526827) box30129_1_gram61 box30129_1_gram62
private theorem box30129_1_gram60_checked : box30129_1_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram59_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram60_run box30129_1_gram60_left_eq box30129_1_gram60_right_eq box30129_1_gram61_checked box30129_1_gram62_checked

private def box30129_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram59_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_1_gram63_run0 : Option (Grid 12) := box30129_1_gram63_run0Rows.map Grid.ofRows
private theorem box30129_1_gram63_run0_eq : (box30129_1_gram59_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_1_gram63_run0 := by decide +kernel

private theorem box30129_1_gram63_run : box30129_1_gram59_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_1_gram63_run0 :=
  box30129_1_gram63_run0_eq

def box30129_1_gram63 : Tree 12 := .close 1 0x8054
private theorem box30129_1_gram63_checked : box30129_1_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram59_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram63_run (by decide +kernel)

def box30129_1_gram59 : Tree 12 := .split 3 0x42b8b2656582 4 5 (148197179128053) box30129_1_gram60 box30129_1_gram63
private theorem box30129_1_gram59_checked : box30129_1_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram53_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram59_run box30129_1_gram59_left_eq box30129_1_gram59_right_eq box30129_1_gram60_checked box30129_1_gram63_checked

def box30129_1_gram53 : Tree 12 := .split 1 0xb485 2 8 (-165516784780698) box30129_1_gram54 box30129_1_gram59
private theorem box30129_1_gram53_checked : box30129_1_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram52_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram53_run box30129_1_gram53_left_eq box30129_1_gram53_right_eq box30129_1_gram54_checked box30129_1_gram59_checked

private def box30129_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram52_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_1_gram64_run0 : Option (Grid 12) := box30129_1_gram64_run0Rows.map Grid.ofRows
private theorem box30129_1_gram64_run0_eq : (box30129_1_gram52_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_1_gram64_run0 := by decide +kernel

private theorem box30129_1_gram64_run : box30129_1_gram52_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_1_gram64_run0 :=
  box30129_1_gram64_run0_eq

private def box30129_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram64_run0 0 0 4 5 (158265958901298) false).map Grid.toRows)
private def box30129_1_gram64_left : Option (Grid 12) := box30129_1_gram64_leftRows.map Grid.ofRows
private theorem box30129_1_gram64_left_eq : splitChild? row30129Orientation.signs box30129_1_gram64_run0 0 0 4 5 (158265958901298) false = box30129_1_gram64_left := by decide +kernel

private def box30129_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram64_run0 0 0 4 5 (158265958901298) true).map Grid.toRows)
private def box30129_1_gram64_right : Option (Grid 12) := box30129_1_gram64_rightRows.map Grid.ofRows
private theorem box30129_1_gram64_right_eq : splitChild? row30129Orientation.signs box30129_1_gram64_run0 0 0 4 5 (158265958901298) true = box30129_1_gram64_right := by decide +kernel

private theorem box30129_1_gram65_run : box30129_1_gram64_left.bind (run row30129Orientation.signs 0 0x0) = box30129_1_gram64_left :=
  run_from_zero row30129Orientation.signs 0 box30129_1_gram64_left

private def box30129_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram64_left 0 0 2 8 (-165516784780698) false).map Grid.toRows)
private def box30129_1_gram65_left : Option (Grid 12) := box30129_1_gram65_leftRows.map Grid.ofRows
private theorem box30129_1_gram65_left_eq : splitChild? row30129Orientation.signs box30129_1_gram64_left 0 0 2 8 (-165516784780698) false = box30129_1_gram65_left := by decide +kernel

private def box30129_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram64_left 0 0 2 8 (-165516784780698) true).map Grid.toRows)
private def box30129_1_gram65_right : Option (Grid 12) := box30129_1_gram65_rightRows.map Grid.ofRows
private theorem box30129_1_gram65_right_eq : splitChild? row30129Orientation.signs box30129_1_gram64_left 0 0 2 8 (-165516784780698) true = box30129_1_gram65_right := by decide +kernel

private def box30129_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram65_left.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_1_gram66_run0 : Option (Grid 12) := box30129_1_gram66_run0Rows.map Grid.ofRows
private theorem box30129_1_gram66_run0_eq : (box30129_1_gram65_left.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_1_gram66_run0 := by decide +kernel

private theorem box30129_1_gram66_run : box30129_1_gram65_left.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_1_gram66_run0 :=
  box30129_1_gram66_run0_eq

def box30129_1_gram66 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_1_gram66_checked : box30129_1_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram65_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram66_run (by decide +kernel)

private def box30129_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram65_right.bind (run row30129Orientation.signs 9 0x865265b88562865286b56582856286b56582))).map Grid.toRows)
private def box30129_1_gram67_run0 : Option (Grid 12) := box30129_1_gram67_run0Rows.map Grid.ofRows
private theorem box30129_1_gram67_run0_eq : (box30129_1_gram65_right.bind (run row30129Orientation.signs 9 0x865265b88562865286b56582856286b56582)) = box30129_1_gram67_run0 := by decide +kernel

private theorem box30129_1_gram67_run : box30129_1_gram65_right.bind (run row30129Orientation.signs 9 0x865265b88562865286b56582856286b56582) = box30129_1_gram67_run0 :=
  box30129_1_gram67_run0_eq

def box30129_1_gram67 : Tree 12 := .close 9 0x865265b88562865286b56582856286b56582
private theorem box30129_1_gram67_checked : box30129_1_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram65_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram67_run (by decide +kernel)

def box30129_1_gram65 : Tree 12 := .split 0 0x0 2 8 (-165516784780698) box30129_1_gram66 box30129_1_gram67
private theorem box30129_1_gram65_checked : box30129_1_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram64_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram65_run box30129_1_gram65_left_eq box30129_1_gram65_right_eq box30129_1_gram66_checked box30129_1_gram67_checked

private theorem box30129_1_gram68_run : box30129_1_gram64_right.bind (run row30129Orientation.signs 0 0x0) = box30129_1_gram64_right :=
  run_from_zero row30129Orientation.signs 0 box30129_1_gram64_right

private def box30129_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram64_right 0 0 2 8 (-165516784780698) false).map Grid.toRows)
private def box30129_1_gram68_left : Option (Grid 12) := box30129_1_gram68_leftRows.map Grid.ofRows
private theorem box30129_1_gram68_left_eq : splitChild? row30129Orientation.signs box30129_1_gram64_right 0 0 2 8 (-165516784780698) false = box30129_1_gram68_left := by decide +kernel

private def box30129_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram64_right 0 0 2 8 (-165516784780698) true).map Grid.toRows)
private def box30129_1_gram68_right : Option (Grid 12) := box30129_1_gram68_rightRows.map Grid.ofRows
private theorem box30129_1_gram68_right_eq : splitChild? row30129Orientation.signs box30129_1_gram64_right 0 0 2 8 (-165516784780698) true = box30129_1_gram68_right := by decide +kernel

private def box30129_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram68_left.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_1_gram69_run0 : Option (Grid 12) := box30129_1_gram69_run0Rows.map Grid.ofRows
private theorem box30129_1_gram69_run0_eq : (box30129_1_gram68_left.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_1_gram69_run0 := by decide +kernel

private theorem box30129_1_gram69_run : box30129_1_gram68_left.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_1_gram69_run0 :=
  box30129_1_gram69_run0_eq

def box30129_1_gram69 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_1_gram69_checked : box30129_1_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram68_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram69_run (by decide +kernel)

private def box30129_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram68_right.bind (run row30129Orientation.signs 7 0x8054856286b56582856286b56582))).map Grid.toRows)
private def box30129_1_gram70_run0 : Option (Grid 12) := box30129_1_gram70_run0Rows.map Grid.ofRows
private theorem box30129_1_gram70_run0_eq : (box30129_1_gram68_right.bind (run row30129Orientation.signs 7 0x8054856286b56582856286b56582)) = box30129_1_gram70_run0 := by decide +kernel

private theorem box30129_1_gram70_run : box30129_1_gram68_right.bind (run row30129Orientation.signs 7 0x8054856286b56582856286b56582) = box30129_1_gram70_run0 :=
  box30129_1_gram70_run0_eq

def box30129_1_gram70 : Tree 12 := .close 7 0x8054856286b56582856286b56582
private theorem box30129_1_gram70_checked : box30129_1_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram68_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram70_run (by decide +kernel)

def box30129_1_gram68 : Tree 12 := .split 0 0x0 2 8 (-165516784780698) box30129_1_gram69 box30129_1_gram70
private theorem box30129_1_gram68_checked : box30129_1_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram64_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram68_run box30129_1_gram68_left_eq box30129_1_gram68_right_eq box30129_1_gram69_checked box30129_1_gram70_checked

def box30129_1_gram64 : Tree 12 := .split 1 0x8652 4 5 (158265958901298) box30129_1_gram65 box30129_1_gram68
private theorem box30129_1_gram64_checked : box30129_1_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram52_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram64_run box30129_1_gram64_left_eq box30129_1_gram64_right_eq box30129_1_gram65_checked box30129_1_gram68_checked

def box30129_1_gram52 : Tree 12 := .split 0 0x0 5 8 (-79141623271361) box30129_1_gram53 box30129_1_gram64
private theorem box30129_1_gram52_checked : box30129_1_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram51_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram52_run box30129_1_gram52_left_eq box30129_1_gram52_right_eq box30129_1_gram53_checked box30129_1_gram64_checked

private theorem box30129_1_gram71_run : box30129_1_gram51_right.bind (run row30129Orientation.signs 0 0x0) = box30129_1_gram51_right :=
  run_from_zero row30129Orientation.signs 0 box30129_1_gram51_right

private def box30129_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram51_right 0 0 5 8 (-79141623271361) false).map Grid.toRows)
private def box30129_1_gram71_left : Option (Grid 12) := box30129_1_gram71_leftRows.map Grid.ofRows
private theorem box30129_1_gram71_left_eq : splitChild? row30129Orientation.signs box30129_1_gram51_right 0 0 5 8 (-79141623271361) false = box30129_1_gram71_left := by decide +kernel

private def box30129_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram51_right 0 0 5 8 (-79141623271361) true).map Grid.toRows)
private def box30129_1_gram71_right : Option (Grid 12) := box30129_1_gram71_rightRows.map Grid.ofRows
private theorem box30129_1_gram71_right_eq : splitChild? row30129Orientation.signs box30129_1_gram51_right 0 0 5 8 (-79141623271361) true = box30129_1_gram71_right := by decide +kernel

private def box30129_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram71_left.bind (run row30129Orientation.signs 7 0xb2a521a5a28585ba86b5ba85b485))).map Grid.toRows)
private def box30129_1_gram72_run0 : Option (Grid 12) := box30129_1_gram72_run0Rows.map Grid.ofRows
private theorem box30129_1_gram72_run0_eq : (box30129_1_gram71_left.bind (run row30129Orientation.signs 7 0xb2a521a5a28585ba86b5ba85b485)) = box30129_1_gram72_run0 := by decide +kernel

private theorem box30129_1_gram72_run : box30129_1_gram71_left.bind (run row30129Orientation.signs 7 0xb2a521a5a28585ba86b5ba85b485) = box30129_1_gram72_run0 :=
  box30129_1_gram72_run0_eq

private def box30129_1_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram72_run0 0 0 2 8 (-87496844437334) false).map Grid.toRows)
private def box30129_1_gram72_left : Option (Grid 12) := box30129_1_gram72_leftRows.map Grid.ofRows
private theorem box30129_1_gram72_left_eq : splitChild? row30129Orientation.signs box30129_1_gram72_run0 0 0 2 8 (-87496844437334) false = box30129_1_gram72_left := by decide +kernel

private def box30129_1_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram72_run0 0 0 2 8 (-87496844437334) true).map Grid.toRows)
private def box30129_1_gram72_right : Option (Grid 12) := box30129_1_gram72_rightRows.map Grid.ofRows
private theorem box30129_1_gram72_right_eq : splitChild? row30129Orientation.signs box30129_1_gram72_run0 0 0 2 8 (-87496844437334) true = box30129_1_gram72_right := by decide +kernel

private def box30129_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram72_left.bind (run row30129Orientation.signs 1 0x42b8))).map Grid.toRows)
private def box30129_1_gram73_run0 : Option (Grid 12) := box30129_1_gram73_run0Rows.map Grid.ofRows
private theorem box30129_1_gram73_run0_eq : (box30129_1_gram72_left.bind (run row30129Orientation.signs 1 0x42b8)) = box30129_1_gram73_run0 := by decide +kernel

private theorem box30129_1_gram73_run : box30129_1_gram72_left.bind (run row30129Orientation.signs 1 0x42b8) = box30129_1_gram73_run0 :=
  box30129_1_gram73_run0_eq

private def box30129_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram73_run0 0 0 4 5 (148197179128053) false).map Grid.toRows)
private def box30129_1_gram73_left : Option (Grid 12) := box30129_1_gram73_leftRows.map Grid.ofRows
private theorem box30129_1_gram73_left_eq : splitChild? row30129Orientation.signs box30129_1_gram73_run0 0 0 4 5 (148197179128053) false = box30129_1_gram73_left := by decide +kernel

private def box30129_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram73_run0 0 0 4 5 (148197179128053) true).map Grid.toRows)
private def box30129_1_gram73_right : Option (Grid 12) := box30129_1_gram73_rightRows.map Grid.ofRows
private theorem box30129_1_gram73_right_eq : splitChild? row30129Orientation.signs box30129_1_gram73_run0 0 0 4 5 (148197179128053) true = box30129_1_gram73_right := by decide +kernel

private def box30129_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram73_left.bind (run row30129Orientation.signs 27 0xb84242b8b498b2656582b5629842854242b8b265b28486b2658242b8b265b28486b265b2b56242b8b2844251b2942194985491544251))).map Grid.toRows)
private def box30129_1_gram74_run0 : Option (Grid 12) := box30129_1_gram74_run0Rows.map Grid.ofRows
private theorem box30129_1_gram74_run0_eq : (box30129_1_gram73_left.bind (run row30129Orientation.signs 27 0xb84242b8b498b2656582b5629842854242b8b265b28486b2658242b8b265b28486b265b2b56242b8b2844251b2942194985491544251)) = box30129_1_gram74_run0 := by decide +kernel

private theorem box30129_1_gram74_run : box30129_1_gram73_left.bind (run row30129Orientation.signs 27 0xb84242b8b498b2656582b5629842854242b8b265b28486b2658242b8b265b28486b265b2b56242b8b2844251b2942194985491544251) = box30129_1_gram74_run0 :=
  box30129_1_gram74_run0_eq

def box30129_1_gram74 : Tree 12 := .close 27 0xb84242b8b498b2656582b5629842854242b8b265b28486b2658242b8b265b28486b265b2b56242b8b2844251b2942194985491544251
private theorem box30129_1_gram74_checked : box30129_1_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram73_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram74_run (by decide +kernel)

private def box30129_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram73_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_1_gram75_run0 : Option (Grid 12) := box30129_1_gram75_run0Rows.map Grid.ofRows
private theorem box30129_1_gram75_run0_eq : (box30129_1_gram73_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_1_gram75_run0 := by decide +kernel

private theorem box30129_1_gram75_run : box30129_1_gram73_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_1_gram75_run0 :=
  box30129_1_gram75_run0_eq

def box30129_1_gram75 : Tree 12 := .close 1 0x8054
private theorem box30129_1_gram75_checked : box30129_1_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram73_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram75_run (by decide +kernel)

def box30129_1_gram73 : Tree 12 := .split 1 0x42b8 4 5 (148197179128053) box30129_1_gram74 box30129_1_gram75
private theorem box30129_1_gram73_checked : box30129_1_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram72_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram73_run box30129_1_gram73_left_eq box30129_1_gram73_right_eq box30129_1_gram74_checked box30129_1_gram75_checked

private def box30129_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram72_right.bind (run row30129Orientation.signs 3 0x42b8b2a5a285))).map Grid.toRows)
private def box30129_1_gram76_run0 : Option (Grid 12) := box30129_1_gram76_run0Rows.map Grid.ofRows
private theorem box30129_1_gram76_run0_eq : (box30129_1_gram72_right.bind (run row30129Orientation.signs 3 0x42b8b2a5a285)) = box30129_1_gram76_run0 := by decide +kernel

private theorem box30129_1_gram76_run : box30129_1_gram72_right.bind (run row30129Orientation.signs 3 0x42b8b2a5a285) = box30129_1_gram76_run0 :=
  box30129_1_gram76_run0_eq

private def box30129_1_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram76_run0 0 0 4 5 (148197179128053) false).map Grid.toRows)
private def box30129_1_gram76_left : Option (Grid 12) := box30129_1_gram76_leftRows.map Grid.ofRows
private theorem box30129_1_gram76_left_eq : splitChild? row30129Orientation.signs box30129_1_gram76_run0 0 0 4 5 (148197179128053) false = box30129_1_gram76_left := by decide +kernel

private def box30129_1_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram76_run0 0 0 4 5 (148197179128053) true).map Grid.toRows)
private def box30129_1_gram76_right : Option (Grid 12) := box30129_1_gram76_rightRows.map Grid.ofRows
private theorem box30129_1_gram76_right_eq : splitChild? row30129Orientation.signs box30129_1_gram76_run0 0 0 4 5 (148197179128053) true = box30129_1_gram76_right := by decide +kernel

private def box30129_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram76_left.bind (run row30129Orientation.signs 8 0xb9849842425142b82194b28491544251))).map Grid.toRows)
private def box30129_1_gram77_run0 : Option (Grid 12) := box30129_1_gram77_run0Rows.map Grid.ofRows
private theorem box30129_1_gram77_run0_eq : (box30129_1_gram76_left.bind (run row30129Orientation.signs 8 0xb9849842425142b82194b28491544251)) = box30129_1_gram77_run0 := by decide +kernel

private theorem box30129_1_gram77_run : box30129_1_gram76_left.bind (run row30129Orientation.signs 8 0xb9849842425142b82194b28491544251) = box30129_1_gram77_run0 :=
  box30129_1_gram77_run0_eq

def box30129_1_gram77 : Tree 12 := .close 8 0xb9849842425142b82194b28491544251
private theorem box30129_1_gram77_checked : box30129_1_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram76_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram77_run (by decide +kernel)

private def box30129_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram76_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_1_gram78_run0 : Option (Grid 12) := box30129_1_gram78_run0Rows.map Grid.ofRows
private theorem box30129_1_gram78_run0_eq : (box30129_1_gram76_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_1_gram78_run0 := by decide +kernel

private theorem box30129_1_gram78_run : box30129_1_gram76_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_1_gram78_run0 :=
  box30129_1_gram78_run0_eq

def box30129_1_gram78 : Tree 12 := .close 1 0x8054
private theorem box30129_1_gram78_checked : box30129_1_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram76_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram78_run (by decide +kernel)

def box30129_1_gram76 : Tree 12 := .split 3 0x42b8b2a5a285 4 5 (148197179128053) box30129_1_gram77 box30129_1_gram78
private theorem box30129_1_gram76_checked : box30129_1_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram72_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram76_run box30129_1_gram76_left_eq box30129_1_gram76_right_eq box30129_1_gram77_checked box30129_1_gram78_checked

def box30129_1_gram72 : Tree 12 := .split 7 0xb2a521a5a28585ba86b5ba85b485 2 8 (-87496844437334) box30129_1_gram73 box30129_1_gram76
private theorem box30129_1_gram72_checked : box30129_1_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram71_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram72_run box30129_1_gram72_left_eq box30129_1_gram72_right_eq box30129_1_gram73_checked box30129_1_gram76_checked

private theorem box30129_1_gram79_run : box30129_1_gram71_right.bind (run row30129Orientation.signs 0 0x0) = box30129_1_gram71_right :=
  run_from_zero row30129Orientation.signs 0 box30129_1_gram71_right

private def box30129_1_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram71_right 0 0 4 5 (158265958901298) false).map Grid.toRows)
private def box30129_1_gram79_left : Option (Grid 12) := box30129_1_gram79_leftRows.map Grid.ofRows
private theorem box30129_1_gram79_left_eq : splitChild? row30129Orientation.signs box30129_1_gram71_right 0 0 4 5 (158265958901298) false = box30129_1_gram79_left := by decide +kernel

private def box30129_1_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram71_right 0 0 4 5 (158265958901298) true).map Grid.toRows)
private def box30129_1_gram79_right : Option (Grid 12) := box30129_1_gram79_rightRows.map Grid.ofRows
private theorem box30129_1_gram79_right_eq : splitChild? row30129Orientation.signs box30129_1_gram71_right 0 0 4 5 (158265958901298) true = box30129_1_gram79_right := by decide +kernel

private def box30129_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram79_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_1_gram80_run0 : Option (Grid 12) := box30129_1_gram80_run0Rows.map Grid.ofRows
private theorem box30129_1_gram80_run0_eq : (box30129_1_gram79_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_1_gram80_run0 := by decide +kernel

private theorem box30129_1_gram80_run : box30129_1_gram79_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_1_gram80_run0 :=
  box30129_1_gram80_run0_eq

private def box30129_1_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram80_run0 0 0 2 8 (-87496844437334) false).map Grid.toRows)
private def box30129_1_gram80_left : Option (Grid 12) := box30129_1_gram80_leftRows.map Grid.ofRows
private theorem box30129_1_gram80_left_eq : splitChild? row30129Orientation.signs box30129_1_gram80_run0 0 0 2 8 (-87496844437334) false = box30129_1_gram80_left := by decide +kernel

private def box30129_1_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram80_run0 0 0 2 8 (-87496844437334) true).map Grid.toRows)
private def box30129_1_gram80_right : Option (Grid 12) := box30129_1_gram80_rightRows.map Grid.ofRows
private theorem box30129_1_gram80_right_eq : splitChild? row30129Orientation.signs box30129_1_gram80_run0 0 0 2 8 (-87496844437334) true = box30129_1_gram80_right := by decide +kernel

private def box30129_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram80_left.bind (run row30129Orientation.signs 5 0x86b5658286b565828652))).map Grid.toRows)
private def box30129_1_gram81_run0 : Option (Grid 12) := box30129_1_gram81_run0Rows.map Grid.ofRows
private theorem box30129_1_gram81_run0_eq : (box30129_1_gram80_left.bind (run row30129Orientation.signs 5 0x86b5658286b565828652)) = box30129_1_gram81_run0 := by decide +kernel

private theorem box30129_1_gram81_run : box30129_1_gram80_left.bind (run row30129Orientation.signs 5 0x86b5658286b565828652) = box30129_1_gram81_run0 :=
  box30129_1_gram81_run0_eq

private def box30129_1_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram81_run0 0 0 5 8 (-46911178750501) false).map Grid.toRows)
private def box30129_1_gram81_left : Option (Grid 12) := box30129_1_gram81_leftRows.map Grid.ofRows
private theorem box30129_1_gram81_left_eq : splitChild? row30129Orientation.signs box30129_1_gram81_run0 0 0 5 8 (-46911178750501) false = box30129_1_gram81_left := by decide +kernel

private def box30129_1_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram81_run0 0 0 5 8 (-46911178750501) true).map Grid.toRows)
private def box30129_1_gram81_right : Option (Grid 12) := box30129_1_gram81_rightRows.map Grid.ofRows
private theorem box30129_1_gram81_right_eq : splitChild? row30129Orientation.signs box30129_1_gram81_run0 0 0 5 8 (-46911178750501) true = box30129_1_gram81_right := by decide +kernel

private def box30129_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram81_left.bind (run row30129Orientation.signs 32 0x6451654164b8619886b5968581a4b482a482b5628152984296426142425142b8b28421546152425164b886b5b29421946582425121ba42b886b5ba85b485a485a285b185b26598546582))).map Grid.toRows)
private def box30129_1_gram82_run0 : Option (Grid 12) := box30129_1_gram82_run0Rows.map Grid.ofRows
private theorem box30129_1_gram82_run0_eq : (box30129_1_gram81_left.bind (run row30129Orientation.signs 32 0x6451654164b8619886b5968581a4b482a482b5628152984296426142425142b8b28421546152425164b886b5b29421946582425121ba42b886b5ba85b485a485a285b185b26598546582)) = box30129_1_gram82_run0 := by decide +kernel

private def box30129_1_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram82_run0.bind (run row30129Orientation.signs 5 0x6451654164b8619886b5))).map Grid.toRows)
private def box30129_1_gram82_run32 : Option (Grid 12) := box30129_1_gram82_run32Rows.map Grid.ofRows
private theorem box30129_1_gram82_run32_eq : (box30129_1_gram82_run0.bind (run row30129Orientation.signs 5 0x6451654164b8619886b5)) = box30129_1_gram82_run32 := by decide +kernel

private theorem box30129_1_gram82_run : box30129_1_gram81_left.bind (run row30129Orientation.signs 37 0x6451654164b8619886b5968581a4b482a482b5628152984296426142425142b8b28421546152425164b886b5b29421946582425121ba42b886b5ba85b485a485a285b185b26598546582) = box30129_1_gram82_run32 :=
  run_from_eq row30129Orientation.signs 32 5 0x6451654164b8619886b5968581a4b482a482b5628152984296426142425142b8b28421546152425164b886b5b29421946582425121ba42b886b5ba85b485a485a285b185b26598546582 box30129_1_gram82_run0_eq (box30129_1_gram82_run32_eq)

def box30129_1_gram82 : Tree 12 := .close 37 0x6451654164b8619886b5968581a4b482a482b5628152984296426142425142b8b28421546152425164b886b5b29421946582425121ba42b886b5ba85b485a485a285b185b26598546582
private theorem box30129_1_gram82_checked : box30129_1_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram81_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram82_run (by decide +kernel)

private def box30129_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram81_right.bind (run row30129Orientation.signs 3 0x865265b88652))).map Grid.toRows)
private def box30129_1_gram83_run0 : Option (Grid 12) := box30129_1_gram83_run0Rows.map Grid.ofRows
private theorem box30129_1_gram83_run0_eq : (box30129_1_gram81_right.bind (run row30129Orientation.signs 3 0x865265b88652)) = box30129_1_gram83_run0 := by decide +kernel

private theorem box30129_1_gram83_run : box30129_1_gram81_right.bind (run row30129Orientation.signs 3 0x865265b88652) = box30129_1_gram83_run0 :=
  box30129_1_gram83_run0_eq

def box30129_1_gram83 : Tree 12 := .close 3 0x865265b88652
private theorem box30129_1_gram83_checked : box30129_1_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram81_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram83_run (by decide +kernel)

def box30129_1_gram81 : Tree 12 := .split 5 0x86b5658286b565828652 5 8 (-46911178750501) box30129_1_gram82 box30129_1_gram83
private theorem box30129_1_gram81_checked : box30129_1_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram80_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram81_run box30129_1_gram81_left_eq box30129_1_gram81_right_eq box30129_1_gram82_checked box30129_1_gram83_checked

private def box30129_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram80_right.bind (run row30129Orientation.signs 10 0x86b5658286b5658286b5658286b5658286b56582))).map Grid.toRows)
private def box30129_1_gram84_run0 : Option (Grid 12) := box30129_1_gram84_run0Rows.map Grid.ofRows
private theorem box30129_1_gram84_run0_eq : (box30129_1_gram80_right.bind (run row30129Orientation.signs 10 0x86b5658286b5658286b5658286b5658286b56582)) = box30129_1_gram84_run0 := by decide +kernel

private theorem box30129_1_gram84_run : box30129_1_gram80_right.bind (run row30129Orientation.signs 10 0x86b5658286b5658286b5658286b5658286b56582) = box30129_1_gram84_run0 :=
  box30129_1_gram84_run0_eq

private def box30129_1_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram84_run0 0 0 5 8 (-46911178750501) false).map Grid.toRows)
private def box30129_1_gram84_left : Option (Grid 12) := box30129_1_gram84_leftRows.map Grid.ofRows
private theorem box30129_1_gram84_left_eq : splitChild? row30129Orientation.signs box30129_1_gram84_run0 0 0 5 8 (-46911178750501) false = box30129_1_gram84_left := by decide +kernel

private def box30129_1_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram84_run0 0 0 5 8 (-46911178750501) true).map Grid.toRows)
private def box30129_1_gram84_right : Option (Grid 12) := box30129_1_gram84_rightRows.map Grid.ofRows
private theorem box30129_1_gram84_right_eq : splitChild? row30129Orientation.signs box30129_1_gram84_run0 0 0 5 8 (-46911178750501) true = box30129_1_gram84_right := by decide +kernel

private def box30129_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram84_left.bind (run row30129Orientation.signs 20 0x4251542142b8b26582b4b28421546582b482425121ba42b886b5ba85b485b285a285b185b2656582))).map Grid.toRows)
private def box30129_1_gram85_run0 : Option (Grid 12) := box30129_1_gram85_run0Rows.map Grid.ofRows
private theorem box30129_1_gram85_run0_eq : (box30129_1_gram84_left.bind (run row30129Orientation.signs 20 0x4251542142b8b26582b4b28421546582b482425121ba42b886b5ba85b485b285a285b185b2656582)) = box30129_1_gram85_run0 := by decide +kernel

private theorem box30129_1_gram85_run : box30129_1_gram84_left.bind (run row30129Orientation.signs 20 0x4251542142b8b26582b4b28421546582b482425121ba42b886b5ba85b485b285a285b185b2656582) = box30129_1_gram85_run0 :=
  box30129_1_gram85_run0_eq

def box30129_1_gram85 : Tree 12 := .close 20 0x4251542142b8b26582b4b28421546582b482425121ba42b886b5ba85b485b285a285b185b2656582
private theorem box30129_1_gram85_checked : box30129_1_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram84_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram85_run (by decide +kernel)

private def box30129_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram84_right.bind (run row30129Orientation.signs 9 0x42b8b451b152b265658286b5b28565828652))).map Grid.toRows)
private def box30129_1_gram86_run0 : Option (Grid 12) := box30129_1_gram86_run0Rows.map Grid.ofRows
private theorem box30129_1_gram86_run0_eq : (box30129_1_gram84_right.bind (run row30129Orientation.signs 9 0x42b8b451b152b265658286b5b28565828652)) = box30129_1_gram86_run0 := by decide +kernel

private theorem box30129_1_gram86_run : box30129_1_gram84_right.bind (run row30129Orientation.signs 9 0x42b8b451b152b265658286b5b28565828652) = box30129_1_gram86_run0 :=
  box30129_1_gram86_run0_eq

private def box30129_1_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram86_run0 0 0 4 5 (135135560875757) false).map Grid.toRows)
private def box30129_1_gram86_left : Option (Grid 12) := box30129_1_gram86_leftRows.map Grid.ofRows
private theorem box30129_1_gram86_left_eq : splitChild? row30129Orientation.signs box30129_1_gram86_run0 0 0 4 5 (135135560875757) false = box30129_1_gram86_left := by decide +kernel

private def box30129_1_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram86_run0 0 0 4 5 (135135560875757) true).map Grid.toRows)
private def box30129_1_gram86_right : Option (Grid 12) := box30129_1_gram86_rightRows.map Grid.ofRows
private theorem box30129_1_gram86_right_eq : splitChild? row30129Orientation.signs box30129_1_gram86_run0 0 0 4 5 (135135560875757) true = box30129_1_gram86_right := by decide +kernel

private def box30129_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram86_left.bind (run row30129Orientation.signs 6 0x542142b8b485219491544251))).map Grid.toRows)
private def box30129_1_gram87_run0 : Option (Grid 12) := box30129_1_gram87_run0Rows.map Grid.ofRows
private theorem box30129_1_gram87_run0_eq : (box30129_1_gram86_left.bind (run row30129Orientation.signs 6 0x542142b8b485219491544251)) = box30129_1_gram87_run0 := by decide +kernel

private theorem box30129_1_gram87_run : box30129_1_gram86_left.bind (run row30129Orientation.signs 6 0x542142b8b485219491544251) = box30129_1_gram87_run0 :=
  box30129_1_gram87_run0_eq

def box30129_1_gram87 : Tree 12 := .close 6 0x542142b8b485219491544251
private theorem box30129_1_gram87_checked : box30129_1_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram86_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram87_run (by decide +kernel)

private def box30129_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram86_right.bind (run row30129Orientation.signs 10 0x5142425142b8218581a421949154b451a4514251))).map Grid.toRows)
private def box30129_1_gram88_run0 : Option (Grid 12) := box30129_1_gram88_run0Rows.map Grid.ofRows
private theorem box30129_1_gram88_run0_eq : (box30129_1_gram86_right.bind (run row30129Orientation.signs 10 0x5142425142b8218581a421949154b451a4514251)) = box30129_1_gram88_run0 := by decide +kernel

private theorem box30129_1_gram88_run : box30129_1_gram86_right.bind (run row30129Orientation.signs 10 0x5142425142b8218581a421949154b451a4514251) = box30129_1_gram88_run0 :=
  box30129_1_gram88_run0_eq

def box30129_1_gram88 : Tree 12 := .close 10 0x5142425142b8218581a421949154b451a4514251
private theorem box30129_1_gram88_checked : box30129_1_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram86_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram88_run (by decide +kernel)

def box30129_1_gram86 : Tree 12 := .split 9 0x42b8b451b152b265658286b5b28565828652 4 5 (135135560875757) box30129_1_gram87 box30129_1_gram88
private theorem box30129_1_gram86_checked : box30129_1_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram84_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram86_run box30129_1_gram86_left_eq box30129_1_gram86_right_eq box30129_1_gram87_checked box30129_1_gram88_checked

def box30129_1_gram84 : Tree 12 := .split 10 0x86b5658286b5658286b5658286b5658286b56582 5 8 (-46911178750501) box30129_1_gram85 box30129_1_gram86
private theorem box30129_1_gram84_checked : box30129_1_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram80_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram84_run box30129_1_gram84_left_eq box30129_1_gram84_right_eq box30129_1_gram85_checked box30129_1_gram86_checked

def box30129_1_gram80 : Tree 12 := .split 2 0xb1949154 2 8 (-87496844437334) box30129_1_gram81 box30129_1_gram84
private theorem box30129_1_gram80_checked : box30129_1_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram79_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram80_run box30129_1_gram80_left_eq box30129_1_gram80_right_eq box30129_1_gram81_checked box30129_1_gram84_checked

private def box30129_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram79_right.bind (run row30129Orientation.signs 3 0x2195b4859154))).map Grid.toRows)
private def box30129_1_gram89_run0 : Option (Grid 12) := box30129_1_gram89_run0Rows.map Grid.ofRows
private theorem box30129_1_gram89_run0_eq : (box30129_1_gram79_right.bind (run row30129Orientation.signs 3 0x2195b4859154)) = box30129_1_gram89_run0 := by decide +kernel

private theorem box30129_1_gram89_run : box30129_1_gram79_right.bind (run row30129Orientation.signs 3 0x2195b4859154) = box30129_1_gram89_run0 :=
  box30129_1_gram89_run0_eq

private def box30129_1_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram89_run0 0 0 2 8 (-87496844437334) false).map Grid.toRows)
private def box30129_1_gram89_left : Option (Grid 12) := box30129_1_gram89_leftRows.map Grid.ofRows
private theorem box30129_1_gram89_left_eq : splitChild? row30129Orientation.signs box30129_1_gram89_run0 0 0 2 8 (-87496844437334) false = box30129_1_gram89_left := by decide +kernel

private def box30129_1_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram89_run0 0 0 2 8 (-87496844437334) true).map Grid.toRows)
private def box30129_1_gram89_right : Option (Grid 12) := box30129_1_gram89_rightRows.map Grid.ofRows
private theorem box30129_1_gram89_right_eq : splitChild? row30129Orientation.signs box30129_1_gram89_run0 0 0 2 8 (-87496844437334) true = box30129_1_gram89_right := by decide +kernel

private def box30129_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram89_left.bind (run row30129Orientation.signs 2 0x86b56582))).map Grid.toRows)
private def box30129_1_gram90_run0 : Option (Grid 12) := box30129_1_gram90_run0Rows.map Grid.ofRows
private theorem box30129_1_gram90_run0_eq : (box30129_1_gram89_left.bind (run row30129Orientation.signs 2 0x86b56582)) = box30129_1_gram90_run0 := by decide +kernel

private theorem box30129_1_gram90_run : box30129_1_gram89_left.bind (run row30129Orientation.signs 2 0x86b56582) = box30129_1_gram90_run0 :=
  box30129_1_gram90_run0_eq

private def box30129_1_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram90_run0 0 0 5 8 (-46911178750501) false).map Grid.toRows)
private def box30129_1_gram90_left : Option (Grid 12) := box30129_1_gram90_leftRows.map Grid.ofRows
private theorem box30129_1_gram90_left_eq : splitChild? row30129Orientation.signs box30129_1_gram90_run0 0 0 5 8 (-46911178750501) false = box30129_1_gram90_left := by decide +kernel

private def box30129_1_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram90_run0 0 0 5 8 (-46911178750501) true).map Grid.toRows)
private def box30129_1_gram90_right : Option (Grid 12) := box30129_1_gram90_rightRows.map Grid.ofRows
private theorem box30129_1_gram90_right_eq : splitChild? row30129Orientation.signs box30129_1_gram90_run0 0 0 5 8 (-46911178750501) true = box30129_1_gram90_right := by decide +kernel

private def box30129_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram90_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_1_gram91_run0 : Option (Grid 12) := box30129_1_gram91_run0Rows.map Grid.ofRows
private theorem box30129_1_gram91_run0_eq : (box30129_1_gram90_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_1_gram91_run0 := by decide +kernel

private theorem box30129_1_gram91_run : box30129_1_gram90_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_1_gram91_run0 :=
  box30129_1_gram91_run0_eq

def box30129_1_gram91 : Tree 12 := .close 1 0x8054
private theorem box30129_1_gram91_checked : box30129_1_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram90_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram91_run (by decide +kernel)

private def box30129_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram90_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_1_gram92_run0 : Option (Grid 12) := box30129_1_gram92_run0Rows.map Grid.ofRows
private theorem box30129_1_gram92_run0_eq : (box30129_1_gram90_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_1_gram92_run0 := by decide +kernel

private theorem box30129_1_gram92_run : box30129_1_gram90_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_1_gram92_run0 :=
  box30129_1_gram92_run0_eq

def box30129_1_gram92 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_1_gram92_checked : box30129_1_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram90_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram92_run (by decide +kernel)

def box30129_1_gram90 : Tree 12 := .split 2 0x86b56582 5 8 (-46911178750501) box30129_1_gram91 box30129_1_gram92
private theorem box30129_1_gram90_checked : box30129_1_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram89_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram90_run box30129_1_gram90_left_eq box30129_1_gram90_right_eq box30129_1_gram91_checked box30129_1_gram92_checked

private def box30129_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram89_right.bind (run row30129Orientation.signs 8 0x86b5658286b5658286b5658286b56582))).map Grid.toRows)
private def box30129_1_gram93_run0 : Option (Grid 12) := box30129_1_gram93_run0Rows.map Grid.ofRows
private theorem box30129_1_gram93_run0_eq : (box30129_1_gram89_right.bind (run row30129Orientation.signs 8 0x86b5658286b5658286b5658286b56582)) = box30129_1_gram93_run0 := by decide +kernel

private theorem box30129_1_gram93_run : box30129_1_gram89_right.bind (run row30129Orientation.signs 8 0x86b5658286b5658286b5658286b56582) = box30129_1_gram93_run0 :=
  box30129_1_gram93_run0_eq

private def box30129_1_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram93_run0 0 0 5 8 (-46911178750501) false).map Grid.toRows)
private def box30129_1_gram93_left : Option (Grid 12) := box30129_1_gram93_leftRows.map Grid.ofRows
private theorem box30129_1_gram93_left_eq : splitChild? row30129Orientation.signs box30129_1_gram93_run0 0 0 5 8 (-46911178750501) false = box30129_1_gram93_left := by decide +kernel

private def box30129_1_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram93_run0 0 0 5 8 (-46911178750501) true).map Grid.toRows)
private def box30129_1_gram93_right : Option (Grid 12) := box30129_1_gram93_rightRows.map Grid.ofRows
private theorem box30129_1_gram93_right_eq : splitChild? row30129Orientation.signs box30129_1_gram93_run0 0 0 5 8 (-46911178750501) true = box30129_1_gram93_right := by decide +kernel

private def box30129_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram93_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_1_gram94_run0 : Option (Grid 12) := box30129_1_gram94_run0Rows.map Grid.ofRows
private theorem box30129_1_gram94_run0_eq : (box30129_1_gram93_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_1_gram94_run0 := by decide +kernel

private theorem box30129_1_gram94_run : box30129_1_gram93_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_1_gram94_run0 :=
  box30129_1_gram94_run0_eq

def box30129_1_gram94 : Tree 12 := .close 1 0x8054
private theorem box30129_1_gram94_checked : box30129_1_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram93_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram94_run (by decide +kernel)

private def box30129_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram93_right.bind (run row30129Orientation.signs 9 0x64b842b8b265658286b5658286b565828652))).map Grid.toRows)
private def box30129_1_gram95_run0 : Option (Grid 12) := box30129_1_gram95_run0Rows.map Grid.ofRows
private theorem box30129_1_gram95_run0_eq : (box30129_1_gram93_right.bind (run row30129Orientation.signs 9 0x64b842b8b265658286b5658286b565828652)) = box30129_1_gram95_run0 := by decide +kernel

private theorem box30129_1_gram95_run : box30129_1_gram93_right.bind (run row30129Orientation.signs 9 0x64b842b8b265658286b5658286b565828652) = box30129_1_gram95_run0 :=
  box30129_1_gram95_run0_eq

private def box30129_1_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram95_run0 0 0 4 5 (181396356926838) false).map Grid.toRows)
private def box30129_1_gram95_left : Option (Grid 12) := box30129_1_gram95_leftRows.map Grid.ofRows
private theorem box30129_1_gram95_left_eq : splitChild? row30129Orientation.signs box30129_1_gram95_run0 0 0 4 5 (181396356926838) false = box30129_1_gram95_left := by decide +kernel

private def box30129_1_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram95_run0 0 0 4 5 (181396356926838) true).map Grid.toRows)
private def box30129_1_gram95_right : Option (Grid 12) := box30129_1_gram95_rightRows.map Grid.ofRows
private theorem box30129_1_gram95_right_eq : splitChild? row30129Orientation.signs box30129_1_gram95_run0 0 0 4 5 (181396356926838) true = box30129_1_gram95_right := by decide +kernel

private def box30129_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram95_left.bind (run row30129Orientation.signs 13 0xb165b1846184b482648264528152615242512185219491544251))).map Grid.toRows)
private def box30129_1_gram96_run0 : Option (Grid 12) := box30129_1_gram96_run0Rows.map Grid.ofRows
private theorem box30129_1_gram96_run0_eq : (box30129_1_gram95_left.bind (run row30129Orientation.signs 13 0xb165b1846184b482648264528152615242512185219491544251)) = box30129_1_gram96_run0 := by decide +kernel

private theorem box30129_1_gram96_run : box30129_1_gram95_left.bind (run row30129Orientation.signs 13 0xb165b1846184b482648264528152615242512185219491544251) = box30129_1_gram96_run0 :=
  box30129_1_gram96_run0_eq

def box30129_1_gram96 : Tree 12 := .close 13 0xb165b1846184b482648264528152615242512185219491544251
private theorem box30129_1_gram96_checked : box30129_1_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram95_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram96_run (by decide +kernel)

private def box30129_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram95_right.bind (run row30129Orientation.signs 1 0x41a5))).map Grid.toRows)
private def box30129_1_gram97_run0 : Option (Grid 12) := box30129_1_gram97_run0Rows.map Grid.ofRows
private theorem box30129_1_gram97_run0_eq : (box30129_1_gram95_right.bind (run row30129Orientation.signs 1 0x41a5)) = box30129_1_gram97_run0 := by decide +kernel

private theorem box30129_1_gram97_run : box30129_1_gram95_right.bind (run row30129Orientation.signs 1 0x41a5) = box30129_1_gram97_run0 :=
  box30129_1_gram97_run0_eq

def box30129_1_gram97 : Tree 12 := .close 1 0x41a5
private theorem box30129_1_gram97_checked : box30129_1_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram95_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram97_run (by decide +kernel)

def box30129_1_gram95 : Tree 12 := .split 9 0x64b842b8b265658286b5658286b565828652 4 5 (181396356926838) box30129_1_gram96 box30129_1_gram97
private theorem box30129_1_gram95_checked : box30129_1_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram93_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram95_run box30129_1_gram95_left_eq box30129_1_gram95_right_eq box30129_1_gram96_checked box30129_1_gram97_checked

def box30129_1_gram93 : Tree 12 := .split 8 0x86b5658286b5658286b5658286b56582 5 8 (-46911178750501) box30129_1_gram94 box30129_1_gram95
private theorem box30129_1_gram93_checked : box30129_1_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram89_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram93_run box30129_1_gram93_left_eq box30129_1_gram93_right_eq box30129_1_gram94_checked box30129_1_gram95_checked

def box30129_1_gram89 : Tree 12 := .split 3 0x2195b4859154 2 8 (-87496844437334) box30129_1_gram90 box30129_1_gram93
private theorem box30129_1_gram89_checked : box30129_1_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram79_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram89_run box30129_1_gram89_left_eq box30129_1_gram89_right_eq box30129_1_gram90_checked box30129_1_gram93_checked

def box30129_1_gram79 : Tree 12 := .split 0 0x0 4 5 (158265958901298) box30129_1_gram80 box30129_1_gram89
private theorem box30129_1_gram79_checked : box30129_1_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram71_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram79_run box30129_1_gram79_left_eq box30129_1_gram79_right_eq box30129_1_gram80_checked box30129_1_gram89_checked

def box30129_1_gram71 : Tree 12 := .split 0 0x0 5 8 (-79141623271361) box30129_1_gram72 box30129_1_gram79
private theorem box30129_1_gram71_checked : box30129_1_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram51_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram71_run box30129_1_gram71_left_eq box30129_1_gram71_right_eq box30129_1_gram72_checked box30129_1_gram79_checked

def box30129_1_gram51 : Tree 12 := .split 2 0xb4855041 2 8 (-126506814609016) box30129_1_gram52 box30129_1_gram71
theorem box30129_1_gram51_checked : box30129_1_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram51_run box30129_1_gram51_left_eq box30129_1_gram51_right_eq box30129_1_gram52_checked box30129_1_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
