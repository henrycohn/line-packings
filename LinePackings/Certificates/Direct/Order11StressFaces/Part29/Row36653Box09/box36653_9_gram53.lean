module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_9_gram53_run : box36653_9_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram1_right

private def box36653_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram1_right 0 0 5 8 (-97923039720422) false).map Grid.toRows)
private def box36653_9_gram53_left : Option (Grid 11) := box36653_9_gram53_leftRows.map Grid.ofRows
private theorem box36653_9_gram53_left_eq : splitChild? row36653Orientation.signs box36653_9_gram1_right 0 0 5 8 (-97923039720422) false = box36653_9_gram53_left := by decide +kernel

private def box36653_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram1_right 0 0 5 8 (-97923039720422) true).map Grid.toRows)
private def box36653_9_gram53_right : Option (Grid 11) := box36653_9_gram53_rightRows.map Grid.ofRows
private theorem box36653_9_gram53_right_eq : splitChild? row36653Orientation.signs box36653_9_gram1_right 0 0 5 8 (-97923039720422) true = box36653_9_gram53_right := by decide +kernel

private theorem box36653_9_gram54_run : box36653_9_gram53_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram53_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram53_left

private def box36653_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram53_left 0 0 0 8 (148219712155363) false).map Grid.toRows)
private def box36653_9_gram54_left : Option (Grid 11) := box36653_9_gram54_leftRows.map Grid.ofRows
private theorem box36653_9_gram54_left_eq : splitChild? row36653Orientation.signs box36653_9_gram53_left 0 0 0 8 (148219712155363) false = box36653_9_gram54_left := by decide +kernel

private def box36653_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram53_left 0 0 0 8 (148219712155363) true).map Grid.toRows)
private def box36653_9_gram54_right : Option (Grid 11) := box36653_9_gram54_rightRows.map Grid.ofRows
private theorem box36653_9_gram54_right_eq : splitChild? row36653Orientation.signs box36653_9_gram53_left 0 0 0 8 (148219712155363) true = box36653_9_gram54_right := by decide +kernel

private def box36653_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram54_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_9_gram55_run0 : Option (Grid 11) := box36653_9_gram55_run0Rows.map Grid.ofRows
private theorem box36653_9_gram55_run0_eq : (box36653_9_gram54_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_9_gram55_run0 := by decide +kernel

private theorem box36653_9_gram55_run : box36653_9_gram54_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_9_gram55_run0 :=
  box36653_9_gram55_run0_eq

private def box36653_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram55_run0 0 0 0 5 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram55_left : Option (Grid 11) := box36653_9_gram55_leftRows.map Grid.ofRows
private theorem box36653_9_gram55_left_eq : splitChild? row36653Orientation.signs box36653_9_gram55_run0 0 0 0 5 (47626367285479) false = box36653_9_gram55_left := by decide +kernel

private def box36653_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram55_run0 0 0 0 5 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram55_right : Option (Grid 11) := box36653_9_gram55_rightRows.map Grid.ofRows
private theorem box36653_9_gram55_right_eq : splitChild? row36653Orientation.signs box36653_9_gram55_run0 0 0 0 5 (47626367285479) true = box36653_9_gram55_right := by decide +kernel

private def box36653_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram55_left.bind (run row36653Orientation.signs 5 0x50218210215050212150))).map Grid.toRows)
private def box36653_9_gram56_run0 : Option (Grid 11) := box36653_9_gram56_run0Rows.map Grid.ofRows
private theorem box36653_9_gram56_run0_eq : (box36653_9_gram55_left.bind (run row36653Orientation.signs 5 0x50218210215050212150)) = box36653_9_gram56_run0 := by decide +kernel

private theorem box36653_9_gram56_run : box36653_9_gram55_left.bind (run row36653Orientation.signs 5 0x50218210215050212150) = box36653_9_gram56_run0 :=
  box36653_9_gram56_run0_eq

private def box36653_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram56_run0 0 0 5 8 (-148219712155364) false).map Grid.toRows)
private def box36653_9_gram56_left : Option (Grid 11) := box36653_9_gram56_leftRows.map Grid.ofRows
private theorem box36653_9_gram56_left_eq : splitChild? row36653Orientation.signs box36653_9_gram56_run0 0 0 5 8 (-148219712155364) false = box36653_9_gram56_left := by decide +kernel

private def box36653_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram56_run0 0 0 5 8 (-148219712155364) true).map Grid.toRows)
private def box36653_9_gram56_right : Option (Grid 11) := box36653_9_gram56_rightRows.map Grid.ofRows
private theorem box36653_9_gram56_right_eq : splitChild? row36653Orientation.signs box36653_9_gram56_run0 0 0 5 8 (-148219712155364) true = box36653_9_gram56_right := by decide +kernel

private def box36653_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram56_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a052a3424380421040a5a285a052321054a882a5a285408131808150))).map Grid.toRows)
private def box36653_9_gram57_run0 : Option (Grid 11) := box36653_9_gram57_run0Rows.map Grid.ofRows
private theorem box36653_9_gram57_run0_eq : (box36653_9_gram56_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a052a3424380421040a5a285a052321054a882a5a285408131808150)) = box36653_9_gram57_run0 := by decide +kernel

private def box36653_9_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram57_run0.bind (run row36653Orientation.signs 8 0x80a5a054a083a052a3424380421040a5a285))).map Grid.toRows)
private def box36653_9_gram57_run8 : Option (Grid 11) := box36653_9_gram57_run8Rows.map Grid.ofRows
private theorem box36653_9_gram57_run8_eq : (box36653_9_gram57_run0.bind (run row36653Orientation.signs 8 0x80a5a054a083a052a3424380421040a5a285)) = box36653_9_gram57_run8 := by decide +kernel

private def box36653_9_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram57_run8.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_9_gram57_run16 : Option (Grid 11) := box36653_9_gram57_run16Rows.map Grid.ofRows
private theorem box36653_9_gram57_run16_eq : (box36653_9_gram57_run8.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_9_gram57_run16 := by decide +kernel

private theorem box36653_9_gram57_run : box36653_9_gram56_left.bind (run row36653Orientation.signs 17 0x80a5a054a083a052a3424380421040a5a285a052321054a882a5a285408131808150) = box36653_9_gram57_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x80a5a054a083a052a3424380421040a5a285a052321054a882a5a285408131808150 box36653_9_gram57_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x80a5a054a083a052a3424380421040a5a285 box36653_9_gram57_run8_eq (box36653_9_gram57_run16_eq))

def box36653_9_gram57 : Tree 11 := .close 17 0x80a5a054a083a052a3424380421040a5a285a052321054a882a5a285408131808150
private theorem box36653_9_gram57_checked : box36653_9_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram56_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram57_run (by decide +kernel)

private def box36653_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram56_right.bind (run row36653Orientation.signs 6 0x80535380531053a831808150))).map Grid.toRows)
private def box36653_9_gram58_run0 : Option (Grid 11) := box36653_9_gram58_run0Rows.map Grid.ofRows
private theorem box36653_9_gram58_run0_eq : (box36653_9_gram56_right.bind (run row36653Orientation.signs 6 0x80535380531053a831808150)) = box36653_9_gram58_run0 := by decide +kernel

private theorem box36653_9_gram58_run : box36653_9_gram56_right.bind (run row36653Orientation.signs 6 0x80535380531053a831808150) = box36653_9_gram58_run0 :=
  box36653_9_gram58_run0_eq

def box36653_9_gram58 : Tree 11 := .close 6 0x80535380531053a831808150
private theorem box36653_9_gram58_checked : box36653_9_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram58_run (by decide +kernel)

def box36653_9_gram56 : Tree 11 := .split 5 0x50218210215050212150 5 8 (-148219712155364) box36653_9_gram57 box36653_9_gram58
private theorem box36653_9_gram56_checked : box36653_9_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram56_run box36653_9_gram56_left_eq box36653_9_gram56_right_eq box36653_9_gram57_checked box36653_9_gram58_checked

private theorem box36653_9_gram59_run : box36653_9_gram55_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram55_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram55_right

private def box36653_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram55_right 0 0 5 8 (-148219712155364) false).map Grid.toRows)
private def box36653_9_gram59_left : Option (Grid 11) := box36653_9_gram59_leftRows.map Grid.ofRows
private theorem box36653_9_gram59_left_eq : splitChild? row36653Orientation.signs box36653_9_gram55_right 0 0 5 8 (-148219712155364) false = box36653_9_gram59_left := by decide +kernel

private def box36653_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram55_right 0 0 5 8 (-148219712155364) true).map Grid.toRows)
private def box36653_9_gram59_right : Option (Grid 11) := box36653_9_gram59_rightRows.map Grid.ofRows
private theorem box36653_9_gram59_right_eq : splitChild? row36653Orientation.signs box36653_9_gram55_right 0 0 5 8 (-148219712155364) true = box36653_9_gram59_right := by decide +kernel

private def box36653_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram59_left.bind (run row36653Orientation.signs 4 0xa15465a854a882a5))).map Grid.toRows)
private def box36653_9_gram60_run0 : Option (Grid 11) := box36653_9_gram60_run0Rows.map Grid.ofRows
private theorem box36653_9_gram60_run0_eq : (box36653_9_gram59_left.bind (run row36653Orientation.signs 4 0xa15465a854a882a5)) = box36653_9_gram60_run0 := by decide +kernel

private theorem box36653_9_gram60_run : box36653_9_gram59_left.bind (run row36653Orientation.signs 4 0xa15465a854a882a5) = box36653_9_gram60_run0 :=
  box36653_9_gram60_run0_eq

private def box36653_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram60_run0 0 0 0 5 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram60_left : Option (Grid 11) := box36653_9_gram60_leftRows.map Grid.ofRows
private theorem box36653_9_gram60_left_eq : splitChild? row36653Orientation.signs box36653_9_gram60_run0 0 0 0 5 (72774703502950) false = box36653_9_gram60_left := by decide +kernel

private def box36653_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram60_run0 0 0 0 5 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram60_right : Option (Grid 11) := box36653_9_gram60_rightRows.map Grid.ofRows
private theorem box36653_9_gram60_right_eq : splitChild? row36653Orientation.signs box36653_9_gram60_run0 0 0 0 5 (72774703502950) true = box36653_9_gram60_right := by decide +kernel

private def box36653_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram60_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150))).map Grid.toRows)
private def box36653_9_gram61_run0 : Option (Grid 11) := box36653_9_gram61_run0Rows.map Grid.ofRows
private theorem box36653_9_gram61_run0_eq : (box36653_9_gram60_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150)) = box36653_9_gram61_run0 := by decide +kernel

private theorem box36653_9_gram61_run : box36653_9_gram60_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150) = box36653_9_gram61_run0 :=
  box36653_9_gram61_run0_eq

private def box36653_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram61_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram61_left : Option (Grid 11) := box36653_9_gram61_leftRows.map Grid.ofRows
private theorem box36653_9_gram61_left_eq : splitChild? row36653Orientation.signs box36653_9_gram61_run0 0 0 0 8 (123071375937892) false = box36653_9_gram61_left := by decide +kernel

private def box36653_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram61_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram61_right : Option (Grid 11) := box36653_9_gram61_rightRows.map Grid.ofRows
private theorem box36653_9_gram61_right_eq : splitChild? row36653Orientation.signs box36653_9_gram61_run0 0 0 0 8 (123071375937892) true = box36653_9_gram61_right := by decide +kernel

private def box36653_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram61_left.bind (run row36653Orientation.signs 8 0xa054a083a052a342438054104210321040a5a285a08331808210))).map Grid.toRows)
private def box36653_9_gram62_run0 : Option (Grid 11) := box36653_9_gram62_run0Rows.map Grid.ofRows
private theorem box36653_9_gram62_run0_eq : (box36653_9_gram61_left.bind (run row36653Orientation.signs 8 0xa054a083a052a342438054104210321040a5a285a08331808210)) = box36653_9_gram62_run0 := by decide +kernel

private def box36653_9_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram62_run0.bind (run row36653Orientation.signs 5 0xa054a083a052a3424380))).map Grid.toRows)
private def box36653_9_gram62_run8 : Option (Grid 11) := box36653_9_gram62_run8Rows.map Grid.ofRows
private theorem box36653_9_gram62_run8_eq : (box36653_9_gram62_run0.bind (run row36653Orientation.signs 5 0xa054a083a052a3424380)) = box36653_9_gram62_run8 := by decide +kernel

private theorem box36653_9_gram62_run : box36653_9_gram61_left.bind (run row36653Orientation.signs 13 0xa054a083a052a342438054104210321040a5a285a08331808210) = box36653_9_gram62_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa054a083a052a342438054104210321040a5a285a08331808210 box36653_9_gram62_run0_eq (box36653_9_gram62_run8_eq)

def box36653_9_gram62 : Tree 11 := .close 13 0xa054a083a052a342438054104210321040a5a285a08331808210
private theorem box36653_9_gram62_checked : box36653_9_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram61_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram62_run (by decide +kernel)

private def box36653_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram61_right.bind (run row36653Orientation.signs 8 0x42314380421032104081318081508210))).map Grid.toRows)
private def box36653_9_gram63_run0 : Option (Grid 11) := box36653_9_gram63_run0Rows.map Grid.ofRows
private theorem box36653_9_gram63_run0_eq : (box36653_9_gram61_right.bind (run row36653Orientation.signs 8 0x42314380421032104081318081508210)) = box36653_9_gram63_run0 := by decide +kernel

private theorem box36653_9_gram63_run : box36653_9_gram61_right.bind (run row36653Orientation.signs 8 0x42314380421032104081318081508210) = box36653_9_gram63_run0 :=
  box36653_9_gram63_run0_eq

private def box36653_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram63_run0 0 0 5 8 (-173368048372835) false).map Grid.toRows)
private def box36653_9_gram63_left : Option (Grid 11) := box36653_9_gram63_leftRows.map Grid.ofRows
private theorem box36653_9_gram63_left_eq : splitChild? row36653Orientation.signs box36653_9_gram63_run0 0 0 5 8 (-173368048372835) false = box36653_9_gram63_left := by decide +kernel

private def box36653_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram63_run0 0 0 5 8 (-173368048372835) true).map Grid.toRows)
private def box36653_9_gram63_right : Option (Grid 11) := box36653_9_gram63_rightRows.map Grid.ofRows
private theorem box36653_9_gram63_right_eq : splitChild? row36653Orientation.signs box36653_9_gram63_run0 0 0 5 8 (-173368048372835) true = box36653_9_gram63_right := by decide +kernel

private def box36653_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram63_left.bind (run row36653Orientation.signs 8 0xa054a083a3424380421054a8a28540818150))).map Grid.toRows)
private def box36653_9_gram64_run0 : Option (Grid 11) := box36653_9_gram64_run0Rows.map Grid.ofRows
private theorem box36653_9_gram64_run0_eq : (box36653_9_gram63_left.bind (run row36653Orientation.signs 8 0xa054a083a3424380421054a8a28540818150)) = box36653_9_gram64_run0 := by decide +kernel

private def box36653_9_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram64_run0.bind (run row36653Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36653_9_gram64_run8 : Option (Grid 11) := box36653_9_gram64_run8Rows.map Grid.ofRows
private theorem box36653_9_gram64_run8_eq : (box36653_9_gram64_run0.bind (run row36653Orientation.signs 1 0xa054)) = box36653_9_gram64_run8 := by decide +kernel

private theorem box36653_9_gram64_run : box36653_9_gram63_left.bind (run row36653Orientation.signs 9 0xa054a083a3424380421054a8a28540818150) = box36653_9_gram64_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa054a083a3424380421054a8a28540818150 box36653_9_gram64_run0_eq (box36653_9_gram64_run8_eq)

def box36653_9_gram64 : Tree 11 := .close 9 0xa054a083a3424380421054a8a28540818150
private theorem box36653_9_gram64_checked : box36653_9_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram64_run (by decide +kernel)

private def box36653_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram63_right.bind (run row36653Orientation.signs 8 0x80a5a083a3424286a285825064a850a8a685a085a054a083a052a342a285))).map Grid.toRows)
private def box36653_9_gram65_run0 : Option (Grid 11) := box36653_9_gram65_run0Rows.map Grid.ofRows
private theorem box36653_9_gram65_run0_eq : (box36653_9_gram63_right.bind (run row36653Orientation.signs 8 0x80a5a083a3424286a285825064a850a8a685a085a054a083a052a342a285)) = box36653_9_gram65_run0 := by decide +kernel

private def box36653_9_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram65_run0.bind (run row36653Orientation.signs 7 0x80a5a083a3424286a285825064a8))).map Grid.toRows)
private def box36653_9_gram65_run8 : Option (Grid 11) := box36653_9_gram65_run8Rows.map Grid.ofRows
private theorem box36653_9_gram65_run8_eq : (box36653_9_gram65_run0.bind (run row36653Orientation.signs 7 0x80a5a083a3424286a285825064a8)) = box36653_9_gram65_run8 := by decide +kernel

private theorem box36653_9_gram65_run : box36653_9_gram63_right.bind (run row36653Orientation.signs 15 0x80a5a083a3424286a285825064a850a8a685a085a054a083a052a342a285) = box36653_9_gram65_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x80a5a083a3424286a285825064a850a8a685a085a054a083a052a342a285 box36653_9_gram65_run0_eq (box36653_9_gram65_run8_eq)

def box36653_9_gram65 : Tree 11 := .close 15 0x80a5a083a3424286a285825064a850a8a685a085a054a083a052a342a285
private theorem box36653_9_gram65_checked : box36653_9_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram65_run (by decide +kernel)

def box36653_9_gram63 : Tree 11 := .split 8 0x42314380421032104081318081508210 5 8 (-173368048372835) box36653_9_gram64 box36653_9_gram65
private theorem box36653_9_gram63_checked : box36653_9_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram61_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram63_run box36653_9_gram63_left_eq box36653_9_gram63_right_eq box36653_9_gram64_checked box36653_9_gram65_checked

def box36653_9_gram61 : Tree 11 := .split 6 0xa052a2858210405181502150 0 8 (123071375937892) box36653_9_gram62 box36653_9_gram63
private theorem box36653_9_gram61_checked : box36653_9_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram60_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram61_run box36653_9_gram61_left_eq box36653_9_gram61_right_eq box36653_9_gram62_checked box36653_9_gram63_checked

private def box36653_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram60_right.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_9_gram66_run0 : Option (Grid 11) := box36653_9_gram66_run0Rows.map Grid.ofRows
private theorem box36653_9_gram66_run0_eq : (box36653_9_gram60_right.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_9_gram66_run0 := by decide +kernel

private theorem box36653_9_gram66_run : box36653_9_gram60_right.bind (run row36653Orientation.signs 2 0x81502150) = box36653_9_gram66_run0 :=
  box36653_9_gram66_run0_eq

private def box36653_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram66_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram66_left : Option (Grid 11) := box36653_9_gram66_leftRows.map Grid.ofRows
private theorem box36653_9_gram66_left_eq : splitChild? row36653Orientation.signs box36653_9_gram66_run0 0 0 0 8 (123071375937892) false = box36653_9_gram66_left := by decide +kernel

private def box36653_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram66_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram66_right : Option (Grid 11) := box36653_9_gram66_rightRows.map Grid.ofRows
private theorem box36653_9_gram66_right_eq : splitChild? row36653Orientation.signs box36653_9_gram66_run0 0 0 0 8 (123071375937892) true = box36653_9_gram66_right := by decide +kernel

private def box36653_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram66_left.bind (run row36653Orientation.signs 7 0xa054a052a285a083318081508210))).map Grid.toRows)
private def box36653_9_gram67_run0 : Option (Grid 11) := box36653_9_gram67_run0Rows.map Grid.ofRows
private theorem box36653_9_gram67_run0_eq : (box36653_9_gram66_left.bind (run row36653Orientation.signs 7 0xa054a052a285a083318081508210)) = box36653_9_gram67_run0 := by decide +kernel

private theorem box36653_9_gram67_run : box36653_9_gram66_left.bind (run row36653Orientation.signs 7 0xa054a052a285a083318081508210) = box36653_9_gram67_run0 :=
  box36653_9_gram67_run0_eq

private def box36653_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram67_run0 0 0 5 8 (-173368048372835) false).map Grid.toRows)
private def box36653_9_gram67_left : Option (Grid 11) := box36653_9_gram67_leftRows.map Grid.ofRows
private theorem box36653_9_gram67_left_eq : splitChild? row36653Orientation.signs box36653_9_gram67_run0 0 0 5 8 (-173368048372835) false = box36653_9_gram67_left := by decide +kernel

private def box36653_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram67_run0 0 0 5 8 (-173368048372835) true).map Grid.toRows)
private def box36653_9_gram67_right : Option (Grid 11) := box36653_9_gram67_rightRows.map Grid.ofRows
private theorem box36653_9_gram67_right_eq : splitChild? row36653Orientation.signs box36653_9_gram67_run0 0 0 5 8 (-173368048372835) true = box36653_9_gram67_right := by decide +kernel

private def box36653_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram67_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8))).map Grid.toRows)
private def box36653_9_gram68_run0 : Option (Grid 11) := box36653_9_gram68_run0Rows.map Grid.ofRows
private theorem box36653_9_gram68_run0_eq : (box36653_9_gram67_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8)) = box36653_9_gram68_run0 := by decide +kernel

private theorem box36653_9_gram68_run : box36653_9_gram67_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8) = box36653_9_gram68_run0 :=
  box36653_9_gram68_run0_eq

def box36653_9_gram68 : Tree 11 := .close 7 0xa083a360a685a054605265a854a8
private theorem box36653_9_gram68_checked : box36653_9_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram67_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram68_run (by decide +kernel)

private def box36653_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram67_right.bind (run row36653Orientation.signs 7 0xa85050a8a083a321a120a285a085))).map Grid.toRows)
private def box36653_9_gram69_run0 : Option (Grid 11) := box36653_9_gram69_run0Rows.map Grid.ofRows
private theorem box36653_9_gram69_run0_eq : (box36653_9_gram67_right.bind (run row36653Orientation.signs 7 0xa85050a8a083a321a120a285a085)) = box36653_9_gram69_run0 := by decide +kernel

private theorem box36653_9_gram69_run : box36653_9_gram67_right.bind (run row36653Orientation.signs 7 0xa85050a8a083a321a120a285a085) = box36653_9_gram69_run0 :=
  box36653_9_gram69_run0_eq

def box36653_9_gram69 : Tree 11 := .close 7 0xa85050a8a083a321a120a285a085
private theorem box36653_9_gram69_checked : box36653_9_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram67_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram69_run (by decide +kernel)

def box36653_9_gram67 : Tree 11 := .split 7 0xa054a052a285a083318081508210 5 8 (-173368048372835) box36653_9_gram68 box36653_9_gram69
private theorem box36653_9_gram67_checked : box36653_9_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram66_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram67_run box36653_9_gram67_left_eq box36653_9_gram67_right_eq box36653_9_gram68_checked box36653_9_gram69_checked

private def box36653_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram66_right.bind (run row36653Orientation.signs 5 0xa054a0524286a2858210))).map Grid.toRows)
private def box36653_9_gram70_run0 : Option (Grid 11) := box36653_9_gram70_run0Rows.map Grid.ofRows
private theorem box36653_9_gram70_run0_eq : (box36653_9_gram66_right.bind (run row36653Orientation.signs 5 0xa054a0524286a2858210)) = box36653_9_gram70_run0 := by decide +kernel

private theorem box36653_9_gram70_run : box36653_9_gram66_right.bind (run row36653Orientation.signs 5 0xa054a0524286a2858210) = box36653_9_gram70_run0 :=
  box36653_9_gram70_run0_eq

private def box36653_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram70_run0 0 0 5 8 (-173368048372835) false).map Grid.toRows)
private def box36653_9_gram70_left : Option (Grid 11) := box36653_9_gram70_leftRows.map Grid.ofRows
private theorem box36653_9_gram70_left_eq : splitChild? row36653Orientation.signs box36653_9_gram70_run0 0 0 5 8 (-173368048372835) false = box36653_9_gram70_left := by decide +kernel

private def box36653_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram70_run0 0 0 5 8 (-173368048372835) true).map Grid.toRows)
private def box36653_9_gram70_right : Option (Grid 11) := box36653_9_gram70_rightRows.map Grid.ofRows
private theorem box36653_9_gram70_right_eq : splitChild? row36653Orientation.signs box36653_9_gram70_run0 0 0 5 8 (-173368048372835) true = box36653_9_gram70_right := by decide +kernel

private def box36653_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram70_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580))).map Grid.toRows)
private def box36653_9_gram71_run0 : Option (Grid 11) := box36653_9_gram71_run0Rows.map Grid.ofRows
private theorem box36653_9_gram71_run0_eq : (box36653_9_gram70_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580)) = box36653_9_gram71_run0 := by decide +kernel

private theorem box36653_9_gram71_run : box36653_9_gram70_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580) = box36653_9_gram71_run0 :=
  box36653_9_gram71_run0_eq

def box36653_9_gram71 : Tree 11 := .close 7 0xa054a083a36054a8a68560526580
private theorem box36653_9_gram71_checked : box36653_9_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram70_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram71_run (by decide +kernel)

private def box36653_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram70_right.bind (run row36653Orientation.signs 8 0x30a880a550a4a054a083a380a360541040a5a083a342428664a232604286a68564a260524380421065a864a8a685a2854085))).map Grid.toRows)
private def box36653_9_gram72_run0 : Option (Grid 11) := box36653_9_gram72_run0Rows.map Grid.ofRows
private theorem box36653_9_gram72_run0_eq : (box36653_9_gram70_right.bind (run row36653Orientation.signs 8 0x30a880a550a4a054a083a380a360541040a5a083a342428664a232604286a68564a260524380421065a864a8a685a2854085)) = box36653_9_gram72_run0 := by decide +kernel

private def box36653_9_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram72_run0.bind (run row36653Orientation.signs 8 0x30a880a550a4a054a083a380a360541040a5a083a342428664a232604286a68564a2))).map Grid.toRows)
private def box36653_9_gram72_run8 : Option (Grid 11) := box36653_9_gram72_run8Rows.map Grid.ofRows
private theorem box36653_9_gram72_run8_eq : (box36653_9_gram72_run0.bind (run row36653Orientation.signs 8 0x30a880a550a4a054a083a380a360541040a5a083a342428664a232604286a68564a2)) = box36653_9_gram72_run8 := by decide +kernel

private def box36653_9_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram72_run8.bind (run row36653Orientation.signs 8 0x30a880a550a4a054a083a380a360541040a5))).map Grid.toRows)
private def box36653_9_gram72_run16 : Option (Grid 11) := box36653_9_gram72_run16Rows.map Grid.ofRows
private theorem box36653_9_gram72_run16_eq : (box36653_9_gram72_run8.bind (run row36653Orientation.signs 8 0x30a880a550a4a054a083a380a360541040a5)) = box36653_9_gram72_run16 := by decide +kernel

private def box36653_9_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram72_run16.bind (run row36653Orientation.signs 1 0x30a8))).map Grid.toRows)
private def box36653_9_gram72_run24 : Option (Grid 11) := box36653_9_gram72_run24Rows.map Grid.ofRows
private theorem box36653_9_gram72_run24_eq : (box36653_9_gram72_run16.bind (run row36653Orientation.signs 1 0x30a8)) = box36653_9_gram72_run24 := by decide +kernel

private theorem box36653_9_gram72_run : box36653_9_gram70_right.bind (run row36653Orientation.signs 25 0x30a880a550a4a054a083a380a360541040a5a083a342428664a232604286a68564a260524380421065a864a8a685a2854085) = box36653_9_gram72_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x30a880a550a4a054a083a380a360541040a5a083a342428664a232604286a68564a260524380421065a864a8a685a2854085 box36653_9_gram72_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x30a880a550a4a054a083a380a360541040a5a083a342428664a232604286a68564a2 box36653_9_gram72_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x30a880a550a4a054a083a380a360541040a5 box36653_9_gram72_run16_eq (box36653_9_gram72_run24_eq)))

def box36653_9_gram72 : Tree 11 := .close 25 0x30a880a550a4a054a083a380a360541040a5a083a342428664a232604286a68564a260524380421065a864a8a685a2854085
private theorem box36653_9_gram72_checked : box36653_9_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram70_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram72_run (by decide +kernel)

def box36653_9_gram70 : Tree 11 := .split 5 0xa054a0524286a2858210 5 8 (-173368048372835) box36653_9_gram71 box36653_9_gram72
private theorem box36653_9_gram70_checked : box36653_9_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram66_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram70_run box36653_9_gram70_left_eq box36653_9_gram70_right_eq box36653_9_gram71_checked box36653_9_gram72_checked

def box36653_9_gram66 : Tree 11 := .split 2 0x81502150 0 8 (123071375937892) box36653_9_gram67 box36653_9_gram70
private theorem box36653_9_gram66_checked : box36653_9_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram60_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram66_run box36653_9_gram66_left_eq box36653_9_gram66_right_eq box36653_9_gram67_checked box36653_9_gram70_checked

def box36653_9_gram60 : Tree 11 := .split 4 0xa15465a854a882a5 0 5 (72774703502950) box36653_9_gram61 box36653_9_gram66
private theorem box36653_9_gram60_checked : box36653_9_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram60_run box36653_9_gram60_left_eq box36653_9_gram60_right_eq box36653_9_gram61_checked box36653_9_gram66_checked

private def box36653_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram59_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_9_gram73_run0 : Option (Grid 11) := box36653_9_gram73_run0Rows.map Grid.ofRows
private theorem box36653_9_gram73_run0_eq : (box36653_9_gram59_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_9_gram73_run0 := by decide +kernel

private theorem box36653_9_gram73_run : box36653_9_gram59_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_9_gram73_run0 :=
  box36653_9_gram73_run0_eq

private def box36653_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram73_run0 0 0 0 5 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram73_left : Option (Grid 11) := box36653_9_gram73_leftRows.map Grid.ofRows
private theorem box36653_9_gram73_left_eq : splitChild? row36653Orientation.signs box36653_9_gram73_run0 0 0 0 5 (72774703502950) false = box36653_9_gram73_left := by decide +kernel

private def box36653_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram73_run0 0 0 0 5 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram73_right : Option (Grid 11) := box36653_9_gram73_rightRows.map Grid.ofRows
private theorem box36653_9_gram73_right_eq : splitChild? row36653Orientation.signs box36653_9_gram73_run0 0 0 0 5 (72774703502950) true = box36653_9_gram73_right := by decide +kernel

private def box36653_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram73_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram74_run0 : Option (Grid 11) := box36653_9_gram74_run0Rows.map Grid.ofRows
private theorem box36653_9_gram74_run0_eq : (box36653_9_gram73_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram74_run0 := by decide +kernel

private theorem box36653_9_gram74_run : box36653_9_gram73_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram74_run0 :=
  box36653_9_gram74_run0_eq

private def box36653_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram74_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram74_left : Option (Grid 11) := box36653_9_gram74_leftRows.map Grid.ofRows
private theorem box36653_9_gram74_left_eq : splitChild? row36653Orientation.signs box36653_9_gram74_run0 0 0 0 8 (123071375937892) false = box36653_9_gram74_left := by decide +kernel

private def box36653_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram74_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram74_right : Option (Grid 11) := box36653_9_gram74_rightRows.map Grid.ofRows
private theorem box36653_9_gram74_right_eq : splitChild? row36653Orientation.signs box36653_9_gram74_run0 0 0 0 8 (123071375937892) true = box36653_9_gram74_right := by decide +kernel

private def box36653_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram74_left.bind (run row36653Orientation.signs 5 0x80535380531031808150))).map Grid.toRows)
private def box36653_9_gram75_run0 : Option (Grid 11) := box36653_9_gram75_run0Rows.map Grid.ofRows
private theorem box36653_9_gram75_run0_eq : (box36653_9_gram74_left.bind (run row36653Orientation.signs 5 0x80535380531031808150)) = box36653_9_gram75_run0 := by decide +kernel

private theorem box36653_9_gram75_run : box36653_9_gram74_left.bind (run row36653Orientation.signs 5 0x80535380531031808150) = box36653_9_gram75_run0 :=
  box36653_9_gram75_run0_eq

def box36653_9_gram75 : Tree 11 := .close 5 0x80535380531031808150
private theorem box36653_9_gram75_checked : box36653_9_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram74_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram75_run (by decide +kernel)

private def box36653_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram74_right.bind (run row36653Orientation.signs 8 0xa085a083a052a34243814251423143803180815021508530a28550838053538053108210321031808150))).map Grid.toRows)
private def box36653_9_gram76_run0 : Option (Grid 11) := box36653_9_gram76_run0Rows.map Grid.ofRows
private theorem box36653_9_gram76_run0_eq : (box36653_9_gram74_right.bind (run row36653Orientation.signs 8 0xa085a083a052a34243814251423143803180815021508530a28550838053538053108210321031808150)) = box36653_9_gram76_run0 := by decide +kernel

private def box36653_9_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram76_run0.bind (run row36653Orientation.signs 8 0xa085a083a052a34243814251423143803180815021508530a285))).map Grid.toRows)
private def box36653_9_gram76_run8 : Option (Grid 11) := box36653_9_gram76_run8Rows.map Grid.ofRows
private theorem box36653_9_gram76_run8_eq : (box36653_9_gram76_run0.bind (run row36653Orientation.signs 8 0xa085a083a052a34243814251423143803180815021508530a285)) = box36653_9_gram76_run8 := by decide +kernel

private def box36653_9_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram76_run8.bind (run row36653Orientation.signs 5 0xa085a083a052a3424381))).map Grid.toRows)
private def box36653_9_gram76_run16 : Option (Grid 11) := box36653_9_gram76_run16Rows.map Grid.ofRows
private theorem box36653_9_gram76_run16_eq : (box36653_9_gram76_run8.bind (run row36653Orientation.signs 5 0xa085a083a052a3424381)) = box36653_9_gram76_run16 := by decide +kernel

private theorem box36653_9_gram76_run : box36653_9_gram74_right.bind (run row36653Orientation.signs 21 0xa085a083a052a34243814251423143803180815021508530a28550838053538053108210321031808150) = box36653_9_gram76_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa085a083a052a34243814251423143803180815021508530a28550838053538053108210321031808150 box36653_9_gram76_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa085a083a052a34243814251423143803180815021508530a285 box36653_9_gram76_run8_eq (box36653_9_gram76_run16_eq))

def box36653_9_gram76 : Tree 11 := .close 21 0xa085a083a052a34243814251423143803180815021508530a28550838053538053108210321031808150
private theorem box36653_9_gram76_checked : box36653_9_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram74_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram76_run (by decide +kernel)

def box36653_9_gram74 : Tree 11 := .split 1 0x2150 0 8 (123071375937892) box36653_9_gram75 box36653_9_gram76
private theorem box36653_9_gram74_checked : box36653_9_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram73_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram74_run box36653_9_gram74_left_eq box36653_9_gram74_right_eq box36653_9_gram75_checked box36653_9_gram76_checked

private def box36653_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram73_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram77_run0 : Option (Grid 11) := box36653_9_gram77_run0Rows.map Grid.ofRows
private theorem box36653_9_gram77_run0_eq : (box36653_9_gram73_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram77_run0 := by decide +kernel

private theorem box36653_9_gram77_run : box36653_9_gram73_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram77_run0 :=
  box36653_9_gram77_run0_eq

private def box36653_9_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram77_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram77_left : Option (Grid 11) := box36653_9_gram77_leftRows.map Grid.ofRows
private theorem box36653_9_gram77_left_eq : splitChild? row36653Orientation.signs box36653_9_gram77_run0 0 0 0 8 (123071375937892) false = box36653_9_gram77_left := by decide +kernel

private def box36653_9_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram77_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram77_right : Option (Grid 11) := box36653_9_gram77_rightRows.map Grid.ofRows
private theorem box36653_9_gram77_right_eq : splitChild? row36653Orientation.signs box36653_9_gram77_run0 0 0 0 8 (123071375937892) true = box36653_9_gram77_right := by decide +kernel

private def box36653_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram77_left.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250))).map Grid.toRows)
private def box36653_9_gram78_run0 : Option (Grid 11) := box36653_9_gram78_run0Rows.map Grid.ofRows
private theorem box36653_9_gram78_run0_eq : (box36653_9_gram77_left.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250)) = box36653_9_gram78_run0 := by decide +kernel

private theorem box36653_9_gram78_run : box36653_9_gram77_left.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250) = box36653_9_gram78_run0 :=
  box36653_9_gram78_run0_eq

private def box36653_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram78_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram78_left : Option (Grid 11) := box36653_9_gram78_leftRows.map Grid.ofRows
private theorem box36653_9_gram78_left_eq : splitChild? row36653Orientation.signs box36653_9_gram78_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram78_left := by decide +kernel

private def box36653_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram78_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram78_right : Option (Grid 11) := box36653_9_gram78_rightRows.map Grid.ofRows
private theorem box36653_9_gram78_right_eq : splitChild? row36653Orientation.signs box36653_9_gram78_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram78_right := by decide +kernel

private def box36653_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram78_left.bind (run row36653Orientation.signs 3 0xa85050a8a085))).map Grid.toRows)
private def box36653_9_gram79_run0 : Option (Grid 11) := box36653_9_gram79_run0Rows.map Grid.ofRows
private theorem box36653_9_gram79_run0_eq : (box36653_9_gram78_left.bind (run row36653Orientation.signs 3 0xa85050a8a085)) = box36653_9_gram79_run0 := by decide +kernel

private theorem box36653_9_gram79_run : box36653_9_gram78_left.bind (run row36653Orientation.signs 3 0xa85050a8a085) = box36653_9_gram79_run0 :=
  box36653_9_gram79_run0_eq

def box36653_9_gram79 : Tree 11 := .close 3 0xa85050a8a085
private theorem box36653_9_gram79_checked : box36653_9_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram78_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram79_run (by decide +kernel)

private def box36653_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram78_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_9_gram80_run0 : Option (Grid 11) := box36653_9_gram80_run0Rows.map Grid.ofRows
private theorem box36653_9_gram80_run0_eq : (box36653_9_gram78_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_9_gram80_run0 := by decide +kernel

private theorem box36653_9_gram80_run : box36653_9_gram78_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_9_gram80_run0 :=
  box36653_9_gram80_run0_eq

def box36653_9_gram80 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_9_gram80_checked : box36653_9_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram78_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram80_run (by decide +kernel)

def box36653_9_gram78 : Tree 11 := .split 5 0xa052a2858210a0838250 5 8 (-123071375937893) box36653_9_gram79 box36653_9_gram80
private theorem box36653_9_gram78_checked : box36653_9_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram77_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram78_run box36653_9_gram78_left_eq box36653_9_gram78_right_eq box36653_9_gram79_checked box36653_9_gram80_checked

private def box36653_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram77_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_9_gram81_run0 : Option (Grid 11) := box36653_9_gram81_run0Rows.map Grid.ofRows
private theorem box36653_9_gram81_run0_eq : (box36653_9_gram77_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_9_gram81_run0 := by decide +kernel

private theorem box36653_9_gram81_run : box36653_9_gram77_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_9_gram81_run0 :=
  box36653_9_gram81_run0_eq

private def box36653_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram81_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram81_left : Option (Grid 11) := box36653_9_gram81_leftRows.map Grid.ofRows
private theorem box36653_9_gram81_left_eq : splitChild? row36653Orientation.signs box36653_9_gram81_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram81_left := by decide +kernel

private def box36653_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram81_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram81_right : Option (Grid 11) := box36653_9_gram81_rightRows.map Grid.ofRows
private theorem box36653_9_gram81_right_eq : splitChild? row36653Orientation.signs box36653_9_gram81_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram81_right := by decide +kernel

private def box36653_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram81_left.bind (run row36653Orientation.signs 4 0xa052a285821053a8))).map Grid.toRows)
private def box36653_9_gram82_run0 : Option (Grid 11) := box36653_9_gram82_run0Rows.map Grid.ofRows
private theorem box36653_9_gram82_run0_eq : (box36653_9_gram81_left.bind (run row36653Orientation.signs 4 0xa052a285821053a8)) = box36653_9_gram82_run0 := by decide +kernel

private theorem box36653_9_gram82_run : box36653_9_gram81_left.bind (run row36653Orientation.signs 4 0xa052a285821053a8) = box36653_9_gram82_run0 :=
  box36653_9_gram82_run0_eq

private def box36653_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram82_run0 0 0 0 5 (85348871611685) false).map Grid.toRows)
private def box36653_9_gram82_left : Option (Grid 11) := box36653_9_gram82_leftRows.map Grid.ofRows
private theorem box36653_9_gram82_left_eq : splitChild? row36653Orientation.signs box36653_9_gram82_run0 0 0 0 5 (85348871611685) false = box36653_9_gram82_left := by decide +kernel

private def box36653_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram82_run0 0 0 0 5 (85348871611685) true).map Grid.toRows)
private def box36653_9_gram82_right : Option (Grid 11) := box36653_9_gram82_rightRows.map Grid.ofRows
private theorem box36653_9_gram82_right_eq : splitChild? row36653Orientation.signs box36653_9_gram82_run0 0 0 0 5 (85348871611685) true = box36653_9_gram82_right := by decide +kernel

private def box36653_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram82_left.bind (run row36653Orientation.signs 4 0x53a8a38553805310))).map Grid.toRows)
private def box36653_9_gram83_run0 : Option (Grid 11) := box36653_9_gram83_run0Rows.map Grid.ofRows
private theorem box36653_9_gram83_run0_eq : (box36653_9_gram82_left.bind (run row36653Orientation.signs 4 0x53a8a38553805310)) = box36653_9_gram83_run0 := by decide +kernel

private theorem box36653_9_gram83_run : box36653_9_gram82_left.bind (run row36653Orientation.signs 4 0x53a8a38553805310) = box36653_9_gram83_run0 :=
  box36653_9_gram83_run0_eq

def box36653_9_gram83 : Tree 11 := .close 4 0x53a8a38553805310
private theorem box36653_9_gram83_checked : box36653_9_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram82_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram83_run (by decide +kernel)

private def box36653_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram82_right.bind (run row36653Orientation.signs 7 0xa083a321a120a085318081502150))).map Grid.toRows)
private def box36653_9_gram84_run0 : Option (Grid 11) := box36653_9_gram84_run0Rows.map Grid.ofRows
private theorem box36653_9_gram84_run0_eq : (box36653_9_gram82_right.bind (run row36653Orientation.signs 7 0xa083a321a120a085318081502150)) = box36653_9_gram84_run0 := by decide +kernel

private theorem box36653_9_gram84_run : box36653_9_gram82_right.bind (run row36653Orientation.signs 7 0xa083a321a120a085318081502150) = box36653_9_gram84_run0 :=
  box36653_9_gram84_run0_eq

def box36653_9_gram84 : Tree 11 := .close 7 0xa083a321a120a085318081502150
private theorem box36653_9_gram84_checked : box36653_9_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram82_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram84_run (by decide +kernel)

def box36653_9_gram82 : Tree 11 := .split 4 0xa052a285821053a8 0 5 (85348871611685) box36653_9_gram83 box36653_9_gram84
private theorem box36653_9_gram82_checked : box36653_9_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram82_run box36653_9_gram82_left_eq box36653_9_gram82_right_eq box36653_9_gram83_checked box36653_9_gram84_checked

private def box36653_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram81_right.bind (run row36653Orientation.signs 8 0x30a5a385a08550838053a052538053a8a2858250))).map Grid.toRows)
private def box36653_9_gram85_run0 : Option (Grid 11) := box36653_9_gram85_run0Rows.map Grid.ofRows
private theorem box36653_9_gram85_run0_eq : (box36653_9_gram81_right.bind (run row36653Orientation.signs 8 0x30a5a385a08550838053a052538053a8a2858250)) = box36653_9_gram85_run0 := by decide +kernel

private def box36653_9_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram85_run0.bind (run row36653Orientation.signs 2 0x30a5a385))).map Grid.toRows)
private def box36653_9_gram85_run8 : Option (Grid 11) := box36653_9_gram85_run8Rows.map Grid.ofRows
private theorem box36653_9_gram85_run8_eq : (box36653_9_gram85_run0.bind (run row36653Orientation.signs 2 0x30a5a385)) = box36653_9_gram85_run8 := by decide +kernel

private theorem box36653_9_gram85_run : box36653_9_gram81_right.bind (run row36653Orientation.signs 10 0x30a5a385a08550838053a052538053a8a2858250) = box36653_9_gram85_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x30a5a385a08550838053a052538053a8a2858250 box36653_9_gram85_run0_eq (box36653_9_gram85_run8_eq)

def box36653_9_gram85 : Tree 11 := .close 10 0x30a5a385a08550838053a052538053a8a2858250
private theorem box36653_9_gram85_checked : box36653_9_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram81_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram85_run (by decide +kernel)

def box36653_9_gram81 : Tree 11 := .split 3 0x531031808150 5 8 (-123071375937893) box36653_9_gram82 box36653_9_gram85
private theorem box36653_9_gram81_checked : box36653_9_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram77_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram81_run box36653_9_gram81_left_eq box36653_9_gram81_right_eq box36653_9_gram82_checked box36653_9_gram85_checked

def box36653_9_gram77 : Tree 11 := .split 1 0x2150 0 8 (123071375937892) box36653_9_gram78 box36653_9_gram81
private theorem box36653_9_gram77_checked : box36653_9_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram73_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram77_run box36653_9_gram77_left_eq box36653_9_gram77_right_eq box36653_9_gram78_checked box36653_9_gram81_checked

def box36653_9_gram73 : Tree 11 := .split 1 0x53a8 0 5 (72774703502950) box36653_9_gram74 box36653_9_gram77
private theorem box36653_9_gram73_checked : box36653_9_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram73_run box36653_9_gram73_left_eq box36653_9_gram73_right_eq box36653_9_gram74_checked box36653_9_gram77_checked

def box36653_9_gram59 : Tree 11 := .split 0 0x0 5 8 (-148219712155364) box36653_9_gram60 box36653_9_gram73
private theorem box36653_9_gram59_checked : box36653_9_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram59_run box36653_9_gram59_left_eq box36653_9_gram59_right_eq box36653_9_gram60_checked box36653_9_gram73_checked

def box36653_9_gram55 : Tree 11 := .split 1 0xa083 0 5 (47626367285479) box36653_9_gram56 box36653_9_gram59
private theorem box36653_9_gram55_checked : box36653_9_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram55_run box36653_9_gram55_left_eq box36653_9_gram55_right_eq box36653_9_gram56_checked box36653_9_gram59_checked

private def box36653_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram54_right.bind (run row36653Orientation.signs 6 0x438082104210608340838130))).map Grid.toRows)
private def box36653_9_gram86_run0 : Option (Grid 11) := box36653_9_gram86_run0Rows.map Grid.ofRows
private theorem box36653_9_gram86_run0_eq : (box36653_9_gram54_right.bind (run row36653Orientation.signs 6 0x438082104210608340838130)) = box36653_9_gram86_run0 := by decide +kernel

private theorem box36653_9_gram86_run : box36653_9_gram54_right.bind (run row36653Orientation.signs 6 0x438082104210608340838130) = box36653_9_gram86_run0 :=
  box36653_9_gram86_run0_eq

private def box36653_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram86_run0 0 0 0 5 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram86_left : Option (Grid 11) := box36653_9_gram86_leftRows.map Grid.ofRows
private theorem box36653_9_gram86_left_eq : splitChild? row36653Orientation.signs box36653_9_gram86_run0 0 0 0 5 (47626367285479) false = box36653_9_gram86_left := by decide +kernel

private def box36653_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram86_run0 0 0 0 5 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram86_right : Option (Grid 11) := box36653_9_gram86_rightRows.map Grid.ofRows
private theorem box36653_9_gram86_right_eq : splitChild? row36653Orientation.signs box36653_9_gram86_run0 0 0 0 5 (47626367285479) true = box36653_9_gram86_right := by decide +kernel

private def box36653_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram86_left.bind (run row36653Orientation.signs 8 0x316061524251502153602150531050213160215031206152502121506520))).map Grid.toRows)
private def box36653_9_gram87_run0 : Option (Grid 11) := box36653_9_gram87_run0Rows.map Grid.ofRows
private theorem box36653_9_gram87_run0_eq : (box36653_9_gram86_left.bind (run row36653Orientation.signs 8 0x316061524251502153602150531050213160215031206152502121506520)) = box36653_9_gram87_run0 := by decide +kernel

private def box36653_9_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram87_run0.bind (run row36653Orientation.signs 7 0x3160615242515021536021505310))).map Grid.toRows)
private def box36653_9_gram87_run8 : Option (Grid 11) := box36653_9_gram87_run8Rows.map Grid.ofRows
private theorem box36653_9_gram87_run8_eq : (box36653_9_gram87_run0.bind (run row36653Orientation.signs 7 0x3160615242515021536021505310)) = box36653_9_gram87_run8 := by decide +kernel

private theorem box36653_9_gram87_run : box36653_9_gram86_left.bind (run row36653Orientation.signs 15 0x316061524251502153602150531050213160215031206152502121506520) = box36653_9_gram87_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x316061524251502153602150531050213160215031206152502121506520 box36653_9_gram87_run0_eq (box36653_9_gram87_run8_eq)

private def box36653_9_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram87_run8 0 0 5 8 (-148219712155364) false).map Grid.toRows)
private def box36653_9_gram87_left : Option (Grid 11) := box36653_9_gram87_leftRows.map Grid.ofRows
private theorem box36653_9_gram87_left_eq : splitChild? row36653Orientation.signs box36653_9_gram87_run8 0 0 5 8 (-148219712155364) false = box36653_9_gram87_left := by decide +kernel

private def box36653_9_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram87_run8 0 0 5 8 (-148219712155364) true).map Grid.toRows)
private def box36653_9_gram87_right : Option (Grid 11) := box36653_9_gram87_rightRows.map Grid.ofRows
private theorem box36653_9_gram87_right_eq : splitChild? row36653Orientation.signs box36653_9_gram87_run8 0 0 5 8 (-148219712155364) true = box36653_9_gram87_right := by decide +kernel

private def box36653_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram87_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a342438042103210a685a2544251405154a8a285))).map Grid.toRows)
private def box36653_9_gram88_run0 : Option (Grid 11) := box36653_9_gram88_run0Rows.map Grid.ofRows
private theorem box36653_9_gram88_run0_eq : (box36653_9_gram87_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a342438042103210a685a2544251405154a8a285)) = box36653_9_gram88_run0 := by decide +kernel

private def box36653_9_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram88_run0.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a3424380))).map Grid.toRows)
private def box36653_9_gram88_run8 : Option (Grid 11) := box36653_9_gram88_run8Rows.map Grid.ofRows
private theorem box36653_9_gram88_run8_eq : (box36653_9_gram88_run0.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a3424380)) = box36653_9_gram88_run8 := by decide +kernel

private def box36653_9_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram88_run8.bind (run row36653Orientation.signs 1 0x6350))).map Grid.toRows)
private def box36653_9_gram88_run16 : Option (Grid 11) := box36653_9_gram88_run16Rows.map Grid.ofRows
private theorem box36653_9_gram88_run16_eq : (box36653_9_gram88_run8.bind (run row36653Orientation.signs 1 0x6350)) = box36653_9_gram88_run16 := by decide +kernel

private theorem box36653_9_gram88_run : box36653_9_gram87_left.bind (run row36653Orientation.signs 17 0x6350653053a860a8a054a083a052a342438042103210a685a2544251405154a8a285) = box36653_9_gram88_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6350653053a860a8a054a083a052a342438042103210a685a2544251405154a8a285 box36653_9_gram88_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x6350653053a860a8a054a083a052a3424380 box36653_9_gram88_run8_eq (box36653_9_gram88_run16_eq))

def box36653_9_gram88 : Tree 11 := .close 17 0x6350653053a860a8a054a083a052a342438042103210a685a2544251405154a8a285
private theorem box36653_9_gram88_checked : box36653_9_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram87_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram88_run (by decide +kernel)

private def box36653_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram87_right.bind (run row36653Orientation.signs 8 0x6350653053a86052a3428530653053a8a28582503210))).map Grid.toRows)
private def box36653_9_gram89_run0 : Option (Grid 11) := box36653_9_gram89_run0Rows.map Grid.ofRows
private theorem box36653_9_gram89_run0_eq : (box36653_9_gram87_right.bind (run row36653Orientation.signs 8 0x6350653053a86052a3428530653053a8a28582503210)) = box36653_9_gram89_run0 := by decide +kernel

private def box36653_9_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram89_run0.bind (run row36653Orientation.signs 3 0x6350653053a8))).map Grid.toRows)
private def box36653_9_gram89_run8 : Option (Grid 11) := box36653_9_gram89_run8Rows.map Grid.ofRows
private theorem box36653_9_gram89_run8_eq : (box36653_9_gram89_run0.bind (run row36653Orientation.signs 3 0x6350653053a8)) = box36653_9_gram89_run8 := by decide +kernel

private theorem box36653_9_gram89_run : box36653_9_gram87_right.bind (run row36653Orientation.signs 11 0x6350653053a86052a3428530653053a8a28582503210) = box36653_9_gram89_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x6350653053a86052a3428530653053a8a28582503210 box36653_9_gram89_run0_eq (box36653_9_gram89_run8_eq)

def box36653_9_gram89 : Tree 11 := .close 11 0x6350653053a86052a3428530653053a8a28582503210
private theorem box36653_9_gram89_checked : box36653_9_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram87_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram89_run (by decide +kernel)

def box36653_9_gram87 : Tree 11 := .split 15 0x316061524251502153602150531050213160215031206152502121506520 5 8 (-148219712155364) box36653_9_gram88 box36653_9_gram89
private theorem box36653_9_gram87_checked : box36653_9_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram86_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram87_run box36653_9_gram87_left_eq box36653_9_gram87_right_eq box36653_9_gram88_checked box36653_9_gram89_checked

private theorem box36653_9_gram90_run : box36653_9_gram86_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram86_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram86_right

private def box36653_9_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram86_right 0 0 5 8 (-148219712155364) false).map Grid.toRows)
private def box36653_9_gram90_left : Option (Grid 11) := box36653_9_gram90_leftRows.map Grid.ofRows
private theorem box36653_9_gram90_left_eq : splitChild? row36653Orientation.signs box36653_9_gram86_right 0 0 5 8 (-148219712155364) false = box36653_9_gram90_left := by decide +kernel

private def box36653_9_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram86_right 0 0 5 8 (-148219712155364) true).map Grid.toRows)
private def box36653_9_gram90_right : Option (Grid 11) := box36653_9_gram90_rightRows.map Grid.ofRows
private theorem box36653_9_gram90_right_eq : splitChild? row36653Orientation.signs box36653_9_gram86_right 0 0 5 8 (-148219712155364) true = box36653_9_gram90_right := by decide +kernel

private def box36653_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram90_left.bind (run row36653Orientation.signs 6 0xa052a285318054a882a581a5))).map Grid.toRows)
private def box36653_9_gram91_run0 : Option (Grid 11) := box36653_9_gram91_run0Rows.map Grid.ofRows
private theorem box36653_9_gram91_run0_eq : (box36653_9_gram90_left.bind (run row36653Orientation.signs 6 0xa052a285318054a882a581a5)) = box36653_9_gram91_run0 := by decide +kernel

private theorem box36653_9_gram91_run : box36653_9_gram90_left.bind (run row36653Orientation.signs 6 0xa052a285318054a882a581a5) = box36653_9_gram91_run0 :=
  box36653_9_gram91_run0_eq

private def box36653_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram91_run0 0 0 0 5 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram91_left : Option (Grid 11) := box36653_9_gram91_leftRows.map Grid.ofRows
private theorem box36653_9_gram91_left_eq : splitChild? row36653Orientation.signs box36653_9_gram91_run0 0 0 0 5 (72774703502950) false = box36653_9_gram91_left := by decide +kernel

private def box36653_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram91_run0 0 0 0 5 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram91_right : Option (Grid 11) := box36653_9_gram91_rightRows.map Grid.ofRows
private theorem box36653_9_gram91_right_eq : splitChild? row36653Orientation.signs box36653_9_gram91_run0 0 0 0 5 (72774703502950) true = box36653_9_gram91_right := by decide +kernel

private def box36653_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram91_left.bind (run row36653Orientation.signs 8 0xa2858210421032104085a0523180815021505310))).map Grid.toRows)
private def box36653_9_gram92_run0 : Option (Grid 11) := box36653_9_gram92_run0Rows.map Grid.ofRows
private theorem box36653_9_gram92_run0_eq : (box36653_9_gram91_left.bind (run row36653Orientation.signs 8 0xa2858210421032104085a0523180815021505310)) = box36653_9_gram92_run0 := by decide +kernel

private def box36653_9_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram92_run0.bind (run row36653Orientation.signs 2 0xa2858210))).map Grid.toRows)
private def box36653_9_gram92_run8 : Option (Grid 11) := box36653_9_gram92_run8Rows.map Grid.ofRows
private theorem box36653_9_gram92_run8_eq : (box36653_9_gram92_run0.bind (run row36653Orientation.signs 2 0xa2858210)) = box36653_9_gram92_run8 := by decide +kernel

private theorem box36653_9_gram92_run : box36653_9_gram91_left.bind (run row36653Orientation.signs 10 0xa2858210421032104085a0523180815021505310) = box36653_9_gram92_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa2858210421032104085a0523180815021505310 box36653_9_gram92_run0_eq (box36653_9_gram92_run8_eq)

private def box36653_9_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram92_run8 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram92_left : Option (Grid 11) := box36653_9_gram92_leftRows.map Grid.ofRows
private theorem box36653_9_gram92_left_eq : splitChild? row36653Orientation.signs box36653_9_gram92_run8 0 0 0 8 (173368048372834) false = box36653_9_gram92_left := by decide +kernel

private def box36653_9_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram92_run8 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram92_right : Option (Grid 11) := box36653_9_gram92_rightRows.map Grid.ofRows
private theorem box36653_9_gram92_right_eq : splitChild? row36653Orientation.signs box36653_9_gram92_run8 0 0 0 8 (173368048372834) true = box36653_9_gram92_right := by decide +kernel

private def box36653_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram92_left.bind (run row36653Orientation.signs 8 0x6350653053a8a34243805360421040a5a083a3424380))).map Grid.toRows)
private def box36653_9_gram93_run0 : Option (Grid 11) := box36653_9_gram93_run0Rows.map Grid.ofRows
private theorem box36653_9_gram93_run0_eq : (box36653_9_gram92_left.bind (run row36653Orientation.signs 8 0x6350653053a8a34243805360421040a5a083a3424380)) = box36653_9_gram93_run0 := by decide +kernel

private def box36653_9_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram93_run0.bind (run row36653Orientation.signs 3 0x6350653053a8))).map Grid.toRows)
private def box36653_9_gram93_run8 : Option (Grid 11) := box36653_9_gram93_run8Rows.map Grid.ofRows
private theorem box36653_9_gram93_run8_eq : (box36653_9_gram93_run0.bind (run row36653Orientation.signs 3 0x6350653053a8)) = box36653_9_gram93_run8 := by decide +kernel

private theorem box36653_9_gram93_run : box36653_9_gram92_left.bind (run row36653Orientation.signs 11 0x6350653053a8a34243805360421040a5a083a3424380) = box36653_9_gram93_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x6350653053a8a34243805360421040a5a083a3424380 box36653_9_gram93_run0_eq (box36653_9_gram93_run8_eq)

def box36653_9_gram93 : Tree 11 := .close 11 0x6350653053a8a34243805360421040a5a083a3424380
private theorem box36653_9_gram93_checked : box36653_9_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram92_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram93_run (by decide +kernel)

private def box36653_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram92_right.bind (run row36653Orientation.signs 8 0xa054a063605354314380a36053603160635053a860a8a6854085a0836152a3424381423165804380318081508130))).map Grid.toRows)
private def box36653_9_gram94_run0 : Option (Grid 11) := box36653_9_gram94_run0Rows.map Grid.ofRows
private theorem box36653_9_gram94_run0_eq : (box36653_9_gram92_right.bind (run row36653Orientation.signs 8 0xa054a063605354314380a36053603160635053a860a8a6854085a0836152a3424381423165804380318081508130)) = box36653_9_gram94_run0 := by decide +kernel

private def box36653_9_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram94_run0.bind (run row36653Orientation.signs 8 0xa054a063605354314380a36053603160635053a860a8a6854085a0836152))).map Grid.toRows)
private def box36653_9_gram94_run8 : Option (Grid 11) := box36653_9_gram94_run8Rows.map Grid.ofRows
private theorem box36653_9_gram94_run8_eq : (box36653_9_gram94_run0.bind (run row36653Orientation.signs 8 0xa054a063605354314380a36053603160635053a860a8a6854085a0836152)) = box36653_9_gram94_run8 := by decide +kernel

private def box36653_9_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram94_run8.bind (run row36653Orientation.signs 7 0xa054a063605354314380a3605360))).map Grid.toRows)
private def box36653_9_gram94_run16 : Option (Grid 11) := box36653_9_gram94_run16Rows.map Grid.ofRows
private theorem box36653_9_gram94_run16_eq : (box36653_9_gram94_run8.bind (run row36653Orientation.signs 7 0xa054a063605354314380a3605360)) = box36653_9_gram94_run16 := by decide +kernel

private theorem box36653_9_gram94_run : box36653_9_gram92_right.bind (run row36653Orientation.signs 23 0xa054a063605354314380a36053603160635053a860a8a6854085a0836152a3424381423165804380318081508130) = box36653_9_gram94_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa054a063605354314380a36053603160635053a860a8a6854085a0836152a3424381423165804380318081508130 box36653_9_gram94_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa054a063605354314380a36053603160635053a860a8a6854085a0836152 box36653_9_gram94_run8_eq (box36653_9_gram94_run16_eq))

def box36653_9_gram94 : Tree 11 := .close 23 0xa054a063605354314380a36053603160635053a860a8a6854085a0836152a3424381423165804380318081508130
private theorem box36653_9_gram94_checked : box36653_9_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram92_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram94_run (by decide +kernel)

def box36653_9_gram92 : Tree 11 := .split 10 0xa2858210421032104085a0523180815021505310 0 8 (173368048372834) box36653_9_gram93 box36653_9_gram94
private theorem box36653_9_gram92_checked : box36653_9_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram91_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram92_run box36653_9_gram92_left_eq box36653_9_gram92_right_eq box36653_9_gram93_checked box36653_9_gram94_checked

private def box36653_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram91_right.bind (run row36653Orientation.signs 8 0x53a84286a342641042866184a285a0544380536032606410541082104210408561526052658081502150))).map Grid.toRows)
private def box36653_9_gram95_run0 : Option (Grid 11) := box36653_9_gram95_run0Rows.map Grid.ofRows
private theorem box36653_9_gram95_run0_eq : (box36653_9_gram91_right.bind (run row36653Orientation.signs 8 0x53a84286a342641042866184a285a0544380536032606410541082104210408561526052658081502150)) = box36653_9_gram95_run0 := by decide +kernel

private def box36653_9_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram95_run0.bind (run row36653Orientation.signs 8 0x53a84286a342641042866184a285a05443805360326064105410))).map Grid.toRows)
private def box36653_9_gram95_run8 : Option (Grid 11) := box36653_9_gram95_run8Rows.map Grid.ofRows
private theorem box36653_9_gram95_run8_eq : (box36653_9_gram95_run0.bind (run row36653Orientation.signs 8 0x53a84286a342641042866184a285a05443805360326064105410)) = box36653_9_gram95_run8 := by decide +kernel

private def box36653_9_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram95_run8.bind (run row36653Orientation.signs 5 0x53a84286a34264104286))).map Grid.toRows)
private def box36653_9_gram95_run16 : Option (Grid 11) := box36653_9_gram95_run16Rows.map Grid.ofRows
private theorem box36653_9_gram95_run16_eq : (box36653_9_gram95_run8.bind (run row36653Orientation.signs 5 0x53a84286a34264104286)) = box36653_9_gram95_run16 := by decide +kernel

private theorem box36653_9_gram95_run : box36653_9_gram91_right.bind (run row36653Orientation.signs 21 0x53a84286a342641042866184a285a0544380536032606410541082104210408561526052658081502150) = box36653_9_gram95_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x53a84286a342641042866184a285a0544380536032606410541082104210408561526052658081502150 box36653_9_gram95_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x53a84286a342641042866184a285a05443805360326064105410 box36653_9_gram95_run8_eq (box36653_9_gram95_run16_eq))

private def box36653_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram95_run16 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram95_left : Option (Grid 11) := box36653_9_gram95_leftRows.map Grid.ofRows
private theorem box36653_9_gram95_left_eq : splitChild? row36653Orientation.signs box36653_9_gram95_run16 0 0 0 8 (173368048372834) false = box36653_9_gram95_left := by decide +kernel

private def box36653_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram95_run16 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram95_right : Option (Grid 11) := box36653_9_gram95_rightRows.map Grid.ofRows
private theorem box36653_9_gram95_right_eq : splitChild? row36653Orientation.signs box36653_9_gram95_run16 0 0 0 8 (173368048372834) true = box36653_9_gram95_right := by decide +kernel

private def box36653_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram95_left.bind (run row36653Orientation.signs 8 0x54a3a45354a0a360a4504350541053a840a5a083a3424380))).map Grid.toRows)
private def box36653_9_gram96_run0 : Option (Grid 11) := box36653_9_gram96_run0Rows.map Grid.ofRows
private theorem box36653_9_gram96_run0_eq : (box36653_9_gram95_left.bind (run row36653Orientation.signs 8 0x54a3a45354a0a360a4504350541053a840a5a083a3424380)) = box36653_9_gram96_run0 := by decide +kernel

private def box36653_9_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram96_run0.bind (run row36653Orientation.signs 4 0x54a3a45354a0a360))).map Grid.toRows)
private def box36653_9_gram96_run8 : Option (Grid 11) := box36653_9_gram96_run8Rows.map Grid.ofRows
private theorem box36653_9_gram96_run8_eq : (box36653_9_gram96_run0.bind (run row36653Orientation.signs 4 0x54a3a45354a0a360)) = box36653_9_gram96_run8 := by decide +kernel

private theorem box36653_9_gram96_run : box36653_9_gram95_left.bind (run row36653Orientation.signs 12 0x54a3a45354a0a360a4504350541053a840a5a083a3424380) = box36653_9_gram96_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x54a3a45354a0a360a4504350541053a840a5a083a3424380 box36653_9_gram96_run0_eq (box36653_9_gram96_run8_eq)

def box36653_9_gram96 : Tree 11 := .close 12 0x54a3a45354a0a360a4504350541053a840a5a083a3424380
private theorem box36653_9_gram96_checked : box36653_9_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram95_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram96_run (by decide +kernel)

private def box36653_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram95_right.bind (run row36653Orientation.signs 8 0xa54353814381a3515431a1603160a6506350435053a8a6856184a354a0836052a34243814081643165804380318081508130))).map Grid.toRows)
private def box36653_9_gram97_run0 : Option (Grid 11) := box36653_9_gram97_run0Rows.map Grid.ofRows
private theorem box36653_9_gram97_run0_eq : (box36653_9_gram95_right.bind (run row36653Orientation.signs 8 0xa54353814381a3515431a1603160a6506350435053a8a6856184a354a0836052a34243814081643165804380318081508130)) = box36653_9_gram97_run0 := by decide +kernel

private def box36653_9_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram97_run0.bind (run row36653Orientation.signs 8 0xa54353814381a3515431a1603160a6506350435053a8a6856184a354a0836052a342))).map Grid.toRows)
private def box36653_9_gram97_run8 : Option (Grid 11) := box36653_9_gram97_run8Rows.map Grid.ofRows
private theorem box36653_9_gram97_run8_eq : (box36653_9_gram97_run0.bind (run row36653Orientation.signs 8 0xa54353814381a3515431a1603160a6506350435053a8a6856184a354a0836052a342)) = box36653_9_gram97_run8 := by decide +kernel

private def box36653_9_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram97_run8.bind (run row36653Orientation.signs 8 0xa54353814381a3515431a1603160a6506350))).map Grid.toRows)
private def box36653_9_gram97_run16 : Option (Grid 11) := box36653_9_gram97_run16Rows.map Grid.ofRows
private theorem box36653_9_gram97_run16_eq : (box36653_9_gram97_run8.bind (run row36653Orientation.signs 8 0xa54353814381a3515431a1603160a6506350)) = box36653_9_gram97_run16 := by decide +kernel

private def box36653_9_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram97_run16.bind (run row36653Orientation.signs 1 0xa543))).map Grid.toRows)
private def box36653_9_gram97_run24 : Option (Grid 11) := box36653_9_gram97_run24Rows.map Grid.ofRows
private theorem box36653_9_gram97_run24_eq : (box36653_9_gram97_run16.bind (run row36653Orientation.signs 1 0xa543)) = box36653_9_gram97_run24 := by decide +kernel

private theorem box36653_9_gram97_run : box36653_9_gram95_right.bind (run row36653Orientation.signs 25 0xa54353814381a3515431a1603160a6506350435053a8a6856184a354a0836052a34243814081643165804380318081508130) = box36653_9_gram97_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0xa54353814381a3515431a1603160a6506350435053a8a6856184a354a0836052a34243814081643165804380318081508130 box36653_9_gram97_run0_eq (run_from_eq row36653Orientation.signs 8 9 0xa54353814381a3515431a1603160a6506350435053a8a6856184a354a0836052a342 box36653_9_gram97_run8_eq (run_from_eq row36653Orientation.signs 8 1 0xa54353814381a3515431a1603160a6506350 box36653_9_gram97_run16_eq (box36653_9_gram97_run24_eq)))

def box36653_9_gram97 : Tree 11 := .close 25 0xa54353814381a3515431a1603160a6506350435053a8a6856184a354a0836052a34243814081643165804380318081508130
private theorem box36653_9_gram97_checked : box36653_9_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram95_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram97_run (by decide +kernel)

def box36653_9_gram95 : Tree 11 := .split 21 0x53a84286a342641042866184a285a0544380536032606410541082104210408561526052658081502150 0 8 (173368048372834) box36653_9_gram96 box36653_9_gram97
private theorem box36653_9_gram95_checked : box36653_9_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram91_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram95_run box36653_9_gram95_left_eq box36653_9_gram95_right_eq box36653_9_gram96_checked box36653_9_gram97_checked

def box36653_9_gram91 : Tree 11 := .split 6 0xa052a285318054a882a581a5 0 5 (72774703502950) box36653_9_gram92 box36653_9_gram95
private theorem box36653_9_gram91_checked : box36653_9_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram90_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram91_run box36653_9_gram91_left_eq box36653_9_gram91_right_eq box36653_9_gram92_checked box36653_9_gram95_checked

private theorem box36653_9_gram98_run : box36653_9_gram90_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram90_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram90_right

private def box36653_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram90_right 0 0 0 5 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram98_left : Option (Grid 11) := box36653_9_gram98_leftRows.map Grid.ofRows
private theorem box36653_9_gram98_left_eq : splitChild? row36653Orientation.signs box36653_9_gram90_right 0 0 0 5 (72774703502950) false = box36653_9_gram98_left := by decide +kernel

private def box36653_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram90_right 0 0 0 5 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram98_right : Option (Grid 11) := box36653_9_gram98_rightRows.map Grid.ofRows
private theorem box36653_9_gram98_right_eq : splitChild? row36653Orientation.signs box36653_9_gram90_right 0 0 0 5 (72774703502950) true = box36653_9_gram98_right := by decide +kernel

private def box36653_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram98_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram99_run0 : Option (Grid 11) := box36653_9_gram99_run0Rows.map Grid.ofRows
private theorem box36653_9_gram99_run0_eq : (box36653_9_gram98_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram99_run0 := by decide +kernel

private theorem box36653_9_gram99_run : box36653_9_gram98_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram99_run0 :=
  box36653_9_gram99_run0_eq

private def box36653_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram99_run0 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram99_left : Option (Grid 11) := box36653_9_gram99_leftRows.map Grid.ofRows
private theorem box36653_9_gram99_left_eq : splitChild? row36653Orientation.signs box36653_9_gram99_run0 0 0 0 8 (173368048372834) false = box36653_9_gram99_left := by decide +kernel

private def box36653_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram99_run0 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram99_right : Option (Grid 11) := box36653_9_gram99_rightRows.map Grid.ofRows
private theorem box36653_9_gram99_right_eq : splitChild? row36653Orientation.signs box36653_9_gram99_run0 0 0 0 8 (173368048372834) true = box36653_9_gram99_right := by decide +kernel

private def box36653_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram99_left.bind (run row36653Orientation.signs 8 0x8350853053a85083a342a285853053a8a342538043805360531042103210a28540834380318081508210))).map Grid.toRows)
private def box36653_9_gram100_run0 : Option (Grid 11) := box36653_9_gram100_run0Rows.map Grid.ofRows
private theorem box36653_9_gram100_run0_eq : (box36653_9_gram99_left.bind (run row36653Orientation.signs 8 0x8350853053a85083a342a285853053a8a342538043805360531042103210a28540834380318081508210)) = box36653_9_gram100_run0 := by decide +kernel

private def box36653_9_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram100_run0.bind (run row36653Orientation.signs 8 0x8350853053a85083a342a285853053a8a3425380438053605310))).map Grid.toRows)
private def box36653_9_gram100_run8 : Option (Grid 11) := box36653_9_gram100_run8Rows.map Grid.ofRows
private theorem box36653_9_gram100_run8_eq : (box36653_9_gram100_run0.bind (run row36653Orientation.signs 8 0x8350853053a85083a342a285853053a8a3425380438053605310)) = box36653_9_gram100_run8 := by decide +kernel

private def box36653_9_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram100_run8.bind (run row36653Orientation.signs 5 0x8350853053a85083a342))).map Grid.toRows)
private def box36653_9_gram100_run16 : Option (Grid 11) := box36653_9_gram100_run16Rows.map Grid.ofRows
private theorem box36653_9_gram100_run16_eq : (box36653_9_gram100_run8.bind (run row36653Orientation.signs 5 0x8350853053a85083a342)) = box36653_9_gram100_run16 := by decide +kernel

private theorem box36653_9_gram100_run : box36653_9_gram99_left.bind (run row36653Orientation.signs 21 0x8350853053a85083a342a285853053a8a342538043805360531042103210a28540834380318081508210) = box36653_9_gram100_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x8350853053a85083a342a285853053a8a342538043805360531042103210a28540834380318081508210 box36653_9_gram100_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x8350853053a85083a342a285853053a8a3425380438053605310 box36653_9_gram100_run8_eq (box36653_9_gram100_run16_eq))

def box36653_9_gram100 : Tree 11 := .close 21 0x8350853053a85083a342a285853053a8a342538043805360531042103210a28540834380318081508210
private theorem box36653_9_gram100_checked : box36653_9_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram99_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram100_run (by decide +kernel)

private def box36653_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram99_right.bind (run row36653Orientation.signs 8 0x53a8a342438053606520531042103210a2856083408343803180815081308210))).map Grid.toRows)
private def box36653_9_gram101_run0 : Option (Grid 11) := box36653_9_gram101_run0Rows.map Grid.ofRows
private theorem box36653_9_gram101_run0_eq : (box36653_9_gram99_right.bind (run row36653Orientation.signs 8 0x53a8a342438053606520531042103210a2856083408343803180815081308210)) = box36653_9_gram101_run0 := by decide +kernel

private def box36653_9_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram101_run0.bind (run row36653Orientation.signs 8 0x53a8a342438053606520531042103210))).map Grid.toRows)
private def box36653_9_gram101_run8 : Option (Grid 11) := box36653_9_gram101_run8Rows.map Grid.ofRows
private theorem box36653_9_gram101_run8_eq : (box36653_9_gram101_run0.bind (run row36653Orientation.signs 8 0x53a8a342438053606520531042103210)) = box36653_9_gram101_run8 := by decide +kernel

private theorem box36653_9_gram101_run : box36653_9_gram99_right.bind (run row36653Orientation.signs 16 0x53a8a342438053606520531042103210a2856083408343803180815081308210) = box36653_9_gram101_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x53a8a342438053606520531042103210a2856083408343803180815081308210 box36653_9_gram101_run0_eq (box36653_9_gram101_run8_eq)

def box36653_9_gram101 : Tree 11 := .close 16 0x53a8a342438053606520531042103210a2856083408343803180815081308210
private theorem box36653_9_gram101_checked : box36653_9_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram99_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram101_run (by decide +kernel)

def box36653_9_gram99 : Tree 11 := .split 1 0x2150 0 8 (173368048372834) box36653_9_gram100 box36653_9_gram101
private theorem box36653_9_gram99_checked : box36653_9_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram98_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram99_run box36653_9_gram99_left_eq box36653_9_gram99_right_eq box36653_9_gram100_checked box36653_9_gram101_checked

private def box36653_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram98_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram102_run0 : Option (Grid 11) := box36653_9_gram102_run0Rows.map Grid.ofRows
private theorem box36653_9_gram102_run0_eq : (box36653_9_gram98_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram102_run0 := by decide +kernel

private theorem box36653_9_gram102_run : box36653_9_gram98_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram102_run0 :=
  box36653_9_gram102_run0_eq

private def box36653_9_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram102_run0 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram102_left : Option (Grid 11) := box36653_9_gram102_leftRows.map Grid.ofRows
private theorem box36653_9_gram102_left_eq : splitChild? row36653Orientation.signs box36653_9_gram102_run0 0 0 0 8 (173368048372834) false = box36653_9_gram102_left := by decide +kernel

private def box36653_9_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram102_run0 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram102_right : Option (Grid 11) := box36653_9_gram102_rightRows.map Grid.ofRows
private theorem box36653_9_gram102_right_eq : splitChild? row36653Orientation.signs box36653_9_gram102_run0 0 0 0 8 (173368048372834) true = box36653_9_gram102_right := by decide +kernel

private def box36653_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram102_left.bind (run row36653Orientation.signs 7 0x4380421040835310318081508210))).map Grid.toRows)
private def box36653_9_gram103_run0 : Option (Grid 11) := box36653_9_gram103_run0Rows.map Grid.ofRows
private theorem box36653_9_gram103_run0_eq : (box36653_9_gram102_left.bind (run row36653Orientation.signs 7 0x4380421040835310318081508210)) = box36653_9_gram103_run0 := by decide +kernel

private theorem box36653_9_gram103_run : box36653_9_gram102_left.bind (run row36653Orientation.signs 7 0x4380421040835310318081508210) = box36653_9_gram103_run0 :=
  box36653_9_gram103_run0_eq

private def box36653_9_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram103_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram103_left : Option (Grid 11) := box36653_9_gram103_leftRows.map Grid.ofRows
private theorem box36653_9_gram103_left_eq : splitChild? row36653Orientation.signs box36653_9_gram103_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram103_left := by decide +kernel

private def box36653_9_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram103_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram103_right : Option (Grid 11) := box36653_9_gram103_rightRows.map Grid.ofRows
private theorem box36653_9_gram103_right_eq : splitChild? row36653Orientation.signs box36653_9_gram103_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram103_right := by decide +kernel

private def box36653_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram103_left.bind (run row36653Orientation.signs 2 0x3260a285))).map Grid.toRows)
private def box36653_9_gram104_run0 : Option (Grid 11) := box36653_9_gram104_run0Rows.map Grid.ofRows
private theorem box36653_9_gram104_run0_eq : (box36653_9_gram103_left.bind (run row36653Orientation.signs 2 0x3260a285)) = box36653_9_gram104_run0 := by decide +kernel

private theorem box36653_9_gram104_run : box36653_9_gram103_left.bind (run row36653Orientation.signs 2 0x3260a285) = box36653_9_gram104_run0 :=
  box36653_9_gram104_run0_eq

private def box36653_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram104_run0 0 0 0 5 (85348871611685) false).map Grid.toRows)
private def box36653_9_gram104_left : Option (Grid 11) := box36653_9_gram104_leftRows.map Grid.ofRows
private theorem box36653_9_gram104_left_eq : splitChild? row36653Orientation.signs box36653_9_gram104_run0 0 0 0 5 (85348871611685) false = box36653_9_gram104_left := by decide +kernel

private def box36653_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram104_run0 0 0 0 5 (85348871611685) true).map Grid.toRows)
private def box36653_9_gram104_right : Option (Grid 11) := box36653_9_gram104_rightRows.map Grid.ofRows
private theorem box36653_9_gram104_right_eq : splitChild? row36653Orientation.signs box36653_9_gram104_run0 0 0 0 5 (85348871611685) true = box36653_9_gram104_right := by decide +kernel

private def box36653_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram104_left.bind (run row36653Orientation.signs 8 0xa085a054a083a3515431a3213150a12053a8a083a152a052a342423153803180536081502150))).map Grid.toRows)
private def box36653_9_gram105_run0 : Option (Grid 11) := box36653_9_gram105_run0Rows.map Grid.ofRows
private theorem box36653_9_gram105_run0_eq : (box36653_9_gram104_left.bind (run row36653Orientation.signs 8 0xa085a054a083a3515431a3213150a12053a8a083a152a052a342423153803180536081502150)) = box36653_9_gram105_run0 := by decide +kernel

private def box36653_9_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram105_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a3515431a3213150a12053a8a083a152))).map Grid.toRows)
private def box36653_9_gram105_run8 : Option (Grid 11) := box36653_9_gram105_run8Rows.map Grid.ofRows
private theorem box36653_9_gram105_run8_eq : (box36653_9_gram105_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a3515431a3213150a12053a8a083a152)) = box36653_9_gram105_run8 := by decide +kernel

private def box36653_9_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram105_run8.bind (run row36653Orientation.signs 3 0xa085a054a083))).map Grid.toRows)
private def box36653_9_gram105_run16 : Option (Grid 11) := box36653_9_gram105_run16Rows.map Grid.ofRows
private theorem box36653_9_gram105_run16_eq : (box36653_9_gram105_run8.bind (run row36653Orientation.signs 3 0xa085a054a083)) = box36653_9_gram105_run16 := by decide +kernel

private theorem box36653_9_gram105_run : box36653_9_gram104_left.bind (run row36653Orientation.signs 19 0xa085a054a083a3515431a3213150a12053a8a083a152a052a342423153803180536081502150) = box36653_9_gram105_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa085a054a083a3515431a3213150a12053a8a083a152a052a342423153803180536081502150 box36653_9_gram105_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa085a054a083a3515431a3213150a12053a8a083a152 box36653_9_gram105_run8_eq (box36653_9_gram105_run16_eq))

def box36653_9_gram105 : Tree 11 := .close 19 0xa085a054a083a3515431a3213150a12053a8a083a152a052a342423153803180536081502150
private theorem box36653_9_gram105_checked : box36653_9_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram104_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram105_run (by decide +kernel)

private def box36653_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram104_right.bind (run row36653Orientation.signs 8 0x53a8a3545431a321315053a8a32143805360326054104085a15260526580318081502150))).map Grid.toRows)
private def box36653_9_gram106_run0 : Option (Grid 11) := box36653_9_gram106_run0Rows.map Grid.ofRows
private theorem box36653_9_gram106_run0_eq : (box36653_9_gram104_right.bind (run row36653Orientation.signs 8 0x53a8a3545431a321315053a8a32143805360326054104085a15260526580318081502150)) = box36653_9_gram106_run0 := by decide +kernel

private def box36653_9_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram106_run0.bind (run row36653Orientation.signs 8 0x53a8a3545431a321315053a8a321438053603260))).map Grid.toRows)
private def box36653_9_gram106_run8 : Option (Grid 11) := box36653_9_gram106_run8Rows.map Grid.ofRows
private theorem box36653_9_gram106_run8_eq : (box36653_9_gram106_run0.bind (run row36653Orientation.signs 8 0x53a8a3545431a321315053a8a321438053603260)) = box36653_9_gram106_run8 := by decide +kernel

private def box36653_9_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram106_run8.bind (run row36653Orientation.signs 2 0x53a8a354))).map Grid.toRows)
private def box36653_9_gram106_run16 : Option (Grid 11) := box36653_9_gram106_run16Rows.map Grid.ofRows
private theorem box36653_9_gram106_run16_eq : (box36653_9_gram106_run8.bind (run row36653Orientation.signs 2 0x53a8a354)) = box36653_9_gram106_run16 := by decide +kernel

private theorem box36653_9_gram106_run : box36653_9_gram104_right.bind (run row36653Orientation.signs 18 0x53a8a3545431a321315053a8a32143805360326054104085a15260526580318081502150) = box36653_9_gram106_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x53a8a3545431a321315053a8a32143805360326054104085a15260526580318081502150 box36653_9_gram106_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x53a8a3545431a321315053a8a321438053603260 box36653_9_gram106_run8_eq (box36653_9_gram106_run16_eq))

def box36653_9_gram106 : Tree 11 := .close 18 0x53a8a3545431a321315053a8a32143805360326054104085a15260526580318081502150
private theorem box36653_9_gram106_checked : box36653_9_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram104_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram106_run (by decide +kernel)

def box36653_9_gram104 : Tree 11 := .split 2 0x3260a285 0 5 (85348871611685) box36653_9_gram105 box36653_9_gram106
private theorem box36653_9_gram104_checked : box36653_9_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram103_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram104_run box36653_9_gram104_left_eq box36653_9_gram104_right_eq box36653_9_gram105_checked box36653_9_gram106_checked

private def box36653_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram103_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_9_gram107_run0 : Option (Grid 11) := box36653_9_gram107_run0Rows.map Grid.ofRows
private theorem box36653_9_gram107_run0_eq : (box36653_9_gram103_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_9_gram107_run0 := by decide +kernel

private theorem box36653_9_gram107_run : box36653_9_gram103_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_9_gram107_run0 :=
  box36653_9_gram107_run0_eq

private def box36653_9_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram107_run0 0 0 0 5 (85348871611685) false).map Grid.toRows)
private def box36653_9_gram107_left : Option (Grid 11) := box36653_9_gram107_leftRows.map Grid.ofRows
private theorem box36653_9_gram107_left_eq : splitChild? row36653Orientation.signs box36653_9_gram107_run0 0 0 0 5 (85348871611685) false = box36653_9_gram107_left := by decide +kernel

private def box36653_9_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram107_run0 0 0 0 5 (85348871611685) true).map Grid.toRows)
private def box36653_9_gram107_right : Option (Grid 11) := box36653_9_gram107_rightRows.map Grid.ofRows
private theorem box36653_9_gram107_right_eq : splitChild? row36653Orientation.signs box36653_9_gram107_run0 0 0 0 5 (85348871611685) true = box36653_9_gram107_right := by decide +kernel

private def box36653_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram107_left.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_9_gram108_run0 : Option (Grid 11) := box36653_9_gram108_run0Rows.map Grid.ofRows
private theorem box36653_9_gram108_run0_eq : (box36653_9_gram107_left.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_9_gram108_run0 := by decide +kernel

private theorem box36653_9_gram108_run : box36653_9_gram107_left.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_9_gram108_run0 :=
  box36653_9_gram108_run0_eq

def box36653_9_gram108 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_9_gram108_checked : box36653_9_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram107_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram108_run (by decide +kernel)

private def box36653_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram107_right.bind (run row36653Orientation.signs 8 0x53a8a3213150a285a1855380318081502150))).map Grid.toRows)
private def box36653_9_gram109_run0 : Option (Grid 11) := box36653_9_gram109_run0Rows.map Grid.ofRows
private theorem box36653_9_gram109_run0_eq : (box36653_9_gram107_right.bind (run row36653Orientation.signs 8 0x53a8a3213150a285a1855380318081502150)) = box36653_9_gram109_run0 := by decide +kernel

private def box36653_9_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram109_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_9_gram109_run8 : Option (Grid 11) := box36653_9_gram109_run8Rows.map Grid.ofRows
private theorem box36653_9_gram109_run8_eq : (box36653_9_gram109_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_9_gram109_run8 := by decide +kernel

private theorem box36653_9_gram109_run : box36653_9_gram107_right.bind (run row36653Orientation.signs 9 0x53a8a3213150a285a1855380318081502150) = box36653_9_gram109_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a3213150a285a1855380318081502150 box36653_9_gram109_run0_eq (box36653_9_gram109_run8_eq)

def box36653_9_gram109 : Tree 11 := .close 9 0x53a8a3213150a285a1855380318081502150
private theorem box36653_9_gram109_checked : box36653_9_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram107_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram109_run (by decide +kernel)

def box36653_9_gram107 : Tree 11 := .split 1 0x53a8 0 5 (85348871611685) box36653_9_gram108 box36653_9_gram109
private theorem box36653_9_gram107_checked : box36653_9_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram103_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram107_run box36653_9_gram107_left_eq box36653_9_gram107_right_eq box36653_9_gram108_checked box36653_9_gram109_checked

def box36653_9_gram103 : Tree 11 := .split 7 0x4380421040835310318081508210 5 8 (-123071375937893) box36653_9_gram104 box36653_9_gram107
private theorem box36653_9_gram103_checked : box36653_9_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram102_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram103_run box36653_9_gram103_left_eq box36653_9_gram103_right_eq box36653_9_gram104_checked box36653_9_gram107_checked

private def box36653_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram102_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354543153a8a34243805410531042104286a285408343803180815081308210))).map Grid.toRows)
private def box36653_9_gram110_run0 : Option (Grid 11) := box36653_9_gram110_run0Rows.map Grid.ofRows
private theorem box36653_9_gram110_run0_eq : (box36653_9_gram102_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354543153a8a34243805410531042104286a285408343803180815081308210)) = box36653_9_gram110_run0 := by decide +kernel

private def box36653_9_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram110_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354543153a8a3424380541053104210))).map Grid.toRows)
private def box36653_9_gram110_run8 : Option (Grid 11) := box36653_9_gram110_run8Rows.map Grid.ofRows
private theorem box36653_9_gram110_run8_eq : (box36653_9_gram110_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354543153a8a3424380541053104210)) = box36653_9_gram110_run8 := by decide +kernel

private def box36653_9_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram110_run8.bind (run row36653Orientation.signs 3 0x532053a832a8))).map Grid.toRows)
private def box36653_9_gram110_run16 : Option (Grid 11) := box36653_9_gram110_run16Rows.map Grid.ofRows
private theorem box36653_9_gram110_run16_eq : (box36653_9_gram110_run8.bind (run row36653Orientation.signs 3 0x532053a832a8)) = box36653_9_gram110_run16 := by decide +kernel

private theorem box36653_9_gram110_run : box36653_9_gram102_right.bind (run row36653Orientation.signs 19 0x532053a832a8a354543153a8a34243805410531042104286a285408343803180815081308210) = box36653_9_gram110_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x532053a832a8a354543153a8a34243805410531042104286a285408343803180815081308210 box36653_9_gram110_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x532053a832a8a354543153a8a3424380541053104210 box36653_9_gram110_run8_eq (box36653_9_gram110_run16_eq))

def box36653_9_gram110 : Tree 11 := .close 19 0x532053a832a8a354543153a8a34243805410531042104286a285408343803180815081308210
private theorem box36653_9_gram110_checked : box36653_9_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram102_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram110_run (by decide +kernel)

def box36653_9_gram102 : Tree 11 := .split 1 0x2150 0 8 (173368048372834) box36653_9_gram103 box36653_9_gram110
private theorem box36653_9_gram102_checked : box36653_9_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram98_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram102_run box36653_9_gram102_left_eq box36653_9_gram102_right_eq box36653_9_gram103_checked box36653_9_gram110_checked

def box36653_9_gram98 : Tree 11 := .split 0 0x0 0 5 (72774703502950) box36653_9_gram99 box36653_9_gram102
private theorem box36653_9_gram98_checked : box36653_9_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram90_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram98_run box36653_9_gram98_left_eq box36653_9_gram98_right_eq box36653_9_gram99_checked box36653_9_gram102_checked

def box36653_9_gram90 : Tree 11 := .split 0 0x0 5 8 (-148219712155364) box36653_9_gram91 box36653_9_gram98
private theorem box36653_9_gram90_checked : box36653_9_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram86_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram90_run box36653_9_gram90_left_eq box36653_9_gram90_right_eq box36653_9_gram91_checked box36653_9_gram98_checked

def box36653_9_gram86 : Tree 11 := .split 6 0x438082104210608340838130 0 5 (47626367285479) box36653_9_gram87 box36653_9_gram90
private theorem box36653_9_gram86_checked : box36653_9_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram54_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram86_run box36653_9_gram86_left_eq box36653_9_gram86_right_eq box36653_9_gram87_checked box36653_9_gram90_checked

def box36653_9_gram54 : Tree 11 := .split 0 0x0 0 8 (148219712155363) box36653_9_gram55 box36653_9_gram86
private theorem box36653_9_gram54_checked : box36653_9_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram54_run box36653_9_gram54_left_eq box36653_9_gram54_right_eq box36653_9_gram55_checked box36653_9_gram86_checked

private theorem box36653_9_gram111_run : box36653_9_gram53_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram53_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram53_right

private def box36653_9_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram53_right 0 0 0 8 (148219712155363) false).map Grid.toRows)
private def box36653_9_gram111_left : Option (Grid 11) := box36653_9_gram111_leftRows.map Grid.ofRows
private theorem box36653_9_gram111_left_eq : splitChild? row36653Orientation.signs box36653_9_gram53_right 0 0 0 8 (148219712155363) false = box36653_9_gram111_left := by decide +kernel

private def box36653_9_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram53_right 0 0 0 8 (148219712155363) true).map Grid.toRows)
private def box36653_9_gram111_right : Option (Grid 11) := box36653_9_gram111_rightRows.map Grid.ofRows
private theorem box36653_9_gram111_right_eq : splitChild? row36653Orientation.signs box36653_9_gram53_right 0 0 0 8 (148219712155363) true = box36653_9_gram111_right := by decide +kernel

private theorem box36653_9_gram112_run : box36653_9_gram111_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram111_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram111_left

private def box36653_9_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram111_left 0 0 5 8 (-47626367285480) false).map Grid.toRows)
private def box36653_9_gram112_left : Option (Grid 11) := box36653_9_gram112_leftRows.map Grid.ofRows
private theorem box36653_9_gram112_left_eq : splitChild? row36653Orientation.signs box36653_9_gram111_left 0 0 5 8 (-47626367285480) false = box36653_9_gram112_left := by decide +kernel

private def box36653_9_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram111_left 0 0 5 8 (-47626367285480) true).map Grid.toRows)
private def box36653_9_gram112_right : Option (Grid 11) := box36653_9_gram112_rightRows.map Grid.ofRows
private theorem box36653_9_gram112_right_eq : splitChild? row36653Orientation.signs box36653_9_gram111_left 0 0 5 8 (-47626367285480) true = box36653_9_gram112_right := by decide +kernel

private def box36653_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram112_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_9_gram113_run0 : Option (Grid 11) := box36653_9_gram113_run0Rows.map Grid.ofRows
private theorem box36653_9_gram113_run0_eq : (box36653_9_gram112_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_9_gram113_run0 := by decide +kernel

private theorem box36653_9_gram113_run : box36653_9_gram112_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_9_gram113_run0 :=
  box36653_9_gram113_run0_eq

private def box36653_9_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram113_run0 0 0 0 5 (61899863175062) false).map Grid.toRows)
private def box36653_9_gram113_left : Option (Grid 11) := box36653_9_gram113_leftRows.map Grid.ofRows
private theorem box36653_9_gram113_left_eq : splitChild? row36653Orientation.signs box36653_9_gram113_run0 0 0 0 5 (61899863175062) false = box36653_9_gram113_left := by decide +kernel

private def box36653_9_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram113_run0 0 0 0 5 (61899863175062) true).map Grid.toRows)
private def box36653_9_gram113_right : Option (Grid 11) := box36653_9_gram113_rightRows.map Grid.ofRows
private theorem box36653_9_gram113_right_eq : splitChild? row36653Orientation.signs box36653_9_gram113_run0 0 0 0 5 (61899863175062) true = box36653_9_gram113_right := by decide +kernel

private def box36653_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram113_left.bind (run row36653Orientation.signs 4 0x8053538050835320))).map Grid.toRows)
private def box36653_9_gram114_run0 : Option (Grid 11) := box36653_9_gram114_run0Rows.map Grid.ofRows
private theorem box36653_9_gram114_run0_eq : (box36653_9_gram113_left.bind (run row36653Orientation.signs 4 0x8053538050835320)) = box36653_9_gram114_run0 := by decide +kernel

private theorem box36653_9_gram114_run : box36653_9_gram113_left.bind (run row36653Orientation.signs 4 0x8053538050835320) = box36653_9_gram114_run0 :=
  box36653_9_gram114_run0_eq

def box36653_9_gram114 : Tree 11 := .close 4 0x8053538050835320
private theorem box36653_9_gram114_checked : box36653_9_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram113_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram114_run (by decide +kernel)

private theorem box36653_9_gram115_run : box36653_9_gram113_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram113_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram113_right

private def box36653_9_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram113_right 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram115_left : Option (Grid 11) := box36653_9_gram115_leftRows.map Grid.ofRows
private theorem box36653_9_gram115_left_eq : splitChild? row36653Orientation.signs box36653_9_gram113_right 0 0 0 8 (123071375937892) false = box36653_9_gram115_left := by decide +kernel

private def box36653_9_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram113_right 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram115_right : Option (Grid 11) := box36653_9_gram115_rightRows.map Grid.ofRows
private theorem box36653_9_gram115_right_eq : splitChild? row36653Orientation.signs box36653_9_gram113_right 0 0 0 8 (123071375937892) true = box36653_9_gram115_right := by decide +kernel

private def box36653_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram115_left.bind (run row36653Orientation.signs 8 0x63a5a685a38565828250853053a8a38550835380531031808150))).map Grid.toRows)
private def box36653_9_gram116_run0 : Option (Grid 11) := box36653_9_gram116_run0Rows.map Grid.ofRows
private theorem box36653_9_gram116_run0_eq : (box36653_9_gram115_left.bind (run row36653Orientation.signs 8 0x63a5a685a38565828250853053a8a38550835380531031808150)) = box36653_9_gram116_run0 := by decide +kernel

private def box36653_9_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram116_run0.bind (run row36653Orientation.signs 5 0x63a5a685a38565828250))).map Grid.toRows)
private def box36653_9_gram116_run8 : Option (Grid 11) := box36653_9_gram116_run8Rows.map Grid.ofRows
private theorem box36653_9_gram116_run8_eq : (box36653_9_gram116_run0.bind (run row36653Orientation.signs 5 0x63a5a685a38565828250)) = box36653_9_gram116_run8 := by decide +kernel

private theorem box36653_9_gram116_run : box36653_9_gram115_left.bind (run row36653Orientation.signs 13 0x63a5a685a38565828250853053a8a38550835380531031808150) = box36653_9_gram116_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x63a5a685a38565828250853053a8a38550835380531031808150 box36653_9_gram116_run0_eq (box36653_9_gram116_run8_eq)

def box36653_9_gram116 : Tree 11 := .close 13 0x63a5a685a38565828250853053a8a38550835380531031808150
private theorem box36653_9_gram116_checked : box36653_9_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram115_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram116_run (by decide +kernel)

private def box36653_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram115_right.bind (run row36653Orientation.signs 8 0x508380535380853053a8a3855083538053103180))).map Grid.toRows)
private def box36653_9_gram117_run0 : Option (Grid 11) := box36653_9_gram117_run0Rows.map Grid.ofRows
private theorem box36653_9_gram117_run0_eq : (box36653_9_gram115_right.bind (run row36653Orientation.signs 8 0x508380535380853053a8a3855083538053103180)) = box36653_9_gram117_run0 := by decide +kernel

private def box36653_9_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram117_run0.bind (run row36653Orientation.signs 2 0x50838053))).map Grid.toRows)
private def box36653_9_gram117_run8 : Option (Grid 11) := box36653_9_gram117_run8Rows.map Grid.ofRows
private theorem box36653_9_gram117_run8_eq : (box36653_9_gram117_run0.bind (run row36653Orientation.signs 2 0x50838053)) = box36653_9_gram117_run8 := by decide +kernel

private theorem box36653_9_gram117_run : box36653_9_gram115_right.bind (run row36653Orientation.signs 10 0x508380535380853053a8a3855083538053103180) = box36653_9_gram117_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x508380535380853053a8a3855083538053103180 box36653_9_gram117_run0_eq (box36653_9_gram117_run8_eq)

def box36653_9_gram117 : Tree 11 := .close 10 0x508380535380853053a8a3855083538053103180
private theorem box36653_9_gram117_checked : box36653_9_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram115_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram117_run (by decide +kernel)

def box36653_9_gram115 : Tree 11 := .split 0 0x0 0 8 (123071375937892) box36653_9_gram116 box36653_9_gram117
private theorem box36653_9_gram115_checked : box36653_9_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram113_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram115_run box36653_9_gram115_left_eq box36653_9_gram115_right_eq box36653_9_gram116_checked box36653_9_gram117_checked

def box36653_9_gram113 : Tree 11 := .split 1 0x53a8 0 5 (61899863175062) box36653_9_gram114 box36653_9_gram115
private theorem box36653_9_gram113_checked : box36653_9_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram112_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram113_run box36653_9_gram113_left_eq box36653_9_gram113_right_eq box36653_9_gram114_checked box36653_9_gram115_checked

private def box36653_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram112_right.bind (run row36653Orientation.signs 3 0x508353a8a285))).map Grid.toRows)
private def box36653_9_gram118_run0 : Option (Grid 11) := box36653_9_gram118_run0Rows.map Grid.ofRows
private theorem box36653_9_gram118_run0_eq : (box36653_9_gram112_right.bind (run row36653Orientation.signs 3 0x508353a8a285)) = box36653_9_gram118_run0 := by decide +kernel

private theorem box36653_9_gram118_run : box36653_9_gram112_right.bind (run row36653Orientation.signs 3 0x508353a8a285) = box36653_9_gram118_run0 :=
  box36653_9_gram118_run0_eq

private def box36653_9_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram118_run0 0 0 0 5 (69286829836815) false).map Grid.toRows)
private def box36653_9_gram118_left : Option (Grid 11) := box36653_9_gram118_leftRows.map Grid.ofRows
private theorem box36653_9_gram118_left_eq : splitChild? row36653Orientation.signs box36653_9_gram118_run0 0 0 0 5 (69286829836815) false = box36653_9_gram118_left := by decide +kernel

private def box36653_9_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram118_run0 0 0 0 5 (69286829836815) true).map Grid.toRows)
private def box36653_9_gram118_right : Option (Grid 11) := box36653_9_gram118_rightRows.map Grid.ofRows
private theorem box36653_9_gram118_right_eq : splitChild? row36653Orientation.signs box36653_9_gram118_run0 0 0 0 5 (69286829836815) true = box36653_9_gram118_right := by decide +kernel

private def box36653_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram118_left.bind (run row36653Orientation.signs 8 0x40a54085a0838053a05254a140515480a385a1524051548053802150))).map Grid.toRows)
private def box36653_9_gram119_run0 : Option (Grid 11) := box36653_9_gram119_run0Rows.map Grid.ofRows
private theorem box36653_9_gram119_run0_eq : (box36653_9_gram118_left.bind (run row36653Orientation.signs 8 0x40a54085a0838053a05254a140515480a385a1524051548053802150)) = box36653_9_gram119_run0 := by decide +kernel

private def box36653_9_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram119_run0.bind (run row36653Orientation.signs 6 0x40a54085a0838053a05254a1))).map Grid.toRows)
private def box36653_9_gram119_run8 : Option (Grid 11) := box36653_9_gram119_run8Rows.map Grid.ofRows
private theorem box36653_9_gram119_run8_eq : (box36653_9_gram119_run0.bind (run row36653Orientation.signs 6 0x40a54085a0838053a05254a1)) = box36653_9_gram119_run8 := by decide +kernel

private theorem box36653_9_gram119_run : box36653_9_gram118_left.bind (run row36653Orientation.signs 14 0x40a54085a0838053a05254a140515480a385a1524051548053802150) = box36653_9_gram119_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x40a54085a0838053a05254a140515480a385a1524051548053802150 box36653_9_gram119_run0_eq (box36653_9_gram119_run8_eq)

def box36653_9_gram119 : Tree 11 := .close 14 0x40a54085a0838053a05254a140515480a385a1524051548053802150
private theorem box36653_9_gram119_checked : box36653_9_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram118_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram119_run (by decide +kernel)

private def box36653_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram118_right.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a150a054a08354a1a340a154a054405154a04380a08340515480a385a052405154805380))).map Grid.toRows)
private def box36653_9_gram120_run0 : Option (Grid 11) := box36653_9_gram120_run0Rows.map Grid.ofRows
private theorem box36653_9_gram120_run0_eq : (box36653_9_gram118_right.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a150a054a08354a1a340a154a054405154a04380a08340515480a385a052405154805380)) = box36653_9_gram120_run0 := by decide +kernel

private def box36653_9_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram120_run0.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a150a054a08354a1a340a154a054405154a04380))).map Grid.toRows)
private def box36653_9_gram120_run8 : Option (Grid 11) := box36653_9_gram120_run8Rows.map Grid.ofRows
private theorem box36653_9_gram120_run8_eq : (box36653_9_gram120_run0.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a150a054a08354a1a340a154a054405154a04380)) = box36653_9_gram120_run8 := by decide +kernel

private def box36653_9_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram120_run8.bind (run row36653Orientation.signs 7 0xa05454a1a45154a0a450a150a054))).map Grid.toRows)
private def box36653_9_gram120_run16 : Option (Grid 11) := box36653_9_gram120_run16Rows.map Grid.ofRows
private theorem box36653_9_gram120_run16_eq : (box36653_9_gram120_run8.bind (run row36653Orientation.signs 7 0xa05454a1a45154a0a450a150a054)) = box36653_9_gram120_run16 := by decide +kernel

private theorem box36653_9_gram120_run : box36653_9_gram118_right.bind (run row36653Orientation.signs 23 0xa05454a1a45154a0a450a150a054a08354a1a340a154a054405154a04380a08340515480a385a052405154805380) = box36653_9_gram120_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa05454a1a45154a0a450a150a054a08354a1a340a154a054405154a04380a08340515480a385a052405154805380 box36653_9_gram120_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa05454a1a45154a0a450a150a054a08354a1a340a154a054405154a04380 box36653_9_gram120_run8_eq (box36653_9_gram120_run16_eq))

def box36653_9_gram120 : Tree 11 := .close 23 0xa05454a1a45154a0a450a150a054a08354a1a340a154a054405154a04380a08340515480a385a052405154805380
private theorem box36653_9_gram120_checked : box36653_9_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram118_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram120_run (by decide +kernel)

def box36653_9_gram118 : Tree 11 := .split 3 0x508353a8a285 0 5 (69286829836815) box36653_9_gram119 box36653_9_gram120
private theorem box36653_9_gram118_checked : box36653_9_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram112_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram118_run box36653_9_gram118_left_eq box36653_9_gram118_right_eq box36653_9_gram119_checked box36653_9_gram120_checked

def box36653_9_gram112 : Tree 11 := .split 0 0x0 5 8 (-47626367285480) box36653_9_gram113 box36653_9_gram118
private theorem box36653_9_gram112_checked : box36653_9_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram111_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram112_run box36653_9_gram112_left_eq box36653_9_gram112_right_eq box36653_9_gram113_checked box36653_9_gram118_checked

private def box36653_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram111_right.bind (run row36653Orientation.signs 2 0x60834083))).map Grid.toRows)
private def box36653_9_gram121_run0 : Option (Grid 11) := box36653_9_gram121_run0Rows.map Grid.ofRows
private theorem box36653_9_gram121_run0_eq : (box36653_9_gram111_right.bind (run row36653Orientation.signs 2 0x60834083)) = box36653_9_gram121_run0 := by decide +kernel

private theorem box36653_9_gram121_run : box36653_9_gram111_right.bind (run row36653Orientation.signs 2 0x60834083) = box36653_9_gram121_run0 :=
  box36653_9_gram121_run0_eq

private def box36653_9_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram121_run0 0 0 5 8 (-47626367285480) false).map Grid.toRows)
private def box36653_9_gram121_left : Option (Grid 11) := box36653_9_gram121_leftRows.map Grid.ofRows
private theorem box36653_9_gram121_left_eq : splitChild? row36653Orientation.signs box36653_9_gram121_run0 0 0 5 8 (-47626367285480) false = box36653_9_gram121_left := by decide +kernel

private def box36653_9_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram121_run0 0 0 5 8 (-47626367285480) true).map Grid.toRows)
private def box36653_9_gram121_right : Option (Grid 11) := box36653_9_gram121_rightRows.map Grid.ofRows
private theorem box36653_9_gram121_right_eq : splitChild? row36653Orientation.signs box36653_9_gram121_run0 0 0 5 8 (-47626367285480) true = box36653_9_gram121_right := by decide +kernel

private def box36653_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram121_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_9_gram122_run0 : Option (Grid 11) := box36653_9_gram122_run0Rows.map Grid.ofRows
private theorem box36653_9_gram122_run0_eq : (box36653_9_gram121_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_9_gram122_run0 := by decide +kernel

private theorem box36653_9_gram122_run : box36653_9_gram121_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_9_gram122_run0 :=
  box36653_9_gram122_run0_eq

private def box36653_9_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram122_run0 0 0 0 5 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram122_left : Option (Grid 11) := box36653_9_gram122_leftRows.map Grid.ofRows
private theorem box36653_9_gram122_left_eq : splitChild? row36653Orientation.signs box36653_9_gram122_run0 0 0 0 5 (47626367285479) false = box36653_9_gram122_left := by decide +kernel

private def box36653_9_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram122_run0 0 0 0 5 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram122_right : Option (Grid 11) := box36653_9_gram122_rightRows.map Grid.ofRows
private theorem box36653_9_gram122_right_eq : splitChild? row36653Orientation.signs box36653_9_gram122_run0 0 0 0 5 (47626367285479) true = box36653_9_gram122_right := by decide +kernel

private def box36653_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram122_left.bind (run row36653Orientation.signs 8 0x80535360605250212150653065205320))).map Grid.toRows)
private def box36653_9_gram123_run0 : Option (Grid 11) := box36653_9_gram123_run0Rows.map Grid.ofRows
private theorem box36653_9_gram123_run0_eq : (box36653_9_gram122_left.bind (run row36653Orientation.signs 8 0x80535360605250212150653065205320)) = box36653_9_gram123_run0 := by decide +kernel

private theorem box36653_9_gram123_run : box36653_9_gram122_left.bind (run row36653Orientation.signs 8 0x80535360605250212150653065205320) = box36653_9_gram123_run0 :=
  box36653_9_gram123_run0_eq

def box36653_9_gram123 : Tree 11 := .close 8 0x80535360605250212150653065205320
private theorem box36653_9_gram123_checked : box36653_9_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram122_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram123_run (by decide +kernel)

private theorem box36653_9_gram124_run : box36653_9_gram122_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram122_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram122_right

private def box36653_9_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram122_right 0 0 0 5 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram124_left : Option (Grid 11) := box36653_9_gram124_leftRows.map Grid.ofRows
private theorem box36653_9_gram124_left_eq : splitChild? row36653Orientation.signs box36653_9_gram122_right 0 0 0 5 (72774703502950) false = box36653_9_gram124_left := by decide +kernel

private def box36653_9_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram122_right 0 0 0 5 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram124_right : Option (Grid 11) := box36653_9_gram124_rightRows.map Grid.ofRows
private theorem box36653_9_gram124_right_eq : splitChild? row36653Orientation.signs box36653_9_gram122_right 0 0 0 5 (72774703502950) true = box36653_9_gram124_right := by decide +kernel

private def box36653_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram124_left.bind (run row36653Orientation.signs 2 0x53202150))).map Grid.toRows)
private def box36653_9_gram125_run0 : Option (Grid 11) := box36653_9_gram125_run0Rows.map Grid.ofRows
private theorem box36653_9_gram125_run0_eq : (box36653_9_gram124_left.bind (run row36653Orientation.signs 2 0x53202150)) = box36653_9_gram125_run0 := by decide +kernel

private theorem box36653_9_gram125_run : box36653_9_gram124_left.bind (run row36653Orientation.signs 2 0x53202150) = box36653_9_gram125_run0 :=
  box36653_9_gram125_run0_eq

private def box36653_9_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram125_run0 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram125_left : Option (Grid 11) := box36653_9_gram125_leftRows.map Grid.ofRows
private theorem box36653_9_gram125_left_eq : splitChild? row36653Orientation.signs box36653_9_gram125_run0 0 0 0 8 (173368048372834) false = box36653_9_gram125_left := by decide +kernel

private def box36653_9_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram125_run0 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram125_right : Option (Grid 11) := box36653_9_gram125_rightRows.map Grid.ofRows
private theorem box36653_9_gram125_right_eq : splitChild? row36653Orientation.signs box36653_9_gram125_run0 0 0 0 8 (173368048372834) true = box36653_9_gram125_right := by decide +kernel

private def box36653_9_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram125_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_9_gram126_run0 : Option (Grid 11) := box36653_9_gram126_run0Rows.map Grid.ofRows
private theorem box36653_9_gram126_run0_eq : (box36653_9_gram125_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_9_gram126_run0 := by decide +kernel

private theorem box36653_9_gram126_run : box36653_9_gram125_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_9_gram126_run0 :=
  box36653_9_gram126_run0_eq

def box36653_9_gram126 : Tree 11 := .close 2 0x80535380
private theorem box36653_9_gram126_checked : box36653_9_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram125_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram126_run (by decide +kernel)

private def box36653_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram125_right.bind (run row36653Orientation.signs 8 0x853053a8a342438053604210a2856083408343808250))).map Grid.toRows)
private def box36653_9_gram127_run0 : Option (Grid 11) := box36653_9_gram127_run0Rows.map Grid.ofRows
private theorem box36653_9_gram127_run0_eq : (box36653_9_gram125_right.bind (run row36653Orientation.signs 8 0x853053a8a342438053604210a2856083408343808250)) = box36653_9_gram127_run0 := by decide +kernel

private def box36653_9_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram127_run0.bind (run row36653Orientation.signs 3 0x853053a8a342))).map Grid.toRows)
private def box36653_9_gram127_run8 : Option (Grid 11) := box36653_9_gram127_run8Rows.map Grid.ofRows
private theorem box36653_9_gram127_run8_eq : (box36653_9_gram127_run0.bind (run row36653Orientation.signs 3 0x853053a8a342)) = box36653_9_gram127_run8 := by decide +kernel

private theorem box36653_9_gram127_run : box36653_9_gram125_right.bind (run row36653Orientation.signs 11 0x853053a8a342438053604210a2856083408343808250) = box36653_9_gram127_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a8a342438053604210a2856083408343808250 box36653_9_gram127_run0_eq (box36653_9_gram127_run8_eq)

def box36653_9_gram127 : Tree 11 := .close 11 0x853053a8a342438053604210a2856083408343808250
private theorem box36653_9_gram127_checked : box36653_9_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram125_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram127_run (by decide +kernel)

def box36653_9_gram125 : Tree 11 := .split 2 0x53202150 0 8 (173368048372834) box36653_9_gram126 box36653_9_gram127
private theorem box36653_9_gram125_checked : box36653_9_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram124_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram125_run box36653_9_gram125_left_eq box36653_9_gram125_right_eq box36653_9_gram126_checked box36653_9_gram127_checked

private def box36653_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram124_right.bind (run row36653Orientation.signs 5 0x81528210815282502150))).map Grid.toRows)
private def box36653_9_gram128_run0 : Option (Grid 11) := box36653_9_gram128_run0Rows.map Grid.ofRows
private theorem box36653_9_gram128_run0_eq : (box36653_9_gram124_right.bind (run row36653Orientation.signs 5 0x81528210815282502150)) = box36653_9_gram128_run0 := by decide +kernel

private theorem box36653_9_gram128_run : box36653_9_gram124_right.bind (run row36653Orientation.signs 5 0x81528210815282502150) = box36653_9_gram128_run0 :=
  box36653_9_gram128_run0_eq

private def box36653_9_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram128_run0 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram128_left : Option (Grid 11) := box36653_9_gram128_leftRows.map Grid.ofRows
private theorem box36653_9_gram128_left_eq : splitChild? row36653Orientation.signs box36653_9_gram128_run0 0 0 0 8 (173368048372834) false = box36653_9_gram128_left := by decide +kernel

private def box36653_9_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram128_run0 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram128_right : Option (Grid 11) := box36653_9_gram128_rightRows.map Grid.ofRows
private theorem box36653_9_gram128_right_eq : splitChild? row36653Orientation.signs box36653_9_gram128_run0 0 0 0 8 (173368048372834) true = box36653_9_gram128_right := by decide +kernel

private def box36653_9_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram128_left.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_9_gram129_run0 : Option (Grid 11) := box36653_9_gram129_run0Rows.map Grid.ofRows
private theorem box36653_9_gram129_run0_eq : (box36653_9_gram128_left.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_9_gram129_run0 := by decide +kernel

private theorem box36653_9_gram129_run : box36653_9_gram128_left.bind (run row36653Orientation.signs 2 0x53103180) = box36653_9_gram129_run0 :=
  box36653_9_gram129_run0_eq

private def box36653_9_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram129_run0 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram129_left : Option (Grid 11) := box36653_9_gram129_leftRows.map Grid.ofRows
private theorem box36653_9_gram129_left_eq : splitChild? row36653Orientation.signs box36653_9_gram129_run0 0 0 5 8 (-72774703502951) false = box36653_9_gram129_left := by decide +kernel

private def box36653_9_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram129_run0 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram129_right : Option (Grid 11) := box36653_9_gram129_rightRows.map Grid.ofRows
private theorem box36653_9_gram129_right_eq : splitChild? row36653Orientation.signs box36653_9_gram129_run0 0 0 5 8 (-72774703502951) true = box36653_9_gram129_right := by decide +kernel

private def box36653_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram129_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_9_gram130_run0 : Option (Grid 11) := box36653_9_gram130_run0Rows.map Grid.ofRows
private theorem box36653_9_gram130_run0_eq : (box36653_9_gram129_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_9_gram130_run0 := by decide +kernel

private theorem box36653_9_gram130_run : box36653_9_gram129_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_9_gram130_run0 :=
  box36653_9_gram130_run0_eq

def box36653_9_gram130 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_9_gram130_checked : box36653_9_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram129_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram130_run (by decide +kernel)

private def box36653_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram129_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_9_gram131_run0 : Option (Grid 11) := box36653_9_gram131_run0Rows.map Grid.ofRows
private theorem box36653_9_gram131_run0_eq : (box36653_9_gram129_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_9_gram131_run0 := by decide +kernel

private theorem box36653_9_gram131_run : box36653_9_gram129_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_9_gram131_run0 :=
  box36653_9_gram131_run0_eq

def box36653_9_gram131 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_9_gram131_checked : box36653_9_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram129_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram131_run (by decide +kernel)

def box36653_9_gram129 : Tree 11 := .split 2 0x53103180 5 8 (-72774703502951) box36653_9_gram130 box36653_9_gram131
private theorem box36653_9_gram129_checked : box36653_9_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram128_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram129_run box36653_9_gram129_left_eq box36653_9_gram129_right_eq box36653_9_gram130_checked box36653_9_gram131_checked

private def box36653_9_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram128_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354543131508530312053a83285a342438053603260821042104286a28560834083815243808210))).map Grid.toRows)
private def box36653_9_gram132_run0 : Option (Grid 11) := box36653_9_gram132_run0Rows.map Grid.ofRows
private theorem box36653_9_gram132_run0_eq : (box36653_9_gram128_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354543131508530312053a83285a342438053603260821042104286a28560834083815243808210)) = box36653_9_gram132_run0 := by decide +kernel

private def box36653_9_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram132_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354543131508530312053a83285a3424380536032608210))).map Grid.toRows)
private def box36653_9_gram132_run8 : Option (Grid 11) := box36653_9_gram132_run8Rows.map Grid.ofRows
private theorem box36653_9_gram132_run8_eq : (box36653_9_gram132_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354543131508530312053a83285a3424380536032608210)) = box36653_9_gram132_run8 := by decide +kernel

private def box36653_9_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram132_run8.bind (run row36653Orientation.signs 7 0x532053a832a8a354543131508530))).map Grid.toRows)
private def box36653_9_gram132_run16 : Option (Grid 11) := box36653_9_gram132_run16Rows.map Grid.ofRows
private theorem box36653_9_gram132_run16_eq : (box36653_9_gram132_run8.bind (run row36653Orientation.signs 7 0x532053a832a8a354543131508530)) = box36653_9_gram132_run16 := by decide +kernel

private theorem box36653_9_gram132_run : box36653_9_gram128_right.bind (run row36653Orientation.signs 23 0x532053a832a8a354543131508530312053a83285a342438053603260821042104286a28560834083815243808210) = box36653_9_gram132_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x532053a832a8a354543131508530312053a83285a342438053603260821042104286a28560834083815243808210 box36653_9_gram132_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x532053a832a8a354543131508530312053a83285a3424380536032608210 box36653_9_gram132_run8_eq (box36653_9_gram132_run16_eq))

def box36653_9_gram132 : Tree 11 := .close 23 0x532053a832a8a354543131508530312053a83285a342438053603260821042104286a28560834083815243808210
private theorem box36653_9_gram132_checked : box36653_9_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram128_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram132_run (by decide +kernel)

def box36653_9_gram128 : Tree 11 := .split 5 0x81528210815282502150 0 8 (173368048372834) box36653_9_gram129 box36653_9_gram132
private theorem box36653_9_gram128_checked : box36653_9_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram124_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram128_run box36653_9_gram128_left_eq box36653_9_gram128_right_eq box36653_9_gram129_checked box36653_9_gram132_checked

def box36653_9_gram124 : Tree 11 := .split 0 0x0 0 5 (72774703502950) box36653_9_gram125 box36653_9_gram128
private theorem box36653_9_gram124_checked : box36653_9_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram122_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram124_run box36653_9_gram124_left_eq box36653_9_gram124_right_eq box36653_9_gram125_checked box36653_9_gram128_checked

def box36653_9_gram122 : Tree 11 := .split 1 0x53a8 0 5 (47626367285479) box36653_9_gram123 box36653_9_gram124
private theorem box36653_9_gram122_checked : box36653_9_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram121_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram122_run box36653_9_gram122_left_eq box36653_9_gram122_right_eq box36653_9_gram123_checked box36653_9_gram124_checked

private def box36653_9_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram121_right.bind (run row36653Orientation.signs 8 0x31805083815282108152821053a8a285))).map Grid.toRows)
private def box36653_9_gram133_run0 : Option (Grid 11) := box36653_9_gram133_run0Rows.map Grid.ofRows
private theorem box36653_9_gram133_run0_eq : (box36653_9_gram121_right.bind (run row36653Orientation.signs 8 0x31805083815282108152821053a8a285)) = box36653_9_gram133_run0 := by decide +kernel

private theorem box36653_9_gram133_run : box36653_9_gram121_right.bind (run row36653Orientation.signs 8 0x31805083815282108152821053a8a285) = box36653_9_gram133_run0 :=
  box36653_9_gram133_run0_eq

private def box36653_9_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram133_run0 0 0 0 5 (57645965576321) false).map Grid.toRows)
private def box36653_9_gram133_left : Option (Grid 11) := box36653_9_gram133_leftRows.map Grid.ofRows
private theorem box36653_9_gram133_left_eq : splitChild? row36653Orientation.signs box36653_9_gram133_run0 0 0 0 5 (57645965576321) false = box36653_9_gram133_left := by decide +kernel

private def box36653_9_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram133_run0 0 0 0 5 (57645965576321) true).map Grid.toRows)
private def box36653_9_gram133_right : Option (Grid 11) := box36653_9_gram133_rightRows.map Grid.ofRows
private theorem box36653_9_gram133_right_eq : splitChild? row36653Orientation.signs box36653_9_gram133_run0 0 0 0 5 (57645965576321) true = box36653_9_gram133_right := by decide +kernel

private def box36653_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram133_left.bind (run row36653Orientation.signs 3 0x805353805310))).map Grid.toRows)
private def box36653_9_gram134_run0 : Option (Grid 11) := box36653_9_gram134_run0Rows.map Grid.ofRows
private theorem box36653_9_gram134_run0_eq : (box36653_9_gram133_left.bind (run row36653Orientation.signs 3 0x805353805310)) = box36653_9_gram134_run0 := by decide +kernel

private theorem box36653_9_gram134_run : box36653_9_gram133_left.bind (run row36653Orientation.signs 3 0x805353805310) = box36653_9_gram134_run0 :=
  box36653_9_gram134_run0_eq

def box36653_9_gram134 : Tree 11 := .close 3 0x805353805310
private theorem box36653_9_gram134_checked : box36653_9_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram133_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram134_run (by decide +kernel)

private theorem box36653_9_gram135_run : box36653_9_gram133_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram133_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram133_right

private def box36653_9_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram133_right 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram135_left : Option (Grid 11) := box36653_9_gram135_leftRows.map Grid.ofRows
private theorem box36653_9_gram135_left_eq : splitChild? row36653Orientation.signs box36653_9_gram133_right 0 0 0 8 (173368048372834) false = box36653_9_gram135_left := by decide +kernel

private def box36653_9_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram133_right 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram135_right : Option (Grid 11) := box36653_9_gram135_rightRows.map Grid.ofRows
private theorem box36653_9_gram135_right_eq : splitChild? row36653Orientation.signs box36653_9_gram133_right 0 0 0 8 (173368048372834) true = box36653_9_gram135_right := by decide +kernel

private def box36653_9_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram135_left.bind (run row36653Orientation.signs 8 0x8053504154a0a054a0834083a0524051548043805410a38550834083405154805380))).map Grid.toRows)
private def box36653_9_gram136_run0 : Option (Grid 11) := box36653_9_gram136_run0Rows.map Grid.ofRows
private theorem box36653_9_gram136_run0_eq : (box36653_9_gram135_left.bind (run row36653Orientation.signs 8 0x8053504154a0a054a0834083a0524051548043805410a38550834083405154805380)) = box36653_9_gram136_run0 := by decide +kernel

private def box36653_9_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram136_run0.bind (run row36653Orientation.signs 8 0x8053504154a0a054a0834083a05240515480))).map Grid.toRows)
private def box36653_9_gram136_run8 : Option (Grid 11) := box36653_9_gram136_run8Rows.map Grid.ofRows
private theorem box36653_9_gram136_run8_eq : (box36653_9_gram136_run0.bind (run row36653Orientation.signs 8 0x8053504154a0a054a0834083a05240515480)) = box36653_9_gram136_run8 := by decide +kernel

private def box36653_9_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram136_run8.bind (run row36653Orientation.signs 1 0x8053))).map Grid.toRows)
private def box36653_9_gram136_run16 : Option (Grid 11) := box36653_9_gram136_run16Rows.map Grid.ofRows
private theorem box36653_9_gram136_run16_eq : (box36653_9_gram136_run8.bind (run row36653Orientation.signs 1 0x8053)) = box36653_9_gram136_run16 := by decide +kernel

private theorem box36653_9_gram136_run : box36653_9_gram135_left.bind (run row36653Orientation.signs 17 0x8053504154a0a054a0834083a0524051548043805410a38550834083405154805380) = box36653_9_gram136_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x8053504154a0a054a0834083a0524051548043805410a38550834083405154805380 box36653_9_gram136_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x8053504154a0a054a0834083a05240515480 box36653_9_gram136_run8_eq (box36653_9_gram136_run16_eq))

def box36653_9_gram136 : Tree 11 := .close 17 0x8053504154a0a054a0834083a0524051548043805410a38550834083405154805380
private theorem box36653_9_gram136_checked : box36653_9_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram135_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram136_run (by decide +kernel)

private theorem box36653_9_gram137_run : box36653_9_gram135_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram135_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram135_right

private def box36653_9_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram135_right 0 0 5 8 (-22478031068009) false).map Grid.toRows)
private def box36653_9_gram137_left : Option (Grid 11) := box36653_9_gram137_leftRows.map Grid.ofRows
private theorem box36653_9_gram137_left_eq : splitChild? row36653Orientation.signs box36653_9_gram135_right 0 0 5 8 (-22478031068009) false = box36653_9_gram137_left := by decide +kernel

private def box36653_9_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram135_right 0 0 5 8 (-22478031068009) true).map Grid.toRows)
private def box36653_9_gram137_right : Option (Grid 11) := box36653_9_gram137_rightRows.map Grid.ofRows
private theorem box36653_9_gram137_right_eq : splitChild? row36653Orientation.signs box36653_9_gram135_right 0 0 5 8 (-22478031068009) true = box36653_9_gram137_right := by decide +kernel

private def box36653_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram137_left.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_9_gram138_run0 : Option (Grid 11) := box36653_9_gram138_run0Rows.map Grid.ofRows
private theorem box36653_9_gram138_run0_eq : (box36653_9_gram137_left.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_9_gram138_run0 := by decide +kernel

private theorem box36653_9_gram138_run : box36653_9_gram137_left.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_9_gram138_run0 :=
  box36653_9_gram138_run0_eq

def box36653_9_gram138 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_9_gram138_checked : box36653_9_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram137_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram138_run (by decide +kernel)

private def box36653_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram137_right.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_9_gram139_run0 : Option (Grid 11) := box36653_9_gram139_run0Rows.map Grid.ofRows
private theorem box36653_9_gram139_run0_eq : (box36653_9_gram137_right.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_9_gram139_run0 := by decide +kernel

private theorem box36653_9_gram139_run : box36653_9_gram137_right.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_9_gram139_run0 :=
  box36653_9_gram139_run0_eq

def box36653_9_gram139 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_9_gram139_checked : box36653_9_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram137_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram139_run (by decide +kernel)

def box36653_9_gram137 : Tree 11 := .split 0 0x0 5 8 (-22478031068009) box36653_9_gram138 box36653_9_gram139
private theorem box36653_9_gram137_checked : box36653_9_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram135_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram137_run box36653_9_gram137_left_eq box36653_9_gram137_right_eq box36653_9_gram138_checked box36653_9_gram139_checked

def box36653_9_gram135 : Tree 11 := .split 0 0x0 0 8 (173368048372834) box36653_9_gram136 box36653_9_gram137
private theorem box36653_9_gram135_checked : box36653_9_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram133_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram135_run box36653_9_gram135_left_eq box36653_9_gram135_right_eq box36653_9_gram136_checked box36653_9_gram137_checked

def box36653_9_gram133 : Tree 11 := .split 8 0x31805083815282108152821053a8a285 0 5 (57645965576321) box36653_9_gram134 box36653_9_gram135
private theorem box36653_9_gram133_checked : box36653_9_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram121_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram133_run box36653_9_gram133_left_eq box36653_9_gram133_right_eq box36653_9_gram134_checked box36653_9_gram135_checked

def box36653_9_gram121 : Tree 11 := .split 2 0x60834083 5 8 (-47626367285480) box36653_9_gram122 box36653_9_gram133
private theorem box36653_9_gram121_checked : box36653_9_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram111_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram121_run box36653_9_gram121_left_eq box36653_9_gram121_right_eq box36653_9_gram122_checked box36653_9_gram133_checked

def box36653_9_gram111 : Tree 11 := .split 0 0x0 0 8 (148219712155363) box36653_9_gram112 box36653_9_gram121
private theorem box36653_9_gram111_checked : box36653_9_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram53_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram111_run box36653_9_gram111_left_eq box36653_9_gram111_right_eq box36653_9_gram112_checked box36653_9_gram121_checked

def box36653_9_gram53 : Tree 11 := .split 0 0x0 5 8 (-97923039720422) box36653_9_gram54 box36653_9_gram111
theorem box36653_9_gram53_checked : box36653_9_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram53_run box36653_9_gram53_left_eq box36653_9_gram53_right_eq box36653_9_gram54_checked box36653_9_gram111_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
