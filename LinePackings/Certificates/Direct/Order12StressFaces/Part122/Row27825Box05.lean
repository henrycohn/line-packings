module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27825 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27825_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27825Pattern row27825Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27825_5_start : Option (Grid 12) := box27825_5_startRows.map Grid.ofRows
private theorem box27825_5_start_eq : (some (angleStart row27825Pattern row27825Cuts (205635062673177, 206004498580110))) = box27825_5_start := by decide +kernel

private def box27825_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_start.bind (run row27825Orientation.signs 9 0xa281a0412150321071a8a184918482715021))).map Grid.toRows)
private def box27825_5_gram0_run0 : Option (Grid 12) := box27825_5_gram0_run0Rows.map Grid.ofRows
private theorem box27825_5_gram0_run0_eq : (box27825_5_start.bind (run row27825Orientation.signs 9 0xa281a0412150321071a8a184918482715021)) = box27825_5_gram0_run0 := by decide +kernel

private theorem box27825_5_gram0_run : box27825_5_start.bind (run row27825Orientation.signs 9 0xa281a0412150321071a8a184918482715021) = box27825_5_gram0_run0 :=
  box27825_5_gram0_run0_eq

private def box27825_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram0_run0 0 0 0 7 (112494026408898) false).map Grid.toRows)
private def box27825_5_gram0_left : Option (Grid 12) := box27825_5_gram0_leftRows.map Grid.ofRows
private theorem box27825_5_gram0_left_eq : splitChild? row27825Orientation.signs box27825_5_gram0_run0 0 0 0 7 (112494026408898) false = box27825_5_gram0_left := by decide +kernel

private def box27825_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram0_run0 0 0 0 7 (112494026408898) true).map Grid.toRows)
private def box27825_5_gram0_right : Option (Grid 12) := box27825_5_gram0_rightRows.map Grid.ofRows
private theorem box27825_5_gram0_right_eq : splitChild? row27825Orientation.signs box27825_5_gram0_run0 0 0 0 7 (112494026408898) true = box27825_5_gram0_right := by decide +kernel

private theorem box27825_5_gram1_run : box27825_5_gram0_left.bind (run row27825Orientation.signs 0 0x0) = box27825_5_gram0_left :=
  run_from_zero row27825Orientation.signs 0 box27825_5_gram0_left

private def box27825_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram0_left 0 0 0 8 (114756288986714) false).map Grid.toRows)
private def box27825_5_gram1_left : Option (Grid 12) := box27825_5_gram1_leftRows.map Grid.ofRows
private theorem box27825_5_gram1_left_eq : splitChild? row27825Orientation.signs box27825_5_gram0_left 0 0 0 8 (114756288986714) false = box27825_5_gram1_left := by decide +kernel

private def box27825_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram0_left 0 0 0 8 (114756288986714) true).map Grid.toRows)
private def box27825_5_gram1_right : Option (Grid 12) := box27825_5_gram1_rightRows.map Grid.ofRows
private theorem box27825_5_gram1_right_eq : splitChild? row27825Orientation.signs box27825_5_gram0_left 0 0 0 8 (114756288986714) true = box27825_5_gram1_right := by decide +kernel

private def box27825_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram1_left.bind (run row27825Orientation.signs 1 0xa081))).map Grid.toRows)
private def box27825_5_gram2_run0 : Option (Grid 12) := box27825_5_gram2_run0Rows.map Grid.ofRows
private theorem box27825_5_gram2_run0_eq : (box27825_5_gram1_left.bind (run row27825Orientation.signs 1 0xa081)) = box27825_5_gram2_run0 := by decide +kernel

private theorem box27825_5_gram2_run : box27825_5_gram1_left.bind (run row27825Orientation.signs 1 0xa081) = box27825_5_gram2_run0 :=
  box27825_5_gram2_run0_eq

private def box27825_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram2_run0 0 0 0 7 (65738790323292) false).map Grid.toRows)
private def box27825_5_gram2_left : Option (Grid 12) := box27825_5_gram2_leftRows.map Grid.ofRows
private theorem box27825_5_gram2_left_eq : splitChild? row27825Orientation.signs box27825_5_gram2_run0 0 0 0 7 (65738790323292) false = box27825_5_gram2_left := by decide +kernel

private def box27825_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram2_run0 0 0 0 7 (65738790323292) true).map Grid.toRows)
private def box27825_5_gram2_right : Option (Grid 12) := box27825_5_gram2_rightRows.map Grid.ofRows
private theorem box27825_5_gram2_right_eq : splitChild? row27825Orientation.signs box27825_5_gram2_run0 0 0 0 7 (65738790323292) true = box27825_5_gram2_right := by decide +kernel

private def box27825_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram2_left.bind (run row27825Orientation.signs 5 0xa180814040a880a4a072))).map Grid.toRows)
private def box27825_5_gram3_run0 : Option (Grid 12) := box27825_5_gram3_run0Rows.map Grid.ofRows
private theorem box27825_5_gram3_run0_eq : (box27825_5_gram2_left.bind (run row27825Orientation.signs 5 0xa180814040a880a4a072)) = box27825_5_gram3_run0 := by decide +kernel

private theorem box27825_5_gram3_run : box27825_5_gram2_left.bind (run row27825Orientation.signs 5 0xa180814040a880a4a072) = box27825_5_gram3_run0 :=
  box27825_5_gram3_run0_eq

def box27825_5_gram3 : Tree 12 := .close 5 0xa180814040a880a4a072
private theorem box27825_5_gram3_checked : box27825_5_gram3.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27825_5_gram3_run (by decide +kernel)

private def box27825_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram2_right.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_5_gram4_run0 : Option (Grid 12) := box27825_5_gram4_run0Rows.map Grid.ofRows
private theorem box27825_5_gram4_run0_eq : (box27825_5_gram2_right.bind (run row27825Orientation.signs 1 0xa072)) = box27825_5_gram4_run0 := by decide +kernel

private theorem box27825_5_gram4_run : box27825_5_gram2_right.bind (run row27825Orientation.signs 1 0xa072) = box27825_5_gram4_run0 :=
  box27825_5_gram4_run0_eq

def box27825_5_gram4 : Tree 12 := .close 1 0xa072
private theorem box27825_5_gram4_checked : box27825_5_gram4.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box27825_5_gram4_run (by decide +kernel)

def box27825_5_gram2 : Tree 12 := .split 1 0xa081 0 7 (65738790323292) box27825_5_gram3 box27825_5_gram4
private theorem box27825_5_gram2_checked : box27825_5_gram2.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27825_5_gram2_run box27825_5_gram2_left_eq box27825_5_gram2_right_eq box27825_5_gram3_checked box27825_5_gram4_checked

private theorem box27825_5_gram5_run : box27825_5_gram1_right.bind (run row27825Orientation.signs 0 0x0) = box27825_5_gram1_right :=
  run_from_zero row27825Orientation.signs 0 box27825_5_gram1_right

private def box27825_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram1_right 0 0 0 7 (65738790323292) false).map Grid.toRows)
private def box27825_5_gram5_left : Option (Grid 12) := box27825_5_gram5_leftRows.map Grid.ofRows
private theorem box27825_5_gram5_left_eq : splitChild? row27825Orientation.signs box27825_5_gram1_right 0 0 0 7 (65738790323292) false = box27825_5_gram5_left := by decide +kernel

private def box27825_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram1_right 0 0 0 7 (65738790323292) true).map Grid.toRows)
private def box27825_5_gram5_right : Option (Grid 12) := box27825_5_gram5_rightRows.map Grid.ofRows
private theorem box27825_5_gram5_right_eq : splitChild? row27825Orientation.signs box27825_5_gram1_right 0 0 0 7 (65738790323292) true = box27825_5_gram5_right := by decide +kernel

private def box27825_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram5_left.bind (run row27825Orientation.signs 32 0x80a780a4a094a1849083a062a281a931a9708130a31080a780a4a394a094a062a931a921a394a18492839143607282a1a2819231a9214321a970813042a780a780a4a184a084a98392839083914376a2a37274a182a1a2819231403143217490a3708130713021307320321071a842a780a780a4a184a08492839083914374a182a1432174908130713021307320321080a780a4a084908340314321213080a780a4a08443525421321042a774a1423174904380713021307320321042a780a780a4a084908374a1a281713021307320321080a780a4a084807321307320321082702130a0723270))).map Grid.toRows)
private def box27825_5_gram6_run0 : Option (Grid 12) := box27825_5_gram6_run0Rows.map Grid.ofRows
private theorem box27825_5_gram6_run0_eq : (box27825_5_gram5_left.bind (run row27825Orientation.signs 32 0x80a780a4a094a1849083a062a281a931a9708130a31080a780a4a394a094a062a931a921a394a18492839143607282a1a2819231a9214321a970813042a780a780a4a184a084a98392839083914376a2a37274a182a1a2819231403143217490a3708130713021307320321071a842a780a780a4a184a08492839083914374a182a1432174908130713021307320321080a780a4a084908340314321213080a780a4a08443525421321042a774a1423174904380713021307320321042a780a780a4a084908374a1a281713021307320321080a780a4a084807321307320321082702130a0723270)) = box27825_5_gram6_run0 := by decide +kernel

private def box27825_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram6_run0.bind (run row27825Orientation.signs 32 0x80a780a4a094a1849083a062a281a931a9708130a31080a780a4a394a094a062a931a921a394a18492839143607282a1a2819231a9214321a970813042a780a780a4a184a084a98392839083914376a2a37274a182a1a2819231403143217490a3708130713021307320321071a842a780a780a4a184a08492839083914374a182a1432174908130713021307320321080a780a4a084908340314321213080a780a4a08443525421))).map Grid.toRows)
private def box27825_5_gram6_run32 : Option (Grid 12) := box27825_5_gram6_run32Rows.map Grid.ofRows
private theorem box27825_5_gram6_run32_eq : (box27825_5_gram6_run0.bind (run row27825Orientation.signs 32 0x80a780a4a094a1849083a062a281a931a9708130a31080a780a4a394a094a062a931a921a394a18492839143607282a1a2819231a9214321a970813042a780a780a4a184a084a98392839083914376a2a37274a182a1a2819231403143217490a3708130713021307320321071a842a780a780a4a184a08492839083914374a182a1432174908130713021307320321080a780a4a084908340314321213080a780a4a08443525421)) = box27825_5_gram6_run32 := by decide +kernel

private def box27825_5_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram6_run32.bind (run row27825Orientation.signs 32 0x80a780a4a094a1849083a062a281a931a9708130a31080a780a4a394a094a062a931a921a394a18492839143607282a1a2819231a9214321a970813042a780a780a4a184a084a98392839083914376a2a37274a182a1a2819231403143217490a370813071302130))).map Grid.toRows)
private def box27825_5_gram6_run64 : Option (Grid 12) := box27825_5_gram6_run64Rows.map Grid.ofRows
private theorem box27825_5_gram6_run64_eq : (box27825_5_gram6_run32.bind (run row27825Orientation.signs 32 0x80a780a4a094a1849083a062a281a931a9708130a31080a780a4a394a094a062a931a921a394a18492839143607282a1a2819231a9214321a970813042a780a780a4a184a084a98392839083914376a2a37274a182a1a2819231403143217490a370813071302130)) = box27825_5_gram6_run64 := by decide +kernel

private def box27825_5_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram6_run64.bind (run row27825Orientation.signs 20 0x80a780a4a094a1849083a062a281a931a9708130a31080a780a4a394a094a062a931a921a394a184))).map Grid.toRows)
private def box27825_5_gram6_run96 : Option (Grid 12) := box27825_5_gram6_run96Rows.map Grid.ofRows
private theorem box27825_5_gram6_run96_eq : (box27825_5_gram6_run64.bind (run row27825Orientation.signs 20 0x80a780a4a094a1849083a062a281a931a9708130a31080a780a4a394a094a062a931a921a394a184)) = box27825_5_gram6_run96 := by decide +kernel

private theorem box27825_5_gram6_run : box27825_5_gram5_left.bind (run row27825Orientation.signs 116 0x80a780a4a094a1849083a062a281a931a9708130a31080a780a4a394a094a062a931a921a394a18492839143607282a1a2819231a9214321a970813042a780a780a4a184a084a98392839083914376a2a37274a182a1a2819231403143217490a3708130713021307320321071a842a780a780a4a184a08492839083914374a182a1432174908130713021307320321080a780a4a084908340314321213080a780a4a08443525421321042a774a1423174904380713021307320321042a780a780a4a084908374a1a281713021307320321080a780a4a084807321307320321082702130a0723270) = box27825_5_gram6_run96 :=
  run_from_eq row27825Orientation.signs 32 84 0x80a780a4a094a1849083a062a281a931a9708130a31080a780a4a394a094a062a931a921a394a18492839143607282a1a2819231a9214321a970813042a780a780a4a184a084a98392839083914376a2a37274a182a1a2819231403143217490a3708130713021307320321071a842a780a780a4a184a08492839083914374a182a1432174908130713021307320321080a780a4a084908340314321213080a780a4a08443525421321042a774a1423174904380713021307320321042a780a780a4a084908374a1a281713021307320321080a780a4a084807321307320321082702130a0723270 box27825_5_gram6_run0_eq (run_from_eq row27825Orientation.signs 32 52 0x80a780a4a094a1849083a062a281a931a9708130a31080a780a4a394a094a062a931a921a394a18492839143607282a1a2819231a9214321a970813042a780a780a4a184a084a98392839083914376a2a37274a182a1a2819231403143217490a3708130713021307320321071a842a780a780a4a184a08492839083914374a182a1432174908130713021307320321080a780a4a084908340314321213080a780a4a08443525421 box27825_5_gram6_run32_eq (run_from_eq row27825Orientation.signs 32 20 0x80a780a4a094a1849083a062a281a931a9708130a31080a780a4a394a094a062a931a921a394a18492839143607282a1a2819231a9214321a970813042a780a780a4a184a084a98392839083914376a2a37274a182a1a2819231403143217490a370813071302130 box27825_5_gram6_run64_eq (box27825_5_gram6_run96_eq)))

private def box27825_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram6_run96 0 0 0 7 (42361172280489) false).map Grid.toRows)
private def box27825_5_gram6_left : Option (Grid 12) := box27825_5_gram6_leftRows.map Grid.ofRows
private theorem box27825_5_gram6_left_eq : splitChild? row27825Orientation.signs box27825_5_gram6_run96 0 0 0 7 (42361172280489) false = box27825_5_gram6_left := by decide +kernel

private def box27825_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram6_run96 0 0 0 7 (42361172280489) true).map Grid.toRows)
private def box27825_5_gram6_right : Option (Grid 12) := box27825_5_gram6_rightRows.map Grid.ofRows
private theorem box27825_5_gram6_right_eq : splitChild? row27825Orientation.signs box27825_5_gram6_run96 0 0 0 7 (42361172280489) true = box27825_5_gram6_right := by decide +kernel

private def box27825_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram6_left.bind (run row27825Orientation.signs 9 0x932192a091a0a19091809270a94092308130))).map Grid.toRows)
private def box27825_5_gram7_run0 : Option (Grid 12) := box27825_5_gram7_run0Rows.map Grid.ofRows
private theorem box27825_5_gram7_run0_eq : (box27825_5_gram6_left.bind (run row27825Orientation.signs 9 0x932192a091a0a19091809270a94092308130)) = box27825_5_gram7_run0 := by decide +kernel

private theorem box27825_5_gram7_run : box27825_5_gram6_left.bind (run row27825Orientation.signs 9 0x932192a091a0a19091809270a94092308130) = box27825_5_gram7_run0 :=
  box27825_5_gram7_run0_eq

def box27825_5_gram7 : Tree 12 := .close 9 0x932192a091a0a19091809270a94092308130
private theorem box27825_5_gram7_checked : box27825_5_gram7.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27825_5_gram7_run (by decide +kernel)

private def box27825_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram6_right.bind (run row27825Orientation.signs 3 0xa93191a0a940))).map Grid.toRows)
private def box27825_5_gram8_run0 : Option (Grid 12) := box27825_5_gram8_run0Rows.map Grid.ofRows
private theorem box27825_5_gram8_run0_eq : (box27825_5_gram6_right.bind (run row27825Orientation.signs 3 0xa93191a0a940)) = box27825_5_gram8_run0 := by decide +kernel

private theorem box27825_5_gram8_run : box27825_5_gram6_right.bind (run row27825Orientation.signs 3 0xa93191a0a940) = box27825_5_gram8_run0 :=
  box27825_5_gram8_run0_eq

def box27825_5_gram8 : Tree 12 := .close 3 0xa93191a0a940
private theorem box27825_5_gram8_checked : box27825_5_gram8.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27825_5_gram8_run (by decide +kernel)

def box27825_5_gram6 : Tree 12 := .split 116 0x80a780a4a094a1849083a062a281a931a9708130a31080a780a4a394a094a062a931a921a394a18492839143607282a1a2819231a9214321a970813042a780a780a4a184a084a98392839083914376a2a37274a182a1a2819231403143217490a3708130713021307320321071a842a780a780a4a184a08492839083914374a182a1432174908130713021307320321080a780a4a084908340314321213080a780a4a08443525421321042a774a1423174904380713021307320321042a780a780a4a084908374a1a281713021307320321080a780a4a084807321307320321082702130a0723270 0 7 (42361172280489) box27825_5_gram7 box27825_5_gram8
private theorem box27825_5_gram6_checked : box27825_5_gram6.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box27825_5_gram6_run box27825_5_gram6_left_eq box27825_5_gram6_right_eq box27825_5_gram7_checked box27825_5_gram8_checked

private def box27825_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram5_right.bind (run row27825Orientation.signs 5 0x841040a880a4a084a072))).map Grid.toRows)
private def box27825_5_gram9_run0 : Option (Grid 12) := box27825_5_gram9_run0Rows.map Grid.ofRows
private theorem box27825_5_gram9_run0_eq : (box27825_5_gram5_right.bind (run row27825Orientation.signs 5 0x841040a880a4a084a072)) = box27825_5_gram9_run0 := by decide +kernel

private theorem box27825_5_gram9_run : box27825_5_gram5_right.bind (run row27825Orientation.signs 5 0x841040a880a4a084a072) = box27825_5_gram9_run0 :=
  box27825_5_gram9_run0_eq

def box27825_5_gram9 : Tree 12 := .close 5 0x841040a880a4a084a072
private theorem box27825_5_gram9_checked : box27825_5_gram9.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box27825_5_gram9_run (by decide +kernel)

def box27825_5_gram5 : Tree 12 := .split 0 0x0 0 7 (65738790323292) box27825_5_gram6 box27825_5_gram9
private theorem box27825_5_gram5_checked : box27825_5_gram5.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27825_5_gram5_run box27825_5_gram5_left_eq box27825_5_gram5_right_eq box27825_5_gram6_checked box27825_5_gram9_checked

def box27825_5_gram1 : Tree 12 := .split 0 0x0 0 8 (114756288986714) box27825_5_gram2 box27825_5_gram5
private theorem box27825_5_gram1_checked : box27825_5_gram1.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27825_5_gram1_run box27825_5_gram1_left_eq box27825_5_gram1_right_eq box27825_5_gram2_checked box27825_5_gram5_checked

private def box27825_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram0_right.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_5_gram10_run0 : Option (Grid 12) := box27825_5_gram10_run0Rows.map Grid.ofRows
private theorem box27825_5_gram10_run0_eq : (box27825_5_gram0_right.bind (run row27825Orientation.signs 1 0xa072)) = box27825_5_gram10_run0 := by decide +kernel

private theorem box27825_5_gram10_run : box27825_5_gram0_right.bind (run row27825Orientation.signs 1 0xa072) = box27825_5_gram10_run0 :=
  box27825_5_gram10_run0_eq

private def box27825_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram10_run0 0 0 0 8 (114756288986714) false).map Grid.toRows)
private def box27825_5_gram10_left : Option (Grid 12) := box27825_5_gram10_leftRows.map Grid.ofRows
private theorem box27825_5_gram10_left_eq : splitChild? row27825Orientation.signs box27825_5_gram10_run0 0 0 0 8 (114756288986714) false = box27825_5_gram10_left := by decide +kernel

private def box27825_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram10_run0 0 0 0 8 (114756288986714) true).map Grid.toRows)
private def box27825_5_gram10_right : Option (Grid 12) := box27825_5_gram10_rightRows.map Grid.ofRows
private theorem box27825_5_gram10_right_eq : splitChild? row27825Orientation.signs box27825_5_gram10_run0 0 0 0 8 (114756288986714) true = box27825_5_gram10_right := by decide +kernel

private def box27825_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram10_left.bind (run row27825Orientation.signs 5 0xa180814040a880a4a081))).map Grid.toRows)
private def box27825_5_gram11_run0 : Option (Grid 12) := box27825_5_gram11_run0Rows.map Grid.ofRows
private theorem box27825_5_gram11_run0_eq : (box27825_5_gram10_left.bind (run row27825Orientation.signs 5 0xa180814040a880a4a081)) = box27825_5_gram11_run0 := by decide +kernel

private theorem box27825_5_gram11_run : box27825_5_gram10_left.bind (run row27825Orientation.signs 5 0xa180814040a880a4a081) = box27825_5_gram11_run0 :=
  box27825_5_gram11_run0_eq

def box27825_5_gram11 : Tree 12 := .close 5 0xa180814040a880a4a081
private theorem box27825_5_gram11_checked : box27825_5_gram11.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27825_5_gram11_run (by decide +kernel)

private theorem box27825_5_gram12_run : box27825_5_gram10_right.bind (run row27825Orientation.signs 0 0x0) = box27825_5_gram10_right :=
  run_from_zero row27825Orientation.signs 0 box27825_5_gram10_right

private def box27825_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram10_right 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27825_5_gram12_left : Option (Grid 12) := box27825_5_gram12_leftRows.map Grid.ofRows
private theorem box27825_5_gram12_left_eq : splitChild? row27825Orientation.signs box27825_5_gram10_right 0 0 0 7 (159249262494504) false = box27825_5_gram12_left := by decide +kernel

private def box27825_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_5_gram10_right 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27825_5_gram12_right : Option (Grid 12) := box27825_5_gram12_rightRows.map Grid.ofRows
private theorem box27825_5_gram12_right_eq : splitChild? row27825Orientation.signs box27825_5_gram10_right 0 0 0 7 (159249262494504) true = box27825_5_gram12_right := by decide +kernel

private def box27825_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram12_left.bind (run row27825Orientation.signs 5 0x908191a0a94080a4a072))).map Grid.toRows)
private def box27825_5_gram13_run0 : Option (Grid 12) := box27825_5_gram13_run0Rows.map Grid.ofRows
private theorem box27825_5_gram13_run0_eq : (box27825_5_gram12_left.bind (run row27825Orientation.signs 5 0x908191a0a94080a4a072)) = box27825_5_gram13_run0 := by decide +kernel

private theorem box27825_5_gram13_run : box27825_5_gram12_left.bind (run row27825Orientation.signs 5 0x908191a0a94080a4a072) = box27825_5_gram13_run0 :=
  box27825_5_gram13_run0_eq

def box27825_5_gram13 : Tree 12 := .close 5 0x908191a0a94080a4a072
private theorem box27825_5_gram13_checked : box27825_5_gram13.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box27825_5_gram13_run (by decide +kernel)

private def box27825_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_5_gram12_right.bind (run row27825Orientation.signs 15 0x108381a28072705282a1a2718231213071205210321021a7a28171908270))).map Grid.toRows)
private def box27825_5_gram14_run0 : Option (Grid 12) := box27825_5_gram14_run0Rows.map Grid.ofRows
private theorem box27825_5_gram14_run0_eq : (box27825_5_gram12_right.bind (run row27825Orientation.signs 15 0x108381a28072705282a1a2718231213071205210321021a7a28171908270)) = box27825_5_gram14_run0 := by decide +kernel

private theorem box27825_5_gram14_run : box27825_5_gram12_right.bind (run row27825Orientation.signs 15 0x108381a28072705282a1a2718231213071205210321021a7a28171908270) = box27825_5_gram14_run0 :=
  box27825_5_gram14_run0_eq

def box27825_5_gram14 : Tree 12 := .close 15 0x108381a28072705282a1a2718231213071205210321021a7a28171908270
private theorem box27825_5_gram14_checked : box27825_5_gram14.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box27825_5_gram14_run (by decide +kernel)

def box27825_5_gram12 : Tree 12 := .split 0 0x0 0 7 (159249262494504) box27825_5_gram13 box27825_5_gram14
private theorem box27825_5_gram12_checked : box27825_5_gram12.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box27825_5_gram12_run box27825_5_gram12_left_eq box27825_5_gram12_right_eq box27825_5_gram13_checked box27825_5_gram14_checked

def box27825_5_gram10 : Tree 12 := .split 1 0xa072 0 8 (114756288986714) box27825_5_gram11 box27825_5_gram12
private theorem box27825_5_gram10_checked : box27825_5_gram10.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27825_5_gram10_run box27825_5_gram10_left_eq box27825_5_gram10_right_eq box27825_5_gram11_checked box27825_5_gram12_checked

def box27825_5_gram0 : Tree 12 := .split 9 0xa281a0412150321071a8a184918482715021 0 7 (112494026408898) box27825_5_gram1 box27825_5_gram10
private theorem box27825_5_gram0_checked : box27825_5_gram0.checkToFrom row27825Orientation.signs (fun _ => false) box27825_5_start = true :=
  Tree.checkToFrom_split_eq box27825_5_gram0_run box27825_5_gram0_left_eq box27825_5_gram0_right_eq box27825_5_gram1_checked box27825_5_gram10_checked

def box27825_5 : CoherenceTree 12 := .box box27825_5_gram0

theorem box27825_5_checked : box27825_5.withAngles row27825Pattern row27825Orientation.signs row27825Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27825Pattern) (s := row27825Orientation.signs) (cuts := row27825Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27825_5_gram0)
    box27825_5_start_eq box27825_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
