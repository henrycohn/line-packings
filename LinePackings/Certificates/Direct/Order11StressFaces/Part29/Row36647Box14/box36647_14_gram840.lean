module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_14_gram840_run : box36647_14_gram708_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram708_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram708_right

private def box36647_14_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram708_right 0 0 5 6 (151352488492470) false).map Grid.toRows)
private def box36647_14_gram840_left : Option (Grid 11) := box36647_14_gram840_leftRows.map Grid.ofRows
private theorem box36647_14_gram840_left_eq : splitChild? row36647Orientation.signs box36647_14_gram708_right 0 0 5 6 (151352488492470) false = box36647_14_gram840_left := by decide +kernel

private def box36647_14_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram708_right 0 0 5 6 (151352488492470) true).map Grid.toRows)
private def box36647_14_gram840_right : Option (Grid 11) := box36647_14_gram840_rightRows.map Grid.ofRows
private theorem box36647_14_gram840_right_eq : splitChild? row36647Orientation.signs box36647_14_gram708_right 0 0 5 6 (151352488492470) true = box36647_14_gram840_right := by decide +kernel

private def box36647_14_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram840_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_14_gram841_run0 : Option (Grid 11) := box36647_14_gram841_run0Rows.map Grid.ofRows
private theorem box36647_14_gram841_run0_eq : (box36647_14_gram840_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram841_run0 := by decide +kernel

private theorem box36647_14_gram841_run : box36647_14_gram840_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram841_run0 :=
  box36647_14_gram841_run0_eq

private def box36647_14_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram841_run0 0 0 4 5 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram841_left : Option (Grid 11) := box36647_14_gram841_leftRows.map Grid.ofRows
private theorem box36647_14_gram841_left_eq : splitChild? row36647Orientation.signs box36647_14_gram841_run0 0 0 4 5 (77382656350752) false = box36647_14_gram841_left := by decide +kernel

private def box36647_14_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram841_run0 0 0 4 5 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram841_right : Option (Grid 11) := box36647_14_gram841_rightRows.map Grid.ofRows
private theorem box36647_14_gram841_right_eq : splitChild? row36647Orientation.signs box36647_14_gram841_run0 0 0 4 5 (77382656350752) true = box36647_14_gram841_right := by decide +kernel

private theorem box36647_14_gram842_run : box36647_14_gram841_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram841_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram841_left

private def box36647_14_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram841_left 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram842_left : Option (Grid 11) := box36647_14_gram842_leftRows.map Grid.ofRows
private theorem box36647_14_gram842_left_eq : splitChild? row36647Orientation.signs box36647_14_gram841_left 0 0 4 6 (-126695877778564) false = box36647_14_gram842_left := by decide +kernel

private def box36647_14_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram841_left 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram842_right : Option (Grid 11) := box36647_14_gram842_rightRows.map Grid.ofRows
private theorem box36647_14_gram842_right_eq : splitChild? row36647Orientation.signs box36647_14_gram841_left 0 0 4 6 (-126695877778564) true = box36647_14_gram842_right := by decide +kernel

private def box36647_14_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram842_left.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_14_gram843_run0 : Option (Grid 11) := box36647_14_gram843_run0Rows.map Grid.ofRows
private theorem box36647_14_gram843_run0_eq : (box36647_14_gram842_left.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_14_gram843_run0 := by decide +kernel

private theorem box36647_14_gram843_run : box36647_14_gram842_left.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_14_gram843_run0 :=
  box36647_14_gram843_run0_eq

private def box36647_14_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram843_run0 0 0 5 6 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram843_left : Option (Grid 11) := box36647_14_gram843_leftRows.map Grid.ofRows
private theorem box36647_14_gram843_left_eq : splitChild? row36647Orientation.signs box36647_14_gram843_run0 0 0 5 6 (126695877778564) false = box36647_14_gram843_left := by decide +kernel

private def box36647_14_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram843_run0 0 0 5 6 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram843_right : Option (Grid 11) := box36647_14_gram843_rightRows.map Grid.ofRows
private theorem box36647_14_gram843_right_eq : splitChild? row36647Orientation.signs box36647_14_gram843_run0 0 0 5 6 (126695877778564) true = box36647_14_gram843_right := by decide +kernel

private def box36647_14_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram843_left.bind (run row36647Orientation.signs 6 0x6542425121a621a5a2654265))).map Grid.toRows)
private def box36647_14_gram844_run0 : Option (Grid 11) := box36647_14_gram844_run0Rows.map Grid.ofRows
private theorem box36647_14_gram844_run0_eq : (box36647_14_gram843_left.bind (run row36647Orientation.signs 6 0x6542425121a621a5a2654265)) = box36647_14_gram844_run0 := by decide +kernel

private theorem box36647_14_gram844_run : box36647_14_gram843_left.bind (run row36647Orientation.signs 6 0x6542425121a621a5a2654265) = box36647_14_gram844_run0 :=
  box36647_14_gram844_run0_eq

def box36647_14_gram844 : Tree 11 := .close 6 0x6542425121a621a5a2654265
private theorem box36647_14_gram844_checked : box36647_14_gram844.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram843_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram844_run (by decide +kernel)

private def box36647_14_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram843_right.bind (run row36647Orientation.signs 8 0x6542425121a6426561949154615242a621a5a2659564))).map Grid.toRows)
private def box36647_14_gram845_run0 : Option (Grid 11) := box36647_14_gram845_run0Rows.map Grid.ofRows
private theorem box36647_14_gram845_run0_eq : (box36647_14_gram843_right.bind (run row36647Orientation.signs 8 0x6542425121a6426561949154615242a621a5a2659564)) = box36647_14_gram845_run0 := by decide +kernel

private def box36647_14_gram845_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram845_run0.bind (run row36647Orientation.signs 3 0x6542425121a6))).map Grid.toRows)
private def box36647_14_gram845_run8 : Option (Grid 11) := box36647_14_gram845_run8Rows.map Grid.ofRows
private theorem box36647_14_gram845_run8_eq : (box36647_14_gram845_run0.bind (run row36647Orientation.signs 3 0x6542425121a6)) = box36647_14_gram845_run8 := by decide +kernel

private theorem box36647_14_gram845_run : box36647_14_gram843_right.bind (run row36647Orientation.signs 11 0x6542425121a6426561949154615242a621a5a2659564) = box36647_14_gram845_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x6542425121a6426561949154615242a621a5a2659564 box36647_14_gram845_run0_eq (box36647_14_gram845_run8_eq)

def box36647_14_gram845 : Tree 11 := .close 11 0x6542425121a6426561949154615242a621a5a2659564
private theorem box36647_14_gram845_checked : box36647_14_gram845.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram843_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram845_run (by decide +kernel)

def box36647_14_gram843 : Tree 11 := .split 4 0x6194915442a69564 5 6 (126695877778564) box36647_14_gram844 box36647_14_gram845
private theorem box36647_14_gram843_checked : box36647_14_gram843.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram842_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram843_run box36647_14_gram843_left_eq box36647_14_gram843_right_eq box36647_14_gram844_checked box36647_14_gram845_checked

private def box36647_14_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram842_right.bind (run row36647Orientation.signs 5 0x42656194915442a69564))).map Grid.toRows)
private def box36647_14_gram846_run0 : Option (Grid 11) := box36647_14_gram846_run0Rows.map Grid.ofRows
private theorem box36647_14_gram846_run0_eq : (box36647_14_gram842_right.bind (run row36647Orientation.signs 5 0x42656194915442a69564)) = box36647_14_gram846_run0 := by decide +kernel

private theorem box36647_14_gram846_run : box36647_14_gram842_right.bind (run row36647Orientation.signs 5 0x42656194915442a69564) = box36647_14_gram846_run0 :=
  box36647_14_gram846_run0_eq

private def box36647_14_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram846_run0 0 0 5 6 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram846_left : Option (Grid 11) := box36647_14_gram846_leftRows.map Grid.ofRows
private theorem box36647_14_gram846_left_eq : splitChild? row36647Orientation.signs box36647_14_gram846_run0 0 0 5 6 (126695877778564) false = box36647_14_gram846_left := by decide +kernel

private def box36647_14_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram846_run0 0 0 5 6 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram846_right : Option (Grid 11) := box36647_14_gram846_rightRows.map Grid.ofRows
private theorem box36647_14_gram846_right_eq : splitChild? row36647Orientation.signs box36647_14_gram846_run0 0 0 5 6 (126695877778564) true = box36647_14_gram846_right := by decide +kernel

private def box36647_14_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram846_left.bind (run row36647Orientation.signs 7 0x652121a6a2656154645261524251))).map Grid.toRows)
private def box36647_14_gram847_run0 : Option (Grid 11) := box36647_14_gram847_run0Rows.map Grid.ofRows
private theorem box36647_14_gram847_run0_eq : (box36647_14_gram846_left.bind (run row36647Orientation.signs 7 0x652121a6a2656154645261524251)) = box36647_14_gram847_run0 := by decide +kernel

private theorem box36647_14_gram847_run : box36647_14_gram846_left.bind (run row36647Orientation.signs 7 0x652121a6a2656154645261524251) = box36647_14_gram847_run0 :=
  box36647_14_gram847_run0_eq

def box36647_14_gram847 : Tree 11 := .close 7 0x652121a6a2656154645261524251
private theorem box36647_14_gram847_checked : box36647_14_gram847.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram846_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram847_run (by decide +kernel)

private def box36647_14_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram846_right.bind (run row36647Orientation.signs 5 0x425121a6a26542656152))).map Grid.toRows)
private def box36647_14_gram848_run0 : Option (Grid 11) := box36647_14_gram848_run0Rows.map Grid.ofRows
private theorem box36647_14_gram848_run0_eq : (box36647_14_gram846_right.bind (run row36647Orientation.signs 5 0x425121a6a26542656152)) = box36647_14_gram848_run0 := by decide +kernel

private theorem box36647_14_gram848_run : box36647_14_gram846_right.bind (run row36647Orientation.signs 5 0x425121a6a26542656152) = box36647_14_gram848_run0 :=
  box36647_14_gram848_run0_eq

def box36647_14_gram848 : Tree 11 := .close 5 0x425121a6a26542656152
private theorem box36647_14_gram848_checked : box36647_14_gram848.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram846_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram848_run (by decide +kernel)

def box36647_14_gram846 : Tree 11 := .split 5 0x42656194915442a69564 5 6 (126695877778564) box36647_14_gram847 box36647_14_gram848
private theorem box36647_14_gram846_checked : box36647_14_gram846.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram842_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram846_run box36647_14_gram846_left_eq box36647_14_gram846_right_eq box36647_14_gram847_checked box36647_14_gram848_checked

def box36647_14_gram842 : Tree 11 := .split 0 0x0 4 6 (-126695877778564) box36647_14_gram843 box36647_14_gram846
private theorem box36647_14_gram842_checked : box36647_14_gram842.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram841_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram842_run box36647_14_gram842_left_eq box36647_14_gram842_right_eq box36647_14_gram843_checked box36647_14_gram846_checked

private theorem box36647_14_gram849_run : box36647_14_gram841_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram841_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram841_right

private def box36647_14_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram841_right 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram849_left : Option (Grid 11) := box36647_14_gram849_leftRows.map Grid.ofRows
private theorem box36647_14_gram849_left_eq : splitChild? row36647Orientation.signs box36647_14_gram841_right 0 0 4 6 (-126695877778564) false = box36647_14_gram849_left := by decide +kernel

private def box36647_14_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram841_right 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram849_right : Option (Grid 11) := box36647_14_gram849_rightRows.map Grid.ofRows
private theorem box36647_14_gram849_right_eq : splitChild? row36647Orientation.signs box36647_14_gram841_right 0 0 4 6 (-126695877778564) true = box36647_14_gram849_right := by decide +kernel

private theorem box36647_14_gram850_run : box36647_14_gram849_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram849_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram849_left

private def box36647_14_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram849_left 0 0 5 6 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram850_left : Option (Grid 11) := box36647_14_gram850_leftRows.map Grid.ofRows
private theorem box36647_14_gram850_left_eq : splitChild? row36647Orientation.signs box36647_14_gram849_left 0 0 5 6 (126695877778564) false = box36647_14_gram850_left := by decide +kernel

private def box36647_14_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram849_left 0 0 5 6 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram850_right : Option (Grid 11) := box36647_14_gram850_rightRows.map Grid.ofRows
private theorem box36647_14_gram850_right_eq : splitChild? row36647Orientation.signs box36647_14_gram849_left 0 0 5 6 (126695877778564) true = box36647_14_gram850_right := by decide +kernel

private def box36647_14_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram850_left.bind (run row36647Orientation.signs 8 0x6542425142a621a661949154a26595646152))).map Grid.toRows)
private def box36647_14_gram851_run0 : Option (Grid 11) := box36647_14_gram851_run0Rows.map Grid.ofRows
private theorem box36647_14_gram851_run0_eq : (box36647_14_gram850_left.bind (run row36647Orientation.signs 8 0x6542425142a621a661949154a26595646152)) = box36647_14_gram851_run0 := by decide +kernel

private def box36647_14_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram851_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_14_gram851_run8 : Option (Grid 11) := box36647_14_gram851_run8Rows.map Grid.ofRows
private theorem box36647_14_gram851_run8_eq : (box36647_14_gram851_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_14_gram851_run8 := by decide +kernel

private theorem box36647_14_gram851_run : box36647_14_gram850_left.bind (run row36647Orientation.signs 9 0x6542425142a621a661949154a26595646152) = box36647_14_gram851_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425142a621a661949154a26595646152 box36647_14_gram851_run0_eq (box36647_14_gram851_run8_eq)

def box36647_14_gram851 : Tree 11 := .close 9 0x6542425142a621a661949154a26595646152
private theorem box36647_14_gram851_checked : box36647_14_gram851.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram850_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram851_run (by decide +kernel)

private def box36647_14_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram850_right.bind (run row36647Orientation.signs 6 0x615242a6927621a5a2659564))).map Grid.toRows)
private def box36647_14_gram852_run0 : Option (Grid 11) := box36647_14_gram852_run0Rows.map Grid.ofRows
private theorem box36647_14_gram852_run0_eq : (box36647_14_gram850_right.bind (run row36647Orientation.signs 6 0x615242a6927621a5a2659564)) = box36647_14_gram852_run0 := by decide +kernel

private theorem box36647_14_gram852_run : box36647_14_gram850_right.bind (run row36647Orientation.signs 6 0x615242a6927621a5a2659564) = box36647_14_gram852_run0 :=
  box36647_14_gram852_run0_eq

private def box36647_14_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram852_run0 0 0 4 5 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram852_left : Option (Grid 11) := box36647_14_gram852_leftRows.map Grid.ofRows
private theorem box36647_14_gram852_left_eq : splitChild? row36647Orientation.signs box36647_14_gram852_run0 0 0 4 5 (89710961707705) false = box36647_14_gram852_left := by decide +kernel

private def box36647_14_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram852_run0 0 0 4 5 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram852_right : Option (Grid 11) := box36647_14_gram852_rightRows.map Grid.ofRows
private theorem box36647_14_gram852_right_eq : splitChild? row36647Orientation.signs box36647_14_gram852_run0 0 0 4 5 (89710961707705) true = box36647_14_gram852_right := by decide +kernel

private def box36647_14_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram852_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154))).map Grid.toRows)
private def box36647_14_gram853_run0 : Option (Grid 11) := box36647_14_gram853_run0Rows.map Grid.ofRows
private theorem box36647_14_gram853_run0_eq : (box36647_14_gram852_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154)) = box36647_14_gram853_run0 := by decide +kernel

private theorem box36647_14_gram853_run : box36647_14_gram852_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154) = box36647_14_gram853_run0 :=
  box36647_14_gram853_run0_eq

def box36647_14_gram853 : Tree 11 := .close 6 0x6542425121a6426561949154
private theorem box36647_14_gram853_checked : box36647_14_gram853.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram852_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram853_run (by decide +kernel)

private def box36647_14_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram852_right.bind (run row36647Orientation.signs 8 0x526464526542425121a942a6a465a9649154a4524251))).map Grid.toRows)
private def box36647_14_gram854_run0 : Option (Grid 11) := box36647_14_gram854_run0Rows.map Grid.ofRows
private theorem box36647_14_gram854_run0_eq : (box36647_14_gram852_right.bind (run row36647Orientation.signs 8 0x526464526542425121a942a6a465a9649154a4524251)) = box36647_14_gram854_run0 := by decide +kernel

private def box36647_14_gram854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram854_run0.bind (run row36647Orientation.signs 3 0x526464526542))).map Grid.toRows)
private def box36647_14_gram854_run8 : Option (Grid 11) := box36647_14_gram854_run8Rows.map Grid.ofRows
private theorem box36647_14_gram854_run8_eq : (box36647_14_gram854_run0.bind (run row36647Orientation.signs 3 0x526464526542)) = box36647_14_gram854_run8 := by decide +kernel

private theorem box36647_14_gram854_run : box36647_14_gram852_right.bind (run row36647Orientation.signs 11 0x526464526542425121a942a6a465a9649154a4524251) = box36647_14_gram854_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x526464526542425121a942a6a465a9649154a4524251 box36647_14_gram854_run0_eq (box36647_14_gram854_run8_eq)

def box36647_14_gram854 : Tree 11 := .close 11 0x526464526542425121a942a6a465a9649154a4524251
private theorem box36647_14_gram854_checked : box36647_14_gram854.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram852_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram854_run (by decide +kernel)

def box36647_14_gram852 : Tree 11 := .split 6 0x615242a6927621a5a2659564 4 5 (89710961707705) box36647_14_gram853 box36647_14_gram854
private theorem box36647_14_gram852_checked : box36647_14_gram852.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram850_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram852_run box36647_14_gram852_left_eq box36647_14_gram852_right_eq box36647_14_gram853_checked box36647_14_gram854_checked

def box36647_14_gram850 : Tree 11 := .split 0 0x0 5 6 (126695877778564) box36647_14_gram851 box36647_14_gram852
private theorem box36647_14_gram850_checked : box36647_14_gram850.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram849_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram850_run box36647_14_gram850_left_eq box36647_14_gram850_right_eq box36647_14_gram851_checked box36647_14_gram852_checked

private def box36647_14_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram849_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_14_gram855_run0 : Option (Grid 11) := box36647_14_gram855_run0Rows.map Grid.ofRows
private theorem box36647_14_gram855_run0_eq : (box36647_14_gram849_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_14_gram855_run0 := by decide +kernel

private theorem box36647_14_gram855_run : box36647_14_gram849_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_14_gram855_run0 :=
  box36647_14_gram855_run0_eq

private def box36647_14_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram855_run0 0 0 5 6 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram855_left : Option (Grid 11) := box36647_14_gram855_leftRows.map Grid.ofRows
private theorem box36647_14_gram855_left_eq : splitChild? row36647Orientation.signs box36647_14_gram855_run0 0 0 5 6 (126695877778564) false = box36647_14_gram855_left := by decide +kernel

private def box36647_14_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram855_run0 0 0 5 6 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram855_right : Option (Grid 11) := box36647_14_gram855_rightRows.map Grid.ofRows
private theorem box36647_14_gram855_right_eq : splitChild? row36647Orientation.signs box36647_14_gram855_run0 0 0 5 6 (126695877778564) true = box36647_14_gram855_right := by decide +kernel

private def box36647_14_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram855_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152))).map Grid.toRows)
private def box36647_14_gram856_run0 : Option (Grid 11) := box36647_14_gram856_run0Rows.map Grid.ofRows
private theorem box36647_14_gram856_run0_eq : (box36647_14_gram855_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152)) = box36647_14_gram856_run0 := by decide +kernel

private theorem box36647_14_gram856_run : box36647_14_gram855_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152) = box36647_14_gram856_run0 :=
  box36647_14_gram856_run0_eq

def box36647_14_gram856 : Tree 11 := .close 5 0x425121a6a26542656152
private theorem box36647_14_gram856_checked : box36647_14_gram856.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram855_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram856_run (by decide +kernel)

private def box36647_14_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram855_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265))).map Grid.toRows)
private def box36647_14_gram857_run0 : Option (Grid 11) := box36647_14_gram857_run0Rows.map Grid.ofRows
private theorem box36647_14_gram857_run0_eq : (box36647_14_gram855_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265)) = box36647_14_gram857_run0 := by decide +kernel

private theorem box36647_14_gram857_run : box36647_14_gram855_right.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265) = box36647_14_gram857_run0 :=
  box36647_14_gram857_run0_eq

def box36647_14_gram857 : Tree 11 := .close 5 0x6542425121a5a2654265
private theorem box36647_14_gram857_checked : box36647_14_gram857.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram855_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram857_run (by decide +kernel)

def box36647_14_gram855 : Tree 11 := .split 4 0x6194915442a69564 5 6 (126695877778564) box36647_14_gram856 box36647_14_gram857
private theorem box36647_14_gram855_checked : box36647_14_gram855.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram849_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram855_run box36647_14_gram855_left_eq box36647_14_gram855_right_eq box36647_14_gram856_checked box36647_14_gram857_checked

def box36647_14_gram849 : Tree 11 := .split 0 0x0 4 6 (-126695877778564) box36647_14_gram850 box36647_14_gram855
private theorem box36647_14_gram849_checked : box36647_14_gram849.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram841_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram849_run box36647_14_gram849_left_eq box36647_14_gram849_right_eq box36647_14_gram850_checked box36647_14_gram855_checked

def box36647_14_gram841 : Tree 11 := .split 1 0xa265 4 5 (77382656350752) box36647_14_gram842 box36647_14_gram849
private theorem box36647_14_gram841_checked : box36647_14_gram841.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram840_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram841_run box36647_14_gram841_left_eq box36647_14_gram841_right_eq box36647_14_gram842_checked box36647_14_gram849_checked

private def box36647_14_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram840_right.bind (run row36647Orientation.signs 4 0x927621a5a2657652))).map Grid.toRows)
private def box36647_14_gram858_run0 : Option (Grid 11) := box36647_14_gram858_run0Rows.map Grid.ofRows
private theorem box36647_14_gram858_run0_eq : (box36647_14_gram840_right.bind (run row36647Orientation.signs 4 0x927621a5a2657652)) = box36647_14_gram858_run0 := by decide +kernel

private theorem box36647_14_gram858_run : box36647_14_gram840_right.bind (run row36647Orientation.signs 4 0x927621a5a2657652) = box36647_14_gram858_run0 :=
  box36647_14_gram858_run0_eq

private def box36647_14_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram858_run0 0 0 4 5 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram858_left : Option (Grid 11) := box36647_14_gram858_leftRows.map Grid.ofRows
private theorem box36647_14_gram858_left_eq : splitChild? row36647Orientation.signs box36647_14_gram858_run0 0 0 4 5 (77382656350752) false = box36647_14_gram858_left := by decide +kernel

private def box36647_14_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram858_run0 0 0 4 5 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram858_right : Option (Grid 11) := box36647_14_gram858_rightRows.map Grid.ofRows
private theorem box36647_14_gram858_right_eq : splitChild? row36647Orientation.signs box36647_14_gram858_run0 0 0 4 5 (77382656350752) true = box36647_14_gram858_right := by decide +kernel

private def box36647_14_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram858_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_14_gram859_run0 : Option (Grid 11) := box36647_14_gram859_run0Rows.map Grid.ofRows
private theorem box36647_14_gram859_run0_eq : (box36647_14_gram858_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_14_gram859_run0 := by decide +kernel

private theorem box36647_14_gram859_run : box36647_14_gram858_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_14_gram859_run0 :=
  box36647_14_gram859_run0_eq

private def box36647_14_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram859_run0 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram859_left : Option (Grid 11) := box36647_14_gram859_leftRows.map Grid.ofRows
private theorem box36647_14_gram859_left_eq : splitChild? row36647Orientation.signs box36647_14_gram859_run0 0 0 4 6 (-126695877778564) false = box36647_14_gram859_left := by decide +kernel

private def box36647_14_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram859_run0 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram859_right : Option (Grid 11) := box36647_14_gram859_rightRows.map Grid.ofRows
private theorem box36647_14_gram859_right_eq : splitChild? row36647Orientation.signs box36647_14_gram859_run0 0 0 4 6 (-126695877778564) true = box36647_14_gram859_right := by decide +kernel

private def box36647_14_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram859_left.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_14_gram860_run0 : Option (Grid 11) := box36647_14_gram860_run0Rows.map Grid.ofRows
private theorem box36647_14_gram860_run0_eq : (box36647_14_gram859_left.bind (run row36647Orientation.signs 1 0x9564)) = box36647_14_gram860_run0 := by decide +kernel

private theorem box36647_14_gram860_run : box36647_14_gram859_left.bind (run row36647Orientation.signs 1 0x9564) = box36647_14_gram860_run0 :=
  box36647_14_gram860_run0_eq

private def box36647_14_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram860_run0 0 0 5 6 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram860_left : Option (Grid 11) := box36647_14_gram860_leftRows.map Grid.ofRows
private theorem box36647_14_gram860_left_eq : splitChild? row36647Orientation.signs box36647_14_gram860_run0 0 0 5 6 (176009099206376) false = box36647_14_gram860_left := by decide +kernel

private def box36647_14_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram860_run0 0 0 5 6 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram860_right : Option (Grid 11) := box36647_14_gram860_rightRows.map Grid.ofRows
private theorem box36647_14_gram860_right_eq : splitChild? row36647Orientation.signs box36647_14_gram860_run0 0 0 5 6 (176009099206376) true = box36647_14_gram860_right := by decide +kernel

private def box36647_14_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram860_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_14_gram861_run0 : Option (Grid 11) := box36647_14_gram861_run0Rows.map Grid.ofRows
private theorem box36647_14_gram861_run0_eq : (box36647_14_gram860_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_14_gram861_run0 := by decide +kernel

private theorem box36647_14_gram861_run : box36647_14_gram860_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_14_gram861_run0 :=
  box36647_14_gram861_run0_eq

private def box36647_14_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram861_run0 0 0 4 5 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram861_left : Option (Grid 11) := box36647_14_gram861_leftRows.map Grid.ofRows
private theorem box36647_14_gram861_left_eq : splitChild? row36647Orientation.signs box36647_14_gram861_run0 0 0 4 5 (65054350993799) false = box36647_14_gram861_left := by decide +kernel

private def box36647_14_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram861_run0 0 0 4 5 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram861_right : Option (Grid 11) := box36647_14_gram861_rightRows.map Grid.ofRows
private theorem box36647_14_gram861_right_eq : splitChild? row36647Orientation.signs box36647_14_gram861_run0 0 0 4 5 (65054350993799) true = box36647_14_gram861_right := by decide +kernel

private def box36647_14_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram861_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a4659564))).map Grid.toRows)
private def box36647_14_gram862_run0 : Option (Grid 11) := box36647_14_gram862_run0Rows.map Grid.ofRows
private theorem box36647_14_gram862_run0_eq : (box36647_14_gram861_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a4659564)) = box36647_14_gram862_run0 := by decide +kernel

private def box36647_14_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram862_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_14_gram862_run8 : Option (Grid 11) := box36647_14_gram862_run8Rows.map Grid.ofRows
private theorem box36647_14_gram862_run8_eq : (box36647_14_gram862_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_14_gram862_run8 := by decide +kernel

private theorem box36647_14_gram862_run : box36647_14_gram861_left.bind (run row36647Orientation.signs 9 0x6542425121a642656194915442a6a4659564) = box36647_14_gram862_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a642656194915442a6a4659564 box36647_14_gram862_run0_eq (box36647_14_gram862_run8_eq)

def box36647_14_gram862 : Tree 11 := .close 9 0x6542425121a642656194915442a6a4659564
private theorem box36647_14_gram862_checked : box36647_14_gram862.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram861_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram862_run (by decide +kernel)

private def box36647_14_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram861_right.bind (run row36647Orientation.signs 8 0x52646542425121a9429692a1a9616194a9649154))).map Grid.toRows)
private def box36647_14_gram863_run0 : Option (Grid 11) := box36647_14_gram863_run0Rows.map Grid.ofRows
private theorem box36647_14_gram863_run0_eq : (box36647_14_gram861_right.bind (run row36647Orientation.signs 8 0x52646542425121a9429692a1a9616194a9649154)) = box36647_14_gram863_run0 := by decide +kernel

private def box36647_14_gram863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram863_run0.bind (run row36647Orientation.signs 2 0x52646542))).map Grid.toRows)
private def box36647_14_gram863_run8 : Option (Grid 11) := box36647_14_gram863_run8Rows.map Grid.ofRows
private theorem box36647_14_gram863_run8_eq : (box36647_14_gram863_run0.bind (run row36647Orientation.signs 2 0x52646542)) = box36647_14_gram863_run8 := by decide +kernel

private theorem box36647_14_gram863_run : box36647_14_gram861_right.bind (run row36647Orientation.signs 10 0x52646542425121a9429692a1a9616194a9649154) = box36647_14_gram863_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x52646542425121a9429692a1a9616194a9649154 box36647_14_gram863_run0_eq (box36647_14_gram863_run8_eq)

def box36647_14_gram863 : Tree 11 := .close 10 0x52646542425121a9429692a1a9616194a9649154
private theorem box36647_14_gram863_checked : box36647_14_gram863.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram861_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram863_run (by decide +kernel)

def box36647_14_gram861 : Tree 11 := .split 3 0x615221a5a265 4 5 (65054350993799) box36647_14_gram862 box36647_14_gram863
private theorem box36647_14_gram861_checked : box36647_14_gram861.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram860_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram861_run box36647_14_gram861_left_eq box36647_14_gram861_right_eq box36647_14_gram862_checked box36647_14_gram863_checked

private def box36647_14_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram860_right.bind (run row36647Orientation.signs 8 0x429692644296925442767496429676a5a752425121a5a2659564))).map Grid.toRows)
private def box36647_14_gram864_run0 : Option (Grid 11) := box36647_14_gram864_run0Rows.map Grid.ofRows
private theorem box36647_14_gram864_run0_eq : (box36647_14_gram860_right.bind (run row36647Orientation.signs 8 0x429692644296925442767496429676a5a752425121a5a2659564)) = box36647_14_gram864_run0 := by decide +kernel

private def box36647_14_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram864_run0.bind (run row36647Orientation.signs 5 0x42969264429692544276))).map Grid.toRows)
private def box36647_14_gram864_run8 : Option (Grid 11) := box36647_14_gram864_run8Rows.map Grid.ofRows
private theorem box36647_14_gram864_run8_eq : (box36647_14_gram864_run0.bind (run row36647Orientation.signs 5 0x42969264429692544276)) = box36647_14_gram864_run8 := by decide +kernel

private theorem box36647_14_gram864_run : box36647_14_gram860_right.bind (run row36647Orientation.signs 13 0x429692644296925442767496429676a5a752425121a5a2659564) = box36647_14_gram864_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x429692644296925442767496429676a5a752425121a5a2659564 box36647_14_gram864_run0_eq (box36647_14_gram864_run8_eq)

def box36647_14_gram864 : Tree 11 := .close 13 0x429692644296925442767496429676a5a752425121a5a2659564
private theorem box36647_14_gram864_checked : box36647_14_gram864.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram860_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram864_run (by decide +kernel)

def box36647_14_gram860 : Tree 11 := .split 1 0x9564 5 6 (176009099206376) box36647_14_gram861 box36647_14_gram864
private theorem box36647_14_gram860_checked : box36647_14_gram860.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram859_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram860_run box36647_14_gram860_left_eq box36647_14_gram860_right_eq box36647_14_gram861_checked box36647_14_gram864_checked

private def box36647_14_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram859_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_14_gram865_run0 : Option (Grid 11) := box36647_14_gram865_run0Rows.map Grid.ofRows
private theorem box36647_14_gram865_run0_eq : (box36647_14_gram859_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_14_gram865_run0 := by decide +kernel

private theorem box36647_14_gram865_run : box36647_14_gram859_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_14_gram865_run0 :=
  box36647_14_gram865_run0_eq

private def box36647_14_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram865_run0 0 0 5 6 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram865_left : Option (Grid 11) := box36647_14_gram865_leftRows.map Grid.ofRows
private theorem box36647_14_gram865_left_eq : splitChild? row36647Orientation.signs box36647_14_gram865_run0 0 0 5 6 (176009099206376) false = box36647_14_gram865_left := by decide +kernel

private def box36647_14_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram865_run0 0 0 5 6 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram865_right : Option (Grid 11) := box36647_14_gram865_rightRows.map Grid.ofRows
private theorem box36647_14_gram865_right_eq : splitChild? row36647Orientation.signs box36647_14_gram865_run0 0 0 5 6 (176009099206376) true = box36647_14_gram865_right := by decide +kernel

private def box36647_14_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram865_left.bind (run row36647Orientation.signs 8 0x625454626542425142a621a5a465a265))).map Grid.toRows)
private def box36647_14_gram866_run0 : Option (Grid 11) := box36647_14_gram866_run0Rows.map Grid.ofRows
private theorem box36647_14_gram866_run0_eq : (box36647_14_gram865_left.bind (run row36647Orientation.signs 8 0x625454626542425142a621a5a465a265)) = box36647_14_gram866_run0 := by decide +kernel

private theorem box36647_14_gram866_run : box36647_14_gram865_left.bind (run row36647Orientation.signs 8 0x625454626542425142a621a5a465a265) = box36647_14_gram866_run0 :=
  box36647_14_gram866_run0_eq

def box36647_14_gram866 : Tree 11 := .close 8 0x625454626542425142a621a5a465a265
private theorem box36647_14_gram866_checked : box36647_14_gram866.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram865_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram866_run (by decide +kernel)

private def box36647_14_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram865_right.bind (run row36647Orientation.signs 8 0x5264645265424251427621a5a26574627652))).map Grid.toRows)
private def box36647_14_gram867_run0 : Option (Grid 11) := box36647_14_gram867_run0Rows.map Grid.ofRows
private theorem box36647_14_gram867_run0_eq : (box36647_14_gram865_right.bind (run row36647Orientation.signs 8 0x5264645265424251427621a5a26574627652)) = box36647_14_gram867_run0 := by decide +kernel

private def box36647_14_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram867_run0.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_14_gram867_run8 : Option (Grid 11) := box36647_14_gram867_run8Rows.map Grid.ofRows
private theorem box36647_14_gram867_run8_eq : (box36647_14_gram867_run0.bind (run row36647Orientation.signs 1 0x5264)) = box36647_14_gram867_run8 := by decide +kernel

private theorem box36647_14_gram867_run : box36647_14_gram865_right.bind (run row36647Orientation.signs 9 0x5264645265424251427621a5a26574627652) = box36647_14_gram867_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x5264645265424251427621a5a26574627652 box36647_14_gram867_run0_eq (box36647_14_gram867_run8_eq)

def box36647_14_gram867 : Tree 11 := .close 9 0x5264645265424251427621a5a26574627652
private theorem box36647_14_gram867_checked : box36647_14_gram867.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram865_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram867_run (by decide +kernel)

def box36647_14_gram865 : Tree 11 := .split 1 0x4296 5 6 (176009099206376) box36647_14_gram866 box36647_14_gram867
private theorem box36647_14_gram865_checked : box36647_14_gram865.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram859_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram865_run box36647_14_gram865_left_eq box36647_14_gram865_right_eq box36647_14_gram866_checked box36647_14_gram867_checked

def box36647_14_gram859 : Tree 11 := .split 1 0x4251 4 6 (-126695877778564) box36647_14_gram860 box36647_14_gram865
private theorem box36647_14_gram859_checked : box36647_14_gram859.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram858_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram859_run box36647_14_gram859_left_eq box36647_14_gram859_right_eq box36647_14_gram860_checked box36647_14_gram865_checked

private def box36647_14_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram858_right.bind (run row36647Orientation.signs 2 0xa4514251))).map Grid.toRows)
private def box36647_14_gram868_run0 : Option (Grid 11) := box36647_14_gram868_run0Rows.map Grid.ofRows
private theorem box36647_14_gram868_run0_eq : (box36647_14_gram858_right.bind (run row36647Orientation.signs 2 0xa4514251)) = box36647_14_gram868_run0 := by decide +kernel

private theorem box36647_14_gram868_run : box36647_14_gram858_right.bind (run row36647Orientation.signs 2 0xa4514251) = box36647_14_gram868_run0 :=
  box36647_14_gram868_run0_eq

private def box36647_14_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram868_run0 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram868_left : Option (Grid 11) := box36647_14_gram868_leftRows.map Grid.ofRows
private theorem box36647_14_gram868_left_eq : splitChild? row36647Orientation.signs box36647_14_gram868_run0 0 0 4 6 (-126695877778564) false = box36647_14_gram868_left := by decide +kernel

private def box36647_14_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram868_run0 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram868_right : Option (Grid 11) := box36647_14_gram868_rightRows.map Grid.ofRows
private theorem box36647_14_gram868_right_eq : splitChild? row36647Orientation.signs box36647_14_gram868_run0 0 0 4 6 (-126695877778564) true = box36647_14_gram868_right := by decide +kernel

private def box36647_14_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram868_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_14_gram869_run0 : Option (Grid 11) := box36647_14_gram869_run0Rows.map Grid.ofRows
private theorem box36647_14_gram869_run0_eq : (box36647_14_gram868_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_14_gram869_run0 := by decide +kernel

private theorem box36647_14_gram869_run : box36647_14_gram868_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_14_gram869_run0 :=
  box36647_14_gram869_run0_eq

private def box36647_14_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram869_run0 0 0 5 6 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram869_left : Option (Grid 11) := box36647_14_gram869_leftRows.map Grid.ofRows
private theorem box36647_14_gram869_left_eq : splitChild? row36647Orientation.signs box36647_14_gram869_run0 0 0 5 6 (176009099206376) false = box36647_14_gram869_left := by decide +kernel

private def box36647_14_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram869_run0 0 0 5 6 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram869_right : Option (Grid 11) := box36647_14_gram869_rightRows.map Grid.ofRows
private theorem box36647_14_gram869_right_eq : splitChild? row36647Orientation.signs box36647_14_gram869_run0 0 0 5 6 (176009099206376) true = box36647_14_gram869_right := by decide +kernel

private def box36647_14_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram869_left.bind (run row36647Orientation.signs 8 0x62949264425121a9429692a1a961a964a452615242a621a5a265))).map Grid.toRows)
private def box36647_14_gram870_run0 : Option (Grid 11) := box36647_14_gram870_run0Rows.map Grid.ofRows
private theorem box36647_14_gram870_run0_eq : (box36647_14_gram869_left.bind (run row36647Orientation.signs 8 0x62949264425121a9429692a1a961a964a452615242a621a5a265)) = box36647_14_gram870_run0 := by decide +kernel

private def box36647_14_gram870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram870_run0.bind (run row36647Orientation.signs 5 0x62949264425121a94296))).map Grid.toRows)
private def box36647_14_gram870_run8 : Option (Grid 11) := box36647_14_gram870_run8Rows.map Grid.ofRows
private theorem box36647_14_gram870_run8_eq : (box36647_14_gram870_run0.bind (run row36647Orientation.signs 5 0x62949264425121a94296)) = box36647_14_gram870_run8 := by decide +kernel

private theorem box36647_14_gram870_run : box36647_14_gram869_left.bind (run row36647Orientation.signs 13 0x62949264425121a9429692a1a961a964a452615242a621a5a265) = box36647_14_gram870_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x62949264425121a9429692a1a961a964a452615242a621a5a265 box36647_14_gram870_run0_eq (box36647_14_gram870_run8_eq)

def box36647_14_gram870 : Tree 11 := .close 13 0x62949264425121a9429692a1a961a964a452615242a621a5a265
private theorem box36647_14_gram870_checked : box36647_14_gram870.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram869_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram870_run (by decide +kernel)

private def box36647_14_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram869_right.bind (run row36647Orientation.signs 8 0x429692649254427642514297749621a57465a26595647652))).map Grid.toRows)
private def box36647_14_gram871_run0 : Option (Grid 11) := box36647_14_gram871_run0Rows.map Grid.ofRows
private theorem box36647_14_gram871_run0_eq : (box36647_14_gram869_right.bind (run row36647Orientation.signs 8 0x429692649254427642514297749621a57465a26595647652)) = box36647_14_gram871_run0 := by decide +kernel

private def box36647_14_gram871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram871_run0.bind (run row36647Orientation.signs 4 0x4296926492544276))).map Grid.toRows)
private def box36647_14_gram871_run8 : Option (Grid 11) := box36647_14_gram871_run8Rows.map Grid.ofRows
private theorem box36647_14_gram871_run8_eq : (box36647_14_gram871_run0.bind (run row36647Orientation.signs 4 0x4296926492544276)) = box36647_14_gram871_run8 := by decide +kernel

private theorem box36647_14_gram871_run : box36647_14_gram869_right.bind (run row36647Orientation.signs 12 0x429692649254427642514297749621a57465a26595647652) = box36647_14_gram871_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x429692649254427642514297749621a57465a26595647652 box36647_14_gram871_run0_eq (box36647_14_gram871_run8_eq)

def box36647_14_gram871 : Tree 11 := .close 12 0x429692649254427642514297749621a57465a26595647652
private theorem box36647_14_gram871_checked : box36647_14_gram871.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram869_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram871_run (by decide +kernel)

def box36647_14_gram869 : Tree 11 := .split 3 0x619491549564 5 6 (176009099206376) box36647_14_gram870 box36647_14_gram871
private theorem box36647_14_gram869_checked : box36647_14_gram869.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram868_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram869_run box36647_14_gram869_left_eq box36647_14_gram869_right_eq box36647_14_gram870_checked box36647_14_gram871_checked

private def box36647_14_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram868_right.bind (run row36647Orientation.signs 3 0x915442969564))).map Grid.toRows)
private def box36647_14_gram872_run0 : Option (Grid 11) := box36647_14_gram872_run0Rows.map Grid.ofRows
private theorem box36647_14_gram872_run0_eq : (box36647_14_gram868_right.bind (run row36647Orientation.signs 3 0x915442969564)) = box36647_14_gram872_run0 := by decide +kernel

private theorem box36647_14_gram872_run : box36647_14_gram868_right.bind (run row36647Orientation.signs 3 0x915442969564) = box36647_14_gram872_run0 :=
  box36647_14_gram872_run0_eq

private def box36647_14_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram872_run0 0 0 5 6 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram872_left : Option (Grid 11) := box36647_14_gram872_leftRows.map Grid.ofRows
private theorem box36647_14_gram872_left_eq : splitChild? row36647Orientation.signs box36647_14_gram872_run0 0 0 5 6 (176009099206376) false = box36647_14_gram872_left := by decide +kernel

private def box36647_14_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram872_run0 0 0 5 6 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram872_right : Option (Grid 11) := box36647_14_gram872_rightRows.map Grid.ofRows
private theorem box36647_14_gram872_right_eq : splitChild? row36647Orientation.signs box36647_14_gram872_run0 0 0 5 6 (176009099206376) true = box36647_14_gram872_right := by decide +kernel

private def box36647_14_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram872_left.bind (run row36647Orientation.signs 8 0x7642425121a9927642767694a9647462a452425142a621a5a4657465a265))).map Grid.toRows)
private def box36647_14_gram873_run0 : Option (Grid 11) := box36647_14_gram873_run0Rows.map Grid.ofRows
private theorem box36647_14_gram873_run0_eq : (box36647_14_gram872_left.bind (run row36647Orientation.signs 8 0x7642425121a9927642767694a9647462a452425142a621a5a4657465a265)) = box36647_14_gram873_run0 := by decide +kernel

private def box36647_14_gram873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram873_run0.bind (run row36647Orientation.signs 7 0x7642425121a9927642767694a964))).map Grid.toRows)
private def box36647_14_gram873_run8 : Option (Grid 11) := box36647_14_gram873_run8Rows.map Grid.ofRows
private theorem box36647_14_gram873_run8_eq : (box36647_14_gram873_run0.bind (run row36647Orientation.signs 7 0x7642425121a9927642767694a964)) = box36647_14_gram873_run8 := by decide +kernel

private theorem box36647_14_gram873_run : box36647_14_gram872_left.bind (run row36647Orientation.signs 15 0x7642425121a9927642767694a9647462a452425142a621a5a4657465a265) = box36647_14_gram873_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x7642425121a9927642767694a9647462a452425142a621a5a4657465a265 box36647_14_gram873_run0_eq (box36647_14_gram873_run8_eq)

def box36647_14_gram873 : Tree 11 := .close 15 0x7642425121a9927642767694a9647462a452425142a621a5a4657465a265
private theorem box36647_14_gram873_checked : box36647_14_gram873.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram872_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram873_run (by decide +kernel)

private def box36647_14_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram872_right.bind (run row36647Orientation.signs 8 0x9264925442519276427621a5a26574627652))).map Grid.toRows)
private def box36647_14_gram874_run0 : Option (Grid 11) := box36647_14_gram874_run0Rows.map Grid.ofRows
private theorem box36647_14_gram874_run0_eq : (box36647_14_gram872_right.bind (run row36647Orientation.signs 8 0x9264925442519276427621a5a26574627652)) = box36647_14_gram874_run0 := by decide +kernel

private def box36647_14_gram874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram874_run0.bind (run row36647Orientation.signs 1 0x9264))).map Grid.toRows)
private def box36647_14_gram874_run8 : Option (Grid 11) := box36647_14_gram874_run8Rows.map Grid.ofRows
private theorem box36647_14_gram874_run8_eq : (box36647_14_gram874_run0.bind (run row36647Orientation.signs 1 0x9264)) = box36647_14_gram874_run8 := by decide +kernel

private theorem box36647_14_gram874_run : box36647_14_gram872_right.bind (run row36647Orientation.signs 9 0x9264925442519276427621a5a26574627652) = box36647_14_gram874_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x9264925442519276427621a5a26574627652 box36647_14_gram874_run0_eq (box36647_14_gram874_run8_eq)

def box36647_14_gram874 : Tree 11 := .close 9 0x9264925442519276427621a5a26574627652
private theorem box36647_14_gram874_checked : box36647_14_gram874.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram872_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram874_run (by decide +kernel)

def box36647_14_gram872 : Tree 11 := .split 3 0x915442969564 5 6 (176009099206376) box36647_14_gram873 box36647_14_gram874
private theorem box36647_14_gram872_checked : box36647_14_gram872.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram868_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram872_run box36647_14_gram872_left_eq box36647_14_gram872_right_eq box36647_14_gram873_checked box36647_14_gram874_checked

def box36647_14_gram868 : Tree 11 := .split 2 0xa4514251 4 6 (-126695877778564) box36647_14_gram869 box36647_14_gram872
private theorem box36647_14_gram868_checked : box36647_14_gram868.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram858_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram868_run box36647_14_gram868_left_eq box36647_14_gram868_right_eq box36647_14_gram869_checked box36647_14_gram872_checked

def box36647_14_gram858 : Tree 11 := .split 4 0x927621a5a2657652 4 5 (77382656350752) box36647_14_gram859 box36647_14_gram868
private theorem box36647_14_gram858_checked : box36647_14_gram858.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram840_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram858_run box36647_14_gram858_left_eq box36647_14_gram858_right_eq box36647_14_gram859_checked box36647_14_gram868_checked

def box36647_14_gram840 : Tree 11 := .split 0 0x0 5 6 (151352488492470) box36647_14_gram841 box36647_14_gram858
theorem box36647_14_gram840_checked : box36647_14_gram840.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram708_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram840_run box36647_14_gram840_left_eq box36647_14_gram840_right_eq box36647_14_gram841_checked box36647_14_gram858_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
