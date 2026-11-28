module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram826_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_31_gram888_run0 : Option (Grid 12) := box30328_31_gram888_run0Rows.map Grid.ofRows
private theorem box30328_31_gram888_run0_eq : (box30328_31_gram826_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_31_gram888_run0 := by decide +kernel

private theorem box30328_31_gram888_run : box30328_31_gram826_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_31_gram888_run0 :=
  box30328_31_gram888_run0_eq

private def box30328_31_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram888_run0 0 0 0 5 (164880669269076) false).map Grid.toRows)
private def box30328_31_gram888_left : Option (Grid 12) := box30328_31_gram888_leftRows.map Grid.ofRows
private theorem box30328_31_gram888_left_eq : splitChild? row30328Orientation.signs box30328_31_gram888_run0 0 0 0 5 (164880669269076) false = box30328_31_gram888_left := by decide +kernel

private def box30328_31_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram888_run0 0 0 0 5 (164880669269076) true).map Grid.toRows)
private def box30328_31_gram888_right : Option (Grid 12) := box30328_31_gram888_rightRows.map Grid.ofRows
private theorem box30328_31_gram888_right_eq : splitChild? row30328Orientation.signs box30328_31_gram888_run0 0 0 0 5 (164880669269076) true = box30328_31_gram888_right := by decide +kernel

private theorem box30328_31_gram889_run : box30328_31_gram888_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram888_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram888_left

private def box30328_31_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram888_left 0 0 0 7 (164880669269076) false).map Grid.toRows)
private def box30328_31_gram889_left : Option (Grid 12) := box30328_31_gram889_leftRows.map Grid.ofRows
private theorem box30328_31_gram889_left_eq : splitChild? row30328Orientation.signs box30328_31_gram888_left 0 0 0 7 (164880669269076) false = box30328_31_gram889_left := by decide +kernel

private def box30328_31_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram888_left 0 0 0 7 (164880669269076) true).map Grid.toRows)
private def box30328_31_gram889_right : Option (Grid 12) := box30328_31_gram889_rightRows.map Grid.ofRows
private theorem box30328_31_gram889_right_eq : splitChild? row30328Orientation.signs box30328_31_gram888_left 0 0 0 7 (164880669269076) true = box30328_31_gram889_right := by decide +kernel

private theorem box30328_31_gram890_run : box30328_31_gram889_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram889_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram889_left

private def box30328_31_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram889_left 0 0 5 7 (-94207914851440) false).map Grid.toRows)
private def box30328_31_gram890_left : Option (Grid 12) := box30328_31_gram890_leftRows.map Grid.ofRows
private theorem box30328_31_gram890_left_eq : splitChild? row30328Orientation.signs box30328_31_gram889_left 0 0 5 7 (-94207914851440) false = box30328_31_gram890_left := by decide +kernel

private def box30328_31_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram889_left 0 0 5 7 (-94207914851440) true).map Grid.toRows)
private def box30328_31_gram890_right : Option (Grid 12) := box30328_31_gram890_rightRows.map Grid.ofRows
private theorem box30328_31_gram890_right_eq : splitChild? row30328Orientation.signs box30328_31_gram889_left 0 0 5 7 (-94207914851440) true = box30328_31_gram890_right := by decide +kernel

private def box30328_31_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram890_left.bind (run row30328Orientation.signs 8 0x807382b68675876565b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_31_gram891_run0 : Option (Grid 12) := box30328_31_gram891_run0Rows.map Grid.ofRows
private theorem box30328_31_gram891_run0_eq : (box30328_31_gram890_left.bind (run row30328Orientation.signs 8 0x807382b68675876565b7b3a7b2a6ba75)) = box30328_31_gram891_run0 := by decide +kernel

private theorem box30328_31_gram891_run : box30328_31_gram890_left.bind (run row30328Orientation.signs 8 0x807382b68675876565b7b3a7b2a6ba75) = box30328_31_gram891_run0 :=
  box30328_31_gram891_run0_eq

private def box30328_31_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram891_run0 0 0 0 5 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram891_left : Option (Grid 12) := box30328_31_gram891_leftRows.map Grid.ofRows
private theorem box30328_31_gram891_left_eq : splitChild? row30328Orientation.signs box30328_31_gram891_run0 0 0 0 5 (142471575078895) false = box30328_31_gram891_left := by decide +kernel

private def box30328_31_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram891_run0 0 0 0 5 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram891_right : Option (Grid 12) := box30328_31_gram891_rightRows.map Grid.ofRows
private theorem box30328_31_gram891_right_eq : splitChild? row30328Orientation.signs box30328_31_gram891_run0 0 0 0 5 (142471575078895) true = box30328_31_gram891_right := by decide +kernel

private theorem box30328_31_gram892_run : box30328_31_gram891_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram891_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram891_left

private def box30328_31_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram891_left 0 0 0 7 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram892_left : Option (Grid 12) := box30328_31_gram892_leftRows.map Grid.ofRows
private theorem box30328_31_gram892_left_eq : splitChild? row30328Orientation.signs box30328_31_gram891_left 0 0 0 7 (142471575078895) false = box30328_31_gram892_left := by decide +kernel

private def box30328_31_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram891_left 0 0 0 7 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram892_right : Option (Grid 12) := box30328_31_gram892_rightRows.map Grid.ofRows
private theorem box30328_31_gram892_right_eq : splitChild? row30328Orientation.signs box30328_31_gram891_left 0 0 0 7 (142471575078895) true = box30328_31_gram892_right := by decide +kernel

private def box30328_31_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram892_left.bind (run row30328Orientation.signs 14 0x7063605263b86587b3878730805282b6867587308052825082303270))).map Grid.toRows)
private def box30328_31_gram893_run0 : Option (Grid 12) := box30328_31_gram893_run0Rows.map Grid.ofRows
private theorem box30328_31_gram893_run0_eq : (box30328_31_gram892_left.bind (run row30328Orientation.signs 14 0x7063605263b86587b3878730805282b6867587308052825082303270)) = box30328_31_gram893_run0 := by decide +kernel

private theorem box30328_31_gram893_run : box30328_31_gram892_left.bind (run row30328Orientation.signs 14 0x7063605263b86587b3878730805282b6867587308052825082303270) = box30328_31_gram893_run0 :=
  box30328_31_gram893_run0_eq

def box30328_31_gram893 : Tree 12 := .close 14 0x7063605263b86587b3878730805282b6867587308052825082303270
private theorem box30328_31_gram893_checked : box30328_31_gram893.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram892_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram893_run (by decide +kernel)

private def box30328_31_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram892_right.bind (run row30328Orientation.signs 32 0x6580865085206520658782766073805286a0a870a830873063b882b6b3a58073a372a0726072805232708650825082305320a8b682b672a6b37686758765a0738073a67265726372607232707230))).map Grid.toRows)
private def box30328_31_gram894_run0 : Option (Grid 12) := box30328_31_gram894_run0Rows.map Grid.ofRows
private theorem box30328_31_gram894_run0_eq : (box30328_31_gram892_right.bind (run row30328Orientation.signs 32 0x6580865085206520658782766073805286a0a870a830873063b882b6b3a58073a372a0726072805232708650825082305320a8b682b672a6b37686758765a0738073a67265726372607232707230)) = box30328_31_gram894_run0 := by decide +kernel

private def box30328_31_gram894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram894_run0.bind (run row30328Orientation.signs 7 0x6580865085206520658782766073))).map Grid.toRows)
private def box30328_31_gram894_run32 : Option (Grid 12) := box30328_31_gram894_run32Rows.map Grid.ofRows
private theorem box30328_31_gram894_run32_eq : (box30328_31_gram894_run0.bind (run row30328Orientation.signs 7 0x6580865085206520658782766073)) = box30328_31_gram894_run32 := by decide +kernel

private theorem box30328_31_gram894_run : box30328_31_gram892_right.bind (run row30328Orientation.signs 39 0x6580865085206520658782766073805286a0a870a830873063b882b6b3a58073a372a0726072805232708650825082305320a8b682b672a6b37686758765a0738073a67265726372607232707230) = box30328_31_gram894_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x6580865085206520658782766073805286a0a870a830873063b882b6b3a58073a372a0726072805232708650825082305320a8b682b672a6b37686758765a0738073a67265726372607232707230 box30328_31_gram894_run0_eq (box30328_31_gram894_run32_eq)

def box30328_31_gram894 : Tree 12 := .close 39 0x6580865085206520658782766073805286a0a870a830873063b882b6b3a58073a372a0726072805232708650825082305320a8b682b672a6b37686758765a0738073a67265726372607232707230
private theorem box30328_31_gram894_checked : box30328_31_gram894.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram892_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram894_run (by decide +kernel)

def box30328_31_gram892 : Tree 12 := .split 0 0x0 0 7 (142471575078895) box30328_31_gram893 box30328_31_gram894
private theorem box30328_31_gram892_checked : box30328_31_gram892.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram891_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram892_run box30328_31_gram892_left_eq box30328_31_gram892_right_eq box30328_31_gram893_checked box30328_31_gram894_checked

private def box30328_31_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram891_right.bind (run row30328Orientation.signs 3 0x82b686506052))).map Grid.toRows)
private def box30328_31_gram895_run0 : Option (Grid 12) := box30328_31_gram895_run0Rows.map Grid.ofRows
private theorem box30328_31_gram895_run0_eq : (box30328_31_gram891_right.bind (run row30328Orientation.signs 3 0x82b686506052)) = box30328_31_gram895_run0 := by decide +kernel

private theorem box30328_31_gram895_run : box30328_31_gram891_right.bind (run row30328Orientation.signs 3 0x82b686506052) = box30328_31_gram895_run0 :=
  box30328_31_gram895_run0_eq

private def box30328_31_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram895_run0 0 0 0 7 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram895_left : Option (Grid 12) := box30328_31_gram895_leftRows.map Grid.ofRows
private theorem box30328_31_gram895_left_eq : splitChild? row30328Orientation.signs box30328_31_gram895_run0 0 0 0 7 (142471575078895) false = box30328_31_gram895_left := by decide +kernel

private def box30328_31_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram895_run0 0 0 0 7 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram895_right : Option (Grid 12) := box30328_31_gram895_rightRows.map Grid.ofRows
private theorem box30328_31_gram895_right_eq : splitChild? row30328Orientation.signs box30328_31_gram895_run0 0 0 0 7 (142471575078895) true = box30328_31_gram895_right := by decide +kernel

private def box30328_31_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram895_left.bind (run row30328Orientation.signs 11 0x7063605263b86587b387867087308052825082303270))).map Grid.toRows)
private def box30328_31_gram896_run0 : Option (Grid 12) := box30328_31_gram896_run0Rows.map Grid.ofRows
private theorem box30328_31_gram896_run0_eq : (box30328_31_gram895_left.bind (run row30328Orientation.signs 11 0x7063605263b86587b387867087308052825082303270)) = box30328_31_gram896_run0 := by decide +kernel

private theorem box30328_31_gram896_run : box30328_31_gram895_left.bind (run row30328Orientation.signs 11 0x7063605263b86587b387867087308052825082303270) = box30328_31_gram896_run0 :=
  box30328_31_gram896_run0_eq

def box30328_31_gram896 : Tree 12 := .close 11 0x7063605263b86587b387867087308052825082303270
private theorem box30328_31_gram896_checked : box30328_31_gram896.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram895_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram896_run (by decide +kernel)

private def box30328_31_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram895_right.bind (run row30328Orientation.signs 27 0x80767685867587657083805260528730652060b882b680736572b05280526052865082508230b2a672a687658073a672657232707230))).map Grid.toRows)
private def box30328_31_gram897_run0 : Option (Grid 12) := box30328_31_gram897_run0Rows.map Grid.ofRows
private theorem box30328_31_gram897_run0_eq : (box30328_31_gram895_right.bind (run row30328Orientation.signs 27 0x80767685867587657083805260528730652060b882b680736572b05280526052865082508230b2a672a687658073a672657232707230)) = box30328_31_gram897_run0 := by decide +kernel

private theorem box30328_31_gram897_run : box30328_31_gram895_right.bind (run row30328Orientation.signs 27 0x80767685867587657083805260528730652060b882b680736572b05280526052865082508230b2a672a687658073a672657232707230) = box30328_31_gram897_run0 :=
  box30328_31_gram897_run0_eq

def box30328_31_gram897 : Tree 12 := .close 27 0x80767685867587657083805260528730652060b882b680736572b05280526052865082508230b2a672a687658073a672657232707230
private theorem box30328_31_gram897_checked : box30328_31_gram897.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram895_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram897_run (by decide +kernel)

def box30328_31_gram895 : Tree 12 := .split 3 0x82b686506052 0 7 (142471575078895) box30328_31_gram896 box30328_31_gram897
private theorem box30328_31_gram895_checked : box30328_31_gram895.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram891_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram895_run box30328_31_gram895_left_eq box30328_31_gram895_right_eq box30328_31_gram896_checked box30328_31_gram897_checked

def box30328_31_gram891 : Tree 12 := .split 8 0x807382b68675876565b7b3a7b2a6ba75 0 5 (142471575078895) box30328_31_gram892 box30328_31_gram895
private theorem box30328_31_gram891_checked : box30328_31_gram891.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram890_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram891_run box30328_31_gram891_left_eq box30328_31_gram891_right_eq box30328_31_gram892_checked box30328_31_gram895_checked

private def box30328_31_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram890_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_31_gram898_run0 : Option (Grid 12) := box30328_31_gram898_run0Rows.map Grid.ofRows
private theorem box30328_31_gram898_run0_eq : (box30328_31_gram890_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_31_gram898_run0 := by decide +kernel

private theorem box30328_31_gram898_run : box30328_31_gram890_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_31_gram898_run0 :=
  box30328_31_gram898_run0_eq

def box30328_31_gram898 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_31_gram898_checked : box30328_31_gram898.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram890_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram898_run (by decide +kernel)

def box30328_31_gram890 : Tree 12 := .split 0 0x0 5 7 (-94207914851440) box30328_31_gram891 box30328_31_gram898
private theorem box30328_31_gram890_checked : box30328_31_gram890.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram889_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram890_run box30328_31_gram890_left_eq box30328_31_gram890_right_eq box30328_31_gram891_checked box30328_31_gram898_checked

private def box30328_31_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram889_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_31_gram899_run0 : Option (Grid 12) := box30328_31_gram899_run0Rows.map Grid.ofRows
private theorem box30328_31_gram899_run0_eq : (box30328_31_gram889_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_31_gram899_run0 := by decide +kernel

private theorem box30328_31_gram899_run : box30328_31_gram889_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_31_gram899_run0 :=
  box30328_31_gram899_run0_eq

def box30328_31_gram899 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_31_gram899_checked : box30328_31_gram899.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram889_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram899_run (by decide +kernel)

def box30328_31_gram889 : Tree 12 := .split 0 0x0 0 7 (164880669269076) box30328_31_gram890 box30328_31_gram899
private theorem box30328_31_gram889_checked : box30328_31_gram889.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram888_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram889_run box30328_31_gram889_left_eq box30328_31_gram889_right_eq box30328_31_gram890_checked box30328_31_gram899_checked

private def box30328_31_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram888_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052))).map Grid.toRows)
private def box30328_31_gram900_run0 : Option (Grid 12) := box30328_31_gram900_run0Rows.map Grid.ofRows
private theorem box30328_31_gram900_run0_eq : (box30328_31_gram888_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052)) = box30328_31_gram900_run0 := by decide +kernel

private theorem box30328_31_gram900_run : box30328_31_gram888_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052) = box30328_31_gram900_run0 :=
  box30328_31_gram900_run0_eq

private def box30328_31_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram900_run0 0 0 0 7 (158231571094859) false).map Grid.toRows)
private def box30328_31_gram900_left : Option (Grid 12) := box30328_31_gram900_leftRows.map Grid.ofRows
private theorem box30328_31_gram900_left_eq : splitChild? row30328Orientation.signs box30328_31_gram900_run0 0 0 0 7 (158231571094859) false = box30328_31_gram900_left := by decide +kernel

private def box30328_31_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram900_run0 0 0 0 7 (158231571094859) true).map Grid.toRows)
private def box30328_31_gram900_right : Option (Grid 12) := box30328_31_gram900_rightRows.map Grid.ofRows
private theorem box30328_31_gram900_right_eq : splitChild? row30328Orientation.signs box30328_31_gram900_run0 0 0 0 7 (158231571094859) true = box30328_31_gram900_right := by decide +kernel

private def box30328_31_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram900_left.bind (run row30328Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30328_31_gram901_run0 : Option (Grid 12) := box30328_31_gram901_run0Rows.map Grid.ofRows
private theorem box30328_31_gram901_run0_eq : (box30328_31_gram900_left.bind (run row30328Orientation.signs 1 0x3270)) = box30328_31_gram901_run0 := by decide +kernel

private theorem box30328_31_gram901_run : box30328_31_gram900_left.bind (run row30328Orientation.signs 1 0x3270) = box30328_31_gram901_run0 :=
  box30328_31_gram901_run0_eq

private def box30328_31_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram901_run0 0 0 5 7 (-94207914851440) false).map Grid.toRows)
private def box30328_31_gram901_left : Option (Grid 12) := box30328_31_gram901_leftRows.map Grid.ofRows
private theorem box30328_31_gram901_left_eq : splitChild? row30328Orientation.signs box30328_31_gram901_run0 0 0 5 7 (-94207914851440) false = box30328_31_gram901_left := by decide +kernel

private def box30328_31_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram901_run0 0 0 5 7 (-94207914851440) true).map Grid.toRows)
private def box30328_31_gram901_right : Option (Grid 12) := box30328_31_gram901_rightRows.map Grid.ofRows
private theorem box30328_31_gram901_right_eq : splitChild? row30328Orientation.signs box30328_31_gram901_run0 0 0 5 7 (-94207914851440) true = box30328_31_gram901_right := by decide +kernel

private def box30328_31_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram901_left.bind (run row30328Orientation.signs 16 0x32a0a37232a0a37232a08073a372a05282b6a2b58675876565b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_31_gram902_run0 : Option (Grid 12) := box30328_31_gram902_run0Rows.map Grid.ofRows
private theorem box30328_31_gram902_run0_eq : (box30328_31_gram901_left.bind (run row30328Orientation.signs 16 0x32a0a37232a0a37232a08073a372a05282b6a2b58675876565b7b3a7b2a6ba75)) = box30328_31_gram902_run0 := by decide +kernel

private theorem box30328_31_gram902_run : box30328_31_gram901_left.bind (run row30328Orientation.signs 16 0x32a0a37232a0a37232a08073a372a05282b6a2b58675876565b7b3a7b2a6ba75) = box30328_31_gram902_run0 :=
  box30328_31_gram902_run0_eq

private def box30328_31_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram902_run0 0 0 0 5 (187289763459257) false).map Grid.toRows)
private def box30328_31_gram902_left : Option (Grid 12) := box30328_31_gram902_leftRows.map Grid.ofRows
private theorem box30328_31_gram902_left_eq : splitChild? row30328Orientation.signs box30328_31_gram902_run0 0 0 0 5 (187289763459257) false = box30328_31_gram902_left := by decide +kernel

private def box30328_31_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram902_run0 0 0 0 5 (187289763459257) true).map Grid.toRows)
private def box30328_31_gram902_right : Option (Grid 12) := box30328_31_gram902_rightRows.map Grid.ofRows
private theorem box30328_31_gram902_right_eq : splitChild? row30328Orientation.signs box30328_31_gram902_run0 0 0 0 5 (187289763459257) true = box30328_31_gram902_right := by decide +kernel

private def box30328_31_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram902_left.bind (run row30328Orientation.signs 22 0x76535362653232a063b8a3b753b76587b387a085a8758675a8728730805282b68675a8738730805282508230))).map Grid.toRows)
private def box30328_31_gram903_run0 : Option (Grid 12) := box30328_31_gram903_run0Rows.map Grid.ofRows
private theorem box30328_31_gram903_run0_eq : (box30328_31_gram902_left.bind (run row30328Orientation.signs 22 0x76535362653232a063b8a3b753b76587b387a085a8758675a8728730805282b68675a8738730805282508230)) = box30328_31_gram903_run0 := by decide +kernel

private theorem box30328_31_gram903_run : box30328_31_gram902_left.bind (run row30328Orientation.signs 22 0x76535362653232a063b8a3b753b76587b387a085a8758675a8728730805282b68675a8738730805282508230) = box30328_31_gram903_run0 :=
  box30328_31_gram903_run0_eq

def box30328_31_gram903 : Tree 12 := .close 22 0x76535362653232a063b8a3b753b76587b387a085a8758675a8728730805282b68675a8738730805282508230
private theorem box30328_31_gram903_checked : box30328_31_gram903.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram902_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram903_run (by decide +kernel)

private def box30328_31_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram902_right.bind (run row30328Orientation.signs 32 0x80738762805286a082a0768072808670a85087308520a8b782b686758765708380736582805282a0ba60a860a8508730a8b782b687658073a0528052605286a065a082a0a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0b052a0526052))).map Grid.toRows)
private def box30328_31_gram904_run0 : Option (Grid 12) := box30328_31_gram904_run0Rows.map Grid.ofRows
private theorem box30328_31_gram904_run0_eq : (box30328_31_gram902_right.bind (run row30328Orientation.signs 32 0x80738762805286a082a0768072808670a85087308520a8b782b686758765708380736582805282a0ba60a860a8508730a8b782b687658073a0528052605286a065a082a0a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0b052a0526052)) = box30328_31_gram904_run0 := by decide +kernel

private def box30328_31_gram904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram904_run0.bind (run row30328Orientation.signs 20 0x80738762805286a082a0768072808670a85087308520a8b782b686758765708380736582805282a0))).map Grid.toRows)
private def box30328_31_gram904_run32 : Option (Grid 12) := box30328_31_gram904_run32Rows.map Grid.ofRows
private theorem box30328_31_gram904_run32_eq : (box30328_31_gram904_run0.bind (run row30328Orientation.signs 20 0x80738762805286a082a0768072808670a85087308520a8b782b686758765708380736582805282a0)) = box30328_31_gram904_run32 := by decide +kernel

private theorem box30328_31_gram904_run : box30328_31_gram902_right.bind (run row30328Orientation.signs 52 0x80738762805286a082a0768072808670a85087308520a8b782b686758765708380736582805282a0ba60a860a8508730a8b782b687658073a0528052605286a065a082a0a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0b052a0526052) = box30328_31_gram904_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x80738762805286a082a0768072808670a85087308520a8b782b686758765708380736582805282a0ba60a860a8508730a8b782b687658073a0528052605286a065a082a0a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0b052a0526052 box30328_31_gram904_run0_eq (box30328_31_gram904_run32_eq)

def box30328_31_gram904 : Tree 12 := .close 52 0x80738762805286a082a0768072808670a85087308520a8b782b686758765708380736582805282a0ba60a860a8508730a8b782b687658073a0528052605286a065a082a0a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0b052a0526052
private theorem box30328_31_gram904_checked : box30328_31_gram904.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram902_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram904_run (by decide +kernel)

def box30328_31_gram902 : Tree 12 := .split 16 0x32a0a37232a0a37232a08073a372a05282b6a2b58675876565b7b3a7b2a6ba75 0 5 (187289763459257) box30328_31_gram903 box30328_31_gram904
private theorem box30328_31_gram902_checked : box30328_31_gram902.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram901_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram902_run box30328_31_gram902_left_eq box30328_31_gram902_right_eq box30328_31_gram903_checked box30328_31_gram904_checked

private def box30328_31_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram901_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_31_gram905_run0 : Option (Grid 12) := box30328_31_gram905_run0Rows.map Grid.ofRows
private theorem box30328_31_gram905_run0_eq : (box30328_31_gram901_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_31_gram905_run0 := by decide +kernel

private theorem box30328_31_gram905_run : box30328_31_gram901_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_31_gram905_run0 :=
  box30328_31_gram905_run0_eq

def box30328_31_gram905 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_31_gram905_checked : box30328_31_gram905.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram901_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram905_run (by decide +kernel)

def box30328_31_gram901 : Tree 12 := .split 1 0x3270 5 7 (-94207914851440) box30328_31_gram902 box30328_31_gram905
private theorem box30328_31_gram901_checked : box30328_31_gram901.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram900_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram901_run box30328_31_gram901_left_eq box30328_31_gram901_right_eq box30328_31_gram902_checked box30328_31_gram905_checked

private def box30328_31_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram900_right.bind (run row30328Orientation.signs 6 0xa32032a7a073a37232707230))).map Grid.toRows)
private def box30328_31_gram906_run0 : Option (Grid 12) := box30328_31_gram906_run0Rows.map Grid.ofRows
private theorem box30328_31_gram906_run0_eq : (box30328_31_gram900_right.bind (run row30328Orientation.signs 6 0xa32032a7a073a37232707230)) = box30328_31_gram906_run0 := by decide +kernel

private theorem box30328_31_gram906_run : box30328_31_gram900_right.bind (run row30328Orientation.signs 6 0xa32032a7a073a37232707230) = box30328_31_gram906_run0 :=
  box30328_31_gram906_run0_eq

def box30328_31_gram906 : Tree 12 := .close 6 0xa32032a7a073a37232707230
private theorem box30328_31_gram906_checked : box30328_31_gram906.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram900_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram906_run (by decide +kernel)

def box30328_31_gram900 : Tree 12 := .split 4 0x70a3a3723270a052 0 7 (158231571094859) box30328_31_gram901 box30328_31_gram906
private theorem box30328_31_gram900_checked : box30328_31_gram900.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram888_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram900_run box30328_31_gram900_left_eq box30328_31_gram900_right_eq box30328_31_gram901_checked box30328_31_gram906_checked

def box30328_31_gram888 : Tree 12 := .split 1 0x65a7 0 5 (164880669269076) box30328_31_gram889 box30328_31_gram900
theorem box30328_31_gram888_checked : box30328_31_gram888.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram826_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram888_run box30328_31_gram888_left_eq box30328_31_gram888_right_eq box30328_31_gram889_checked box30328_31_gram900_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
