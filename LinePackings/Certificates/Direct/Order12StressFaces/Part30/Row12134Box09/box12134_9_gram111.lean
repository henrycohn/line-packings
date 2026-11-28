module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.Bounds

/-! # Gram checks for row 12134 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram110_left.bind (run row12134Orientation.signs 2 0x43a7a173))).map Grid.toRows)
private def box12134_9_gram111_run0 : Option (Grid 12) := box12134_9_gram111_run0Rows.map Grid.ofRows
private theorem box12134_9_gram111_run0_eq : (box12134_9_gram110_left.bind (run row12134Orientation.signs 2 0x43a7a173)) = box12134_9_gram111_run0 := by decide +kernel

private theorem box12134_9_gram111_run : box12134_9_gram110_left.bind (run row12134Orientation.signs 2 0x43a7a173) = box12134_9_gram111_run0 :=
  box12134_9_gram111_run0_eq

private def box12134_9_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram111_run0 0 0 9 10 (115399824534877) false).map Grid.toRows)
private def box12134_9_gram111_left : Option (Grid 12) := box12134_9_gram111_leftRows.map Grid.ofRows
private theorem box12134_9_gram111_left_eq : splitChild? row12134Orientation.signs box12134_9_gram111_run0 0 0 9 10 (115399824534877) false = box12134_9_gram111_left := by decide +kernel

private def box12134_9_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram111_run0 0 0 9 10 (115399824534877) true).map Grid.toRows)
private def box12134_9_gram111_right : Option (Grid 12) := box12134_9_gram111_rightRows.map Grid.ofRows
private theorem box12134_9_gram111_right_eq : splitChild? row12134Orientation.signs box12134_9_gram111_run0 0 0 9 10 (115399824534877) true = box12134_9_gram111_right := by decide +kernel

private def box12134_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram111_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_9_gram112_run0 : Option (Grid 12) := box12134_9_gram112_run0Rows.map Grid.ofRows
private theorem box12134_9_gram112_run0_eq : (box12134_9_gram111_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_9_gram112_run0 := by decide +kernel

private theorem box12134_9_gram112_run : box12134_9_gram111_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_9_gram112_run0 :=
  box12134_9_gram112_run0_eq

private def box12134_9_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram112_run0 0 0 3 9 (161441033371359) false).map Grid.toRows)
private def box12134_9_gram112_left : Option (Grid 12) := box12134_9_gram112_leftRows.map Grid.ofRows
private theorem box12134_9_gram112_left_eq : splitChild? row12134Orientation.signs box12134_9_gram112_run0 0 0 3 9 (161441033371359) false = box12134_9_gram112_left := by decide +kernel

private def box12134_9_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram112_run0 0 0 3 9 (161441033371359) true).map Grid.toRows)
private def box12134_9_gram112_right : Option (Grid 12) := box12134_9_gram112_rightRows.map Grid.ofRows
private theorem box12134_9_gram112_right_eq : splitChild? row12134Orientation.signs box12134_9_gram112_run0 0 0 3 9 (161441033371359) true = box12134_9_gram112_right := by decide +kernel

private theorem box12134_9_gram113_run : box12134_9_gram112_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram112_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram112_left

private def box12134_9_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram112_left 0 0 3 10 (-161441033371360) false).map Grid.toRows)
private def box12134_9_gram113_left : Option (Grid 12) := box12134_9_gram113_leftRows.map Grid.ofRows
private theorem box12134_9_gram113_left_eq : splitChild? row12134Orientation.signs box12134_9_gram112_left 0 0 3 10 (-161441033371360) false = box12134_9_gram113_left := by decide +kernel

private def box12134_9_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram112_left 0 0 3 10 (-161441033371360) true).map Grid.toRows)
private def box12134_9_gram113_right : Option (Grid 12) := box12134_9_gram113_rightRows.map Grid.ofRows
private theorem box12134_9_gram113_right_eq : splitChild? row12134Orientation.signs box12134_9_gram112_left 0 0 3 10 (-161441033371360) true = box12134_9_gram113_right := by decide +kernel

private def box12134_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram113_left.bind (run row12134Orientation.signs 15 0x97417430431071949783918381734073874370848493403143a787a3a873))).map Grid.toRows)
private def box12134_9_gram114_run0 : Option (Grid 12) := box12134_9_gram114_run0Rows.map Grid.ofRows
private theorem box12134_9_gram114_run0_eq : (box12134_9_gram113_left.bind (run row12134Orientation.signs 15 0x97417430431071949783918381734073874370848493403143a787a3a873)) = box12134_9_gram114_run0 := by decide +kernel

private theorem box12134_9_gram114_run : box12134_9_gram113_left.bind (run row12134Orientation.signs 15 0x97417430431071949783918381734073874370848493403143a787a3a873) = box12134_9_gram114_run0 :=
  box12134_9_gram114_run0_eq

def box12134_9_gram114 : Tree 12 := .close 15 0x97417430431071949783918381734073874370848493403143a787a3a873
private theorem box12134_9_gram114_checked : box12134_9_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram113_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram114_run (by decide +kernel)

private theorem box12134_9_gram115_run : box12134_9_gram113_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram113_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram113_right

private def box12134_9_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram113_right 0 0 9 10 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram115_left : Option (Grid 12) := box12134_9_gram115_leftRows.map Grid.ofRows
private theorem box12134_9_gram115_left_eq : splitChild? row12134Orientation.signs box12134_9_gram113_right 0 0 9 10 (69358615698395) false = box12134_9_gram115_left := by decide +kernel

private def box12134_9_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram113_right 0 0 9 10 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram115_right : Option (Grid 12) := box12134_9_gram115_rightRows.map Grid.ofRows
private theorem box12134_9_gram115_right_eq : splitChild? row12134Orientation.signs box12134_9_gram113_right 0 0 9 10 (69358615698395) true = box12134_9_gram115_right := by decide +kernel

private def box12134_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram115_left.bind (run row12134Orientation.signs 14 0x87a3a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_9_gram116_run0 : Option (Grid 12) := box12134_9_gram116_run0Rows.map Grid.ofRows
private theorem box12134_9_gram116_run0_eq : (box12134_9_gram115_left.bind (run row12134Orientation.signs 14 0x87a3a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_9_gram116_run0 := by decide +kernel

private theorem box12134_9_gram116_run : box12134_9_gram115_left.bind (run row12134Orientation.signs 14 0x87a3a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_9_gram116_run0 :=
  box12134_9_gram116_run0_eq

private def box12134_9_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram116_run0 0 0 3 9 (138420428953118) false).map Grid.toRows)
private def box12134_9_gram116_left : Option (Grid 12) := box12134_9_gram116_leftRows.map Grid.ofRows
private theorem box12134_9_gram116_left_eq : splitChild? row12134Orientation.signs box12134_9_gram116_run0 0 0 3 9 (138420428953118) false = box12134_9_gram116_left := by decide +kernel

private def box12134_9_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram116_run0 0 0 3 9 (138420428953118) true).map Grid.toRows)
private def box12134_9_gram116_right : Option (Grid 12) := box12134_9_gram116_rightRows.map Grid.ofRows
private theorem box12134_9_gram116_right_eq : splitChild? row12134Orientation.signs box12134_9_gram116_run0 0 0 3 9 (138420428953118) true = box12134_9_gram116_right := by decide +kernel

private def box12134_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram116_left.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a9849381938173))).map Grid.toRows)
private def box12134_9_gram117_run0 : Option (Grid 12) := box12134_9_gram117_run0Rows.map Grid.ofRows
private theorem box12134_9_gram117_run0_eq : (box12134_9_gram116_left.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a9849381938173)) = box12134_9_gram117_run0 := by decide +kernel

private theorem box12134_9_gram117_run : box12134_9_gram116_left.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a9849381938173) = box12134_9_gram117_run0 :=
  box12134_9_gram117_run0_eq

def box12134_9_gram117 : Tree 12 := .close 9 0x3194917497a39783874143a9849381938173
private theorem box12134_9_gram117_checked : box12134_9_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram116_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram117_run (by decide +kernel)

private def box12134_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram116_right.bind (run row12134Orientation.signs 11 0x91a7a194917497a397839143874143a9849381938173))).map Grid.toRows)
private def box12134_9_gram118_run0 : Option (Grid 12) := box12134_9_gram118_run0Rows.map Grid.ofRows
private theorem box12134_9_gram118_run0_eq : (box12134_9_gram116_right.bind (run row12134Orientation.signs 11 0x91a7a194917497a397839143874143a9849381938173)) = box12134_9_gram118_run0 := by decide +kernel

private theorem box12134_9_gram118_run : box12134_9_gram116_right.bind (run row12134Orientation.signs 11 0x91a7a194917497a397839143874143a9849381938173) = box12134_9_gram118_run0 :=
  box12134_9_gram118_run0_eq

def box12134_9_gram118 : Tree 12 := .close 11 0x91a7a194917497a397839143874143a9849381938173
private theorem box12134_9_gram118_checked : box12134_9_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram116_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram118_run (by decide +kernel)

def box12134_9_gram116 : Tree 12 := .split 14 0x87a3a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (138420428953118) box12134_9_gram117 box12134_9_gram118
private theorem box12134_9_gram116_checked : box12134_9_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram115_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram116_run box12134_9_gram116_left_eq box12134_9_gram116_right_eq box12134_9_gram117_checked box12134_9_gram118_checked

private def box12134_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram115_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_9_gram119_run0 : Option (Grid 12) := box12134_9_gram119_run0Rows.map Grid.ofRows
private theorem box12134_9_gram119_run0_eq : (box12134_9_gram115_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_9_gram119_run0 := by decide +kernel

private theorem box12134_9_gram119_run : box12134_9_gram115_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_9_gram119_run0 :=
  box12134_9_gram119_run0_eq

private def box12134_9_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram119_run0 0 0 3 9 (138420428953118) false).map Grid.toRows)
private def box12134_9_gram119_left : Option (Grid 12) := box12134_9_gram119_leftRows.map Grid.ofRows
private theorem box12134_9_gram119_left_eq : splitChild? row12134Orientation.signs box12134_9_gram119_run0 0 0 3 9 (138420428953118) false = box12134_9_gram119_left := by decide +kernel

private def box12134_9_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram119_run0 0 0 3 9 (138420428953118) true).map Grid.toRows)
private def box12134_9_gram119_right : Option (Grid 12) := box12134_9_gram119_rightRows.map Grid.ofRows
private theorem box12134_9_gram119_right_eq : splitChild? row12134Orientation.signs box12134_9_gram119_run0 0 0 3 9 (138420428953118) true = box12134_9_gram119_right := by decide +kernel

private def box12134_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram119_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_9_gram120_run0 : Option (Grid 12) := box12134_9_gram120_run0Rows.map Grid.ofRows
private theorem box12134_9_gram120_run0_eq : (box12134_9_gram119_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_9_gram120_run0 := by decide +kernel

private theorem box12134_9_gram120_run : box12134_9_gram119_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_9_gram120_run0 :=
  box12134_9_gram120_run0_eq

private def box12134_9_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram120_run0 0 0 3 10 (-138420428953119) false).map Grid.toRows)
private def box12134_9_gram120_left : Option (Grid 12) := box12134_9_gram120_leftRows.map Grid.ofRows
private theorem box12134_9_gram120_left_eq : splitChild? row12134Orientation.signs box12134_9_gram120_run0 0 0 3 10 (-138420428953119) false = box12134_9_gram120_left := by decide +kernel

private def box12134_9_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram120_run0 0 0 3 10 (-138420428953119) true).map Grid.toRows)
private def box12134_9_gram120_right : Option (Grid 12) := box12134_9_gram120_rightRows.map Grid.ofRows
private theorem box12134_9_gram120_right_eq : splitChild? row12134Orientation.signs box12134_9_gram120_run0 0 0 3 10 (-138420428953119) true = box12134_9_gram120_right := by decide +kernel

private def box12134_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram120_left.bind (run row12134Orientation.signs 8 0x8471874181748493817343a787a3a893))).map Grid.toRows)
private def box12134_9_gram121_run0 : Option (Grid 12) := box12134_9_gram121_run0Rows.map Grid.ofRows
private theorem box12134_9_gram121_run0_eq : (box12134_9_gram120_left.bind (run row12134Orientation.signs 8 0x8471874181748493817343a787a3a893)) = box12134_9_gram121_run0 := by decide +kernel

private theorem box12134_9_gram121_run : box12134_9_gram120_left.bind (run row12134Orientation.signs 8 0x8471874181748493817343a787a3a893) = box12134_9_gram121_run0 :=
  box12134_9_gram121_run0_eq

def box12134_9_gram121 : Tree 12 := .close 8 0x8471874181748493817343a787a3a893
private theorem box12134_9_gram121_checked : box12134_9_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram120_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram121_run (by decide +kernel)

private def box12134_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram120_right.bind (run row12134Orientation.signs 12 0x974197bab794719497a39783874184939183817387a3a893))).map Grid.toRows)
private def box12134_9_gram122_run0 : Option (Grid 12) := box12134_9_gram122_run0Rows.map Grid.ofRows
private theorem box12134_9_gram122_run0_eq : (box12134_9_gram120_right.bind (run row12134Orientation.signs 12 0x974197bab794719497a39783874184939183817387a3a893)) = box12134_9_gram122_run0 := by decide +kernel

private theorem box12134_9_gram122_run : box12134_9_gram120_right.bind (run row12134Orientation.signs 12 0x974197bab794719497a39783874184939183817387a3a893) = box12134_9_gram122_run0 :=
  box12134_9_gram122_run0_eq

def box12134_9_gram122 : Tree 12 := .close 12 0x974197bab794719497a39783874184939183817387a3a893
private theorem box12134_9_gram122_checked : box12134_9_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram120_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram122_run (by decide +kernel)

def box12134_9_gram120 : Tree 12 := .split 1 0x8193 3 10 (-138420428953119) box12134_9_gram121 box12134_9_gram122
private theorem box12134_9_gram120_checked : box12134_9_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram119_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram120_run box12134_9_gram120_left_eq box12134_9_gram120_right_eq box12134_9_gram121_checked box12134_9_gram122_checked

private def box12134_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram119_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_9_gram123_run0 : Option (Grid 12) := box12134_9_gram123_run0Rows.map Grid.ofRows
private theorem box12134_9_gram123_run0_eq : (box12134_9_gram119_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_9_gram123_run0 := by decide +kernel

private theorem box12134_9_gram123_run : box12134_9_gram119_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_9_gram123_run0 :=
  box12134_9_gram123_run0_eq

private def box12134_9_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram123_run0 0 0 3 10 (-138420428953119) false).map Grid.toRows)
private def box12134_9_gram123_left : Option (Grid 12) := box12134_9_gram123_leftRows.map Grid.ofRows
private theorem box12134_9_gram123_left_eq : splitChild? row12134Orientation.signs box12134_9_gram123_run0 0 0 3 10 (-138420428953119) false = box12134_9_gram123_left := by decide +kernel

private def box12134_9_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram123_run0 0 0 3 10 (-138420428953119) true).map Grid.toRows)
private def box12134_9_gram123_right : Option (Grid 12) := box12134_9_gram123_rightRows.map Grid.ofRows
private theorem box12134_9_gram123_right_eq : splitChild? row12134Orientation.signs box12134_9_gram123_run0 0 0 3 10 (-138420428953119) true = box12134_9_gram123_right := by decide +kernel

private def box12134_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram123_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893))).map Grid.toRows)
private def box12134_9_gram124_run0 : Option (Grid 12) := box12134_9_gram124_run0Rows.map Grid.ofRows
private theorem box12134_9_gram124_run0_eq : (box12134_9_gram123_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893)) = box12134_9_gram124_run0 := by decide +kernel

private theorem box12134_9_gram124_run : box12134_9_gram123_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893) = box12134_9_gram124_run0 :=
  box12134_9_gram124_run0_eq

def box12134_9_gram124 : Tree 12 := .close 7 0x817484938173847143a787a3a893
private theorem box12134_9_gram124_checked : box12134_9_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram123_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram124_run (by decide +kernel)

private def box12134_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram123_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_9_gram125_run0 : Option (Grid 12) := box12134_9_gram125_run0Rows.map Grid.ofRows
private theorem box12134_9_gram125_run0_eq : (box12134_9_gram123_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_9_gram125_run0 := by decide +kernel

private theorem box12134_9_gram125_run : box12134_9_gram123_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_9_gram125_run0 :=
  box12134_9_gram125_run0_eq

def box12134_9_gram125 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_9_gram125_checked : box12134_9_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram123_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram125_run (by decide +kernel)

def box12134_9_gram123 : Tree 12 := .split 1 0x8193 3 10 (-138420428953119) box12134_9_gram124 box12134_9_gram125
private theorem box12134_9_gram123_checked : box12134_9_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram119_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram123_run box12134_9_gram123_left_eq box12134_9_gram123_right_eq box12134_9_gram124_checked box12134_9_gram125_checked

def box12134_9_gram119 : Tree 12 := .split 1 0xb4a9 3 9 (138420428953118) box12134_9_gram120 box12134_9_gram123
private theorem box12134_9_gram119_checked : box12134_9_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram115_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram119_run box12134_9_gram119_left_eq box12134_9_gram119_right_eq box12134_9_gram120_checked box12134_9_gram123_checked

def box12134_9_gram115 : Tree 12 := .split 0 0x0 9 10 (69358615698395) box12134_9_gram116 box12134_9_gram119
private theorem box12134_9_gram115_checked : box12134_9_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram113_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram115_run box12134_9_gram115_left_eq box12134_9_gram115_right_eq box12134_9_gram116_checked box12134_9_gram119_checked

def box12134_9_gram113 : Tree 12 := .split 0 0x0 3 10 (-161441033371360) box12134_9_gram114 box12134_9_gram115
private theorem box12134_9_gram113_checked : box12134_9_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram112_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram113_run box12134_9_gram113_left_eq box12134_9_gram113_right_eq box12134_9_gram114_checked box12134_9_gram115_checked

private theorem box12134_9_gram126_run : box12134_9_gram112_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram112_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram112_right

private def box12134_9_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram112_right 0 0 3 10 (-161441033371360) false).map Grid.toRows)
private def box12134_9_gram126_left : Option (Grid 12) := box12134_9_gram126_leftRows.map Grid.ofRows
private theorem box12134_9_gram126_left_eq : splitChild? row12134Orientation.signs box12134_9_gram112_right 0 0 3 10 (-161441033371360) false = box12134_9_gram126_left := by decide +kernel

private def box12134_9_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram112_right 0 0 3 10 (-161441033371360) true).map Grid.toRows)
private def box12134_9_gram126_right : Option (Grid 12) := box12134_9_gram126_rightRows.map Grid.ofRows
private theorem box12134_9_gram126_right_eq : splitChild? row12134Orientation.signs box12134_9_gram112_right 0 0 3 10 (-161441033371360) true = box12134_9_gram126_right := by decide +kernel

private def box12134_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram126_left.bind (run row12134Orientation.signs 12 0x84918471918381738743843143a787a38193a873914343a1))).map Grid.toRows)
private def box12134_9_gram127_run0 : Option (Grid 12) := box12134_9_gram127_run0Rows.map Grid.ofRows
private theorem box12134_9_gram127_run0_eq : (box12134_9_gram126_left.bind (run row12134Orientation.signs 12 0x84918471918381738743843143a787a38193a873914343a1)) = box12134_9_gram127_run0 := by decide +kernel

private theorem box12134_9_gram127_run : box12134_9_gram126_left.bind (run row12134Orientation.signs 12 0x84918471918381738743843143a787a38193a873914343a1) = box12134_9_gram127_run0 :=
  box12134_9_gram127_run0_eq

def box12134_9_gram127 : Tree 12 := .close 12 0x84918471918381738743843143a787a38193a873914343a1
private theorem box12134_9_gram127_checked : box12134_9_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram126_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram127_run (by decide +kernel)

private theorem box12134_9_gram128_run : box12134_9_gram126_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram126_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram126_right

private def box12134_9_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram126_right 0 0 9 10 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram128_left : Option (Grid 12) := box12134_9_gram128_leftRows.map Grid.ofRows
private theorem box12134_9_gram128_left_eq : splitChild? row12134Orientation.signs box12134_9_gram126_right 0 0 9 10 (69358615698395) false = box12134_9_gram128_left := by decide +kernel

private def box12134_9_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram126_right 0 0 9 10 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram128_right : Option (Grid 12) := box12134_9_gram128_rightRows.map Grid.ofRows
private theorem box12134_9_gram128_right_eq : splitChild? row12134Orientation.signs box12134_9_gram126_right 0 0 9 10 (69358615698395) true = box12134_9_gram128_right := by decide +kernel

private def box12134_9_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram128_left.bind (run row12134Orientation.signs 17 0xb4a9a9b487a3b4a9a9b4a8b484b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_9_gram129_run0 : Option (Grid 12) := box12134_9_gram129_run0Rows.map Grid.ofRows
private theorem box12134_9_gram129_run0_eq : (box12134_9_gram128_left.bind (run row12134Orientation.signs 17 0xb4a9a9b487a3b4a9a9b4a8b484b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_9_gram129_run0 := by decide +kernel

private theorem box12134_9_gram129_run : box12134_9_gram128_left.bind (run row12134Orientation.signs 17 0xb4a9a9b487a3b4a9a9b4a8b484b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_9_gram129_run0 :=
  box12134_9_gram129_run0_eq

private def box12134_9_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram129_run0 0 0 3 9 (184461637789600) false).map Grid.toRows)
private def box12134_9_gram129_left : Option (Grid 12) := box12134_9_gram129_leftRows.map Grid.ofRows
private theorem box12134_9_gram129_left_eq : splitChild? row12134Orientation.signs box12134_9_gram129_run0 0 0 3 9 (184461637789600) false = box12134_9_gram129_left := by decide +kernel

private def box12134_9_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram129_run0 0 0 3 9 (184461637789600) true).map Grid.toRows)
private def box12134_9_gram129_right : Option (Grid 12) := box12134_9_gram129_rightRows.map Grid.ofRows
private theorem box12134_9_gram129_right_eq : splitChild? row12134Orientation.signs box12134_9_gram129_run0 0 0 3 9 (184461637789600) true = box12134_9_gram129_right := by decide +kernel

private def box12134_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram129_left.bind (run row12134Orientation.signs 12 0xa043403143988493a07370818471873143a9819391838173))).map Grid.toRows)
private def box12134_9_gram130_run0 : Option (Grid 12) := box12134_9_gram130_run0Rows.map Grid.ofRows
private theorem box12134_9_gram130_run0_eq : (box12134_9_gram129_left.bind (run row12134Orientation.signs 12 0xa043403143988493a07370818471873143a9819391838173)) = box12134_9_gram130_run0 := by decide +kernel

private theorem box12134_9_gram130_run : box12134_9_gram129_left.bind (run row12134Orientation.signs 12 0xa043403143988493a07370818471873143a9819391838173) = box12134_9_gram130_run0 :=
  box12134_9_gram130_run0_eq

def box12134_9_gram130 : Tree 12 := .close 12 0xa043403143988493a07370818471873143a9819391838173
private theorem box12134_9_gram130_checked : box12134_9_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram129_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram130_run (by decide +kernel)

private def box12134_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram129_right.bind (run row12134Orientation.signs 19 0x819781947194917491a3978397a1847197418731a9b4a19487a391a3a8938193978391838173))).map Grid.toRows)
private def box12134_9_gram131_run0 : Option (Grid 12) := box12134_9_gram131_run0Rows.map Grid.ofRows
private theorem box12134_9_gram131_run0_eq : (box12134_9_gram129_right.bind (run row12134Orientation.signs 19 0x819781947194917491a3978397a1847197418731a9b4a19487a391a3a8938193978391838173)) = box12134_9_gram131_run0 := by decide +kernel

private theorem box12134_9_gram131_run : box12134_9_gram129_right.bind (run row12134Orientation.signs 19 0x819781947194917491a3978397a1847197418731a9b4a19487a391a3a8938193978391838173) = box12134_9_gram131_run0 :=
  box12134_9_gram131_run0_eq

def box12134_9_gram131 : Tree 12 := .close 19 0x819781947194917491a3978397a1847197418731a9b4a19487a391a3a8938193978391838173
private theorem box12134_9_gram131_checked : box12134_9_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram129_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram131_run (by decide +kernel)

def box12134_9_gram129 : Tree 12 := .split 17 0xb4a9a9b487a3b4a9a9b4a8b484b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9 3 9 (184461637789600) box12134_9_gram130 box12134_9_gram131
private theorem box12134_9_gram129_checked : box12134_9_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram128_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram129_run box12134_9_gram129_left_eq box12134_9_gram129_right_eq box12134_9_gram130_checked box12134_9_gram131_checked

private def box12134_9_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram128_right.bind (run row12134Orientation.signs 1 0x91a3))).map Grid.toRows)
private def box12134_9_gram132_run0 : Option (Grid 12) := box12134_9_gram132_run0Rows.map Grid.ofRows
private theorem box12134_9_gram132_run0_eq : (box12134_9_gram128_right.bind (run row12134Orientation.signs 1 0x91a3)) = box12134_9_gram132_run0 := by decide +kernel

private theorem box12134_9_gram132_run : box12134_9_gram128_right.bind (run row12134Orientation.signs 1 0x91a3) = box12134_9_gram132_run0 :=
  box12134_9_gram132_run0_eq

private def box12134_9_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram132_run0 0 0 3 9 (184461637789600) false).map Grid.toRows)
private def box12134_9_gram132_left : Option (Grid 12) := box12134_9_gram132_leftRows.map Grid.ofRows
private theorem box12134_9_gram132_left_eq : splitChild? row12134Orientation.signs box12134_9_gram132_run0 0 0 3 9 (184461637789600) false = box12134_9_gram132_left := by decide +kernel

private def box12134_9_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram132_run0 0 0 3 9 (184461637789600) true).map Grid.toRows)
private def box12134_9_gram132_right : Option (Grid 12) := box12134_9_gram132_rightRows.map Grid.ofRows
private theorem box12134_9_gram132_right_eq : splitChild? row12134Orientation.signs box12134_9_gram132_run0 0 0 3 9 (184461637789600) true = box12134_9_gram132_right := by decide +kernel

private def box12134_9_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram132_left.bind (run row12134Orientation.signs 13 0xa93090a490a3a0737081403143988471873187a3a89384938193))).map Grid.toRows)
private def box12134_9_gram133_run0 : Option (Grid 12) := box12134_9_gram133_run0Rows.map Grid.ofRows
private theorem box12134_9_gram133_run0_eq : (box12134_9_gram132_left.bind (run row12134Orientation.signs 13 0xa93090a490a3a0737081403143988471873187a3a89384938193)) = box12134_9_gram133_run0 := by decide +kernel

private theorem box12134_9_gram133_run : box12134_9_gram132_left.bind (run row12134Orientation.signs 13 0xa93090a490a3a0737081403143988471873187a3a89384938193) = box12134_9_gram133_run0 :=
  box12134_9_gram133_run0_eq

def box12134_9_gram133 : Tree 12 := .close 13 0xa93090a490a3a0737081403143988471873187a3a89384938193
private theorem box12134_9_gram133_checked : box12134_9_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram132_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram133_run (by decide +kernel)

private def box12134_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram132_right.bind (run row12134Orientation.signs 12 0x719881949174978384719741873187a391a3a89381939783))).map Grid.toRows)
private def box12134_9_gram134_run0 : Option (Grid 12) := box12134_9_gram134_run0Rows.map Grid.ofRows
private theorem box12134_9_gram134_run0_eq : (box12134_9_gram132_right.bind (run row12134Orientation.signs 12 0x719881949174978384719741873187a391a3a89381939783)) = box12134_9_gram134_run0 := by decide +kernel

private theorem box12134_9_gram134_run : box12134_9_gram132_right.bind (run row12134Orientation.signs 12 0x719881949174978384719741873187a391a3a89381939783) = box12134_9_gram134_run0 :=
  box12134_9_gram134_run0_eq

def box12134_9_gram134 : Tree 12 := .close 12 0x719881949174978384719741873187a391a3a89381939783
private theorem box12134_9_gram134_checked : box12134_9_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram132_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram134_run (by decide +kernel)

def box12134_9_gram132 : Tree 12 := .split 1 0x91a3 3 9 (184461637789600) box12134_9_gram133 box12134_9_gram134
private theorem box12134_9_gram132_checked : box12134_9_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram128_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram132_run box12134_9_gram132_left_eq box12134_9_gram132_right_eq box12134_9_gram133_checked box12134_9_gram134_checked

def box12134_9_gram128 : Tree 12 := .split 0 0x0 9 10 (69358615698395) box12134_9_gram129 box12134_9_gram132
private theorem box12134_9_gram128_checked : box12134_9_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram126_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram128_run box12134_9_gram128_left_eq box12134_9_gram128_right_eq box12134_9_gram129_checked box12134_9_gram132_checked

def box12134_9_gram126 : Tree 12 := .split 0 0x0 3 10 (-161441033371360) box12134_9_gram127 box12134_9_gram128
private theorem box12134_9_gram126_checked : box12134_9_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram112_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram126_run box12134_9_gram126_left_eq box12134_9_gram126_right_eq box12134_9_gram127_checked box12134_9_gram128_checked

def box12134_9_gram112 : Tree 12 := .split 1 0x97a4 3 9 (161441033371359) box12134_9_gram113 box12134_9_gram126
private theorem box12134_9_gram112_checked : box12134_9_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram111_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram112_run box12134_9_gram112_left_eq box12134_9_gram112_right_eq box12134_9_gram113_checked box12134_9_gram126_checked

private def box12134_9_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram111_right.bind (run row12134Orientation.signs 3 0x53a991a4a894))).map Grid.toRows)
private def box12134_9_gram135_run0 : Option (Grid 12) := box12134_9_gram135_run0Rows.map Grid.ofRows
private theorem box12134_9_gram135_run0_eq : (box12134_9_gram111_right.bind (run row12134Orientation.signs 3 0x53a991a4a894)) = box12134_9_gram135_run0 := by decide +kernel

private theorem box12134_9_gram135_run : box12134_9_gram111_right.bind (run row12134Orientation.signs 3 0x53a991a4a894) = box12134_9_gram135_run0 :=
  box12134_9_gram135_run0_eq

private def box12134_9_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram135_run0 0 0 3 9 (161441033371359) false).map Grid.toRows)
private def box12134_9_gram135_left : Option (Grid 12) := box12134_9_gram135_leftRows.map Grid.ofRows
private theorem box12134_9_gram135_left_eq : splitChild? row12134Orientation.signs box12134_9_gram135_run0 0 0 3 9 (161441033371359) false = box12134_9_gram135_left := by decide +kernel

private def box12134_9_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram135_run0 0 0 3 9 (161441033371359) true).map Grid.toRows)
private def box12134_9_gram135_right : Option (Grid 12) := box12134_9_gram135_rightRows.map Grid.ofRows
private theorem box12134_9_gram135_right_eq : splitChild? row12134Orientation.signs box12134_9_gram135_run0 0 0 3 9 (161441033371359) true = box12134_9_gram135_right := by decide +kernel

private def box12134_9_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram135_left.bind (run row12134Orientation.signs 2 0xa3948193))).map Grid.toRows)
private def box12134_9_gram136_run0 : Option (Grid 12) := box12134_9_gram136_run0Rows.map Grid.ofRows
private theorem box12134_9_gram136_run0_eq : (box12134_9_gram135_left.bind (run row12134Orientation.signs 2 0xa3948193)) = box12134_9_gram136_run0 := by decide +kernel

private theorem box12134_9_gram136_run : box12134_9_gram135_left.bind (run row12134Orientation.signs 2 0xa3948193) = box12134_9_gram136_run0 :=
  box12134_9_gram136_run0_eq

private def box12134_9_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram136_run0 0 0 9 10 (161441033371359) false).map Grid.toRows)
private def box12134_9_gram136_left : Option (Grid 12) := box12134_9_gram136_leftRows.map Grid.ofRows
private theorem box12134_9_gram136_left_eq : splitChild? row12134Orientation.signs box12134_9_gram136_run0 0 0 9 10 (161441033371359) false = box12134_9_gram136_left := by decide +kernel

private def box12134_9_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram136_run0 0 0 9 10 (161441033371359) true).map Grid.toRows)
private def box12134_9_gram136_right : Option (Grid 12) := box12134_9_gram136_rightRows.map Grid.ofRows
private theorem box12134_9_gram136_right_eq : splitChild? row12134Orientation.signs box12134_9_gram136_run0 0 0 9 10 (161441033371359) true = box12134_9_gram136_right := by decide +kernel

private def box12134_9_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram136_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_9_gram137_run0 : Option (Grid 12) := box12134_9_gram137_run0Rows.map Grid.ofRows
private theorem box12134_9_gram137_run0_eq : (box12134_9_gram136_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_9_gram137_run0 := by decide +kernel

private theorem box12134_9_gram137_run : box12134_9_gram136_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_9_gram137_run0 :=
  box12134_9_gram137_run0_eq

private def box12134_9_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram137_run0 0 0 3 10 (-157486846777144) false).map Grid.toRows)
private def box12134_9_gram137_left : Option (Grid 12) := box12134_9_gram137_leftRows.map Grid.ofRows
private theorem box12134_9_gram137_left_eq : splitChild? row12134Orientation.signs box12134_9_gram137_run0 0 0 3 10 (-157486846777144) false = box12134_9_gram137_left := by decide +kernel

private def box12134_9_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram137_run0 0 0 3 10 (-157486846777144) true).map Grid.toRows)
private def box12134_9_gram137_right : Option (Grid 12) := box12134_9_gram137_rightRows.map Grid.ofRows
private theorem box12134_9_gram137_right_eq : splitChild? row12134Orientation.signs box12134_9_gram137_run0 0 0 3 10 (-157486846777144) true = box12134_9_gram137_right := by decide +kernel

private def box12134_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram137_left.bind (run row12134Orientation.signs 9 0xb7a1b751b1a951a95198b194a19475a391a3))).map Grid.toRows)
private def box12134_9_gram138_run0 : Option (Grid 12) := box12134_9_gram138_run0Rows.map Grid.ofRows
private theorem box12134_9_gram138_run0_eq : (box12134_9_gram137_left.bind (run row12134Orientation.signs 9 0xb7a1b751b1a951a95198b194a19475a391a3)) = box12134_9_gram138_run0 := by decide +kernel

private theorem box12134_9_gram138_run : box12134_9_gram137_left.bind (run row12134Orientation.signs 9 0xb7a1b751b1a951a95198b194a19475a391a3) = box12134_9_gram138_run0 :=
  box12134_9_gram138_run0_eq

def box12134_9_gram138 : Tree 12 := .close 9 0xb7a1b751b1a951a95198b194a19475a391a3
private theorem box12134_9_gram138_checked : box12134_9_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram137_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram138_run (by decide +kernel)

private def box12134_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram137_right.bind (run row12134Orientation.signs 32 0x974197317194917497839183817387a1a871a890a19487a390a3a09391838173a073a8719031a19487a3918370838173a871a89087a3a0739031a890a19490a3a093918370838173a0737081903187a391a3))).map Grid.toRows)
private def box12134_9_gram139_run0 : Option (Grid 12) := box12134_9_gram139_run0Rows.map Grid.ofRows
private theorem box12134_9_gram139_run0_eq : (box12134_9_gram137_right.bind (run row12134Orientation.signs 32 0x974197317194917497839183817387a1a871a890a19487a390a3a09391838173a073a8719031a19487a3918370838173a871a89087a3a0739031a890a19490a3a093918370838173a0737081903187a391a3)) = box12134_9_gram139_run0 := by decide +kernel

private def box12134_9_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram139_run0.bind (run row12134Orientation.signs 9 0x974197317194917497839183817387a1a871))).map Grid.toRows)
private def box12134_9_gram139_run32 : Option (Grid 12) := box12134_9_gram139_run32Rows.map Grid.ofRows
private theorem box12134_9_gram139_run32_eq : (box12134_9_gram139_run0.bind (run row12134Orientation.signs 9 0x974197317194917497839183817387a1a871)) = box12134_9_gram139_run32 := by decide +kernel

private theorem box12134_9_gram139_run : box12134_9_gram137_right.bind (run row12134Orientation.signs 41 0x974197317194917497839183817387a1a871a890a19487a390a3a09391838173a073a8719031a19487a3918370838173a871a89087a3a0739031a890a19490a3a093918370838173a0737081903187a391a3) = box12134_9_gram139_run32 :=
  run_from_eq row12134Orientation.signs 32 9 0x974197317194917497839183817387a1a871a890a19487a390a3a09391838173a073a8719031a19487a3918370838173a871a89087a3a0739031a890a19490a3a093918370838173a0737081903187a391a3 box12134_9_gram139_run0_eq (box12134_9_gram139_run32_eq)

def box12134_9_gram139 : Tree 12 := .close 41 0x974197317194917497839183817387a1a871a890a19487a390a3a09391838173a073a8719031a19487a3918370838173a871a89087a3a0739031a890a19490a3a093918370838173a0737081903187a391a3
private theorem box12134_9_gram139_checked : box12134_9_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram137_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram139_run (by decide +kernel)

def box12134_9_gram137 : Tree 12 := .split 2 0x97bab4a9 3 10 (-157486846777144) box12134_9_gram138 box12134_9_gram139
private theorem box12134_9_gram137_checked : box12134_9_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram136_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram137_run box12134_9_gram137_left_eq box12134_9_gram137_right_eq box12134_9_gram138_checked box12134_9_gram139_checked

private def box12134_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram136_right.bind (run row12134Orientation.signs 2 0x513053a9))).map Grid.toRows)
private def box12134_9_gram140_run0 : Option (Grid 12) := box12134_9_gram140_run0Rows.map Grid.ofRows
private theorem box12134_9_gram140_run0_eq : (box12134_9_gram136_right.bind (run row12134Orientation.signs 2 0x513053a9)) = box12134_9_gram140_run0 := by decide +kernel

private theorem box12134_9_gram140_run : box12134_9_gram136_right.bind (run row12134Orientation.signs 2 0x513053a9) = box12134_9_gram140_run0 :=
  box12134_9_gram140_run0_eq

def box12134_9_gram140 : Tree 12 := .close 2 0x513053a9
private theorem box12134_9_gram140_checked : box12134_9_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram136_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram140_run (by decide +kernel)

def box12134_9_gram136 : Tree 12 := .split 2 0xa3948193 9 10 (161441033371359) box12134_9_gram137 box12134_9_gram140
private theorem box12134_9_gram136_checked : box12134_9_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram135_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram136_run box12134_9_gram136_left_eq box12134_9_gram136_right_eq box12134_9_gram137_checked box12134_9_gram140_checked

private def box12134_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram135_right.bind (run row12134Orientation.signs 22 0x87a1a871a85087a981a7a89797a5a19475a38193a093958387539741a9319731903153a95398a394a19491a3))).map Grid.toRows)
private def box12134_9_gram141_run0 : Option (Grid 12) := box12134_9_gram141_run0Rows.map Grid.ofRows
private theorem box12134_9_gram141_run0_eq : (box12134_9_gram135_right.bind (run row12134Orientation.signs 22 0x87a1a871a85087a981a7a89797a5a19475a38193a093958387539741a9319731903153a95398a394a19491a3)) = box12134_9_gram141_run0 := by decide +kernel

private theorem box12134_9_gram141_run : box12134_9_gram135_right.bind (run row12134Orientation.signs 22 0x87a1a871a85087a981a7a89797a5a19475a38193a093958387539741a9319731903153a95398a394a19491a3) = box12134_9_gram141_run0 :=
  box12134_9_gram141_run0_eq

def box12134_9_gram141 : Tree 12 := .close 22 0x87a1a871a85087a981a7a89797a5a19475a38193a093958387539741a9319731903153a95398a394a19491a3
private theorem box12134_9_gram141_checked : box12134_9_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram135_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram141_run (by decide +kernel)

def box12134_9_gram135 : Tree 12 := .split 3 0x53a991a4a894 3 9 (161441033371359) box12134_9_gram136 box12134_9_gram141
private theorem box12134_9_gram135_checked : box12134_9_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram111_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram135_run box12134_9_gram135_left_eq box12134_9_gram135_right_eq box12134_9_gram136_checked box12134_9_gram141_checked

def box12134_9_gram111 : Tree 12 := .split 2 0x43a7a173 9 10 (115399824534877) box12134_9_gram112 box12134_9_gram135
theorem box12134_9_gram111_checked : box12134_9_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram110_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram111_run box12134_9_gram111_left_eq box12134_9_gram111_right_eq box12134_9_gram112_checked box12134_9_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
