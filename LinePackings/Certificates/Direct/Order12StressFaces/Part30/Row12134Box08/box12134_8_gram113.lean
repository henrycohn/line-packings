module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.Bounds

/-! # Gram checks for row 12134 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram112_left.bind (run row12134Orientation.signs 1 0x43a7))).map Grid.toRows)
private def box12134_8_gram113_run0 : Option (Grid 12) := box12134_8_gram113_run0Rows.map Grid.ofRows
private theorem box12134_8_gram113_run0_eq : (box12134_8_gram112_left.bind (run row12134Orientation.signs 1 0x43a7)) = box12134_8_gram113_run0 := by decide +kernel

private theorem box12134_8_gram113_run : box12134_8_gram112_left.bind (run row12134Orientation.signs 1 0x43a7) = box12134_8_gram113_run0 :=
  box12134_8_gram113_run0_eq

private def box12134_8_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram113_run0 0 0 9 10 (114671920349500) false).map Grid.toRows)
private def box12134_8_gram113_left : Option (Grid 12) := box12134_8_gram113_leftRows.map Grid.ofRows
private theorem box12134_8_gram113_left_eq : splitChild? row12134Orientation.signs box12134_8_gram113_run0 0 0 9 10 (114671920349500) false = box12134_8_gram113_left := by decide +kernel

private def box12134_8_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram113_run0 0 0 9 10 (114671920349500) true).map Grid.toRows)
private def box12134_8_gram113_right : Option (Grid 12) := box12134_8_gram113_rightRows.map Grid.ofRows
private theorem box12134_8_gram113_right_eq : splitChild? row12134Orientation.signs box12134_8_gram113_run0 0 0 9 10 (114671920349500) true = box12134_8_gram113_right := by decide +kernel

private def box12134_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram113_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_8_gram114_run0 : Option (Grid 12) := box12134_8_gram114_run0Rows.map Grid.ofRows
private theorem box12134_8_gram114_run0_eq : (box12134_8_gram113_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_8_gram114_run0 := by decide +kernel

private theorem box12134_8_gram114_run : box12134_8_gram113_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_8_gram114_run0 :=
  box12134_8_gram114_run0_eq

private def box12134_8_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram114_run0 0 0 3 9 (160892363325204) false).map Grid.toRows)
private def box12134_8_gram114_left : Option (Grid 12) := box12134_8_gram114_leftRows.map Grid.ofRows
private theorem box12134_8_gram114_left_eq : splitChild? row12134Orientation.signs box12134_8_gram114_run0 0 0 3 9 (160892363325204) false = box12134_8_gram114_left := by decide +kernel

private def box12134_8_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram114_run0 0 0 3 9 (160892363325204) true).map Grid.toRows)
private def box12134_8_gram114_right : Option (Grid 12) := box12134_8_gram114_rightRows.map Grid.ofRows
private theorem box12134_8_gram114_right_eq : splitChild? row12134Orientation.signs box12134_8_gram114_run0 0 0 3 9 (160892363325204) true = box12134_8_gram114_right := by decide +kernel

private theorem box12134_8_gram115_run : box12134_8_gram114_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram114_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram114_left

private def box12134_8_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram114_left 0 0 3 10 (-160892363325204) false).map Grid.toRows)
private def box12134_8_gram115_left : Option (Grid 12) := box12134_8_gram115_leftRows.map Grid.ofRows
private theorem box12134_8_gram115_left_eq : splitChild? row12134Orientation.signs box12134_8_gram114_left 0 0 3 10 (-160892363325204) false = box12134_8_gram115_left := by decide +kernel

private def box12134_8_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram114_left 0 0 3 10 (-160892363325204) true).map Grid.toRows)
private def box12134_8_gram115_right : Option (Grid 12) := box12134_8_gram115_rightRows.map Grid.ofRows
private theorem box12134_8_gram115_right_eq : splitChild? row12134Orientation.signs box12134_8_gram114_left 0 0 3 10 (-160892363325204) true = box12134_8_gram115_right := by decide +kernel

private def box12134_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram115_left.bind (run row12134Orientation.signs 15 0x97417430431071949783918381734073874370848493403143a787a3a873))).map Grid.toRows)
private def box12134_8_gram116_run0 : Option (Grid 12) := box12134_8_gram116_run0Rows.map Grid.ofRows
private theorem box12134_8_gram116_run0_eq : (box12134_8_gram115_left.bind (run row12134Orientation.signs 15 0x97417430431071949783918381734073874370848493403143a787a3a873)) = box12134_8_gram116_run0 := by decide +kernel

private theorem box12134_8_gram116_run : box12134_8_gram115_left.bind (run row12134Orientation.signs 15 0x97417430431071949783918381734073874370848493403143a787a3a873) = box12134_8_gram116_run0 :=
  box12134_8_gram116_run0_eq

def box12134_8_gram116 : Tree 12 := .close 15 0x97417430431071949783918381734073874370848493403143a787a3a873
private theorem box12134_8_gram116_checked : box12134_8_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram115_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram116_run (by decide +kernel)

private theorem box12134_8_gram117_run : box12134_8_gram115_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram115_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram115_right

private def box12134_8_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram115_right 0 0 9 10 (68451477373796) false).map Grid.toRows)
private def box12134_8_gram117_left : Option (Grid 12) := box12134_8_gram117_leftRows.map Grid.ofRows
private theorem box12134_8_gram117_left_eq : splitChild? row12134Orientation.signs box12134_8_gram115_right 0 0 9 10 (68451477373796) false = box12134_8_gram117_left := by decide +kernel

private def box12134_8_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram115_right 0 0 9 10 (68451477373796) true).map Grid.toRows)
private def box12134_8_gram117_right : Option (Grid 12) := box12134_8_gram117_rightRows.map Grid.ofRows
private theorem box12134_8_gram117_right_eq : splitChild? row12134Orientation.signs box12134_8_gram115_right 0 0 9 10 (68451477373796) true = box12134_8_gram117_right := by decide +kernel

private def box12134_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram117_left.bind (run row12134Orientation.signs 14 0x87a343a9a9b4a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_8_gram118_run0 : Option (Grid 12) := box12134_8_gram118_run0Rows.map Grid.ofRows
private theorem box12134_8_gram118_run0_eq : (box12134_8_gram117_left.bind (run row12134Orientation.signs 14 0x87a343a9a9b4a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_8_gram118_run0 := by decide +kernel

private theorem box12134_8_gram118_run : box12134_8_gram117_left.bind (run row12134Orientation.signs 14 0x87a343a9a9b4a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_8_gram118_run0 :=
  box12134_8_gram118_run0_eq

private def box12134_8_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram118_run0 0 0 3 9 (137782141837352) false).map Grid.toRows)
private def box12134_8_gram118_left : Option (Grid 12) := box12134_8_gram118_leftRows.map Grid.ofRows
private theorem box12134_8_gram118_left_eq : splitChild? row12134Orientation.signs box12134_8_gram118_run0 0 0 3 9 (137782141837352) false = box12134_8_gram118_left := by decide +kernel

private def box12134_8_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram118_run0 0 0 3 9 (137782141837352) true).map Grid.toRows)
private def box12134_8_gram118_right : Option (Grid 12) := box12134_8_gram118_rightRows.map Grid.ofRows
private theorem box12134_8_gram118_right_eq : splitChild? row12134Orientation.signs box12134_8_gram118_run0 0 0 3 9 (137782141837352) true = box12134_8_gram118_right := by decide +kernel

private def box12134_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram118_left.bind (run row12134Orientation.signs 11 0x3194917497a39783874143a987a3a893849381938173))).map Grid.toRows)
private def box12134_8_gram119_run0 : Option (Grid 12) := box12134_8_gram119_run0Rows.map Grid.ofRows
private theorem box12134_8_gram119_run0_eq : (box12134_8_gram118_left.bind (run row12134Orientation.signs 11 0x3194917497a39783874143a987a3a893849381938173)) = box12134_8_gram119_run0 := by decide +kernel

private theorem box12134_8_gram119_run : box12134_8_gram118_left.bind (run row12134Orientation.signs 11 0x3194917497a39783874143a987a3a893849381938173) = box12134_8_gram119_run0 :=
  box12134_8_gram119_run0_eq

def box12134_8_gram119 : Tree 12 := .close 11 0x3194917497a39783874143a987a3a893849381938173
private theorem box12134_8_gram119_checked : box12134_8_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram118_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram119_run (by decide +kernel)

private def box12134_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram118_right.bind (run row12134Orientation.signs 11 0x91a7a194917497a397839143874143a9849381938173))).map Grid.toRows)
private def box12134_8_gram120_run0 : Option (Grid 12) := box12134_8_gram120_run0Rows.map Grid.ofRows
private theorem box12134_8_gram120_run0_eq : (box12134_8_gram118_right.bind (run row12134Orientation.signs 11 0x91a7a194917497a397839143874143a9849381938173)) = box12134_8_gram120_run0 := by decide +kernel

private theorem box12134_8_gram120_run : box12134_8_gram118_right.bind (run row12134Orientation.signs 11 0x91a7a194917497a397839143874143a9849381938173) = box12134_8_gram120_run0 :=
  box12134_8_gram120_run0_eq

def box12134_8_gram120 : Tree 12 := .close 11 0x91a7a194917497a397839143874143a9849381938173
private theorem box12134_8_gram120_checked : box12134_8_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram118_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram120_run (by decide +kernel)

def box12134_8_gram118 : Tree 12 := .split 14 0x87a343a9a9b4a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (137782141837352) box12134_8_gram119 box12134_8_gram120
private theorem box12134_8_gram118_checked : box12134_8_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram117_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram118_run box12134_8_gram118_left_eq box12134_8_gram118_right_eq box12134_8_gram119_checked box12134_8_gram120_checked

private def box12134_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram117_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_8_gram121_run0 : Option (Grid 12) := box12134_8_gram121_run0Rows.map Grid.ofRows
private theorem box12134_8_gram121_run0_eq : (box12134_8_gram117_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_8_gram121_run0 := by decide +kernel

private theorem box12134_8_gram121_run : box12134_8_gram117_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_8_gram121_run0 :=
  box12134_8_gram121_run0_eq

private def box12134_8_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram121_run0 0 0 3 9 (137782141837352) false).map Grid.toRows)
private def box12134_8_gram121_left : Option (Grid 12) := box12134_8_gram121_leftRows.map Grid.ofRows
private theorem box12134_8_gram121_left_eq : splitChild? row12134Orientation.signs box12134_8_gram121_run0 0 0 3 9 (137782141837352) false = box12134_8_gram121_left := by decide +kernel

private def box12134_8_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram121_run0 0 0 3 9 (137782141837352) true).map Grid.toRows)
private def box12134_8_gram121_right : Option (Grid 12) := box12134_8_gram121_rightRows.map Grid.ofRows
private theorem box12134_8_gram121_right_eq : splitChild? row12134Orientation.signs box12134_8_gram121_run0 0 0 3 9 (137782141837352) true = box12134_8_gram121_right := by decide +kernel

private def box12134_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram121_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_8_gram122_run0 : Option (Grid 12) := box12134_8_gram122_run0Rows.map Grid.ofRows
private theorem box12134_8_gram122_run0_eq : (box12134_8_gram121_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_8_gram122_run0 := by decide +kernel

private theorem box12134_8_gram122_run : box12134_8_gram121_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_8_gram122_run0 :=
  box12134_8_gram122_run0_eq

private def box12134_8_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram122_run0 0 0 3 10 (-137782141837352) false).map Grid.toRows)
private def box12134_8_gram122_left : Option (Grid 12) := box12134_8_gram122_leftRows.map Grid.ofRows
private theorem box12134_8_gram122_left_eq : splitChild? row12134Orientation.signs box12134_8_gram122_run0 0 0 3 10 (-137782141837352) false = box12134_8_gram122_left := by decide +kernel

private def box12134_8_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram122_run0 0 0 3 10 (-137782141837352) true).map Grid.toRows)
private def box12134_8_gram122_right : Option (Grid 12) := box12134_8_gram122_rightRows.map Grid.ofRows
private theorem box12134_8_gram122_right_eq : splitChild? row12134Orientation.signs box12134_8_gram122_run0 0 0 3 10 (-137782141837352) true = box12134_8_gram122_right := by decide +kernel

private def box12134_8_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram122_left.bind (run row12134Orientation.signs 11 0x874171948174849397839183817343a787a3a893a873))).map Grid.toRows)
private def box12134_8_gram123_run0 : Option (Grid 12) := box12134_8_gram123_run0Rows.map Grid.ofRows
private theorem box12134_8_gram123_run0_eq : (box12134_8_gram122_left.bind (run row12134Orientation.signs 11 0x874171948174849397839183817343a787a3a893a873)) = box12134_8_gram123_run0 := by decide +kernel

private theorem box12134_8_gram123_run : box12134_8_gram122_left.bind (run row12134Orientation.signs 11 0x874171948174849397839183817343a787a3a893a873) = box12134_8_gram123_run0 :=
  box12134_8_gram123_run0_eq

def box12134_8_gram123 : Tree 12 := .close 11 0x874171948174849397839183817343a787a3a893a873
private theorem box12134_8_gram123_checked : box12134_8_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram122_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram123_run (by decide +kernel)

private def box12134_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram122_right.bind (run row12134Orientation.signs 12 0x974197bab794719497a39783874184939183817387a3a893))).map Grid.toRows)
private def box12134_8_gram124_run0 : Option (Grid 12) := box12134_8_gram124_run0Rows.map Grid.ofRows
private theorem box12134_8_gram124_run0_eq : (box12134_8_gram122_right.bind (run row12134Orientation.signs 12 0x974197bab794719497a39783874184939183817387a3a893)) = box12134_8_gram124_run0 := by decide +kernel

private theorem box12134_8_gram124_run : box12134_8_gram122_right.bind (run row12134Orientation.signs 12 0x974197bab794719497a39783874184939183817387a3a893) = box12134_8_gram124_run0 :=
  box12134_8_gram124_run0_eq

def box12134_8_gram124 : Tree 12 := .close 12 0x974197bab794719497a39783874184939183817387a3a893
private theorem box12134_8_gram124_checked : box12134_8_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram122_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram124_run (by decide +kernel)

def box12134_8_gram122 : Tree 12 := .split 1 0x8193 3 10 (-137782141837352) box12134_8_gram123 box12134_8_gram124
private theorem box12134_8_gram122_checked : box12134_8_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram121_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram122_run box12134_8_gram122_left_eq box12134_8_gram122_right_eq box12134_8_gram123_checked box12134_8_gram124_checked

private def box12134_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram121_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_8_gram125_run0 : Option (Grid 12) := box12134_8_gram125_run0Rows.map Grid.ofRows
private theorem box12134_8_gram125_run0_eq : (box12134_8_gram121_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_8_gram125_run0 := by decide +kernel

private theorem box12134_8_gram125_run : box12134_8_gram121_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_8_gram125_run0 :=
  box12134_8_gram125_run0_eq

private def box12134_8_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram125_run0 0 0 3 10 (-137782141837352) false).map Grid.toRows)
private def box12134_8_gram125_left : Option (Grid 12) := box12134_8_gram125_leftRows.map Grid.ofRows
private theorem box12134_8_gram125_left_eq : splitChild? row12134Orientation.signs box12134_8_gram125_run0 0 0 3 10 (-137782141837352) false = box12134_8_gram125_left := by decide +kernel

private def box12134_8_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram125_run0 0 0 3 10 (-137782141837352) true).map Grid.toRows)
private def box12134_8_gram125_right : Option (Grid 12) := box12134_8_gram125_rightRows.map Grid.ofRows
private theorem box12134_8_gram125_right_eq : splitChild? row12134Orientation.signs box12134_8_gram125_run0 0 0 3 10 (-137782141837352) true = box12134_8_gram125_right := by decide +kernel

private def box12134_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram125_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893))).map Grid.toRows)
private def box12134_8_gram126_run0 : Option (Grid 12) := box12134_8_gram126_run0Rows.map Grid.ofRows
private theorem box12134_8_gram126_run0_eq : (box12134_8_gram125_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893)) = box12134_8_gram126_run0 := by decide +kernel

private theorem box12134_8_gram126_run : box12134_8_gram125_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893) = box12134_8_gram126_run0 :=
  box12134_8_gram126_run0_eq

def box12134_8_gram126 : Tree 12 := .close 7 0x817484938173847143a787a3a893
private theorem box12134_8_gram126_checked : box12134_8_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram125_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram126_run (by decide +kernel)

private def box12134_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram125_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_8_gram127_run0 : Option (Grid 12) := box12134_8_gram127_run0Rows.map Grid.ofRows
private theorem box12134_8_gram127_run0_eq : (box12134_8_gram125_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_8_gram127_run0 := by decide +kernel

private theorem box12134_8_gram127_run : box12134_8_gram125_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_8_gram127_run0 :=
  box12134_8_gram127_run0_eq

def box12134_8_gram127 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_8_gram127_checked : box12134_8_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram125_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram127_run (by decide +kernel)

def box12134_8_gram125 : Tree 12 := .split 1 0x8193 3 10 (-137782141837352) box12134_8_gram126 box12134_8_gram127
private theorem box12134_8_gram125_checked : box12134_8_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram121_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram125_run box12134_8_gram125_left_eq box12134_8_gram125_right_eq box12134_8_gram126_checked box12134_8_gram127_checked

def box12134_8_gram121 : Tree 12 := .split 1 0xb4a9 3 9 (137782141837352) box12134_8_gram122 box12134_8_gram125
private theorem box12134_8_gram121_checked : box12134_8_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram117_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram121_run box12134_8_gram121_left_eq box12134_8_gram121_right_eq box12134_8_gram122_checked box12134_8_gram125_checked

def box12134_8_gram117 : Tree 12 := .split 0 0x0 9 10 (68451477373796) box12134_8_gram118 box12134_8_gram121
private theorem box12134_8_gram117_checked : box12134_8_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram115_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram117_run box12134_8_gram117_left_eq box12134_8_gram117_right_eq box12134_8_gram118_checked box12134_8_gram121_checked

def box12134_8_gram115 : Tree 12 := .split 0 0x0 3 10 (-160892363325204) box12134_8_gram116 box12134_8_gram117
private theorem box12134_8_gram115_checked : box12134_8_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram114_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram115_run box12134_8_gram115_left_eq box12134_8_gram115_right_eq box12134_8_gram116_checked box12134_8_gram117_checked

private def box12134_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram114_right.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_8_gram128_run0 : Option (Grid 12) := box12134_8_gram128_run0Rows.map Grid.ofRows
private theorem box12134_8_gram128_run0_eq : (box12134_8_gram114_right.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_8_gram128_run0 := by decide +kernel

private theorem box12134_8_gram128_run : box12134_8_gram114_right.bind (run row12134Orientation.signs 2 0x81939183) = box12134_8_gram128_run0 :=
  box12134_8_gram128_run0_eq

private def box12134_8_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram128_run0 0 0 3 10 (-160892363325204) false).map Grid.toRows)
private def box12134_8_gram128_left : Option (Grid 12) := box12134_8_gram128_leftRows.map Grid.ofRows
private theorem box12134_8_gram128_left_eq : splitChild? row12134Orientation.signs box12134_8_gram128_run0 0 0 3 10 (-160892363325204) false = box12134_8_gram128_left := by decide +kernel

private def box12134_8_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram128_run0 0 0 3 10 (-160892363325204) true).map Grid.toRows)
private def box12134_8_gram128_right : Option (Grid 12) := box12134_8_gram128_rightRows.map Grid.ofRows
private theorem box12134_8_gram128_right_eq : splitChild? row12134Orientation.signs box12134_8_gram128_run0 0 0 3 10 (-160892363325204) true = box12134_8_gram128_right := by decide +kernel

private def box12134_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram128_left.bind (run row12134Orientation.signs 19 0x91749783918381738743974187418490819381739743904384319031403143a787a391a3a873))).map Grid.toRows)
private def box12134_8_gram129_run0 : Option (Grid 12) := box12134_8_gram129_run0Rows.map Grid.ofRows
private theorem box12134_8_gram129_run0_eq : (box12134_8_gram128_left.bind (run row12134Orientation.signs 19 0x91749783918381738743974187418490819381739743904384319031403143a787a391a3a873)) = box12134_8_gram129_run0 := by decide +kernel

private theorem box12134_8_gram129_run : box12134_8_gram128_left.bind (run row12134Orientation.signs 19 0x91749783918381738743974187418490819381739743904384319031403143a787a391a3a873) = box12134_8_gram129_run0 :=
  box12134_8_gram129_run0_eq

def box12134_8_gram129 : Tree 12 := .close 19 0x91749783918381738743974187418490819381739743904384319031403143a787a391a3a873
private theorem box12134_8_gram129_checked : box12134_8_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram128_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram129_run (by decide +kernel)

private theorem box12134_8_gram130_run : box12134_8_gram128_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram128_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram128_right

private def box12134_8_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram128_right 0 0 9 10 (68451477373796) false).map Grid.toRows)
private def box12134_8_gram130_left : Option (Grid 12) := box12134_8_gram130_leftRows.map Grid.ofRows
private theorem box12134_8_gram130_left_eq : splitChild? row12134Orientation.signs box12134_8_gram128_right 0 0 9 10 (68451477373796) false = box12134_8_gram130_left := by decide +kernel

private def box12134_8_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram128_right 0 0 9 10 (68451477373796) true).map Grid.toRows)
private def box12134_8_gram130_right : Option (Grid 12) := box12134_8_gram130_rightRows.map Grid.ofRows
private theorem box12134_8_gram130_right_eq : splitChild? row12134Orientation.signs box12134_8_gram128_right 0 0 9 10 (68451477373796) true = box12134_8_gram130_right := by decide +kernel

private def box12134_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram130_left.bind (run row12134Orientation.signs 18 0xa8b487a3b4a9a9b4a8b484b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_8_gram131_run0 : Option (Grid 12) := box12134_8_gram131_run0Rows.map Grid.ofRows
private theorem box12134_8_gram131_run0_eq : (box12134_8_gram130_left.bind (run row12134Orientation.signs 18 0xa8b487a3b4a9a9b4a8b484b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_8_gram131_run0 := by decide +kernel

private theorem box12134_8_gram131_run : box12134_8_gram130_left.bind (run row12134Orientation.signs 18 0xa8b487a3b4a9a9b4a8b484b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_8_gram131_run0 :=
  box12134_8_gram131_run0_eq

private def box12134_8_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram131_run0 0 0 3 9 (184002584813056) false).map Grid.toRows)
private def box12134_8_gram131_left : Option (Grid 12) := box12134_8_gram131_leftRows.map Grid.ofRows
private theorem box12134_8_gram131_left_eq : splitChild? row12134Orientation.signs box12134_8_gram131_run0 0 0 3 9 (184002584813056) false = box12134_8_gram131_left := by decide +kernel

private def box12134_8_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram131_run0 0 0 3 9 (184002584813056) true).map Grid.toRows)
private def box12134_8_gram131_right : Option (Grid 12) := box12134_8_gram131_rightRows.map Grid.ofRows
private theorem box12134_8_gram131_right_eq : splitChild? row12134Orientation.signs box12134_8_gram131_run0 0 0 3 9 (184002584813056) true = box12134_8_gram131_right := by decide +kernel

private def box12134_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram131_left.bind (run row12134Orientation.signs 12 0xa043403143988493a07370818471873143a987a381938173))).map Grid.toRows)
private def box12134_8_gram132_run0 : Option (Grid 12) := box12134_8_gram132_run0Rows.map Grid.ofRows
private theorem box12134_8_gram132_run0_eq : (box12134_8_gram131_left.bind (run row12134Orientation.signs 12 0xa043403143988493a07370818471873143a987a381938173)) = box12134_8_gram132_run0 := by decide +kernel

private theorem box12134_8_gram132_run : box12134_8_gram131_left.bind (run row12134Orientation.signs 12 0xa043403143988493a07370818471873143a987a381938173) = box12134_8_gram132_run0 :=
  box12134_8_gram132_run0_eq

def box12134_8_gram132 : Tree 12 := .close 12 0xa043403143988493a07370818471873143a987a381938173
private theorem box12134_8_gram132_checked : box12134_8_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram131_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram132_run (by decide +kernel)

private def box12134_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram131_right.bind (run row12134Orientation.signs 11 0x91a7a197a194917491a3978397418731819397839183))).map Grid.toRows)
private def box12134_8_gram133_run0 : Option (Grid 12) := box12134_8_gram133_run0Rows.map Grid.ofRows
private theorem box12134_8_gram133_run0_eq : (box12134_8_gram131_right.bind (run row12134Orientation.signs 11 0x91a7a197a194917491a3978397418731819397839183)) = box12134_8_gram133_run0 := by decide +kernel

private theorem box12134_8_gram133_run : box12134_8_gram131_right.bind (run row12134Orientation.signs 11 0x91a7a197a194917491a3978397418731819397839183) = box12134_8_gram133_run0 :=
  box12134_8_gram133_run0_eq

def box12134_8_gram133 : Tree 12 := .close 11 0x91a7a197a194917491a3978397418731819397839183
private theorem box12134_8_gram133_checked : box12134_8_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram131_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram133_run (by decide +kernel)

def box12134_8_gram131 : Tree 12 := .split 18 0xa8b487a3b4a9a9b4a8b484b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9 3 9 (184002584813056) box12134_8_gram132 box12134_8_gram133
private theorem box12134_8_gram131_checked : box12134_8_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram130_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram131_run box12134_8_gram131_left_eq box12134_8_gram131_right_eq box12134_8_gram132_checked box12134_8_gram133_checked

private def box12134_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram130_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_8_gram134_run0 : Option (Grid 12) := box12134_8_gram134_run0Rows.map Grid.ofRows
private theorem box12134_8_gram134_run0_eq : (box12134_8_gram130_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_8_gram134_run0 := by decide +kernel

private theorem box12134_8_gram134_run : box12134_8_gram130_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_8_gram134_run0 :=
  box12134_8_gram134_run0_eq

private def box12134_8_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram134_run0 0 0 3 9 (184002584813056) false).map Grid.toRows)
private def box12134_8_gram134_left : Option (Grid 12) := box12134_8_gram134_leftRows.map Grid.ofRows
private theorem box12134_8_gram134_left_eq : splitChild? row12134Orientation.signs box12134_8_gram134_run0 0 0 3 9 (184002584813056) false = box12134_8_gram134_left := by decide +kernel

private def box12134_8_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram134_run0 0 0 3 9 (184002584813056) true).map Grid.toRows)
private def box12134_8_gram134_right : Option (Grid 12) := box12134_8_gram134_rightRows.map Grid.ofRows
private theorem box12134_8_gram134_right_eq : splitChild? row12134Orientation.signs box12134_8_gram134_run0 0 0 3 9 (184002584813056) true = box12134_8_gram134_right := by decide +kernel

private def box12134_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram134_left.bind (run row12134Orientation.signs 11 0xa93090a490a3a073708140314398847187a3a8938193))).map Grid.toRows)
private def box12134_8_gram135_run0 : Option (Grid 12) := box12134_8_gram135_run0Rows.map Grid.ofRows
private theorem box12134_8_gram135_run0_eq : (box12134_8_gram134_left.bind (run row12134Orientation.signs 11 0xa93090a490a3a073708140314398847187a3a8938193)) = box12134_8_gram135_run0 := by decide +kernel

private theorem box12134_8_gram135_run : box12134_8_gram134_left.bind (run row12134Orientation.signs 11 0xa93090a490a3a073708140314398847187a3a8938193) = box12134_8_gram135_run0 :=
  box12134_8_gram135_run0_eq

def box12134_8_gram135 : Tree 12 := .close 11 0xa93090a490a3a073708140314398847187a3a8938193
private theorem box12134_8_gram135_checked : box12134_8_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram134_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram135_run (by decide +kernel)

private def box12134_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram134_right.bind (run row12134Orientation.signs 15 0x43104398409890a490a38493a073708184714031439887a3a89381939183))).map Grid.toRows)
private def box12134_8_gram136_run0 : Option (Grid 12) := box12134_8_gram136_run0Rows.map Grid.ofRows
private theorem box12134_8_gram136_run0_eq : (box12134_8_gram134_right.bind (run row12134Orientation.signs 15 0x43104398409890a490a38493a073708184714031439887a3a89381939183)) = box12134_8_gram136_run0 := by decide +kernel

private theorem box12134_8_gram136_run : box12134_8_gram134_right.bind (run row12134Orientation.signs 15 0x43104398409890a490a38493a073708184714031439887a3a89381939183) = box12134_8_gram136_run0 :=
  box12134_8_gram136_run0_eq

def box12134_8_gram136 : Tree 12 := .close 15 0x43104398409890a490a38493a073708184714031439887a3a89381939183
private theorem box12134_8_gram136_checked : box12134_8_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram134_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram136_run (by decide +kernel)

def box12134_8_gram134 : Tree 12 := .split 2 0x84b9b4a9 3 9 (184002584813056) box12134_8_gram135 box12134_8_gram136
private theorem box12134_8_gram134_checked : box12134_8_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram130_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram134_run box12134_8_gram134_left_eq box12134_8_gram134_right_eq box12134_8_gram135_checked box12134_8_gram136_checked

def box12134_8_gram130 : Tree 12 := .split 0 0x0 9 10 (68451477373796) box12134_8_gram131 box12134_8_gram134
private theorem box12134_8_gram130_checked : box12134_8_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram128_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram130_run box12134_8_gram130_left_eq box12134_8_gram130_right_eq box12134_8_gram131_checked box12134_8_gram134_checked

def box12134_8_gram128 : Tree 12 := .split 2 0x81939183 3 10 (-160892363325204) box12134_8_gram129 box12134_8_gram130
private theorem box12134_8_gram128_checked : box12134_8_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram114_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram128_run box12134_8_gram128_left_eq box12134_8_gram128_right_eq box12134_8_gram129_checked box12134_8_gram130_checked

def box12134_8_gram114 : Tree 12 := .split 1 0x97a4 3 9 (160892363325204) box12134_8_gram115 box12134_8_gram128
private theorem box12134_8_gram114_checked : box12134_8_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram113_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram114_run box12134_8_gram114_left_eq box12134_8_gram114_right_eq box12134_8_gram115_checked box12134_8_gram128_checked

private def box12134_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram113_right.bind (run row12134Orientation.signs 4 0x95ba53a991a4a894))).map Grid.toRows)
private def box12134_8_gram137_run0 : Option (Grid 12) := box12134_8_gram137_run0Rows.map Grid.ofRows
private theorem box12134_8_gram137_run0_eq : (box12134_8_gram113_right.bind (run row12134Orientation.signs 4 0x95ba53a991a4a894)) = box12134_8_gram137_run0 := by decide +kernel

private theorem box12134_8_gram137_run : box12134_8_gram113_right.bind (run row12134Orientation.signs 4 0x95ba53a991a4a894) = box12134_8_gram137_run0 :=
  box12134_8_gram137_run0_eq

private def box12134_8_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram137_run0 0 0 3 9 (160892363325204) false).map Grid.toRows)
private def box12134_8_gram137_left : Option (Grid 12) := box12134_8_gram137_leftRows.map Grid.ofRows
private theorem box12134_8_gram137_left_eq : splitChild? row12134Orientation.signs box12134_8_gram137_run0 0 0 3 9 (160892363325204) false = box12134_8_gram137_left := by decide +kernel

private def box12134_8_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram137_run0 0 0 3 9 (160892363325204) true).map Grid.toRows)
private def box12134_8_gram137_right : Option (Grid 12) := box12134_8_gram137_rightRows.map Grid.ofRows
private theorem box12134_8_gram137_right_eq : splitChild? row12134Orientation.signs box12134_8_gram137_run0 0 0 3 9 (160892363325204) true = box12134_8_gram137_right := by decide +kernel

private def box12134_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram137_left.bind (run row12134Orientation.signs 2 0xa3948193))).map Grid.toRows)
private def box12134_8_gram138_run0 : Option (Grid 12) := box12134_8_gram138_run0Rows.map Grid.ofRows
private theorem box12134_8_gram138_run0_eq : (box12134_8_gram137_left.bind (run row12134Orientation.signs 2 0xa3948193)) = box12134_8_gram138_run0 := by decide +kernel

private theorem box12134_8_gram138_run : box12134_8_gram137_left.bind (run row12134Orientation.signs 2 0xa3948193) = box12134_8_gram138_run0 :=
  box12134_8_gram138_run0_eq

private def box12134_8_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram138_run0 0 0 9 10 (160892363325204) false).map Grid.toRows)
private def box12134_8_gram138_left : Option (Grid 12) := box12134_8_gram138_leftRows.map Grid.ofRows
private theorem box12134_8_gram138_left_eq : splitChild? row12134Orientation.signs box12134_8_gram138_run0 0 0 9 10 (160892363325204) false = box12134_8_gram138_left := by decide +kernel

private def box12134_8_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram138_run0 0 0 9 10 (160892363325204) true).map Grid.toRows)
private def box12134_8_gram138_right : Option (Grid 12) := box12134_8_gram138_rightRows.map Grid.ofRows
private theorem box12134_8_gram138_right_eq : splitChild? row12134Orientation.signs box12134_8_gram138_run0 0 0 9 10 (160892363325204) true = box12134_8_gram138_right := by decide +kernel

private def box12134_8_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram138_left.bind (run row12134Orientation.signs 1 0x97ba))).map Grid.toRows)
private def box12134_8_gram139_run0 : Option (Grid 12) := box12134_8_gram139_run0Rows.map Grid.ofRows
private theorem box12134_8_gram139_run0_eq : (box12134_8_gram138_left.bind (run row12134Orientation.signs 1 0x97ba)) = box12134_8_gram139_run0 := by decide +kernel

private theorem box12134_8_gram139_run : box12134_8_gram138_left.bind (run row12134Orientation.signs 1 0x97ba) = box12134_8_gram139_run0 :=
  box12134_8_gram139_run0_eq

private def box12134_8_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram139_run0 0 0 3 10 (-157884273441347) false).map Grid.toRows)
private def box12134_8_gram139_left : Option (Grid 12) := box12134_8_gram139_leftRows.map Grid.ofRows
private theorem box12134_8_gram139_left_eq : splitChild? row12134Orientation.signs box12134_8_gram139_run0 0 0 3 10 (-157884273441347) false = box12134_8_gram139_left := by decide +kernel

private def box12134_8_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram139_run0 0 0 3 10 (-157884273441347) true).map Grid.toRows)
private def box12134_8_gram139_right : Option (Grid 12) := box12134_8_gram139_rightRows.map Grid.ofRows
private theorem box12134_8_gram139_right_eq : splitChild? row12134Orientation.signs box12134_8_gram139_run0 0 0 3 10 (-157884273441347) true = box12134_8_gram139_right := by decide +kernel

private def box12134_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram139_left.bind (run row12134Orientation.signs 10 0x75b1b7a175a1b1a951a95198b1a4a19475a391a3))).map Grid.toRows)
private def box12134_8_gram140_run0 : Option (Grid 12) := box12134_8_gram140_run0Rows.map Grid.ofRows
private theorem box12134_8_gram140_run0_eq : (box12134_8_gram139_left.bind (run row12134Orientation.signs 10 0x75b1b7a175a1b1a951a95198b1a4a19475a391a3)) = box12134_8_gram140_run0 := by decide +kernel

private theorem box12134_8_gram140_run : box12134_8_gram139_left.bind (run row12134Orientation.signs 10 0x75b1b7a175a1b1a951a95198b1a4a19475a391a3) = box12134_8_gram140_run0 :=
  box12134_8_gram140_run0_eq

def box12134_8_gram140 : Tree 12 := .close 10 0x75b1b7a175a1b1a951a95198b1a4a19475a391a3
private theorem box12134_8_gram140_checked : box12134_8_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram139_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram140_run (by decide +kernel)

private def box12134_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram139_right.bind (run row12134Orientation.signs 32 0x974197317194917497839183817387a1a871a890a19487a3a09391838173a073a8719031a19487a3918370838173a871a89087a390a3a0739031a890a19490a3a093918370838173a0737081903187a391a3))).map Grid.toRows)
private def box12134_8_gram141_run0 : Option (Grid 12) := box12134_8_gram141_run0Rows.map Grid.ofRows
private theorem box12134_8_gram141_run0_eq : (box12134_8_gram139_right.bind (run row12134Orientation.signs 32 0x974197317194917497839183817387a1a871a890a19487a3a09391838173a073a8719031a19487a3918370838173a871a89087a390a3a0739031a890a19490a3a093918370838173a0737081903187a391a3)) = box12134_8_gram141_run0 := by decide +kernel

private def box12134_8_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram141_run0.bind (run row12134Orientation.signs 9 0x974197317194917497839183817387a1a871))).map Grid.toRows)
private def box12134_8_gram141_run32 : Option (Grid 12) := box12134_8_gram141_run32Rows.map Grid.ofRows
private theorem box12134_8_gram141_run32_eq : (box12134_8_gram141_run0.bind (run row12134Orientation.signs 9 0x974197317194917497839183817387a1a871)) = box12134_8_gram141_run32 := by decide +kernel

private theorem box12134_8_gram141_run : box12134_8_gram139_right.bind (run row12134Orientation.signs 41 0x974197317194917497839183817387a1a871a890a19487a3a09391838173a073a8719031a19487a3918370838173a871a89087a390a3a0739031a890a19490a3a093918370838173a0737081903187a391a3) = box12134_8_gram141_run32 :=
  run_from_eq row12134Orientation.signs 32 9 0x974197317194917497839183817387a1a871a890a19487a3a09391838173a073a8719031a19487a3918370838173a871a89087a390a3a0739031a890a19490a3a093918370838173a0737081903187a391a3 box12134_8_gram141_run0_eq (box12134_8_gram141_run32_eq)

def box12134_8_gram141 : Tree 12 := .close 41 0x974197317194917497839183817387a1a871a890a19487a3a09391838173a073a8719031a19487a3918370838173a871a89087a390a3a0739031a890a19490a3a093918370838173a0737081903187a391a3
private theorem box12134_8_gram141_checked : box12134_8_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram139_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram141_run (by decide +kernel)

def box12134_8_gram139 : Tree 12 := .split 1 0x97ba 3 10 (-157884273441347) box12134_8_gram140 box12134_8_gram141
private theorem box12134_8_gram139_checked : box12134_8_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram138_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram139_run box12134_8_gram139_left_eq box12134_8_gram139_right_eq box12134_8_gram140_checked box12134_8_gram141_checked

private def box12134_8_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram138_right.bind (run row12134Orientation.signs 2 0x513053a9))).map Grid.toRows)
private def box12134_8_gram142_run0 : Option (Grid 12) := box12134_8_gram142_run0Rows.map Grid.ofRows
private theorem box12134_8_gram142_run0_eq : (box12134_8_gram138_right.bind (run row12134Orientation.signs 2 0x513053a9)) = box12134_8_gram142_run0 := by decide +kernel

private theorem box12134_8_gram142_run : box12134_8_gram138_right.bind (run row12134Orientation.signs 2 0x513053a9) = box12134_8_gram142_run0 :=
  box12134_8_gram142_run0_eq

def box12134_8_gram142 : Tree 12 := .close 2 0x513053a9
private theorem box12134_8_gram142_checked : box12134_8_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram138_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram142_run (by decide +kernel)

def box12134_8_gram138 : Tree 12 := .split 2 0xa3948193 9 10 (160892363325204) box12134_8_gram139 box12134_8_gram142
private theorem box12134_8_gram138_checked : box12134_8_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram137_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram138_run box12134_8_gram138_left_eq box12134_8_gram138_right_eq box12134_8_gram139_checked box12134_8_gram142_checked

private def box12134_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram137_right.bind (run row12134Orientation.signs 21 0xa573756375a175a9539863a7a69797a5a395a194958351839741a931973153a95398a19491a381939183))).map Grid.toRows)
private def box12134_8_gram143_run0 : Option (Grid 12) := box12134_8_gram143_run0Rows.map Grid.ofRows
private theorem box12134_8_gram143_run0_eq : (box12134_8_gram137_right.bind (run row12134Orientation.signs 21 0xa573756375a175a9539863a7a69797a5a395a194958351839741a931973153a95398a19491a381939183)) = box12134_8_gram143_run0 := by decide +kernel

private theorem box12134_8_gram143_run : box12134_8_gram137_right.bind (run row12134Orientation.signs 21 0xa573756375a175a9539863a7a69797a5a395a194958351839741a931973153a95398a19491a381939183) = box12134_8_gram143_run0 :=
  box12134_8_gram143_run0_eq

def box12134_8_gram143 : Tree 12 := .close 21 0xa573756375a175a9539863a7a69797a5a395a194958351839741a931973153a95398a19491a381939183
private theorem box12134_8_gram143_checked : box12134_8_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram137_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram143_run (by decide +kernel)

def box12134_8_gram137 : Tree 12 := .split 4 0x95ba53a991a4a894 3 9 (160892363325204) box12134_8_gram138 box12134_8_gram143
private theorem box12134_8_gram137_checked : box12134_8_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram113_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram137_run box12134_8_gram137_left_eq box12134_8_gram137_right_eq box12134_8_gram138_checked box12134_8_gram143_checked

def box12134_8_gram113 : Tree 12 := .split 1 0x43a7 9 10 (114671920349500) box12134_8_gram114 box12134_8_gram137
theorem box12134_8_gram113_checked : box12134_8_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram112_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram113_run box12134_8_gram113_left_eq box12134_8_gram113_right_eq box12134_8_gram114_checked box12134_8_gram137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
