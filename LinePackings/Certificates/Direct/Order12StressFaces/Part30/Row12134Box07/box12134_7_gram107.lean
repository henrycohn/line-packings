module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.Bounds

/-! # Gram checks for row 12134 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram106_left.bind (run row12134Orientation.signs 1 0x43a7))).map Grid.toRows)
private def box12134_7_gram107_run0 : Option (Grid 12) := box12134_7_gram107_run0Rows.map Grid.ofRows
private theorem box12134_7_gram107_run0_eq : (box12134_7_gram106_left.bind (run row12134Orientation.signs 1 0x43a7)) = box12134_7_gram107_run0 := by decide +kernel

private theorem box12134_7_gram107_run : box12134_7_gram106_left.bind (run row12134Orientation.signs 1 0x43a7) = box12134_7_gram107_run0 :=
  box12134_7_gram107_run0_eq

private def box12134_7_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram107_run0 0 0 9 10 (113944985933378) false).map Grid.toRows)
private def box12134_7_gram107_left : Option (Grid 12) := box12134_7_gram107_leftRows.map Grid.ofRows
private theorem box12134_7_gram107_left_eq : splitChild? row12134Orientation.signs box12134_7_gram107_run0 0 0 9 10 (113944985933378) false = box12134_7_gram107_left := by decide +kernel

private def box12134_7_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram107_run0 0 0 9 10 (113944985933378) true).map Grid.toRows)
private def box12134_7_gram107_right : Option (Grid 12) := box12134_7_gram107_rightRows.map Grid.ofRows
private theorem box12134_7_gram107_right_eq : splitChild? row12134Orientation.signs box12134_7_gram107_run0 0 0 9 10 (113944985933378) true = box12134_7_gram107_right := by decide +kernel

private def box12134_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram107_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_7_gram108_run0 : Option (Grid 12) := box12134_7_gram108_run0Rows.map Grid.ofRows
private theorem box12134_7_gram108_run0_eq : (box12134_7_gram107_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_7_gram108_run0 := by decide +kernel

private theorem box12134_7_gram108_run : box12134_7_gram107_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_7_gram108_run0 :=
  box12134_7_gram108_run0_eq

private def box12134_7_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram108_run0 0 0 3 9 (160344178163677) false).map Grid.toRows)
private def box12134_7_gram108_left : Option (Grid 12) := box12134_7_gram108_leftRows.map Grid.ofRows
private theorem box12134_7_gram108_left_eq : splitChild? row12134Orientation.signs box12134_7_gram108_run0 0 0 3 9 (160344178163677) false = box12134_7_gram108_left := by decide +kernel

private def box12134_7_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram108_run0 0 0 3 9 (160344178163677) true).map Grid.toRows)
private def box12134_7_gram108_right : Option (Grid 12) := box12134_7_gram108_rightRows.map Grid.ofRows
private theorem box12134_7_gram108_right_eq : splitChild? row12134Orientation.signs box12134_7_gram108_run0 0 0 3 9 (160344178163677) true = box12134_7_gram108_right := by decide +kernel

private theorem box12134_7_gram109_run : box12134_7_gram108_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram108_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram108_left

private def box12134_7_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram108_left 0 0 3 10 (-160344178163677) false).map Grid.toRows)
private def box12134_7_gram109_left : Option (Grid 12) := box12134_7_gram109_leftRows.map Grid.ofRows
private theorem box12134_7_gram109_left_eq : splitChild? row12134Orientation.signs box12134_7_gram108_left 0 0 3 10 (-160344178163677) false = box12134_7_gram109_left := by decide +kernel

private def box12134_7_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram108_left 0 0 3 10 (-160344178163677) true).map Grid.toRows)
private def box12134_7_gram109_right : Option (Grid 12) := box12134_7_gram109_rightRows.map Grid.ofRows
private theorem box12134_7_gram109_right_eq : splitChild? row12134Orientation.signs box12134_7_gram108_left 0 0 3 10 (-160344178163677) true = box12134_7_gram109_right := by decide +kernel

private def box12134_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram109_left.bind (run row12134Orientation.signs 14 0x9741743071949783918381734073874370848493403143a787a3a873))).map Grid.toRows)
private def box12134_7_gram110_run0 : Option (Grid 12) := box12134_7_gram110_run0Rows.map Grid.ofRows
private theorem box12134_7_gram110_run0_eq : (box12134_7_gram109_left.bind (run row12134Orientation.signs 14 0x9741743071949783918381734073874370848493403143a787a3a873)) = box12134_7_gram110_run0 := by decide +kernel

private theorem box12134_7_gram110_run : box12134_7_gram109_left.bind (run row12134Orientation.signs 14 0x9741743071949783918381734073874370848493403143a787a3a873) = box12134_7_gram110_run0 :=
  box12134_7_gram110_run0_eq

def box12134_7_gram110 : Tree 12 := .close 14 0x9741743071949783918381734073874370848493403143a787a3a873
private theorem box12134_7_gram110_checked : box12134_7_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram109_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram110_run (by decide +kernel)

private theorem box12134_7_gram111_run : box12134_7_gram109_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram109_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram109_right

private def box12134_7_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram109_right 0 0 9 10 (67545793703079) false).map Grid.toRows)
private def box12134_7_gram111_left : Option (Grid 12) := box12134_7_gram111_leftRows.map Grid.ofRows
private theorem box12134_7_gram111_left_eq : splitChild? row12134Orientation.signs box12134_7_gram109_right 0 0 9 10 (67545793703079) false = box12134_7_gram111_left := by decide +kernel

private def box12134_7_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram109_right 0 0 9 10 (67545793703079) true).map Grid.toRows)
private def box12134_7_gram111_right : Option (Grid 12) := box12134_7_gram111_rightRows.map Grid.ofRows
private theorem box12134_7_gram111_right_eq : splitChild? row12134Orientation.signs box12134_7_gram109_right 0 0 9 10 (67545793703079) true = box12134_7_gram111_right := by decide +kernel

private def box12134_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram111_left.bind (run row12134Orientation.signs 13 0x87a3a9b4a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_7_gram112_run0 : Option (Grid 12) := box12134_7_gram112_run0Rows.map Grid.ofRows
private theorem box12134_7_gram112_run0_eq : (box12134_7_gram111_left.bind (run row12134Orientation.signs 13 0x87a3a9b4a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_7_gram112_run0 := by decide +kernel

private theorem box12134_7_gram112_run : box12134_7_gram111_left.bind (run row12134Orientation.signs 13 0x87a3a9b4a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_7_gram112_run0 :=
  box12134_7_gram112_run0_eq

private def box12134_7_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram112_run0 0 0 3 9 (137144582048527) false).map Grid.toRows)
private def box12134_7_gram112_left : Option (Grid 12) := box12134_7_gram112_leftRows.map Grid.ofRows
private theorem box12134_7_gram112_left_eq : splitChild? row12134Orientation.signs box12134_7_gram112_run0 0 0 3 9 (137144582048527) false = box12134_7_gram112_left := by decide +kernel

private def box12134_7_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram112_run0 0 0 3 9 (137144582048527) true).map Grid.toRows)
private def box12134_7_gram112_right : Option (Grid 12) := box12134_7_gram112_rightRows.map Grid.ofRows
private theorem box12134_7_gram112_right_eq : splitChild? row12134Orientation.signs box12134_7_gram112_run0 0 0 3 9 (137144582048527) true = box12134_7_gram112_right := by decide +kernel

private def box12134_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram112_left.bind (run row12134Orientation.signs 11 0x3194917497a39783874143a987a3a893849381938173))).map Grid.toRows)
private def box12134_7_gram113_run0 : Option (Grid 12) := box12134_7_gram113_run0Rows.map Grid.ofRows
private theorem box12134_7_gram113_run0_eq : (box12134_7_gram112_left.bind (run row12134Orientation.signs 11 0x3194917497a39783874143a987a3a893849381938173)) = box12134_7_gram113_run0 := by decide +kernel

private theorem box12134_7_gram113_run : box12134_7_gram112_left.bind (run row12134Orientation.signs 11 0x3194917497a39783874143a987a3a893849381938173) = box12134_7_gram113_run0 :=
  box12134_7_gram113_run0_eq

def box12134_7_gram113 : Tree 12 := .close 11 0x3194917497a39783874143a987a3a893849381938173
private theorem box12134_7_gram113_checked : box12134_7_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram112_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram113_run (by decide +kernel)

private def box12134_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram112_right.bind (run row12134Orientation.signs 12 0x91a7a197a194917497a397839143874143a9849381938173))).map Grid.toRows)
private def box12134_7_gram114_run0 : Option (Grid 12) := box12134_7_gram114_run0Rows.map Grid.ofRows
private theorem box12134_7_gram114_run0_eq : (box12134_7_gram112_right.bind (run row12134Orientation.signs 12 0x91a7a197a194917497a397839143874143a9849381938173)) = box12134_7_gram114_run0 := by decide +kernel

private theorem box12134_7_gram114_run : box12134_7_gram112_right.bind (run row12134Orientation.signs 12 0x91a7a197a194917497a397839143874143a9849381938173) = box12134_7_gram114_run0 :=
  box12134_7_gram114_run0_eq

def box12134_7_gram114 : Tree 12 := .close 12 0x91a7a197a194917497a397839143874143a9849381938173
private theorem box12134_7_gram114_checked : box12134_7_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram112_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram114_run (by decide +kernel)

def box12134_7_gram112 : Tree 12 := .split 13 0x87a3a9b4a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (137144582048527) box12134_7_gram113 box12134_7_gram114
private theorem box12134_7_gram112_checked : box12134_7_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram111_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram112_run box12134_7_gram112_left_eq box12134_7_gram112_right_eq box12134_7_gram113_checked box12134_7_gram114_checked

private def box12134_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram111_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_7_gram115_run0 : Option (Grid 12) := box12134_7_gram115_run0Rows.map Grid.ofRows
private theorem box12134_7_gram115_run0_eq : (box12134_7_gram111_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_7_gram115_run0 := by decide +kernel

private theorem box12134_7_gram115_run : box12134_7_gram111_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_7_gram115_run0 :=
  box12134_7_gram115_run0_eq

private def box12134_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram115_run0 0 0 3 9 (137144582048527) false).map Grid.toRows)
private def box12134_7_gram115_left : Option (Grid 12) := box12134_7_gram115_leftRows.map Grid.ofRows
private theorem box12134_7_gram115_left_eq : splitChild? row12134Orientation.signs box12134_7_gram115_run0 0 0 3 9 (137144582048527) false = box12134_7_gram115_left := by decide +kernel

private def box12134_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram115_run0 0 0 3 9 (137144582048527) true).map Grid.toRows)
private def box12134_7_gram115_right : Option (Grid 12) := box12134_7_gram115_rightRows.map Grid.ofRows
private theorem box12134_7_gram115_right_eq : splitChild? row12134Orientation.signs box12134_7_gram115_run0 0 0 3 9 (137144582048527) true = box12134_7_gram115_right := by decide +kernel

private def box12134_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram115_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_7_gram116_run0 : Option (Grid 12) := box12134_7_gram116_run0Rows.map Grid.ofRows
private theorem box12134_7_gram116_run0_eq : (box12134_7_gram115_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_7_gram116_run0 := by decide +kernel

private theorem box12134_7_gram116_run : box12134_7_gram115_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_7_gram116_run0 :=
  box12134_7_gram116_run0_eq

private def box12134_7_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram116_run0 0 0 3 10 (-137144582048528) false).map Grid.toRows)
private def box12134_7_gram116_left : Option (Grid 12) := box12134_7_gram116_leftRows.map Grid.ofRows
private theorem box12134_7_gram116_left_eq : splitChild? row12134Orientation.signs box12134_7_gram116_run0 0 0 3 10 (-137144582048528) false = box12134_7_gram116_left := by decide +kernel

private def box12134_7_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram116_run0 0 0 3 10 (-137144582048528) true).map Grid.toRows)
private def box12134_7_gram116_right : Option (Grid 12) := box12134_7_gram116_rightRows.map Grid.ofRows
private theorem box12134_7_gram116_right_eq : splitChild? row12134Orientation.signs box12134_7_gram116_run0 0 0 3 10 (-137144582048528) true = box12134_7_gram116_right := by decide +kernel

private def box12134_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram116_left.bind (run row12134Orientation.signs 10 0x874171948174849397839183817343a787a3a893))).map Grid.toRows)
private def box12134_7_gram117_run0 : Option (Grid 12) := box12134_7_gram117_run0Rows.map Grid.ofRows
private theorem box12134_7_gram117_run0_eq : (box12134_7_gram116_left.bind (run row12134Orientation.signs 10 0x874171948174849397839183817343a787a3a893)) = box12134_7_gram117_run0 := by decide +kernel

private theorem box12134_7_gram117_run : box12134_7_gram116_left.bind (run row12134Orientation.signs 10 0x874171948174849397839183817343a787a3a893) = box12134_7_gram117_run0 :=
  box12134_7_gram117_run0_eq

def box12134_7_gram117 : Tree 12 := .close 10 0x874171948174849397839183817343a787a3a893
private theorem box12134_7_gram117_checked : box12134_7_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram116_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram117_run (by decide +kernel)

private def box12134_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram116_right.bind (run row12134Orientation.signs 11 0x974197bab79497a39783874184939183817387a3a893))).map Grid.toRows)
private def box12134_7_gram118_run0 : Option (Grid 12) := box12134_7_gram118_run0Rows.map Grid.ofRows
private theorem box12134_7_gram118_run0_eq : (box12134_7_gram116_right.bind (run row12134Orientation.signs 11 0x974197bab79497a39783874184939183817387a3a893)) = box12134_7_gram118_run0 := by decide +kernel

private theorem box12134_7_gram118_run : box12134_7_gram116_right.bind (run row12134Orientation.signs 11 0x974197bab79497a39783874184939183817387a3a893) = box12134_7_gram118_run0 :=
  box12134_7_gram118_run0_eq

def box12134_7_gram118 : Tree 12 := .close 11 0x974197bab79497a39783874184939183817387a3a893
private theorem box12134_7_gram118_checked : box12134_7_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram116_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram118_run (by decide +kernel)

def box12134_7_gram116 : Tree 12 := .split 1 0x8193 3 10 (-137144582048528) box12134_7_gram117 box12134_7_gram118
private theorem box12134_7_gram116_checked : box12134_7_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram115_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram116_run box12134_7_gram116_left_eq box12134_7_gram116_right_eq box12134_7_gram117_checked box12134_7_gram118_checked

private def box12134_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram115_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_7_gram119_run0 : Option (Grid 12) := box12134_7_gram119_run0Rows.map Grid.ofRows
private theorem box12134_7_gram119_run0_eq : (box12134_7_gram115_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_7_gram119_run0 := by decide +kernel

private theorem box12134_7_gram119_run : box12134_7_gram115_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_7_gram119_run0 :=
  box12134_7_gram119_run0_eq

private def box12134_7_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram119_run0 0 0 3 10 (-137144582048528) false).map Grid.toRows)
private def box12134_7_gram119_left : Option (Grid 12) := box12134_7_gram119_leftRows.map Grid.ofRows
private theorem box12134_7_gram119_left_eq : splitChild? row12134Orientation.signs box12134_7_gram119_run0 0 0 3 10 (-137144582048528) false = box12134_7_gram119_left := by decide +kernel

private def box12134_7_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram119_run0 0 0 3 10 (-137144582048528) true).map Grid.toRows)
private def box12134_7_gram119_right : Option (Grid 12) := box12134_7_gram119_rightRows.map Grid.ofRows
private theorem box12134_7_gram119_right_eq : splitChild? row12134Orientation.signs box12134_7_gram119_run0 0 0 3 10 (-137144582048528) true = box12134_7_gram119_right := by decide +kernel

private def box12134_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram119_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893))).map Grid.toRows)
private def box12134_7_gram120_run0 : Option (Grid 12) := box12134_7_gram120_run0Rows.map Grid.ofRows
private theorem box12134_7_gram120_run0_eq : (box12134_7_gram119_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893)) = box12134_7_gram120_run0 := by decide +kernel

private theorem box12134_7_gram120_run : box12134_7_gram119_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893) = box12134_7_gram120_run0 :=
  box12134_7_gram120_run0_eq

def box12134_7_gram120 : Tree 12 := .close 7 0x817484938173847143a787a3a893
private theorem box12134_7_gram120_checked : box12134_7_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram119_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram120_run (by decide +kernel)

private def box12134_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram119_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_7_gram121_run0 : Option (Grid 12) := box12134_7_gram121_run0Rows.map Grid.ofRows
private theorem box12134_7_gram121_run0_eq : (box12134_7_gram119_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_7_gram121_run0 := by decide +kernel

private theorem box12134_7_gram121_run : box12134_7_gram119_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_7_gram121_run0 :=
  box12134_7_gram121_run0_eq

def box12134_7_gram121 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_7_gram121_checked : box12134_7_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram119_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram121_run (by decide +kernel)

def box12134_7_gram119 : Tree 12 := .split 1 0x8193 3 10 (-137144582048528) box12134_7_gram120 box12134_7_gram121
private theorem box12134_7_gram119_checked : box12134_7_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram115_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram119_run box12134_7_gram119_left_eq box12134_7_gram119_right_eq box12134_7_gram120_checked box12134_7_gram121_checked

def box12134_7_gram115 : Tree 12 := .split 1 0xb4a9 3 9 (137144582048527) box12134_7_gram116 box12134_7_gram119
private theorem box12134_7_gram115_checked : box12134_7_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram111_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram115_run box12134_7_gram115_left_eq box12134_7_gram115_right_eq box12134_7_gram116_checked box12134_7_gram119_checked

def box12134_7_gram111 : Tree 12 := .split 0 0x0 9 10 (67545793703079) box12134_7_gram112 box12134_7_gram115
private theorem box12134_7_gram111_checked : box12134_7_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram109_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram111_run box12134_7_gram111_left_eq box12134_7_gram111_right_eq box12134_7_gram112_checked box12134_7_gram115_checked

def box12134_7_gram109 : Tree 12 := .split 0 0x0 3 10 (-160344178163677) box12134_7_gram110 box12134_7_gram111
private theorem box12134_7_gram109_checked : box12134_7_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram108_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram109_run box12134_7_gram109_left_eq box12134_7_gram109_right_eq box12134_7_gram110_checked box12134_7_gram111_checked

private theorem box12134_7_gram122_run : box12134_7_gram108_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram108_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram108_right

private def box12134_7_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram108_right 0 0 3 10 (-160344178163677) false).map Grid.toRows)
private def box12134_7_gram122_left : Option (Grid 12) := box12134_7_gram122_leftRows.map Grid.ofRows
private theorem box12134_7_gram122_left_eq : splitChild? row12134Orientation.signs box12134_7_gram108_right 0 0 3 10 (-160344178163677) false = box12134_7_gram122_left := by decide +kernel

private def box12134_7_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram108_right 0 0 3 10 (-160344178163677) true).map Grid.toRows)
private def box12134_7_gram122_right : Option (Grid 12) := box12134_7_gram122_rightRows.map Grid.ofRows
private theorem box12134_7_gram122_right_eq : splitChild? row12134Orientation.signs box12134_7_gram108_right 0 0 3 10 (-160344178163677) true = box12134_7_gram122_right := by decide +kernel

private def box12134_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram122_left.bind (run row12134Orientation.signs 11 0x319881949183814384718193817343a787a391a3a873))).map Grid.toRows)
private def box12134_7_gram123_run0 : Option (Grid 12) := box12134_7_gram123_run0Rows.map Grid.ofRows
private theorem box12134_7_gram123_run0_eq : (box12134_7_gram122_left.bind (run row12134Orientation.signs 11 0x319881949183814384718193817343a787a391a3a873)) = box12134_7_gram123_run0 := by decide +kernel

private theorem box12134_7_gram123_run : box12134_7_gram122_left.bind (run row12134Orientation.signs 11 0x319881949183814384718193817343a787a391a3a873) = box12134_7_gram123_run0 :=
  box12134_7_gram123_run0_eq

def box12134_7_gram123 : Tree 12 := .close 11 0x319881949183814384718193817343a787a391a3a873
private theorem box12134_7_gram123_checked : box12134_7_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram122_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram123_run (by decide +kernel)

private theorem box12134_7_gram124_run : box12134_7_gram122_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram122_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram122_right

private def box12134_7_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram122_right 0 0 9 10 (67545793703079) false).map Grid.toRows)
private def box12134_7_gram124_left : Option (Grid 12) := box12134_7_gram124_leftRows.map Grid.ofRows
private theorem box12134_7_gram124_left_eq : splitChild? row12134Orientation.signs box12134_7_gram122_right 0 0 9 10 (67545793703079) false = box12134_7_gram124_left := by decide +kernel

private def box12134_7_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram122_right 0 0 9 10 (67545793703079) true).map Grid.toRows)
private def box12134_7_gram124_right : Option (Grid 12) := box12134_7_gram124_rightRows.map Grid.ofRows
private theorem box12134_7_gram124_right_eq : splitChild? row12134Orientation.signs box12134_7_gram122_right 0 0 9 10 (67545793703079) true = box12134_7_gram124_right := by decide +kernel

private def box12134_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram124_left.bind (run row12134Orientation.signs 6 0xb4a9a9b491a3b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_7_gram125_run0 : Option (Grid 12) := box12134_7_gram125_run0Rows.map Grid.ofRows
private theorem box12134_7_gram125_run0_eq : (box12134_7_gram124_left.bind (run row12134Orientation.signs 6 0xb4a9a9b491a3b4a9a9b4b4a9)) = box12134_7_gram125_run0 := by decide +kernel

private theorem box12134_7_gram125_run : box12134_7_gram124_left.bind (run row12134Orientation.signs 6 0xb4a9a9b491a3b4a9a9b4b4a9) = box12134_7_gram125_run0 :=
  box12134_7_gram125_run0_eq

private def box12134_7_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram125_run0 0 0 3 9 (183543774278826) false).map Grid.toRows)
private def box12134_7_gram125_left : Option (Grid 12) := box12134_7_gram125_leftRows.map Grid.ofRows
private theorem box12134_7_gram125_left_eq : splitChild? row12134Orientation.signs box12134_7_gram125_run0 0 0 3 9 (183543774278826) false = box12134_7_gram125_left := by decide +kernel

private def box12134_7_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram125_run0 0 0 3 9 (183543774278826) true).map Grid.toRows)
private def box12134_7_gram125_right : Option (Grid 12) := box12134_7_gram125_rightRows.map Grid.ofRows
private theorem box12134_7_gram125_right_eq : splitChild? row12134Orientation.signs box12134_7_gram125_run0 0 0 3 9 (183543774278826) true = box12134_7_gram125_right := by decide +kernel

private def box12134_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram125_left.bind (run row12134Orientation.signs 16 0xa073a04370437081403143a94398a9b4849384718731b4a943a9a9b487a38193))).map Grid.toRows)
private def box12134_7_gram126_run0 : Option (Grid 12) := box12134_7_gram126_run0Rows.map Grid.ofRows
private theorem box12134_7_gram126_run0_eq : (box12134_7_gram125_left.bind (run row12134Orientation.signs 16 0xa073a04370437081403143a94398a9b4849384718731b4a943a9a9b487a38193)) = box12134_7_gram126_run0 := by decide +kernel

private theorem box12134_7_gram126_run : box12134_7_gram125_left.bind (run row12134Orientation.signs 16 0xa073a04370437081403143a94398a9b4849384718731b4a943a9a9b487a38193) = box12134_7_gram126_run0 :=
  box12134_7_gram126_run0_eq

def box12134_7_gram126 : Tree 12 := .close 16 0xa073a04370437081403143a94398a9b4849384718731b4a943a9a9b487a38193
private theorem box12134_7_gram126_checked : box12134_7_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram125_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram126_run (by decide +kernel)

private def box12134_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram125_right.bind (run row12134Orientation.signs 14 0x91a7a197a194917491a3978397418731a9b487a391a3819397839183))).map Grid.toRows)
private def box12134_7_gram127_run0 : Option (Grid 12) := box12134_7_gram127_run0Rows.map Grid.ofRows
private theorem box12134_7_gram127_run0_eq : (box12134_7_gram125_right.bind (run row12134Orientation.signs 14 0x91a7a197a194917491a3978397418731a9b487a391a3819397839183)) = box12134_7_gram127_run0 := by decide +kernel

private theorem box12134_7_gram127_run : box12134_7_gram125_right.bind (run row12134Orientation.signs 14 0x91a7a197a194917491a3978397418731a9b487a391a3819397839183) = box12134_7_gram127_run0 :=
  box12134_7_gram127_run0_eq

def box12134_7_gram127 : Tree 12 := .close 14 0x91a7a197a194917491a3978397418731a9b487a391a3819397839183
private theorem box12134_7_gram127_checked : box12134_7_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram125_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram127_run (by decide +kernel)

def box12134_7_gram125 : Tree 12 := .split 6 0xb4a9a9b491a3b4a9a9b4b4a9 3 9 (183543774278826) box12134_7_gram126 box12134_7_gram127
private theorem box12134_7_gram125_checked : box12134_7_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram124_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram125_run box12134_7_gram125_left_eq box12134_7_gram125_right_eq box12134_7_gram126_checked box12134_7_gram127_checked

private def box12134_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram124_right.bind (run row12134Orientation.signs 3 0x84b9b4a991a3))).map Grid.toRows)
private def box12134_7_gram128_run0 : Option (Grid 12) := box12134_7_gram128_run0Rows.map Grid.ofRows
private theorem box12134_7_gram128_run0_eq : (box12134_7_gram124_right.bind (run row12134Orientation.signs 3 0x84b9b4a991a3)) = box12134_7_gram128_run0 := by decide +kernel

private theorem box12134_7_gram128_run : box12134_7_gram124_right.bind (run row12134Orientation.signs 3 0x84b9b4a991a3) = box12134_7_gram128_run0 :=
  box12134_7_gram128_run0_eq

private def box12134_7_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram128_run0 0 0 3 9 (183543774278826) false).map Grid.toRows)
private def box12134_7_gram128_left : Option (Grid 12) := box12134_7_gram128_leftRows.map Grid.ofRows
private theorem box12134_7_gram128_left_eq : splitChild? row12134Orientation.signs box12134_7_gram128_run0 0 0 3 9 (183543774278826) false = box12134_7_gram128_left := by decide +kernel

private def box12134_7_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram128_run0 0 0 3 9 (183543774278826) true).map Grid.toRows)
private def box12134_7_gram128_right : Option (Grid 12) := box12134_7_gram128_rightRows.map Grid.ofRows
private theorem box12134_7_gram128_right_eq : splitChild? row12134Orientation.signs box12134_7_gram128_run0 0 0 3 9 (183543774278826) true = box12134_7_gram128_right := by decide +kernel

private def box12134_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram128_left.bind (run row12134Orientation.signs 11 0xa93090a44031439890a3a0737081847187a3a8938193))).map Grid.toRows)
private def box12134_7_gram129_run0 : Option (Grid 12) := box12134_7_gram129_run0Rows.map Grid.ofRows
private theorem box12134_7_gram129_run0_eq : (box12134_7_gram128_left.bind (run row12134Orientation.signs 11 0xa93090a44031439890a3a0737081847187a3a8938193)) = box12134_7_gram129_run0 := by decide +kernel

private theorem box12134_7_gram129_run : box12134_7_gram128_left.bind (run row12134Orientation.signs 11 0xa93090a44031439890a3a0737081847187a3a8938193) = box12134_7_gram129_run0 :=
  box12134_7_gram129_run0_eq

def box12134_7_gram129 : Tree 12 := .close 11 0xa93090a44031439890a3a0737081847187a3a8938193
private theorem box12134_7_gram129_checked : box12134_7_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram128_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram129_run (by decide +kernel)

private def box12134_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram128_right.bind (run row12134Orientation.signs 14 0x43104398409890a490a3a073708184714031439887a3a89381939183))).map Grid.toRows)
private def box12134_7_gram130_run0 : Option (Grid 12) := box12134_7_gram130_run0Rows.map Grid.ofRows
private theorem box12134_7_gram130_run0_eq : (box12134_7_gram128_right.bind (run row12134Orientation.signs 14 0x43104398409890a490a3a073708184714031439887a3a89381939183)) = box12134_7_gram130_run0 := by decide +kernel

private theorem box12134_7_gram130_run : box12134_7_gram128_right.bind (run row12134Orientation.signs 14 0x43104398409890a490a3a073708184714031439887a3a89381939183) = box12134_7_gram130_run0 :=
  box12134_7_gram130_run0_eq

def box12134_7_gram130 : Tree 12 := .close 14 0x43104398409890a490a3a073708184714031439887a3a89381939183
private theorem box12134_7_gram130_checked : box12134_7_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram128_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram130_run (by decide +kernel)

def box12134_7_gram128 : Tree 12 := .split 3 0x84b9b4a991a3 3 9 (183543774278826) box12134_7_gram129 box12134_7_gram130
private theorem box12134_7_gram128_checked : box12134_7_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram124_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram128_run box12134_7_gram128_left_eq box12134_7_gram128_right_eq box12134_7_gram129_checked box12134_7_gram130_checked

def box12134_7_gram124 : Tree 12 := .split 0 0x0 9 10 (67545793703079) box12134_7_gram125 box12134_7_gram128
private theorem box12134_7_gram124_checked : box12134_7_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram122_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram124_run box12134_7_gram124_left_eq box12134_7_gram124_right_eq box12134_7_gram125_checked box12134_7_gram128_checked

def box12134_7_gram122 : Tree 12 := .split 0 0x0 3 10 (-160344178163677) box12134_7_gram123 box12134_7_gram124
private theorem box12134_7_gram122_checked : box12134_7_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram108_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram122_run box12134_7_gram122_left_eq box12134_7_gram122_right_eq box12134_7_gram123_checked box12134_7_gram124_checked

def box12134_7_gram108 : Tree 12 := .split 1 0x97a4 3 9 (160344178163677) box12134_7_gram109 box12134_7_gram122
private theorem box12134_7_gram108_checked : box12134_7_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram107_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram108_run box12134_7_gram108_left_eq box12134_7_gram108_right_eq box12134_7_gram109_checked box12134_7_gram122_checked

private def box12134_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram107_right.bind (run row12134Orientation.signs 3 0x95ba91a4a894))).map Grid.toRows)
private def box12134_7_gram131_run0 : Option (Grid 12) := box12134_7_gram131_run0Rows.map Grid.ofRows
private theorem box12134_7_gram131_run0_eq : (box12134_7_gram107_right.bind (run row12134Orientation.signs 3 0x95ba91a4a894)) = box12134_7_gram131_run0 := by decide +kernel

private theorem box12134_7_gram131_run : box12134_7_gram107_right.bind (run row12134Orientation.signs 3 0x95ba91a4a894) = box12134_7_gram131_run0 :=
  box12134_7_gram131_run0_eq

private def box12134_7_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram131_run0 0 0 3 9 (160344178163677) false).map Grid.toRows)
private def box12134_7_gram131_left : Option (Grid 12) := box12134_7_gram131_leftRows.map Grid.ofRows
private theorem box12134_7_gram131_left_eq : splitChild? row12134Orientation.signs box12134_7_gram131_run0 0 0 3 9 (160344178163677) false = box12134_7_gram131_left := by decide +kernel

private def box12134_7_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram131_run0 0 0 3 9 (160344178163677) true).map Grid.toRows)
private def box12134_7_gram131_right : Option (Grid 12) := box12134_7_gram131_rightRows.map Grid.ofRows
private theorem box12134_7_gram131_right_eq : splitChild? row12134Orientation.signs box12134_7_gram131_run0 0 0 3 9 (160344178163677) true = box12134_7_gram131_right := by decide +kernel

private def box12134_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram131_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_7_gram132_run0 : Option (Grid 12) := box12134_7_gram132_run0Rows.map Grid.ofRows
private theorem box12134_7_gram132_run0_eq : (box12134_7_gram131_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_7_gram132_run0 := by decide +kernel

private theorem box12134_7_gram132_run : box12134_7_gram131_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_7_gram132_run0 :=
  box12134_7_gram132_run0_eq

private def box12134_7_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram132_run0 0 0 9 10 (160344178163677) false).map Grid.toRows)
private def box12134_7_gram132_left : Option (Grid 12) := box12134_7_gram132_leftRows.map Grid.ofRows
private theorem box12134_7_gram132_left_eq : splitChild? row12134Orientation.signs box12134_7_gram132_run0 0 0 9 10 (160344178163677) false = box12134_7_gram132_left := by decide +kernel

private def box12134_7_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram132_run0 0 0 9 10 (160344178163677) true).map Grid.toRows)
private def box12134_7_gram132_right : Option (Grid 12) := box12134_7_gram132_rightRows.map Grid.ofRows
private theorem box12134_7_gram132_right_eq : splitChild? row12134Orientation.signs box12134_7_gram132_run0 0 0 9 10 (160344178163677) true = box12134_7_gram132_right := by decide +kernel

private def box12134_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram132_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_7_gram133_run0 : Option (Grid 12) := box12134_7_gram133_run0Rows.map Grid.ofRows
private theorem box12134_7_gram133_run0_eq : (box12134_7_gram132_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_7_gram133_run0 := by decide +kernel

private theorem box12134_7_gram133_run : box12134_7_gram132_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_7_gram133_run0 :=
  box12134_7_gram133_run0_eq

private def box12134_7_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram133_run0 0 0 3 10 (-158278359035239) false).map Grid.toRows)
private def box12134_7_gram133_left : Option (Grid 12) := box12134_7_gram133_leftRows.map Grid.ofRows
private theorem box12134_7_gram133_left_eq : splitChild? row12134Orientation.signs box12134_7_gram133_run0 0 0 3 10 (-158278359035239) false = box12134_7_gram133_left := by decide +kernel

private def box12134_7_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram133_run0 0 0 3 10 (-158278359035239) true).map Grid.toRows)
private def box12134_7_gram133_right : Option (Grid 12) := box12134_7_gram133_rightRows.map Grid.ofRows
private theorem box12134_7_gram133_right_eq : splitChild? row12134Orientation.signs box12134_7_gram133_run0 0 0 3 10 (-158278359035239) true = box12134_7_gram133_right := by decide +kernel

private def box12134_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram133_left.bind (run row12134Orientation.signs 10 0x75a375b1b7a153a9b1a951a95198b194a19491a3))).map Grid.toRows)
private def box12134_7_gram134_run0 : Option (Grid 12) := box12134_7_gram134_run0Rows.map Grid.ofRows
private theorem box12134_7_gram134_run0_eq : (box12134_7_gram133_left.bind (run row12134Orientation.signs 10 0x75a375b1b7a153a9b1a951a95198b194a19491a3)) = box12134_7_gram134_run0 := by decide +kernel

private theorem box12134_7_gram134_run : box12134_7_gram133_left.bind (run row12134Orientation.signs 10 0x75a375b1b7a153a9b1a951a95198b194a19491a3) = box12134_7_gram134_run0 :=
  box12134_7_gram134_run0_eq

def box12134_7_gram134 : Tree 12 := .close 10 0x75a375b1b7a153a9b1a951a95198b194a19491a3
private theorem box12134_7_gram134_checked : box12134_7_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram133_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram134_run (by decide +kernel)

private def box12134_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram133_right.bind (run row12134Orientation.signs 32 0x874184a781a7a194719497839183817387a1a8718741a89081a7a19487a390a38493a09391838173a07343a1a8719031a890a19487a390a3918370838173a073a8719031a19487a3918370838173a871a89087a390a3a093a0739031a890a19490a3a093918370838173a0737081903187a391a3))).map Grid.toRows)
private def box12134_7_gram135_run0 : Option (Grid 12) := box12134_7_gram135_run0Rows.map Grid.ofRows
private theorem box12134_7_gram135_run0_eq : (box12134_7_gram133_right.bind (run row12134Orientation.signs 32 0x874184a781a7a194719497839183817387a1a8718741a89081a7a19487a390a38493a09391838173a07343a1a8719031a890a19487a390a3918370838173a073a8719031a19487a3918370838173a871a89087a390a3a093a0739031a890a19490a3a093918370838173a0737081903187a391a3)) = box12134_7_gram135_run0 := by decide +kernel

private def box12134_7_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram135_run0.bind (run row12134Orientation.signs 26 0x874184a781a7a194719497839183817387a1a8718741a89081a7a19487a390a38493a09391838173a07343a1a8719031a890a194))).map Grid.toRows)
private def box12134_7_gram135_run32 : Option (Grid 12) := box12134_7_gram135_run32Rows.map Grid.ofRows
private theorem box12134_7_gram135_run32_eq : (box12134_7_gram135_run0.bind (run row12134Orientation.signs 26 0x874184a781a7a194719497839183817387a1a8718741a89081a7a19487a390a38493a09391838173a07343a1a8719031a890a194)) = box12134_7_gram135_run32 := by decide +kernel

private theorem box12134_7_gram135_run : box12134_7_gram133_right.bind (run row12134Orientation.signs 58 0x874184a781a7a194719497839183817387a1a8718741a89081a7a19487a390a38493a09391838173a07343a1a8719031a890a19487a390a3918370838173a073a8719031a19487a3918370838173a871a89087a390a3a093a0739031a890a19490a3a093918370838173a0737081903187a391a3) = box12134_7_gram135_run32 :=
  run_from_eq row12134Orientation.signs 32 26 0x874184a781a7a194719497839183817387a1a8718741a89081a7a19487a390a38493a09391838173a07343a1a8719031a890a19487a390a3918370838173a073a8719031a19487a3918370838173a871a89087a390a3a093a0739031a890a19490a3a093918370838173a0737081903187a391a3 box12134_7_gram135_run0_eq (box12134_7_gram135_run32_eq)

def box12134_7_gram135 : Tree 12 := .close 58 0x874184a781a7a194719497839183817387a1a8718741a89081a7a19487a390a38493a09391838173a07343a1a8719031a890a19487a390a3918370838173a073a8719031a19487a3918370838173a871a89087a390a3a093a0739031a890a19490a3a093918370838173a0737081903187a391a3
private theorem box12134_7_gram135_checked : box12134_7_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram133_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram135_run (by decide +kernel)

def box12134_7_gram133 : Tree 12 := .split 1 0xb4a9 3 10 (-158278359035239) box12134_7_gram134 box12134_7_gram135
private theorem box12134_7_gram133_checked : box12134_7_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram132_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram133_run box12134_7_gram133_left_eq box12134_7_gram133_right_eq box12134_7_gram134_checked box12134_7_gram135_checked

private def box12134_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram132_right.bind (run row12134Orientation.signs 7 0x9053903195ba53a991a4a19491a3))).map Grid.toRows)
private def box12134_7_gram136_run0 : Option (Grid 12) := box12134_7_gram136_run0Rows.map Grid.ofRows
private theorem box12134_7_gram136_run0_eq : (box12134_7_gram132_right.bind (run row12134Orientation.signs 7 0x9053903195ba53a991a4a19491a3)) = box12134_7_gram136_run0 := by decide +kernel

private theorem box12134_7_gram136_run : box12134_7_gram132_right.bind (run row12134Orientation.signs 7 0x9053903195ba53a991a4a19491a3) = box12134_7_gram136_run0 :=
  box12134_7_gram136_run0_eq

def box12134_7_gram136 : Tree 12 := .close 7 0x9053903195ba53a991a4a19491a3
private theorem box12134_7_gram136_checked : box12134_7_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram132_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram136_run (by decide +kernel)

def box12134_7_gram132 : Tree 12 := .split 1 0x8193 9 10 (160344178163677) box12134_7_gram133 box12134_7_gram136
private theorem box12134_7_gram132_checked : box12134_7_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram131_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram132_run box12134_7_gram132_left_eq box12134_7_gram132_right_eq box12134_7_gram133_checked box12134_7_gram136_checked

private def box12134_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram131_right.bind (run row12134Orientation.signs 11 0xa37575a375a95398a39595839741973153a9539891a3))).map Grid.toRows)
private def box12134_7_gram137_run0 : Option (Grid 12) := box12134_7_gram137_run0Rows.map Grid.ofRows
private theorem box12134_7_gram137_run0_eq : (box12134_7_gram131_right.bind (run row12134Orientation.signs 11 0xa37575a375a95398a39595839741973153a9539891a3)) = box12134_7_gram137_run0 := by decide +kernel

private theorem box12134_7_gram137_run : box12134_7_gram131_right.bind (run row12134Orientation.signs 11 0xa37575a375a95398a39595839741973153a9539891a3) = box12134_7_gram137_run0 :=
  box12134_7_gram137_run0_eq

def box12134_7_gram137 : Tree 12 := .close 11 0xa37575a375a95398a39595839741973153a9539891a3
private theorem box12134_7_gram137_checked : box12134_7_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram131_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram137_run (by decide +kernel)

def box12134_7_gram131 : Tree 12 := .split 3 0x95ba91a4a894 3 9 (160344178163677) box12134_7_gram132 box12134_7_gram137
private theorem box12134_7_gram131_checked : box12134_7_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram107_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram131_run box12134_7_gram131_left_eq box12134_7_gram131_right_eq box12134_7_gram132_checked box12134_7_gram137_checked

def box12134_7_gram107 : Tree 12 := .split 1 0x43a7 9 10 (113944985933378) box12134_7_gram108 box12134_7_gram131
theorem box12134_7_gram107_checked : box12134_7_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram106_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram107_run box12134_7_gram107_left_eq box12134_7_gram107_right_eq box12134_7_gram108_checked box12134_7_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
