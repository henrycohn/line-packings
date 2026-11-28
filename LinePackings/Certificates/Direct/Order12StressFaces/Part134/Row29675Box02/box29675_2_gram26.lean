module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box02.Bounds

/-! # Gram checks for row 29675 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram6_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_2_gram26_run0 : Option (Grid 12) := box29675_2_gram26_run0Rows.map Grid.ofRows
private theorem box29675_2_gram26_run0_eq : (box29675_2_gram6_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_2_gram26_run0 := by decide +kernel

private theorem box29675_2_gram26_run : box29675_2_gram6_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_2_gram26_run0 :=
  box29675_2_gram26_run0_eq

private def box29675_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram26_run0 0 0 1 8 (-63039195157743) false).map Grid.toRows)
private def box29675_2_gram26_left : Option (Grid 12) := box29675_2_gram26_leftRows.map Grid.ofRows
private theorem box29675_2_gram26_left_eq : splitChild? row29675Orientation.signs box29675_2_gram26_run0 0 0 1 8 (-63039195157743) false = box29675_2_gram26_left := by decide +kernel

private def box29675_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram26_run0 0 0 1 8 (-63039195157743) true).map Grid.toRows)
private def box29675_2_gram26_right : Option (Grid 12) := box29675_2_gram26_rightRows.map Grid.ofRows
private theorem box29675_2_gram26_right_eq : splitChild? row29675Orientation.signs box29675_2_gram26_run0 0 0 1 8 (-63039195157743) true = box29675_2_gram26_right := by decide +kernel

private def box29675_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram26_left.bind (run row29675Orientation.signs 5 0xa541a1747184b8915481))).map Grid.toRows)
private def box29675_2_gram27_run0 : Option (Grid 12) := box29675_2_gram27_run0Rows.map Grid.ofRows
private theorem box29675_2_gram27_run0_eq : (box29675_2_gram26_left.bind (run row29675Orientation.signs 5 0xa541a1747184b8915481)) = box29675_2_gram27_run0 := by decide +kernel

private theorem box29675_2_gram27_run : box29675_2_gram26_left.bind (run row29675Orientation.signs 5 0xa541a1747184b8915481) = box29675_2_gram27_run0 :=
  box29675_2_gram27_run0_eq

private def box29675_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram27_run0 0 0 0 8 (158793572483719) false).map Grid.toRows)
private def box29675_2_gram27_left : Option (Grid 12) := box29675_2_gram27_leftRows.map Grid.ofRows
private theorem box29675_2_gram27_left_eq : splitChild? row29675Orientation.signs box29675_2_gram27_run0 0 0 0 8 (158793572483719) false = box29675_2_gram27_left := by decide +kernel

private def box29675_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram27_run0 0 0 0 8 (158793572483719) true).map Grid.toRows)
private def box29675_2_gram27_right : Option (Grid 12) := box29675_2_gram27_rightRows.map Grid.ofRows
private theorem box29675_2_gram27_right_eq : splitChild? row29675Orientation.signs box29675_2_gram27_run0 0 0 0 8 (158793572483719) true = box29675_2_gram27_right := by decide +kernel

private theorem box29675_2_gram28_run : box29675_2_gram27_left.bind (run row29675Orientation.signs 0 0x0) = box29675_2_gram27_left :=
  run_from_zero row29675Orientation.signs 0 box29675_2_gram27_left

private def box29675_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram27_left 0 0 1 8 (-86682027774671) false).map Grid.toRows)
private def box29675_2_gram28_left : Option (Grid 12) := box29675_2_gram28_leftRows.map Grid.ofRows
private theorem box29675_2_gram28_left_eq : splitChild? row29675Orientation.signs box29675_2_gram27_left 0 0 1 8 (-86682027774671) false = box29675_2_gram28_left := by decide +kernel

private def box29675_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram27_left 0 0 1 8 (-86682027774671) true).map Grid.toRows)
private def box29675_2_gram28_right : Option (Grid 12) := box29675_2_gram28_rightRows.map Grid.ofRows
private theorem box29675_2_gram28_right_eq : splitChild? row29675Orientation.signs box29675_2_gram27_left 0 0 1 8 (-86682027774671) true = box29675_2_gram28_right := by decide +kernel

private def box29675_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram28_left.bind (run row29675Orientation.signs 1 0x9081))).map Grid.toRows)
private def box29675_2_gram29_run0 : Option (Grid 12) := box29675_2_gram29_run0Rows.map Grid.ofRows
private theorem box29675_2_gram29_run0_eq : (box29675_2_gram28_left.bind (run row29675Orientation.signs 1 0x9081)) = box29675_2_gram29_run0 := by decide +kernel

private theorem box29675_2_gram29_run : box29675_2_gram28_left.bind (run row29675Orientation.signs 1 0x9081) = box29675_2_gram29_run0 :=
  box29675_2_gram29_run0_eq

private def box29675_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram29_run0 0 0 0 8 (135742263295922) false).map Grid.toRows)
private def box29675_2_gram29_left : Option (Grid 12) := box29675_2_gram29_leftRows.map Grid.ofRows
private theorem box29675_2_gram29_left_eq : splitChild? row29675Orientation.signs box29675_2_gram29_run0 0 0 0 8 (135742263295922) false = box29675_2_gram29_left := by decide +kernel

private def box29675_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram29_run0 0 0 0 8 (135742263295922) true).map Grid.toRows)
private def box29675_2_gram29_right : Option (Grid 12) := box29675_2_gram29_rightRows.map Grid.ofRows
private theorem box29675_2_gram29_right_eq : splitChild? row29675Orientation.signs box29675_2_gram29_run0 0 0 0 8 (135742263295922) true = box29675_2_gram29_right := by decide +kernel

private theorem box29675_2_gram30_run : box29675_2_gram29_left.bind (run row29675Orientation.signs 0 0x0) = box29675_2_gram29_left :=
  run_from_zero row29675Orientation.signs 0 box29675_2_gram29_left

private def box29675_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram29_left 0 0 1 8 (-98503444083135) false).map Grid.toRows)
private def box29675_2_gram30_left : Option (Grid 12) := box29675_2_gram30_leftRows.map Grid.ofRows
private theorem box29675_2_gram30_left_eq : splitChild? row29675Orientation.signs box29675_2_gram29_left 0 0 1 8 (-98503444083135) false = box29675_2_gram30_left := by decide +kernel

private def box29675_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram29_left 0 0 1 8 (-98503444083135) true).map Grid.toRows)
private def box29675_2_gram30_right : Option (Grid 12) := box29675_2_gram30_rightRows.map Grid.ofRows
private theorem box29675_2_gram30_right_eq : splitChild? row29675Orientation.signs box29675_2_gram29_left 0 0 1 8 (-98503444083135) true = box29675_2_gram30_right := by decide +kernel

private def box29675_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram30_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_2_gram31_run0 : Option (Grid 12) := box29675_2_gram31_run0Rows.map Grid.ofRows
private theorem box29675_2_gram31_run0_eq : (box29675_2_gram30_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_2_gram31_run0 := by decide +kernel

private theorem box29675_2_gram31_run : box29675_2_gram30_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_2_gram31_run0 :=
  box29675_2_gram31_run0_eq

def box29675_2_gram31 : Tree 12 := .close 1 0x8210
private theorem box29675_2_gram31_checked : box29675_2_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram31_run (by decide +kernel)

private def box29675_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram30_right.bind (run row29675Orientation.signs 15 0xa5407540a470ba40b094a253534140314350a540b4857584548143815081))).map Grid.toRows)
private def box29675_2_gram32_run0 : Option (Grid 12) := box29675_2_gram32_run0Rows.map Grid.ofRows
private theorem box29675_2_gram32_run0_eq : (box29675_2_gram30_right.bind (run row29675Orientation.signs 15 0xa5407540a470ba40b094a253534140314350a540b4857584548143815081)) = box29675_2_gram32_run0 := by decide +kernel

private theorem box29675_2_gram32_run : box29675_2_gram30_right.bind (run row29675Orientation.signs 15 0xa5407540a470ba40b094a253534140314350a540b4857584548143815081) = box29675_2_gram32_run0 :=
  box29675_2_gram32_run0_eq

private def box29675_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram32_run0 0 0 0 8 (124216608702024) false).map Grid.toRows)
private def box29675_2_gram32_left : Option (Grid 12) := box29675_2_gram32_leftRows.map Grid.ofRows
private theorem box29675_2_gram32_left_eq : splitChild? row29675Orientation.signs box29675_2_gram32_run0 0 0 0 8 (124216608702024) false = box29675_2_gram32_left := by decide +kernel

private def box29675_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram32_run0 0 0 0 8 (124216608702024) true).map Grid.toRows)
private def box29675_2_gram32_right : Option (Grid 12) := box29675_2_gram32_rightRows.map Grid.ofRows
private theorem box29675_2_gram32_right_eq : splitChild? row29675Orientation.signs box29675_2_gram32_run0 0 0 0 8 (124216608702024) true = box29675_2_gram32_right := by decide +kernel

private def box29675_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram32_left.bind (run row29675Orientation.signs 14 0x52b6b2a5a275657275a0a5b665727680528360826532328087408310))).map Grid.toRows)
private def box29675_2_gram33_run0 : Option (Grid 12) := box29675_2_gram33_run0Rows.map Grid.ofRows
private theorem box29675_2_gram33_run0_eq : (box29675_2_gram32_left.bind (run row29675Orientation.signs 14 0x52b6b2a5a275657275a0a5b665727680528360826532328087408310)) = box29675_2_gram33_run0 := by decide +kernel

private theorem box29675_2_gram33_run : box29675_2_gram32_left.bind (run row29675Orientation.signs 14 0x52b6b2a5a275657275a0a5b665727680528360826532328087408310) = box29675_2_gram33_run0 :=
  box29675_2_gram33_run0_eq

def box29675_2_gram33 : Tree 12 := .close 14 0x52b6b2a5a275657275a0a5b665727680528360826532328087408310
private theorem box29675_2_gram33_checked : box29675_2_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram33_run (by decide +kernel)

private def box29675_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram32_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_2_gram34_run0 : Option (Grid 12) := box29675_2_gram34_run0Rows.map Grid.ofRows
private theorem box29675_2_gram34_run0_eq : (box29675_2_gram32_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_2_gram34_run0 := by decide +kernel

private theorem box29675_2_gram34_run : box29675_2_gram32_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_2_gram34_run0 :=
  box29675_2_gram34_run0_eq

def box29675_2_gram34 : Tree 12 := .close 1 0x8210
private theorem box29675_2_gram34_checked : box29675_2_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram34_run (by decide +kernel)

def box29675_2_gram32 : Tree 12 := .split 15 0xa5407540a470ba40b094a253534140314350a540b4857584548143815081 0 8 (124216608702024) box29675_2_gram33 box29675_2_gram34
private theorem box29675_2_gram32_checked : box29675_2_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram32_run box29675_2_gram32_left_eq box29675_2_gram32_right_eq box29675_2_gram33_checked box29675_2_gram34_checked

def box29675_2_gram30 : Tree 12 := .split 0 0x0 1 8 (-98503444083135) box29675_2_gram31 box29675_2_gram32
private theorem box29675_2_gram30_checked : box29675_2_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram29_left = true :=
  Tree.checkToFrom_split_eq box29675_2_gram30_run box29675_2_gram30_left_eq box29675_2_gram30_right_eq box29675_2_gram31_checked box29675_2_gram32_checked

private def box29675_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram29_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_2_gram35_run0 : Option (Grid 12) := box29675_2_gram35_run0Rows.map Grid.ofRows
private theorem box29675_2_gram35_run0_eq : (box29675_2_gram29_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_2_gram35_run0 := by decide +kernel

private theorem box29675_2_gram35_run : box29675_2_gram29_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_2_gram35_run0 :=
  box29675_2_gram35_run0_eq

def box29675_2_gram35 : Tree 12 := .close 1 0x8210
private theorem box29675_2_gram35_checked : box29675_2_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram35_run (by decide +kernel)

def box29675_2_gram29 : Tree 12 := .split 1 0x9081 0 8 (135742263295922) box29675_2_gram30 box29675_2_gram35
private theorem box29675_2_gram29_checked : box29675_2_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box29675_2_gram29_run box29675_2_gram29_left_eq box29675_2_gram29_right_eq box29675_2_gram30_checked box29675_2_gram35_checked

private def box29675_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram28_right.bind (run row29675Orientation.signs 3 0x9541b4854381))).map Grid.toRows)
private def box29675_2_gram36_run0 : Option (Grid 12) := box29675_2_gram36_run0Rows.map Grid.ofRows
private theorem box29675_2_gram36_run0_eq : (box29675_2_gram28_right.bind (run row29675Orientation.signs 3 0x9541b4854381)) = box29675_2_gram36_run0 := by decide +kernel

private theorem box29675_2_gram36_run : box29675_2_gram28_right.bind (run row29675Orientation.signs 3 0x9541b4854381) = box29675_2_gram36_run0 :=
  box29675_2_gram36_run0_eq

private def box29675_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram36_run0 0 0 0 8 (135742263295922) false).map Grid.toRows)
private def box29675_2_gram36_left : Option (Grid 12) := box29675_2_gram36_leftRows.map Grid.ofRows
private theorem box29675_2_gram36_left_eq : splitChild? row29675Orientation.signs box29675_2_gram36_run0 0 0 0 8 (135742263295922) false = box29675_2_gram36_left := by decide +kernel

private def box29675_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram36_run0 0 0 0 8 (135742263295922) true).map Grid.toRows)
private def box29675_2_gram36_right : Option (Grid 12) := box29675_2_gram36_rightRows.map Grid.ofRows
private theorem box29675_2_gram36_right_eq : splitChild? row29675Orientation.signs box29675_2_gram36_run0 0 0 0 8 (135742263295922) true = box29675_2_gram36_right := by decide +kernel

private def box29675_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram36_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_2_gram37_run0 : Option (Grid 12) := box29675_2_gram37_run0Rows.map Grid.ofRows
private theorem box29675_2_gram37_run0_eq : (box29675_2_gram36_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_2_gram37_run0 := by decide +kernel

private theorem box29675_2_gram37_run : box29675_2_gram36_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_2_gram37_run0 :=
  box29675_2_gram37_run0_eq

private def box29675_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram37_run0 0 0 1 8 (-74860611466207) false).map Grid.toRows)
private def box29675_2_gram37_left : Option (Grid 12) := box29675_2_gram37_leftRows.map Grid.ofRows
private theorem box29675_2_gram37_left_eq : splitChild? row29675Orientation.signs box29675_2_gram37_run0 0 0 1 8 (-74860611466207) false = box29675_2_gram37_left := by decide +kernel

private def box29675_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram37_run0 0 0 1 8 (-74860611466207) true).map Grid.toRows)
private def box29675_2_gram37_right : Option (Grid 12) := box29675_2_gram37_rightRows.map Grid.ofRows
private theorem box29675_2_gram37_right_eq : splitChild? row29675Orientation.signs box29675_2_gram37_run0 0 0 1 8 (-74860611466207) true = box29675_2_gram37_right := by decide +kernel

private def box29675_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram37_left.bind (run row29675Orientation.signs 3 0x435054815081))).map Grid.toRows)
private def box29675_2_gram38_run0 : Option (Grid 12) := box29675_2_gram38_run0Rows.map Grid.ofRows
private theorem box29675_2_gram38_run0_eq : (box29675_2_gram37_left.bind (run row29675Orientation.signs 3 0x435054815081)) = box29675_2_gram38_run0 := by decide +kernel

private theorem box29675_2_gram38_run : box29675_2_gram37_left.bind (run row29675Orientation.signs 3 0x435054815081) = box29675_2_gram38_run0 :=
  box29675_2_gram38_run0_eq

private def box29675_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram38_run0 0 0 0 8 (124216608702024) false).map Grid.toRows)
private def box29675_2_gram38_left : Option (Grid 12) := box29675_2_gram38_leftRows.map Grid.ofRows
private theorem box29675_2_gram38_left_eq : splitChild? row29675Orientation.signs box29675_2_gram38_run0 0 0 0 8 (124216608702024) false = box29675_2_gram38_left := by decide +kernel

private def box29675_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram38_run0 0 0 0 8 (124216608702024) true).map Grid.toRows)
private def box29675_2_gram38_right : Option (Grid 12) := box29675_2_gram38_rightRows.map Grid.ofRows
private theorem box29675_2_gram38_right_eq : splitChild? row29675Orientation.signs box29675_2_gram38_run0 0 0 0 8 (124216608702024) true = box29675_2_gram38_right := by decide +kernel

private theorem box29675_2_gram39_run : box29675_2_gram38_left.bind (run row29675Orientation.signs 0 0x0) = box29675_2_gram38_left :=
  run_from_zero row29675Orientation.signs 0 box29675_2_gram38_left

private def box29675_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram38_left 0 0 1 8 (-80771319620439) false).map Grid.toRows)
private def box29675_2_gram39_left : Option (Grid 12) := box29675_2_gram39_leftRows.map Grid.ofRows
private theorem box29675_2_gram39_left_eq : splitChild? row29675Orientation.signs box29675_2_gram38_left 0 0 1 8 (-80771319620439) false = box29675_2_gram39_left := by decide +kernel

private def box29675_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram38_left 0 0 1 8 (-80771319620439) true).map Grid.toRows)
private def box29675_2_gram39_right : Option (Grid 12) := box29675_2_gram39_rightRows.map Grid.ofRows
private theorem box29675_2_gram39_right_eq : splitChild? row29675Orientation.signs box29675_2_gram38_left 0 0 1 8 (-80771319620439) true = box29675_2_gram39_right := by decide +kernel

private def box29675_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram39_left.bind (run row29675Orientation.signs 25 0x52b6b2a5a275a253657275a0a540a5b665727680a470ba40874075404031b485b09475846532548143819081508132808310))).map Grid.toRows)
private def box29675_2_gram40_run0 : Option (Grid 12) := box29675_2_gram40_run0Rows.map Grid.ofRows
private theorem box29675_2_gram40_run0_eq : (box29675_2_gram39_left.bind (run row29675Orientation.signs 25 0x52b6b2a5a275a253657275a0a540a5b665727680a470ba40874075404031b485b09475846532548143819081508132808310)) = box29675_2_gram40_run0 := by decide +kernel

private theorem box29675_2_gram40_run : box29675_2_gram39_left.bind (run row29675Orientation.signs 25 0x52b6b2a5a275a253657275a0a540a5b665727680a470ba40874075404031b485b09475846532548143819081508132808310) = box29675_2_gram40_run0 :=
  box29675_2_gram40_run0_eq

def box29675_2_gram40 : Tree 12 := .close 25 0x52b6b2a5a275a253657275a0a540a5b665727680a470ba40874075404031b485b09475846532548143819081508132808310
private theorem box29675_2_gram40_checked : box29675_2_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram40_run (by decide +kernel)

private def box29675_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram39_right.bind (run row29675Orientation.signs 26 0x52b6b2a5a27565a7a5b665727680ba408740a5407540b485b094a25340814031a540b895b4856532958154814381508132808310))).map Grid.toRows)
private def box29675_2_gram41_run0 : Option (Grid 12) := box29675_2_gram41_run0Rows.map Grid.ofRows
private theorem box29675_2_gram41_run0_eq : (box29675_2_gram39_right.bind (run row29675Orientation.signs 26 0x52b6b2a5a27565a7a5b665727680ba408740a5407540b485b094a25340814031a540b895b4856532958154814381508132808310)) = box29675_2_gram41_run0 := by decide +kernel

private theorem box29675_2_gram41_run : box29675_2_gram39_right.bind (run row29675Orientation.signs 26 0x52b6b2a5a27565a7a5b665727680ba408740a5407540b485b094a25340814031a540b895b4856532958154814381508132808310) = box29675_2_gram41_run0 :=
  box29675_2_gram41_run0_eq

def box29675_2_gram41 : Tree 12 := .close 26 0x52b6b2a5a27565a7a5b665727680ba408740a5407540b485b094a25340814031a540b895b4856532958154814381508132808310
private theorem box29675_2_gram41_checked : box29675_2_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram41_run (by decide +kernel)

def box29675_2_gram39 : Tree 12 := .split 0 0x0 1 8 (-80771319620439) box29675_2_gram40 box29675_2_gram41
private theorem box29675_2_gram39_checked : box29675_2_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box29675_2_gram39_run box29675_2_gram39_left_eq box29675_2_gram39_right_eq box29675_2_gram40_checked box29675_2_gram41_checked

private def box29675_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram38_right.bind (run row29675Orientation.signs 14 0xa4707350ba40754053414031b0947584708243819081508187408310))).map Grid.toRows)
private def box29675_2_gram42_run0 : Option (Grid 12) := box29675_2_gram42_run0Rows.map Grid.ofRows
private theorem box29675_2_gram42_run0_eq : (box29675_2_gram38_right.bind (run row29675Orientation.signs 14 0xa4707350ba40754053414031b0947584708243819081508187408310)) = box29675_2_gram42_run0 := by decide +kernel

private theorem box29675_2_gram42_run : box29675_2_gram38_right.bind (run row29675Orientation.signs 14 0xa4707350ba40754053414031b0947584708243819081508187408310) = box29675_2_gram42_run0 :=
  box29675_2_gram42_run0_eq

private def box29675_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram42_run0 0 0 1 8 (-80771319620439) false).map Grid.toRows)
private def box29675_2_gram42_left : Option (Grid 12) := box29675_2_gram42_leftRows.map Grid.ofRows
private theorem box29675_2_gram42_left_eq : splitChild? row29675Orientation.signs box29675_2_gram42_run0 0 0 1 8 (-80771319620439) false = box29675_2_gram42_left := by decide +kernel

private def box29675_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram42_run0 0 0 1 8 (-80771319620439) true).map Grid.toRows)
private def box29675_2_gram42_right : Option (Grid 12) := box29675_2_gram42_rightRows.map Grid.ofRows
private theorem box29675_2_gram42_right_eq : splitChild? row29675Orientation.signs box29675_2_gram42_run0 0 0 1 8 (-80771319620439) true = box29675_2_gram42_right := by decide +kernel

private def box29675_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram42_left.bind (run row29675Orientation.signs 32 0xb075b0a4b0947082b78150414031b7a0b4a071a0b450ba4087407540b7a6b895b485b185b09471848753a143b0527632b891958194815481438190815081408132808310))).map Grid.toRows)
private def box29675_2_gram43_run0 : Option (Grid 12) := box29675_2_gram43_run0Rows.map Grid.ofRows
private theorem box29675_2_gram43_run0_eq : (box29675_2_gram42_left.bind (run row29675Orientation.signs 32 0xb075b0a4b0947082b78150414031b7a0b4a071a0b450ba4087407540b7a6b895b485b185b09471848753a143b0527632b891958194815481438190815081408132808310)) = box29675_2_gram43_run0 := by decide +kernel

private def box29675_2_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram43_run0.bind (run row29675Orientation.signs 2 0xb075b0a4))).map Grid.toRows)
private def box29675_2_gram43_run32 : Option (Grid 12) := box29675_2_gram43_run32Rows.map Grid.ofRows
private theorem box29675_2_gram43_run32_eq : (box29675_2_gram43_run0.bind (run row29675Orientation.signs 2 0xb075b0a4)) = box29675_2_gram43_run32 := by decide +kernel

private theorem box29675_2_gram43_run : box29675_2_gram42_left.bind (run row29675Orientation.signs 34 0xb075b0a4b0947082b78150414031b7a0b4a071a0b450ba4087407540b7a6b895b485b185b09471848753a143b0527632b891958194815481438190815081408132808310) = box29675_2_gram43_run32 :=
  run_from_eq row29675Orientation.signs 32 2 0xb075b0a4b0947082b78150414031b7a0b4a071a0b450ba4087407540b7a6b895b485b185b09471848753a143b0527632b891958194815481438190815081408132808310 box29675_2_gram43_run0_eq (box29675_2_gram43_run32_eq)

def box29675_2_gram43 : Tree 12 := .close 34 0xb075b0a4b0947082b78150414031b7a0b4a071a0b450ba4087407540b7a6b895b485b185b09471848753a143b0527632b891958194815481438190815081408132808310
private theorem box29675_2_gram43_checked : box29675_2_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram43_run (by decide +kernel)

private def box29675_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram42_right.bind (run row29675Orientation.signs 29 0xb075b0a4b750b450b7a6b094b781b4a0b0947184b7a07680a470ba4087407540b485b185b094b8914031b895b485b15295819481548143812180))).map Grid.toRows)
private def box29675_2_gram44_run0 : Option (Grid 12) := box29675_2_gram44_run0Rows.map Grid.ofRows
private theorem box29675_2_gram44_run0_eq : (box29675_2_gram42_right.bind (run row29675Orientation.signs 29 0xb075b0a4b750b450b7a6b094b781b4a0b0947184b7a07680a470ba4087407540b485b185b094b8914031b895b485b15295819481548143812180)) = box29675_2_gram44_run0 := by decide +kernel

private theorem box29675_2_gram44_run : box29675_2_gram42_right.bind (run row29675Orientation.signs 29 0xb075b0a4b750b450b7a6b094b781b4a0b0947184b7a07680a470ba4087407540b485b185b094b8914031b895b485b15295819481548143812180) = box29675_2_gram44_run0 :=
  box29675_2_gram44_run0_eq

def box29675_2_gram44 : Tree 12 := .close 29 0xb075b0a4b750b450b7a6b094b781b4a0b0947184b7a07680a470ba4087407540b485b185b094b8914031b895b485b15295819481548143812180
private theorem box29675_2_gram44_checked : box29675_2_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram44_run (by decide +kernel)

def box29675_2_gram42 : Tree 12 := .split 14 0xa4707350ba40754053414031b0947584708243819081508187408310 1 8 (-80771319620439) box29675_2_gram43 box29675_2_gram44
private theorem box29675_2_gram42_checked : box29675_2_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram42_run box29675_2_gram42_left_eq box29675_2_gram42_right_eq box29675_2_gram43_checked box29675_2_gram44_checked

def box29675_2_gram38 : Tree 12 := .split 3 0x435054815081 0 8 (124216608702024) box29675_2_gram39 box29675_2_gram42
private theorem box29675_2_gram38_checked : box29675_2_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box29675_2_gram38_run box29675_2_gram38_left_eq box29675_2_gram38_right_eq box29675_2_gram39_checked box29675_2_gram42_checked

private def box29675_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram37_right.bind (run row29675Orientation.signs 5 0x4350a540b48554815081))).map Grid.toRows)
private def box29675_2_gram45_run0 : Option (Grid 12) := box29675_2_gram45_run0Rows.map Grid.ofRows
private theorem box29675_2_gram45_run0_eq : (box29675_2_gram37_right.bind (run row29675Orientation.signs 5 0x4350a540b48554815081)) = box29675_2_gram45_run0 := by decide +kernel

private theorem box29675_2_gram45_run : box29675_2_gram37_right.bind (run row29675Orientation.signs 5 0x4350a540b48554815081) = box29675_2_gram45_run0 :=
  box29675_2_gram45_run0_eq

private def box29675_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram45_run0 0 0 0 8 (124216608702024) false).map Grid.toRows)
private def box29675_2_gram45_left : Option (Grid 12) := box29675_2_gram45_leftRows.map Grid.ofRows
private theorem box29675_2_gram45_left_eq : splitChild? row29675Orientation.signs box29675_2_gram45_run0 0 0 0 8 (124216608702024) false = box29675_2_gram45_left := by decide +kernel

private def box29675_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram45_run0 0 0 0 8 (124216608702024) true).map Grid.toRows)
private def box29675_2_gram45_right : Option (Grid 12) := box29675_2_gram45_rightRows.map Grid.ofRows
private theorem box29675_2_gram45_right_eq : splitChild? row29675Orientation.signs box29675_2_gram45_run0 0 0 0 8 (124216608702024) true = box29675_2_gram45_right := by decide +kernel

private def box29675_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram45_left.bind (run row29675Orientation.signs 29 0xa5b6a584a874657287a07680a480a470ba40a8408740754060a8b0947584a09370824081403187a0a940a840a8939083a8536532438132808310))).map Grid.toRows)
private def box29675_2_gram46_run0 : Option (Grid 12) := box29675_2_gram46_run0Rows.map Grid.ofRows
private theorem box29675_2_gram46_run0_eq : (box29675_2_gram45_left.bind (run row29675Orientation.signs 29 0xa5b6a584a874657287a07680a480a470ba40a8408740754060a8b0947584a09370824081403187a0a940a840a8939083a8536532438132808310)) = box29675_2_gram46_run0 := by decide +kernel

private theorem box29675_2_gram46_run : box29675_2_gram45_left.bind (run row29675Orientation.signs 29 0xa5b6a584a874657287a07680a480a470ba40a8408740754060a8b0947584a09370824081403187a0a940a840a8939083a8536532438132808310) = box29675_2_gram46_run0 :=
  box29675_2_gram46_run0_eq

def box29675_2_gram46 : Tree 12 := .close 29 0xa5b6a584a874657287a07680a480a470ba40a8408740754060a8b0947584a09370824081403187a0a940a840a8939083a8536532438132808310
private theorem box29675_2_gram46_checked : box29675_2_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram46_run (by decide +kernel)

private def box29675_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram45_right.bind (run row29675Orientation.signs 2 0x70828740))).map Grid.toRows)
private def box29675_2_gram47_run0 : Option (Grid 12) := box29675_2_gram47_run0Rows.map Grid.ofRows
private theorem box29675_2_gram47_run0_eq : (box29675_2_gram45_right.bind (run row29675Orientation.signs 2 0x70828740)) = box29675_2_gram47_run0 := by decide +kernel

private theorem box29675_2_gram47_run : box29675_2_gram45_right.bind (run row29675Orientation.signs 2 0x70828740) = box29675_2_gram47_run0 :=
  box29675_2_gram47_run0_eq

private def box29675_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram47_run0 0 0 1 8 (-68949903311975) false).map Grid.toRows)
private def box29675_2_gram47_left : Option (Grid 12) := box29675_2_gram47_leftRows.map Grid.ofRows
private theorem box29675_2_gram47_left_eq : splitChild? row29675Orientation.signs box29675_2_gram47_run0 0 0 1 8 (-68949903311975) false = box29675_2_gram47_left := by decide +kernel

private def box29675_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram47_run0 0 0 1 8 (-68949903311975) true).map Grid.toRows)
private def box29675_2_gram47_right : Option (Grid 12) := box29675_2_gram47_rightRows.map Grid.ofRows
private theorem box29675_2_gram47_right_eq : splitChild? row29675Orientation.signs box29675_2_gram47_run0 0 0 1 8 (-68949903311975) true = box29675_2_gram47_right := by decide +kernel

private def box29675_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram47_left.bind (run row29675Orientation.signs 18 0xba40a940a540b094a4704031b895b485b1857584b89195815481438190815081a8418310))).map Grid.toRows)
private def box29675_2_gram48_run0 : Option (Grid 12) := box29675_2_gram48_run0Rows.map Grid.ofRows
private theorem box29675_2_gram48_run0_eq : (box29675_2_gram47_left.bind (run row29675Orientation.signs 18 0xba40a940a540b094a4704031b895b485b1857584b89195815481438190815081a8418310)) = box29675_2_gram48_run0 := by decide +kernel

private theorem box29675_2_gram48_run : box29675_2_gram47_left.bind (run row29675Orientation.signs 18 0xba40a940a540b094a4704031b895b485b1857584b89195815481438190815081a8418310) = box29675_2_gram48_run0 :=
  box29675_2_gram48_run0_eq

private def box29675_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram48_run0 0 0 0 8 (129979435998973) false).map Grid.toRows)
private def box29675_2_gram48_left : Option (Grid 12) := box29675_2_gram48_leftRows.map Grid.ofRows
private theorem box29675_2_gram48_left_eq : splitChild? row29675Orientation.signs box29675_2_gram48_run0 0 0 0 8 (129979435998973) false = box29675_2_gram48_left := by decide +kernel

private def box29675_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram48_run0 0 0 0 8 (129979435998973) true).map Grid.toRows)
private def box29675_2_gram48_right : Option (Grid 12) := box29675_2_gram48_rightRows.map Grid.ofRows
private theorem box29675_2_gram48_right_eq : splitChild? row29675Orientation.signs box29675_2_gram48_run0 0 0 0 8 (129979435998973) true = box29675_2_gram48_right := by decide +kernel

private def box29675_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram48_left.bind (run row29675Orientation.signs 32 0x10b5b175b075b0a4b0947584718450847082b78140814031b7a087a075a071a0a470ba50b450a450a5b6b8a6b7a6a185b0947184a893a09390836572653243817680328087408310))).map Grid.toRows)
private def box29675_2_gram49_run0 : Option (Grid 12) := box29675_2_gram49_run0Rows.map Grid.ofRows
private theorem box29675_2_gram49_run0_eq : (box29675_2_gram48_left.bind (run row29675Orientation.signs 32 0x10b5b175b075b0a4b0947584718450847082b78140814031b7a087a075a071a0a470ba50b450a450a5b6b8a6b7a6a185b0947184a893a09390836572653243817680328087408310)) = box29675_2_gram49_run0 := by decide +kernel

private def box29675_2_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram49_run0.bind (run row29675Orientation.signs 4 0x10b5b175b075b0a4))).map Grid.toRows)
private def box29675_2_gram49_run32 : Option (Grid 12) := box29675_2_gram49_run32Rows.map Grid.ofRows
private theorem box29675_2_gram49_run32_eq : (box29675_2_gram49_run0.bind (run row29675Orientation.signs 4 0x10b5b175b075b0a4)) = box29675_2_gram49_run32 := by decide +kernel

private theorem box29675_2_gram49_run : box29675_2_gram48_left.bind (run row29675Orientation.signs 36 0x10b5b175b075b0a4b0947584718450847082b78140814031b7a087a075a071a0a470ba50b450a450a5b6b8a6b7a6a185b0947184a893a09390836572653243817680328087408310) = box29675_2_gram49_run32 :=
  run_from_eq row29675Orientation.signs 32 4 0x10b5b175b075b0a4b0947584718450847082b78140814031b7a087a075a071a0a470ba50b450a450a5b6b8a6b7a6a185b0947184a893a09390836572653243817680328087408310 box29675_2_gram49_run0_eq (box29675_2_gram49_run32_eq)

def box29675_2_gram49 : Tree 12 := .close 36 0x10b5b175b075b0a4b0947584718450847082b78140814031b7a087a075a071a0a470ba50b450a450a5b6b8a6b7a6a185b0947184a893a09390836572653243817680328087408310
private theorem box29675_2_gram49_checked : box29675_2_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram48_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram49_run (by decide +kernel)

private def box29675_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram48_right.bind (run row29675Orientation.signs 32 0x10b5b175b075b0a4b094b781b7a075a0b450ba40a5b6b7a6b094657276814031b4a0a47087407540b09471846183708265324381908150813280618087408310))).map Grid.toRows)
private def box29675_2_gram50_run0 : Option (Grid 12) := box29675_2_gram50_run0Rows.map Grid.ofRows
private theorem box29675_2_gram50_run0_eq : (box29675_2_gram48_right.bind (run row29675Orientation.signs 32 0x10b5b175b075b0a4b094b781b7a075a0b450ba40a5b6b7a6b094657276814031b4a0a47087407540b09471846183708265324381908150813280618087408310)) = box29675_2_gram50_run0 := by decide +kernel

private theorem box29675_2_gram50_run : box29675_2_gram48_right.bind (run row29675Orientation.signs 32 0x10b5b175b075b0a4b094b781b7a075a0b450ba40a5b6b7a6b094657276814031b4a0a47087407540b09471846183708265324381908150813280618087408310) = box29675_2_gram50_run0 :=
  box29675_2_gram50_run0_eq

def box29675_2_gram50 : Tree 12 := .close 32 0x10b5b175b075b0a4b094b781b7a075a0b450ba40a5b6b7a6b094657276814031b4a0a47087407540b09471846183708265324381908150813280618087408310
private theorem box29675_2_gram50_checked : box29675_2_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram48_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram50_run (by decide +kernel)

def box29675_2_gram48 : Tree 12 := .split 18 0xba40a940a540b094a4704031b895b485b1857584b89195815481438190815081a8418310 0 8 (129979435998973) box29675_2_gram49 box29675_2_gram50
private theorem box29675_2_gram48_checked : box29675_2_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram47_left = true :=
  Tree.checkToFrom_split_eq box29675_2_gram48_run box29675_2_gram48_left_eq box29675_2_gram48_right_eq box29675_2_gram49_checked box29675_2_gram50_checked

private def box29675_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram47_right.bind (run row29675Orientation.signs 16 0xa841a150a54075404031a4704350b485534140314350b8959581548143815081))).map Grid.toRows)
private def box29675_2_gram51_run0 : Option (Grid 12) := box29675_2_gram51_run0Rows.map Grid.ofRows
private theorem box29675_2_gram51_run0_eq : (box29675_2_gram47_right.bind (run row29675Orientation.signs 16 0xa841a150a54075404031a4704350b485534140314350b8959581548143815081)) = box29675_2_gram51_run0 := by decide +kernel

private theorem box29675_2_gram51_run : box29675_2_gram47_right.bind (run row29675Orientation.signs 16 0xa841a150a54075404031a4704350b485534140314350b8959581548143815081) = box29675_2_gram51_run0 :=
  box29675_2_gram51_run0_eq

private def box29675_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram51_run0 0 0 0 8 (129979435998973) false).map Grid.toRows)
private def box29675_2_gram51_left : Option (Grid 12) := box29675_2_gram51_leftRows.map Grid.ofRows
private theorem box29675_2_gram51_left_eq : splitChild? row29675Orientation.signs box29675_2_gram51_run0 0 0 0 8 (129979435998973) false = box29675_2_gram51_left := by decide +kernel

private def box29675_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram51_run0 0 0 0 8 (129979435998973) true).map Grid.toRows)
private def box29675_2_gram51_right : Option (Grid 12) := box29675_2_gram51_rightRows.map Grid.ofRows
private theorem box29675_2_gram51_right_eq : splitChild? row29675Orientation.signs box29675_2_gram51_run0 0 0 0 8 (129979435998973) true = box29675_2_gram51_right := by decide +kernel

private def box29675_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram51_left.bind (run row29675Orientation.signs 6 0xa480a470a084a89340818310))).map Grid.toRows)
private def box29675_2_gram52_run0 : Option (Grid 12) := box29675_2_gram52_run0Rows.map Grid.ofRows
private theorem box29675_2_gram52_run0_eq : (box29675_2_gram51_left.bind (run row29675Orientation.signs 6 0xa480a470a084a89340818310)) = box29675_2_gram52_run0 := by decide +kernel

private theorem box29675_2_gram52_run : box29675_2_gram51_left.bind (run row29675Orientation.signs 6 0xa480a470a084a89340818310) = box29675_2_gram52_run0 :=
  box29675_2_gram52_run0_eq

def box29675_2_gram52 : Tree 12 := .close 6 0xa480a470a084a89340818310
private theorem box29675_2_gram52_checked : box29675_2_gram52.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram51_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram52_run (by decide +kernel)

private def box29675_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram51_right.bind (run row29675Orientation.signs 32 0x50b7b097b7a6b0a490a4ba94b094758497a37653708273526532a981a4814081a8415341403187a0a4707350ba409740754063a8b09497a3a893a0939083a1437082735243819081508163803280a84087408310))).map Grid.toRows)
private def box29675_2_gram53_run0 : Option (Grid 12) := box29675_2_gram53_run0Rows.map Grid.ofRows
private theorem box29675_2_gram53_run0_eq : (box29675_2_gram51_right.bind (run row29675Orientation.signs 32 0x50b7b097b7a6b0a490a4ba94b094758497a37653708273526532a981a4814081a8415341403187a0a4707350ba409740754063a8b09497a3a893a0939083a1437082735243819081508163803280a84087408310)) = box29675_2_gram53_run0 := by decide +kernel

private def box29675_2_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram53_run0.bind (run row29675Orientation.signs 10 0x50b7b097b7a6b0a490a4ba94b094758497a37653))).map Grid.toRows)
private def box29675_2_gram53_run32 : Option (Grid 12) := box29675_2_gram53_run32Rows.map Grid.ofRows
private theorem box29675_2_gram53_run32_eq : (box29675_2_gram53_run0.bind (run row29675Orientation.signs 10 0x50b7b097b7a6b0a490a4ba94b094758497a37653)) = box29675_2_gram53_run32 := by decide +kernel

private theorem box29675_2_gram53_run : box29675_2_gram51_right.bind (run row29675Orientation.signs 42 0x50b7b097b7a6b0a490a4ba94b094758497a37653708273526532a981a4814081a8415341403187a0a4707350ba409740754063a8b09497a3a893a0939083a1437082735243819081508163803280a84087408310) = box29675_2_gram53_run32 :=
  run_from_eq row29675Orientation.signs 32 10 0x50b7b097b7a6b0a490a4ba94b094758497a37653708273526532a981a4814081a8415341403187a0a4707350ba409740754063a8b09497a3a893a0939083a1437082735243819081508163803280a84087408310 box29675_2_gram53_run0_eq (box29675_2_gram53_run32_eq)

def box29675_2_gram53 : Tree 12 := .close 42 0x50b7b097b7a6b0a490a4ba94b094758497a37653708273526532a981a4814081a8415341403187a0a4707350ba409740754063a8b09497a3a893a0939083a1437082735243819081508163803280a84087408310
private theorem box29675_2_gram53_checked : box29675_2_gram53.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram51_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram53_run (by decide +kernel)

def box29675_2_gram51 : Tree 12 := .split 16 0xa841a150a54075404031a4704350b485534140314350b8959581548143815081 0 8 (129979435998973) box29675_2_gram52 box29675_2_gram53
private theorem box29675_2_gram51_checked : box29675_2_gram51.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram47_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram51_run box29675_2_gram51_left_eq box29675_2_gram51_right_eq box29675_2_gram52_checked box29675_2_gram53_checked

def box29675_2_gram47 : Tree 12 := .split 2 0x70828740 1 8 (-68949903311975) box29675_2_gram48 box29675_2_gram51
private theorem box29675_2_gram47_checked : box29675_2_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram45_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram47_run box29675_2_gram47_left_eq box29675_2_gram47_right_eq box29675_2_gram48_checked box29675_2_gram51_checked

def box29675_2_gram45 : Tree 12 := .split 5 0x4350a540b48554815081 0 8 (124216608702024) box29675_2_gram46 box29675_2_gram47
private theorem box29675_2_gram45_checked : box29675_2_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram37_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram45_run box29675_2_gram45_left_eq box29675_2_gram45_right_eq box29675_2_gram46_checked box29675_2_gram47_checked

def box29675_2_gram37 : Tree 12 := .split 1 0x6082 1 8 (-74860611466207) box29675_2_gram38 box29675_2_gram45
private theorem box29675_2_gram37_checked : box29675_2_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram36_left = true :=
  Tree.checkToFrom_split_eq box29675_2_gram37_run box29675_2_gram37_left_eq box29675_2_gram37_right_eq box29675_2_gram38_checked box29675_2_gram45_checked

private def box29675_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram36_right.bind (run row29675Orientation.signs 15 0x71a0a150a570a47040314350a5407540b094758471847082908150818740))).map Grid.toRows)
private def box29675_2_gram54_run0 : Option (Grid 12) := box29675_2_gram54_run0Rows.map Grid.ofRows
private theorem box29675_2_gram54_run0_eq : (box29675_2_gram36_right.bind (run row29675Orientation.signs 15 0x71a0a150a570a47040314350a5407540b094758471847082908150818740)) = box29675_2_gram54_run0 := by decide +kernel

private theorem box29675_2_gram54_run : box29675_2_gram36_right.bind (run row29675Orientation.signs 15 0x71a0a150a570a47040314350a5407540b094758471847082908150818740) = box29675_2_gram54_run0 :=
  box29675_2_gram54_run0_eq

private def box29675_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram54_run0 0 0 1 8 (-74860611466207) false).map Grid.toRows)
private def box29675_2_gram54_left : Option (Grid 12) := box29675_2_gram54_leftRows.map Grid.ofRows
private theorem box29675_2_gram54_left_eq : splitChild? row29675Orientation.signs box29675_2_gram54_run0 0 0 1 8 (-74860611466207) false = box29675_2_gram54_left := by decide +kernel

private def box29675_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram54_run0 0 0 1 8 (-74860611466207) true).map Grid.toRows)
private def box29675_2_gram54_right : Option (Grid 12) := box29675_2_gram54_rightRows.map Grid.ofRows
private theorem box29675_2_gram54_right_eq : splitChild? row29675Orientation.signs box29675_2_gram54_run0 0 0 1 8 (-74860611466207) true = box29675_2_gram54_right := by decide +kernel

private def box29675_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram54_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_2_gram55_run0 : Option (Grid 12) := box29675_2_gram55_run0Rows.map Grid.ofRows
private theorem box29675_2_gram55_run0_eq : (box29675_2_gram54_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_2_gram55_run0 := by decide +kernel

private theorem box29675_2_gram55_run : box29675_2_gram54_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_2_gram55_run0 :=
  box29675_2_gram55_run0_eq

def box29675_2_gram55 : Tree 12 := .close 1 0x8210
private theorem box29675_2_gram55_checked : box29675_2_gram55.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram54_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram55_run (by decide +kernel)

private def box29675_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram54_right.bind (run row29675Orientation.signs 32 0xa0b5b075b7a4ba94b094a58475849074708297a187a194a140a1a891a981a481a8418741a54171a0a470ba40b7a6a184763240a1a891a941a17073503250a150ba40a5407540b48554815081a841a810))).map Grid.toRows)
private def box29675_2_gram56_run0 : Option (Grid 12) := box29675_2_gram56_run0Rows.map Grid.ofRows
private theorem box29675_2_gram56_run0_eq : (box29675_2_gram54_right.bind (run row29675Orientation.signs 32 0xa0b5b075b7a4ba94b094a58475849074708297a187a194a140a1a891a981a481a8418741a54171a0a470ba40b7a6a184763240a1a891a941a17073503250a150ba40a5407540b48554815081a841a810)) = box29675_2_gram56_run0 := by decide +kernel

private def box29675_2_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram56_run0.bind (run row29675Orientation.signs 8 0xa0b5b075b7a4ba94b094a58475849074))).map Grid.toRows)
private def box29675_2_gram56_run32 : Option (Grid 12) := box29675_2_gram56_run32Rows.map Grid.ofRows
private theorem box29675_2_gram56_run32_eq : (box29675_2_gram56_run0.bind (run row29675Orientation.signs 8 0xa0b5b075b7a4ba94b094a58475849074)) = box29675_2_gram56_run32 := by decide +kernel

private theorem box29675_2_gram56_run : box29675_2_gram54_right.bind (run row29675Orientation.signs 40 0xa0b5b075b7a4ba94b094a58475849074708297a187a194a140a1a891a981a481a8418741a54171a0a470ba40b7a6a184763240a1a891a941a17073503250a150ba40a5407540b48554815081a841a810) = box29675_2_gram56_run32 :=
  run_from_eq row29675Orientation.signs 32 8 0xa0b5b075b7a4ba94b094a58475849074708297a187a194a140a1a891a981a481a8418741a54171a0a470ba40b7a6a184763240a1a891a941a17073503250a150ba40a5407540b48554815081a841a810 box29675_2_gram56_run0_eq (box29675_2_gram56_run32_eq)

def box29675_2_gram56 : Tree 12 := .close 40 0xa0b5b075b7a4ba94b094a58475849074708297a187a194a140a1a891a981a481a8418741a54171a0a470ba40b7a6a184763240a1a891a941a17073503250a150ba40a5407540b48554815081a841a810
private theorem box29675_2_gram56_checked : box29675_2_gram56.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram54_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram56_run (by decide +kernel)

def box29675_2_gram54 : Tree 12 := .split 15 0x71a0a150a570a47040314350a5407540b094758471847082908150818740 1 8 (-74860611466207) box29675_2_gram55 box29675_2_gram56
private theorem box29675_2_gram54_checked : box29675_2_gram54.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram36_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram54_run box29675_2_gram54_left_eq box29675_2_gram54_right_eq box29675_2_gram55_checked box29675_2_gram56_checked

def box29675_2_gram36 : Tree 12 := .split 3 0x9541b4854381 0 8 (135742263295922) box29675_2_gram37 box29675_2_gram54
private theorem box29675_2_gram36_checked : box29675_2_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram36_run box29675_2_gram36_left_eq box29675_2_gram36_right_eq box29675_2_gram37_checked box29675_2_gram54_checked

def box29675_2_gram28 : Tree 12 := .split 0 0x0 1 8 (-86682027774671) box29675_2_gram29 box29675_2_gram36
private theorem box29675_2_gram28_checked : box29675_2_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box29675_2_gram28_run box29675_2_gram28_left_eq box29675_2_gram28_right_eq box29675_2_gram29_checked box29675_2_gram36_checked

private def box29675_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram27_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_2_gram57_run0 : Option (Grid 12) := box29675_2_gram57_run0Rows.map Grid.ofRows
private theorem box29675_2_gram57_run0_eq : (box29675_2_gram27_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_2_gram57_run0 := by decide +kernel

private theorem box29675_2_gram57_run : box29675_2_gram27_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_2_gram57_run0 :=
  box29675_2_gram57_run0_eq

def box29675_2_gram57 : Tree 12 := .close 1 0x8210
private theorem box29675_2_gram57_checked : box29675_2_gram57.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram57_run (by decide +kernel)

def box29675_2_gram27 : Tree 12 := .split 5 0xa541a1747184b8915481 0 8 (158793572483719) box29675_2_gram28 box29675_2_gram57
private theorem box29675_2_gram27_checked : box29675_2_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box29675_2_gram27_run box29675_2_gram27_left_eq box29675_2_gram27_right_eq box29675_2_gram28_checked box29675_2_gram57_checked

private def box29675_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram26_right.bind (run row29675Orientation.signs 19 0xb48581548054b8915481b18581545481b895958181545481a574815454819541758481545481))).map Grid.toRows)
private def box29675_2_gram58_run0 : Option (Grid 12) := box29675_2_gram58_run0Rows.map Grid.ofRows
private theorem box29675_2_gram58_run0_eq : (box29675_2_gram26_right.bind (run row29675Orientation.signs 19 0xb48581548054b8915481b18581545481b895958181545481a574815454819541758481545481)) = box29675_2_gram58_run0 := by decide +kernel

private theorem box29675_2_gram58_run : box29675_2_gram26_right.bind (run row29675Orientation.signs 19 0xb48581548054b8915481b18581545481b895958181545481a574815454819541758481545481) = box29675_2_gram58_run0 :=
  box29675_2_gram58_run0_eq

private def box29675_2_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram58_run0 0 0 0 8 (146106216335275) false).map Grid.toRows)
private def box29675_2_gram58_left : Option (Grid 12) := box29675_2_gram58_leftRows.map Grid.ofRows
private theorem box29675_2_gram58_left_eq : splitChild? row29675Orientation.signs box29675_2_gram58_run0 0 0 0 8 (146106216335275) false = box29675_2_gram58_left := by decide +kernel

private def box29675_2_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram58_run0 0 0 0 8 (146106216335275) true).map Grid.toRows)
private def box29675_2_gram58_right : Option (Grid 12) := box29675_2_gram58_rightRows.map Grid.ofRows
private theorem box29675_2_gram58_right_eq : splitChild? row29675Orientation.signs box29675_2_gram58_run0 0 0 0 8 (146106216335275) true = box29675_2_gram58_right := by decide +kernel

private def box29675_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram58_left.bind (run row29675Orientation.signs 12 0xb485b891b185a540b8959581438150818154548181545481))).map Grid.toRows)
private def box29675_2_gram59_run0 : Option (Grid 12) := box29675_2_gram59_run0Rows.map Grid.ofRows
private theorem box29675_2_gram59_run0_eq : (box29675_2_gram58_left.bind (run row29675Orientation.signs 12 0xb485b891b185a540b8959581438150818154548181545481)) = box29675_2_gram59_run0 := by decide +kernel

private theorem box29675_2_gram59_run : box29675_2_gram58_left.bind (run row29675Orientation.signs 12 0xb485b891b185a540b8959581438150818154548181545481) = box29675_2_gram59_run0 :=
  box29675_2_gram59_run0_eq

private def box29675_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram59_run0 0 0 0 8 (129398585221700) false).map Grid.toRows)
private def box29675_2_gram59_left : Option (Grid 12) := box29675_2_gram59_leftRows.map Grid.ofRows
private theorem box29675_2_gram59_left_eq : splitChild? row29675Orientation.signs box29675_2_gram59_run0 0 0 0 8 (129398585221700) false = box29675_2_gram59_left := by decide +kernel

private def box29675_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram59_run0 0 0 0 8 (129398585221700) true).map Grid.toRows)
private def box29675_2_gram59_right : Option (Grid 12) := box29675_2_gram59_rightRows.map Grid.ofRows
private theorem box29675_2_gram59_right_eq : splitChild? row29675Orientation.signs box29675_2_gram59_run0 0 0 0 8 (129398585221700) true = box29675_2_gram59_right := by decide +kernel

private def box29675_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram59_left.bind (run row29675Orientation.signs 10 0xa074708287a0a480a094a8939083a85340818310))).map Grid.toRows)
private def box29675_2_gram60_run0 : Option (Grid 12) := box29675_2_gram60_run0Rows.map Grid.ofRows
private theorem box29675_2_gram60_run0_eq : (box29675_2_gram59_left.bind (run row29675Orientation.signs 10 0xa074708287a0a480a094a8939083a85340818310)) = box29675_2_gram60_run0 := by decide +kernel

private theorem box29675_2_gram60_run : box29675_2_gram59_left.bind (run row29675Orientation.signs 10 0xa074708287a0a480a094a8939083a85340818310) = box29675_2_gram60_run0 :=
  box29675_2_gram60_run0_eq

def box29675_2_gram60 : Tree 12 := .close 10 0xa074708287a0a480a094a8939083a85340818310
private theorem box29675_2_gram60_checked : box29675_2_gram60.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram59_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram60_run (by decide +kernel)

private def box29675_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram59_right.bind (run row29675Orientation.signs 32 0xb76276b0b750b25050b7b2a660b5b075b0a4b094a2536572b470a470ba407540b0a7b7a690a4b09476324031a470b750735043503250ba40754090a4b094b75453414031a470435075407082908150818740))).map Grid.toRows)
private def box29675_2_gram61_run0 : Option (Grid 12) := box29675_2_gram61_run0Rows.map Grid.ofRows
private theorem box29675_2_gram61_run0_eq : (box29675_2_gram59_right.bind (run row29675Orientation.signs 32 0xb76276b0b750b25050b7b2a660b5b075b0a4b094a2536572b470a470ba407540b0a7b7a690a4b09476324031a470b750735043503250ba40754090a4b094b75453414031a470435075407082908150818740)) = box29675_2_gram61_run0 := by decide +kernel

private def box29675_2_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram61_run0.bind (run row29675Orientation.signs 9 0xb76276b0b750b25050b7b2a660b5b075b0a4))).map Grid.toRows)
private def box29675_2_gram61_run32 : Option (Grid 12) := box29675_2_gram61_run32Rows.map Grid.ofRows
private theorem box29675_2_gram61_run32_eq : (box29675_2_gram61_run0.bind (run row29675Orientation.signs 9 0xb76276b0b750b25050b7b2a660b5b075b0a4)) = box29675_2_gram61_run32 := by decide +kernel

private theorem box29675_2_gram61_run : box29675_2_gram59_right.bind (run row29675Orientation.signs 41 0xb76276b0b750b25050b7b2a660b5b075b0a4b094a2536572b470a470ba407540b0a7b7a690a4b09476324031a470b750735043503250ba40754090a4b094b75453414031a470435075407082908150818740) = box29675_2_gram61_run32 :=
  run_from_eq row29675Orientation.signs 32 9 0xb76276b0b750b25050b7b2a660b5b075b0a4b094a2536572b470a470ba407540b0a7b7a690a4b09476324031a470b750735043503250ba40754090a4b094b75453414031a470435075407082908150818740 box29675_2_gram61_run0_eq (box29675_2_gram61_run32_eq)

def box29675_2_gram61 : Tree 12 := .close 41 0xb76276b0b750b25050b7b2a660b5b075b0a4b094a2536572b470a470ba407540b0a7b7a690a4b09476324031a470b750735043503250ba40754090a4b094b75453414031a470435075407082908150818740
private theorem box29675_2_gram61_checked : box29675_2_gram61.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram59_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram61_run (by decide +kernel)

def box29675_2_gram59 : Tree 12 := .split 12 0xb485b891b185a540b8959581438150818154548181545481 0 8 (129398585221700) box29675_2_gram60 box29675_2_gram61
private theorem box29675_2_gram59_checked : box29675_2_gram59.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram58_left = true :=
  Tree.checkToFrom_split_eq box29675_2_gram59_run box29675_2_gram59_left_eq box29675_2_gram59_right_eq box29675_2_gram60_checked box29675_2_gram61_checked

private def box29675_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram58_right.bind (run row29675Orientation.signs 11 0xb4a0a470b450b0947082908150814081803187408310))).map Grid.toRows)
private def box29675_2_gram62_run0 : Option (Grid 12) := box29675_2_gram62_run0Rows.map Grid.ofRows
private theorem box29675_2_gram62_run0_eq : (box29675_2_gram58_right.bind (run row29675Orientation.signs 11 0xb4a0a470b450b0947082908150814081803187408310)) = box29675_2_gram62_run0 := by decide +kernel

private theorem box29675_2_gram62_run : box29675_2_gram58_right.bind (run row29675Orientation.signs 11 0xb4a0a470b450b0947082908150814081803187408310) = box29675_2_gram62_run0 :=
  box29675_2_gram62_run0_eq

def box29675_2_gram62 : Tree 12 := .close 11 0xb4a0a470b450b0947082908150814081803187408310
private theorem box29675_2_gram62_checked : box29675_2_gram62.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram58_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram62_run (by decide +kernel)

def box29675_2_gram58 : Tree 12 := .split 19 0xb48581548054b8915481b18581545481b895958181545481a574815454819541758481545481 0 8 (146106216335275) box29675_2_gram59 box29675_2_gram62
private theorem box29675_2_gram58_checked : box29675_2_gram58.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram58_run box29675_2_gram58_left_eq box29675_2_gram58_right_eq box29675_2_gram59_checked box29675_2_gram62_checked

def box29675_2_gram26 : Tree 12 := .split 1 0x8740 1 8 (-63039195157743) box29675_2_gram27 box29675_2_gram58
theorem box29675_2_gram26_checked : box29675_2_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram26_run box29675_2_gram26_left_eq box29675_2_gram26_right_eq box29675_2_gram27_checked box29675_2_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
