module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

/-! # Gram checks for row 27688 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram18_right.bind (run row27688Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27688_15_gram98_run0 : Option (Grid 12) := box27688_15_gram98_run0Rows.map Grid.ofRows
private theorem box27688_15_gram98_run0_eq : (box27688_15_gram18_right.bind (run row27688Orientation.signs 1 0xa387)) = box27688_15_gram98_run0 := by decide +kernel

private theorem box27688_15_gram98_run : box27688_15_gram18_right.bind (run row27688Orientation.signs 1 0xa387) = box27688_15_gram98_run0 :=
  box27688_15_gram98_run0_eq

private def box27688_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram98_run0 0 0 1 7 (-93977199178330) false).map Grid.toRows)
private def box27688_15_gram98_left : Option (Grid 12) := box27688_15_gram98_leftRows.map Grid.ofRows
private theorem box27688_15_gram98_left_eq : splitChild? row27688Orientation.signs box27688_15_gram98_run0 0 0 1 7 (-93977199178330) false = box27688_15_gram98_left := by decide +kernel

private def box27688_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram98_run0 0 0 1 7 (-93977199178330) true).map Grid.toRows)
private def box27688_15_gram98_right : Option (Grid 12) := box27688_15_gram98_rightRows.map Grid.ofRows
private theorem box27688_15_gram98_right_eq : splitChild? row27688Orientation.signs box27688_15_gram98_run0 0 0 1 7 (-93977199178330) true = box27688_15_gram98_right := by decide +kernel

private def box27688_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram98_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531))).map Grid.toRows)
private def box27688_15_gram99_run0 : Option (Grid 12) := box27688_15_gram99_run0Rows.map Grid.ofRows
private theorem box27688_15_gram99_run0_eq : (box27688_15_gram98_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531)) = box27688_15_gram99_run0 := by decide +kernel

private theorem box27688_15_gram99_run : box27688_15_gram98_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531) = box27688_15_gram99_run0 :=
  box27688_15_gram99_run0_eq

def box27688_15_gram99 : Tree 12 := .close 9 0x73a575a375212130321052a3217332717531
private theorem box27688_15_gram99_checked : box27688_15_gram99.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram99_run (by decide +kernel)

private def box27688_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram98_right.bind (run row27688Orientation.signs 4 0x5084807375417031))).map Grid.toRows)
private def box27688_15_gram100_run0 : Option (Grid 12) := box27688_15_gram100_run0Rows.map Grid.ofRows
private theorem box27688_15_gram100_run0_eq : (box27688_15_gram98_right.bind (run row27688Orientation.signs 4 0x5084807375417031)) = box27688_15_gram100_run0 := by decide +kernel

private theorem box27688_15_gram100_run : box27688_15_gram98_right.bind (run row27688Orientation.signs 4 0x5084807375417031) = box27688_15_gram100_run0 :=
  box27688_15_gram100_run0_eq

private def box27688_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram100_run0 0 0 3 7 (85995434658944) false).map Grid.toRows)
private def box27688_15_gram100_left : Option (Grid 12) := box27688_15_gram100_leftRows.map Grid.ofRows
private theorem box27688_15_gram100_left_eq : splitChild? row27688Orientation.signs box27688_15_gram100_run0 0 0 3 7 (85995434658944) false = box27688_15_gram100_left := by decide +kernel

private def box27688_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram100_run0 0 0 3 7 (85995434658944) true).map Grid.toRows)
private def box27688_15_gram100_right : Option (Grid 12) := box27688_15_gram100_rightRows.map Grid.ofRows
private theorem box27688_15_gram100_right_eq : splitChild? row27688Orientation.signs box27688_15_gram100_run0 0 0 3 7 (85995434658944) true = box27688_15_gram100_right := by decide +kernel

private def box27688_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram100_left.bind (run row27688Orientation.signs 7 0x75a3537175a35371b5a7a38775a3))).map Grid.toRows)
private def box27688_15_gram101_run0 : Option (Grid 12) := box27688_15_gram101_run0Rows.map Grid.ofRows
private theorem box27688_15_gram101_run0_eq : (box27688_15_gram100_left.bind (run row27688Orientation.signs 7 0x75a3537175a35371b5a7a38775a3)) = box27688_15_gram101_run0 := by decide +kernel

private theorem box27688_15_gram101_run : box27688_15_gram100_left.bind (run row27688Orientation.signs 7 0x75a3537175a35371b5a7a38775a3) = box27688_15_gram101_run0 :=
  box27688_15_gram101_run0_eq

private def box27688_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram101_run0 0 0 1 7 (-83293727974209) false).map Grid.toRows)
private def box27688_15_gram101_left : Option (Grid 12) := box27688_15_gram101_leftRows.map Grid.ofRows
private theorem box27688_15_gram101_left_eq : splitChild? row27688Orientation.signs box27688_15_gram101_run0 0 0 1 7 (-83293727974209) false = box27688_15_gram101_left := by decide +kernel

private def box27688_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram101_run0 0 0 1 7 (-83293727974209) true).map Grid.toRows)
private def box27688_15_gram101_right : Option (Grid 12) := box27688_15_gram101_rightRows.map Grid.ofRows
private theorem box27688_15_gram101_right_eq : splitChild? row27688Orientation.signs box27688_15_gram101_run0 0 0 1 7 (-83293727974209) true = box27688_15_gram101_right := by decide +kernel

private def box27688_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram101_left.bind (run row27688Orientation.signs 12 0xa375758373a885a753a7a38773a5a37575a3537173517531))).map Grid.toRows)
private def box27688_15_gram102_run0 : Option (Grid 12) := box27688_15_gram102_run0Rows.map Grid.ofRows
private theorem box27688_15_gram102_run0_eq : (box27688_15_gram101_left.bind (run row27688Orientation.signs 12 0xa375758373a885a753a7a38773a5a37575a3537173517531)) = box27688_15_gram102_run0 := by decide +kernel

private theorem box27688_15_gram102_run : box27688_15_gram101_left.bind (run row27688Orientation.signs 12 0xa375758373a885a753a7a38773a5a37575a3537173517531) = box27688_15_gram102_run0 :=
  box27688_15_gram102_run0_eq

def box27688_15_gram102 : Tree 12 := .close 12 0xa375758373a885a753a7a38773a5a37575a3537173517531
private theorem box27688_15_gram102_checked : box27688_15_gram102.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram101_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram102_run (by decide +kernel)

private def box27688_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram101_right.bind (run row27688Orientation.signs 4 0x7051503175a35371))).map Grid.toRows)
private def box27688_15_gram103_run0 : Option (Grid 12) := box27688_15_gram103_run0Rows.map Grid.ofRows
private theorem box27688_15_gram103_run0_eq : (box27688_15_gram101_right.bind (run row27688Orientation.signs 4 0x7051503175a35371)) = box27688_15_gram103_run0 := by decide +kernel

private theorem box27688_15_gram103_run : box27688_15_gram101_right.bind (run row27688Orientation.signs 4 0x7051503175a35371) = box27688_15_gram103_run0 :=
  box27688_15_gram103_run0_eq

private def box27688_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram103_run0 0 0 3 7 (76642257541387) false).map Grid.toRows)
private def box27688_15_gram103_left : Option (Grid 12) := box27688_15_gram103_leftRows.map Grid.ofRows
private theorem box27688_15_gram103_left_eq : splitChild? row27688Orientation.signs box27688_15_gram103_run0 0 0 3 7 (76642257541387) false = box27688_15_gram103_left := by decide +kernel

private def box27688_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram103_run0 0 0 3 7 (76642257541387) true).map Grid.toRows)
private def box27688_15_gram103_right : Option (Grid 12) := box27688_15_gram103_rightRows.map Grid.ofRows
private theorem box27688_15_gram103_right_eq : splitChild? row27688Orientation.signs box27688_15_gram103_run0 0 0 3 7 (76642257541387) true = box27688_15_gram103_right := by decide +kernel

private def box27688_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram103_left.bind (run row27688Orientation.signs 12 0x52b6b265b5a3b273527353713270b3a7a387b3a575a37031))).map Grid.toRows)
private def box27688_15_gram104_run0 : Option (Grid 12) := box27688_15_gram104_run0Rows.map Grid.ofRows
private theorem box27688_15_gram104_run0_eq : (box27688_15_gram103_left.bind (run row27688Orientation.signs 12 0x52b6b265b5a3b273527353713270b3a7a387b3a575a37031)) = box27688_15_gram104_run0 := by decide +kernel

private theorem box27688_15_gram104_run : box27688_15_gram103_left.bind (run row27688Orientation.signs 12 0x52b6b265b5a3b273527353713270b3a7a387b3a575a37031) = box27688_15_gram104_run0 :=
  box27688_15_gram104_run0_eq

def box27688_15_gram104 : Tree 12 := .close 12 0x52b6b265b5a3b273527353713270b3a7a387b3a575a37031
private theorem box27688_15_gram104_checked : box27688_15_gram104.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram103_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram104_run (by decide +kernel)

private def box27688_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram103_right.bind (run row27688Orientation.signs 8 0x52b6b5a3b27352733270b3a7a387b3a5))).map Grid.toRows)
private def box27688_15_gram105_run0 : Option (Grid 12) := box27688_15_gram105_run0Rows.map Grid.ofRows
private theorem box27688_15_gram105_run0_eq : (box27688_15_gram103_right.bind (run row27688Orientation.signs 8 0x52b6b5a3b27352733270b3a7a387b3a5)) = box27688_15_gram105_run0 := by decide +kernel

private theorem box27688_15_gram105_run : box27688_15_gram103_right.bind (run row27688Orientation.signs 8 0x52b6b5a3b27352733270b3a7a387b3a5) = box27688_15_gram105_run0 :=
  box27688_15_gram105_run0_eq

def box27688_15_gram105 : Tree 12 := .close 8 0x52b6b5a3b27352733270b3a7a387b3a5
private theorem box27688_15_gram105_checked : box27688_15_gram105.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram103_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram105_run (by decide +kernel)

def box27688_15_gram103 : Tree 12 := .split 4 0x7051503175a35371 3 7 (76642257541387) box27688_15_gram104 box27688_15_gram105
private theorem box27688_15_gram103_checked : box27688_15_gram103.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram101_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram103_run box27688_15_gram103_left_eq box27688_15_gram103_right_eq box27688_15_gram104_checked box27688_15_gram105_checked

def box27688_15_gram101 : Tree 12 := .split 7 0x75a3537175a35371b5a7a38775a3 1 7 (-83293727974209) box27688_15_gram102 box27688_15_gram103
private theorem box27688_15_gram101_checked : box27688_15_gram101.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram100_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram101_run box27688_15_gram101_left_eq box27688_15_gram101_right_eq box27688_15_gram102_checked box27688_15_gram103_checked

private def box27688_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram100_right.bind (run row27688Orientation.signs 4 0x706575a375837531))).map Grid.toRows)
private def box27688_15_gram106_run0 : Option (Grid 12) := box27688_15_gram106_run0Rows.map Grid.ofRows
private theorem box27688_15_gram106_run0_eq : (box27688_15_gram100_right.bind (run row27688Orientation.signs 4 0x706575a375837531)) = box27688_15_gram106_run0 := by decide +kernel

private theorem box27688_15_gram106_run : box27688_15_gram100_right.bind (run row27688Orientation.signs 4 0x706575a375837531) = box27688_15_gram106_run0 :=
  box27688_15_gram106_run0_eq

def box27688_15_gram106 : Tree 12 := .close 4 0x706575a375837531
private theorem box27688_15_gram106_checked : box27688_15_gram106.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram100_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram106_run (by decide +kernel)

def box27688_15_gram100 : Tree 12 := .split 4 0x5084807375417031 3 7 (85995434658944) box27688_15_gram101 box27688_15_gram106
private theorem box27688_15_gram100_checked : box27688_15_gram100.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram98_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram100_run box27688_15_gram100_left_eq box27688_15_gram100_right_eq box27688_15_gram101_checked box27688_15_gram106_checked

def box27688_15_gram98 : Tree 12 := .split 1 0xa387 1 7 (-93977199178330) box27688_15_gram99 box27688_15_gram100
theorem box27688_15_gram98_checked : box27688_15_gram98.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram98_run box27688_15_gram98_left_eq box27688_15_gram98_right_eq box27688_15_gram99_checked box27688_15_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
