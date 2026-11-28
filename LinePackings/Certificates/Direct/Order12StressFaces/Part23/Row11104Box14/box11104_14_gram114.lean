module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

/-! # Gram checks for row 11104 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram0_right.bind (run row11104Orientation.signs 6 0x321021303210213043613261))).map Grid.toRows)
private def box11104_14_gram114_run0 : Option (Grid 12) := box11104_14_gram114_run0Rows.map Grid.ofRows
private theorem box11104_14_gram114_run0_eq : (box11104_14_gram0_right.bind (run row11104Orientation.signs 6 0x321021303210213043613261)) = box11104_14_gram114_run0 := by decide +kernel

private theorem box11104_14_gram114_run : box11104_14_gram0_right.bind (run row11104Orientation.signs 6 0x321021303210213043613261) = box11104_14_gram114_run0 :=
  box11104_14_gram114_run0_eq

private def box11104_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram114_run0 0 0 3 4 (57871956314559) false).map Grid.toRows)
private def box11104_14_gram114_left : Option (Grid 12) := box11104_14_gram114_leftRows.map Grid.ofRows
private theorem box11104_14_gram114_left_eq : splitChild? row11104Orientation.signs box11104_14_gram114_run0 0 0 3 4 (57871956314559) false = box11104_14_gram114_left := by decide +kernel

private def box11104_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram114_run0 0 0 3 4 (57871956314559) true).map Grid.toRows)
private def box11104_14_gram114_right : Option (Grid 12) := box11104_14_gram114_rightRows.map Grid.ofRows
private theorem box11104_14_gram114_right_eq : splitChild? row11104Orientation.signs box11104_14_gram114_run0 0 0 3 4 (57871956314559) true = box11104_14_gram114_right := by decide +kernel

private def box11104_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram114_left.bind (run row11104Orientation.signs 11 0x75617562b593518372638163b3986394936484536543))).map Grid.toRows)
private def box11104_14_gram115_run0 : Option (Grid 12) := box11104_14_gram115_run0Rows.map Grid.ofRows
private theorem box11104_14_gram115_run0_eq : (box11104_14_gram114_left.bind (run row11104Orientation.signs 11 0x75617562b593518372638163b3986394936484536543)) = box11104_14_gram115_run0 := by decide +kernel

private theorem box11104_14_gram115_run : box11104_14_gram114_left.bind (run row11104Orientation.signs 11 0x75617562b593518372638163b3986394936484536543) = box11104_14_gram115_run0 :=
  box11104_14_gram115_run0_eq

private def box11104_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram115_run0 0 0 3 6 (132410539449438) false).map Grid.toRows)
private def box11104_14_gram115_left : Option (Grid 12) := box11104_14_gram115_leftRows.map Grid.ofRows
private theorem box11104_14_gram115_left_eq : splitChild? row11104Orientation.signs box11104_14_gram115_run0 0 0 3 6 (132410539449438) false = box11104_14_gram115_left := by decide +kernel

private def box11104_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram115_run0 0 0 3 6 (132410539449438) true).map Grid.toRows)
private def box11104_14_gram115_right : Option (Grid 12) := box11104_14_gram115_rightRows.map Grid.ofRows
private theorem box11104_14_gram115_right_eq : splitChild? row11104Orientation.signs box11104_14_gram115_run0 0 0 3 6 (132410539449438) true = box11104_14_gram115_right := by decide +kernel

private def box11104_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram115_left.bind (run row11104Orientation.signs 5 0x75b88753876375635463))).map Grid.toRows)
private def box11104_14_gram116_run0 : Option (Grid 12) := box11104_14_gram116_run0Rows.map Grid.ofRows
private theorem box11104_14_gram116_run0_eq : (box11104_14_gram115_left.bind (run row11104Orientation.signs 5 0x75b88753876375635463)) = box11104_14_gram116_run0 := by decide +kernel

private theorem box11104_14_gram116_run : box11104_14_gram115_left.bind (run row11104Orientation.signs 5 0x75b88753876375635463) = box11104_14_gram116_run0 :=
  box11104_14_gram116_run0_eq

private def box11104_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram116_run0 0 0 3 4 (43325159286634) false).map Grid.toRows)
private def box11104_14_gram116_left : Option (Grid 12) := box11104_14_gram116_leftRows.map Grid.ofRows
private theorem box11104_14_gram116_left_eq : splitChild? row11104Orientation.signs box11104_14_gram116_run0 0 0 3 4 (43325159286634) false = box11104_14_gram116_left := by decide +kernel

private def box11104_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram116_run0 0 0 3 4 (43325159286634) true).map Grid.toRows)
private def box11104_14_gram116_right : Option (Grid 12) := box11104_14_gram116_rightRows.map Grid.ofRows
private theorem box11104_14_gram116_right_eq : splitChild? row11104Orientation.signs box11104_14_gram116_run0 0 0 3 4 (43325159286634) true = box11104_14_gram116_right := by decide +kernel

private def box11104_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram116_left.bind (run row11104Orientation.signs 6 0x75b8b573b398936484537453))).map Grid.toRows)
private def box11104_14_gram117_run0 : Option (Grid 12) := box11104_14_gram117_run0Rows.map Grid.ofRows
private theorem box11104_14_gram117_run0_eq : (box11104_14_gram116_left.bind (run row11104Orientation.signs 6 0x75b8b573b398936484537453)) = box11104_14_gram117_run0 := by decide +kernel

private theorem box11104_14_gram117_run : box11104_14_gram116_left.bind (run row11104Orientation.signs 6 0x75b8b573b398936484537453) = box11104_14_gram117_run0 :=
  box11104_14_gram117_run0_eq

private def box11104_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram117_run0 0 0 3 6 (121786671107127) false).map Grid.toRows)
private def box11104_14_gram117_left : Option (Grid 12) := box11104_14_gram117_leftRows.map Grid.ofRows
private theorem box11104_14_gram117_left_eq : splitChild? row11104Orientation.signs box11104_14_gram117_run0 0 0 3 6 (121786671107127) false = box11104_14_gram117_left := by decide +kernel

private def box11104_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram117_run0 0 0 3 6 (121786671107127) true).map Grid.toRows)
private def box11104_14_gram117_right : Option (Grid 12) := box11104_14_gram117_rightRows.map Grid.ofRows
private theorem box11104_14_gram117_right_eq : splitChild? row11104Orientation.signs box11104_14_gram117_run0 0 0 3 6 (121786671107127) true = box11104_14_gram117_right := by decide +kernel

private def box11104_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram117_left.bind (run row11104Orientation.signs 20 0x53b853b7b386b376b685b5736573864375b8b67375638753845353b8b3979764b573876375637463))).map Grid.toRows)
private def box11104_14_gram118_run0 : Option (Grid 12) := box11104_14_gram118_run0Rows.map Grid.ofRows
private theorem box11104_14_gram118_run0_eq : (box11104_14_gram117_left.bind (run row11104Orientation.signs 20 0x53b853b7b386b376b685b5736573864375b8b67375638753845353b8b3979764b573876375637463)) = box11104_14_gram118_run0 := by decide +kernel

private theorem box11104_14_gram118_run : box11104_14_gram117_left.bind (run row11104Orientation.signs 20 0x53b853b7b386b376b685b5736573864375b8b67375638753845353b8b3979764b573876375637463) = box11104_14_gram118_run0 :=
  box11104_14_gram118_run0_eq

def box11104_14_gram118 : Tree 12 := .close 20 0x53b853b7b386b376b685b5736573864375b8b67375638753845353b8b3979764b573876375637463
private theorem box11104_14_gram118_checked : box11104_14_gram118.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram117_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram118_run (by decide +kernel)

private def box11104_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram117_right.bind (run row11104Orientation.signs 10 0x53b7b386b376b6858694b673b573756384636543))).map Grid.toRows)
private def box11104_14_gram119_run0 : Option (Grid 12) := box11104_14_gram119_run0Rows.map Grid.ofRows
private theorem box11104_14_gram119_run0_eq : (box11104_14_gram117_right.bind (run row11104Orientation.signs 10 0x53b7b386b376b6858694b673b573756384636543)) = box11104_14_gram119_run0 := by decide +kernel

private theorem box11104_14_gram119_run : box11104_14_gram117_right.bind (run row11104Orientation.signs 10 0x53b7b386b376b6858694b673b573756384636543) = box11104_14_gram119_run0 :=
  box11104_14_gram119_run0_eq

def box11104_14_gram119 : Tree 12 := .close 10 0x53b7b386b376b6858694b673b573756384636543
private theorem box11104_14_gram119_checked : box11104_14_gram119.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram117_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram119_run (by decide +kernel)

def box11104_14_gram117 : Tree 12 := .split 6 0x75b8b573b398936484537453 3 6 (121786671107127) box11104_14_gram118 box11104_14_gram119
private theorem box11104_14_gram117_checked : box11104_14_gram117.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram116_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram117_run box11104_14_gram117_left_eq box11104_14_gram117_right_eq box11104_14_gram118_checked box11104_14_gram119_checked

private def box11104_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram116_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_14_gram120_run0 : Option (Grid 12) := box11104_14_gram120_run0Rows.map Grid.ofRows
private theorem box11104_14_gram120_run0_eq : (box11104_14_gram116_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_14_gram120_run0 := by decide +kernel

private theorem box11104_14_gram120_run : box11104_14_gram116_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_14_gram120_run0 :=
  box11104_14_gram120_run0_eq

def box11104_14_gram120 : Tree 12 := .close 3 0x432032644031
private theorem box11104_14_gram120_checked : box11104_14_gram120.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram116_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram120_run (by decide +kernel)

def box11104_14_gram116 : Tree 12 := .split 5 0x75b88753876375635463 3 4 (43325159286634) box11104_14_gram117 box11104_14_gram120
private theorem box11104_14_gram116_checked : box11104_14_gram116.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram115_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram116_run box11104_14_gram116_left_eq box11104_14_gram116_right_eq box11104_14_gram117_checked box11104_14_gram120_checked

private def box11104_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram115_right.bind (run row11104Orientation.signs 8 0xb386b376b6858694b584b67384636543))).map Grid.toRows)
private def box11104_14_gram121_run0 : Option (Grid 12) := box11104_14_gram121_run0Rows.map Grid.ofRows
private theorem box11104_14_gram121_run0_eq : (box11104_14_gram115_right.bind (run row11104Orientation.signs 8 0xb386b376b6858694b584b67384636543)) = box11104_14_gram121_run0 := by decide +kernel

private theorem box11104_14_gram121_run : box11104_14_gram115_right.bind (run row11104Orientation.signs 8 0xb386b376b6858694b584b67384636543) = box11104_14_gram121_run0 :=
  box11104_14_gram121_run0_eq

def box11104_14_gram121 : Tree 12 := .close 8 0xb386b376b6858694b584b67384636543
private theorem box11104_14_gram121_checked : box11104_14_gram121.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram115_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram121_run (by decide +kernel)

def box11104_14_gram115 : Tree 12 := .split 11 0x75617562b593518372638163b3986394936484536543 3 6 (132410539449438) box11104_14_gram116 box11104_14_gram121
private theorem box11104_14_gram115_checked : box11104_14_gram115.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram114_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram115_run box11104_14_gram115_left_eq box11104_14_gram115_right_eq box11104_14_gram116_checked box11104_14_gram121_checked

private def box11104_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram114_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_14_gram122_run0 : Option (Grid 12) := box11104_14_gram122_run0Rows.map Grid.ofRows
private theorem box11104_14_gram122_run0_eq : (box11104_14_gram114_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_14_gram122_run0 := by decide +kernel

private theorem box11104_14_gram122_run : box11104_14_gram114_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_14_gram122_run0 :=
  box11104_14_gram122_run0_eq

def box11104_14_gram122 : Tree 12 := .close 3 0x432032644031
private theorem box11104_14_gram122_checked : box11104_14_gram122.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram114_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram122_run (by decide +kernel)

def box11104_14_gram114 : Tree 12 := .split 6 0x321021303210213043613261 3 4 (57871956314559) box11104_14_gram115 box11104_14_gram122
theorem box11104_14_gram114_checked : box11104_14_gram114.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram114_run box11104_14_gram114_left_eq box11104_14_gram114_right_eq box11104_14_gram115_checked box11104_14_gram122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
