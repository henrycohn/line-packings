module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

/-! # Gram checks for row 11104 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram0_right.bind (run row11104Orientation.signs 5 0x32104365654321304365))).map Grid.toRows)
private def box11104_13_gram98_run0 : Option (Grid 12) := box11104_13_gram98_run0Rows.map Grid.ofRows
private theorem box11104_13_gram98_run0_eq : (box11104_13_gram0_right.bind (run row11104Orientation.signs 5 0x32104365654321304365)) = box11104_13_gram98_run0 := by decide +kernel

private theorem box11104_13_gram98_run : box11104_13_gram0_right.bind (run row11104Orientation.signs 5 0x32104365654321304365) = box11104_13_gram98_run0 :=
  box11104_13_gram98_run0_eq

private def box11104_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram98_run0 0 0 3 4 (58749465603830) false).map Grid.toRows)
private def box11104_13_gram98_left : Option (Grid 12) := box11104_13_gram98_leftRows.map Grid.ofRows
private theorem box11104_13_gram98_left_eq : splitChild? row11104Orientation.signs box11104_13_gram98_run0 0 0 3 4 (58749465603830) false = box11104_13_gram98_left := by decide +kernel

private def box11104_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram98_run0 0 0 3 4 (58749465603830) true).map Grid.toRows)
private def box11104_13_gram98_right : Option (Grid 12) := box11104_13_gram98_rightRows.map Grid.ofRows
private theorem box11104_13_gram98_right_eq : splitChild? row11104Orientation.signs box11104_13_gram98_run0 0 0 3 4 (58749465603830) true = box11104_13_gram98_right := by decide +kernel

private def box11104_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram98_left.bind (run row11104Orientation.signs 11 0x756272633210b5932130b39863949364326484536543))).map Grid.toRows)
private def box11104_13_gram99_run0 : Option (Grid 12) := box11104_13_gram99_run0Rows.map Grid.ofRows
private theorem box11104_13_gram99_run0_eq : (box11104_13_gram98_left.bind (run row11104Orientation.signs 11 0x756272633210b5932130b39863949364326484536543)) = box11104_13_gram99_run0 := by decide +kernel

private theorem box11104_13_gram99_run : box11104_13_gram98_left.bind (run row11104Orientation.signs 11 0x756272633210b5932130b39863949364326484536543) = box11104_13_gram99_run0 :=
  box11104_13_gram99_run0_eq

private def box11104_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram99_run0 0 0 3 6 (133559106214163) false).map Grid.toRows)
private def box11104_13_gram99_left : Option (Grid 12) := box11104_13_gram99_leftRows.map Grid.ofRows
private theorem box11104_13_gram99_left_eq : splitChild? row11104Orientation.signs box11104_13_gram99_run0 0 0 3 6 (133559106214163) false = box11104_13_gram99_left := by decide +kernel

private def box11104_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram99_run0 0 0 3 6 (133559106214163) true).map Grid.toRows)
private def box11104_13_gram99_right : Option (Grid 12) := box11104_13_gram99_rightRows.map Grid.ofRows
private theorem box11104_13_gram99_right_eq : splitChild? row11104Orientation.signs box11104_13_gram99_run0 0 0 3 6 (133559106214163) true = box11104_13_gram99_right := by decide +kernel

private def box11104_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram99_left.bind (run row11104Orientation.signs 7 0x75b8875375637561876354635163))).map Grid.toRows)
private def box11104_13_gram100_run0 : Option (Grid 12) := box11104_13_gram100_run0Rows.map Grid.ofRows
private theorem box11104_13_gram100_run0_eq : (box11104_13_gram99_left.bind (run row11104Orientation.signs 7 0x75b8875375637561876354635163)) = box11104_13_gram100_run0 := by decide +kernel

private theorem box11104_13_gram100_run : box11104_13_gram99_left.bind (run row11104Orientation.signs 7 0x75b8875375637561876354635163) = box11104_13_gram100_run0 :=
  box11104_13_gram100_run0_eq

private def box11104_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram100_run0 0 0 3 4 (43215878853079) false).map Grid.toRows)
private def box11104_13_gram100_left : Option (Grid 12) := box11104_13_gram100_leftRows.map Grid.ofRows
private theorem box11104_13_gram100_left_eq : splitChild? row11104Orientation.signs box11104_13_gram100_run0 0 0 3 4 (43215878853079) false = box11104_13_gram100_left := by decide +kernel

private def box11104_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram100_run0 0 0 3 4 (43215878853079) true).map Grid.toRows)
private def box11104_13_gram100_right : Option (Grid 12) := box11104_13_gram100_rightRows.map Grid.ofRows
private theorem box11104_13_gram100_right_eq : splitChild? row11104Orientation.signs box11104_13_gram100_run0 0 0 3 4 (43215878853079) true = box11104_13_gram100_right := by decide +kernel

private def box11104_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram100_left.bind (run row11104Orientation.signs 11 0x75b8b5738753b3989364b59375638453745395436543))).map Grid.toRows)
private def box11104_13_gram101_run0 : Option (Grid 12) := box11104_13_gram101_run0Rows.map Grid.ofRows
private theorem box11104_13_gram101_run0_eq : (box11104_13_gram100_left.bind (run row11104Orientation.signs 11 0x75b8b5738753b3989364b59375638453745395436543)) = box11104_13_gram101_run0 := by decide +kernel

private theorem box11104_13_gram101_run : box11104_13_gram100_left.bind (run row11104Orientation.signs 11 0x75b8b5738753b3989364b59375638453745395436543) = box11104_13_gram101_run0 :=
  box11104_13_gram101_run0_eq

private def box11104_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram101_run0 0 0 3 6 (122503855850698) false).map Grid.toRows)
private def box11104_13_gram101_left : Option (Grid 12) := box11104_13_gram101_leftRows.map Grid.ofRows
private theorem box11104_13_gram101_left_eq : splitChild? row11104Orientation.signs box11104_13_gram101_run0 0 0 3 6 (122503855850698) false = box11104_13_gram101_left := by decide +kernel

private def box11104_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram101_run0 0 0 3 6 (122503855850698) true).map Grid.toRows)
private def box11104_13_gram101_right : Option (Grid 12) := box11104_13_gram101_rightRows.map Grid.ofRows
private theorem box11104_13_gram101_right_eq : splitChild? row11104Orientation.signs box11104_13_gram101_run0 0 0 3 6 (122503855850698) true = box11104_13_gram101_right := by decide +kernel

private def box11104_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram101_left.bind (run row11104Orientation.signs 29 0xb365b673b57365737563b653654375b853b853b7b386b376b685b57365738753864375b875638753845353b8b3979764b673b573876375637463))).map Grid.toRows)
private def box11104_13_gram102_run0 : Option (Grid 12) := box11104_13_gram102_run0Rows.map Grid.ofRows
private theorem box11104_13_gram102_run0_eq : (box11104_13_gram101_left.bind (run row11104Orientation.signs 29 0xb365b673b57365737563b653654375b853b853b7b386b376b685b57365738753864375b875638753845353b8b3979764b673b573876375637463)) = box11104_13_gram102_run0 := by decide +kernel

private theorem box11104_13_gram102_run : box11104_13_gram101_left.bind (run row11104Orientation.signs 29 0xb365b673b57365737563b653654375b853b853b7b386b376b685b57365738753864375b875638753845353b8b3979764b673b573876375637463) = box11104_13_gram102_run0 :=
  box11104_13_gram102_run0_eq

def box11104_13_gram102 : Tree 12 := .close 29 0xb365b673b57365737563b653654375b853b853b7b386b376b685b57365738753864375b875638753845353b8b3979764b673b573876375637463
private theorem box11104_13_gram102_checked : box11104_13_gram102.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram101_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram102_run (by decide +kernel)

private def box11104_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram101_right.bind (run row11104Orientation.signs 22 0xb365538465835483b673b5737563b653845375b853b8b398b376b68586949364b673b5738763756384636543))).map Grid.toRows)
private def box11104_13_gram103_run0 : Option (Grid 12) := box11104_13_gram103_run0Rows.map Grid.ofRows
private theorem box11104_13_gram103_run0_eq : (box11104_13_gram101_right.bind (run row11104Orientation.signs 22 0xb365538465835483b673b5737563b653845375b853b8b398b376b68586949364b673b5738763756384636543)) = box11104_13_gram103_run0 := by decide +kernel

private theorem box11104_13_gram103_run : box11104_13_gram101_right.bind (run row11104Orientation.signs 22 0xb365538465835483b673b5737563b653845375b853b8b398b376b68586949364b673b5738763756384636543) = box11104_13_gram103_run0 :=
  box11104_13_gram103_run0_eq

def box11104_13_gram103 : Tree 12 := .close 22 0xb365538465835483b673b5737563b653845375b853b8b398b376b68586949364b673b5738763756384636543
private theorem box11104_13_gram103_checked : box11104_13_gram103.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram101_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram103_run (by decide +kernel)

def box11104_13_gram101 : Tree 12 := .split 11 0x75b8b5738753b3989364b59375638453745395436543 3 6 (122503855850698) box11104_13_gram102 box11104_13_gram103
private theorem box11104_13_gram101_checked : box11104_13_gram101.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram100_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram101_run box11104_13_gram101_left_eq box11104_13_gram101_right_eq box11104_13_gram102_checked box11104_13_gram103_checked

private def box11104_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram100_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_13_gram104_run0 : Option (Grid 12) := box11104_13_gram104_run0Rows.map Grid.ofRows
private theorem box11104_13_gram104_run0_eq : (box11104_13_gram100_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_13_gram104_run0 := by decide +kernel

private theorem box11104_13_gram104_run : box11104_13_gram100_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_13_gram104_run0 :=
  box11104_13_gram104_run0_eq

def box11104_13_gram104 : Tree 12 := .close 3 0x432032644031
private theorem box11104_13_gram104_checked : box11104_13_gram104.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram100_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram104_run (by decide +kernel)

def box11104_13_gram100 : Tree 12 := .split 7 0x75b8875375637561876354635163 3 4 (43215878853079) box11104_13_gram101 box11104_13_gram104
private theorem box11104_13_gram100_checked : box11104_13_gram100.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram99_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram100_run box11104_13_gram100_left_eq box11104_13_gram100_right_eq box11104_13_gram101_checked box11104_13_gram104_checked

private def box11104_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram99_right.bind (run row11104Orientation.signs 8 0xb386b376b6858694b584b67384636543))).map Grid.toRows)
private def box11104_13_gram105_run0 : Option (Grid 12) := box11104_13_gram105_run0Rows.map Grid.ofRows
private theorem box11104_13_gram105_run0_eq : (box11104_13_gram99_right.bind (run row11104Orientation.signs 8 0xb386b376b6858694b584b67384636543)) = box11104_13_gram105_run0 := by decide +kernel

private theorem box11104_13_gram105_run : box11104_13_gram99_right.bind (run row11104Orientation.signs 8 0xb386b376b6858694b584b67384636543) = box11104_13_gram105_run0 :=
  box11104_13_gram105_run0_eq

def box11104_13_gram105 : Tree 12 := .close 8 0xb386b376b6858694b584b67384636543
private theorem box11104_13_gram105_checked : box11104_13_gram105.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram99_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram105_run (by decide +kernel)

def box11104_13_gram99 : Tree 12 := .split 11 0x756272633210b5932130b39863949364326484536543 3 6 (133559106214163) box11104_13_gram100 box11104_13_gram105
private theorem box11104_13_gram99_checked : box11104_13_gram99.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram98_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram99_run box11104_13_gram99_left_eq box11104_13_gram99_right_eq box11104_13_gram100_checked box11104_13_gram105_checked

private def box11104_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram98_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_13_gram106_run0 : Option (Grid 12) := box11104_13_gram106_run0Rows.map Grid.ofRows
private theorem box11104_13_gram106_run0_eq : (box11104_13_gram98_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_13_gram106_run0 := by decide +kernel

private theorem box11104_13_gram106_run : box11104_13_gram98_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_13_gram106_run0 :=
  box11104_13_gram106_run0_eq

def box11104_13_gram106 : Tree 12 := .close 3 0x432032644031
private theorem box11104_13_gram106_checked : box11104_13_gram106.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram98_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram106_run (by decide +kernel)

def box11104_13_gram98 : Tree 12 := .split 5 0x32104365654321304365 3 4 (58749465603830) box11104_13_gram99 box11104_13_gram106
theorem box11104_13_gram98_checked : box11104_13_gram98.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram98_run box11104_13_gram98_left_eq box11104_13_gram98_right_eq box11104_13_gram99_checked box11104_13_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
