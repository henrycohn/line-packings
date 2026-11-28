module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.Bounds

/-! # Gram checks for row 8141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram38_right.bind (run row8141Orientation.signs 1 0x76b9))).map Grid.toRows)
private def box8141_12_gram96_run0 : Option (Grid 12) := box8141_12_gram96_run0Rows.map Grid.ofRows
private theorem box8141_12_gram96_run0_eq : (box8141_12_gram38_right.bind (run row8141Orientation.signs 1 0x76b9)) = box8141_12_gram96_run0 := by decide +kernel

private theorem box8141_12_gram96_run : box8141_12_gram38_right.bind (run row8141Orientation.signs 1 0x76b9) = box8141_12_gram96_run0 :=
  box8141_12_gram96_run0_eq

private def box8141_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram96_run0 0 0 1 7 (100029156172759) false).map Grid.toRows)
private def box8141_12_gram96_left : Option (Grid 12) := box8141_12_gram96_leftRows.map Grid.ofRows
private theorem box8141_12_gram96_left_eq : splitChild? row8141Orientation.signs box8141_12_gram96_run0 0 0 1 7 (100029156172759) false = box8141_12_gram96_left := by decide +kernel

private def box8141_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram96_run0 0 0 1 7 (100029156172759) true).map Grid.toRows)
private def box8141_12_gram96_right : Option (Grid 12) := box8141_12_gram96_rightRows.map Grid.ofRows
private theorem box8141_12_gram96_right_eq : splitChild? row8141Orientation.signs box8141_12_gram96_run0 0 0 1 7 (100029156172759) true = box8141_12_gram96_right := by decide +kernel

private theorem box8141_12_gram97_run : box8141_12_gram96_left.bind (run row8141Orientation.signs 0 0x0) = box8141_12_gram96_left :=
  run_from_zero row8141Orientation.signs 0 box8141_12_gram96_left

private def box8141_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram96_left 0 0 1 9 (144719582324250) false).map Grid.toRows)
private def box8141_12_gram97_left : Option (Grid 12) := box8141_12_gram97_leftRows.map Grid.ofRows
private theorem box8141_12_gram97_left_eq : splitChild? row8141Orientation.signs box8141_12_gram96_left 0 0 1 9 (144719582324250) false = box8141_12_gram97_left := by decide +kernel

private def box8141_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram96_left 0 0 1 9 (144719582324250) true).map Grid.toRows)
private def box8141_12_gram97_right : Option (Grid 12) := box8141_12_gram97_rightRows.map Grid.ofRows
private theorem box8141_12_gram97_right_eq : splitChild? row8141Orientation.signs box8141_12_gram96_left 0 0 1 9 (144719582324250) true = box8141_12_gram97_right := by decide +kernel

private def box8141_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram97_left.bind (run row8141Orientation.signs 1 0xb197))).map Grid.toRows)
private def box8141_12_gram98_run0 : Option (Grid 12) := box8141_12_gram98_run0Rows.map Grid.ofRows
private theorem box8141_12_gram98_run0_eq : (box8141_12_gram97_left.bind (run row8141Orientation.signs 1 0xb197)) = box8141_12_gram98_run0 := by decide +kernel

private theorem box8141_12_gram98_run : box8141_12_gram97_left.bind (run row8141Orientation.signs 1 0xb197) = box8141_12_gram98_run0 :=
  box8141_12_gram98_run0_eq

private def box8141_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram98_run0 0 0 1 7 (87788990391375) false).map Grid.toRows)
private def box8141_12_gram98_left : Option (Grid 12) := box8141_12_gram98_leftRows.map Grid.ofRows
private theorem box8141_12_gram98_left_eq : splitChild? row8141Orientation.signs box8141_12_gram98_run0 0 0 1 7 (87788990391375) false = box8141_12_gram98_left := by decide +kernel

private def box8141_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram98_run0 0 0 1 7 (87788990391375) true).map Grid.toRows)
private def box8141_12_gram98_right : Option (Grid 12) := box8141_12_gram98_rightRows.map Grid.ofRows
private theorem box8141_12_gram98_right_eq : splitChild? row8141Orientation.signs box8141_12_gram98_run0 0 0 1 7 (87788990391375) true = box8141_12_gram98_right := by decide +kernel

private def box8141_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram98_left.bind (run row8141Orientation.signs 9 0xb470b062b0716071214076b1907140717031))).map Grid.toRows)
private def box8141_12_gram99_run0 : Option (Grid 12) := box8141_12_gram99_run0Rows.map Grid.ofRows
private theorem box8141_12_gram99_run0_eq : (box8141_12_gram98_left.bind (run row8141Orientation.signs 9 0xb470b062b0716071214076b1907140717031)) = box8141_12_gram99_run0 := by decide +kernel

private theorem box8141_12_gram99_run : box8141_12_gram98_left.bind (run row8141Orientation.signs 9 0xb470b062b0716071214076b1907140717031) = box8141_12_gram99_run0 :=
  box8141_12_gram99_run0_eq

private def box8141_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram99_run0 0 0 1 9 (133761978095750) false).map Grid.toRows)
private def box8141_12_gram99_left : Option (Grid 12) := box8141_12_gram99_leftRows.map Grid.ofRows
private theorem box8141_12_gram99_left_eq : splitChild? row8141Orientation.signs box8141_12_gram99_run0 0 0 1 9 (133761978095750) false = box8141_12_gram99_left := by decide +kernel

private def box8141_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram99_run0 0 0 1 9 (133761978095750) true).map Grid.toRows)
private def box8141_12_gram99_right : Option (Grid 12) := box8141_12_gram99_rightRows.map Grid.ofRows
private theorem box8141_12_gram99_right_eq : splitChild? row8141Orientation.signs box8141_12_gram99_run0 0 0 1 9 (133761978095750) true = box8141_12_gram99_right := by decide +kernel

private def box8141_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram99_left.bind (run row8141Orientation.signs 5 0x519090b7b07181b9b194))).map Grid.toRows)
private def box8141_12_gram100_run0 : Option (Grid 12) := box8141_12_gram100_run0Rows.map Grid.ofRows
private theorem box8141_12_gram100_run0_eq : (box8141_12_gram99_left.bind (run row8141Orientation.signs 5 0x519090b7b07181b9b194)) = box8141_12_gram100_run0 := by decide +kernel

private theorem box8141_12_gram100_run : box8141_12_gram99_left.bind (run row8141Orientation.signs 5 0x519090b7b07181b9b194) = box8141_12_gram100_run0 :=
  box8141_12_gram100_run0_eq

private def box8141_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram100_run0 0 0 1 7 (81668907500683) false).map Grid.toRows)
private def box8141_12_gram100_left : Option (Grid 12) := box8141_12_gram100_leftRows.map Grid.ofRows
private theorem box8141_12_gram100_left_eq : splitChild? row8141Orientation.signs box8141_12_gram100_run0 0 0 1 7 (81668907500683) false = box8141_12_gram100_left := by decide +kernel

private def box8141_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram100_run0 0 0 1 7 (81668907500683) true).map Grid.toRows)
private def box8141_12_gram100_right : Option (Grid 12) := box8141_12_gram100_rightRows.map Grid.ofRows
private theorem box8141_12_gram100_right_eq : splitChild? row8141Orientation.signs box8141_12_gram100_run0 0 0 1 7 (81668907500683) true = box8141_12_gram100_right := by decide +kernel

private def box8141_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram100_left.bind (run row8141Orientation.signs 32 0x712072b621b6b2a5ba52a271b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6a1b5b2a5a28561945190724096b782b6b27676b150914071724051b8b1977491907140717031))).map Grid.toRows)
private def box8141_12_gram101_run0 : Option (Grid 12) := box8141_12_gram101_run0Rows.map Grid.ofRows
private theorem box8141_12_gram101_run0_eq : (box8141_12_gram100_left.bind (run row8141Orientation.signs 32 0x712072b621b6b2a5ba52a271b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6a1b5b2a5a28561945190724096b782b6b27676b150914071724051b8b1977491907140717031)) = box8141_12_gram101_run0 := by decide +kernel

private def box8141_12_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram101_run0.bind (run row8141Orientation.signs 5 0x712072b621b6b2a5ba52))).map Grid.toRows)
private def box8141_12_gram101_run32 : Option (Grid 12) := box8141_12_gram101_run32Rows.map Grid.ofRows
private theorem box8141_12_gram101_run32_eq : (box8141_12_gram101_run0.bind (run row8141Orientation.signs 5 0x712072b621b6b2a5ba52)) = box8141_12_gram101_run32 := by decide +kernel

private theorem box8141_12_gram101_run : box8141_12_gram100_left.bind (run row8141Orientation.signs 37 0x712072b621b6b2a5ba52a271b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6a1b5b2a5a28561945190724096b782b6b27676b150914071724051b8b1977491907140717031) = box8141_12_gram101_run32 :=
  run_from_eq row8141Orientation.signs 32 5 0x712072b621b6b2a5ba52a271b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6a1b5b2a5a28561945190724096b782b6b27676b150914071724051b8b1977491907140717031 box8141_12_gram101_run0_eq (box8141_12_gram101_run32_eq)

def box8141_12_gram101 : Tree 12 := .close 37 0x712072b621b6b2a5ba52a271b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6a1b5b2a5a28561945190724096b782b6b27676b150914071724051b8b1977491907140717031
private theorem box8141_12_gram101_checked : box8141_12_gram101.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram100_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram101_run (by decide +kernel)

private def box8141_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram100_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_12_gram102_run0 : Option (Grid 12) := box8141_12_gram102_run0Rows.map Grid.ofRows
private theorem box8141_12_gram102_run0_eq : (box8141_12_gram100_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_12_gram102_run0 := by decide +kernel

private theorem box8141_12_gram102_run : box8141_12_gram100_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_12_gram102_run0 :=
  box8141_12_gram102_run0_eq

def box8141_12_gram102 : Tree 12 := .close 1 0x9071
private theorem box8141_12_gram102_checked : box8141_12_gram102.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram100_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram102_run (by decide +kernel)

def box8141_12_gram100 : Tree 12 := .split 5 0x519090b7b07181b9b194 1 7 (81668907500683) box8141_12_gram101 box8141_12_gram102
private theorem box8141_12_gram100_checked : box8141_12_gram100.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram99_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram100_run box8141_12_gram100_left_eq box8141_12_gram100_right_eq box8141_12_gram101_checked box8141_12_gram102_checked

private def box8141_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram99_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_12_gram103_run0 : Option (Grid 12) := box8141_12_gram103_run0Rows.map Grid.ofRows
private theorem box8141_12_gram103_run0_eq : (box8141_12_gram99_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_12_gram103_run0 := by decide +kernel

private theorem box8141_12_gram103_run : box8141_12_gram99_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_12_gram103_run0 :=
  box8141_12_gram103_run0_eq

def box8141_12_gram103 : Tree 12 := .close 1 0x9071
private theorem box8141_12_gram103_checked : box8141_12_gram103.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram99_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram103_run (by decide +kernel)

def box8141_12_gram99 : Tree 12 := .split 9 0xb470b062b0716071214076b1907140717031 1 9 (133761978095750) box8141_12_gram100 box8141_12_gram103
private theorem box8141_12_gram99_checked : box8141_12_gram99.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram98_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram99_run box8141_12_gram99_left_eq box8141_12_gram99_right_eq box8141_12_gram100_checked box8141_12_gram103_checked

private def box8141_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram98_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_12_gram104_run0 : Option (Grid 12) := box8141_12_gram104_run0Rows.map Grid.ofRows
private theorem box8141_12_gram104_run0_eq : (box8141_12_gram98_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_12_gram104_run0 := by decide +kernel

private theorem box8141_12_gram104_run : box8141_12_gram98_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_12_gram104_run0 :=
  box8141_12_gram104_run0_eq

def box8141_12_gram104 : Tree 12 := .close 1 0x9071
private theorem box8141_12_gram104_checked : box8141_12_gram104.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram98_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram104_run (by decide +kernel)

def box8141_12_gram98 : Tree 12 := .split 1 0xb197 1 7 (87788990391375) box8141_12_gram99 box8141_12_gram104
private theorem box8141_12_gram98_checked : box8141_12_gram98.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram97_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram98_run box8141_12_gram98_left_eq box8141_12_gram98_right_eq box8141_12_gram99_checked box8141_12_gram104_checked

private def box8141_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram97_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_12_gram105_run0 : Option (Grid 12) := box8141_12_gram105_run0Rows.map Grid.ofRows
private theorem box8141_12_gram105_run0_eq : (box8141_12_gram97_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_12_gram105_run0 := by decide +kernel

private theorem box8141_12_gram105_run : box8141_12_gram97_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_12_gram105_run0 :=
  box8141_12_gram105_run0_eq

def box8141_12_gram105 : Tree 12 := .close 1 0x9071
private theorem box8141_12_gram105_checked : box8141_12_gram105.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram97_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram105_run (by decide +kernel)

def box8141_12_gram97 : Tree 12 := .split 0 0x0 1 9 (144719582324250) box8141_12_gram98 box8141_12_gram105
private theorem box8141_12_gram97_checked : box8141_12_gram97.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram96_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram97_run box8141_12_gram97_left_eq box8141_12_gram97_right_eq box8141_12_gram98_checked box8141_12_gram105_checked

private def box8141_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram96_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_12_gram106_run0 : Option (Grid 12) := box8141_12_gram106_run0Rows.map Grid.ofRows
private theorem box8141_12_gram106_run0_eq : (box8141_12_gram96_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_12_gram106_run0 := by decide +kernel

private theorem box8141_12_gram106_run : box8141_12_gram96_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_12_gram106_run0 :=
  box8141_12_gram106_run0_eq

def box8141_12_gram106 : Tree 12 := .close 1 0x9071
private theorem box8141_12_gram106_checked : box8141_12_gram106.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram96_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram106_run (by decide +kernel)

def box8141_12_gram96 : Tree 12 := .split 1 0x76b9 1 7 (100029156172759) box8141_12_gram97 box8141_12_gram106
theorem box8141_12_gram96_checked : box8141_12_gram96.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram96_run box8141_12_gram96_left_eq box8141_12_gram96_right_eq box8141_12_gram97_checked box8141_12_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
