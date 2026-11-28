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
private theorem box30328_31_gram879_run : box30328_31_gram827_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram827_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram827_right

private def box30328_31_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram827_right 0 0 5 7 (-170317726110389) false).map Grid.toRows)
private def box30328_31_gram879_left : Option (Grid 12) := box30328_31_gram879_leftRows.map Grid.ofRows
private theorem box30328_31_gram879_left_eq : splitChild? row30328Orientation.signs box30328_31_gram827_right 0 0 5 7 (-170317726110389) false = box30328_31_gram879_left := by decide +kernel

private def box30328_31_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram827_right 0 0 5 7 (-170317726110389) true).map Grid.toRows)
private def box30328_31_gram879_right : Option (Grid 12) := box30328_31_gram879_rightRows.map Grid.ofRows
private theorem box30328_31_gram879_right_eq : splitChild? row30328Orientation.signs box30328_31_gram827_right 0 0 5 7 (-170317726110389) true = box30328_31_gram879_right := by decide +kernel

private def box30328_31_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram879_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram880_run0 : Option (Grid 12) := box30328_31_gram880_run0Rows.map Grid.ofRows
private theorem box30328_31_gram880_run0_eq : (box30328_31_gram879_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram880_run0 := by decide +kernel

private theorem box30328_31_gram880_run : box30328_31_gram879_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram880_run0 :=
  box30328_31_gram880_run0_eq

def box30328_31_gram880 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram880_checked : box30328_31_gram880.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram879_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram880_run (by decide +kernel)

private theorem box30328_31_gram881_run : box30328_31_gram879_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram879_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram879_right

private def box30328_31_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram879_right 0 0 0 7 (149654122724244) false).map Grid.toRows)
private def box30328_31_gram881_left : Option (Grid 12) := box30328_31_gram881_leftRows.map Grid.ofRows
private theorem box30328_31_gram881_left_eq : splitChild? row30328Orientation.signs box30328_31_gram879_right 0 0 0 7 (149654122724244) false = box30328_31_gram881_left := by decide +kernel

private def box30328_31_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram879_right 0 0 0 7 (149654122724244) true).map Grid.toRows)
private def box30328_31_gram881_right : Option (Grid 12) := box30328_31_gram881_rightRows.map Grid.ofRows
private theorem box30328_31_gram881_right_eq : splitChild? row30328Orientation.signs box30328_31_gram879_right 0 0 0 7 (149654122724244) true = box30328_31_gram881_right := by decide +kernel

private theorem box30328_31_gram882_run : box30328_31_gram881_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram881_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram881_left

private def box30328_31_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram881_left 0 0 0 5 (187289763459257) false).map Grid.toRows)
private def box30328_31_gram882_left : Option (Grid 12) := box30328_31_gram882_leftRows.map Grid.ofRows
private theorem box30328_31_gram882_left_eq : splitChild? row30328Orientation.signs box30328_31_gram881_left 0 0 0 5 (187289763459257) false = box30328_31_gram882_left := by decide +kernel

private def box30328_31_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram881_left 0 0 0 5 (187289763459257) true).map Grid.toRows)
private def box30328_31_gram882_right : Option (Grid 12) := box30328_31_gram882_rightRows.map Grid.ofRows
private theorem box30328_31_gram882_right_eq : splitChild? row30328Orientation.signs box30328_31_gram881_left 0 0 0 5 (187289763459257) true = box30328_31_gram882_right := by decide +kernel

private theorem box30328_31_gram883_run : box30328_31_gram882_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram882_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram882_left

private def box30328_31_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram882_left 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram883_left : Option (Grid 12) := box30328_31_gram883_leftRows.map Grid.ofRows
private theorem box30328_31_gram883_left_eq : splitChild? row30328Orientation.signs box30328_31_gram882_left 0 0 5 7 (-150627160340864) false = box30328_31_gram883_left := by decide +kernel

private def box30328_31_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram882_left 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram883_right : Option (Grid 12) := box30328_31_gram883_rightRows.map Grid.ofRows
private theorem box30328_31_gram883_right_eq : splitChild? row30328Orientation.signs box30328_31_gram882_left 0 0 5 7 (-150627160340864) true = box30328_31_gram883_right := by decide +kernel

private def box30328_31_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram883_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram884_run0 : Option (Grid 12) := box30328_31_gram884_run0Rows.map Grid.ofRows
private theorem box30328_31_gram884_run0_eq : (box30328_31_gram883_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram884_run0 := by decide +kernel

private theorem box30328_31_gram884_run : box30328_31_gram883_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram884_run0 :=
  box30328_31_gram884_run0_eq

def box30328_31_gram884 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram884_checked : box30328_31_gram884.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram883_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram884_run (by decide +kernel)

private def box30328_31_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram883_right.bind (run row30328Orientation.signs 25 0x805282a0a850852082b680b6a2b5a0b586b086a0b2a082a08230a8b7b0a7a0b58073605287b032a065a7b0a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_31_gram885_run0 : Option (Grid 12) := box30328_31_gram885_run0Rows.map Grid.ofRows
private theorem box30328_31_gram885_run0_eq : (box30328_31_gram883_right.bind (run row30328Orientation.signs 25 0x805282a0a850852082b680b6a2b5a0b586b086a0b2a082a08230a8b7b0a7a0b58073605287b032a065a7b0a7a0b5b0a5ba75)) = box30328_31_gram885_run0 := by decide +kernel

private theorem box30328_31_gram885_run : box30328_31_gram883_right.bind (run row30328Orientation.signs 25 0x805282a0a850852082b680b6a2b5a0b586b086a0b2a082a08230a8b7b0a7a0b58073605287b032a065a7b0a7a0b5b0a5ba75) = box30328_31_gram885_run0 :=
  box30328_31_gram885_run0_eq

def box30328_31_gram885 : Tree 12 := .close 25 0x805282a0a850852082b680b6a2b5a0b586b086a0b2a082a08230a8b7b0a7a0b58073605287b032a065a7b0a7a0b5b0a5ba75
private theorem box30328_31_gram885_checked : box30328_31_gram885.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram883_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram885_run (by decide +kernel)

def box30328_31_gram883 : Tree 12 := .split 0 0x0 5 7 (-150627160340864) box30328_31_gram884 box30328_31_gram885
private theorem box30328_31_gram883_checked : box30328_31_gram883.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram882_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram883_run box30328_31_gram883_left_eq box30328_31_gram883_right_eq box30328_31_gram884_checked box30328_31_gram885_checked

private def box30328_31_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram882_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram886_run0 : Option (Grid 12) := box30328_31_gram886_run0Rows.map Grid.ofRows
private theorem box30328_31_gram886_run0_eq : (box30328_31_gram882_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram886_run0 := by decide +kernel

private theorem box30328_31_gram886_run : box30328_31_gram882_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram886_run0 :=
  box30328_31_gram886_run0_eq

def box30328_31_gram886 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram886_checked : box30328_31_gram886.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram882_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram886_run (by decide +kernel)

def box30328_31_gram882 : Tree 12 := .split 0 0x0 0 5 (187289763459257) box30328_31_gram883 box30328_31_gram886
private theorem box30328_31_gram882_checked : box30328_31_gram882.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram881_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram882_run box30328_31_gram882_left_eq box30328_31_gram882_right_eq box30328_31_gram883_checked box30328_31_gram886_checked

private def box30328_31_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram881_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram887_run0 : Option (Grid 12) := box30328_31_gram887_run0Rows.map Grid.ofRows
private theorem box30328_31_gram887_run0_eq : (box30328_31_gram881_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram887_run0 := by decide +kernel

private theorem box30328_31_gram887_run : box30328_31_gram881_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram887_run0 :=
  box30328_31_gram887_run0_eq

def box30328_31_gram887 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram887_checked : box30328_31_gram887.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram881_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram887_run (by decide +kernel)

def box30328_31_gram881 : Tree 12 := .split 0 0x0 0 7 (149654122724244) box30328_31_gram882 box30328_31_gram887
private theorem box30328_31_gram881_checked : box30328_31_gram881.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram879_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram881_run box30328_31_gram881_left_eq box30328_31_gram881_right_eq box30328_31_gram882_checked box30328_31_gram887_checked

def box30328_31_gram879 : Tree 12 := .split 0 0x0 5 7 (-170317726110389) box30328_31_gram880 box30328_31_gram881
theorem box30328_31_gram879_checked : box30328_31_gram879.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram827_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram879_run box30328_31_gram879_left_eq box30328_31_gram879_right_eq box30328_31_gram880_checked box30328_31_gram881_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
