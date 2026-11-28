module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram55_right.bind (run row30328Orientation.signs 8 0x72a6a6b7ba7575a665b775a665b765a7))).map Grid.toRows)
private def box30328_15_gram91_run0 : Option (Grid 12) := box30328_15_gram91_run0Rows.map Grid.ofRows
private theorem box30328_15_gram91_run0_eq : (box30328_15_gram55_right.bind (run row30328Orientation.signs 8 0x72a6a6b7ba7575a665b775a665b765a7)) = box30328_15_gram91_run0 := by decide +kernel

private theorem box30328_15_gram91_run : box30328_15_gram55_right.bind (run row30328Orientation.signs 8 0x72a6a6b7ba7575a665b775a665b765a7) = box30328_15_gram91_run0 :=
  box30328_15_gram91_run0_eq

private def box30328_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram91_run0 0 0 0 5 (67952274218334) false).map Grid.toRows)
private def box30328_15_gram91_left : Option (Grid 12) := box30328_15_gram91_leftRows.map Grid.ofRows
private theorem box30328_15_gram91_left_eq : splitChild? row30328Orientation.signs box30328_15_gram91_run0 0 0 0 5 (67952274218334) false = box30328_15_gram91_left := by decide +kernel

private def box30328_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram91_run0 0 0 0 5 (67952274218334) true).map Grid.toRows)
private def box30328_15_gram91_right : Option (Grid 12) := box30328_15_gram91_rightRows.map Grid.ofRows
private theorem box30328_15_gram91_right_eq : splitChild? row30328Orientation.signs box30328_15_gram91_run0 0 0 0 5 (67952274218334) true = box30328_15_gram91_right := by decide +kernel

private def box30328_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram91_left.bind (run row30328Orientation.signs 13 0x2150502121505021215050212150502121505021215050212150))).map Grid.toRows)
private def box30328_15_gram92_run0 : Option (Grid 12) := box30328_15_gram92_run0Rows.map Grid.ofRows
private theorem box30328_15_gram92_run0_eq : (box30328_15_gram91_left.bind (run row30328Orientation.signs 13 0x2150502121505021215050212150502121505021215050212150)) = box30328_15_gram92_run0 := by decide +kernel

private theorem box30328_15_gram92_run : box30328_15_gram91_left.bind (run row30328Orientation.signs 13 0x2150502121505021215050212150502121505021215050212150) = box30328_15_gram92_run0 :=
  box30328_15_gram92_run0_eq

def box30328_15_gram92 : Tree 12 := .close 13 0x2150502121505021215050212150502121505021215050212150
private theorem box30328_15_gram92_checked : box30328_15_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram91_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram92_run (by decide +kernel)

private theorem box30328_15_gram93_run : box30328_15_gram91_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram91_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram91_right

private def box30328_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram91_right 0 0 0 7 (160479671668762) false).map Grid.toRows)
private def box30328_15_gram93_left : Option (Grid 12) := box30328_15_gram93_leftRows.map Grid.ofRows
private theorem box30328_15_gram93_left_eq : splitChild? row30328Orientation.signs box30328_15_gram91_right 0 0 0 7 (160479671668762) false = box30328_15_gram93_left := by decide +kernel

private def box30328_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram91_right 0 0 0 7 (160479671668762) true).map Grid.toRows)
private def box30328_15_gram93_right : Option (Grid 12) := box30328_15_gram93_rightRows.map Grid.ofRows
private theorem box30328_15_gram93_right_eq : splitChild? row30328Orientation.signs box30328_15_gram91_right 0 0 0 7 (160479671668762) true = box30328_15_gram93_right := by decide +kernel

private theorem box30328_15_gram94_run : box30328_15_gram93_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram93_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram93_left

private def box30328_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram93_left 0 0 5 7 (-80133297376361) false).map Grid.toRows)
private def box30328_15_gram94_left : Option (Grid 12) := box30328_15_gram94_leftRows.map Grid.ofRows
private theorem box30328_15_gram94_left_eq : splitChild? row30328Orientation.signs box30328_15_gram93_left 0 0 5 7 (-80133297376361) false = box30328_15_gram94_left := by decide +kernel

private def box30328_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram93_left 0 0 5 7 (-80133297376361) true).map Grid.toRows)
private def box30328_15_gram94_right : Option (Grid 12) := box30328_15_gram94_rightRows.map Grid.ofRows
private theorem box30328_15_gram94_right_eq : splitChild? row30328Orientation.signs box30328_15_gram93_left 0 0 5 7 (-80133297376361) true = box30328_15_gram94_right := by decide +kernel

private def box30328_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram94_left.bind (run row30328Orientation.signs 12 0x72a68073a0723270a8b7a6b765b7b3a772a687b5a6b5ba75))).map Grid.toRows)
private def box30328_15_gram95_run0 : Option (Grid 12) := box30328_15_gram95_run0Rows.map Grid.ofRows
private theorem box30328_15_gram95_run0_eq : (box30328_15_gram94_left.bind (run row30328Orientation.signs 12 0x72a68073a0723270a8b7a6b765b7b3a772a687b5a6b5ba75)) = box30328_15_gram95_run0 := by decide +kernel

private theorem box30328_15_gram95_run : box30328_15_gram94_left.bind (run row30328Orientation.signs 12 0x72a68073a0723270a8b7a6b765b7b3a772a687b5a6b5ba75) = box30328_15_gram95_run0 :=
  box30328_15_gram95_run0_eq

private def box30328_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram95_run0 0 0 0 5 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram95_left : Option (Grid 12) := box30328_15_gram95_leftRows.map Grid.ofRows
private theorem box30328_15_gram95_left_eq : splitChild? row30328Orientation.signs box30328_15_gram95_run0 0 0 0 5 (91084123580941) false = box30328_15_gram95_left := by decide +kernel

private def box30328_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram95_run0 0 0 0 5 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram95_right : Option (Grid 12) := box30328_15_gram95_rightRows.map Grid.ofRows
private theorem box30328_15_gram95_right_eq : splitChild? row30328Orientation.signs box30328_15_gram95_run0 0 0 0 5 (91084123580941) true = box30328_15_gram95_right := by decide +kernel

private def box30328_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram95_left.bind (run row30328Orientation.signs 21 0xa210a1b7a0b5b07571837083b052718031808750815081303120b210b0a7a0b5b0838073b05287502150))).map Grid.toRows)
private def box30328_15_gram96_run0 : Option (Grid 12) := box30328_15_gram96_run0Rows.map Grid.ofRows
private theorem box30328_15_gram96_run0_eq : (box30328_15_gram95_left.bind (run row30328Orientation.signs 21 0xa210a1b7a0b5b07571837083b052718031808750815081303120b210b0a7a0b5b0838073b05287502150)) = box30328_15_gram96_run0 := by decide +kernel

private theorem box30328_15_gram96_run : box30328_15_gram95_left.bind (run row30328Orientation.signs 21 0xa210a1b7a0b5b07571837083b052718031808750815081303120b210b0a7a0b5b0838073b05287502150) = box30328_15_gram96_run0 :=
  box30328_15_gram96_run0_eq

def box30328_15_gram96 : Tree 12 := .close 21 0xa210a1b7a0b5b07571837083b052718031808750815081303120b210b0a7a0b5b0838073b05287502150
private theorem box30328_15_gram96_checked : box30328_15_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram95_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram96_run (by decide +kernel)

private def box30328_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram95_right.bind (run row30328Orientation.signs 2 0x86506052))).map Grid.toRows)
private def box30328_15_gram97_run0 : Option (Grid 12) := box30328_15_gram97_run0Rows.map Grid.ofRows
private theorem box30328_15_gram97_run0_eq : (box30328_15_gram95_right.bind (run row30328Orientation.signs 2 0x86506052)) = box30328_15_gram97_run0 := by decide +kernel

private theorem box30328_15_gram97_run : box30328_15_gram95_right.bind (run row30328Orientation.signs 2 0x86506052) = box30328_15_gram97_run0 :=
  box30328_15_gram97_run0_eq

private def box30328_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram97_run0 0 0 0 7 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram97_left : Option (Grid 12) := box30328_15_gram97_leftRows.map Grid.ofRows
private theorem box30328_15_gram97_left_eq : splitChild? row30328Orientation.signs box30328_15_gram97_run0 0 0 0 7 (137347822306155) false = box30328_15_gram97_left := by decide +kernel

private def box30328_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram97_run0 0 0 0 7 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram97_right : Option (Grid 12) := box30328_15_gram97_rightRows.map Grid.ofRows
private theorem box30328_15_gram97_right_eq : splitChild? row30328Orientation.signs box30328_15_gram97_run0 0 0 0 7 (137347822306155) true = box30328_15_gram97_right := by decide +kernel

private def box30328_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram97_left.bind (run row30328Orientation.signs 5 0x80658073605265708750))).map Grid.toRows)
private def box30328_15_gram98_run0 : Option (Grid 12) := box30328_15_gram98_run0Rows.map Grid.ofRows
private theorem box30328_15_gram98_run0_eq : (box30328_15_gram97_left.bind (run row30328Orientation.signs 5 0x80658073605265708750)) = box30328_15_gram98_run0 := by decide +kernel

private theorem box30328_15_gram98_run : box30328_15_gram97_left.bind (run row30328Orientation.signs 5 0x80658073605265708750) = box30328_15_gram98_run0 :=
  box30328_15_gram98_run0_eq

def box30328_15_gram98 : Tree 12 := .close 5 0x80658073605265708750
private theorem box30328_15_gram98_checked : box30328_15_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram97_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram98_run (by decide +kernel)

private def box30328_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram97_right.bind (run row30328Orientation.signs 25 0x50b7b0a7b085a085ba75a8757583708385738073b05280528750825087308230532053a782b6b2a68073a672a37232707230))).map Grid.toRows)
private def box30328_15_gram99_run0 : Option (Grid 12) := box30328_15_gram99_run0Rows.map Grid.ofRows
private theorem box30328_15_gram99_run0_eq : (box30328_15_gram97_right.bind (run row30328Orientation.signs 25 0x50b7b0a7b085a085ba75a8757583708385738073b05280528750825087308230532053a782b6b2a68073a672a37232707230)) = box30328_15_gram99_run0 := by decide +kernel

private theorem box30328_15_gram99_run : box30328_15_gram97_right.bind (run row30328Orientation.signs 25 0x50b7b0a7b085a085ba75a8757583708385738073b05280528750825087308230532053a782b6b2a68073a672a37232707230) = box30328_15_gram99_run0 :=
  box30328_15_gram99_run0_eq

def box30328_15_gram99 : Tree 12 := .close 25 0x50b7b0a7b085a085ba75a8757583708385738073b05280528750825087308230532053a782b6b2a68073a672a37232707230
private theorem box30328_15_gram99_checked : box30328_15_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram99_run (by decide +kernel)

def box30328_15_gram97 : Tree 12 := .split 2 0x86506052 0 7 (137347822306155) box30328_15_gram98 box30328_15_gram99
private theorem box30328_15_gram97_checked : box30328_15_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram97_run box30328_15_gram97_left_eq box30328_15_gram97_right_eq box30328_15_gram98_checked box30328_15_gram99_checked

def box30328_15_gram95 : Tree 12 := .split 12 0x72a68073a0723270a8b7a6b765b7b3a772a687b5a6b5ba75 0 5 (91084123580941) box30328_15_gram96 box30328_15_gram97
private theorem box30328_15_gram95_checked : box30328_15_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram95_run box30328_15_gram95_left_eq box30328_15_gram95_right_eq box30328_15_gram96_checked box30328_15_gram97_checked

private def box30328_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram94_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_15_gram100_run0 : Option (Grid 12) := box30328_15_gram100_run0Rows.map Grid.ofRows
private theorem box30328_15_gram100_run0_eq : (box30328_15_gram94_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_15_gram100_run0 := by decide +kernel

private theorem box30328_15_gram100_run : box30328_15_gram94_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_15_gram100_run0 :=
  box30328_15_gram100_run0_eq

def box30328_15_gram100 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_15_gram100_checked : box30328_15_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram94_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram100_run (by decide +kernel)

def box30328_15_gram94 : Tree 12 := .split 0 0x0 5 7 (-80133297376361) box30328_15_gram95 box30328_15_gram100
private theorem box30328_15_gram94_checked : box30328_15_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram94_run box30328_15_gram94_left_eq box30328_15_gram94_right_eq box30328_15_gram95_checked box30328_15_gram100_checked

private def box30328_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram93_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a772a6a073a672a37232707230))).map Grid.toRows)
private def box30328_15_gram101_run0 : Option (Grid 12) := box30328_15_gram101_run0Rows.map Grid.ofRows
private theorem box30328_15_gram101_run0_eq : (box30328_15_gram93_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a772a6a073a672a37232707230)) = box30328_15_gram101_run0 := by decide +kernel

private theorem box30328_15_gram101_run : box30328_15_gram93_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a772a6a073a672a37232707230) = box30328_15_gram101_run0 :=
  box30328_15_gram101_run0_eq

def box30328_15_gram101 : Tree 12 := .close 11 0xa27332707230a32032a772a6a073a672a37232707230
private theorem box30328_15_gram101_checked : box30328_15_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram93_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram101_run (by decide +kernel)

def box30328_15_gram93 : Tree 12 := .split 0 0x0 0 7 (160479671668762) box30328_15_gram94 box30328_15_gram101
private theorem box30328_15_gram93_checked : box30328_15_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram91_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram93_run box30328_15_gram93_left_eq box30328_15_gram93_right_eq box30328_15_gram94_checked box30328_15_gram101_checked

def box30328_15_gram91 : Tree 12 := .split 8 0x72a6a6b7ba7575a665b775a665b765a7 0 5 (67952274218334) box30328_15_gram92 box30328_15_gram93
theorem box30328_15_gram91_checked : box30328_15_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram91_run box30328_15_gram91_left_eq box30328_15_gram91_right_eq box30328_15_gram92_checked box30328_15_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
