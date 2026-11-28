module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram55_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75))).map Grid.toRows)
private def box30328_17_gram93_run0 : Option (Grid 12) := box30328_17_gram93_run0Rows.map Grid.ofRows
private theorem box30328_17_gram93_run0_eq : (box30328_17_gram55_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75)) = box30328_17_gram93_run0 := by decide +kernel

private theorem box30328_17_gram93_run : box30328_17_gram55_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75) = box30328_17_gram93_run0 :=
  box30328_17_gram93_run0_eq

private def box30328_17_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram93_run0 0 0 0 5 (68858685215994) false).map Grid.toRows)
private def box30328_17_gram93_left : Option (Grid 12) := box30328_17_gram93_leftRows.map Grid.ofRows
private theorem box30328_17_gram93_left_eq : splitChild? row30328Orientation.signs box30328_17_gram93_run0 0 0 0 5 (68858685215994) false = box30328_17_gram93_left := by decide +kernel

private def box30328_17_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram93_run0 0 0 0 5 (68858685215994) true).map Grid.toRows)
private def box30328_17_gram93_right : Option (Grid 12) := box30328_17_gram93_rightRows.map Grid.ofRows
private theorem box30328_17_gram93_right_eq : splitChild? row30328Orientation.signs box30328_17_gram93_run0 0 0 0 5 (68858685215994) true = box30328_17_gram93_right := by decide +kernel

private def box30328_17_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram93_left.bind (run row30328Orientation.signs 11 0x21505021215050212150502121505021215050212150))).map Grid.toRows)
private def box30328_17_gram94_run0 : Option (Grid 12) := box30328_17_gram94_run0Rows.map Grid.ofRows
private theorem box30328_17_gram94_run0_eq : (box30328_17_gram93_left.bind (run row30328Orientation.signs 11 0x21505021215050212150502121505021215050212150)) = box30328_17_gram94_run0 := by decide +kernel

private theorem box30328_17_gram94_run : box30328_17_gram93_left.bind (run row30328Orientation.signs 11 0x21505021215050212150502121505021215050212150) = box30328_17_gram94_run0 :=
  box30328_17_gram94_run0_eq

def box30328_17_gram94 : Tree 12 := .close 11 0x21505021215050212150502121505021215050212150
private theorem box30328_17_gram94_checked : box30328_17_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram93_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram94_run (by decide +kernel)

private theorem box30328_17_gram95_run : box30328_17_gram93_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram93_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram93_right

private def box30328_17_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram93_right 0 0 0 7 (161028099272603) false).map Grid.toRows)
private def box30328_17_gram95_left : Option (Grid 12) := box30328_17_gram95_leftRows.map Grid.ofRows
private theorem box30328_17_gram95_left_eq : splitChild? row30328Orientation.signs box30328_17_gram93_right 0 0 0 7 (161028099272603) false = box30328_17_gram95_left := by decide +kernel

private def box30328_17_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram93_right 0 0 0 7 (161028099272603) true).map Grid.toRows)
private def box30328_17_gram95_right : Option (Grid 12) := box30328_17_gram95_rightRows.map Grid.ofRows
private theorem box30328_17_gram95_right_eq : splitChild? row30328Orientation.signs box30328_17_gram93_right 0 0 0 7 (161028099272603) true = box30328_17_gram95_right := by decide +kernel

private theorem box30328_17_gram96_run : box30328_17_gram95_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram95_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram95_left

private def box30328_17_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram95_left 0 0 5 7 (-81796091322116) false).map Grid.toRows)
private def box30328_17_gram96_left : Option (Grid 12) := box30328_17_gram96_leftRows.map Grid.ofRows
private theorem box30328_17_gram96_left_eq : splitChild? row30328Orientation.signs box30328_17_gram95_left 0 0 5 7 (-81796091322116) false = box30328_17_gram96_left := by decide +kernel

private def box30328_17_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram95_left 0 0 5 7 (-81796091322116) true).map Grid.toRows)
private def box30328_17_gram96_right : Option (Grid 12) := box30328_17_gram96_rightRows.map Grid.ofRows
private theorem box30328_17_gram96_right_eq : splitChild? row30328Orientation.signs box30328_17_gram95_left 0 0 5 7 (-81796091322116) true = box30328_17_gram96_right := by decide +kernel

private def box30328_17_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram96_left.bind (run row30328Orientation.signs 8 0xb2a672a68073a8b7a6b765b787b5ba75))).map Grid.toRows)
private def box30328_17_gram97_run0 : Option (Grid 12) := box30328_17_gram97_run0Rows.map Grid.ofRows
private theorem box30328_17_gram97_run0_eq : (box30328_17_gram96_left.bind (run row30328Orientation.signs 8 0xb2a672a68073a8b7a6b765b787b5ba75)) = box30328_17_gram97_run0 := by decide +kernel

private theorem box30328_17_gram97_run : box30328_17_gram96_left.bind (run row30328Orientation.signs 8 0xb2a672a68073a8b7a6b765b787b5ba75) = box30328_17_gram97_run0 :=
  box30328_17_gram97_run0_eq

private def box30328_17_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram97_run0 0 0 0 5 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram97_left : Option (Grid 12) := box30328_17_gram97_leftRows.map Grid.ofRows
private theorem box30328_17_gram97_left_eq : splitChild? row30328Orientation.signs box30328_17_gram97_run0 0 0 0 5 (91901038730146) false = box30328_17_gram97_left := by decide +kernel

private def box30328_17_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram97_run0 0 0 0 5 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram97_right : Option (Grid 12) := box30328_17_gram97_rightRows.map Grid.ofRows
private theorem box30328_17_gram97_right_eq : splitChild? row30328Orientation.signs box30328_17_gram97_run0 0 0 0 5 (91901038730146) true = box30328_17_gram97_right := by decide +kernel

private def box30328_17_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram97_left.bind (run row30328Orientation.signs 12 0x532032105387538031808750815031203210807387502150))).map Grid.toRows)
private def box30328_17_gram98_run0 : Option (Grid 12) := box30328_17_gram98_run0Rows.map Grid.ofRows
private theorem box30328_17_gram98_run0_eq : (box30328_17_gram97_left.bind (run row30328Orientation.signs 12 0x532032105387538031808750815031203210807387502150)) = box30328_17_gram98_run0 := by decide +kernel

private theorem box30328_17_gram98_run : box30328_17_gram97_left.bind (run row30328Orientation.signs 12 0x532032105387538031808750815031203210807387502150) = box30328_17_gram98_run0 :=
  box30328_17_gram98_run0_eq

def box30328_17_gram98 : Tree 12 := .close 12 0x532032105387538031808750815031203210807387502150
private theorem box30328_17_gram98_checked : box30328_17_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram97_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram98_run (by decide +kernel)

private def box30328_17_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram97_right.bind (run row30328Orientation.signs 4 0x8650b05260522150))).map Grid.toRows)
private def box30328_17_gram99_run0 : Option (Grid 12) := box30328_17_gram99_run0Rows.map Grid.ofRows
private theorem box30328_17_gram99_run0_eq : (box30328_17_gram97_right.bind (run row30328Orientation.signs 4 0x8650b05260522150)) = box30328_17_gram99_run0 := by decide +kernel

private theorem box30328_17_gram99_run : box30328_17_gram97_right.bind (run row30328Orientation.signs 4 0x8650b05260522150) = box30328_17_gram99_run0 :=
  box30328_17_gram99_run0_eq

private def box30328_17_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram99_run0 0 0 0 7 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram99_left : Option (Grid 12) := box30328_17_gram99_leftRows.map Grid.ofRows
private theorem box30328_17_gram99_left_eq : splitChild? row30328Orientation.signs box30328_17_gram99_run0 0 0 0 7 (137985745758451) false = box30328_17_gram99_left := by decide +kernel

private def box30328_17_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram99_run0 0 0 0 7 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram99_right : Option (Grid 12) := box30328_17_gram99_rightRows.map Grid.ofRows
private theorem box30328_17_gram99_right_eq : splitChild? row30328Orientation.signs box30328_17_gram99_run0 0 0 0 7 (137985745758451) true = box30328_17_gram99_right := by decide +kernel

private def box30328_17_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram99_left.bind (run row30328Orientation.signs 12 0x60b8b0a7a085a8758073a072607272518570875071507120))).map Grid.toRows)
private def box30328_17_gram100_run0 : Option (Grid 12) := box30328_17_gram100_run0Rows.map Grid.ofRows
private theorem box30328_17_gram100_run0_eq : (box30328_17_gram99_left.bind (run row30328Orientation.signs 12 0x60b8b0a7a085a8758073a072607272518570875071507120)) = box30328_17_gram100_run0 := by decide +kernel

private theorem box30328_17_gram100_run : box30328_17_gram99_left.bind (run row30328Orientation.signs 12 0x60b8b0a7a085a8758073a072607272518570875071507120) = box30328_17_gram100_run0 :=
  box30328_17_gram100_run0_eq

def box30328_17_gram100 : Tree 12 := .close 12 0x60b8b0a7a085a8758073a072607272518570875071507120
private theorem box30328_17_gram100_checked : box30328_17_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram99_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram100_run (by decide +kernel)

private def box30328_17_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram99_right.bind (run row30328Orientation.signs 26 0x60b8b0a7b085a085ba75a8757583857380736072805287508650825087308230532053a782b6b2a672a68073a672a37232707230))).map Grid.toRows)
private def box30328_17_gram101_run0 : Option (Grid 12) := box30328_17_gram101_run0Rows.map Grid.ofRows
private theorem box30328_17_gram101_run0_eq : (box30328_17_gram99_right.bind (run row30328Orientation.signs 26 0x60b8b0a7b085a085ba75a8757583857380736072805287508650825087308230532053a782b6b2a672a68073a672a37232707230)) = box30328_17_gram101_run0 := by decide +kernel

private theorem box30328_17_gram101_run : box30328_17_gram99_right.bind (run row30328Orientation.signs 26 0x60b8b0a7b085a085ba75a8757583857380736072805287508650825087308230532053a782b6b2a672a68073a672a37232707230) = box30328_17_gram101_run0 :=
  box30328_17_gram101_run0_eq

def box30328_17_gram101 : Tree 12 := .close 26 0x60b8b0a7b085a085ba75a8757583857380736072805287508650825087308230532053a782b6b2a672a68073a672a37232707230
private theorem box30328_17_gram101_checked : box30328_17_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram99_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram101_run (by decide +kernel)

def box30328_17_gram99 : Tree 12 := .split 4 0x8650b05260522150 0 7 (137985745758451) box30328_17_gram100 box30328_17_gram101
private theorem box30328_17_gram99_checked : box30328_17_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram97_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram99_run box30328_17_gram99_left_eq box30328_17_gram99_right_eq box30328_17_gram100_checked box30328_17_gram101_checked

def box30328_17_gram97 : Tree 12 := .split 8 0xb2a672a68073a8b7a6b765b787b5ba75 0 5 (91901038730146) box30328_17_gram98 box30328_17_gram99
private theorem box30328_17_gram97_checked : box30328_17_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram96_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram97_run box30328_17_gram97_left_eq box30328_17_gram97_right_eq box30328_17_gram98_checked box30328_17_gram99_checked

private def box30328_17_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram96_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_17_gram102_run0 : Option (Grid 12) := box30328_17_gram102_run0Rows.map Grid.ofRows
private theorem box30328_17_gram102_run0_eq : (box30328_17_gram96_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_17_gram102_run0 := by decide +kernel

private theorem box30328_17_gram102_run : box30328_17_gram96_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_17_gram102_run0 :=
  box30328_17_gram102_run0_eq

def box30328_17_gram102 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_17_gram102_checked : box30328_17_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram96_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram102_run (by decide +kernel)

def box30328_17_gram96 : Tree 12 := .split 0 0x0 5 7 (-81796091322116) box30328_17_gram97 box30328_17_gram102
private theorem box30328_17_gram96_checked : box30328_17_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram95_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram96_run box30328_17_gram96_left_eq box30328_17_gram96_right_eq box30328_17_gram97_checked box30328_17_gram102_checked

private def box30328_17_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram95_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230))).map Grid.toRows)
private def box30328_17_gram103_run0 : Option (Grid 12) := box30328_17_gram103_run0Rows.map Grid.ofRows
private theorem box30328_17_gram103_run0_eq : (box30328_17_gram95_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230)) = box30328_17_gram103_run0 := by decide +kernel

private theorem box30328_17_gram103_run : box30328_17_gram95_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230) = box30328_17_gram103_run0 :=
  box30328_17_gram103_run0_eq

def box30328_17_gram103 : Tree 12 := .close 9 0xa27332707230a32032a7a073a37232707230
private theorem box30328_17_gram103_checked : box30328_17_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram95_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram103_run (by decide +kernel)

def box30328_17_gram95 : Tree 12 := .split 0 0x0 0 7 (161028099272603) box30328_17_gram96 box30328_17_gram103
private theorem box30328_17_gram95_checked : box30328_17_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram93_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram95_run box30328_17_gram95_left_eq box30328_17_gram95_right_eq box30328_17_gram96_checked box30328_17_gram103_checked

def box30328_17_gram93 : Tree 12 := .split 4 0x72a6a6b765a7ba75 0 5 (68858685215994) box30328_17_gram94 box30328_17_gram95
theorem box30328_17_gram93_checked : box30328_17_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram55_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram93_run box30328_17_gram93_left_eq box30328_17_gram93_right_eq box30328_17_gram94_checked box30328_17_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
