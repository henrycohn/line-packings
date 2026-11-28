module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram55_right.bind (run row30328Orientation.signs 5 0x72a6a6b765a771b5ba75))).map Grid.toRows)
private def box30328_18_gram99_run0 : Option (Grid 12) := box30328_18_gram99_run0Rows.map Grid.ofRows
private theorem box30328_18_gram99_run0_eq : (box30328_18_gram55_right.bind (run row30328Orientation.signs 5 0x72a6a6b765a771b5ba75)) = box30328_18_gram99_run0 := by decide +kernel

private theorem box30328_18_gram99_run : box30328_18_gram55_right.bind (run row30328Orientation.signs 5 0x72a6a6b765a771b5ba75) = box30328_18_gram99_run0 :=
  box30328_18_gram99_run0_eq

private def box30328_18_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram99_run0 0 0 0 5 (69312436210029) false).map Grid.toRows)
private def box30328_18_gram99_left : Option (Grid 12) := box30328_18_gram99_leftRows.map Grid.ofRows
private theorem box30328_18_gram99_left_eq : splitChild? row30328Orientation.signs box30328_18_gram99_run0 0 0 0 5 (69312436210029) false = box30328_18_gram99_left := by decide +kernel

private def box30328_18_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram99_run0 0 0 0 5 (69312436210029) true).map Grid.toRows)
private def box30328_18_gram99_right : Option (Grid 12) := box30328_18_gram99_rightRows.map Grid.ofRows
private theorem box30328_18_gram99_right_eq : splitChild? row30328Orientation.signs box30328_18_gram99_run0 0 0 0 5 (69312436210029) true = box30328_18_gram99_right := by decide +kernel

private def box30328_18_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram99_left.bind (run row30328Orientation.signs 10 0x5021215050212150502121505021215050212150))).map Grid.toRows)
private def box30328_18_gram100_run0 : Option (Grid 12) := box30328_18_gram100_run0Rows.map Grid.ofRows
private theorem box30328_18_gram100_run0_eq : (box30328_18_gram99_left.bind (run row30328Orientation.signs 10 0x5021215050212150502121505021215050212150)) = box30328_18_gram100_run0 := by decide +kernel

private theorem box30328_18_gram100_run : box30328_18_gram99_left.bind (run row30328Orientation.signs 10 0x5021215050212150502121505021215050212150) = box30328_18_gram100_run0 :=
  box30328_18_gram100_run0_eq

def box30328_18_gram100 : Tree 12 := .close 10 0x5021215050212150502121505021215050212150
private theorem box30328_18_gram100_checked : box30328_18_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram99_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram100_run (by decide +kernel)

private theorem box30328_18_gram101_run : box30328_18_gram99_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram99_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram99_right

private def box30328_18_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram99_right 0 0 0 7 (161302494906259) false).map Grid.toRows)
private def box30328_18_gram101_left : Option (Grid 12) := box30328_18_gram101_leftRows.map Grid.ofRows
private theorem box30328_18_gram101_left_eq : splitChild? row30328Orientation.signs box30328_18_gram99_right 0 0 0 7 (161302494906259) false = box30328_18_gram101_left := by decide +kernel

private def box30328_18_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram99_right 0 0 0 7 (161302494906259) true).map Grid.toRows)
private def box30328_18_gram101_right : Option (Grid 12) := box30328_18_gram101_rightRows.map Grid.ofRows
private theorem box30328_18_gram101_right_eq : splitChild? row30328Orientation.signs box30328_18_gram99_right 0 0 0 7 (161302494906259) true = box30328_18_gram101_right := by decide +kernel

private theorem box30328_18_gram102_run : box30328_18_gram101_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram101_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram101_left

private def box30328_18_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram101_left 0 0 5 7 (-82637645565363) false).map Grid.toRows)
private def box30328_18_gram102_left : Option (Grid 12) := box30328_18_gram102_leftRows.map Grid.ofRows
private theorem box30328_18_gram102_left_eq : splitChild? row30328Orientation.signs box30328_18_gram101_left 0 0 5 7 (-82637645565363) false = box30328_18_gram102_left := by decide +kernel

private def box30328_18_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram101_left 0 0 5 7 (-82637645565363) true).map Grid.toRows)
private def box30328_18_gram102_right : Option (Grid 12) := box30328_18_gram102_rightRows.map Grid.ofRows
private theorem box30328_18_gram102_right_eq : splitChild? row30328Orientation.signs box30328_18_gram101_left 0 0 5 7 (-82637645565363) true = box30328_18_gram102_right := by decide +kernel

private def box30328_18_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram102_left.bind (run row30328Orientation.signs 9 0xb2a672a680733270a8b7a6b765b787b5ba75))).map Grid.toRows)
private def box30328_18_gram103_run0 : Option (Grid 12) := box30328_18_gram103_run0Rows.map Grid.ofRows
private theorem box30328_18_gram103_run0_eq : (box30328_18_gram102_left.bind (run row30328Orientation.signs 9 0xb2a672a680733270a8b7a6b765b787b5ba75)) = box30328_18_gram103_run0 := by decide +kernel

private theorem box30328_18_gram103_run : box30328_18_gram102_left.bind (run row30328Orientation.signs 9 0xb2a672a680733270a8b7a6b765b787b5ba75) = box30328_18_gram103_run0 :=
  box30328_18_gram103_run0_eq

private def box30328_18_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram103_run0 0 0 0 5 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram103_left : Option (Grid 12) := box30328_18_gram103_leftRows.map Grid.ofRows
private theorem box30328_18_gram103_left_eq : splitChild? row30328Orientation.signs box30328_18_gram103_run0 0 0 0 5 (92309950884086) false = box30328_18_gram103_left := by decide +kernel

private def box30328_18_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram103_run0 0 0 0 5 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram103_right : Option (Grid 12) := box30328_18_gram103_rightRows.map Grid.ofRows
private theorem box30328_18_gram103_right_eq : splitChild? row30328Orientation.signs box30328_18_gram103_run0 0 0 0 5 (92309950884086) true = box30328_18_gram103_right := by decide +kernel

private def box30328_18_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram103_left.bind (run row30328Orientation.signs 11 0x53203210538753803180875081503120807387502150))).map Grid.toRows)
private def box30328_18_gram104_run0 : Option (Grid 12) := box30328_18_gram104_run0Rows.map Grid.ofRows
private theorem box30328_18_gram104_run0_eq : (box30328_18_gram103_left.bind (run row30328Orientation.signs 11 0x53203210538753803180875081503120807387502150)) = box30328_18_gram104_run0 := by decide +kernel

private theorem box30328_18_gram104_run : box30328_18_gram103_left.bind (run row30328Orientation.signs 11 0x53203210538753803180875081503120807387502150) = box30328_18_gram104_run0 :=
  box30328_18_gram104_run0_eq

def box30328_18_gram104 : Tree 12 := .close 11 0x53203210538753803180875081503120807387502150
private theorem box30328_18_gram104_checked : box30328_18_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram103_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram104_run (by decide +kernel)

private def box30328_18_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram103_right.bind (run row30328Orientation.signs 4 0x8650b05260522150))).map Grid.toRows)
private def box30328_18_gram105_run0 : Option (Grid 12) := box30328_18_gram105_run0Rows.map Grid.ofRows
private theorem box30328_18_gram105_run0_eq : (box30328_18_gram103_right.bind (run row30328Orientation.signs 4 0x8650b05260522150)) = box30328_18_gram105_run0 := by decide +kernel

private theorem box30328_18_gram105_run : box30328_18_gram103_right.bind (run row30328Orientation.signs 4 0x8650b05260522150) = box30328_18_gram105_run0 :=
  box30328_18_gram105_run0_eq

private def box30328_18_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram105_run0 0 0 0 7 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram105_left : Option (Grid 12) := box30328_18_gram105_leftRows.map Grid.ofRows
private theorem box30328_18_gram105_left_eq : splitChild? row30328Orientation.signs box30328_18_gram105_run0 0 0 0 7 (138304980232201) false = box30328_18_gram105_left := by decide +kernel

private def box30328_18_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram105_run0 0 0 0 7 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram105_right : Option (Grid 12) := box30328_18_gram105_rightRows.map Grid.ofRows
private theorem box30328_18_gram105_right_eq : splitChild? row30328Orientation.signs box30328_18_gram105_run0 0 0 0 7 (138304980232201) true = box30328_18_gram105_right := by decide +kernel

private def box30328_18_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram105_left.bind (run row30328Orientation.signs 11 0x60b8b0a7a085a8758073a07260727251875071507120))).map Grid.toRows)
private def box30328_18_gram106_run0 : Option (Grid 12) := box30328_18_gram106_run0Rows.map Grid.ofRows
private theorem box30328_18_gram106_run0_eq : (box30328_18_gram105_left.bind (run row30328Orientation.signs 11 0x60b8b0a7a085a8758073a07260727251875071507120)) = box30328_18_gram106_run0 := by decide +kernel

private theorem box30328_18_gram106_run : box30328_18_gram105_left.bind (run row30328Orientation.signs 11 0x60b8b0a7a085a8758073a07260727251875071507120) = box30328_18_gram106_run0 :=
  box30328_18_gram106_run0_eq

def box30328_18_gram106 : Tree 12 := .close 11 0x60b8b0a7a085a8758073a07260727251875071507120
private theorem box30328_18_gram106_checked : box30328_18_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram105_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram106_run (by decide +kernel)

private def box30328_18_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram105_right.bind (run row30328Orientation.signs 14 0x852082b6857382738073875086508730532053a78073a37232707230))).map Grid.toRows)
private def box30328_18_gram107_run0 : Option (Grid 12) := box30328_18_gram107_run0Rows.map Grid.ofRows
private theorem box30328_18_gram107_run0_eq : (box30328_18_gram105_right.bind (run row30328Orientation.signs 14 0x852082b6857382738073875086508730532053a78073a37232707230)) = box30328_18_gram107_run0 := by decide +kernel

private theorem box30328_18_gram107_run : box30328_18_gram105_right.bind (run row30328Orientation.signs 14 0x852082b6857382738073875086508730532053a78073a37232707230) = box30328_18_gram107_run0 :=
  box30328_18_gram107_run0_eq

def box30328_18_gram107 : Tree 12 := .close 14 0x852082b6857382738073875086508730532053a78073a37232707230
private theorem box30328_18_gram107_checked : box30328_18_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram105_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram107_run (by decide +kernel)

def box30328_18_gram105 : Tree 12 := .split 4 0x8650b05260522150 0 7 (138304980232201) box30328_18_gram106 box30328_18_gram107
private theorem box30328_18_gram105_checked : box30328_18_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram103_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram105_run box30328_18_gram105_left_eq box30328_18_gram105_right_eq box30328_18_gram106_checked box30328_18_gram107_checked

def box30328_18_gram103 : Tree 12 := .split 9 0xb2a672a680733270a8b7a6b765b787b5ba75 0 5 (92309950884086) box30328_18_gram104 box30328_18_gram105
private theorem box30328_18_gram103_checked : box30328_18_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram102_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram103_run box30328_18_gram103_left_eq box30328_18_gram103_right_eq box30328_18_gram104_checked box30328_18_gram105_checked

private def box30328_18_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram102_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_18_gram108_run0 : Option (Grid 12) := box30328_18_gram108_run0Rows.map Grid.ofRows
private theorem box30328_18_gram108_run0_eq : (box30328_18_gram102_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_18_gram108_run0 := by decide +kernel

private theorem box30328_18_gram108_run : box30328_18_gram102_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_18_gram108_run0 :=
  box30328_18_gram108_run0_eq

def box30328_18_gram108 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_18_gram108_checked : box30328_18_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram102_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram108_run (by decide +kernel)

def box30328_18_gram102 : Tree 12 := .split 0 0x0 5 7 (-82637645565363) box30328_18_gram103 box30328_18_gram108
private theorem box30328_18_gram102_checked : box30328_18_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram101_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram102_run box30328_18_gram102_left_eq box30328_18_gram102_right_eq box30328_18_gram103_checked box30328_18_gram108_checked

private def box30328_18_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram101_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230))).map Grid.toRows)
private def box30328_18_gram109_run0 : Option (Grid 12) := box30328_18_gram109_run0Rows.map Grid.ofRows
private theorem box30328_18_gram109_run0_eq : (box30328_18_gram101_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230)) = box30328_18_gram109_run0 := by decide +kernel

private theorem box30328_18_gram109_run : box30328_18_gram101_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230) = box30328_18_gram109_run0 :=
  box30328_18_gram109_run0_eq

def box30328_18_gram109 : Tree 12 := .close 9 0xa27332707230a32032a7a073a37232707230
private theorem box30328_18_gram109_checked : box30328_18_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram101_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram109_run (by decide +kernel)

def box30328_18_gram101 : Tree 12 := .split 0 0x0 0 7 (161302494906259) box30328_18_gram102 box30328_18_gram109
private theorem box30328_18_gram101_checked : box30328_18_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram99_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram101_run box30328_18_gram101_left_eq box30328_18_gram101_right_eq box30328_18_gram102_checked box30328_18_gram109_checked

def box30328_18_gram99 : Tree 12 := .split 5 0x72a6a6b765a771b5ba75 0 5 (69312436210029) box30328_18_gram100 box30328_18_gram101
theorem box30328_18_gram99_checked : box30328_18_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram55_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram99_run box30328_18_gram99_left_eq box30328_18_gram99_right_eq box30328_18_gram100_checked box30328_18_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
