module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram87_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_22_gram141_run0 : Option (Grid 12) := box30328_22_gram141_run0Rows.map Grid.ofRows
private theorem box30328_22_gram141_run0_eq : (box30328_22_gram87_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_22_gram141_run0 := by decide +kernel

private theorem box30328_22_gram141_run : box30328_22_gram87_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_22_gram141_run0 :=
  box30328_22_gram141_run0_eq

private def box30328_22_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram141_run0 0 0 0 5 (71131076820883) false).map Grid.toRows)
private def box30328_22_gram141_left : Option (Grid 12) := box30328_22_gram141_leftRows.map Grid.ofRows
private theorem box30328_22_gram141_left_eq : splitChild? row30328Orientation.signs box30328_22_gram141_run0 0 0 0 5 (71131076820883) false = box30328_22_gram141_left := by decide +kernel

private def box30328_22_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram141_run0 0 0 0 5 (71131076820883) true).map Grid.toRows)
private def box30328_22_gram141_right : Option (Grid 12) := box30328_22_gram141_rightRows.map Grid.ofRows
private theorem box30328_22_gram141_right_eq : splitChild? row30328Orientation.signs box30328_22_gram141_run0 0 0 0 5 (71131076820883) true = box30328_22_gram141_right := by decide +kernel

private def box30328_22_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram141_left.bind (run row30328Orientation.signs 8 0x20512150502121505021215050212150))).map Grid.toRows)
private def box30328_22_gram142_run0 : Option (Grid 12) := box30328_22_gram142_run0Rows.map Grid.ofRows
private theorem box30328_22_gram142_run0_eq : (box30328_22_gram141_left.bind (run row30328Orientation.signs 8 0x20512150502121505021215050212150)) = box30328_22_gram142_run0 := by decide +kernel

private theorem box30328_22_gram142_run : box30328_22_gram141_left.bind (run row30328Orientation.signs 8 0x20512150502121505021215050212150) = box30328_22_gram142_run0 :=
  box30328_22_gram142_run0_eq

def box30328_22_gram142 : Tree 12 := .close 8 0x20512150502121505021215050212150
private theorem box30328_22_gram142_checked : box30328_22_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram141_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram142_run (by decide +kernel)

private theorem box30328_22_gram143_run : box30328_22_gram141_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram141_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram141_right

private def box30328_22_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram141_right 0 0 0 7 (162401289652454) false).map Grid.toRows)
private def box30328_22_gram143_left : Option (Grid 12) := box30328_22_gram143_leftRows.map Grid.ofRows
private theorem box30328_22_gram143_left_eq : splitChild? row30328Orientation.signs box30328_22_gram141_right 0 0 0 7 (162401289652454) false = box30328_22_gram143_left := by decide +kernel

private def box30328_22_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram141_right 0 0 0 7 (162401289652454) true).map Grid.toRows)
private def box30328_22_gram143_right : Option (Grid 12) := box30328_22_gram143_rightRows.map Grid.ofRows
private theorem box30328_22_gram143_right_eq : splitChild? row30328Orientation.signs box30328_22_gram141_right 0 0 0 7 (162401289652454) true = box30328_22_gram143_right := by decide +kernel

private theorem box30328_22_gram144_run : box30328_22_gram143_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram143_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram143_left

private def box30328_22_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram143_left 0 0 5 7 (-86072190764855) false).map Grid.toRows)
private def box30328_22_gram144_left : Option (Grid 12) := box30328_22_gram144_leftRows.map Grid.ofRows
private theorem box30328_22_gram144_left_eq : splitChild? row30328Orientation.signs box30328_22_gram143_left 0 0 5 7 (-86072190764855) false = box30328_22_gram144_left := by decide +kernel

private def box30328_22_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram143_left 0 0 5 7 (-86072190764855) true).map Grid.toRows)
private def box30328_22_gram144_right : Option (Grid 12) := box30328_22_gram144_rightRows.map Grid.ofRows
private theorem box30328_22_gram144_right_eq : splitChild? row30328Orientation.signs box30328_22_gram143_left 0 0 5 7 (-86072190764855) true = box30328_22_gram144_right := by decide +kernel

private def box30328_22_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram144_left.bind (run row30328Orientation.signs 10 0xb2a672a686758073a8b7a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_22_gram145_run0 : Option (Grid 12) := box30328_22_gram145_run0Rows.map Grid.ofRows
private theorem box30328_22_gram145_run0_eq : (box30328_22_gram144_left.bind (run row30328Orientation.signs 10 0xb2a672a686758073a8b7a6b765b7b3a787b5ba75)) = box30328_22_gram145_run0 := by decide +kernel

private theorem box30328_22_gram145_run : box30328_22_gram144_left.bind (run row30328Orientation.signs 10 0xb2a672a686758073a8b7a6b765b7b3a787b5ba75) = box30328_22_gram145_run0 :=
  box30328_22_gram145_run0_eq

private def box30328_22_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram145_run0 0 0 0 5 (93948630028776) false).map Grid.toRows)
private def box30328_22_gram145_left : Option (Grid 12) := box30328_22_gram145_leftRows.map Grid.ofRows
private theorem box30328_22_gram145_left_eq : splitChild? row30328Orientation.signs box30328_22_gram145_run0 0 0 0 5 (93948630028776) false = box30328_22_gram145_left := by decide +kernel

private def box30328_22_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram145_run0 0 0 0 5 (93948630028776) true).map Grid.toRows)
private def box30328_22_gram145_right : Option (Grid 12) := box30328_22_gram145_rightRows.map Grid.ofRows
private theorem box30328_22_gram145_right_eq : splitChild? row30328Orientation.signs box30328_22_gram145_run0 0 0 0 5 (93948630028776) true = box30328_22_gram145_right := by decide +kernel

private def box30328_22_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram145_left.bind (run row30328Orientation.signs 19 0x76326320321060b8b0a7a0858073638031808750865081503120a8b78073b052605287502150))).map Grid.toRows)
private def box30328_22_gram146_run0 : Option (Grid 12) := box30328_22_gram146_run0Rows.map Grid.ofRows
private theorem box30328_22_gram146_run0_eq : (box30328_22_gram145_left.bind (run row30328Orientation.signs 19 0x76326320321060b8b0a7a0858073638031808750865081503120a8b78073b052605287502150)) = box30328_22_gram146_run0 := by decide +kernel

private theorem box30328_22_gram146_run : box30328_22_gram145_left.bind (run row30328Orientation.signs 19 0x76326320321060b8b0a7a0858073638031808750865081503120a8b78073b052605287502150) = box30328_22_gram146_run0 :=
  box30328_22_gram146_run0_eq

def box30328_22_gram146 : Tree 12 := .close 19 0x76326320321060b8b0a7a0858073638031808750865081503120a8b78073b052605287502150
private theorem box30328_22_gram146_checked : box30328_22_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram146_run (by decide +kernel)

private def box30328_22_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram145_right.bind (run row30328Orientation.signs 1 0xb052))).map Grid.toRows)
private def box30328_22_gram147_run0 : Option (Grid 12) := box30328_22_gram147_run0Rows.map Grid.ofRows
private theorem box30328_22_gram147_run0_eq : (box30328_22_gram145_right.bind (run row30328Orientation.signs 1 0xb052)) = box30328_22_gram147_run0 := by decide +kernel

private theorem box30328_22_gram147_run : box30328_22_gram145_right.bind (run row30328Orientation.signs 1 0xb052) = box30328_22_gram147_run0 :=
  box30328_22_gram147_run0_eq

private def box30328_22_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram147_run0 0 0 0 7 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram147_left : Option (Grid 12) := box30328_22_gram147_leftRows.map Grid.ofRows
private theorem box30328_22_gram147_left_eq : splitChild? row30328Orientation.signs box30328_22_gram147_run0 0 0 0 7 (139583736444561) false = box30328_22_gram147_left := by decide +kernel

private def box30328_22_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram147_run0 0 0 0 7 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram147_right : Option (Grid 12) := box30328_22_gram147_rightRows.map Grid.ofRows
private theorem box30328_22_gram147_right_eq : splitChild? row30328Orientation.signs box30328_22_gram147_run0 0 0 0 7 (139583736444561) true = box30328_22_gram147_right := by decide +kernel

private def box30328_22_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram147_left.bind (run row30328Orientation.signs 11 0x76507620652060b8b0a7a085a8758073a07260728750))).map Grid.toRows)
private def box30328_22_gram148_run0 : Option (Grid 12) := box30328_22_gram148_run0Rows.map Grid.ofRows
private theorem box30328_22_gram148_run0_eq : (box30328_22_gram147_left.bind (run row30328Orientation.signs 11 0x76507620652060b8b0a7a085a8758073a07260728750)) = box30328_22_gram148_run0 := by decide +kernel

private theorem box30328_22_gram148_run : box30328_22_gram147_left.bind (run row30328Orientation.signs 11 0x76507620652060b8b0a7a085a8758073a07260728750) = box30328_22_gram148_run0 :=
  box30328_22_gram148_run0_eq

def box30328_22_gram148 : Tree 12 := .close 11 0x76507620652060b8b0a7a085a8758073a07260728750
private theorem box30328_22_gram148_checked : box30328_22_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram147_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram148_run (by decide +kernel)

private def box30328_22_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram147_right.bind (run row30328Orientation.signs 23 0x605353626052653265703250763063b853b76587b3878675875360728730532053a772a68073a672a37232707230))).map Grid.toRows)
private def box30328_22_gram149_run0 : Option (Grid 12) := box30328_22_gram149_run0Rows.map Grid.ofRows
private theorem box30328_22_gram149_run0_eq : (box30328_22_gram147_right.bind (run row30328Orientation.signs 23 0x605353626052653265703250763063b853b76587b3878675875360728730532053a772a68073a672a37232707230)) = box30328_22_gram149_run0 := by decide +kernel

private theorem box30328_22_gram149_run : box30328_22_gram147_right.bind (run row30328Orientation.signs 23 0x605353626052653265703250763063b853b76587b3878675875360728730532053a772a68073a672a37232707230) = box30328_22_gram149_run0 :=
  box30328_22_gram149_run0_eq

def box30328_22_gram149 : Tree 12 := .close 23 0x605353626052653265703250763063b853b76587b3878675875360728730532053a772a68073a672a37232707230
private theorem box30328_22_gram149_checked : box30328_22_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram147_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram149_run (by decide +kernel)

def box30328_22_gram147 : Tree 12 := .split 1 0xb052 0 7 (139583736444561) box30328_22_gram148 box30328_22_gram149
private theorem box30328_22_gram147_checked : box30328_22_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram145_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram147_run box30328_22_gram147_left_eq box30328_22_gram147_right_eq box30328_22_gram148_checked box30328_22_gram149_checked

def box30328_22_gram145 : Tree 12 := .split 10 0xb2a672a686758073a8b7a6b765b7b3a787b5ba75 0 5 (93948630028776) box30328_22_gram146 box30328_22_gram147
private theorem box30328_22_gram145_checked : box30328_22_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram144_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram145_run box30328_22_gram145_left_eq box30328_22_gram145_right_eq box30328_22_gram146_checked box30328_22_gram147_checked

private def box30328_22_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram144_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_22_gram150_run0 : Option (Grid 12) := box30328_22_gram150_run0Rows.map Grid.ofRows
private theorem box30328_22_gram150_run0_eq : (box30328_22_gram144_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_22_gram150_run0 := by decide +kernel

private theorem box30328_22_gram150_run : box30328_22_gram144_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_22_gram150_run0 :=
  box30328_22_gram150_run0_eq

def box30328_22_gram150 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_22_gram150_checked : box30328_22_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram144_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram150_run (by decide +kernel)

def box30328_22_gram144 : Tree 12 := .split 0 0x0 5 7 (-86072190764855) box30328_22_gram145 box30328_22_gram150
private theorem box30328_22_gram144_checked : box30328_22_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram143_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram144_run box30328_22_gram144_left_eq box30328_22_gram144_right_eq box30328_22_gram145_checked box30328_22_gram150_checked

private def box30328_22_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram143_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230))).map Grid.toRows)
private def box30328_22_gram151_run0 : Option (Grid 12) := box30328_22_gram151_run0Rows.map Grid.ofRows
private theorem box30328_22_gram151_run0_eq : (box30328_22_gram143_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230)) = box30328_22_gram151_run0 := by decide +kernel

private theorem box30328_22_gram151_run : box30328_22_gram143_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230) = box30328_22_gram151_run0 :=
  box30328_22_gram151_run0_eq

def box30328_22_gram151 : Tree 12 := .close 7 0x723032a772a6a672a37232707230
private theorem box30328_22_gram151_checked : box30328_22_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram143_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram151_run (by decide +kernel)

def box30328_22_gram143 : Tree 12 := .split 0 0x0 0 7 (162401289652454) box30328_22_gram144 box30328_22_gram151
private theorem box30328_22_gram143_checked : box30328_22_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram141_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram143_run box30328_22_gram143_left_eq box30328_22_gram143_right_eq box30328_22_gram144_checked box30328_22_gram151_checked

def box30328_22_gram141 : Tree 12 := .split 1 0x65a7 0 5 (71131076820883) box30328_22_gram142 box30328_22_gram143
theorem box30328_22_gram141_checked : box30328_22_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram87_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram141_run box30328_22_gram141_left_eq box30328_22_gram141_right_eq box30328_22_gram142_checked box30328_22_gram143_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
