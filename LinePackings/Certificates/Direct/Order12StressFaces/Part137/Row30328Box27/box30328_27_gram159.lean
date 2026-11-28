module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram135_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_27_gram159_run0 : Option (Grid 12) := box30328_27_gram159_run0Rows.map Grid.ofRows
private theorem box30328_27_gram159_run0_eq : (box30328_27_gram135_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_27_gram159_run0 := by decide +kernel

private theorem box30328_27_gram159_run : box30328_27_gram135_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_27_gram159_run0 :=
  box30328_27_gram159_run0_eq

private def box30328_27_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram159_run0 0 0 0 5 (96003797649717) false).map Grid.toRows)
private def box30328_27_gram159_left : Option (Grid 12) := box30328_27_gram159_leftRows.map Grid.ofRows
private theorem box30328_27_gram159_left_eq : splitChild? row30328Orientation.signs box30328_27_gram159_run0 0 0 0 5 (96003797649717) false = box30328_27_gram159_left := by decide +kernel

private def box30328_27_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram159_run0 0 0 0 5 (96003797649717) true).map Grid.toRows)
private def box30328_27_gram159_right : Option (Grid 12) := box30328_27_gram159_rightRows.map Grid.ofRows
private theorem box30328_27_gram159_right_eq : splitChild? row30328Orientation.signs box30328_27_gram159_run0 0 0 0 5 (96003797649717) true = box30328_27_gram159_right := by decide +kernel

private def box30328_27_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram159_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_27_gram160_run0 : Option (Grid 12) := box30328_27_gram160_run0Rows.map Grid.ofRows
private theorem box30328_27_gram160_run0_eq : (box30328_27_gram159_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_27_gram160_run0 := by decide +kernel

private theorem box30328_27_gram160_run : box30328_27_gram159_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_27_gram160_run0 :=
  box30328_27_gram160_run0_eq

private def box30328_27_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram160_run0 0 0 0 7 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram160_left : Option (Grid 12) := box30328_27_gram160_leftRows.map Grid.ofRows
private theorem box30328_27_gram160_left_eq : splitChild? row30328Orientation.signs box30328_27_gram160_run0 0 0 0 7 (141186272924059) false = box30328_27_gram160_left := by decide +kernel

private def box30328_27_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram160_run0 0 0 0 7 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram160_right : Option (Grid 12) := box30328_27_gram160_rightRows.map Grid.ofRows
private theorem box30328_27_gram160_right_eq : splitChild? row30328Orientation.signs box30328_27_gram160_run0 0 0 0 7 (141186272924059) true = box30328_27_gram160_right := by decide +kernel

private def box30328_27_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram160_left.bind (run row30328Orientation.signs 1 0xa072))).map Grid.toRows)
private def box30328_27_gram161_run0 : Option (Grid 12) := box30328_27_gram161_run0Rows.map Grid.ofRows
private theorem box30328_27_gram161_run0_eq : (box30328_27_gram160_left.bind (run row30328Orientation.signs 1 0xa072)) = box30328_27_gram161_run0 := by decide +kernel

private theorem box30328_27_gram161_run : box30328_27_gram160_left.bind (run row30328Orientation.signs 1 0xa072) = box30328_27_gram161_run0 :=
  box30328_27_gram161_run0_eq

private def box30328_27_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram161_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram161_left : Option (Grid 12) := box30328_27_gram161_leftRows.map Grid.ofRows
private theorem box30328_27_gram161_left_eq : splitChild? row30328Orientation.signs box30328_27_gram161_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram161_left := by decide +kernel

private def box30328_27_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram161_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram161_right : Option (Grid 12) := box30328_27_gram161_rightRows.map Grid.ofRows
private theorem box30328_27_gram161_right_eq : splitChild? row30328Orientation.signs box30328_27_gram161_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram161_right := by decide +kernel

private def box30328_27_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram161_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_27_gram162_run0 : Option (Grid 12) := box30328_27_gram162_run0Rows.map Grid.ofRows
private theorem box30328_27_gram162_run0_eq : (box30328_27_gram161_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_27_gram162_run0 := by decide +kernel

private theorem box30328_27_gram162_run : box30328_27_gram161_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_27_gram162_run0 :=
  box30328_27_gram162_run0_eq

private def box30328_27_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram162_run0 0 0 0 5 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram162_left : Option (Grid 12) := box30328_27_gram162_leftRows.map Grid.ofRows
private theorem box30328_27_gram162_left_eq : splitChild? row30328Orientation.signs box30328_27_gram162_run0 0 0 0 5 (84708178831131) false = box30328_27_gram162_left := by decide +kernel

private def box30328_27_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram162_run0 0 0 0 5 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram162_right : Option (Grid 12) := box30328_27_gram162_rightRows.map Grid.ofRows
private theorem box30328_27_gram162_right_eq : splitChild? row30328Orientation.signs box30328_27_gram162_run0 0 0 0 5 (84708178831131) true = box30328_27_gram162_right := by decide +kernel

private theorem box30328_27_gram163_run : box30328_27_gram162_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram162_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram162_left

private def box30328_27_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram162_left 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram163_left : Option (Grid 12) := box30328_27_gram163_leftRows.map Grid.ofRows
private theorem box30328_27_gram163_left_eq : splitChild? row30328Orientation.signs box30328_27_gram162_left 0 0 0 7 (129890654105473) false = box30328_27_gram163_left := by decide +kernel

private def box30328_27_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram162_left 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram163_right : Option (Grid 12) := box30328_27_gram163_rightRows.map Grid.ofRows
private theorem box30328_27_gram163_right_eq : splitChild? row30328Orientation.signs box30328_27_gram162_left 0 0 0 7 (129890654105473) true = box30328_27_gram163_right := by decide +kernel

private def box30328_27_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram163_left.bind (run row30328Orientation.signs 8 0x607565a260a265726072a052a2707250))).map Grid.toRows)
private def box30328_27_gram164_run0 : Option (Grid 12) := box30328_27_gram164_run0Rows.map Grid.ofRows
private theorem box30328_27_gram164_run0_eq : (box30328_27_gram163_left.bind (run row30328Orientation.signs 8 0x607565a260a265726072a052a2707250)) = box30328_27_gram164_run0 := by decide +kernel

private theorem box30328_27_gram164_run : box30328_27_gram163_left.bind (run row30328Orientation.signs 8 0x607565a260a265726072a052a2707250) = box30328_27_gram164_run0 :=
  box30328_27_gram164_run0_eq

def box30328_27_gram164 : Tree 12 := .close 8 0x607565a260a265726072a052a2707250
private theorem box30328_27_gram164_checked : box30328_27_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram163_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram164_run (by decide +kernel)

private def box30328_27_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram163_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230))).map Grid.toRows)
private def box30328_27_gram165_run0 : Option (Grid 12) := box30328_27_gram165_run0Rows.map Grid.ofRows
private theorem box30328_27_gram165_run0_eq : (box30328_27_gram163_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230)) = box30328_27_gram165_run0 := by decide +kernel

private theorem box30328_27_gram165_run : box30328_27_gram163_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230) = box30328_27_gram165_run0 :=
  box30328_27_gram165_run0_eq

def box30328_27_gram165 : Tree 12 := .close 6 0x70a5a075a073a07272507230
private theorem box30328_27_gram165_checked : box30328_27_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram163_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram165_run (by decide +kernel)

def box30328_27_gram163 : Tree 12 := .split 0 0x0 0 7 (129890654105473) box30328_27_gram164 box30328_27_gram165
private theorem box30328_27_gram163_checked : box30328_27_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram162_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram163_run box30328_27_gram163_left_eq box30328_27_gram163_right_eq box30328_27_gram164_checked box30328_27_gram165_checked

private theorem box30328_27_gram166_run : box30328_27_gram162_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram162_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram162_right

private def box30328_27_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram162_right 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram166_left : Option (Grid 12) := box30328_27_gram166_leftRows.map Grid.ofRows
private theorem box30328_27_gram166_left_eq : splitChild? row30328Orientation.signs box30328_27_gram162_right 0 0 0 7 (129890654105473) false = box30328_27_gram166_left := by decide +kernel

private def box30328_27_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram162_right 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram166_right : Option (Grid 12) := box30328_27_gram166_rightRows.map Grid.ofRows
private theorem box30328_27_gram166_right_eq : splitChild? row30328Orientation.signs box30328_27_gram162_right 0 0 0 7 (129890654105473) true = box30328_27_gram166_right := by decide +kernel

private def box30328_27_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram166_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250))).map Grid.toRows)
private def box30328_27_gram167_run0 : Option (Grid 12) := box30328_27_gram167_run0Rows.map Grid.ofRows
private theorem box30328_27_gram167_run0_eq : (box30328_27_gram166_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250)) = box30328_27_gram167_run0 := by decide +kernel

private theorem box30328_27_gram167_run : box30328_27_gram166_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250) = box30328_27_gram167_run0 :=
  box30328_27_gram167_run0_eq

def box30328_27_gram167 : Tree 12 := .close 4 0x70a5a075a0727250
private theorem box30328_27_gram167_checked : box30328_27_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram166_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram167_run (by decide +kernel)

private def box30328_27_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram166_right.bind (run row30328Orientation.signs 13 0xb0a5b075a075b073b3a2a372a072a2703270b2a7a07372507230))).map Grid.toRows)
private def box30328_27_gram168_run0 : Option (Grid 12) := box30328_27_gram168_run0Rows.map Grid.ofRows
private theorem box30328_27_gram168_run0_eq : (box30328_27_gram166_right.bind (run row30328Orientation.signs 13 0xb0a5b075a075b073b3a2a372a072a2703270b2a7a07372507230)) = box30328_27_gram168_run0 := by decide +kernel

private theorem box30328_27_gram168_run : box30328_27_gram166_right.bind (run row30328Orientation.signs 13 0xb0a5b075a075b073b3a2a372a072a2703270b2a7a07372507230) = box30328_27_gram168_run0 :=
  box30328_27_gram168_run0_eq

def box30328_27_gram168 : Tree 12 := .close 13 0xb0a5b075a075b073b3a2a372a072a2703270b2a7a07372507230
private theorem box30328_27_gram168_checked : box30328_27_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram166_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram168_run (by decide +kernel)

def box30328_27_gram166 : Tree 12 := .split 0 0x0 0 7 (129890654105473) box30328_27_gram167 box30328_27_gram168
private theorem box30328_27_gram166_checked : box30328_27_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram162_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram166_run box30328_27_gram166_left_eq box30328_27_gram166_right_eq box30328_27_gram167_checked box30328_27_gram168_checked

def box30328_27_gram162 : Tree 12 := .split 1 0xba75 0 5 (84708178831131) box30328_27_gram163 box30328_27_gram166
private theorem box30328_27_gram162_checked : box30328_27_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram161_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram162_run box30328_27_gram162_left_eq box30328_27_gram162_right_eq box30328_27_gram163_checked box30328_27_gram166_checked

private def box30328_27_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram161_right.bind (run row30328Orientation.signs 11 0x50b7b0a7a0b5b0a5b075a07272a0b0a7a0b5b0a7ba75))).map Grid.toRows)
private def box30328_27_gram169_run0 : Option (Grid 12) := box30328_27_gram169_run0Rows.map Grid.ofRows
private theorem box30328_27_gram169_run0_eq : (box30328_27_gram161_right.bind (run row30328Orientation.signs 11 0x50b7b0a7a0b5b0a5b075a07272a0b0a7a0b5b0a7ba75)) = box30328_27_gram169_run0 := by decide +kernel

private theorem box30328_27_gram169_run : box30328_27_gram161_right.bind (run row30328Orientation.signs 11 0x50b7b0a7a0b5b0a5b075a07272a0b0a7a0b5b0a7ba75) = box30328_27_gram169_run0 :=
  box30328_27_gram169_run0_eq

def box30328_27_gram169 : Tree 12 := .close 11 0x50b7b0a7a0b5b0a5b075a07272a0b0a7a0b5b0a7ba75
private theorem box30328_27_gram169_checked : box30328_27_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram161_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram169_run (by decide +kernel)

def box30328_27_gram161 : Tree 12 := .split 1 0xa072 5 7 (-148230337958779) box30328_27_gram162 box30328_27_gram169
private theorem box30328_27_gram161_checked : box30328_27_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram160_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram161_run box30328_27_gram161_left_eq box30328_27_gram161_right_eq box30328_27_gram162_checked box30328_27_gram169_checked

private def box30328_27_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram160_right.bind (run row30328Orientation.signs 20 0xa132865053207120312080536572a37260723270532053a772a6a672a37272a68073a67232707230))).map Grid.toRows)
private def box30328_27_gram170_run0 : Option (Grid 12) := box30328_27_gram170_run0Rows.map Grid.ofRows
private theorem box30328_27_gram170_run0_eq : (box30328_27_gram160_right.bind (run row30328Orientation.signs 20 0xa132865053207120312080536572a37260723270532053a772a6a672a37272a68073a67232707230)) = box30328_27_gram170_run0 := by decide +kernel

private theorem box30328_27_gram170_run : box30328_27_gram160_right.bind (run row30328Orientation.signs 20 0xa132865053207120312080536572a37260723270532053a772a6a672a37272a68073a67232707230) = box30328_27_gram170_run0 :=
  box30328_27_gram170_run0_eq

private def box30328_27_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram170_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram170_left : Option (Grid 12) := box30328_27_gram170_leftRows.map Grid.ofRows
private theorem box30328_27_gram170_left_eq : splitChild? row30328Orientation.signs box30328_27_gram170_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram170_left := by decide +kernel

private def box30328_27_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram170_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram170_right : Option (Grid 12) := box30328_27_gram170_rightRows.map Grid.ofRows
private theorem box30328_27_gram170_right_eq : splitChild? row30328Orientation.signs box30328_27_gram170_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram170_right := by decide +kernel

private def box30328_27_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram170_left.bind (run row30328Orientation.signs 26 0x706360727260762063b8b3a56073a37286b086503250652063b8b0736073865380536372b05263b853b7b2a7b2a6b3a5ba756572))).map Grid.toRows)
private def box30328_27_gram171_run0 : Option (Grid 12) := box30328_27_gram171_run0Rows.map Grid.ofRows
private theorem box30328_27_gram171_run0_eq : (box30328_27_gram170_left.bind (run row30328Orientation.signs 26 0x706360727260762063b8b3a56073a37286b086503250652063b8b0736073865380536372b05263b853b7b2a7b2a6b3a5ba756572)) = box30328_27_gram171_run0 := by decide +kernel

private theorem box30328_27_gram171_run : box30328_27_gram170_left.bind (run row30328Orientation.signs 26 0x706360727260762063b8b3a56073a37286b086503250652063b8b0736073865380536372b05263b853b7b2a7b2a6b3a5ba756572) = box30328_27_gram171_run0 :=
  box30328_27_gram171_run0_eq

def box30328_27_gram171 : Tree 12 := .close 26 0x706360727260762063b8b3a56073a37286b086503250652063b8b0736073865380536372b05263b853b7b2a7b2a6b3a5ba756572
private theorem box30328_27_gram171_checked : box30328_27_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram170_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram171_run (by decide +kernel)

private def box30328_27_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram170_right.bind (run row30328Orientation.signs 14 0x1053315232515370325075305320321053b731b7b3a7b3a571a5ba75))).map Grid.toRows)
private def box30328_27_gram172_run0 : Option (Grid 12) := box30328_27_gram172_run0Rows.map Grid.ofRows
private theorem box30328_27_gram172_run0_eq : (box30328_27_gram170_right.bind (run row30328Orientation.signs 14 0x1053315232515370325075305320321053b731b7b3a7b3a571a5ba75)) = box30328_27_gram172_run0 := by decide +kernel

private theorem box30328_27_gram172_run : box30328_27_gram170_right.bind (run row30328Orientation.signs 14 0x1053315232515370325075305320321053b731b7b3a7b3a571a5ba75) = box30328_27_gram172_run0 :=
  box30328_27_gram172_run0_eq

def box30328_27_gram172 : Tree 12 := .close 14 0x1053315232515370325075305320321053b731b7b3a7b3a571a5ba75
private theorem box30328_27_gram172_checked : box30328_27_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram170_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram172_run (by decide +kernel)

def box30328_27_gram170 : Tree 12 := .split 20 0xa132865053207120312080536572a37260723270532053a772a6a672a37272a68073a67232707230 5 7 (-148230337958779) box30328_27_gram171 box30328_27_gram172
private theorem box30328_27_gram170_checked : box30328_27_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram160_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram170_run box30328_27_gram170_left_eq box30328_27_gram170_right_eq box30328_27_gram171_checked box30328_27_gram172_checked

def box30328_27_gram160 : Tree 12 := .split 1 0x2150 0 7 (141186272924059) box30328_27_gram161 box30328_27_gram170
private theorem box30328_27_gram160_checked : box30328_27_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram159_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram160_run box30328_27_gram160_left_eq box30328_27_gram160_right_eq box30328_27_gram161_checked box30328_27_gram170_checked

private def box30328_27_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram159_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_27_gram173_run0 : Option (Grid 12) := box30328_27_gram173_run0Rows.map Grid.ofRows
private theorem box30328_27_gram173_run0_eq : (box30328_27_gram159_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_27_gram173_run0 := by decide +kernel

private theorem box30328_27_gram173_run : box30328_27_gram159_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_27_gram173_run0 :=
  box30328_27_gram173_run0_eq

private def box30328_27_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram173_run0 0 0 0 7 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram173_left : Option (Grid 12) := box30328_27_gram173_leftRows.map Grid.ofRows
private theorem box30328_27_gram173_left_eq : splitChild? row30328Orientation.signs box30328_27_gram173_run0 0 0 0 7 (141186272924059) false = box30328_27_gram173_left := by decide +kernel

private def box30328_27_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram173_run0 0 0 0 7 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram173_right : Option (Grid 12) := box30328_27_gram173_rightRows.map Grid.ofRows
private theorem box30328_27_gram173_right_eq : splitChild? row30328Orientation.signs box30328_27_gram173_run0 0 0 0 7 (141186272924059) true = box30328_27_gram173_right := by decide +kernel

private def box30328_27_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram173_left.bind (run row30328Orientation.signs 1 0xa072))).map Grid.toRows)
private def box30328_27_gram174_run0 : Option (Grid 12) := box30328_27_gram174_run0Rows.map Grid.ofRows
private theorem box30328_27_gram174_run0_eq : (box30328_27_gram173_left.bind (run row30328Orientation.signs 1 0xa072)) = box30328_27_gram174_run0 := by decide +kernel

private theorem box30328_27_gram174_run : box30328_27_gram173_left.bind (run row30328Orientation.signs 1 0xa072) = box30328_27_gram174_run0 :=
  box30328_27_gram174_run0_eq

private def box30328_27_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram174_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram174_left : Option (Grid 12) := box30328_27_gram174_leftRows.map Grid.ofRows
private theorem box30328_27_gram174_left_eq : splitChild? row30328Orientation.signs box30328_27_gram174_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram174_left := by decide +kernel

private def box30328_27_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram174_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram174_right : Option (Grid 12) := box30328_27_gram174_rightRows.map Grid.ofRows
private theorem box30328_27_gram174_right_eq : splitChild? row30328Orientation.signs box30328_27_gram174_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram174_right := by decide +kernel

private def box30328_27_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram174_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_27_gram175_run0 : Option (Grid 12) := box30328_27_gram175_run0Rows.map Grid.ofRows
private theorem box30328_27_gram175_run0_eq : (box30328_27_gram174_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_27_gram175_run0 := by decide +kernel

private theorem box30328_27_gram175_run : box30328_27_gram174_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_27_gram175_run0 :=
  box30328_27_gram175_run0_eq

private def box30328_27_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram175_run0 0 0 0 5 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram175_left : Option (Grid 12) := box30328_27_gram175_leftRows.map Grid.ofRows
private theorem box30328_27_gram175_left_eq : splitChild? row30328Orientation.signs box30328_27_gram175_run0 0 0 0 5 (107299416468302) false = box30328_27_gram175_left := by decide +kernel

private def box30328_27_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram175_run0 0 0 0 5 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram175_right : Option (Grid 12) := box30328_27_gram175_rightRows.map Grid.ofRows
private theorem box30328_27_gram175_right_eq : splitChild? row30328Orientation.signs box30328_27_gram175_run0 0 0 0 5 (107299416468302) true = box30328_27_gram175_right := by decide +kernel

private def box30328_27_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram175_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_27_gram176_run0 : Option (Grid 12) := box30328_27_gram176_run0Rows.map Grid.ofRows
private theorem box30328_27_gram176_run0_eq : (box30328_27_gram175_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_27_gram176_run0 := by decide +kernel

private theorem box30328_27_gram176_run : box30328_27_gram175_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_27_gram176_run0 :=
  box30328_27_gram176_run0_eq

private def box30328_27_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram176_run0 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram176_left : Option (Grid 12) := box30328_27_gram176_leftRows.map Grid.ofRows
private theorem box30328_27_gram176_left_eq : splitChild? row30328Orientation.signs box30328_27_gram176_run0 0 0 0 7 (129890654105473) false = box30328_27_gram176_left := by decide +kernel

private def box30328_27_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram176_run0 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram176_right : Option (Grid 12) := box30328_27_gram176_rightRows.map Grid.ofRows
private theorem box30328_27_gram176_right_eq : splitChild? row30328Orientation.signs box30328_27_gram176_run0 0 0 0 7 (129890654105473) true = box30328_27_gram176_right := by decide +kernel

private def box30328_27_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram176_left.bind (run row30328Orientation.signs 14 0xb750b0a570a5a075b073b3a2a372a072b271a2703270725071507120))).map Grid.toRows)
private def box30328_27_gram177_run0 : Option (Grid 12) := box30328_27_gram177_run0Rows.map Grid.ofRows
private theorem box30328_27_gram177_run0_eq : (box30328_27_gram176_left.bind (run row30328Orientation.signs 14 0xb750b0a570a5a075b073b3a2a372a072b271a2703270725071507120)) = box30328_27_gram177_run0 := by decide +kernel

private theorem box30328_27_gram177_run : box30328_27_gram176_left.bind (run row30328Orientation.signs 14 0xb750b0a570a5a075b073b3a2a372a072b271a2703270725071507120) = box30328_27_gram177_run0 :=
  box30328_27_gram177_run0_eq

def box30328_27_gram177 : Tree 12 := .close 14 0xb750b0a570a5a075b073b3a2a372a072b271a2703270725071507120
private theorem box30328_27_gram177_checked : box30328_27_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram176_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram177_run (by decide +kernel)

private def box30328_27_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram176_right.bind (run row30328Orientation.signs 32 0x85608650652060b880b660b56583b0738653805363726072b352b05272a05320b210321063b853b731b7b3a5b1a571a5b0a5a175b073b3a2a372a172a07272a0865053207120312053a7b2a7a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_27_gram178_run0 : Option (Grid 12) := box30328_27_gram178_run0Rows.map Grid.ofRows
private theorem box30328_27_gram178_run0_eq : (box30328_27_gram176_right.bind (run row30328Orientation.signs 32 0x85608650652060b880b660b56583b0738653805363726072b352b05272a05320b210321063b853b731b7b3a5b1a571a5b0a5a175b073b3a2a372a172a07272a0865053207120312053a7b2a7a07380736572a372a0726072327072507230)) = box30328_27_gram178_run0 := by decide +kernel

private def box30328_27_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram178_run0.bind (run row30328Orientation.signs 15 0x85608650652060b880b660b56583b0738653805363726072b352b05272a0))).map Grid.toRows)
private def box30328_27_gram178_run32 : Option (Grid 12) := box30328_27_gram178_run32Rows.map Grid.ofRows
private theorem box30328_27_gram178_run32_eq : (box30328_27_gram178_run0.bind (run row30328Orientation.signs 15 0x85608650652060b880b660b56583b0738653805363726072b352b05272a0)) = box30328_27_gram178_run32 := by decide +kernel

private theorem box30328_27_gram178_run : box30328_27_gram176_right.bind (run row30328Orientation.signs 47 0x85608650652060b880b660b56583b0738653805363726072b352b05272a05320b210321063b853b731b7b3a5b1a571a5b0a5a175b073b3a2a372a172a07272a0865053207120312053a7b2a7a07380736572a372a0726072327072507230) = box30328_27_gram178_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x85608650652060b880b660b56583b0738653805363726072b352b05272a05320b210321063b853b731b7b3a5b1a571a5b0a5a175b073b3a2a372a172a07272a0865053207120312053a7b2a7a07380736572a372a0726072327072507230 box30328_27_gram178_run0_eq (box30328_27_gram178_run32_eq)

def box30328_27_gram178 : Tree 12 := .close 47 0x85608650652060b880b660b56583b0738653805363726072b352b05272a05320b210321063b853b731b7b3a5b1a571a5b0a5a175b073b3a2a372a172a07272a0865053207120312053a7b2a7a07380736572a372a0726072327072507230
private theorem box30328_27_gram178_checked : box30328_27_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram176_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram178_run (by decide +kernel)

def box30328_27_gram176 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (129890654105473) box30328_27_gram177 box30328_27_gram178
private theorem box30328_27_gram176_checked : box30328_27_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram175_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram176_run box30328_27_gram176_left_eq box30328_27_gram176_right_eq box30328_27_gram177_checked box30328_27_gram178_checked

private def box30328_27_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram175_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_27_gram179_run0 : Option (Grid 12) := box30328_27_gram179_run0Rows.map Grid.ofRows
private theorem box30328_27_gram179_run0_eq : (box30328_27_gram175_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_27_gram179_run0 := by decide +kernel

private theorem box30328_27_gram179_run : box30328_27_gram175_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_27_gram179_run0 :=
  box30328_27_gram179_run0_eq

private def box30328_27_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram179_run0 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram179_left : Option (Grid 12) := box30328_27_gram179_leftRows.map Grid.ofRows
private theorem box30328_27_gram179_left_eq : splitChild? row30328Orientation.signs box30328_27_gram179_run0 0 0 0 7 (129890654105473) false = box30328_27_gram179_left := by decide +kernel

private def box30328_27_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram179_run0 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram179_right : Option (Grid 12) := box30328_27_gram179_rightRows.map Grid.ofRows
private theorem box30328_27_gram179_right_eq : splitChild? row30328Orientation.signs box30328_27_gram179_run0 0 0 0 7 (129890654105473) true = box30328_27_gram179_right := by decide +kernel

private def box30328_27_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram179_left.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b031505320321063b853b731b7b3a5b073b3a086505320321053a76572a3723172a0726072b052b27132707210b1a571a5a175a17272a07120))).map Grid.toRows)
private def box30328_27_gram180_run0 : Option (Grid 12) := box30328_27_gram180_run0Rows.map Grid.ofRows
private theorem box30328_27_gram180_run0_eq : (box30328_27_gram179_left.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b031505320321063b853b731b7b3a5b073b3a086505320321053a76572a3723172a0726072b052b27132707210b1a571a5a175a17272a07120)) = box30328_27_gram180_run0 := by decide +kernel

private def box30328_27_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram180_run0.bind (run row30328Orientation.signs 3 0x6532321063b8))).map Grid.toRows)
private def box30328_27_gram180_run32 : Option (Grid 12) := box30328_27_gram180_run32Rows.map Grid.ofRows
private theorem box30328_27_gram180_run32_eq : (box30328_27_gram180_run0.bind (run row30328Orientation.signs 3 0x6532321063b8)) = box30328_27_gram180_run32 := by decide +kernel

private theorem box30328_27_gram180_run : box30328_27_gram179_left.bind (run row30328Orientation.signs 35 0x6532321063b865838653637265b031505320321063b853b731b7b3a5b073b3a086505320321053a76572a3723172a0726072b052b27132707210b1a571a5a175a17272a07120) = box30328_27_gram180_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x6532321063b865838653637265b031505320321063b853b731b7b3a5b073b3a086505320321053a76572a3723172a0726072b052b27132707210b1a571a5a175a17272a07120 box30328_27_gram180_run0_eq (box30328_27_gram180_run32_eq)

def box30328_27_gram180 : Tree 12 := .close 35 0x6532321063b865838653637265b031505320321063b853b731b7b3a5b073b3a086505320321053a76572a3723172a0726072b052b27132707210b1a571a5a175a17272a07120
private theorem box30328_27_gram180_checked : box30328_27_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram179_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram180_run (by decide +kernel)

private def box30328_27_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram179_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637231505320321063b853b731b7b3a5a37272a032a086505320321053b731b7b3a5b1a571a5a1756572a372a172a072607272a053207120312053a7a0738073a372a072327072507230))).map Grid.toRows)
private def box30328_27_gram181_run0 : Option (Grid 12) := box30328_27_gram181_run0Rows.map Grid.ofRows
private theorem box30328_27_gram181_run0_eq : (box30328_27_gram179_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637231505320321063b853b731b7b3a5a37272a032a086505320321053b731b7b3a5b1a571a5a1756572a372a172a072607272a053207120312053a7a0738073a372a072327072507230)) = box30328_27_gram181_run0 := by decide +kernel

private def box30328_27_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram181_run0.bind (run row30328Orientation.signs 10 0x6532321063b865838653637231505320321063b8))).map Grid.toRows)
private def box30328_27_gram181_run32 : Option (Grid 12) := box30328_27_gram181_run32Rows.map Grid.ofRows
private theorem box30328_27_gram181_run32_eq : (box30328_27_gram181_run0.bind (run row30328Orientation.signs 10 0x6532321063b865838653637231505320321063b8)) = box30328_27_gram181_run32 := by decide +kernel

private theorem box30328_27_gram181_run : box30328_27_gram179_right.bind (run row30328Orientation.signs 42 0x6532321063b865838653637231505320321063b853b731b7b3a5a37272a032a086505320321053b731b7b3a5b1a571a5a1756572a372a172a072607272a053207120312053a7a0738073a372a072327072507230) = box30328_27_gram181_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x6532321063b865838653637231505320321063b853b731b7b3a5a37272a032a086505320321053b731b7b3a5b1a571a5a1756572a372a172a072607272a053207120312053a7a0738073a372a072327072507230 box30328_27_gram181_run0_eq (box30328_27_gram181_run32_eq)

def box30328_27_gram181 : Tree 12 := .close 42 0x6532321063b865838653637231505320321063b853b731b7b3a5a37272a032a086505320321053b731b7b3a5b1a571a5a1756572a372a172a072607272a053207120312053a7a0738073a372a072327072507230
private theorem box30328_27_gram181_checked : box30328_27_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram179_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram181_run (by decide +kernel)

def box30328_27_gram179 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (129890654105473) box30328_27_gram180 box30328_27_gram181
private theorem box30328_27_gram179_checked : box30328_27_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram175_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram179_run box30328_27_gram179_left_eq box30328_27_gram179_right_eq box30328_27_gram180_checked box30328_27_gram181_checked

def box30328_27_gram175 : Tree 12 := .split 1 0xba75 0 5 (107299416468302) box30328_27_gram176 box30328_27_gram179
private theorem box30328_27_gram175_checked : box30328_27_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram174_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram175_run box30328_27_gram175_left_eq box30328_27_gram175_right_eq box30328_27_gram176_checked box30328_27_gram179_checked

private def box30328_27_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram174_right.bind (run row30328Orientation.signs 4 0x71a5b3a7a1b5ba75))).map Grid.toRows)
private def box30328_27_gram182_run0 : Option (Grid 12) := box30328_27_gram182_run0Rows.map Grid.ofRows
private theorem box30328_27_gram182_run0_eq : (box30328_27_gram174_right.bind (run row30328Orientation.signs 4 0x71a5b3a7a1b5ba75)) = box30328_27_gram182_run0 := by decide +kernel

private theorem box30328_27_gram182_run : box30328_27_gram174_right.bind (run row30328Orientation.signs 4 0x71a5b3a7a1b5ba75) = box30328_27_gram182_run0 :=
  box30328_27_gram182_run0_eq

private def box30328_27_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram182_run0 0 0 0 5 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram182_left : Option (Grid 12) := box30328_27_gram182_leftRows.map Grid.ofRows
private theorem box30328_27_gram182_left_eq : splitChild? row30328Orientation.signs box30328_27_gram182_run0 0 0 0 5 (107299416468302) false = box30328_27_gram182_left := by decide +kernel

private def box30328_27_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram182_run0 0 0 0 5 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram182_right : Option (Grid 12) := box30328_27_gram182_rightRows.map Grid.ofRows
private theorem box30328_27_gram182_right_eq : splitChild? row30328Orientation.signs box30328_27_gram182_run0 0 0 0 5 (107299416468302) true = box30328_27_gram182_right := by decide +kernel

private def box30328_27_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram182_left.bind (run row30328Orientation.signs 19 0x70535370531053b731b7b3a5b1a5a372327053203120721053a771a5a372a1b7327071202150))).map Grid.toRows)
private def box30328_27_gram183_run0 : Option (Grid 12) := box30328_27_gram183_run0Rows.map Grid.ofRows
private theorem box30328_27_gram183_run0_eq : (box30328_27_gram182_left.bind (run row30328Orientation.signs 19 0x70535370531053b731b7b3a5b1a5a372327053203120721053a771a5a372a1b7327071202150)) = box30328_27_gram183_run0 := by decide +kernel

private theorem box30328_27_gram183_run : box30328_27_gram182_left.bind (run row30328Orientation.signs 19 0x70535370531053b731b7b3a5b1a5a372327053203120721053a771a5a372a1b7327071202150) = box30328_27_gram183_run0 :=
  box30328_27_gram183_run0_eq

def box30328_27_gram183 : Tree 12 := .close 19 0x70535370531053b731b7b3a5b1a5a372327053203120721053a771a5a372a1b7327071202150
private theorem box30328_27_gram183_checked : box30328_27_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram182_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram183_run (by decide +kernel)

private def box30328_27_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram182_right.bind (run row30328Orientation.signs 27 0x70535370531053b731b7b3a5b1a5a175a3725320321031b7b3a5a3725320321053a7a372317232707210b1a571a5a1b7712031202150))).map Grid.toRows)
private def box30328_27_gram184_run0 : Option (Grid 12) := box30328_27_gram184_run0Rows.map Grid.ofRows
private theorem box30328_27_gram184_run0_eq : (box30328_27_gram182_right.bind (run row30328Orientation.signs 27 0x70535370531053b731b7b3a5b1a5a175a3725320321031b7b3a5a3725320321053a7a372317232707210b1a571a5a1b7712031202150)) = box30328_27_gram184_run0 := by decide +kernel

private theorem box30328_27_gram184_run : box30328_27_gram182_right.bind (run row30328Orientation.signs 27 0x70535370531053b731b7b3a5b1a5a175a3725320321031b7b3a5a3725320321053a7a372317232707210b1a571a5a1b7712031202150) = box30328_27_gram184_run0 :=
  box30328_27_gram184_run0_eq

def box30328_27_gram184 : Tree 12 := .close 27 0x70535370531053b731b7b3a5b1a5a175a3725320321031b7b3a5a3725320321053a7a372317232707210b1a571a5a1b7712031202150
private theorem box30328_27_gram184_checked : box30328_27_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram182_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram184_run (by decide +kernel)

def box30328_27_gram182 : Tree 12 := .split 4 0x71a5b3a7a1b5ba75 0 5 (107299416468302) box30328_27_gram183 box30328_27_gram184
private theorem box30328_27_gram182_checked : box30328_27_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram174_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram182_run box30328_27_gram182_left_eq box30328_27_gram182_right_eq box30328_27_gram183_checked box30328_27_gram184_checked

def box30328_27_gram174 : Tree 12 := .split 1 0xa072 5 7 (-148230337958779) box30328_27_gram175 box30328_27_gram182
private theorem box30328_27_gram174_checked : box30328_27_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram173_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram174_run box30328_27_gram174_left_eq box30328_27_gram174_right_eq box30328_27_gram175_checked box30328_27_gram182_checked

private def box30328_27_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram173_right.bind (run row30328Orientation.signs 17 0x6572a3726372a0726072532053a772a6a672327072a6a0738073a672a37232707230))).map Grid.toRows)
private def box30328_27_gram185_run0 : Option (Grid 12) := box30328_27_gram185_run0Rows.map Grid.ofRows
private theorem box30328_27_gram185_run0_eq : (box30328_27_gram173_right.bind (run row30328Orientation.signs 17 0x6572a3726372a0726072532053a772a6a672327072a6a0738073a672a37232707230)) = box30328_27_gram185_run0 := by decide +kernel

private theorem box30328_27_gram185_run : box30328_27_gram173_right.bind (run row30328Orientation.signs 17 0x6572a3726372a0726072532053a772a6a672327072a6a0738073a672a37232707230) = box30328_27_gram185_run0 :=
  box30328_27_gram185_run0_eq

private def box30328_27_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram185_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram185_left : Option (Grid 12) := box30328_27_gram185_leftRows.map Grid.ofRows
private theorem box30328_27_gram185_left_eq : splitChild? row30328Orientation.signs box30328_27_gram185_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram185_left := by decide +kernel

private def box30328_27_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram185_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram185_right : Option (Grid 12) := box30328_27_gram185_rightRows.map Grid.ofRows
private theorem box30328_27_gram185_right_eq : splitChild? row30328Orientation.signs box30328_27_gram185_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram185_right := by decide +kernel

private def box30328_27_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram185_left.bind (run row30328Orientation.signs 27 0x70636072726076206320607363b8b3a08650652060738053b052b21063b853b7b073b3a08650b073b3a2b0526052b2a7b2a6ba756572))).map Grid.toRows)
private def box30328_27_gram186_run0 : Option (Grid 12) := box30328_27_gram186_run0Rows.map Grid.ofRows
private theorem box30328_27_gram186_run0_eq : (box30328_27_gram185_left.bind (run row30328Orientation.signs 27 0x70636072726076206320607363b8b3a08650652060738053b052b21063b853b7b073b3a08650b073b3a2b0526052b2a7b2a6ba756572)) = box30328_27_gram186_run0 := by decide +kernel

private theorem box30328_27_gram186_run : box30328_27_gram185_left.bind (run row30328Orientation.signs 27 0x70636072726076206320607363b8b3a08650652060738053b052b21063b853b7b073b3a08650b073b3a2b0526052b2a7b2a6ba756572) = box30328_27_gram186_run0 :=
  box30328_27_gram186_run0_eq

def box30328_27_gram186 : Tree 12 := .close 27 0x70636072726076206320607363b8b3a08650652060738053b052b21063b853b7b073b3a08650b073b3a2b0526052b2a7b2a6ba756572
private theorem box30328_27_gram186_checked : box30328_27_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram185_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram186_run (by decide +kernel)

private def box30328_27_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram185_right.bind (run row30328Orientation.signs 27 0x5320321053b73276b3757263315276325320321063b853b7b3a58653315263a0325063b8a3b753b7b3a58650a3b765a7b3a7b3a5ba75))).map Grid.toRows)
private def box30328_27_gram187_run0 : Option (Grid 12) := box30328_27_gram187_run0Rows.map Grid.ofRows
private theorem box30328_27_gram187_run0_eq : (box30328_27_gram185_right.bind (run row30328Orientation.signs 27 0x5320321053b73276b3757263315276325320321063b853b7b3a58653315263a0325063b8a3b753b7b3a58650a3b765a7b3a7b3a5ba75)) = box30328_27_gram187_run0 := by decide +kernel

private theorem box30328_27_gram187_run : box30328_27_gram185_right.bind (run row30328Orientation.signs 27 0x5320321053b73276b3757263315276325320321063b853b7b3a58653315263a0325063b8a3b753b7b3a58650a3b765a7b3a7b3a5ba75) = box30328_27_gram187_run0 :=
  box30328_27_gram187_run0_eq

def box30328_27_gram187 : Tree 12 := .close 27 0x5320321053b73276b3757263315276325320321063b853b7b3a58653315263a0325063b8a3b753b7b3a58650a3b765a7b3a7b3a5ba75
private theorem box30328_27_gram187_checked : box30328_27_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram185_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram187_run (by decide +kernel)

def box30328_27_gram185 : Tree 12 := .split 17 0x6572a3726372a0726072532053a772a6a672327072a6a0738073a672a37232707230 5 7 (-148230337958779) box30328_27_gram186 box30328_27_gram187
private theorem box30328_27_gram185_checked : box30328_27_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram173_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram185_run box30328_27_gram185_left_eq box30328_27_gram185_right_eq box30328_27_gram186_checked box30328_27_gram187_checked

def box30328_27_gram173 : Tree 12 := .split 2 0x31202150 0 7 (141186272924059) box30328_27_gram174 box30328_27_gram185
private theorem box30328_27_gram173_checked : box30328_27_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram159_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram173_run box30328_27_gram173_left_eq box30328_27_gram173_right_eq box30328_27_gram174_checked box30328_27_gram185_checked

def box30328_27_gram159 : Tree 12 := .split 1 0x65a7 0 5 (96003797649717) box30328_27_gram160 box30328_27_gram173
theorem box30328_27_gram159_checked : box30328_27_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram135_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram159_run box30328_27_gram159_left_eq box30328_27_gram159_right_eq box30328_27_gram160_checked box30328_27_gram173_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
