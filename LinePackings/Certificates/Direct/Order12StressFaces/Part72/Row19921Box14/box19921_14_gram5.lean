module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.Bounds

/-! # Gram checks for row 19921 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram4_left.bind (run row19921Orientation.signs 7 0xb07370a3a0b3a051a1b7a1b5b051))).map Grid.toRows)
private def box19921_14_gram5_run0 : Option (Grid 12) := box19921_14_gram5_run0Rows.map Grid.ofRows
private theorem box19921_14_gram5_run0_eq : (box19921_14_gram4_left.bind (run row19921Orientation.signs 7 0xb07370a3a0b3a051a1b7a1b5b051)) = box19921_14_gram5_run0 := by decide +kernel

private theorem box19921_14_gram5_run : box19921_14_gram4_left.bind (run row19921Orientation.signs 7 0xb07370a3a0b3a051a1b7a1b5b051) = box19921_14_gram5_run0 :=
  box19921_14_gram5_run0_eq

private def box19921_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram5_run0 0 0 1 11 (82842013571264) false).map Grid.toRows)
private def box19921_14_gram5_left : Option (Grid 12) := box19921_14_gram5_leftRows.map Grid.ofRows
private theorem box19921_14_gram5_left_eq : splitChild? row19921Orientation.signs box19921_14_gram5_run0 0 0 1 11 (82842013571264) false = box19921_14_gram5_left := by decide +kernel

private def box19921_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram5_run0 0 0 1 11 (82842013571264) true).map Grid.toRows)
private def box19921_14_gram5_right : Option (Grid 12) := box19921_14_gram5_rightRows.map Grid.ofRows
private theorem box19921_14_gram5_right_eq : splitChild? row19921Orientation.signs box19921_14_gram5_run0 0 0 1 11 (82842013571264) true = box19921_14_gram5_right := by decide +kernel

private def box19921_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram5_left.bind (run row19921Orientation.signs 3 0x10b3b051b031))).map Grid.toRows)
private def box19921_14_gram6_run0 : Option (Grid 12) := box19921_14_gram6_run0Rows.map Grid.ofRows
private theorem box19921_14_gram6_run0_eq : (box19921_14_gram5_left.bind (run row19921Orientation.signs 3 0x10b3b051b031)) = box19921_14_gram6_run0 := by decide +kernel

private theorem box19921_14_gram6_run : box19921_14_gram5_left.bind (run row19921Orientation.signs 3 0x10b3b051b031) = box19921_14_gram6_run0 :=
  box19921_14_gram6_run0_eq

def box19921_14_gram6 : Tree 12 := .close 3 0x10b3b051b031
private theorem box19921_14_gram6_checked : box19921_14_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram6_run (by decide +kernel)

private def box19921_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram5_right.bind (run row19921Orientation.signs 4 0xb07370a3a0b3b051))).map Grid.toRows)
private def box19921_14_gram7_run0 : Option (Grid 12) := box19921_14_gram7_run0Rows.map Grid.ofRows
private theorem box19921_14_gram7_run0_eq : (box19921_14_gram5_right.bind (run row19921Orientation.signs 4 0xb07370a3a0b3b051)) = box19921_14_gram7_run0 := by decide +kernel

private theorem box19921_14_gram7_run : box19921_14_gram5_right.bind (run row19921Orientation.signs 4 0xb07370a3a0b3b051) = box19921_14_gram7_run0 :=
  box19921_14_gram7_run0_eq

private def box19921_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram7_run0 0 0 3 11 (-97803126840255) false).map Grid.toRows)
private def box19921_14_gram7_left : Option (Grid 12) := box19921_14_gram7_leftRows.map Grid.ofRows
private theorem box19921_14_gram7_left_eq : splitChild? row19921Orientation.signs box19921_14_gram7_run0 0 0 3 11 (-97803126840255) false = box19921_14_gram7_left := by decide +kernel

private def box19921_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram7_run0 0 0 3 11 (-97803126840255) true).map Grid.toRows)
private def box19921_14_gram7_right : Option (Grid 12) := box19921_14_gram7_rightRows.map Grid.ofRows
private theorem box19921_14_gram7_right_eq : splitChild? row19921Orientation.signs box19921_14_gram7_run0 0 0 3 11 (-97803126840255) true = box19921_14_gram7_right := by decide +kernel

private def box19921_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram7_left.bind (run row19921Orientation.signs 24 0xa3b7b3a7a1b521b561a4a5b3b073b25321303210a3b7b3a721303210a3b7b3a764b021303210a3b721b5b253605250b1))).map Grid.toRows)
private def box19921_14_gram8_run0 : Option (Grid 12) := box19921_14_gram8_run0Rows.map Grid.ofRows
private theorem box19921_14_gram8_run0_eq : (box19921_14_gram7_left.bind (run row19921Orientation.signs 24 0xa3b7b3a7a1b521b561a4a5b3b073b25321303210a3b7b3a721303210a3b7b3a764b021303210a3b721b5b253605250b1)) = box19921_14_gram8_run0 := by decide +kernel

private theorem box19921_14_gram8_run : box19921_14_gram7_left.bind (run row19921Orientation.signs 24 0xa3b7b3a7a1b521b561a4a5b3b073b25321303210a3b7b3a721303210a3b7b3a764b021303210a3b721b5b253605250b1) = box19921_14_gram8_run0 :=
  box19921_14_gram8_run0_eq

private def box19921_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram8_run0 0 0 1 11 (88248378702519) false).map Grid.toRows)
private def box19921_14_gram8_left : Option (Grid 12) := box19921_14_gram8_leftRows.map Grid.ofRows
private theorem box19921_14_gram8_left_eq : splitChild? row19921Orientation.signs box19921_14_gram8_run0 0 0 1 11 (88248378702519) false = box19921_14_gram8_left := by decide +kernel

private def box19921_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram8_run0 0 0 1 11 (88248378702519) true).map Grid.toRows)
private def box19921_14_gram8_right : Option (Grid 12) := box19921_14_gram8_rightRows.map Grid.ofRows
private theorem box19921_14_gram8_right_eq : splitChild? row19921Orientation.signs box19921_14_gram8_run0 0 0 1 11 (88248378702519) true = box19921_14_gram8_right := by decide +kernel

private def box19921_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram8_left.bind (run row19921Orientation.signs 2 0xb051b031))).map Grid.toRows)
private def box19921_14_gram9_run0 : Option (Grid 12) := box19921_14_gram9_run0Rows.map Grid.ofRows
private theorem box19921_14_gram9_run0_eq : (box19921_14_gram8_left.bind (run row19921Orientation.signs 2 0xb051b031)) = box19921_14_gram9_run0 := by decide +kernel

private theorem box19921_14_gram9_run : box19921_14_gram8_left.bind (run row19921Orientation.signs 2 0xb051b031) = box19921_14_gram9_run0 :=
  box19921_14_gram9_run0_eq

def box19921_14_gram9 : Tree 12 := .close 2 0xb051b031
private theorem box19921_14_gram9_checked : box19921_14_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram9_run (by decide +kernel)

private def box19921_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram8_right.bind (run row19921Orientation.signs 21 0x42a6a263632060b161a464b161a464b1b4a163b061b063203210a1b7a253605260b150b1b05121303210))).map Grid.toRows)
private def box19921_14_gram10_run0 : Option (Grid 12) := box19921_14_gram10_run0Rows.map Grid.ofRows
private theorem box19921_14_gram10_run0_eq : (box19921_14_gram8_right.bind (run row19921Orientation.signs 21 0x42a6a263632060b161a464b161a464b1b4a163b061b063203210a1b7a253605260b150b1b05121303210)) = box19921_14_gram10_run0 := by decide +kernel

private theorem box19921_14_gram10_run : box19921_14_gram8_right.bind (run row19921Orientation.signs 21 0x42a6a263632060b161a464b161a464b1b4a163b061b063203210a1b7a253605260b150b1b05121303210) = box19921_14_gram10_run0 :=
  box19921_14_gram10_run0_eq

private def box19921_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram10_run0 0 0 3 11 (-101199666968447) false).map Grid.toRows)
private def box19921_14_gram10_left : Option (Grid 12) := box19921_14_gram10_leftRows.map Grid.ofRows
private theorem box19921_14_gram10_left_eq : splitChild? row19921Orientation.signs box19921_14_gram10_run0 0 0 3 11 (-101199666968447) false = box19921_14_gram10_left := by decide +kernel

private def box19921_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram10_run0 0 0 3 11 (-101199666968447) true).map Grid.toRows)
private def box19921_14_gram10_right : Option (Grid 12) := box19921_14_gram10_rightRows.map Grid.ofRows
private theorem box19921_14_gram10_right_eq : splitChild? row19921Orientation.signs box19921_14_gram10_run0 0 0 3 11 (-101199666968447) true = box19921_14_gram10_right := by decide +kernel

private def box19921_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram10_left.bind (run row19921Orientation.signs 23 0xb031b02121303210b3a721a4a1b3b073a263b253a25342b1b4a163a121303210a3b7a1b7a1b521b5a5b371b3b253))).map Grid.toRows)
private def box19921_14_gram11_run0 : Option (Grid 12) := box19921_14_gram11_run0Rows.map Grid.ofRows
private theorem box19921_14_gram11_run0_eq : (box19921_14_gram10_left.bind (run row19921Orientation.signs 23 0xb031b02121303210b3a721a4a1b3b073a263b253a25342b1b4a163a121303210a3b7a1b7a1b521b5a5b371b3b253)) = box19921_14_gram11_run0 := by decide +kernel

private theorem box19921_14_gram11_run : box19921_14_gram10_left.bind (run row19921Orientation.signs 23 0xb031b02121303210b3a721a4a1b3b073a263b253a25342b1b4a163a121303210a3b7a1b7a1b521b5a5b371b3b253) = box19921_14_gram11_run0 :=
  box19921_14_gram11_run0_eq

def box19921_14_gram11 : Tree 12 := .close 23 0xb031b02121303210b3a721a4a1b3b073a263b253a25342b1b4a163a121303210a3b7a1b7a1b521b5a5b371b3b253
private theorem box19921_14_gram11_checked : box19921_14_gram11.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram11_run (by decide +kernel)

private def box19921_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram10_right.bind (run row19921Orientation.signs 6 0x6052653253b160b150b1b031))).map Grid.toRows)
private def box19921_14_gram12_run0 : Option (Grid 12) := box19921_14_gram12_run0Rows.map Grid.ofRows
private theorem box19921_14_gram12_run0_eq : (box19921_14_gram10_right.bind (run row19921Orientation.signs 6 0x6052653253b160b150b1b031)) = box19921_14_gram12_run0 := by decide +kernel

private theorem box19921_14_gram12_run : box19921_14_gram10_right.bind (run row19921Orientation.signs 6 0x6052653253b160b150b1b031) = box19921_14_gram12_run0 :=
  box19921_14_gram12_run0_eq

def box19921_14_gram12 : Tree 12 := .close 6 0x6052653253b160b150b1b031
private theorem box19921_14_gram12_checked : box19921_14_gram12.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram12_run (by decide +kernel)

def box19921_14_gram10 : Tree 12 := .split 21 0x42a6a263632060b161a464b161a464b1b4a163b061b063203210a1b7a253605260b150b1b05121303210 3 11 (-101199666968447) box19921_14_gram11 box19921_14_gram12
private theorem box19921_14_gram10_checked : box19921_14_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram10_run box19921_14_gram10_left_eq box19921_14_gram10_right_eq box19921_14_gram11_checked box19921_14_gram12_checked

def box19921_14_gram8 : Tree 12 := .split 24 0xa3b7b3a7a1b521b561a4a5b3b073b25321303210a3b7b3a721303210a3b7b3a764b021303210a3b721b5b253605250b1 1 11 (88248378702519) box19921_14_gram9 box19921_14_gram10
private theorem box19921_14_gram8_checked : box19921_14_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram8_run box19921_14_gram8_left_eq box19921_14_gram8_right_eq box19921_14_gram9_checked box19921_14_gram10_checked

private def box19921_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram7_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_14_gram13_run0 : Option (Grid 12) := box19921_14_gram13_run0Rows.map Grid.ofRows
private theorem box19921_14_gram13_run0_eq : (box19921_14_gram7_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_14_gram13_run0 := by decide +kernel

private theorem box19921_14_gram13_run : box19921_14_gram7_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_14_gram13_run0 :=
  box19921_14_gram13_run0_eq

def box19921_14_gram13 : Tree 12 := .close 1 0xb031
private theorem box19921_14_gram13_checked : box19921_14_gram13.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram13_run (by decide +kernel)

def box19921_14_gram7 : Tree 12 := .split 4 0xb07370a3a0b3b051 3 11 (-97803126840255) box19921_14_gram8 box19921_14_gram13
private theorem box19921_14_gram7_checked : box19921_14_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram7_run box19921_14_gram7_left_eq box19921_14_gram7_right_eq box19921_14_gram8_checked box19921_14_gram13_checked

def box19921_14_gram5 : Tree 12 := .split 7 0xb07370a3a0b3a051a1b7a1b5b051 1 11 (82842013571264) box19921_14_gram6 box19921_14_gram7
theorem box19921_14_gram5_checked : box19921_14_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram5_run box19921_14_gram5_left_eq box19921_14_gram5_right_eq box19921_14_gram6_checked box19921_14_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
