module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

/-! # Gram checks for row 19941 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram4_left.bind (run row19941Orientation.signs 3 0x708387b3b731))).map Grid.toRows)
private def box19941_13_gram5_run0 : Option (Grid 12) := box19941_13_gram5_run0Rows.map Grid.ofRows
private theorem box19941_13_gram5_run0_eq : (box19941_13_gram4_left.bind (run row19941Orientation.signs 3 0x708387b3b731)) = box19941_13_gram5_run0 := by decide +kernel

private theorem box19941_13_gram5_run : box19941_13_gram4_left.bind (run row19941Orientation.signs 3 0x708387b3b731) = box19941_13_gram5_run0 :=
  box19941_13_gram5_run0_eq

private def box19941_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram5_run0 0 0 4 11 (67047317874557) false).map Grid.toRows)
private def box19941_13_gram5_left : Option (Grid 12) := box19941_13_gram5_leftRows.map Grid.ofRows
private theorem box19941_13_gram5_left_eq : splitChild? row19941Orientation.signs box19941_13_gram5_run0 0 0 4 11 (67047317874557) false = box19941_13_gram5_left := by decide +kernel

private def box19941_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram5_run0 0 0 4 11 (67047317874557) true).map Grid.toRows)
private def box19941_13_gram5_right : Option (Grid 12) := box19941_13_gram5_rightRows.map Grid.ofRows
private theorem box19941_13_gram5_right_eq : splitChild? row19941Orientation.signs box19941_13_gram5_run0 0 0 4 11 (67047317874557) true = box19941_13_gram5_right := by decide +kernel

private theorem box19941_13_gram6_run : box19941_13_gram5_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram5_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram5_left

private def box19941_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram5_left 0 0 1 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram6_left : Option (Grid 12) := box19941_13_gram6_leftRows.map Grid.ofRows
private theorem box19941_13_gram6_left_eq : splitChild? row19941Orientation.signs box19941_13_gram5_left 0 0 1 11 (43826215105809) false = box19941_13_gram6_left := by decide +kernel

private def box19941_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram5_left 0 0 1 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram6_right : Option (Grid 12) := box19941_13_gram6_rightRows.map Grid.ofRows
private theorem box19941_13_gram6_right_eq : splitChild? row19941Orientation.signs box19941_13_gram5_left 0 0 1 11 (43826215105809) true = box19941_13_gram6_right := by decide +kernel

private def box19941_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram6_left.bind (run row19941Orientation.signs 10 0x215321303210215321303210215353b1b731b031))).map Grid.toRows)
private def box19941_13_gram7_run0 : Option (Grid 12) := box19941_13_gram7_run0Rows.map Grid.ofRows
private theorem box19941_13_gram7_run0_eq : (box19941_13_gram6_left.bind (run row19941Orientation.signs 10 0x215321303210215321303210215353b1b731b031)) = box19941_13_gram7_run0 := by decide +kernel

private theorem box19941_13_gram7_run : box19941_13_gram6_left.bind (run row19941Orientation.signs 10 0x215321303210215321303210215353b1b731b031) = box19941_13_gram7_run0 :=
  box19941_13_gram7_run0_eq

private def box19941_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram7_run0 0 0 3 11 (-183152831718296) false).map Grid.toRows)
private def box19941_13_gram7_left : Option (Grid 12) := box19941_13_gram7_leftRows.map Grid.ofRows
private theorem box19941_13_gram7_left_eq : splitChild? row19941Orientation.signs box19941_13_gram7_run0 0 0 3 11 (-183152831718296) false = box19941_13_gram7_left := by decide +kernel

private def box19941_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram7_run0 0 0 3 11 (-183152831718296) true).map Grid.toRows)
private def box19941_13_gram7_right : Option (Grid 12) := box19941_13_gram7_rightRows.map Grid.ofRows
private theorem box19941_13_gram7_right_eq : splitChild? row19941Orientation.signs box19941_13_gram7_run0 0 0 3 11 (-183152831718296) true = box19941_13_gram7_right := by decide +kernel

private def box19941_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram7_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram8_run0 : Option (Grid 12) := box19941_13_gram8_run0Rows.map Grid.ofRows
private theorem box19941_13_gram8_run0_eq : (box19941_13_gram7_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram8_run0 := by decide +kernel

private theorem box19941_13_gram8_run : box19941_13_gram7_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram8_run0 :=
  box19941_13_gram8_run0_eq

def box19941_13_gram8 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram8_checked : box19941_13_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram8_run (by decide +kernel)

private def box19941_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram7_right.bind (run row19941Orientation.signs 18 0x70b1b073b65261526052653270b1b2515021213032102153b052b2515021213063203210))).map Grid.toRows)
private def box19941_13_gram9_run0 : Option (Grid 12) := box19941_13_gram9_run0Rows.map Grid.ofRows
private theorem box19941_13_gram9_run0_eq : (box19941_13_gram7_right.bind (run row19941Orientation.signs 18 0x70b1b073b65261526052653270b1b2515021213032102153b052b2515021213063203210)) = box19941_13_gram9_run0 := by decide +kernel

private theorem box19941_13_gram9_run : box19941_13_gram7_right.bind (run row19941Orientation.signs 18 0x70b1b073b65261526052653270b1b2515021213032102153b052b2515021213063203210) = box19941_13_gram9_run0 :=
  box19941_13_gram9_run0_eq

private def box19941_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram9_run0 0 0 4 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram9_left : Option (Grid 12) := box19941_13_gram9_leftRows.map Grid.ofRows
private theorem box19941_13_gram9_left_eq : splitChild? row19941Orientation.signs box19941_13_gram9_run0 0 0 4 11 (43826215105809) false = box19941_13_gram9_left := by decide +kernel

private def box19941_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram9_run0 0 0 4 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram9_right : Option (Grid 12) := box19941_13_gram9_rightRows.map Grid.ofRows
private theorem box19941_13_gram9_right_eq : splitChild? row19941Orientation.signs box19941_13_gram9_run0 0 0 4 11 (43826215105809) true = box19941_13_gram9_right := by decide +kernel

private def box19941_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram9_left.bind (run row19941Orientation.signs 32 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653274b163b140b1))).map Grid.toRows)
private def box19941_13_gram10_run0 : Option (Grid 12) := box19941_13_gram10_run0Rows.map Grid.ofRows
private theorem box19941_13_gram10_run0_eq : (box19941_13_gram9_left.bind (run row19941Orientation.signs 32 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653274b163b140b1)) = box19941_13_gram10_run0 := by decide +kernel

private def box19941_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram10_run0.bind (run row19941Orientation.signs 6 0x6152653263b16152653263b1))).map Grid.toRows)
private def box19941_13_gram10_run32 : Option (Grid 12) := box19941_13_gram10_run32Rows.map Grid.ofRows
private theorem box19941_13_gram10_run32_eq : (box19941_13_gram10_run0.bind (run row19941Orientation.signs 6 0x6152653263b16152653263b1)) = box19941_13_gram10_run32 := by decide +kernel

private theorem box19941_13_gram10_run : box19941_13_gram9_left.bind (run row19941Orientation.signs 38 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653274b163b140b1) = box19941_13_gram10_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653274b163b140b1 box19941_13_gram10_run0_eq (box19941_13_gram10_run32_eq)

private def box19941_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram10_run32 0 0 3 11 (-171542280333922) false).map Grid.toRows)
private def box19941_13_gram10_left : Option (Grid 12) := box19941_13_gram10_leftRows.map Grid.ofRows
private theorem box19941_13_gram10_left_eq : splitChild? row19941Orientation.signs box19941_13_gram10_run32 0 0 3 11 (-171542280333922) false = box19941_13_gram10_left := by decide +kernel

private def box19941_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram10_run32 0 0 3 11 (-171542280333922) true).map Grid.toRows)
private def box19941_13_gram10_right : Option (Grid 12) := box19941_13_gram10_rightRows.map Grid.ofRows
private theorem box19941_13_gram10_right_eq : splitChild? row19941Orientation.signs box19941_13_gram10_run32 0 0 3 11 (-171542280333922) true = box19941_13_gram10_right := by decide +kernel

private def box19941_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram10_left.bind (run row19941Orientation.signs 10 0x105353625021213032106375215375b153b1b731))).map Grid.toRows)
private def box19941_13_gram11_run0 : Option (Grid 12) := box19941_13_gram11_run0Rows.map Grid.ofRows
private theorem box19941_13_gram11_run0_eq : (box19941_13_gram10_left.bind (run row19941Orientation.signs 10 0x105353625021213032106375215375b153b1b731)) = box19941_13_gram11_run0 := by decide +kernel

private theorem box19941_13_gram11_run : box19941_13_gram10_left.bind (run row19941Orientation.signs 10 0x105353625021213032106375215375b153b1b731) = box19941_13_gram11_run0 :=
  box19941_13_gram11_run0_eq

def box19941_13_gram11 : Tree 12 := .close 10 0x105353625021213032106375215375b153b1b731
private theorem box19941_13_gram11_checked : box19941_13_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram11_run (by decide +kernel)

private def box19941_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram10_right.bind (run row19941Orientation.signs 32 0x8130809490629231849093b860b491849084b964906264b192319031b680b94093b88496907661b460b48694b96497646152653264b163b186719031b68061b4869491846152653264b163b184b0b68061b460b48694718381736152653264b163b140b1b67184b093b861b487b381b3b0736152653264b163b1b671))).map Grid.toRows)
private def box19941_13_gram12_run0 : Option (Grid 12) := box19941_13_gram12_run0Rows.map Grid.ofRows
private theorem box19941_13_gram12_run0_eq : (box19941_13_gram10_right.bind (run row19941Orientation.signs 32 0x8130809490629231849093b860b491849084b964906264b192319031b680b94093b88496907661b460b48694b96497646152653264b163b186719031b68061b4869491846152653264b163b184b0b68061b460b48694718381736152653264b163b140b1b67184b093b861b487b381b3b0736152653264b163b1b671)) = box19941_13_gram12_run0 := by decide +kernel

private def box19941_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram12_run0.bind (run row19941Orientation.signs 30 0x8130809490629231849093b860b491849084b964906264b192319031b680b94093b88496907661b460b48694b96497646152653264b163b186719031))).map Grid.toRows)
private def box19941_13_gram12_run32 : Option (Grid 12) := box19941_13_gram12_run32Rows.map Grid.ofRows
private theorem box19941_13_gram12_run32_eq : (box19941_13_gram12_run0.bind (run row19941Orientation.signs 30 0x8130809490629231849093b860b491849084b964906264b192319031b680b94093b88496907661b460b48694b96497646152653264b163b186719031)) = box19941_13_gram12_run32 := by decide +kernel

private theorem box19941_13_gram12_run : box19941_13_gram10_right.bind (run row19941Orientation.signs 62 0x8130809490629231849093b860b491849084b964906264b192319031b680b94093b88496907661b460b48694b96497646152653264b163b186719031b68061b4869491846152653264b163b184b0b68061b460b48694718381736152653264b163b140b1b67184b093b861b487b381b3b0736152653264b163b1b671) = box19941_13_gram12_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x8130809490629231849093b860b491849084b964906264b192319031b680b94093b88496907661b460b48694b96497646152653264b163b186719031b68061b4869491846152653264b163b184b0b68061b460b48694718381736152653264b163b140b1b67184b093b861b487b381b3b0736152653264b163b1b671 box19941_13_gram12_run0_eq (box19941_13_gram12_run32_eq)

def box19941_13_gram12 : Tree 12 := .close 62 0x8130809490629231849093b860b491849084b964906264b192319031b680b94093b88496907661b460b48694b96497646152653264b163b186719031b68061b4869491846152653264b163b184b0b68061b460b48694718381736152653264b163b140b1b67184b093b861b487b381b3b0736152653264b163b1b671
private theorem box19941_13_gram12_checked : box19941_13_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram12_run (by decide +kernel)

def box19941_13_gram10 : Tree 12 := .split 38 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653274b163b140b1 3 11 (-171542280333922) box19941_13_gram11 box19941_13_gram12
private theorem box19941_13_gram10_checked : box19941_13_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram10_run box19941_13_gram10_left_eq box19941_13_gram10_right_eq box19941_13_gram11_checked box19941_13_gram12_checked

private def box19941_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram9_right.bind (run row19941Orientation.signs 6 0xb7a474b1b7a174ba71baa1b4))).map Grid.toRows)
private def box19941_13_gram13_run0 : Option (Grid 12) := box19941_13_gram13_run0Rows.map Grid.ofRows
private theorem box19941_13_gram13_run0_eq : (box19941_13_gram9_right.bind (run row19941Orientation.signs 6 0xb7a474b1b7a174ba71baa1b4)) = box19941_13_gram13_run0 := by decide +kernel

private theorem box19941_13_gram13_run : box19941_13_gram9_right.bind (run row19941Orientation.signs 6 0xb7a474b1b7a174ba71baa1b4) = box19941_13_gram13_run0 :=
  box19941_13_gram13_run0_eq

def box19941_13_gram13 : Tree 12 := .close 6 0xb7a474b1b7a174ba71baa1b4
private theorem box19941_13_gram13_checked : box19941_13_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram13_run (by decide +kernel)

def box19941_13_gram9 : Tree 12 := .split 18 0x70b1b073b65261526052653270b1b2515021213032102153b052b2515021213063203210 4 11 (43826215105809) box19941_13_gram10 box19941_13_gram13
private theorem box19941_13_gram9_checked : box19941_13_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram9_run box19941_13_gram9_left_eq box19941_13_gram9_right_eq box19941_13_gram10_checked box19941_13_gram13_checked

def box19941_13_gram7 : Tree 12 := .split 10 0x215321303210215321303210215353b1b731b031 3 11 (-183152831718296) box19941_13_gram8 box19941_13_gram9
private theorem box19941_13_gram7_checked : box19941_13_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram7_run box19941_13_gram7_left_eq box19941_13_gram7_right_eq box19941_13_gram8_checked box19941_13_gram9_checked

private def box19941_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram6_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram14_run0 : Option (Grid 12) := box19941_13_gram14_run0Rows.map Grid.ofRows
private theorem box19941_13_gram14_run0_eq : (box19941_13_gram6_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram14_run0 := by decide +kernel

private theorem box19941_13_gram14_run : box19941_13_gram6_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram14_run0 :=
  box19941_13_gram14_run0_eq

def box19941_13_gram14 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram14_checked : box19941_13_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram14_run (by decide +kernel)

def box19941_13_gram6 : Tree 12 := .split 0 0x0 1 11 (43826215105809) box19941_13_gram7 box19941_13_gram14
private theorem box19941_13_gram6_checked : box19941_13_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram6_run box19941_13_gram6_left_eq box19941_13_gram6_right_eq box19941_13_gram7_checked box19941_13_gram14_checked

private def box19941_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram5_right.bind (run row19941Orientation.signs 9 0xb1a4b174a17474b1b471b74174ba71baa1b4))).map Grid.toRows)
private def box19941_13_gram15_run0 : Option (Grid 12) := box19941_13_gram15_run0Rows.map Grid.ofRows
private theorem box19941_13_gram15_run0_eq : (box19941_13_gram5_right.bind (run row19941Orientation.signs 9 0xb1a4b174a17474b1b471b74174ba71baa1b4)) = box19941_13_gram15_run0 := by decide +kernel

private theorem box19941_13_gram15_run : box19941_13_gram5_right.bind (run row19941Orientation.signs 9 0xb1a4b174a17474b1b471b74174ba71baa1b4) = box19941_13_gram15_run0 :=
  box19941_13_gram15_run0_eq

def box19941_13_gram15 : Tree 12 := .close 9 0xb1a4b174a17474b1b471b74174ba71baa1b4
private theorem box19941_13_gram15_checked : box19941_13_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram15_run (by decide +kernel)

def box19941_13_gram5 : Tree 12 := .split 3 0x708387b3b731 4 11 (67047317874557) box19941_13_gram6 box19941_13_gram15
theorem box19941_13_gram5_checked : box19941_13_gram5.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram5_run box19941_13_gram5_left_eq box19941_13_gram5_right_eq box19941_13_gram6_checked box19941_13_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
