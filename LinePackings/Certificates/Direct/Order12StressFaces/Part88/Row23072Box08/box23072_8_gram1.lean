module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box08.Bounds

/-! # Gram checks for row 23072 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram0_left.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23072_8_gram1_run0 : Option (Grid 12) := box23072_8_gram1_run0Rows.map Grid.ofRows
private theorem box23072_8_gram1_run0_eq : (box23072_8_gram0_left.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23072_8_gram1_run0 := by decide +kernel

private theorem box23072_8_gram1_run : box23072_8_gram0_left.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23072_8_gram1_run0 :=
  box23072_8_gram1_run0_eq

private def box23072_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram1_run0 0 0 1 11 (68451477373796) false).map Grid.toRows)
private def box23072_8_gram1_left : Option (Grid 12) := box23072_8_gram1_leftRows.map Grid.ofRows
private theorem box23072_8_gram1_left_eq : splitChild? row23072Orientation.signs box23072_8_gram1_run0 0 0 1 11 (68451477373796) false = box23072_8_gram1_left := by decide +kernel

private def box23072_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram1_run0 0 0 1 11 (68451477373796) true).map Grid.toRows)
private def box23072_8_gram1_right : Option (Grid 12) := box23072_8_gram1_rightRows.map Grid.ofRows
private theorem box23072_8_gram1_right_eq : splitChild? row23072Orientation.signs box23072_8_gram1_run0 0 0 1 11 (68451477373796) true = box23072_8_gram1_right := by decide +kernel

private def box23072_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram1_left.bind (run row23072Orientation.signs 1 0x7062))).map Grid.toRows)
private def box23072_8_gram2_run0 : Option (Grid 12) := box23072_8_gram2_run0Rows.map Grid.ofRows
private theorem box23072_8_gram2_run0_eq : (box23072_8_gram1_left.bind (run row23072Orientation.signs 1 0x7062)) = box23072_8_gram2_run0 := by decide +kernel

private theorem box23072_8_gram2_run : box23072_8_gram1_left.bind (run row23072Orientation.signs 1 0x7062) = box23072_8_gram2_run0 :=
  box23072_8_gram2_run0_eq

private def box23072_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram2_run0 0 0 0 5 (164112083742768) false).map Grid.toRows)
private def box23072_8_gram2_left : Option (Grid 12) := box23072_8_gram2_leftRows.map Grid.ofRows
private theorem box23072_8_gram2_left_eq : splitChild? row23072Orientation.signs box23072_8_gram2_run0 0 0 0 5 (164112083742768) false = box23072_8_gram2_left := by decide +kernel

private def box23072_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram2_run0 0 0 0 5 (164112083742768) true).map Grid.toRows)
private def box23072_8_gram2_right : Option (Grid 12) := box23072_8_gram2_rightRows.map Grid.ofRows
private theorem box23072_8_gram2_right_eq : splitChild? row23072Orientation.signs box23072_8_gram2_run0 0 0 0 5 (164112083742768) true = box23072_8_gram2_right := by decide +kernel

private def box23072_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram2_left.bind (run row23072Orientation.signs 32 0x81baa1b8a8b781a6a16461b2b15286b1b781b261b251649021502130321061a47153615260525021215021303210a1b8a8b765727532b781b751502121502130532071203210738571537053502121505310))).map Grid.toRows)
private def box23072_8_gram3_run0 : Option (Grid 12) := box23072_8_gram3_run0Rows.map Grid.ofRows
private theorem box23072_8_gram3_run0_eq : (box23072_8_gram2_left.bind (run row23072Orientation.signs 32 0x81baa1b8a8b781a6a16461b2b15286b1b781b261b251649021502130321061a47153615260525021215021303210a1b8a8b765727532b781b751502121502130532071203210738571537053502121505310)) = box23072_8_gram3_run0 := by decide +kernel

private def box23072_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram3_run0.bind (run row23072Orientation.signs 9 0x81baa1b8a8b781a6a16461b2b15286b1b781))).map Grid.toRows)
private def box23072_8_gram3_run32 : Option (Grid 12) := box23072_8_gram3_run32Rows.map Grid.ofRows
private theorem box23072_8_gram3_run32_eq : (box23072_8_gram3_run0.bind (run row23072Orientation.signs 9 0x81baa1b8a8b781a6a16461b2b15286b1b781)) = box23072_8_gram3_run32 := by decide +kernel

private theorem box23072_8_gram3_run : box23072_8_gram2_left.bind (run row23072Orientation.signs 41 0x81baa1b8a8b781a6a16461b2b15286b1b781b261b251649021502130321061a47153615260525021215021303210a1b8a8b765727532b781b751502121502130532071203210738571537053502121505310) = box23072_8_gram3_run32 :=
  run_from_eq row23072Orientation.signs 32 9 0x81baa1b8a8b781a6a16461b2b15286b1b781b261b251649021502130321061a47153615260525021215021303210a1b8a8b765727532b781b751502121502130532071203210738571537053502121505310 box23072_8_gram3_run0_eq (box23072_8_gram3_run32_eq)

def box23072_8_gram3 : Tree 12 := .close 41 0x81baa1b8a8b781a6a16461b2b15286b1b781b261b251649021502130321061a47153615260525021215021303210a1b8a8b765727532b781b751502121502130532071203210738571537053502121505310
private theorem box23072_8_gram3_checked : box23072_8_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram3_run (by decide +kernel)

private theorem box23072_8_gram4_run : box23072_8_gram2_right.bind (run row23072Orientation.signs 0 0x0) = box23072_8_gram2_right :=
  run_from_zero row23072Orientation.signs 0 box23072_8_gram2_right

private def box23072_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram2_right 0 0 1 11 (45341255885944) false).map Grid.toRows)
private def box23072_8_gram4_left : Option (Grid 12) := box23072_8_gram4_leftRows.map Grid.ofRows
private theorem box23072_8_gram4_left_eq : splitChild? row23072Orientation.signs box23072_8_gram2_right 0 0 1 11 (45341255885944) false = box23072_8_gram4_left := by decide +kernel

private def box23072_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram2_right 0 0 1 11 (45341255885944) true).map Grid.toRows)
private def box23072_8_gram4_right : Option (Grid 12) := box23072_8_gram4_rightRows.map Grid.ofRows
private theorem box23072_8_gram4_right_eq : splitChild? row23072Orientation.signs box23072_8_gram2_right 0 0 1 11 (45341255885944) true = box23072_8_gram4_right := by decide +kernel

private def box23072_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram4_left.bind (run row23072Orientation.signs 7 0xb1a4b460a1b8a8b2b052b251b051))).map Grid.toRows)
private def box23072_8_gram5_run0 : Option (Grid 12) := box23072_8_gram5_run0Rows.map Grid.ofRows
private theorem box23072_8_gram5_run0_eq : (box23072_8_gram4_left.bind (run row23072Orientation.signs 7 0xb1a4b460a1b8a8b2b052b251b051)) = box23072_8_gram5_run0 := by decide +kernel

private theorem box23072_8_gram5_run : box23072_8_gram4_left.bind (run row23072Orientation.signs 7 0xb1a4b460a1b8a8b2b052b251b051) = box23072_8_gram5_run0 :=
  box23072_8_gram5_run0_eq

def box23072_8_gram5 : Tree 12 := .close 7 0xb1a4b460a1b8a8b2b052b251b051
private theorem box23072_8_gram5_checked : box23072_8_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram5_run (by decide +kernel)

private def box23072_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram4_right.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_8_gram6_run0 : Option (Grid 12) := box23072_8_gram6_run0Rows.map Grid.ofRows
private theorem box23072_8_gram6_run0_eq : (box23072_8_gram4_right.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_8_gram6_run0 := by decide +kernel

private theorem box23072_8_gram6_run : box23072_8_gram4_right.bind (run row23072Orientation.signs 1 0x61b5) = box23072_8_gram6_run0 :=
  box23072_8_gram6_run0_eq

private def box23072_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram6_run0 0 0 0 5 (185612445021838) false).map Grid.toRows)
private def box23072_8_gram6_left : Option (Grid 12) := box23072_8_gram6_leftRows.map Grid.ofRows
private theorem box23072_8_gram6_left_eq : splitChild? row23072Orientation.signs box23072_8_gram6_run0 0 0 0 5 (185612445021838) false = box23072_8_gram6_left := by decide +kernel

private def box23072_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram6_run0 0 0 0 5 (185612445021838) true).map Grid.toRows)
private def box23072_8_gram6_right : Option (Grid 12) := box23072_8_gram6_rightRows.map Grid.ofRows
private theorem box23072_8_gram6_right_eq : splitChild? row23072Orientation.signs box23072_8_gram6_run0 0 0 0 5 (185612445021838) true = box23072_8_gram6_right := by decide +kernel

private def box23072_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram6_left.bind (run row23072Orientation.signs 30 0xa1b881a6a164a8b261b286b182b1b261b2512130321021b661a4a1b8a8b7b781b751b2512130712032107153705361b0213032107385b05121505310))).map Grid.toRows)
private def box23072_8_gram7_run0 : Option (Grid 12) := box23072_8_gram7_run0Rows.map Grid.ofRows
private theorem box23072_8_gram7_run0_eq : (box23072_8_gram6_left.bind (run row23072Orientation.signs 30 0xa1b881a6a164a8b261b286b182b1b261b2512130321021b661a4a1b8a8b7b781b751b2512130712032107153705361b0213032107385b05121505310)) = box23072_8_gram7_run0 := by decide +kernel

private theorem box23072_8_gram7_run : box23072_8_gram6_left.bind (run row23072Orientation.signs 30 0xa1b881a6a164a8b261b286b182b1b261b2512130321021b661a4a1b8a8b7b781b751b2512130712032107153705361b0213032107385b05121505310) = box23072_8_gram7_run0 :=
  box23072_8_gram7_run0_eq

def box23072_8_gram7 : Tree 12 := .close 30 0xa1b881a6a164a8b261b286b182b1b261b2512130321021b661a4a1b8a8b7b781b751b2512130712032107153705361b0213032107385b05121505310
private theorem box23072_8_gram7_checked : box23072_8_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram7_run (by decide +kernel)

private def box23072_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram6_right.bind (run row23072Orientation.signs 11 0xb094b064b4a1a1b8a861a164a1b461b0b960b460b051))).map Grid.toRows)
private def box23072_8_gram8_run0 : Option (Grid 12) := box23072_8_gram8_run0Rows.map Grid.ofRows
private theorem box23072_8_gram8_run0_eq : (box23072_8_gram6_right.bind (run row23072Orientation.signs 11 0xb094b064b4a1a1b8a861a164a1b461b0b960b460b051)) = box23072_8_gram8_run0 := by decide +kernel

private theorem box23072_8_gram8_run : box23072_8_gram6_right.bind (run row23072Orientation.signs 11 0xb094b064b4a1a1b8a861a164a1b461b0b960b460b051) = box23072_8_gram8_run0 :=
  box23072_8_gram8_run0_eq

def box23072_8_gram8 : Tree 12 := .close 11 0xb094b064b4a1a1b8a861a164a1b461b0b960b460b051
private theorem box23072_8_gram8_checked : box23072_8_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box23072_8_gram8_run (by decide +kernel)

def box23072_8_gram6 : Tree 12 := .split 1 0x61b5 0 5 (185612445021838) box23072_8_gram7 box23072_8_gram8
private theorem box23072_8_gram6_checked : box23072_8_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram6_run box23072_8_gram6_left_eq box23072_8_gram6_right_eq box23072_8_gram7_checked box23072_8_gram8_checked

def box23072_8_gram4 : Tree 12 := .split 0 0x0 1 11 (45341255885944) box23072_8_gram5 box23072_8_gram6
private theorem box23072_8_gram4_checked : box23072_8_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram4_run box23072_8_gram4_left_eq box23072_8_gram4_right_eq box23072_8_gram5_checked box23072_8_gram6_checked

def box23072_8_gram2 : Tree 12 := .split 1 0x7062 0 5 (164112083742768) box23072_8_gram3 box23072_8_gram4
private theorem box23072_8_gram2_checked : box23072_8_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_8_gram2_run box23072_8_gram2_left_eq box23072_8_gram2_right_eq box23072_8_gram3_checked box23072_8_gram4_checked

private theorem box23072_8_gram9_run : box23072_8_gram1_right.bind (run row23072Orientation.signs 0 0x0) = box23072_8_gram1_right :=
  run_from_zero row23072Orientation.signs 0 box23072_8_gram1_right

private def box23072_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram1_right 0 0 0 5 (164112083742768) false).map Grid.toRows)
private def box23072_8_gram9_left : Option (Grid 12) := box23072_8_gram9_leftRows.map Grid.ofRows
private theorem box23072_8_gram9_left_eq : splitChild? row23072Orientation.signs box23072_8_gram1_right 0 0 0 5 (164112083742768) false = box23072_8_gram9_left := by decide +kernel

private def box23072_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram1_right 0 0 0 5 (164112083742768) true).map Grid.toRows)
private def box23072_8_gram9_right : Option (Grid 12) := box23072_8_gram9_rightRows.map Grid.ofRows
private theorem box23072_8_gram9_right_eq : splitChild? row23072Orientation.signs box23072_8_gram1_right 0 0 0 5 (164112083742768) true = box23072_8_gram9_right := by decide +kernel

private def box23072_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram9_left.bind (run row23072Orientation.signs 21 0x502121502130321021533251502121502130532032105021215021303210215350212130532032102150))).map Grid.toRows)
private def box23072_8_gram10_run0 : Option (Grid 12) := box23072_8_gram10_run0Rows.map Grid.ofRows
private theorem box23072_8_gram10_run0_eq : (box23072_8_gram9_left.bind (run row23072Orientation.signs 21 0x502121502130321021533251502121502130532032105021215021303210215350212130532032102150)) = box23072_8_gram10_run0 := by decide +kernel

private theorem box23072_8_gram10_run : box23072_8_gram9_left.bind (run row23072Orientation.signs 21 0x502121502130321021533251502121502130532032105021215021303210215350212130532032102150) = box23072_8_gram10_run0 :=
  box23072_8_gram10_run0_eq

def box23072_8_gram10 : Tree 12 := .close 21 0x502121502130321021533251502121502130532032105021215021303210215350212130532032102150
private theorem box23072_8_gram10_checked : box23072_8_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram10_run (by decide +kernel)

private theorem box23072_8_gram11_run : box23072_8_gram9_right.bind (run row23072Orientation.signs 0 0x0) = box23072_8_gram9_right :=
  run_from_zero row23072Orientation.signs 0 box23072_8_gram9_right

private def box23072_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram9_right 0 0 1 11 (91561698861648) false).map Grid.toRows)
private def box23072_8_gram11_left : Option (Grid 12) := box23072_8_gram11_leftRows.map Grid.ofRows
private theorem box23072_8_gram11_left_eq : splitChild? row23072Orientation.signs box23072_8_gram9_right 0 0 1 11 (91561698861648) false = box23072_8_gram11_left := by decide +kernel

private def box23072_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram9_right 0 0 1 11 (91561698861648) true).map Grid.toRows)
private def box23072_8_gram11_right : Option (Grid 12) := box23072_8_gram11_rightRows.map Grid.ofRows
private theorem box23072_8_gram11_right_eq : splitChild? row23072Orientation.signs box23072_8_gram9_right 0 0 1 11 (91561698861648) true = box23072_8_gram11_right := by decide +kernel

private def box23072_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram11_left.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_8_gram12_run0 : Option (Grid 12) := box23072_8_gram12_run0Rows.map Grid.ofRows
private theorem box23072_8_gram12_run0_eq : (box23072_8_gram11_left.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_8_gram12_run0 := by decide +kernel

private theorem box23072_8_gram12_run : box23072_8_gram11_left.bind (run row23072Orientation.signs 1 0x61b5) = box23072_8_gram12_run0 :=
  box23072_8_gram12_run0_eq

private def box23072_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram12_run0 0 0 0 5 (185612445021838) false).map Grid.toRows)
private def box23072_8_gram12_left : Option (Grid 12) := box23072_8_gram12_leftRows.map Grid.ofRows
private theorem box23072_8_gram12_left_eq : splitChild? row23072Orientation.signs box23072_8_gram12_run0 0 0 0 5 (185612445021838) false = box23072_8_gram12_left := by decide +kernel

private def box23072_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram12_run0 0 0 0 5 (185612445021838) true).map Grid.toRows)
private def box23072_8_gram12_right : Option (Grid 12) := box23072_8_gram12_rightRows.map Grid.ofRows
private theorem box23072_8_gram12_right_eq : splitChild? row23072Orientation.signs box23072_8_gram12_run0 0 0 0 5 (185612445021838) true = box23072_8_gram12_right := by decide +kernel

private def box23072_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram12_left.bind (run row23072Orientation.signs 9 0xa861a16461b06490a16061b5605265b0b051))).map Grid.toRows)
private def box23072_8_gram13_run0 : Option (Grid 12) := box23072_8_gram13_run0Rows.map Grid.ofRows
private theorem box23072_8_gram13_run0_eq : (box23072_8_gram12_left.bind (run row23072Orientation.signs 9 0xa861a16461b06490a16061b5605265b0b051)) = box23072_8_gram13_run0 := by decide +kernel

private theorem box23072_8_gram13_run : box23072_8_gram12_left.bind (run row23072Orientation.signs 9 0xa861a16461b06490a16061b5605265b0b051) = box23072_8_gram13_run0 :=
  box23072_8_gram13_run0_eq

private def box23072_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram13_run0 0 0 1 11 (80006588117722) false).map Grid.toRows)
private def box23072_8_gram13_left : Option (Grid 12) := box23072_8_gram13_leftRows.map Grid.ofRows
private theorem box23072_8_gram13_left_eq : splitChild? row23072Orientation.signs box23072_8_gram13_run0 0 0 1 11 (80006588117722) false = box23072_8_gram13_left := by decide +kernel

private def box23072_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram13_run0 0 0 1 11 (80006588117722) true).map Grid.toRows)
private def box23072_8_gram13_right : Option (Grid 12) := box23072_8_gram13_rightRows.map Grid.ofRows
private theorem box23072_8_gram13_right_eq : splitChild? row23072Orientation.signs box23072_8_gram13_run0 0 0 1 11 (80006588117722) true = box23072_8_gram13_right := by decide +kernel

private def box23072_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram13_left.bind (run row23072Orientation.signs 8 0x10b5b09440b1b4a1b960b460a1b8b051))).map Grid.toRows)
private def box23072_8_gram14_run0 : Option (Grid 12) := box23072_8_gram14_run0Rows.map Grid.ofRows
private theorem box23072_8_gram14_run0_eq : (box23072_8_gram13_left.bind (run row23072Orientation.signs 8 0x10b5b09440b1b4a1b960b460a1b8b051)) = box23072_8_gram14_run0 := by decide +kernel

private theorem box23072_8_gram14_run : box23072_8_gram13_left.bind (run row23072Orientation.signs 8 0x10b5b09440b1b4a1b960b460a1b8b051) = box23072_8_gram14_run0 :=
  box23072_8_gram14_run0_eq

def box23072_8_gram14 : Tree 12 := .close 8 0x10b5b09440b1b4a1b960b460a1b8b051
private theorem box23072_8_gram14_checked : box23072_8_gram14.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram14_run (by decide +kernel)

private def box23072_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram13_right.bind (run row23072Orientation.signs 10 0xba8181baa1b8a164a8b1a86161b061b565b0b051))).map Grid.toRows)
private def box23072_8_gram15_run0 : Option (Grid 12) := box23072_8_gram15_run0Rows.map Grid.ofRows
private theorem box23072_8_gram15_run0_eq : (box23072_8_gram13_right.bind (run row23072Orientation.signs 10 0xba8181baa1b8a164a8b1a86161b061b565b0b051)) = box23072_8_gram15_run0 := by decide +kernel

private theorem box23072_8_gram15_run : box23072_8_gram13_right.bind (run row23072Orientation.signs 10 0xba8181baa1b8a164a8b1a86161b061b565b0b051) = box23072_8_gram15_run0 :=
  box23072_8_gram15_run0_eq

def box23072_8_gram15 : Tree 12 := .close 10 0xba8181baa1b8a164a8b1a86161b061b565b0b051
private theorem box23072_8_gram15_checked : box23072_8_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box23072_8_gram15_run (by decide +kernel)

def box23072_8_gram13 : Tree 12 := .split 9 0xa861a16461b06490a16061b5605265b0b051 1 11 (80006588117722) box23072_8_gram14 box23072_8_gram15
private theorem box23072_8_gram13_checked : box23072_8_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box23072_8_gram13_run box23072_8_gram13_left_eq box23072_8_gram13_right_eq box23072_8_gram14_checked box23072_8_gram15_checked

private def box23072_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram12_right.bind (run row23072Orientation.signs 2 0xb960b051))).map Grid.toRows)
private def box23072_8_gram16_run0 : Option (Grid 12) := box23072_8_gram16_run0Rows.map Grid.ofRows
private theorem box23072_8_gram16_run0_eq : (box23072_8_gram12_right.bind (run row23072Orientation.signs 2 0xb960b051)) = box23072_8_gram16_run0 := by decide +kernel

private theorem box23072_8_gram16_run : box23072_8_gram12_right.bind (run row23072Orientation.signs 2 0xb960b051) = box23072_8_gram16_run0 :=
  box23072_8_gram16_run0_eq

private def box23072_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram16_run0 0 0 1 11 (80006588117722) false).map Grid.toRows)
private def box23072_8_gram16_left : Option (Grid 12) := box23072_8_gram16_leftRows.map Grid.ofRows
private theorem box23072_8_gram16_left_eq : splitChild? row23072Orientation.signs box23072_8_gram16_run0 0 0 1 11 (80006588117722) false = box23072_8_gram16_left := by decide +kernel

private def box23072_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram16_run0 0 0 1 11 (80006588117722) true).map Grid.toRows)
private def box23072_8_gram16_right : Option (Grid 12) := box23072_8_gram16_rightRows.map Grid.ofRows
private theorem box23072_8_gram16_right_eq : splitChild? row23072Orientation.signs box23072_8_gram16_run0 0 0 1 11 (80006588117722) true = box23072_8_gram16_right := by decide +kernel

private def box23072_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram16_left.bind (run row23072Orientation.signs 10 0x41baa1b8a861a16461b0b490b960a194b05191b0))).map Grid.toRows)
private def box23072_8_gram17_run0 : Option (Grid 12) := box23072_8_gram17_run0Rows.map Grid.ofRows
private theorem box23072_8_gram17_run0_eq : (box23072_8_gram16_left.bind (run row23072Orientation.signs 10 0x41baa1b8a861a16461b0b490b960a194b05191b0)) = box23072_8_gram17_run0 := by decide +kernel

private theorem box23072_8_gram17_run : box23072_8_gram16_left.bind (run row23072Orientation.signs 10 0x41baa1b8a861a16461b0b490b960a194b05191b0) = box23072_8_gram17_run0 :=
  box23072_8_gram17_run0_eq

def box23072_8_gram17 : Tree 12 := .close 10 0x41baa1b8a861a16461b0b490b960a194b05191b0
private theorem box23072_8_gram17_checked : box23072_8_gram17.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram17_run (by decide +kernel)

private def box23072_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram16_right.bind (run row23072Orientation.signs 10 0xa861a16486b154b1a1b061b0b490b960b460b051))).map Grid.toRows)
private def box23072_8_gram18_run0 : Option (Grid 12) := box23072_8_gram18_run0Rows.map Grid.ofRows
private theorem box23072_8_gram18_run0_eq : (box23072_8_gram16_right.bind (run row23072Orientation.signs 10 0xa861a16486b154b1a1b061b0b490b960b460b051)) = box23072_8_gram18_run0 := by decide +kernel

private theorem box23072_8_gram18_run : box23072_8_gram16_right.bind (run row23072Orientation.signs 10 0xa861a16486b154b1a1b061b0b490b960b460b051) = box23072_8_gram18_run0 :=
  box23072_8_gram18_run0_eq

private def box23072_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram18_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box23072_8_gram18_left : Option (Grid 12) := box23072_8_gram18_leftRows.map Grid.ofRows
private theorem box23072_8_gram18_left_eq : splitChild? row23072Orientation.signs box23072_8_gram18_run0 0 0 0 5 (196362625661373) false = box23072_8_gram18_left := by decide +kernel

private def box23072_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram18_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box23072_8_gram18_right : Option (Grid 12) := box23072_8_gram18_rightRows.map Grid.ofRows
private theorem box23072_8_gram18_right_eq : splitChild? row23072Orientation.signs box23072_8_gram18_run0 0 0 0 5 (196362625661373) true = box23072_8_gram18_right := by decide +kernel

private def box23072_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram18_left.bind (run row23072Orientation.signs 32 0xa85454a3a382a872a8b1a5b184b154b1b4a1a281a27143518531823143b0b490b96084ba54ba81ba71baa1b8b7a882a7a587a287a16482536052a8b1a861a23165b061b0b490649071203210a3b87032b351b0514051325021505310))).map Grid.toRows)
private def box23072_8_gram19_run0 : Option (Grid 12) := box23072_8_gram19_run0Rows.map Grid.ofRows
private theorem box23072_8_gram19_run0_eq : (box23072_8_gram18_left.bind (run row23072Orientation.signs 32 0xa85454a3a382a872a8b1a5b184b154b1b4a1a281a27143518531823143b0b490b96084ba54ba81ba71baa1b8b7a882a7a587a287a16482536052a8b1a861a23165b061b0b490649071203210a3b87032b351b0514051325021505310)) = box23072_8_gram19_run0 := by decide +kernel

private def box23072_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram19_run0.bind (run row23072Orientation.signs 14 0xa85454a3a382a872a8b1a5b184b154b1b4a1a281a271435185318231))).map Grid.toRows)
private def box23072_8_gram19_run32 : Option (Grid 12) := box23072_8_gram19_run32Rows.map Grid.ofRows
private theorem box23072_8_gram19_run32_eq : (box23072_8_gram19_run0.bind (run row23072Orientation.signs 14 0xa85454a3a382a872a8b1a5b184b154b1b4a1a281a271435185318231)) = box23072_8_gram19_run32 := by decide +kernel

private theorem box23072_8_gram19_run : box23072_8_gram18_left.bind (run row23072Orientation.signs 46 0xa85454a3a382a872a8b1a5b184b154b1b4a1a281a27143518531823143b0b490b96084ba54ba81ba71baa1b8b7a882a7a587a287a16482536052a8b1a861a23165b061b0b490649071203210a3b87032b351b0514051325021505310) = box23072_8_gram19_run32 :=
  run_from_eq row23072Orientation.signs 32 14 0xa85454a3a382a872a8b1a5b184b154b1b4a1a281a27143518531823143b0b490b96084ba54ba81ba71baa1b8b7a882a7a587a287a16482536052a8b1a861a23165b061b0b490649071203210a3b87032b351b0514051325021505310 box23072_8_gram19_run0_eq (box23072_8_gram19_run32_eq)

def box23072_8_gram19 : Tree 12 := .close 46 0xa85454a3a382a872a8b1a5b184b154b1b4a1a281a27143518531823143b0b490b96084ba54ba81ba71baa1b8b7a882a7a587a287a16482536052a8b1a861a23165b061b0b490649071203210a3b87032b351b0514051325021505310
private theorem box23072_8_gram19_checked : box23072_8_gram19.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram19_run (by decide +kernel)

private def box23072_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram18_right.bind (run row23072Orientation.signs 8 0x41baa1b8a8b1a86161b0b490b960b051))).map Grid.toRows)
private def box23072_8_gram20_run0 : Option (Grid 12) := box23072_8_gram20_run0Rows.map Grid.ofRows
private theorem box23072_8_gram20_run0_eq : (box23072_8_gram18_right.bind (run row23072Orientation.signs 8 0x41baa1b8a8b1a86161b0b490b960b051)) = box23072_8_gram20_run0 := by decide +kernel

private theorem box23072_8_gram20_run : box23072_8_gram18_right.bind (run row23072Orientation.signs 8 0x41baa1b8a8b1a86161b0b490b960b051) = box23072_8_gram20_run0 :=
  box23072_8_gram20_run0_eq

def box23072_8_gram20 : Tree 12 := .close 8 0x41baa1b8a8b1a86161b0b490b960b051
private theorem box23072_8_gram20_checked : box23072_8_gram20.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box23072_8_gram20_run (by decide +kernel)

def box23072_8_gram18 : Tree 12 := .split 10 0xa861a16486b154b1a1b061b0b490b960b460b051 0 5 (196362625661373) box23072_8_gram19 box23072_8_gram20
private theorem box23072_8_gram18_checked : box23072_8_gram18.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram18_run box23072_8_gram18_left_eq box23072_8_gram18_right_eq box23072_8_gram19_checked box23072_8_gram20_checked

def box23072_8_gram16 : Tree 12 := .split 2 0xb960b051 1 11 (80006588117722) box23072_8_gram17 box23072_8_gram18
private theorem box23072_8_gram16_checked : box23072_8_gram16.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram16_run box23072_8_gram16_left_eq box23072_8_gram16_right_eq box23072_8_gram17_checked box23072_8_gram18_checked

def box23072_8_gram12 : Tree 12 := .split 1 0x61b5 0 5 (185612445021838) box23072_8_gram13 box23072_8_gram16
private theorem box23072_8_gram12_checked : box23072_8_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box23072_8_gram12_run box23072_8_gram12_left_eq box23072_8_gram12_right_eq box23072_8_gram13_checked box23072_8_gram16_checked

private def box23072_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram11_right.bind (run row23072Orientation.signs 3 0x61b061b5b051))).map Grid.toRows)
private def box23072_8_gram21_run0 : Option (Grid 12) := box23072_8_gram21_run0Rows.map Grid.ofRows
private theorem box23072_8_gram21_run0_eq : (box23072_8_gram11_right.bind (run row23072Orientation.signs 3 0x61b061b5b051)) = box23072_8_gram21_run0 := by decide +kernel

private theorem box23072_8_gram21_run : box23072_8_gram11_right.bind (run row23072Orientation.signs 3 0x61b061b5b051) = box23072_8_gram21_run0 :=
  box23072_8_gram21_run0_eq

private def box23072_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram21_run0 0 0 0 5 (185612445021838) false).map Grid.toRows)
private def box23072_8_gram21_left : Option (Grid 12) := box23072_8_gram21_leftRows.map Grid.ofRows
private theorem box23072_8_gram21_left_eq : splitChild? row23072Orientation.signs box23072_8_gram21_run0 0 0 0 5 (185612445021838) false = box23072_8_gram21_left := by decide +kernel

private def box23072_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram21_run0 0 0 0 5 (185612445021838) true).map Grid.toRows)
private def box23072_8_gram21_right : Option (Grid 12) := box23072_8_gram21_rightRows.map Grid.ofRows
private theorem box23072_8_gram21_right_eq : splitChild? row23072Orientation.signs box23072_8_gram21_run0 0 0 0 5 (185612445021838) true = box23072_8_gram21_right := by decide +kernel

private def box23072_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram21_left.bind (run row23072Orientation.signs 32 0xa064a0724051a6b064b0b4a054baa587b0a4a273a253a072a8b1a5b154b1a821a321b4a0b460a13082a7a385a273a253a072a532a821a321a385a573a273a253a5b1a8614061a32121303210a187a385a164a064a273a5b1a3216490a164a2734061a321a3b06490213071203210a3b8a587a287a187a164a0648253a861406161b06490213061b5a164605286b18671406161b0649071206510321061b57153705365b260527032b25165b061b0213032107385b351b05121505310))).map Grid.toRows)
private def box23072_8_gram22_run0 : Option (Grid 12) := box23072_8_gram22_run0Rows.map Grid.ofRows
private theorem box23072_8_gram22_run0_eq : (box23072_8_gram21_left.bind (run row23072Orientation.signs 32 0xa064a0724051a6b064b0b4a054baa587b0a4a273a253a072a8b1a5b154b1a821a321b4a0b460a13082a7a385a273a253a072a532a821a321a385a573a273a253a5b1a8614061a32121303210a187a385a164a064a273a5b1a3216490a164a2734061a321a3b06490213071203210a3b8a587a287a187a164a0648253a861406161b06490213061b5a164605286b18671406161b0649071206510321061b57153705365b260527032b25165b061b0213032107385b351b05121505310)) = box23072_8_gram22_run0 := by decide +kernel

private def box23072_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram22_run0.bind (run row23072Orientation.signs 32 0xa064a0724051a6b064b0b4a054baa587b0a4a273a253a072a8b1a5b154b1a821a321b4a0b460a13082a7a385a273a253a072a532a821a321a385a573a273a253a5b1a8614061a32121303210a187a385a164a064a273a5b1a3216490a164a2734061a321a3b06490213071203210a3b8a587a287a187a164a0648253))).map Grid.toRows)
private def box23072_8_gram22_run32 : Option (Grid 12) := box23072_8_gram22_run32Rows.map Grid.ofRows
private theorem box23072_8_gram22_run32_eq : (box23072_8_gram22_run0.bind (run row23072Orientation.signs 32 0xa064a0724051a6b064b0b4a054baa587b0a4a273a253a072a8b1a5b154b1a821a321b4a0b460a13082a7a385a273a253a072a532a821a321a385a573a273a253a5b1a8614061a32121303210a187a385a164a064a273a5b1a3216490a164a2734061a321a3b06490213071203210a3b8a587a287a187a164a0648253)) = box23072_8_gram22_run32 := by decide +kernel

private def box23072_8_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram22_run32.bind (run row23072Orientation.signs 30 0xa064a0724051a6b064b0b4a054baa587b0a4a273a253a072a8b1a5b154b1a821a321b4a0b460a13082a7a385a273a253a072a532a821a321a385a573))).map Grid.toRows)
private def box23072_8_gram22_run64 : Option (Grid 12) := box23072_8_gram22_run64Rows.map Grid.ofRows
private theorem box23072_8_gram22_run64_eq : (box23072_8_gram22_run32.bind (run row23072Orientation.signs 30 0xa064a0724051a6b064b0b4a054baa587b0a4a273a253a072a8b1a5b154b1a821a321b4a0b460a13082a7a385a273a253a072a532a821a321a385a573)) = box23072_8_gram22_run64 := by decide +kernel

private theorem box23072_8_gram22_run : box23072_8_gram21_left.bind (run row23072Orientation.signs 94 0xa064a0724051a6b064b0b4a054baa587b0a4a273a253a072a8b1a5b154b1a821a321b4a0b460a13082a7a385a273a253a072a532a821a321a385a573a273a253a5b1a8614061a32121303210a187a385a164a064a273a5b1a3216490a164a2734061a321a3b06490213071203210a3b8a587a287a187a164a0648253a861406161b06490213061b5a164605286b18671406161b0649071206510321061b57153705365b260527032b25165b061b0213032107385b351b05121505310) = box23072_8_gram22_run64 :=
  run_from_eq row23072Orientation.signs 32 62 0xa064a0724051a6b064b0b4a054baa587b0a4a273a253a072a8b1a5b154b1a821a321b4a0b460a13082a7a385a273a253a072a532a821a321a385a573a273a253a5b1a8614061a32121303210a187a385a164a064a273a5b1a3216490a164a2734061a321a3b06490213071203210a3b8a587a287a187a164a0648253a861406161b06490213061b5a164605286b18671406161b0649071206510321061b57153705365b260527032b25165b061b0213032107385b351b05121505310 box23072_8_gram22_run0_eq (run_from_eq row23072Orientation.signs 32 30 0xa064a0724051a6b064b0b4a054baa587b0a4a273a253a072a8b1a5b154b1a821a321b4a0b460a13082a7a385a273a253a072a532a821a321a385a573a273a253a5b1a8614061a32121303210a187a385a164a064a273a5b1a3216490a164a2734061a321a3b06490213071203210a3b8a587a287a187a164a0648253 box23072_8_gram22_run32_eq (box23072_8_gram22_run64_eq))

def box23072_8_gram22 : Tree 12 := .close 94 0xa064a0724051a6b064b0b4a054baa587b0a4a273a253a072a8b1a5b154b1a821a321b4a0b460a13082a7a385a273a253a072a532a821a321a385a573a273a253a5b1a8614061a32121303210a187a385a164a064a273a5b1a3216490a164a2734061a321a3b06490213071203210a3b8a587a287a187a164a0648253a861406161b06490213061b5a164605286b18671406161b0649071206510321061b57153705365b260527032b25165b061b0213032107385b351b05121505310
private theorem box23072_8_gram22_checked : box23072_8_gram22.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram22_run (by decide +kernel)

private def box23072_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram21_right.bind (run row23072Orientation.signs 4 0xa16061b565105310))).map Grid.toRows)
private def box23072_8_gram23_run0 : Option (Grid 12) := box23072_8_gram23_run0Rows.map Grid.ofRows
private theorem box23072_8_gram23_run0_eq : (box23072_8_gram21_right.bind (run row23072Orientation.signs 4 0xa16061b565105310)) = box23072_8_gram23_run0 := by decide +kernel

private theorem box23072_8_gram23_run : box23072_8_gram21_right.bind (run row23072Orientation.signs 4 0xa16061b565105310) = box23072_8_gram23_run0 :=
  box23072_8_gram23_run0_eq

private def box23072_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram23_run0 0 0 1 11 (103116809605574) false).map Grid.toRows)
private def box23072_8_gram23_left : Option (Grid 12) := box23072_8_gram23_leftRows.map Grid.ofRows
private theorem box23072_8_gram23_left_eq : splitChild? row23072Orientation.signs box23072_8_gram23_run0 0 0 1 11 (103116809605574) false = box23072_8_gram23_left := by decide +kernel

private def box23072_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram23_run0 0 0 1 11 (103116809605574) true).map Grid.toRows)
private def box23072_8_gram23_right : Option (Grid 12) := box23072_8_gram23_rightRows.map Grid.ofRows
private theorem box23072_8_gram23_right_eq : splitChild? row23072Orientation.signs box23072_8_gram23_run0 0 0 1 11 (103116809605574) true = box23072_8_gram23_right := by decide +kernel

private def box23072_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram23_left.bind (run row23072Orientation.signs 11 0xa5b1a861a164a3b861b5a8616510a16461b0b351b051))).map Grid.toRows)
private def box23072_8_gram24_run0 : Option (Grid 12) := box23072_8_gram24_run0Rows.map Grid.ofRows
private theorem box23072_8_gram24_run0_eq : (box23072_8_gram23_left.bind (run row23072Orientation.signs 11 0xa5b1a861a164a3b861b5a8616510a16461b0b351b051)) = box23072_8_gram24_run0 := by decide +kernel

private theorem box23072_8_gram24_run : box23072_8_gram23_left.bind (run row23072Orientation.signs 11 0xa5b1a861a164a3b861b5a8616510a16461b0b351b051) = box23072_8_gram24_run0 :=
  box23072_8_gram24_run0_eq

private def box23072_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram24_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box23072_8_gram24_left : Option (Grid 12) := box23072_8_gram24_leftRows.map Grid.ofRows
private theorem box23072_8_gram24_left_eq : splitChild? row23072Orientation.signs box23072_8_gram24_run0 0 0 0 5 (196362625661373) false = box23072_8_gram24_left := by decide +kernel

private def box23072_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram24_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box23072_8_gram24_right : Option (Grid 12) := box23072_8_gram24_rightRows.map Grid.ofRows
private theorem box23072_8_gram24_right_eq : splitChild? row23072Orientation.signs box23072_8_gram24_run0 0 0 0 5 (196362625661373) true = box23072_8_gram24_right := by decide +kernel

private def box23072_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram24_left.bind (run row23072Orientation.signs 32 0xa73273a17381a271a351a251a541a23154ba81ba71baa1b8b7a8a587a164a8b1a5b1a861b4906490b960a1646052a13286b14061a3b061b0649071203210a3b861b5705365b260527032a2b1a0b1b351b251b0513250215065105310))).map Grid.toRows)
private def box23072_8_gram25_run0 : Option (Grid 12) := box23072_8_gram25_run0Rows.map Grid.ofRows
private theorem box23072_8_gram25_run0_eq : (box23072_8_gram24_left.bind (run row23072Orientation.signs 32 0xa73273a17381a271a351a251a541a23154ba81ba71baa1b8b7a8a587a164a8b1a5b1a861b4906490b960a1646052a13286b14061a3b061b0649071203210a3b861b5705365b260527032a2b1a0b1b351b251b0513250215065105310)) = box23072_8_gram25_run0 := by decide +kernel

private def box23072_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram25_run0.bind (run row23072Orientation.signs 14 0xa73273a17381a271a351a251a541a23154ba81ba71baa1b8b7a8a587))).map Grid.toRows)
private def box23072_8_gram25_run32 : Option (Grid 12) := box23072_8_gram25_run32Rows.map Grid.ofRows
private theorem box23072_8_gram25_run32_eq : (box23072_8_gram25_run0.bind (run row23072Orientation.signs 14 0xa73273a17381a271a351a251a541a23154ba81ba71baa1b8b7a8a587)) = box23072_8_gram25_run32 := by decide +kernel

private theorem box23072_8_gram25_run : box23072_8_gram24_left.bind (run row23072Orientation.signs 46 0xa73273a17381a271a351a251a541a23154ba81ba71baa1b8b7a8a587a164a8b1a5b1a861b4906490b960a1646052a13286b14061a3b061b0649071203210a3b861b5705365b260527032a2b1a0b1b351b251b0513250215065105310) = box23072_8_gram25_run32 :=
  run_from_eq row23072Orientation.signs 32 14 0xa73273a17381a271a351a251a541a23154ba81ba71baa1b8b7a8a587a164a8b1a5b1a861b4906490b960a1646052a13286b14061a3b061b0649071203210a3b861b5705365b260527032a2b1a0b1b351b251b0513250215065105310 box23072_8_gram25_run0_eq (box23072_8_gram25_run32_eq)

def box23072_8_gram25 : Tree 12 := .close 46 0xa73273a17381a271a351a251a541a23154ba81ba71baa1b8b7a8a587a164a8b1a5b1a861b4906490b960a1646052a13286b14061a3b061b0649071203210a3b861b5705365b260527032a2b1a0b1b351b251b0513250215065105310
private theorem box23072_8_gram25_checked : box23072_8_gram25.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram25_run (by decide +kernel)

private def box23072_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram24_right.bind (run row23072Orientation.signs 32 0xa38773a57385a875a375a35475a3a8b1a5b185b154b1b4a1a3514351a541a53181baa1b843a643a5a164a853a1536352a13254b1a2b1a231a3b043b061b0b490b960a3b87385a5b3a0b1b351b251b051325021505310))).map Grid.toRows)
private def box23072_8_gram26_run0 : Option (Grid 12) := box23072_8_gram26_run0Rows.map Grid.ofRows
private theorem box23072_8_gram26_run0_eq : (box23072_8_gram24_right.bind (run row23072Orientation.signs 32 0xa38773a57385a875a375a35475a3a8b1a5b185b154b1b4a1a3514351a541a53181baa1b843a643a5a164a853a1536352a13254b1a2b1a231a3b043b061b0b490b960a3b87385a5b3a0b1b351b251b051325021505310)) = box23072_8_gram26_run0 := by decide +kernel

private def box23072_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram26_run0.bind (run row23072Orientation.signs 11 0xa38773a57385a875a375a35475a3a8b1a5b185b154b1))).map Grid.toRows)
private def box23072_8_gram26_run32 : Option (Grid 12) := box23072_8_gram26_run32Rows.map Grid.ofRows
private theorem box23072_8_gram26_run32_eq : (box23072_8_gram26_run0.bind (run row23072Orientation.signs 11 0xa38773a57385a875a375a35475a3a8b1a5b185b154b1)) = box23072_8_gram26_run32 := by decide +kernel

private theorem box23072_8_gram26_run : box23072_8_gram24_right.bind (run row23072Orientation.signs 43 0xa38773a57385a875a375a35475a3a8b1a5b185b154b1b4a1a3514351a541a53181baa1b843a643a5a164a853a1536352a13254b1a2b1a231a3b043b061b0b490b960a3b87385a5b3a0b1b351b251b051325021505310) = box23072_8_gram26_run32 :=
  run_from_eq row23072Orientation.signs 32 11 0xa38773a57385a875a375a35475a3a8b1a5b185b154b1b4a1a3514351a541a53181baa1b843a643a5a164a853a1536352a13254b1a2b1a231a3b043b061b0b490b960a3b87385a5b3a0b1b351b251b051325021505310 box23072_8_gram26_run0_eq (box23072_8_gram26_run32_eq)

def box23072_8_gram26 : Tree 12 := .close 43 0xa38773a57385a875a375a35475a3a8b1a5b185b154b1b4a1a3514351a541a53181baa1b843a643a5a164a853a1536352a13254b1a2b1a231a3b043b061b0b490b960a3b87385a5b3a0b1b351b251b051325021505310
private theorem box23072_8_gram26_checked : box23072_8_gram26.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box23072_8_gram26_run (by decide +kernel)

def box23072_8_gram24 : Tree 12 := .split 11 0xa5b1a861a164a3b861b5a8616510a16461b0b351b051 0 5 (196362625661373) box23072_8_gram25 box23072_8_gram26
private theorem box23072_8_gram24_checked : box23072_8_gram24.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box23072_8_gram24_run box23072_8_gram24_left_eq box23072_8_gram24_right_eq box23072_8_gram25_checked box23072_8_gram26_checked

private def box23072_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram23_right.bind (run row23072Orientation.signs 12 0xa587a164a5b1a86161b5a164651061b561b06510b05161b0))).map Grid.toRows)
private def box23072_8_gram27_run0 : Option (Grid 12) := box23072_8_gram27_run0Rows.map Grid.ofRows
private theorem box23072_8_gram27_run0_eq : (box23072_8_gram23_right.bind (run row23072Orientation.signs 12 0xa587a164a5b1a86161b5a164651061b561b06510b05161b0)) = box23072_8_gram27_run0 := by decide +kernel

private theorem box23072_8_gram27_run : box23072_8_gram23_right.bind (run row23072Orientation.signs 12 0xa587a164a5b1a86161b5a164651061b561b06510b05161b0) = box23072_8_gram27_run0 :=
  box23072_8_gram27_run0_eq

private def box23072_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram27_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box23072_8_gram27_left : Option (Grid 12) := box23072_8_gram27_leftRows.map Grid.ofRows
private theorem box23072_8_gram27_left_eq : splitChild? row23072Orientation.signs box23072_8_gram27_run0 0 0 0 5 (196362625661373) false = box23072_8_gram27_left := by decide +kernel

private def box23072_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram27_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box23072_8_gram27_right : Option (Grid 12) := box23072_8_gram27_rightRows.map Grid.ofRows
private theorem box23072_8_gram27_right_eq : splitChild? row23072Orientation.signs box23072_8_gram27_run0 0 0 0 5 (196362625661373) true = box23072_8_gram27_right := by decide +kernel

private def box23072_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram27_left.bind (run row23072Orientation.signs 32 0xa541a53154baa587a187a3757164a5b1a8717621a3b0b490649074ba71baa187b7a4a1647153b781a8617461406161b0b4906490b960b4607120a3b873857153705360527032b351b051325021505310))).map Grid.toRows)
private def box23072_8_gram28_run0 : Option (Grid 12) := box23072_8_gram28_run0Rows.map Grid.ofRows
private theorem box23072_8_gram28_run0_eq : (box23072_8_gram27_left.bind (run row23072Orientation.signs 32 0xa541a53154baa587a187a3757164a5b1a8717621a3b0b490649074ba71baa187b7a4a1647153b781a8617461406161b0b4906490b960b4607120a3b873857153705360527032b351b051325021505310)) = box23072_8_gram28_run0 := by decide +kernel

private def box23072_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram28_run0.bind (run row23072Orientation.signs 8 0xa541a53154baa587a187a3757164a5b1))).map Grid.toRows)
private def box23072_8_gram28_run32 : Option (Grid 12) := box23072_8_gram28_run32Rows.map Grid.ofRows
private theorem box23072_8_gram28_run32_eq : (box23072_8_gram28_run0.bind (run row23072Orientation.signs 8 0xa541a53154baa587a187a3757164a5b1)) = box23072_8_gram28_run32 := by decide +kernel

private theorem box23072_8_gram28_run : box23072_8_gram27_left.bind (run row23072Orientation.signs 40 0xa541a53154baa587a187a3757164a5b1a8717621a3b0b490649074ba71baa187b7a4a1647153b781a8617461406161b0b4906490b960b4607120a3b873857153705360527032b351b051325021505310) = box23072_8_gram28_run32 :=
  run_from_eq row23072Orientation.signs 32 8 0xa541a53154baa587a187a3757164a5b1a8717621a3b0b490649074ba71baa187b7a4a1647153b781a8617461406161b0b4906490b960b4607120a3b873857153705360527032b351b051325021505310 box23072_8_gram28_run0_eq (box23072_8_gram28_run32_eq)

def box23072_8_gram28 : Tree 12 := .close 40 0xa541a53154baa587a187a3757164a5b1a8717621a3b0b490649074ba71baa187b7a4a1647153b781a8617461406161b0b4906490b960b4607120a3b873857153705360527032b351b051325021505310
private theorem box23072_8_gram28_checked : box23072_8_gram28.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram28_run (by decide +kernel)

private def box23072_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram27_right.bind (run row23072Orientation.signs 32 0xa0727032a271a23171203210a37571a4a273a15321537032a5b1a0b17461a35174ba71ba73a5a5b3a153a132b781a261a351a231a3b0b490b960b72071203210a3b82153705376a27032a0b1a261b351b251b051325021505310))).map Grid.toRows)
private def box23072_8_gram29_run0 : Option (Grid 12) := box23072_8_gram29_run0Rows.map Grid.ofRows
private theorem box23072_8_gram29_run0_eq : (box23072_8_gram27_right.bind (run row23072Orientation.signs 32 0xa0727032a271a23171203210a37571a4a273a15321537032a5b1a0b17461a35174ba71ba73a5a5b3a153a132b781a261a351a231a3b0b490b960b72071203210a3b82153705376a27032a0b1a261b351b251b051325021505310)) = box23072_8_gram29_run0 := by decide +kernel

private def box23072_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram29_run0.bind (run row23072Orientation.signs 13 0xa0727032a271a23171203210a37571a4a273a15321537032a5b1))).map Grid.toRows)
private def box23072_8_gram29_run32 : Option (Grid 12) := box23072_8_gram29_run32Rows.map Grid.ofRows
private theorem box23072_8_gram29_run32_eq : (box23072_8_gram29_run0.bind (run row23072Orientation.signs 13 0xa0727032a271a23171203210a37571a4a273a15321537032a5b1)) = box23072_8_gram29_run32 := by decide +kernel

private theorem box23072_8_gram29_run : box23072_8_gram27_right.bind (run row23072Orientation.signs 45 0xa0727032a271a23171203210a37571a4a273a15321537032a5b1a0b17461a35174ba71ba73a5a5b3a153a132b781a261a351a231a3b0b490b960b72071203210a3b82153705376a27032a0b1a261b351b251b051325021505310) = box23072_8_gram29_run32 :=
  run_from_eq row23072Orientation.signs 32 13 0xa0727032a271a23171203210a37571a4a273a15321537032a5b1a0b17461a35174ba71ba73a5a5b3a153a132b781a261a351a231a3b0b490b960b72071203210a3b82153705376a27032a0b1a261b351b251b051325021505310 box23072_8_gram29_run0_eq (box23072_8_gram29_run32_eq)

def box23072_8_gram29 : Tree 12 := .close 45 0xa0727032a271a23171203210a37571a4a273a15321537032a5b1a0b17461a35174ba71ba73a5a5b3a153a132b781a261a351a231a3b0b490b960b72071203210a3b82153705376a27032a0b1a261b351b251b051325021505310
private theorem box23072_8_gram29_checked : box23072_8_gram29.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box23072_8_gram29_run (by decide +kernel)

def box23072_8_gram27 : Tree 12 := .split 12 0xa587a164a5b1a86161b5a164651061b561b06510b05161b0 0 5 (196362625661373) box23072_8_gram28 box23072_8_gram29
private theorem box23072_8_gram27_checked : box23072_8_gram27.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram27_run box23072_8_gram27_left_eq box23072_8_gram27_right_eq box23072_8_gram28_checked box23072_8_gram29_checked

def box23072_8_gram23 : Tree 12 := .split 4 0xa16061b565105310 1 11 (103116809605574) box23072_8_gram24 box23072_8_gram27
private theorem box23072_8_gram23_checked : box23072_8_gram23.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram23_run box23072_8_gram23_left_eq box23072_8_gram23_right_eq box23072_8_gram24_checked box23072_8_gram27_checked

def box23072_8_gram21 : Tree 12 := .split 3 0x61b061b5b051 0 5 (185612445021838) box23072_8_gram22 box23072_8_gram23
private theorem box23072_8_gram21_checked : box23072_8_gram21.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram21_run box23072_8_gram21_left_eq box23072_8_gram21_right_eq box23072_8_gram22_checked box23072_8_gram23_checked

def box23072_8_gram11 : Tree 12 := .split 0 0x0 1 11 (91561698861648) box23072_8_gram12 box23072_8_gram21
private theorem box23072_8_gram11_checked : box23072_8_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram11_run box23072_8_gram11_left_eq box23072_8_gram11_right_eq box23072_8_gram12_checked box23072_8_gram21_checked

def box23072_8_gram9 : Tree 12 := .split 0 0x0 0 5 (164112083742768) box23072_8_gram10 box23072_8_gram11
private theorem box23072_8_gram9_checked : box23072_8_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram9_run box23072_8_gram9_left_eq box23072_8_gram9_right_eq box23072_8_gram10_checked box23072_8_gram11_checked

def box23072_8_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (68451477373796) box23072_8_gram2 box23072_8_gram9
theorem box23072_8_gram1_checked : box23072_8_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_8_gram1_run box23072_8_gram1_left_eq box23072_8_gram1_right_eq box23072_8_gram2_checked box23072_8_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
