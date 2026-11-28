module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18972 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18972_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18972Pattern row18972Cuts (203787883138514, 206743370393976)))).map Grid.toRows)
private def box18972_0_start : Option (Grid 12) := box18972_0_startRows.map Grid.ofRows
private theorem box18972_0_start_eq : (some (angleStart row18972Pattern row18972Cuts (203787883138514, 206743370393976))) = box18972_0_start := by decide +kernel

private def box18972_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_0_start.bind (run row18972Orientation.signs 19 0xa397213093a7a397619464936032425170513260213093a7a39772a5437591b4507470545471))).map Grid.toRows)
private def box18972_0_gram0_run0 : Option (Grid 12) := box18972_0_gram0_run0Rows.map Grid.ofRows
private theorem box18972_0_gram0_run0_eq : (box18972_0_start.bind (run row18972Orientation.signs 19 0xa397213093a7a397619464936032425170513260213093a7a39772a5437591b4507470545471)) = box18972_0_gram0_run0 := by decide +kernel

private theorem box18972_0_gram0_run : box18972_0_start.bind (run row18972Orientation.signs 19 0xa397213093a7a397619464936032425170513260213093a7a39772a5437591b4507470545471) = box18972_0_gram0_run0 :=
  box18972_0_gram0_run0_eq

private def box18972_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_0_gram0_run0 0 0 1 10 (112613727506731) false).map Grid.toRows)
private def box18972_0_gram0_left : Option (Grid 12) := box18972_0_gram0_leftRows.map Grid.ofRows
private theorem box18972_0_gram0_left_eq : splitChild? row18972Orientation.signs box18972_0_gram0_run0 0 0 1 10 (112613727506731) false = box18972_0_gram0_left := by decide +kernel

private def box18972_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_0_gram0_run0 0 0 1 10 (112613727506731) true).map Grid.toRows)
private def box18972_0_gram0_right : Option (Grid 12) := box18972_0_gram0_rightRows.map Grid.ofRows
private theorem box18972_0_gram0_right_eq : splitChild? row18972Orientation.signs box18972_0_gram0_run0 0 0 1 10 (112613727506731) true = box18972_0_gram0_right := by decide +kernel

private def box18972_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_0_gram0_left.bind (run row18972Orientation.signs 32 0x72a993a7a3974296619492a39263a16361a293a791a7a397a361321093a7a3976194a263a163725361a2a3612130321093a791a7a3976194a263a16361a2a63293a791a7a397a16361a293a7a397a3612130321093a7a3976194a3612130321093a791a7a397619461a2a1522130321093a791a7a397a361643142312130321093a76194645361a2a15261526532a3212130321091a721a5))).map Grid.toRows)
private def box18972_0_gram1_run0 : Option (Grid 12) := box18972_0_gram1_run0Rows.map Grid.ofRows
private theorem box18972_0_gram1_run0_eq : (box18972_0_gram0_left.bind (run row18972Orientation.signs 32 0x72a993a7a3974296619492a39263a16361a293a791a7a397a361321093a7a3976194a263a163725361a2a3612130321093a791a7a3976194a263a16361a2a63293a791a7a397a16361a293a7a397a3612130321093a7a3976194a3612130321093a791a7a397619461a2a1522130321093a791a7a397a361643142312130321093a76194645361a2a15261526532a3212130321091a721a5)) = box18972_0_gram1_run0 := by decide +kernel

private def box18972_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_0_gram1_run0.bind (run row18972Orientation.signs 32 0x72a993a7a3974296619492a39263a16361a293a791a7a397a361321093a7a3976194a263a163725361a2a3612130321093a791a7a3976194a263a16361a2a63293a791a7a397a16361a293a7a397a3612130321093a7a397))).map Grid.toRows)
private def box18972_0_gram1_run32 : Option (Grid 12) := box18972_0_gram1_run32Rows.map Grid.ofRows
private theorem box18972_0_gram1_run32_eq : (box18972_0_gram1_run0.bind (run row18972Orientation.signs 32 0x72a993a7a3974296619492a39263a16361a293a791a7a397a361321093a7a3976194a263a163725361a2a3612130321093a791a7a3976194a263a16361a2a63293a791a7a397a16361a293a7a397a3612130321093a7a397)) = box18972_0_gram1_run32 := by decide +kernel

private def box18972_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_0_gram1_run32.bind (run row18972Orientation.signs 12 0x72a993a7a3974296619492a39263a16361a293a791a7a397))).map Grid.toRows)
private def box18972_0_gram1_run64 : Option (Grid 12) := box18972_0_gram1_run64Rows.map Grid.ofRows
private theorem box18972_0_gram1_run64_eq : (box18972_0_gram1_run32.bind (run row18972Orientation.signs 12 0x72a993a7a3974296619492a39263a16361a293a791a7a397)) = box18972_0_gram1_run64 := by decide +kernel

private theorem box18972_0_gram1_run : box18972_0_gram0_left.bind (run row18972Orientation.signs 76 0x72a993a7a3974296619492a39263a16361a293a791a7a397a361321093a7a3976194a263a163725361a2a3612130321093a791a7a3976194a263a16361a2a63293a791a7a397a16361a293a7a397a3612130321093a7a3976194a3612130321093a791a7a397619461a2a1522130321093a791a7a397a361643142312130321093a76194645361a2a15261526532a3212130321091a721a5) = box18972_0_gram1_run64 :=
  run_from_eq row18972Orientation.signs 32 44 0x72a993a7a3974296619492a39263a16361a293a791a7a397a361321093a7a3976194a263a163725361a2a3612130321093a791a7a3976194a263a16361a2a63293a791a7a397a16361a293a7a397a3612130321093a7a3976194a3612130321093a791a7a397619461a2a1522130321093a791a7a397a361643142312130321093a76194645361a2a15261526532a3212130321091a721a5 box18972_0_gram1_run0_eq (run_from_eq row18972Orientation.signs 32 12 0x72a993a7a3974296619492a39263a16361a293a791a7a397a361321093a7a3976194a263a163725361a2a3612130321093a791a7a3976194a263a16361a2a63293a791a7a397a16361a293a7a397a3612130321093a7a397 box18972_0_gram1_run32_eq (box18972_0_gram1_run64_eq))

private def box18972_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_0_gram1_run64 0 0 1 10 (76157592182460) false).map Grid.toRows)
private def box18972_0_gram1_left : Option (Grid 12) := box18972_0_gram1_leftRows.map Grid.ofRows
private theorem box18972_0_gram1_left_eq : splitChild? row18972Orientation.signs box18972_0_gram1_run64 0 0 1 10 (76157592182460) false = box18972_0_gram1_left := by decide +kernel

private def box18972_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_0_gram1_run64 0 0 1 10 (76157592182460) true).map Grid.toRows)
private def box18972_0_gram1_right : Option (Grid 12) := box18972_0_gram1_rightRows.map Grid.ofRows
private theorem box18972_0_gram1_right_eq : splitChild? row18972Orientation.signs box18972_0_gram1_run64 0 0 1 10 (76157592182460) true = box18972_0_gram1_right := by decide +kernel

private def box18972_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_0_gram1_left.bind (run row18972Orientation.signs 26 0x742172402130321074a9429621b5b1a521a572b470b4b17492a39263a16361a2b05274b1b7a1b2a14271a361a451a251a4212130))).map Grid.toRows)
private def box18972_0_gram2_run0 : Option (Grid 12) := box18972_0_gram2_run0Rows.map Grid.ofRows
private theorem box18972_0_gram2_run0_eq : (box18972_0_gram1_left.bind (run row18972Orientation.signs 26 0x742172402130321074a9429621b5b1a521a572b470b4b17492a39263a16361a2b05274b1b7a1b2a14271a361a451a251a4212130)) = box18972_0_gram2_run0 := by decide +kernel

private theorem box18972_0_gram2_run : box18972_0_gram1_left.bind (run row18972Orientation.signs 26 0x742172402130321074a9429621b5b1a521a572b470b4b17492a39263a16361a2b05274b1b7a1b2a14271a361a451a251a4212130) = box18972_0_gram2_run0 :=
  box18972_0_gram2_run0_eq

def box18972_0_gram2 : Tree 12 := .close 26 0x742172402130321074a9429621b5b1a521a572b470b4b17492a39263a16361a2b05274b1b7a1b2a14271a361a451a251a4212130
private theorem box18972_0_gram2_checked : box18972_0_gram2.checkToFrom row18972Orientation.signs (fun _ => false) box18972_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box18972_0_gram2_run (by decide +kernel)

private def box18972_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_0_gram1_right.bind (run row18972Orientation.signs 7 0xa162a2612130321021a6619491a7))).map Grid.toRows)
private def box18972_0_gram3_run0 : Option (Grid 12) := box18972_0_gram3_run0Rows.map Grid.ofRows
private theorem box18972_0_gram3_run0_eq : (box18972_0_gram1_right.bind (run row18972Orientation.signs 7 0xa162a2612130321021a6619491a7)) = box18972_0_gram3_run0 := by decide +kernel

private theorem box18972_0_gram3_run : box18972_0_gram1_right.bind (run row18972Orientation.signs 7 0xa162a2612130321021a6619491a7) = box18972_0_gram3_run0 :=
  box18972_0_gram3_run0_eq

def box18972_0_gram3 : Tree 12 := .close 7 0xa162a2612130321021a6619491a7
private theorem box18972_0_gram3_checked : box18972_0_gram3.checkToFrom row18972Orientation.signs (fun _ => false) box18972_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box18972_0_gram3_run (by decide +kernel)

def box18972_0_gram1 : Tree 12 := .split 76 0x72a993a7a3974296619492a39263a16361a293a791a7a397a361321093a7a3976194a263a163725361a2a3612130321093a791a7a3976194a263a16361a2a63293a791a7a397a16361a293a7a397a3612130321093a7a3976194a3612130321093a791a7a397619461a2a1522130321093a791a7a397a361643142312130321093a76194645361a2a15261526532a3212130321091a721a5 1 10 (76157592182460) box18972_0_gram2 box18972_0_gram3
private theorem box18972_0_gram1_checked : box18972_0_gram1.checkToFrom row18972Orientation.signs (fun _ => false) box18972_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box18972_0_gram1_run box18972_0_gram1_left_eq box18972_0_gram1_right_eq box18972_0_gram2_checked box18972_0_gram3_checked

private theorem box18972_0_gram4_run : box18972_0_gram0_right.bind (run row18972Orientation.signs 0 0x0) = box18972_0_gram0_right :=
  run_from_zero row18972Orientation.signs 0 box18972_0_gram0_right

private def box18972_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_0_gram0_right 0 0 3 10 (-84543332043565) false).map Grid.toRows)
private def box18972_0_gram4_left : Option (Grid 12) := box18972_0_gram4_leftRows.map Grid.ofRows
private theorem box18972_0_gram4_left_eq : splitChild? row18972Orientation.signs box18972_0_gram0_right 0 0 3 10 (-84543332043565) false = box18972_0_gram4_left := by decide +kernel

private def box18972_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_0_gram0_right 0 0 3 10 (-84543332043565) true).map Grid.toRows)
private def box18972_0_gram4_right : Option (Grid 12) := box18972_0_gram4_rightRows.map Grid.ofRows
private theorem box18972_0_gram4_right_eq : splitChild? row18972Orientation.signs box18972_0_gram0_right 0 0 3 10 (-84543332043565) true = box18972_0_gram4_right := by decide +kernel

private def box18972_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_0_gram4_left.bind (run row18972Orientation.signs 32 0x312021a932a691a5a16591b4619492a3a693a293926363a2a63295326532913264712130321032a621a6b1a56194a2939263a16361a264a02130321021a691b4619492a391a3a6937693a093a073a16360a270519031502164a02130321093a7a39732a621a6b1a591b4619491a361a3a693a073a16360a2a051905164a093a7a397b1a591b4619495a391a3a693a073a16360a295a1a05193a7a397b1a5619491a3a693a073a16393a7a39791b4619491a393a7b1a5a163))).map Grid.toRows)
private def box18972_0_gram5_run0 : Option (Grid 12) := box18972_0_gram5_run0Rows.map Grid.ofRows
private theorem box18972_0_gram5_run0_eq : (box18972_0_gram4_left.bind (run row18972Orientation.signs 32 0x312021a932a691a5a16591b4619492a3a693a293926363a2a63295326532913264712130321032a621a6b1a56194a2939263a16361a264a02130321021a691b4619492a391a3a6937693a093a073a16360a270519031502164a02130321093a7a39732a621a6b1a591b4619491a361a3a693a073a16360a2a051905164a093a7a397b1a591b4619495a391a3a693a073a16360a295a1a05193a7a397b1a5619491a3a693a073a16393a7a39791b4619491a393a7b1a5a163)) = box18972_0_gram5_run0 := by decide +kernel

private def box18972_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_0_gram5_run0.bind (run row18972Orientation.signs 32 0x312021a932a691a5a16591b4619492a3a693a293926363a2a63295326532913264712130321032a621a6b1a56194a2939263a16361a264a02130321021a691b4619492a391a3a6937693a093a073a16360a270519031502164a02130321093a7a39732a621a6b1a591b4619491a361a3a693a073a16360a2))).map Grid.toRows)
private def box18972_0_gram5_run32 : Option (Grid 12) := box18972_0_gram5_run32Rows.map Grid.ofRows
private theorem box18972_0_gram5_run32_eq : (box18972_0_gram5_run0.bind (run row18972Orientation.signs 32 0x312021a932a691a5a16591b4619492a3a693a293926363a2a63295326532913264712130321032a621a6b1a56194a2939263a16361a264a02130321021a691b4619492a391a3a6937693a093a073a16360a270519031502164a02130321093a7a39732a621a6b1a591b4619491a361a3a693a073a16360a2)) = box18972_0_gram5_run32 := by decide +kernel

private def box18972_0_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_0_gram5_run32.bind (run row18972Orientation.signs 28 0x312021a932a691a5a16591b4619492a3a693a293926363a2a63295326532913264712130321032a621a6b1a56194a2939263a16361a264a0))).map Grid.toRows)
private def box18972_0_gram5_run64 : Option (Grid 12) := box18972_0_gram5_run64Rows.map Grid.ofRows
private theorem box18972_0_gram5_run64_eq : (box18972_0_gram5_run32.bind (run row18972Orientation.signs 28 0x312021a932a691a5a16591b4619492a3a693a293926363a2a63295326532913264712130321032a621a6b1a56194a2939263a16361a264a0)) = box18972_0_gram5_run64 := by decide +kernel

private theorem box18972_0_gram5_run : box18972_0_gram4_left.bind (run row18972Orientation.signs 92 0x312021a932a691a5a16591b4619492a3a693a293926363a2a63295326532913264712130321032a621a6b1a56194a2939263a16361a264a02130321021a691b4619492a391a3a6937693a093a073a16360a270519031502164a02130321093a7a39732a621a6b1a591b4619491a361a3a693a073a16360a2a051905164a093a7a397b1a591b4619495a391a3a693a073a16360a295a1a05193a7a397b1a5619491a3a693a073a16393a7a39791b4619491a393a7b1a5a163) = box18972_0_gram5_run64 :=
  run_from_eq row18972Orientation.signs 32 60 0x312021a932a691a5a16591b4619492a3a693a293926363a2a63295326532913264712130321032a621a6b1a56194a2939263a16361a264a02130321021a691b4619492a391a3a6937693a093a073a16360a270519031502164a02130321093a7a39732a621a6b1a591b4619491a361a3a693a073a16360a2a051905164a093a7a397b1a591b4619495a391a3a693a073a16360a295a1a05193a7a397b1a5619491a3a693a073a16393a7a39791b4619491a393a7b1a5a163 box18972_0_gram5_run0_eq (run_from_eq row18972Orientation.signs 32 28 0x312021a932a691a5a16591b4619492a3a693a293926363a2a63295326532913264712130321032a621a6b1a56194a2939263a16361a264a02130321021a691b4619492a391a3a6937693a093a073a16360a270519031502164a02130321093a7a39732a621a6b1a591b4619491a361a3a693a073a16360a2 box18972_0_gram5_run32_eq (box18972_0_gram5_run64_eq))

def box18972_0_gram5 : Tree 12 := .close 92 0x312021a932a691a5a16591b4619492a3a693a293926363a2a63295326532913264712130321032a621a6b1a56194a2939263a16361a264a02130321021a691b4619492a391a3a6937693a093a073a16360a270519031502164a02130321093a7a39732a621a6b1a591b4619491a361a3a693a073a16360a2a051905164a093a7a397b1a591b4619495a391a3a693a073a16360a295a1a05193a7a397b1a5619491a3a693a073a16393a7a39791b4619491a393a7b1a5a163
private theorem box18972_0_gram5_checked : box18972_0_gram5.checkToFrom row18972Orientation.signs (fun _ => false) box18972_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box18972_0_gram5_run (by decide +kernel)

private def box18972_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_0_gram4_right.bind (run row18972Orientation.signs 32 0xb4214296b2a56475b26592a37693a263926363a26532423153212130321093a732a6b6a5a3652153a63265325321213032102153325153212130321021533251213032a665a3))).map Grid.toRows)
private def box18972_0_gram6_run0 : Option (Grid 12) := box18972_0_gram6_run0Rows.map Grid.ofRows
private theorem box18972_0_gram6_run0_eq : (box18972_0_gram4_right.bind (run row18972Orientation.signs 32 0xb4214296b2a56475b26592a37693a263926363a26532423153212130321093a732a6b6a5a3652153a63265325321213032102153325153212130321021533251213032a665a3)) = box18972_0_gram6_run0 := by decide +kernel

private def box18972_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_0_gram6_run0.bind (run row18972Orientation.signs 3 0xb4214296b2a5))).map Grid.toRows)
private def box18972_0_gram6_run32 : Option (Grid 12) := box18972_0_gram6_run32Rows.map Grid.ofRows
private theorem box18972_0_gram6_run32_eq : (box18972_0_gram6_run0.bind (run row18972Orientation.signs 3 0xb4214296b2a5)) = box18972_0_gram6_run32 := by decide +kernel

private theorem box18972_0_gram6_run : box18972_0_gram4_right.bind (run row18972Orientation.signs 35 0xb4214296b2a56475b26592a37693a263926363a26532423153212130321093a732a6b6a5a3652153a63265325321213032102153325153212130321021533251213032a665a3) = box18972_0_gram6_run32 :=
  run_from_eq row18972Orientation.signs 32 3 0xb4214296b2a56475b26592a37693a263926363a26532423153212130321093a732a6b6a5a3652153a63265325321213032102153325153212130321021533251213032a665a3 box18972_0_gram6_run0_eq (box18972_0_gram6_run32_eq)

def box18972_0_gram6 : Tree 12 := .close 35 0xb4214296b2a56475b26592a37693a263926363a26532423153212130321093a732a6b6a5a3652153a63265325321213032102153325153212130321021533251213032a665a3
private theorem box18972_0_gram6_checked : box18972_0_gram6.checkToFrom row18972Orientation.signs (fun _ => false) box18972_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box18972_0_gram6_run (by decide +kernel)

def box18972_0_gram4 : Tree 12 := .split 0 0x0 3 10 (-84543332043565) box18972_0_gram5 box18972_0_gram6
private theorem box18972_0_gram4_checked : box18972_0_gram4.checkToFrom row18972Orientation.signs (fun _ => false) box18972_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box18972_0_gram4_run box18972_0_gram4_left_eq box18972_0_gram4_right_eq box18972_0_gram5_checked box18972_0_gram6_checked

def box18972_0_gram0 : Tree 12 := .split 19 0xa397213093a7a397619464936032425170513260213093a7a39772a5437591b4507470545471 1 10 (112613727506731) box18972_0_gram1 box18972_0_gram4
private theorem box18972_0_gram0_checked : box18972_0_gram0.checkToFrom row18972Orientation.signs (fun _ => false) box18972_0_start = true :=
  Tree.checkToFrom_split_eq box18972_0_gram0_run box18972_0_gram0_left_eq box18972_0_gram0_right_eq box18972_0_gram1_checked box18972_0_gram4_checked

def box18972_0 : CoherenceTree 12 := .box box18972_0_gram0

theorem box18972_0_checked : box18972_0.withAngles row18972Pattern row18972Orientation.signs row18972Cuts
    (fun _ _ => false) (203787883138514, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18972Pattern) (s := row18972Orientation.signs) (cuts := row18972Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 206743370393976)) (t := box18972_0_gram0)
    box18972_0_start_eq box18972_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
