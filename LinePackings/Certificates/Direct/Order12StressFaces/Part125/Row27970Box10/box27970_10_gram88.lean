module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.Bounds

/-! # Gram checks for row 27970 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram72_right.bind (run row27970Orientation.signs 1 0x43b8))).map Grid.toRows)
private def box27970_10_gram88_run0 : Option (Grid 12) := box27970_10_gram88_run0Rows.map Grid.ofRows
private theorem box27970_10_gram88_run0_eq : (box27970_10_gram72_right.bind (run row27970Orientation.signs 1 0x43b8)) = box27970_10_gram88_run0 := by decide +kernel

private theorem box27970_10_gram88_run : box27970_10_gram72_right.bind (run row27970Orientation.signs 1 0x43b8) = box27970_10_gram88_run0 :=
  box27970_10_gram88_run0_eq

private def box27970_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram88_run0 0 0 1 11 (91244018958479) false).map Grid.toRows)
private def box27970_10_gram88_left : Option (Grid 12) := box27970_10_gram88_leftRows.map Grid.ofRows
private theorem box27970_10_gram88_left_eq : splitChild? row27970Orientation.signs box27970_10_gram88_run0 0 0 1 11 (91244018958479) false = box27970_10_gram88_left := by decide +kernel

private def box27970_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram88_run0 0 0 1 11 (91244018958479) true).map Grid.toRows)
private def box27970_10_gram88_right : Option (Grid 12) := box27970_10_gram88_rightRows.map Grid.ofRows
private theorem box27970_10_gram88_right_eq : splitChild? row27970Orientation.signs box27970_10_gram88_run0 0 0 1 11 (91244018958479) true = box27970_10_gram88_right := by decide +kernel

private def box27970_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram88_left.bind (run row27970Orientation.signs 13 0x321075b471b4b274b78121b071b4b274b031b04343b1b781b451))).map Grid.toRows)
private def box27970_10_gram89_run0 : Option (Grid 12) := box27970_10_gram89_run0Rows.map Grid.ofRows
private theorem box27970_10_gram89_run0_eq : (box27970_10_gram88_left.bind (run row27970Orientation.signs 13 0x321075b471b4b274b78121b071b4b274b031b04343b1b781b451)) = box27970_10_gram89_run0 := by decide +kernel

private theorem box27970_10_gram89_run : box27970_10_gram88_left.bind (run row27970Orientation.signs 13 0x321075b471b4b274b78121b071b4b274b031b04343b1b781b451) = box27970_10_gram89_run0 :=
  box27970_10_gram89_run0_eq

private def box27970_10_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram89_run0 0 0 3 11 (-81732581130039) false).map Grid.toRows)
private def box27970_10_gram89_left : Option (Grid 12) := box27970_10_gram89_leftRows.map Grid.ofRows
private theorem box27970_10_gram89_left_eq : splitChild? row27970Orientation.signs box27970_10_gram89_run0 0 0 3 11 (-81732581130039) false = box27970_10_gram89_left := by decide +kernel

private def box27970_10_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram89_run0 0 0 3 11 (-81732581130039) true).map Grid.toRows)
private def box27970_10_gram89_right : Option (Grid 12) := box27970_10_gram89_rightRows.map Grid.ofRows
private theorem box27970_10_gram89_right_eq : splitChild? row27970Orientation.signs box27970_10_gram89_run0 0 0 3 11 (-81732581130039) true = box27970_10_gram89_right := by decide +kernel

private def box27970_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram89_left.bind (run row27970Orientation.signs 32 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b0321097b8b2a692a552749283a253ba6282b152b142b1b2818271b72121b03210b2a671b45274a253ba6252b142b1b2818271b72121b032105274a25382b152b142b132b1b281827121b03210b2a65274a25382b152b142b1b281827121b0321092b6b2a682a6a25352b152b021b03210b2a6a25352b152b021b03210b2a6a25352b1b78152b021b03210b2a68193a25321b03210a8b9b2a6527491b3ba93a253ba4375b152b1b781527142b021b091b8a39598b395b381b353b143b150b140b1b031))).map Grid.toRows)
private def box27970_10_gram90_run0 : Option (Grid 12) := box27970_10_gram90_run0Rows.map Grid.ofRows
private theorem box27970_10_gram90_run0_eq : (box27970_10_gram89_left.bind (run row27970Orientation.signs 32 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b0321097b8b2a692a552749283a253ba6282b152b142b1b2818271b72121b03210b2a671b45274a253ba6252b142b1b2818271b72121b032105274a25382b152b142b132b1b281827121b03210b2a65274a25382b152b142b1b281827121b0321092b6b2a682a6a25352b152b021b03210b2a6a25352b152b021b03210b2a6a25352b1b78152b021b03210b2a68193a25321b03210a8b9b2a6527491b3ba93a253ba4375b152b1b781527142b021b091b8a39598b395b381b353b143b150b140b1b031)) = box27970_10_gram90_run0 := by decide +kernel

private def box27970_10_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram90_run0.bind (run row27970Orientation.signs 32 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b0321097b8b2a692a552749283a253ba6282b152b142b1b2818271b72121b03210b2a671b45274a253ba6252b142b1b2818271b72121b032105274a25382b152b142b132b1b281827121b03210b2a65274a25382b152b142b1b281827121b0321092b6b2a682a6a25352b152b021b03210b2a6a25352b152b021b03210b2a6a25352b1))).map Grid.toRows)
private def box27970_10_gram90_run32 : Option (Grid 12) := box27970_10_gram90_run32Rows.map Grid.ofRows
private theorem box27970_10_gram90_run32_eq : (box27970_10_gram90_run0.bind (run row27970Orientation.signs 32 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b0321097b8b2a692a552749283a253ba6282b152b142b1b2818271b72121b03210b2a671b45274a253ba6252b142b1b2818271b72121b032105274a25382b152b142b132b1b281827121b03210b2a65274a25382b152b142b1b281827121b0321092b6b2a682a6a25352b152b021b03210b2a6a25352b152b021b03210b2a6a25352b1)) = box27970_10_gram90_run32 := by decide +kernel

private def box27970_10_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram90_run32.bind (run row27970Orientation.signs 32 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b0321097b8b2a692a552749283a253ba6282b152b142b1b2818271b72121b03210b2a671b45274a253ba6252b142b1b2818271b72121b032105274a25382b152b142b1))).map Grid.toRows)
private def box27970_10_gram90_run64 : Option (Grid 12) := box27970_10_gram90_run64Rows.map Grid.ofRows
private theorem box27970_10_gram90_run64_eq : (box27970_10_gram90_run32.bind (run row27970Orientation.signs 32 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b0321097b8b2a692a552749283a253ba6282b152b142b1b2818271b72121b03210b2a671b45274a253ba6252b142b1b2818271b72121b032105274a25382b152b142b1)) = box27970_10_gram90_run64 := by decide +kernel

private def box27970_10_gram90_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram90_run64.bind (run row27970Orientation.signs 32 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b03210))).map Grid.toRows)
private def box27970_10_gram90_run96 : Option (Grid 12) := box27970_10_gram90_run96Rows.map Grid.ofRows
private theorem box27970_10_gram90_run96_eq : (box27970_10_gram90_run64.bind (run row27970Orientation.signs 32 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b03210)) = box27970_10_gram90_run96 := by decide +kernel

private def box27970_10_gram90_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram90_run96.bind (run row27970Orientation.signs 4 0xa8b932b95297a2b6))).map Grid.toRows)
private def box27970_10_gram90_run128 : Option (Grid 12) := box27970_10_gram90_run128Rows.map Grid.ofRows
private theorem box27970_10_gram90_run128_eq : (box27970_10_gram90_run96.bind (run row27970Orientation.signs 4 0xa8b932b95297a2b6)) = box27970_10_gram90_run128 := by decide +kernel

private theorem box27970_10_gram90_run : box27970_10_gram89_left.bind (run row27970Orientation.signs 132 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b0321097b8b2a692a552749283a253ba6282b152b142b1b2818271b72121b03210b2a671b45274a253ba6252b142b1b2818271b72121b032105274a25382b152b142b132b1b281827121b03210b2a65274a25382b152b142b1b281827121b0321092b6b2a682a6a25352b152b021b03210b2a6a25352b152b021b03210b2a6a25352b1b78152b021b03210b2a68193a25321b03210a8b9b2a6527491b3ba93a253ba4375b152b1b781527142b021b091b8a39598b395b381b353b143b150b140b1b031) = box27970_10_gram90_run128 :=
  run_from_eq row27970Orientation.signs 32 100 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b0321097b8b2a692a552749283a253ba6282b152b142b1b2818271b72121b03210b2a671b45274a253ba6252b142b1b2818271b72121b032105274a25382b152b142b132b1b281827121b03210b2a65274a25382b152b142b1b281827121b0321092b6b2a682a6a25352b152b021b03210b2a6a25352b152b021b03210b2a6a25352b1b78152b021b03210b2a68193a25321b03210a8b9b2a6527491b3ba93a253ba4375b152b1b781527142b021b091b8a39598b395b381b353b143b150b140b1b031 box27970_10_gram90_run0_eq (run_from_eq row27970Orientation.signs 32 68 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b0321097b8b2a692a552749283a253ba6282b152b142b1b2818271b72121b03210b2a671b45274a253ba6252b142b1b2818271b72121b032105274a25382b152b142b132b1b281827121b03210b2a65274a25382b152b142b1b281827121b0321092b6b2a682a6a25352b152b021b03210b2a6a25352b152b021b03210b2a6a25352b1 box27970_10_gram90_run32_eq (run_from_eq row27970Orientation.signs 32 36 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b0321097b8b2a692a552749283a253ba6282b152b142b1b2818271b72121b03210b2a671b45274a253ba6252b142b1b2818271b72121b032105274a25382b152b142b1 box27970_10_gram90_run64_eq (run_from_eq row27970Orientation.signs 32 4 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b03210 box27970_10_gram90_run96_eq (box27970_10_gram90_run128_eq))))

private def box27970_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram90_run128 0 0 1 11 (80104302276107) false).map Grid.toRows)
private def box27970_10_gram90_left : Option (Grid 12) := box27970_10_gram90_leftRows.map Grid.ofRows
private theorem box27970_10_gram90_left_eq : splitChild? row27970Orientation.signs box27970_10_gram90_run128 0 0 1 11 (80104302276107) false = box27970_10_gram90_left := by decide +kernel

private def box27970_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram90_run128 0 0 1 11 (80104302276107) true).map Grid.toRows)
private def box27970_10_gram90_right : Option (Grid 12) := box27970_10_gram90_rightRows.map Grid.ofRows
private theorem box27970_10_gram90_right_eq : splitChild? row27970Orientation.signs box27970_10_gram90_run128 0 0 1 11 (80104302276107) true = box27970_10_gram90_right := by decide +kernel

private def box27970_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram90_left.bind (run row27970Orientation.signs 12 0xb0a4a043a0b2ba62a062a35240b1b2818271b451b0312130))).map Grid.toRows)
private def box27970_10_gram91_run0 : Option (Grid 12) := box27970_10_gram91_run0Rows.map Grid.ofRows
private theorem box27970_10_gram91_run0_eq : (box27970_10_gram90_left.bind (run row27970Orientation.signs 12 0xb0a4a043a0b2ba62a062a35240b1b2818271b451b0312130)) = box27970_10_gram91_run0 := by decide +kernel

private theorem box27970_10_gram91_run : box27970_10_gram90_left.bind (run row27970Orientation.signs 12 0xb0a4a043a0b2ba62a062a35240b1b2818271b451b0312130) = box27970_10_gram91_run0 :=
  box27970_10_gram91_run0_eq

def box27970_10_gram91 : Tree 12 := .close 12 0xb0a4a043a0b2ba62a062a35240b1b2818271b451b0312130
private theorem box27970_10_gram91_checked : box27970_10_gram91.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram90_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram91_run (by decide +kernel)

private def box27970_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram90_right.bind (run row27970Orientation.signs 19 0xa2b6a286a295527495b39283ba43a85285b153b143b182b152b142b1b2818271b45121303210))).map Grid.toRows)
private def box27970_10_gram92_run0 : Option (Grid 12) := box27970_10_gram92_run0Rows.map Grid.ofRows
private theorem box27970_10_gram92_run0_eq : (box27970_10_gram90_right.bind (run row27970Orientation.signs 19 0xa2b6a286a295527495b39283ba43a85285b153b143b182b152b142b1b2818271b45121303210)) = box27970_10_gram92_run0 := by decide +kernel

private theorem box27970_10_gram92_run : box27970_10_gram90_right.bind (run row27970Orientation.signs 19 0xa2b6a286a295527495b39283ba43a85285b153b143b182b152b142b1b2818271b45121303210) = box27970_10_gram92_run0 :=
  box27970_10_gram92_run0_eq

def box27970_10_gram92 : Tree 12 := .close 19 0xa2b6a286a295527495b39283ba43a85285b153b143b182b152b142b1b2818271b45121303210
private theorem box27970_10_gram92_checked : box27970_10_gram92.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram90_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram92_run (by decide +kernel)

def box27970_10_gram90 : Tree 12 := .split 132 0xa8b932b95297a2b6b2a692a59283a253ba6282b152b1b2818271972121b0321032b997b85297a2b6b2a692a552749283a253ba6282b152b142b132b1b2818271b721972121b0321097b8b2a692a552749283a253ba6282b152b142b1b2818271b72121b03210b2a671b45274a253ba6252b142b1b2818271b72121b032105274a25382b152b142b132b1b281827121b03210b2a65274a25382b152b142b1b281827121b0321092b6b2a682a6a25352b152b021b03210b2a6a25352b152b021b03210b2a6a25352b1b78152b021b03210b2a68193a25321b03210a8b9b2a6527491b3ba93a253ba4375b152b1b781527142b021b091b8a39598b395b381b353b143b150b140b1b031 1 11 (80104302276107) box27970_10_gram91 box27970_10_gram92
private theorem box27970_10_gram90_checked : box27970_10_gram90.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram89_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram90_run box27970_10_gram90_left_eq box27970_10_gram90_right_eq box27970_10_gram91_checked box27970_10_gram92_checked

private def box27970_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram89_right.bind (run row27970Orientation.signs 32 0xb2512130321052a9a2b692b6b2a69283a253ba43ba6252b132b1b281827121303210a3b9b2a682a6a253ba4352b132b152b0a3b9b2a68193a253ba4352b021b03210a8b9a3b9b2a691b3a253ba4352b021b0521091b8a39598b395b381b3504353b143b150b1b031))).map Grid.toRows)
private def box27970_10_gram93_run0 : Option (Grid 12) := box27970_10_gram93_run0Rows.map Grid.ofRows
private theorem box27970_10_gram93_run0_eq : (box27970_10_gram89_right.bind (run row27970Orientation.signs 32 0xb2512130321052a9a2b692b6b2a69283a253ba43ba6252b132b1b281827121303210a3b9b2a682a6a253ba4352b132b152b0a3b9b2a68193a253ba4352b021b03210a8b9a3b9b2a691b3a253ba4352b021b0521091b8a39598b395b381b3504353b143b150b1b031)) = box27970_10_gram93_run0 := by decide +kernel

private def box27970_10_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram93_run0.bind (run row27970Orientation.signs 20 0xb2512130321052a9a2b692b6b2a69283a253ba43ba6252b132b1b281827121303210a3b9b2a682a6))).map Grid.toRows)
private def box27970_10_gram93_run32 : Option (Grid 12) := box27970_10_gram93_run32Rows.map Grid.ofRows
private theorem box27970_10_gram93_run32_eq : (box27970_10_gram93_run0.bind (run row27970Orientation.signs 20 0xb2512130321052a9a2b692b6b2a69283a253ba43ba6252b132b1b281827121303210a3b9b2a682a6)) = box27970_10_gram93_run32 := by decide +kernel

private theorem box27970_10_gram93_run : box27970_10_gram89_right.bind (run row27970Orientation.signs 52 0xb2512130321052a9a2b692b6b2a69283a253ba43ba6252b132b1b281827121303210a3b9b2a682a6a253ba4352b132b152b0a3b9b2a68193a253ba4352b021b03210a8b9a3b9b2a691b3a253ba4352b021b0521091b8a39598b395b381b3504353b143b150b1b031) = box27970_10_gram93_run32 :=
  run_from_eq row27970Orientation.signs 32 20 0xb2512130321052a9a2b692b6b2a69283a253ba43ba6252b132b1b281827121303210a3b9b2a682a6a253ba4352b132b152b0a3b9b2a68193a253ba4352b021b03210a8b9a3b9b2a691b3a253ba4352b021b0521091b8a39598b395b381b3504353b143b150b1b031 box27970_10_gram93_run0_eq (box27970_10_gram93_run32_eq)

def box27970_10_gram93 : Tree 12 := .close 52 0xb2512130321052a9a2b692b6b2a69283a253ba43ba6252b132b1b281827121303210a3b9b2a682a6a253ba4352b132b152b0a3b9b2a68193a253ba4352b021b03210a8b9a3b9b2a691b3a253ba4352b021b0521091b8a39598b395b381b3504353b143b150b1b031
private theorem box27970_10_gram93_checked : box27970_10_gram93.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram89_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram93_run (by decide +kernel)

def box27970_10_gram89 : Tree 12 := .split 13 0x321075b471b4b274b78121b071b4b274b031b04343b1b781b451 3 11 (-81732581130039) box27970_10_gram90 box27970_10_gram93
private theorem box27970_10_gram89_checked : box27970_10_gram89.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram88_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram89_run box27970_10_gram89_left_eq box27970_10_gram89_right_eq box27970_10_gram90_checked box27970_10_gram93_checked

private def box27970_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram88_right.bind (run row27970Orientation.signs 5 0xb04343b143b875b4b451))).map Grid.toRows)
private def box27970_10_gram94_run0 : Option (Grid 12) := box27970_10_gram94_run0Rows.map Grid.ofRows
private theorem box27970_10_gram94_run0_eq : (box27970_10_gram88_right.bind (run row27970Orientation.signs 5 0xb04343b143b875b4b451)) = box27970_10_gram94_run0 := by decide +kernel

private theorem box27970_10_gram94_run : box27970_10_gram88_right.bind (run row27970Orientation.signs 5 0xb04343b143b875b4b451) = box27970_10_gram94_run0 :=
  box27970_10_gram94_run0_eq

private def box27970_10_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram94_run0 0 0 3 11 (-81732581130039) false).map Grid.toRows)
private def box27970_10_gram94_left : Option (Grid 12) := box27970_10_gram94_leftRows.map Grid.ofRows
private theorem box27970_10_gram94_left_eq : splitChild? row27970Orientation.signs box27970_10_gram94_run0 0 0 3 11 (-81732581130039) false = box27970_10_gram94_left := by decide +kernel

private def box27970_10_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram94_run0 0 0 3 11 (-81732581130039) true).map Grid.toRows)
private def box27970_10_gram94_right : Option (Grid 12) := box27970_10_gram94_rightRows.map Grid.ofRows
private theorem box27970_10_gram94_right_eq : splitChild? row27970Orientation.signs box27970_10_gram94_run0 0 0 3 11 (-81732581130039) true = box27970_10_gram94_right := by decide +kernel

private def box27970_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram94_left.bind (run row27970Orientation.signs 7 0xb781a39571b498b391b3b7815341))).map Grid.toRows)
private def box27970_10_gram95_run0 : Option (Grid 12) := box27970_10_gram95_run0Rows.map Grid.ofRows
private theorem box27970_10_gram95_run0_eq : (box27970_10_gram94_left.bind (run row27970Orientation.signs 7 0xb781a39571b498b391b3b7815341)) = box27970_10_gram95_run0 := by decide +kernel

private theorem box27970_10_gram95_run : box27970_10_gram94_left.bind (run row27970Orientation.signs 7 0xb781a39571b498b391b3b7815341) = box27970_10_gram95_run0 :=
  box27970_10_gram95_run0_eq

private def box27970_10_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram95_run0 0 0 1 11 (102282453845284) false).map Grid.toRows)
private def box27970_10_gram95_left : Option (Grid 12) := box27970_10_gram95_leftRows.map Grid.ofRows
private theorem box27970_10_gram95_left_eq : splitChild? row27970Orientation.signs box27970_10_gram95_run0 0 0 1 11 (102282453845284) false = box27970_10_gram95_left := by decide +kernel

private def box27970_10_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram95_run0 0 0 1 11 (102282453845284) true).map Grid.toRows)
private def box27970_10_gram95_right : Option (Grid 12) := box27970_10_gram95_rightRows.map Grid.ofRows
private theorem box27970_10_gram95_right_eq : splitChild? row27970Orientation.signs box27970_10_gram95_run0 0 0 1 11 (102282453845284) true = box27970_10_gram95_right := by decide +kernel

private def box27970_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram95_left.bind (run row27970Orientation.signs 32 0x42a942b7a2b692b6b2a6a253ba6252b142b1a281b2719271827121b094a0ba403210a8b997b85297b2a692a6a184ba53a253a0539053a06252b1b781a2819281827121b03210a8b997b85287b2a6a39596b492b471b4a18495b385b3ba53a253605382b152b1b78182715271b7417541534121b03270a8b963b994b873b8a39596b485b465b463b471b470b4b274705495b394b381b3ba53a14375b184b153b143b150b140b1b451b741b031))).map Grid.toRows)
private def box27970_10_gram96_run0 : Option (Grid 12) := box27970_10_gram96_run0Rows.map Grid.ofRows
private theorem box27970_10_gram96_run0_eq : (box27970_10_gram95_left.bind (run row27970Orientation.signs 32 0x42a942b7a2b692b6b2a6a253ba6252b142b1a281b2719271827121b094a0ba403210a8b997b85297b2a692a6a184ba53a253a0539053a06252b1b781a2819281827121b03210a8b997b85287b2a6a39596b492b471b4a18495b385b3ba53a253605382b152b1b78182715271b7417541534121b03270a8b963b994b873b8a39596b485b465b463b471b470b4b274705495b394b381b3ba53a14375b184b153b143b150b140b1b451b741b031)) = box27970_10_gram96_run0 := by decide +kernel

private def box27970_10_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram96_run0.bind (run row27970Orientation.signs 32 0x42a942b7a2b692b6b2a6a253ba6252b142b1a281b2719271827121b094a0ba403210a8b997b85297b2a692a6a184ba53a253a0539053a06252b1b781a2819281827121b03210a8b997b85287b2a6a39596b492b471b4a18495b385b3ba53a253605382b152b1b78182715271))).map Grid.toRows)
private def box27970_10_gram96_run32 : Option (Grid 12) := box27970_10_gram96_run32Rows.map Grid.ofRows
private theorem box27970_10_gram96_run32_eq : (box27970_10_gram96_run0.bind (run row27970Orientation.signs 32 0x42a942b7a2b692b6b2a6a253ba6252b142b1a281b2719271827121b094a0ba403210a8b997b85297b2a692a6a184ba53a253a0539053a06252b1b781a2819281827121b03210a8b997b85287b2a6a39596b492b471b4a18495b385b3ba53a253605382b152b1b78182715271)) = box27970_10_gram96_run32 := by decide +kernel

private def box27970_10_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram96_run32.bind (run row27970Orientation.signs 22 0x42a942b7a2b692b6b2a6a253ba6252b142b1a281b2719271827121b094a0ba403210a8b997b85297b2a692a6))).map Grid.toRows)
private def box27970_10_gram96_run64 : Option (Grid 12) := box27970_10_gram96_run64Rows.map Grid.ofRows
private theorem box27970_10_gram96_run64_eq : (box27970_10_gram96_run32.bind (run row27970Orientation.signs 22 0x42a942b7a2b692b6b2a6a253ba6252b142b1a281b2719271827121b094a0ba403210a8b997b85297b2a692a6)) = box27970_10_gram96_run64 := by decide +kernel

private theorem box27970_10_gram96_run : box27970_10_gram95_left.bind (run row27970Orientation.signs 86 0x42a942b7a2b692b6b2a6a253ba6252b142b1a281b2719271827121b094a0ba403210a8b997b85297b2a692a6a184ba53a253a0539053a06252b1b781a2819281827121b03210a8b997b85287b2a6a39596b492b471b4a18495b385b3ba53a253605382b152b1b78182715271b7417541534121b03270a8b963b994b873b8a39596b485b465b463b471b470b4b274705495b394b381b3ba53a14375b184b153b143b150b140b1b451b741b031) = box27970_10_gram96_run64 :=
  run_from_eq row27970Orientation.signs 32 54 0x42a942b7a2b692b6b2a6a253ba6252b142b1a281b2719271827121b094a0ba403210a8b997b85297b2a692a6a184ba53a253a0539053a06252b1b781a2819281827121b03210a8b997b85287b2a6a39596b492b471b4a18495b385b3ba53a253605382b152b1b78182715271b7417541534121b03270a8b963b994b873b8a39596b485b465b463b471b470b4b274705495b394b381b3ba53a14375b184b153b143b150b140b1b451b741b031 box27970_10_gram96_run0_eq (run_from_eq row27970Orientation.signs 32 22 0x42a942b7a2b692b6b2a6a253ba6252b142b1a281b2719271827121b094a0ba403210a8b997b85297b2a692a6a184ba53a253a0539053a06252b1b781a2819281827121b03210a8b997b85287b2a6a39596b492b471b4a18495b385b3ba53a253605382b152b1b78182715271 box27970_10_gram96_run32_eq (box27970_10_gram96_run64_eq))

def box27970_10_gram96 : Tree 12 := .close 86 0x42a942b7a2b692b6b2a6a253ba6252b142b1a281b2719271827121b094a0ba403210a8b997b85297b2a692a6a184ba53a253a0539053a06252b1b781a2819281827121b03210a8b997b85287b2a6a39596b492b471b4a18495b385b3ba53a253605382b152b1b78182715271b7417541534121b03270a8b963b994b873b8a39596b485b465b463b471b470b4b274705495b394b381b3ba53a14375b184b153b143b150b140b1b451b741b031
private theorem box27970_10_gram96_checked : box27970_10_gram96.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram95_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram96_run (by decide +kernel)

private def box27970_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram95_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_10_gram97_run0 : Option (Grid 12) := box27970_10_gram97_run0Rows.map Grid.ofRows
private theorem box27970_10_gram97_run0_eq : (box27970_10_gram95_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_10_gram97_run0 := by decide +kernel

private theorem box27970_10_gram97_run : box27970_10_gram95_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_10_gram97_run0 :=
  box27970_10_gram97_run0_eq

def box27970_10_gram97 : Tree 12 := .close 1 0x41b5
private theorem box27970_10_gram97_checked : box27970_10_gram97.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram95_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram97_run (by decide +kernel)

def box27970_10_gram95 : Tree 12 := .split 7 0xb781a39571b498b391b3b7815341 1 11 (102282453845284) box27970_10_gram96 box27970_10_gram97
private theorem box27970_10_gram95_checked : box27970_10_gram95.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram94_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram95_run box27970_10_gram95_left_eq box27970_10_gram95_right_eq box27970_10_gram96_checked box27970_10_gram97_checked

private def box27970_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram94_right.bind (run row27970Orientation.signs 26 0xb2745274b7817541b03142b03210a39571b421b0b274b15495b340b1b781b4515341b03197b843b861b871b4b15498b391b3b781))).map Grid.toRows)
private def box27970_10_gram98_run0 : Option (Grid 12) := box27970_10_gram98_run0Rows.map Grid.ofRows
private theorem box27970_10_gram98_run0_eq : (box27970_10_gram94_right.bind (run row27970Orientation.signs 26 0xb2745274b7817541b03142b03210a39571b421b0b274b15495b340b1b781b4515341b03197b843b861b871b4b15498b391b3b781)) = box27970_10_gram98_run0 := by decide +kernel

private theorem box27970_10_gram98_run : box27970_10_gram94_right.bind (run row27970Orientation.signs 26 0xb2745274b7817541b03142b03210a39571b421b0b274b15495b340b1b781b4515341b03197b843b861b871b4b15498b391b3b781) = box27970_10_gram98_run0 :=
  box27970_10_gram98_run0_eq

private def box27970_10_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram98_run0 0 0 1 11 (102282453845284) false).map Grid.toRows)
private def box27970_10_gram98_left : Option (Grid 12) := box27970_10_gram98_leftRows.map Grid.ofRows
private theorem box27970_10_gram98_left_eq : splitChild? row27970Orientation.signs box27970_10_gram98_run0 0 0 1 11 (102282453845284) false = box27970_10_gram98_left := by decide +kernel

private def box27970_10_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram98_run0 0 0 1 11 (102282453845284) true).map Grid.toRows)
private def box27970_10_gram98_right : Option (Grid 12) := box27970_10_gram98_rightRows.map Grid.ofRows
private theorem box27970_10_gram98_right_eq : splitChild? row27970Orientation.signs box27970_10_gram98_run0 0 0 1 11 (102282453845284) true = box27970_10_gram98_right := by decide +kernel

private def box27970_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram98_left.bind (run row27970Orientation.signs 32 0xa52052a9a2b692b6b2a6527495b3a05352b142b19681a2819281b2718271b741534161b021b0ba40a8b991b892b7a0b6b2a6a395a09571b495b381b3a2539053ba43a14353b143b152b160b150b140b1b451b741b03121b0))).map Grid.toRows)
private def box27970_10_gram99_run0 : Option (Grid 12) := box27970_10_gram99_run0Rows.map Grid.ofRows
private theorem box27970_10_gram99_run0_eq : (box27970_10_gram98_left.bind (run row27970Orientation.signs 32 0xa52052a9a2b692b6b2a6527495b3a05352b142b19681a2819281b2718271b741534161b021b0ba40a8b991b892b7a0b6b2a6a395a09571b495b381b3a2539053ba43a14353b143b152b160b150b140b1b451b741b03121b0)) = box27970_10_gram99_run0 := by decide +kernel

private def box27970_10_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram99_run0.bind (run row27970Orientation.signs 12 0xa52052a9a2b692b6b2a6527495b3a05352b142b19681a281))).map Grid.toRows)
private def box27970_10_gram99_run32 : Option (Grid 12) := box27970_10_gram99_run32Rows.map Grid.ofRows
private theorem box27970_10_gram99_run32_eq : (box27970_10_gram99_run0.bind (run row27970Orientation.signs 12 0xa52052a9a2b692b6b2a6527495b3a05352b142b19681a281)) = box27970_10_gram99_run32 := by decide +kernel

private theorem box27970_10_gram99_run : box27970_10_gram98_left.bind (run row27970Orientation.signs 44 0xa52052a9a2b692b6b2a6527495b3a05352b142b19681a2819281b2718271b741534161b021b0ba40a8b991b892b7a0b6b2a6a395a09571b495b381b3a2539053ba43a14353b143b152b160b150b140b1b451b741b03121b0) = box27970_10_gram99_run32 :=
  run_from_eq row27970Orientation.signs 32 12 0xa52052a9a2b692b6b2a6527495b3a05352b142b19681a2819281b2718271b741534161b021b0ba40a8b991b892b7a0b6b2a6a395a09571b495b381b3a2539053ba43a14353b143b152b160b150b140b1b451b741b03121b0 box27970_10_gram99_run0_eq (box27970_10_gram99_run32_eq)

def box27970_10_gram99 : Tree 12 := .close 44 0xa52052a9a2b692b6b2a6527495b3a05352b142b19681a2819281b2718271b741534161b021b0ba40a8b991b892b7a0b6b2a6a395a09571b495b381b3a2539053ba43a14353b143b152b160b150b140b1b451b741b03121b0
private theorem box27970_10_gram99_checked : box27970_10_gram99.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram98_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram99_run (by decide +kernel)

private def box27970_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram98_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_10_gram100_run0 : Option (Grid 12) := box27970_10_gram100_run0Rows.map Grid.ofRows
private theorem box27970_10_gram100_run0_eq : (box27970_10_gram98_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_10_gram100_run0 := by decide +kernel

private theorem box27970_10_gram100_run : box27970_10_gram98_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_10_gram100_run0 :=
  box27970_10_gram100_run0_eq

def box27970_10_gram100 : Tree 12 := .close 1 0x41b5
private theorem box27970_10_gram100_checked : box27970_10_gram100.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram98_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram100_run (by decide +kernel)

def box27970_10_gram98 : Tree 12 := .split 26 0xb2745274b7817541b03142b03210a39571b421b0b274b15495b340b1b781b4515341b03197b843b861b871b4b15498b391b3b781 1 11 (102282453845284) box27970_10_gram99 box27970_10_gram100
private theorem box27970_10_gram98_checked : box27970_10_gram98.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram94_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram98_run box27970_10_gram98_left_eq box27970_10_gram98_right_eq box27970_10_gram99_checked box27970_10_gram100_checked

def box27970_10_gram94 : Tree 12 := .split 5 0xb04343b143b875b4b451 3 11 (-81732581130039) box27970_10_gram95 box27970_10_gram98
private theorem box27970_10_gram94_checked : box27970_10_gram94.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram88_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram94_run box27970_10_gram94_left_eq box27970_10_gram94_right_eq box27970_10_gram95_checked box27970_10_gram98_checked

def box27970_10_gram88 : Tree 12 := .split 1 0x43b8 1 11 (91244018958479) box27970_10_gram89 box27970_10_gram94
theorem box27970_10_gram88_checked : box27970_10_gram88.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram88_run box27970_10_gram88_left_eq box27970_10_gram88_right_eq box27970_10_gram89_checked box27970_10_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
