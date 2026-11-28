module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram549_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_31_gram550_run0 : Option (Grid 12) := box12112_31_gram550_run0Rows.map Grid.ofRows
private theorem box12112_31_gram550_run0_eq : (box12112_31_gram549_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_31_gram550_run0 := by decide +kernel

private theorem box12112_31_gram550_run : box12112_31_gram549_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_31_gram550_run0 :=
  box12112_31_gram550_run0_eq

private def box12112_31_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram550_run0 0 0 3 6 (-1196154629920) false).map Grid.toRows)
private def box12112_31_gram550_left : Option (Grid 12) := box12112_31_gram550_leftRows.map Grid.ofRows
private theorem box12112_31_gram550_left_eq : splitChild? row12112Orientation.signs box12112_31_gram550_run0 0 0 3 6 (-1196154629920) false = box12112_31_gram550_left := by decide +kernel

private def box12112_31_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram550_run0 0 0 3 6 (-1196154629920) true).map Grid.toRows)
private def box12112_31_gram550_right : Option (Grid 12) := box12112_31_gram550_rightRows.map Grid.ofRows
private theorem box12112_31_gram550_right_eq : splitChild? row12112Orientation.signs box12112_31_gram550_run0 0 0 3 6 (-1196154629920) true = box12112_31_gram550_right := by decide +kernel

private def box12112_31_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram550_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_31_gram551_run0 : Option (Grid 12) := box12112_31_gram551_run0Rows.map Grid.ofRows
private theorem box12112_31_gram551_run0_eq : (box12112_31_gram550_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_31_gram551_run0 := by decide +kernel

private theorem box12112_31_gram551_run : box12112_31_gram550_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_31_gram551_run0 :=
  box12112_31_gram551_run0_eq

private def box12112_31_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram551_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram551_left : Option (Grid 12) := box12112_31_gram551_leftRows.map Grid.ofRows
private theorem box12112_31_gram551_left_eq : splitChild? row12112Orientation.signs box12112_31_gram551_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram551_left := by decide +kernel

private def box12112_31_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram551_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram551_right : Option (Grid 12) := box12112_31_gram551_rightRows.map Grid.ofRows
private theorem box12112_31_gram551_right_eq : splitChild? row12112Orientation.signs box12112_31_gram551_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram551_right := by decide +kernel

private theorem box12112_31_gram552_run : box12112_31_gram551_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram551_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram551_left

private def box12112_31_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram551_left 0 0 2 3 (46133835949478) false).map Grid.toRows)
private def box12112_31_gram552_left : Option (Grid 12) := box12112_31_gram552_leftRows.map Grid.ofRows
private theorem box12112_31_gram552_left_eq : splitChild? row12112Orientation.signs box12112_31_gram551_left 0 0 2 3 (46133835949478) false = box12112_31_gram552_left := by decide +kernel

private def box12112_31_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram551_left 0 0 2 3 (46133835949478) true).map Grid.toRows)
private def box12112_31_gram552_right : Option (Grid 12) := box12112_31_gram552_rightRows.map Grid.ofRows
private theorem box12112_31_gram552_right_eq : splitChild? row12112Orientation.signs box12112_31_gram551_left 0 0 2 3 (46133835949478) true = box12112_31_gram552_right := by decide +kernel

private def box12112_31_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram552_left.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8a8b5b1a4b873b45343b2a182425154baa2b8b3875386a8b5b873b563b263b532b432b1324251431054bab387a265b873b563b2635163b8326532b4325132425140314310b387549695865386b873b263b8326532513240314310b3875386b873b2635163b83265324031b387b873b263b372b8324381b387b873b173b863b263b3728132b27676837283816353825162863261322130))).map Grid.toRows)
private def box12112_31_gram553_run0 : Option (Grid 12) := box12112_31_gram553_run0Rows.map Grid.ofRows
private theorem box12112_31_gram553_run0_eq : (box12112_31_gram552_left.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8a8b5b1a4b873b45343b2a182425154baa2b8b3875386a8b5b873b563b263b532b432b1324251431054bab387a265b873b563b2635163b8326532b4325132425140314310b387549695865386b873b263b8326532513240314310b3875386b873b2635163b83265324031b387b873b263b372b8324381b387b873b173b863b263b3728132b27676837283816353825162863261322130)) = box12112_31_gram553_run0 := by decide +kernel

private def box12112_31_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram553_run0.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8a8b5b1a4b873b45343b2a182425154baa2b8b3875386a8b5b873b563b263b532b432b1324251431054bab387a265b873b563b2635163b8326532b4325132425140314310b387549695865386b873b263b83265325132))).map Grid.toRows)
private def box12112_31_gram553_run32 : Option (Grid 12) := box12112_31_gram553_run32Rows.map Grid.ofRows
private theorem box12112_31_gram553_run32_eq : (box12112_31_gram553_run0.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8a8b5b1a4b873b45343b2a182425154baa2b8b3875386a8b5b873b563b263b532b432b1324251431054bab387a265b873b563b2635163b8326532b4325132425140314310b387549695865386b873b263b83265325132)) = box12112_31_gram553_run32 := by decide +kernel

private def box12112_31_gram553_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram553_run32.bind (run row12112Orientation.signs 15 0x543154ba51baa1b8a8b5b1a4b873b45343b2a182425154baa2b8b3875386))).map Grid.toRows)
private def box12112_31_gram553_run64 : Option (Grid 12) := box12112_31_gram553_run64Rows.map Grid.ofRows
private theorem box12112_31_gram553_run64_eq : (box12112_31_gram553_run32.bind (run row12112Orientation.signs 15 0x543154ba51baa1b8a8b5b1a4b873b45343b2a182425154baa2b8b3875386)) = box12112_31_gram553_run64 := by decide +kernel

private theorem box12112_31_gram553_run : box12112_31_gram552_left.bind (run row12112Orientation.signs 79 0x543154ba51baa1b8a8b5b1a4b873b45343b2a182425154baa2b8b3875386a8b5b873b563b263b532b432b1324251431054bab387a265b873b563b2635163b8326532b4325132425140314310b387549695865386b873b263b8326532513240314310b3875386b873b2635163b83265324031b387b873b263b372b8324381b387b873b173b863b263b3728132b27676837283816353825162863261322130) = box12112_31_gram553_run64 :=
  run_from_eq row12112Orientation.signs 32 47 0x543154ba51baa1b8a8b5b1a4b873b45343b2a182425154baa2b8b3875386a8b5b873b563b263b532b432b1324251431054bab387a265b873b563b2635163b8326532b4325132425140314310b387549695865386b873b263b8326532513240314310b3875386b873b2635163b83265324031b387b873b263b372b8324381b387b873b173b863b263b3728132b27676837283816353825162863261322130 box12112_31_gram553_run0_eq (run_from_eq row12112Orientation.signs 32 15 0x543154ba51baa1b8a8b5b1a4b873b45343b2a182425154baa2b8b3875386a8b5b873b563b263b532b432b1324251431054bab387a265b873b563b2635163b8326532b4325132425140314310b387549695865386b873b263b83265325132 box12112_31_gram553_run32_eq (box12112_31_gram553_run64_eq))

def box12112_31_gram553 : Tree 12 := .close 79 0x543154ba51baa1b8a8b5b1a4b873b45343b2a182425154baa2b8b3875386a8b5b873b563b263b532b432b1324251431054bab387a265b873b563b2635163b8326532b4325132425140314310b387549695865386b873b263b8326532513240314310b3875386b873b2635163b83265324031b387b873b263b372b8324381b387b873b173b863b263b3728132b27676837283816353825162863261322130
private theorem box12112_31_gram553_checked : box12112_31_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram552_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram553_run (by decide +kernel)

private def box12112_31_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram552_right.bind (run row12112Orientation.signs 11 0xb276b165768381638632728351628652653261322130))).map Grid.toRows)
private def box12112_31_gram554_run0 : Option (Grid 12) := box12112_31_gram554_run0Rows.map Grid.ofRows
private theorem box12112_31_gram554_run0_eq : (box12112_31_gram552_right.bind (run row12112Orientation.signs 11 0xb276b165768381638632728351628652653261322130)) = box12112_31_gram554_run0 := by decide +kernel

private theorem box12112_31_gram554_run : box12112_31_gram552_right.bind (run row12112Orientation.signs 11 0xb276b165768381638632728351628652653261322130) = box12112_31_gram554_run0 :=
  box12112_31_gram554_run0_eq

private def box12112_31_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram554_run0 0 0 3 6 (-12912544200996) false).map Grid.toRows)
private def box12112_31_gram554_left : Option (Grid 12) := box12112_31_gram554_leftRows.map Grid.ofRows
private theorem box12112_31_gram554_left_eq : splitChild? row12112Orientation.signs box12112_31_gram554_run0 0 0 3 6 (-12912544200996) false = box12112_31_gram554_left := by decide +kernel

private def box12112_31_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram554_run0 0 0 3 6 (-12912544200996) true).map Grid.toRows)
private def box12112_31_gram554_right : Option (Grid 12) := box12112_31_gram554_rightRows.map Grid.ofRows
private theorem box12112_31_gram554_right_eq : splitChild? row12112Orientation.signs box12112_31_gram554_run0 0 0 3 6 (-12912544200996) true = box12112_31_gram554_right := by decide +kernel

private def box12112_31_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram554_left.bind (run row12112Orientation.signs 4 0xb263b372b263b372))).map Grid.toRows)
private def box12112_31_gram555_run0 : Option (Grid 12) := box12112_31_gram555_run0Rows.map Grid.ofRows
private theorem box12112_31_gram555_run0_eq : (box12112_31_gram554_left.bind (run row12112Orientation.signs 4 0xb263b372b263b372)) = box12112_31_gram555_run0 := by decide +kernel

private theorem box12112_31_gram555_run : box12112_31_gram554_left.bind (run row12112Orientation.signs 4 0xb263b372b263b372) = box12112_31_gram555_run0 :=
  box12112_31_gram555_run0_eq

private def box12112_31_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram555_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram555_left : Option (Grid 12) := box12112_31_gram555_leftRows.map Grid.ofRows
private theorem box12112_31_gram555_left_eq : splitChild? row12112Orientation.signs box12112_31_gram555_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram555_left := by decide +kernel

private def box12112_31_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram555_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram555_right : Option (Grid 12) := box12112_31_gram555_rightRows.map Grid.ofRows
private theorem box12112_31_gram555_right_eq : splitChild? row12112Orientation.signs box12112_31_gram555_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram555_right := by decide +kernel

private def box12112_31_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram555_left.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_31_gram556_run0 : Option (Grid 12) := box12112_31_gram556_run0Rows.map Grid.ofRows
private theorem box12112_31_gram556_run0_eq : (box12112_31_gram555_left.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_31_gram556_run0 := by decide +kernel

private theorem box12112_31_gram556_run : box12112_31_gram555_left.bind (run row12112Orientation.signs 2 0xb263b372) = box12112_31_gram556_run0 :=
  box12112_31_gram556_run0_eq

private def box12112_31_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram556_run0 0 0 2 3 (53987701860222) false).map Grid.toRows)
private def box12112_31_gram556_left : Option (Grid 12) := box12112_31_gram556_leftRows.map Grid.ofRows
private theorem box12112_31_gram556_left_eq : splitChild? row12112Orientation.signs box12112_31_gram556_run0 0 0 2 3 (53987701860222) false = box12112_31_gram556_left := by decide +kernel

private def box12112_31_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram556_run0 0 0 2 3 (53987701860222) true).map Grid.toRows)
private def box12112_31_gram556_right : Option (Grid 12) := box12112_31_gram556_rightRows.map Grid.ofRows
private theorem box12112_31_gram556_right_eq : splitChild? row12112Orientation.signs box12112_31_gram556_run0 0 0 2 3 (53987701860222) true = box12112_31_gram556_right := by decide +kernel

private def box12112_31_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram556_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130))).map Grid.toRows)
private def box12112_31_gram557_run0 : Option (Grid 12) := box12112_31_gram557_run0Rows.map Grid.ofRows
private theorem box12112_31_gram557_run0_eq : (box12112_31_gram556_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130)) = box12112_31_gram557_run0 := by decide +kernel

private theorem box12112_31_gram557_run : box12112_31_gram556_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130) = box12112_31_gram557_run0 :=
  box12112_31_gram557_run0_eq

def box12112_31_gram557 : Tree 12 := .close 6 0x819491828461813261322130
private theorem box12112_31_gram557_checked : box12112_31_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram556_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram557_run (by decide +kernel)

private def box12112_31_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram556_right.bind (run row12112Orientation.signs 17 0xb1a5a194b5639182b372b17265327132513292867283b2635382b372863281322130))).map Grid.toRows)
private def box12112_31_gram558_run0 : Option (Grid 12) := box12112_31_gram558_run0Rows.map Grid.ofRows
private theorem box12112_31_gram558_run0_eq : (box12112_31_gram556_right.bind (run row12112Orientation.signs 17 0xb1a5a194b5639182b372b17265327132513292867283b2635382b372863281322130)) = box12112_31_gram558_run0 := by decide +kernel

private theorem box12112_31_gram558_run : box12112_31_gram556_right.bind (run row12112Orientation.signs 17 0xb1a5a194b5639182b372b17265327132513292867283b2635382b372863281322130) = box12112_31_gram558_run0 :=
  box12112_31_gram558_run0_eq

def box12112_31_gram558 : Tree 12 := .close 17 0xb1a5a194b5639182b372b17265327132513292867283b2635382b372863281322130
private theorem box12112_31_gram558_checked : box12112_31_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram556_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram558_run (by decide +kernel)

def box12112_31_gram556 : Tree 12 := .split 2 0xb263b372 2 3 (53987701860222) box12112_31_gram557 box12112_31_gram558
private theorem box12112_31_gram556_checked : box12112_31_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram555_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram556_run box12112_31_gram556_left_eq box12112_31_gram556_right_eq box12112_31_gram557_checked box12112_31_gram558_checked

private def box12112_31_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram555_right.bind (run row12112Orientation.signs 32 0xb387a285b873b263b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b387b873b832b387b873b263b387b873b863b387b873b863b37265324285728353828632))).map Grid.toRows)
private def box12112_31_gram559_run0 : Option (Grid 12) := box12112_31_gram559_run0Rows.map Grid.ofRows
private theorem box12112_31_gram559_run0_eq : (box12112_31_gram555_right.bind (run row12112Orientation.signs 32 0xb387a285b873b263b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b387b873b832b387b873b263b387b873b863b387b873b863b37265324285728353828632)) = box12112_31_gram559_run0 := by decide +kernel

private def box12112_31_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram559_run0.bind (run row12112Orientation.signs 13 0xb387a285b873b263b832b387a8b5b873b563b263b832b387b873))).map Grid.toRows)
private def box12112_31_gram559_run32 : Option (Grid 12) := box12112_31_gram559_run32Rows.map Grid.ofRows
private theorem box12112_31_gram559_run32_eq : (box12112_31_gram559_run0.bind (run row12112Orientation.signs 13 0xb387a285b873b263b832b387a8b5b873b563b263b832b387b873)) = box12112_31_gram559_run32 := by decide +kernel

private theorem box12112_31_gram559_run : box12112_31_gram555_right.bind (run row12112Orientation.signs 45 0xb387a285b873b263b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b387b873b832b387b873b263b387b873b863b387b873b863b37265324285728353828632) = box12112_31_gram559_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb387a285b873b263b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b387b873b832b387b873b263b387b873b863b387b873b863b37265324285728353828632 box12112_31_gram559_run0_eq (box12112_31_gram559_run32_eq)

private def box12112_31_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram559_run32 0 0 2 3 (53987701860222) false).map Grid.toRows)
private def box12112_31_gram559_left : Option (Grid 12) := box12112_31_gram559_leftRows.map Grid.ofRows
private theorem box12112_31_gram559_left_eq : splitChild? row12112Orientation.signs box12112_31_gram559_run32 0 0 2 3 (53987701860222) false = box12112_31_gram559_left := by decide +kernel

private def box12112_31_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram559_run32 0 0 2 3 (53987701860222) true).map Grid.toRows)
private def box12112_31_gram559_right : Option (Grid 12) := box12112_31_gram559_rightRows.map Grid.ofRows
private theorem box12112_31_gram559_right_eq : splitChild? row12112Orientation.signs box12112_31_gram559_run32 0 0 2 3 (53987701860222) true = box12112_31_gram559_right := by decide +kernel

private def box12112_31_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram559_left.bind (run row12112Orientation.signs 11 0x51baa1b5b1a5b5635182a1526532b132813251322130))).map Grid.toRows)
private def box12112_31_gram560_run0 : Option (Grid 12) := box12112_31_gram560_run0Rows.map Grid.ofRows
private theorem box12112_31_gram560_run0_eq : (box12112_31_gram559_left.bind (run row12112Orientation.signs 11 0x51baa1b5b1a5b5635182a1526532b132813251322130)) = box12112_31_gram560_run0 := by decide +kernel

private theorem box12112_31_gram560_run : box12112_31_gram559_left.bind (run row12112Orientation.signs 11 0x51baa1b5b1a5b5635182a1526532b132813251322130) = box12112_31_gram560_run0 :=
  box12112_31_gram560_run0_eq

def box12112_31_gram560 : Tree 12 := .close 11 0x51baa1b5b1a5b5635182a1526532b132813251322130
private theorem box12112_31_gram560_checked : box12112_31_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram559_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram560_run (by decide +kernel)

private def box12112_31_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram559_right.bind (run row12112Orientation.signs 21 0x845254b142b184615461425151ba54969586b1a5b563b26353825182a1526532b1328132613251322130))).map Grid.toRows)
private def box12112_31_gram561_run0 : Option (Grid 12) := box12112_31_gram561_run0Rows.map Grid.ofRows
private theorem box12112_31_gram561_run0_eq : (box12112_31_gram559_right.bind (run row12112Orientation.signs 21 0x845254b142b184615461425151ba54969586b1a5b563b26353825182a1526532b1328132613251322130)) = box12112_31_gram561_run0 := by decide +kernel

private theorem box12112_31_gram561_run : box12112_31_gram559_right.bind (run row12112Orientation.signs 21 0x845254b142b184615461425151ba54969586b1a5b563b26353825182a1526532b1328132613251322130) = box12112_31_gram561_run0 :=
  box12112_31_gram561_run0_eq

def box12112_31_gram561 : Tree 12 := .close 21 0x845254b142b184615461425151ba54969586b1a5b563b26353825182a1526532b1328132613251322130
private theorem box12112_31_gram561_checked : box12112_31_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram559_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram561_run (by decide +kernel)

def box12112_31_gram559 : Tree 12 := .split 45 0xb387a285b873b263b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b387b873b832b387b873b263b387b873b863b387b873b863b37265324285728353828632 2 3 (53987701860222) box12112_31_gram560 box12112_31_gram561
private theorem box12112_31_gram559_checked : box12112_31_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram555_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram559_run box12112_31_gram559_left_eq box12112_31_gram559_right_eq box12112_31_gram560_checked box12112_31_gram561_checked

def box12112_31_gram555 : Tree 12 := .split 4 0xb263b372b263b372 2 8 (-108857933793625) box12112_31_gram556 box12112_31_gram559
private theorem box12112_31_gram555_checked : box12112_31_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram554_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram555_run box12112_31_gram555_left_eq box12112_31_gram555_right_eq box12112_31_gram556_checked box12112_31_gram559_checked

private def box12112_31_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram554_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_31_gram562_run0 : Option (Grid 12) := box12112_31_gram562_run0Rows.map Grid.ofRows
private theorem box12112_31_gram562_run0_eq : (box12112_31_gram554_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b263b372)) = box12112_31_gram562_run0 := by decide +kernel

private theorem box12112_31_gram562_run : box12112_31_gram554_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b263b372) = box12112_31_gram562_run0 :=
  box12112_31_gram562_run0_eq

private def box12112_31_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram562_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram562_left : Option (Grid 12) := box12112_31_gram562_leftRows.map Grid.ofRows
private theorem box12112_31_gram562_left_eq : splitChild? row12112Orientation.signs box12112_31_gram562_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram562_left := by decide +kernel

private def box12112_31_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram562_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram562_right : Option (Grid 12) := box12112_31_gram562_rightRows.map Grid.ofRows
private theorem box12112_31_gram562_right_eq : splitChild? row12112Orientation.signs box12112_31_gram562_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram562_right := by decide +kernel

private def box12112_31_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram562_left.bind (run row12112Orientation.signs 12 0xa285a8b5b873b563b263b372b832b263b372653272835382))).map Grid.toRows)
private def box12112_31_gram563_run0 : Option (Grid 12) := box12112_31_gram563_run0Rows.map Grid.ofRows
private theorem box12112_31_gram563_run0_eq : (box12112_31_gram562_left.bind (run row12112Orientation.signs 12 0xa285a8b5b873b563b263b372b832b263b372653272835382)) = box12112_31_gram563_run0 := by decide +kernel

private theorem box12112_31_gram563_run : box12112_31_gram562_left.bind (run row12112Orientation.signs 12 0xa285a8b5b873b563b263b372b832b263b372653272835382) = box12112_31_gram563_run0 :=
  box12112_31_gram563_run0_eq

private def box12112_31_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram563_run0 0 0 2 3 (53987701860222) false).map Grid.toRows)
private def box12112_31_gram563_left : Option (Grid 12) := box12112_31_gram563_leftRows.map Grid.ofRows
private theorem box12112_31_gram563_left_eq : splitChild? row12112Orientation.signs box12112_31_gram563_run0 0 0 2 3 (53987701860222) false = box12112_31_gram563_left := by decide +kernel

private def box12112_31_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram563_run0 0 0 2 3 (53987701860222) true).map Grid.toRows)
private def box12112_31_gram563_right : Option (Grid 12) := box12112_31_gram563_rightRows.map Grid.ofRows
private theorem box12112_31_gram563_right_eq : splitChild? row12112Orientation.signs box12112_31_gram563_run0 0 0 2 3 (53987701860222) true = box12112_31_gram563_right := by decide +kernel

private def box12112_31_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram563_left.bind (run row12112Orientation.signs 17 0x532151baa1b8a8b5b1a5b873b56353825182b372a152b8326532b132813251322130))).map Grid.toRows)
private def box12112_31_gram564_run0 : Option (Grid 12) := box12112_31_gram564_run0Rows.map Grid.ofRows
private theorem box12112_31_gram564_run0_eq : (box12112_31_gram563_left.bind (run row12112Orientation.signs 17 0x532151baa1b8a8b5b1a5b873b56353825182b372a152b8326532b132813251322130)) = box12112_31_gram564_run0 := by decide +kernel

private theorem box12112_31_gram564_run : box12112_31_gram563_left.bind (run row12112Orientation.signs 17 0x532151baa1b8a8b5b1a5b873b56353825182b372a152b8326532b132813251322130) = box12112_31_gram564_run0 :=
  box12112_31_gram564_run0_eq

def box12112_31_gram564 : Tree 12 := .close 17 0x532151baa1b8a8b5b1a5b873b56353825182b372a152b8326532b132813251322130
private theorem box12112_31_gram564_checked : box12112_31_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram563_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram564_run (by decide +kernel)

private def box12112_31_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram563_right.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130))).map Grid.toRows)
private def box12112_31_gram565_run0 : Option (Grid 12) := box12112_31_gram565_run0Rows.map Grid.ofRows
private theorem box12112_31_gram565_run0_eq : (box12112_31_gram563_right.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130)) = box12112_31_gram565_run0 := by decide +kernel

private theorem box12112_31_gram565_run : box12112_31_gram563_right.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130) = box12112_31_gram565_run0 :=
  box12112_31_gram565_run0_eq

def box12112_31_gram565 : Tree 12 := .close 7 0x8194846191828632813261322130
private theorem box12112_31_gram565_checked : box12112_31_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram563_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram565_run (by decide +kernel)

def box12112_31_gram563 : Tree 12 := .split 12 0xa285a8b5b873b563b263b372b832b263b372653272835382 2 3 (53987701860222) box12112_31_gram564 box12112_31_gram565
private theorem box12112_31_gram563_checked : box12112_31_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram562_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram563_run box12112_31_gram563_left_eq box12112_31_gram563_right_eq box12112_31_gram564_checked box12112_31_gram565_checked

private def box12112_31_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram562_right.bind (run row12112Orientation.signs 32 0x43626432435142314321431051bab56343b2a1526532b13251324031b387a285a265b873b26343b2b8324251b387549695865386a8b5b873b863b563b26365325132b38753864285b873b8636582b3728632))).map Grid.toRows)
private def box12112_31_gram566_run0 : Option (Grid 12) := box12112_31_gram566_run0Rows.map Grid.ofRows
private theorem box12112_31_gram566_run0_eq : (box12112_31_gram562_right.bind (run row12112Orientation.signs 32 0x43626432435142314321431051bab56343b2a1526532b13251324031b387a285a265b873b26343b2b8324251b387549695865386a8b5b873b863b563b26365325132b38753864285b873b8636582b3728632)) = box12112_31_gram566_run0 := by decide +kernel

private def box12112_31_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram566_run0.bind (run row12112Orientation.signs 9 0x43626432435142314321431051bab56343b2))).map Grid.toRows)
private def box12112_31_gram566_run32 : Option (Grid 12) := box12112_31_gram566_run32Rows.map Grid.ofRows
private theorem box12112_31_gram566_run32_eq : (box12112_31_gram566_run0.bind (run row12112Orientation.signs 9 0x43626432435142314321431051bab56343b2)) = box12112_31_gram566_run32 := by decide +kernel

private theorem box12112_31_gram566_run : box12112_31_gram562_right.bind (run row12112Orientation.signs 41 0x43626432435142314321431051bab56343b2a1526532b13251324031b387a285a265b873b26343b2b8324251b387549695865386a8b5b873b863b563b26365325132b38753864285b873b8636582b3728632) = box12112_31_gram566_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x43626432435142314321431051bab56343b2a1526532b13251324031b387a285a265b873b26343b2b8324251b387549695865386a8b5b873b863b563b26365325132b38753864285b873b8636582b3728632 box12112_31_gram566_run0_eq (box12112_31_gram566_run32_eq)

def box12112_31_gram566 : Tree 12 := .close 41 0x43626432435142314321431051bab56343b2a1526532b13251324031b387a285a265b873b26343b2b8324251b387549695865386a8b5b873b863b563b26365325132b38753864285b873b8636582b3728632
private theorem box12112_31_gram566_checked : box12112_31_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram562_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram566_run (by decide +kernel)

def box12112_31_gram562 : Tree 12 := .split 8 0xb263b372b263b372b263b372b263b372 2 8 (-108857933793625) box12112_31_gram563 box12112_31_gram566
private theorem box12112_31_gram562_checked : box12112_31_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram554_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram562_run box12112_31_gram562_left_eq box12112_31_gram562_right_eq box12112_31_gram563_checked box12112_31_gram566_checked

def box12112_31_gram554 : Tree 12 := .split 11 0xb276b165768381638632728351628652653261322130 3 6 (-12912544200996) box12112_31_gram555 box12112_31_gram562
private theorem box12112_31_gram554_checked : box12112_31_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram552_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram554_run box12112_31_gram554_left_eq box12112_31_gram554_right_eq box12112_31_gram555_checked box12112_31_gram562_checked

def box12112_31_gram552 : Tree 12 := .split 0 0x0 2 3 (46133835949478) box12112_31_gram553 box12112_31_gram554
private theorem box12112_31_gram552_checked : box12112_31_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram551_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram552_run box12112_31_gram552_left_eq box12112_31_gram552_right_eq box12112_31_gram553_checked box12112_31_gram554_checked

private def box12112_31_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram551_right.bind (run row12112Orientation.signs 32 0xb194b983b873938291829362b832b1328132213032b8b387928686b382b3b283b873b263b83232b8b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b8633286b376768386328652))).map Grid.toRows)
private def box12112_31_gram567_run0 : Option (Grid 12) := box12112_31_gram567_run0Rows.map Grid.ofRows
private theorem box12112_31_gram567_run0_eq : (box12112_31_gram551_right.bind (run row12112Orientation.signs 32 0xb194b983b873938291829362b832b1328132213032b8b387928686b382b3b283b873b263b83232b8b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b8633286b376768386328652)) = box12112_31_gram567_run0 := by decide +kernel

private def box12112_31_gram567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram567_run0.bind (run row12112Orientation.signs 15 0xb194b983b873938291829362b832b1328132213032b8b387928686b382b3))).map Grid.toRows)
private def box12112_31_gram567_run32 : Option (Grid 12) := box12112_31_gram567_run32Rows.map Grid.ofRows
private theorem box12112_31_gram567_run32_eq : (box12112_31_gram567_run0.bind (run row12112Orientation.signs 15 0xb194b983b873938291829362b832b1328132213032b8b387928686b382b3)) = box12112_31_gram567_run32 := by decide +kernel

private theorem box12112_31_gram567_run : box12112_31_gram551_right.bind (run row12112Orientation.signs 47 0xb194b983b873938291829362b832b1328132213032b8b387928686b382b3b283b873b263b83232b8b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b8633286b376768386328652) = box12112_31_gram567_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb194b983b873938291829362b832b1328132213032b8b387928686b382b3b283b873b263b83232b8b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b8633286b376768386328652 box12112_31_gram567_run0_eq (box12112_31_gram567_run32_eq)

def box12112_31_gram567 : Tree 12 := .close 47 0xb194b983b873938291829362b832b1328132213032b8b387928686b382b3b283b873b263b83232b8b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b8633286b376768386328652
private theorem box12112_31_gram567_checked : box12112_31_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram551_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram567_run (by decide +kernel)

def box12112_31_gram551 : Tree 12 := .split 1 0x7263 2 8 (-97653386698534) box12112_31_gram552 box12112_31_gram567
private theorem box12112_31_gram551_checked : box12112_31_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram550_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram551_run box12112_31_gram551_left_eq box12112_31_gram551_right_eq box12112_31_gram552_checked box12112_31_gram567_checked

private def box12112_31_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram550_right.bind (run row12112Orientation.signs 5 0x76838652653261326032))).map Grid.toRows)
private def box12112_31_gram568_run0 : Option (Grid 12) := box12112_31_gram568_run0Rows.map Grid.ofRows
private theorem box12112_31_gram568_run0_eq : (box12112_31_gram550_right.bind (run row12112Orientation.signs 5 0x76838652653261326032)) = box12112_31_gram568_run0 := by decide +kernel

private theorem box12112_31_gram568_run : box12112_31_gram550_right.bind (run row12112Orientation.signs 5 0x76838652653261326032) = box12112_31_gram568_run0 :=
  box12112_31_gram568_run0_eq

private def box12112_31_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram568_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram568_left : Option (Grid 12) := box12112_31_gram568_leftRows.map Grid.ofRows
private theorem box12112_31_gram568_left_eq : splitChild? row12112Orientation.signs box12112_31_gram568_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram568_left := by decide +kernel

private def box12112_31_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram568_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram568_right : Option (Grid 12) := box12112_31_gram568_rightRows.map Grid.ofRows
private theorem box12112_31_gram568_right_eq : splitChild? row12112Orientation.signs box12112_31_gram568_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram568_right := by decide +kernel

private theorem box12112_31_gram569_run : box12112_31_gram568_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram568_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram568_left

private def box12112_31_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram568_left 0 0 2 3 (46133835949478) false).map Grid.toRows)
private def box12112_31_gram569_left : Option (Grid 12) := box12112_31_gram569_leftRows.map Grid.ofRows
private theorem box12112_31_gram569_left_eq : splitChild? row12112Orientation.signs box12112_31_gram568_left 0 0 2 3 (46133835949478) false = box12112_31_gram569_left := by decide +kernel

private def box12112_31_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram568_left 0 0 2 3 (46133835949478) true).map Grid.toRows)
private def box12112_31_gram569_right : Option (Grid 12) := box12112_31_gram569_rightRows.map Grid.ofRows
private theorem box12112_31_gram569_right_eq : splitChild? row12112Orientation.signs box12112_31_gram568_left 0 0 2 3 (46133835949478) true = box12112_31_gram569_right := by decide +kernel

private def box12112_31_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram569_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b563b8326532b1325132b3875386a186a8b5b873b563b2635163a653b8326532a3b7b3875386b873b173b863b263b3728132b276768372837263816351628632653261322130))).map Grid.toRows)
private def box12112_31_gram570_run0 : Option (Grid 12) := box12112_31_gram570_run0Rows.map Grid.ofRows
private theorem box12112_31_gram570_run0_eq : (box12112_31_gram569_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b563b8326532b1325132b3875386a186a8b5b873b563b2635163a653b8326532a3b7b3875386b873b173b863b263b3728132b276768372837263816351628632653261322130)) = box12112_31_gram570_run0 := by decide +kernel

private def box12112_31_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram570_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a186a8b5b1a5b873b563b8326532))).map Grid.toRows)
private def box12112_31_gram570_run32 : Option (Grid 12) := box12112_31_gram570_run32Rows.map Grid.ofRows
private theorem box12112_31_gram570_run32_eq : (box12112_31_gram570_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a186a8b5b1a5b873b563b8326532)) = box12112_31_gram570_run32 := by decide +kernel

private theorem box12112_31_gram570_run : box12112_31_gram569_left.bind (run row12112Orientation.signs 41 0x51baa1b8a186a8b5b1a5b873b563b8326532b1325132b3875386a186a8b5b873b563b2635163a653b8326532a3b7b3875386b873b173b863b263b3728132b276768372837263816351628632653261322130) = box12112_31_gram570_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51baa1b8a186a8b5b1a5b873b563b8326532b1325132b3875386a186a8b5b873b563b2635163a653b8326532a3b7b3875386b873b173b863b263b3728132b276768372837263816351628632653261322130 box12112_31_gram570_run0_eq (box12112_31_gram570_run32_eq)

def box12112_31_gram570 : Tree 12 := .close 41 0x51baa1b8a186a8b5b1a5b873b563b8326532b1325132b3875386a186a8b5b873b563b2635163a653b8326532a3b7b3875386b873b173b863b263b3728132b276768372837263816351628632653261322130
private theorem box12112_31_gram570_checked : box12112_31_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram569_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram570_run (by decide +kernel)

private def box12112_31_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram569_right.bind (run row12112Orientation.signs 18 0x538676b3b372b263b3726532b263b372b2767683728372635382b1625162863261322130))).map Grid.toRows)
private def box12112_31_gram571_run0 : Option (Grid 12) := box12112_31_gram571_run0Rows.map Grid.ofRows
private theorem box12112_31_gram571_run0_eq : (box12112_31_gram569_right.bind (run row12112Orientation.signs 18 0x538676b3b372b263b3726532b263b372b2767683728372635382b1625162863261322130)) = box12112_31_gram571_run0 := by decide +kernel

private theorem box12112_31_gram571_run : box12112_31_gram569_right.bind (run row12112Orientation.signs 18 0x538676b3b372b263b3726532b263b372b2767683728372635382b1625162863261322130) = box12112_31_gram571_run0 :=
  box12112_31_gram571_run0_eq

private def box12112_31_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram571_run0 0 0 3 6 (10520234941155) false).map Grid.toRows)
private def box12112_31_gram571_left : Option (Grid 12) := box12112_31_gram571_leftRows.map Grid.ofRows
private theorem box12112_31_gram571_left_eq : splitChild? row12112Orientation.signs box12112_31_gram571_run0 0 0 3 6 (10520234941155) false = box12112_31_gram571_left := by decide +kernel

private def box12112_31_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram571_run0 0 0 3 6 (10520234941155) true).map Grid.toRows)
private def box12112_31_gram571_right : Option (Grid 12) := box12112_31_gram571_rightRows.map Grid.ofRows
private theorem box12112_31_gram571_right_eq : splitChild? row12112Orientation.signs box12112_31_gram571_run0 0 0 3 6 (10520234941155) true = box12112_31_gram571_right := by decide +kernel

private def box12112_31_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram571_left.bind (run row12112Orientation.signs 28 0xa285a2655386a8b5b873b563b372b83265325386b2637263b3726532538676b37263b37276b3b263b372b2637263b372653276b3b2638163))).map Grid.toRows)
private def box12112_31_gram572_run0 : Option (Grid 12) := box12112_31_gram572_run0Rows.map Grid.ofRows
private theorem box12112_31_gram572_run0_eq : (box12112_31_gram571_left.bind (run row12112Orientation.signs 28 0xa285a2655386a8b5b873b563b372b83265325386b2637263b3726532538676b37263b37276b3b263b372b2637263b372653276b3b2638163)) = box12112_31_gram572_run0 := by decide +kernel

private theorem box12112_31_gram572_run : box12112_31_gram571_left.bind (run row12112Orientation.signs 28 0xa285a2655386a8b5b873b563b372b83265325386b2637263b3726532538676b37263b37276b3b263b372b2637263b372653276b3b2638163) = box12112_31_gram572_run0 :=
  box12112_31_gram572_run0_eq

private def box12112_31_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram572_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram572_left : Option (Grid 12) := box12112_31_gram572_leftRows.map Grid.ofRows
private theorem box12112_31_gram572_left_eq : splitChild? row12112Orientation.signs box12112_31_gram572_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram572_left := by decide +kernel

private def box12112_31_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram572_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram572_right : Option (Grid 12) := box12112_31_gram572_rightRows.map Grid.ofRows
private theorem box12112_31_gram572_right_eq : splitChild? row12112Orientation.signs box12112_31_gram572_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram572_right := by decide +kernel

private def box12112_31_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram572_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3727283))).map Grid.toRows)
private def box12112_31_gram573_run0 : Option (Grid 12) := box12112_31_gram573_run0Rows.map Grid.ofRows
private theorem box12112_31_gram573_run0_eq : (box12112_31_gram572_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3727283)) = box12112_31_gram573_run0 := by decide +kernel

private theorem box12112_31_gram573_run : box12112_31_gram572_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3727283) = box12112_31_gram573_run0 :=
  box12112_31_gram573_run0_eq

private def box12112_31_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram573_run0 0 0 2 3 (53987701860222) false).map Grid.toRows)
private def box12112_31_gram573_left : Option (Grid 12) := box12112_31_gram573_leftRows.map Grid.ofRows
private theorem box12112_31_gram573_left_eq : splitChild? row12112Orientation.signs box12112_31_gram573_run0 0 0 2 3 (53987701860222) false = box12112_31_gram573_left := by decide +kernel

private def box12112_31_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram573_run0 0 0 2 3 (53987701860222) true).map Grid.toRows)
private def box12112_31_gram573_right : Option (Grid 12) := box12112_31_gram573_rightRows.map Grid.ofRows
private theorem box12112_31_gram573_right_eq : splitChild? row12112Orientation.signs box12112_31_gram573_run0 0 0 2 3 (53987701860222) true = box12112_31_gram573_right := by decide +kernel

private def box12112_31_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram573_left.bind (run row12112Orientation.signs 9 0x51baa1b5b1a5b563a1526532b13251322130))).map Grid.toRows)
private def box12112_31_gram574_run0 : Option (Grid 12) := box12112_31_gram574_run0Rows.map Grid.ofRows
private theorem box12112_31_gram574_run0_eq : (box12112_31_gram573_left.bind (run row12112Orientation.signs 9 0x51baa1b5b1a5b563a1526532b13251322130)) = box12112_31_gram574_run0 := by decide +kernel

private theorem box12112_31_gram574_run : box12112_31_gram573_left.bind (run row12112Orientation.signs 9 0x51baa1b5b1a5b563a1526532b13251322130) = box12112_31_gram574_run0 :=
  box12112_31_gram574_run0_eq

def box12112_31_gram574 : Tree 12 := .close 9 0x51baa1b5b1a5b563a1526532b13251322130
private theorem box12112_31_gram574_checked : box12112_31_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram573_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram574_run (by decide +kernel)

private def box12112_31_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram573_right.bind (run row12112Orientation.signs 16 0x825151baa1b5b1a5a194b563538291825182b372a1526532b132813251322130))).map Grid.toRows)
private def box12112_31_gram575_run0 : Option (Grid 12) := box12112_31_gram575_run0Rows.map Grid.ofRows
private theorem box12112_31_gram575_run0_eq : (box12112_31_gram573_right.bind (run row12112Orientation.signs 16 0x825151baa1b5b1a5a194b563538291825182b372a1526532b132813251322130)) = box12112_31_gram575_run0 := by decide +kernel

private theorem box12112_31_gram575_run : box12112_31_gram573_right.bind (run row12112Orientation.signs 16 0x825151baa1b5b1a5a194b563538291825182b372a1526532b132813251322130) = box12112_31_gram575_run0 :=
  box12112_31_gram575_run0_eq

def box12112_31_gram575 : Tree 12 := .close 16 0x825151baa1b5b1a5a194b563538291825182b372a1526532b132813251322130
private theorem box12112_31_gram575_checked : box12112_31_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram573_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram575_run (by decide +kernel)

def box12112_31_gram573 : Tree 12 := .split 7 0xb263b372b263b372b263b3727283 2 3 (53987701860222) box12112_31_gram574 box12112_31_gram575
private theorem box12112_31_gram573_checked : box12112_31_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram572_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram573_run box12112_31_gram573_left_eq box12112_31_gram573_right_eq box12112_31_gram574_checked box12112_31_gram575_checked

private def box12112_31_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram572_right.bind (run row12112Orientation.signs 12 0x51baa1b5b1a5b563a1526532b1325132b3875386b8328632))).map Grid.toRows)
private def box12112_31_gram576_run0 : Option (Grid 12) := box12112_31_gram576_run0Rows.map Grid.ofRows
private theorem box12112_31_gram576_run0_eq : (box12112_31_gram572_right.bind (run row12112Orientation.signs 12 0x51baa1b5b1a5b563a1526532b1325132b3875386b8328632)) = box12112_31_gram576_run0 := by decide +kernel

private theorem box12112_31_gram576_run : box12112_31_gram572_right.bind (run row12112Orientation.signs 12 0x51baa1b5b1a5b563a1526532b1325132b3875386b8328632) = box12112_31_gram576_run0 :=
  box12112_31_gram576_run0_eq

def box12112_31_gram576 : Tree 12 := .close 12 0x51baa1b5b1a5b563a1526532b1325132b3875386b8328632
private theorem box12112_31_gram576_checked : box12112_31_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram572_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram576_run (by decide +kernel)

def box12112_31_gram572 : Tree 12 := .split 28 0xa285a2655386a8b5b873b563b372b83265325386b2637263b3726532538676b37263b37276b3b263b372b2637263b372653276b3b2638163 2 8 (-108857933793625) box12112_31_gram573 box12112_31_gram576
private theorem box12112_31_gram572_checked : box12112_31_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram571_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram572_run box12112_31_gram572_left_eq box12112_31_gram572_right_eq box12112_31_gram573_checked box12112_31_gram576_checked

private def box12112_31_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram571_right.bind (run row12112Orientation.signs 32 0x614343b2b372b43264324351425142314310421054ba51bab1a4b563b263726343b2b3726532b432b132a1324251a3414031431054969586a3b5a26576b3b563b2637263a25343b2b372a1525132425140315386a3b5a385a28576b3b563b263726343b2b372653251324251549695865386a8b576b3b873b863b563b2637263b37265325132538676b3b2637263863265326132))).map Grid.toRows)
private def box12112_31_gram577_run0 : Option (Grid 12) := box12112_31_gram577_run0Rows.map Grid.ofRows
private theorem box12112_31_gram577_run0_eq : (box12112_31_gram571_right.bind (run row12112Orientation.signs 32 0x614343b2b372b43264324351425142314310421054ba51bab1a4b563b263726343b2b3726532b432b132a1324251a3414031431054969586a3b5a26576b3b563b2637263a25343b2b372a1525132425140315386a3b5a385a28576b3b563b263726343b2b372653251324251549695865386a8b576b3b873b863b563b2637263b37265325132538676b3b2637263863265326132)) = box12112_31_gram577_run0 := by decide +kernel

private def box12112_31_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram577_run0.bind (run row12112Orientation.signs 32 0x614343b2b372b43264324351425142314310421054ba51bab1a4b563b263726343b2b3726532b432b132a1324251a3414031431054969586a3b5a26576b3b563b2637263a25343b2b372a1525132425140315386))).map Grid.toRows)
private def box12112_31_gram577_run32 : Option (Grid 12) := box12112_31_gram577_run32Rows.map Grid.ofRows
private theorem box12112_31_gram577_run32_eq : (box12112_31_gram577_run0.bind (run row12112Orientation.signs 32 0x614343b2b372b43264324351425142314310421054ba51bab1a4b563b263726343b2b3726532b432b132a1324251a3414031431054969586a3b5a26576b3b563b2637263a25343b2b372a1525132425140315386)) = box12112_31_gram577_run32 := by decide +kernel

private def box12112_31_gram577_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram577_run32.bind (run row12112Orientation.signs 10 0x614343b2b372b432643243514251423143104210))).map Grid.toRows)
private def box12112_31_gram577_run64 : Option (Grid 12) := box12112_31_gram577_run64Rows.map Grid.ofRows
private theorem box12112_31_gram577_run64_eq : (box12112_31_gram577_run32.bind (run row12112Orientation.signs 10 0x614343b2b372b432643243514251423143104210)) = box12112_31_gram577_run64 := by decide +kernel

private theorem box12112_31_gram577_run : box12112_31_gram571_right.bind (run row12112Orientation.signs 74 0x614343b2b372b43264324351425142314310421054ba51bab1a4b563b263726343b2b3726532b432b132a1324251a3414031431054969586a3b5a26576b3b563b2637263a25343b2b372a1525132425140315386a3b5a385a28576b3b563b263726343b2b372653251324251549695865386a8b576b3b873b863b563b2637263b37265325132538676b3b2637263863265326132) = box12112_31_gram577_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0x614343b2b372b43264324351425142314310421054ba51bab1a4b563b263726343b2b3726532b432b132a1324251a3414031431054969586a3b5a26576b3b563b2637263a25343b2b372a1525132425140315386a3b5a385a28576b3b563b263726343b2b372653251324251549695865386a8b576b3b873b863b563b2637263b37265325132538676b3b2637263863265326132 box12112_31_gram577_run0_eq (run_from_eq row12112Orientation.signs 32 10 0x614343b2b372b43264324351425142314310421054ba51bab1a4b563b263726343b2b3726532b432b132a1324251a3414031431054969586a3b5a26576b3b563b2637263a25343b2b372a1525132425140315386 box12112_31_gram577_run32_eq (box12112_31_gram577_run64_eq))

def box12112_31_gram577 : Tree 12 := .close 74 0x614343b2b372b43264324351425142314310421054ba51bab1a4b563b263726343b2b3726532b432b132a1324251a3414031431054969586a3b5a26576b3b563b2637263a25343b2b372a1525132425140315386a3b5a385a28576b3b563b263726343b2b372653251324251549695865386a8b576b3b873b863b563b2637263b37265325132538676b3b2637263863265326132
private theorem box12112_31_gram577_checked : box12112_31_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram571_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram577_run (by decide +kernel)

def box12112_31_gram571 : Tree 12 := .split 18 0x538676b3b372b263b3726532b263b372b2767683728372635382b1625162863261322130 3 6 (10520234941155) box12112_31_gram572 box12112_31_gram577
private theorem box12112_31_gram571_checked : box12112_31_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram569_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram571_run box12112_31_gram571_left_eq box12112_31_gram571_right_eq box12112_31_gram572_checked box12112_31_gram577_checked

def box12112_31_gram569 : Tree 12 := .split 0 0x0 2 3 (46133835949478) box12112_31_gram570 box12112_31_gram571
private theorem box12112_31_gram569_checked : box12112_31_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram568_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram569_run box12112_31_gram569_left_eq box12112_31_gram569_right_eq box12112_31_gram570_checked box12112_31_gram571_checked

private def box12112_31_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram568_right.bind (run row12112Orientation.signs 30 0x61949183918281326132648161302130649863b784969386328684657683826381638632653281326132613021305386328681636582638260828652))).map Grid.toRows)
private def box12112_31_gram578_run0 : Option (Grid 12) := box12112_31_gram578_run0Rows.map Grid.ofRows
private theorem box12112_31_gram578_run0_eq : (box12112_31_gram568_right.bind (run row12112Orientation.signs 30 0x61949183918281326132648161302130649863b784969386328684657683826381638632653281326132613021305386328681636582638260828652)) = box12112_31_gram578_run0 := by decide +kernel

private theorem box12112_31_gram578_run : box12112_31_gram568_right.bind (run row12112Orientation.signs 30 0x61949183918281326132648161302130649863b784969386328684657683826381638632653281326132613021305386328681636582638260828652) = box12112_31_gram578_run0 :=
  box12112_31_gram578_run0_eq

def box12112_31_gram578 : Tree 12 := .close 30 0x61949183918281326132648161302130649863b784969386328684657683826381638632653281326132613021305386328681636582638260828652
private theorem box12112_31_gram578_checked : box12112_31_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram568_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram578_run (by decide +kernel)

def box12112_31_gram568 : Tree 12 := .split 5 0x76838652653261326032 2 8 (-97653386698534) box12112_31_gram569 box12112_31_gram578
private theorem box12112_31_gram568_checked : box12112_31_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram550_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram568_run box12112_31_gram568_left_eq box12112_31_gram568_right_eq box12112_31_gram569_checked box12112_31_gram578_checked

def box12112_31_gram550 : Tree 12 := .split 3 0x865265322130 3 6 (-1196154629920) box12112_31_gram551 box12112_31_gram568
theorem box12112_31_gram550_checked : box12112_31_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram549_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram550_run box12112_31_gram550_left_eq box12112_31_gram550_right_eq box12112_31_gram551_checked box12112_31_gram568_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
