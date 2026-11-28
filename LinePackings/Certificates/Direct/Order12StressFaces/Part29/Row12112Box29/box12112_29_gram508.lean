module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram507_left.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_29_gram508_run0 : Option (Grid 12) := box12112_29_gram508_run0Rows.map Grid.ofRows
private theorem box12112_29_gram508_run0_eq : (box12112_29_gram507_left.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_29_gram508_run0 := by decide +kernel

private theorem box12112_29_gram508_run : box12112_29_gram507_left.bind (run row12112Orientation.signs 2 0x86526532) = box12112_29_gram508_run0 :=
  box12112_29_gram508_run0_eq

private def box12112_29_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram508_run0 0 0 3 6 (-2111913671677) false).map Grid.toRows)
private def box12112_29_gram508_left : Option (Grid 12) := box12112_29_gram508_leftRows.map Grid.ofRows
private theorem box12112_29_gram508_left_eq : splitChild? row12112Orientation.signs box12112_29_gram508_run0 0 0 3 6 (-2111913671677) false = box12112_29_gram508_left := by decide +kernel

private def box12112_29_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram508_run0 0 0 3 6 (-2111913671677) true).map Grid.toRows)
private def box12112_29_gram508_right : Option (Grid 12) := box12112_29_gram508_rightRows.map Grid.ofRows
private theorem box12112_29_gram508_right_eq : splitChild? row12112Orientation.signs box12112_29_gram508_run0 0 0 3 6 (-2111913671677) true = box12112_29_gram508_right := by decide +kernel

private def box12112_29_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram508_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_29_gram509_run0 : Option (Grid 12) := box12112_29_gram509_run0Rows.map Grid.ofRows
private theorem box12112_29_gram509_run0_eq : (box12112_29_gram508_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_29_gram509_run0 := by decide +kernel

private theorem box12112_29_gram509_run : box12112_29_gram508_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_29_gram509_run0 :=
  box12112_29_gram509_run0_eq

private def box12112_29_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram509_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram509_left : Option (Grid 12) := box12112_29_gram509_leftRows.map Grid.ofRows
private theorem box12112_29_gram509_left_eq : splitChild? row12112Orientation.signs box12112_29_gram509_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram509_left := by decide +kernel

private def box12112_29_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram509_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram509_right : Option (Grid 12) := box12112_29_gram509_rightRows.map Grid.ofRows
private theorem box12112_29_gram509_right_eq : splitChild? row12112Orientation.signs box12112_29_gram509_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram509_right := by decide +kernel

private theorem box12112_29_gram510_run : box12112_29_gram509_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram509_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram509_left

private def box12112_29_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram509_left 0 0 2 3 (45103512470625) false).map Grid.toRows)
private def box12112_29_gram510_left : Option (Grid 12) := box12112_29_gram510_leftRows.map Grid.ofRows
private theorem box12112_29_gram510_left_eq : splitChild? row12112Orientation.signs box12112_29_gram509_left 0 0 2 3 (45103512470625) false = box12112_29_gram510_left := by decide +kernel

private def box12112_29_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram509_left 0 0 2 3 (45103512470625) true).map Grid.toRows)
private def box12112_29_gram510_right : Option (Grid 12) := box12112_29_gram510_rightRows.map Grid.ofRows
private theorem box12112_29_gram510_right_eq : splitChild? row12112Orientation.signs box12112_29_gram509_left 0 0 2 3 (45103512470625) true = box12112_29_gram510_right := by decide +kernel

private def box12112_29_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram510_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b563a182b832b432b13251324251431054baa2b8b3875386a8b5a265b873b563b263b8326532b4325132425140314310b387549695865386b873b263b832653251324031b3875386b873b2635163b372b8324381b387b873b173b863b263b3728132b27676837283b263816351628632653261322130))).map Grid.toRows)
private def box12112_29_gram511_run0 : Option (Grid 12) := box12112_29_gram511_run0Rows.map Grid.ofRows
private theorem box12112_29_gram511_run0_eq : (box12112_29_gram510_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b563a182b832b432b13251324251431054baa2b8b3875386a8b5a265b873b563b263b8326532b4325132425140314310b387549695865386b873b263b832653251324031b3875386b873b2635163b372b8324381b387b873b173b863b263b3728132b27676837283b263816351628632653261322130)) = box12112_29_gram511_run0 := by decide +kernel

private def box12112_29_gram511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram511_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b563a182b832b432b13251324251431054baa2b8b3875386a8b5a265b873b563b263b8326532b4325132425140314310b38754969586))).map Grid.toRows)
private def box12112_29_gram511_run32 : Option (Grid 12) := box12112_29_gram511_run32Rows.map Grid.ofRows
private theorem box12112_29_gram511_run32_eq : (box12112_29_gram511_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b563a182b832b432b13251324251431054baa2b8b3875386a8b5a265b873b563b263b8326532b4325132425140314310b38754969586)) = box12112_29_gram511_run32 := by decide +kernel

private theorem box12112_29_gram511_run : box12112_29_gram510_left.bind (run row12112Orientation.signs 64 0x51baa1b8a8b5b1a4b873b563a182b832b432b13251324251431054baa2b8b3875386a8b5a265b873b563b263b8326532b4325132425140314310b387549695865386b873b263b832653251324031b3875386b873b2635163b372b8324381b387b873b173b863b263b3728132b27676837283b263816351628632653261322130) = box12112_29_gram511_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0x51baa1b8a8b5b1a4b873b563a182b832b432b13251324251431054baa2b8b3875386a8b5a265b873b563b263b8326532b4325132425140314310b387549695865386b873b263b832653251324031b3875386b873b2635163b372b8324381b387b873b173b863b263b3728132b27676837283b263816351628632653261322130 box12112_29_gram511_run0_eq (box12112_29_gram511_run32_eq)

def box12112_29_gram511 : Tree 12 := .close 64 0x51baa1b8a8b5b1a4b873b563a182b832b432b13251324251431054baa2b8b3875386a8b5a265b873b563b263b8326532b4325132425140314310b387549695865386b873b263b832653251324031b3875386b873b2635163b372b8324381b387b873b173b863b263b3728132b27676837283b263816351628632653261322130
private theorem box12112_29_gram511_checked : box12112_29_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram510_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram511_run (by decide +kernel)

private def box12112_29_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram510_right.bind (run row12112Orientation.signs 10 0xb276b16576837283816351628632613251322130))).map Grid.toRows)
private def box12112_29_gram512_run0 : Option (Grid 12) := box12112_29_gram512_run0Rows.map Grid.ofRows
private theorem box12112_29_gram512_run0_eq : (box12112_29_gram510_right.bind (run row12112Orientation.signs 10 0xb276b16576837283816351628632613251322130)) = box12112_29_gram512_run0 := by decide +kernel

private theorem box12112_29_gram512_run : box12112_29_gram510_right.bind (run row12112Orientation.signs 10 0xb276b16576837283816351628632613251322130) = box12112_29_gram512_run0 :=
  box12112_29_gram512_run0_eq

private def box12112_29_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram512_run0 0 0 3 6 (-13858654528021) false).map Grid.toRows)
private def box12112_29_gram512_left : Option (Grid 12) := box12112_29_gram512_leftRows.map Grid.ofRows
private theorem box12112_29_gram512_left_eq : splitChild? row12112Orientation.signs box12112_29_gram512_run0 0 0 3 6 (-13858654528021) false = box12112_29_gram512_left := by decide +kernel

private def box12112_29_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram512_run0 0 0 3 6 (-13858654528021) true).map Grid.toRows)
private def box12112_29_gram512_right : Option (Grid 12) := box12112_29_gram512_rightRows.map Grid.ofRows
private theorem box12112_29_gram512_right_eq : splitChild? row12112Orientation.signs box12112_29_gram512_run0 0 0 3 6 (-13858654528021) true = box12112_29_gram512_right := by decide +kernel

private def box12112_29_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram512_left.bind (run row12112Orientation.signs 14 0xb873b372b263b372b263b372b263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_29_gram513_run0 : Option (Grid 12) := box12112_29_gram513_run0Rows.map Grid.ofRows
private theorem box12112_29_gram513_run0_eq : (box12112_29_gram512_left.bind (run row12112Orientation.signs 14 0xb873b372b263b372b263b372b263b372b263b372b263b372b263b372)) = box12112_29_gram513_run0 := by decide +kernel

private theorem box12112_29_gram513_run : box12112_29_gram512_left.bind (run row12112Orientation.signs 14 0xb873b372b263b372b263b372b263b372b263b372b263b372b263b372) = box12112_29_gram513_run0 :=
  box12112_29_gram513_run0_eq

private def box12112_29_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram513_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram513_left : Option (Grid 12) := box12112_29_gram513_leftRows.map Grid.ofRows
private theorem box12112_29_gram513_left_eq : splitChild? row12112Orientation.signs box12112_29_gram513_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram513_left := by decide +kernel

private def box12112_29_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram513_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram513_right : Option (Grid 12) := box12112_29_gram513_rightRows.map Grid.ofRows
private theorem box12112_29_gram513_right_eq : splitChild? row12112Orientation.signs box12112_29_gram513_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram513_right := by decide +kernel

private theorem box12112_29_gram514_run : box12112_29_gram513_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram513_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram513_left

private def box12112_29_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram513_left 0 0 2 3 (52991706374018) false).map Grid.toRows)
private def box12112_29_gram514_left : Option (Grid 12) := box12112_29_gram514_leftRows.map Grid.ofRows
private theorem box12112_29_gram514_left_eq : splitChild? row12112Orientation.signs box12112_29_gram513_left 0 0 2 3 (52991706374018) false = box12112_29_gram514_left := by decide +kernel

private def box12112_29_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram513_left 0 0 2 3 (52991706374018) true).map Grid.toRows)
private def box12112_29_gram514_right : Option (Grid 12) := box12112_29_gram514_rightRows.map Grid.ofRows
private theorem box12112_29_gram514_right_eq : splitChild? row12112Orientation.signs box12112_29_gram513_left 0 0 2 3 (52991706374018) true = box12112_29_gram514_right := by decide +kernel

private def box12112_29_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram514_left.bind (run row12112Orientation.signs 6 0x819484619182813261322130))).map Grid.toRows)
private def box12112_29_gram515_run0 : Option (Grid 12) := box12112_29_gram515_run0Rows.map Grid.ofRows
private theorem box12112_29_gram515_run0_eq : (box12112_29_gram514_left.bind (run row12112Orientation.signs 6 0x819484619182813261322130)) = box12112_29_gram515_run0 := by decide +kernel

private theorem box12112_29_gram515_run : box12112_29_gram514_left.bind (run row12112Orientation.signs 6 0x819484619182813261322130) = box12112_29_gram515_run0 :=
  box12112_29_gram515_run0_eq

def box12112_29_gram515 : Tree 12 := .close 6 0x819484619182813261322130
private theorem box12112_29_gram515_checked : box12112_29_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram514_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram515_run (by decide +kernel)

private def box12112_29_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram514_right.bind (run row12112Orientation.signs 6 0x819484619182813261322130))).map Grid.toRows)
private def box12112_29_gram516_run0 : Option (Grid 12) := box12112_29_gram516_run0Rows.map Grid.ofRows
private theorem box12112_29_gram516_run0_eq : (box12112_29_gram514_right.bind (run row12112Orientation.signs 6 0x819484619182813261322130)) = box12112_29_gram516_run0 := by decide +kernel

private theorem box12112_29_gram516_run : box12112_29_gram514_right.bind (run row12112Orientation.signs 6 0x819484619182813261322130) = box12112_29_gram516_run0 :=
  box12112_29_gram516_run0_eq

def box12112_29_gram516 : Tree 12 := .close 6 0x819484619182813261322130
private theorem box12112_29_gram516_checked : box12112_29_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram514_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram516_run (by decide +kernel)

def box12112_29_gram514 : Tree 12 := .split 0 0x0 2 3 (52991706374018) box12112_29_gram515 box12112_29_gram516
private theorem box12112_29_gram514_checked : box12112_29_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram513_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram514_run box12112_29_gram514_left_eq box12112_29_gram514_right_eq box12112_29_gram515_checked box12112_29_gram516_checked

private def box12112_29_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram513_right.bind (run row12112Orientation.signs 32 0x825151baa1b8a8b5b1a4b873b563a182b8326532b432b132513242514310a2b8b38754965386a8b586b3b873b563b263b8326532513240314310b387538686b3b873b26343b2b832425140314310b3875496958686b3b873b263b832653240314310b387538686b3b873b263b832b387b873b263b832b387b873b263b832b387b873b863b2634031b387b873b86365324381b3874285b8635382518286328132))).map Grid.toRows)
private def box12112_29_gram517_run0 : Option (Grid 12) := box12112_29_gram517_run0Rows.map Grid.ofRows
private theorem box12112_29_gram517_run0_eq : (box12112_29_gram513_right.bind (run row12112Orientation.signs 32 0x825151baa1b8a8b5b1a4b873b563a182b8326532b432b132513242514310a2b8b38754965386a8b586b3b873b563b263b8326532513240314310b387538686b3b873b26343b2b832425140314310b3875496958686b3b873b263b832653240314310b387538686b3b873b263b832b387b873b263b832b387b873b263b832b387b873b863b2634031b387b873b86365324381b3874285b8635382518286328132)) = box12112_29_gram517_run0 := by decide +kernel

private def box12112_29_gram517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram517_run0.bind (run row12112Orientation.signs 32 0x825151baa1b8a8b5b1a4b873b563a182b8326532b432b132513242514310a2b8b38754965386a8b586b3b873b563b263b8326532513240314310b387538686b3b873b26343b2b832425140314310b3875496958686b3b873b263b83265324031))).map Grid.toRows)
private def box12112_29_gram517_run32 : Option (Grid 12) := box12112_29_gram517_run32Rows.map Grid.ofRows
private theorem box12112_29_gram517_run32_eq : (box12112_29_gram517_run0.bind (run row12112Orientation.signs 32 0x825151baa1b8a8b5b1a4b873b563a182b8326532b432b132513242514310a2b8b38754965386a8b586b3b873b563b263b8326532513240314310b387538686b3b873b26343b2b832425140314310b3875496958686b3b873b263b83265324031)) = box12112_29_gram517_run32 := by decide +kernel

private def box12112_29_gram517_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram517_run32.bind (run row12112Orientation.signs 16 0x825151baa1b8a8b5b1a4b873b563a182b8326532b432b132513242514310a2b8))).map Grid.toRows)
private def box12112_29_gram517_run64 : Option (Grid 12) := box12112_29_gram517_run64Rows.map Grid.ofRows
private theorem box12112_29_gram517_run64_eq : (box12112_29_gram517_run32.bind (run row12112Orientation.signs 16 0x825151baa1b8a8b5b1a4b873b563a182b8326532b432b132513242514310a2b8)) = box12112_29_gram517_run64 := by decide +kernel

private theorem box12112_29_gram517_run : box12112_29_gram513_right.bind (run row12112Orientation.signs 80 0x825151baa1b8a8b5b1a4b873b563a182b8326532b432b132513242514310a2b8b38754965386a8b586b3b873b563b263b8326532513240314310b387538686b3b873b26343b2b832425140314310b3875496958686b3b873b263b832653240314310b387538686b3b873b263b832b387b873b263b832b387b873b263b832b387b873b863b2634031b387b873b86365324381b3874285b8635382518286328132) = box12112_29_gram517_run64 :=
  run_from_eq row12112Orientation.signs 32 48 0x825151baa1b8a8b5b1a4b873b563a182b8326532b432b132513242514310a2b8b38754965386a8b586b3b873b563b263b8326532513240314310b387538686b3b873b26343b2b832425140314310b3875496958686b3b873b263b832653240314310b387538686b3b873b263b832b387b873b263b832b387b873b263b832b387b873b863b2634031b387b873b86365324381b3874285b8635382518286328132 box12112_29_gram517_run0_eq (run_from_eq row12112Orientation.signs 32 16 0x825151baa1b8a8b5b1a4b873b563a182b8326532b432b132513242514310a2b8b38754965386a8b586b3b873b563b263b8326532513240314310b387538686b3b873b26343b2b832425140314310b3875496958686b3b873b263b83265324031 box12112_29_gram517_run32_eq (box12112_29_gram517_run64_eq))

def box12112_29_gram517 : Tree 12 := .close 80 0x825151baa1b8a8b5b1a4b873b563a182b8326532b432b132513242514310a2b8b38754965386a8b586b3b873b563b263b8326532513240314310b387538686b3b873b26343b2b832425140314310b3875496958686b3b873b263b832653240314310b387538686b3b873b263b832b387b873b263b832b387b873b263b832b387b873b863b2634031b387b873b86365324381b3874285b8635382518286328132
private theorem box12112_29_gram517_checked : box12112_29_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram513_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram517_run (by decide +kernel)

def box12112_29_gram513 : Tree 12 := .split 14 0xb873b372b263b372b263b372b263b372b263b372b263b372b263b372 2 8 (-108078129635757) box12112_29_gram514 box12112_29_gram517
private theorem box12112_29_gram513_checked : box12112_29_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram512_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram513_run box12112_29_gram513_left_eq box12112_29_gram513_right_eq box12112_29_gram514_checked box12112_29_gram517_checked

private def box12112_29_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram512_right.bind (run row12112Orientation.signs 32 0xb2637263b37276b3b2637263b372653276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_29_gram518_run0 : Option (Grid 12) := box12112_29_gram518_run0Rows.map Grid.ofRows
private theorem box12112_29_gram518_run0_eq : (box12112_29_gram512_right.bind (run row12112Orientation.signs 32 0xb2637263b37276b3b2637263b372653276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b372b263b372)) = box12112_29_gram518_run0 := by decide +kernel

private def box12112_29_gram518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram518_run0.bind (run row12112Orientation.signs 5 0xb2637263b37276b3b263))).map Grid.toRows)
private def box12112_29_gram518_run32 : Option (Grid 12) := box12112_29_gram518_run32Rows.map Grid.ofRows
private theorem box12112_29_gram518_run32_eq : (box12112_29_gram518_run0.bind (run row12112Orientation.signs 5 0xb2637263b37276b3b263)) = box12112_29_gram518_run32 := by decide +kernel

private theorem box12112_29_gram518_run : box12112_29_gram512_right.bind (run row12112Orientation.signs 37 0xb2637263b37276b3b2637263b372653276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b372b263b372) = box12112_29_gram518_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb2637263b37276b3b2637263b372653276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b372b263b372 box12112_29_gram518_run0_eq (box12112_29_gram518_run32_eq)

private def box12112_29_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram518_run32 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram518_left : Option (Grid 12) := box12112_29_gram518_leftRows.map Grid.ofRows
private theorem box12112_29_gram518_left_eq : splitChild? row12112Orientation.signs box12112_29_gram518_run32 0 0 2 8 (-108078129635757) false = box12112_29_gram518_left := by decide +kernel

private def box12112_29_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram518_run32 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram518_right : Option (Grid 12) := box12112_29_gram518_rightRows.map Grid.ofRows
private theorem box12112_29_gram518_right_eq : splitChild? row12112Orientation.signs box12112_29_gram518_run32 0 0 2 8 (-108078129635757) true = box12112_29_gram518_right := by decide +kernel

private def box12112_29_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram518_left.bind (run row12112Orientation.signs 8 0xa285b372a8b5b873b563653272835382))).map Grid.toRows)
private def box12112_29_gram519_run0 : Option (Grid 12) := box12112_29_gram519_run0Rows.map Grid.ofRows
private theorem box12112_29_gram519_run0_eq : (box12112_29_gram518_left.bind (run row12112Orientation.signs 8 0xa285b372a8b5b873b563653272835382)) = box12112_29_gram519_run0 := by decide +kernel

private theorem box12112_29_gram519_run : box12112_29_gram518_left.bind (run row12112Orientation.signs 8 0xa285b372a8b5b873b563653272835382) = box12112_29_gram519_run0 :=
  box12112_29_gram519_run0_eq

private def box12112_29_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram519_run0 0 0 2 3 (52991706374018) false).map Grid.toRows)
private def box12112_29_gram519_left : Option (Grid 12) := box12112_29_gram519_leftRows.map Grid.ofRows
private theorem box12112_29_gram519_left_eq : splitChild? row12112Orientation.signs box12112_29_gram519_run0 0 0 2 3 (52991706374018) false = box12112_29_gram519_left := by decide +kernel

private def box12112_29_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram519_run0 0 0 2 3 (52991706374018) true).map Grid.toRows)
private def box12112_29_gram519_right : Option (Grid 12) := box12112_29_gram519_rightRows.map Grid.ofRows
private theorem box12112_29_gram519_right_eq : splitChild? row12112Orientation.signs box12112_29_gram519_run0 0 0 2 3 (52991706374018) true = box12112_29_gram519_right := by decide +kernel

private def box12112_29_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram519_left.bind (run row12112Orientation.signs 10 0x51bab1a5b5635182a1526532b132813251322130))).map Grid.toRows)
private def box12112_29_gram520_run0 : Option (Grid 12) := box12112_29_gram520_run0Rows.map Grid.ofRows
private theorem box12112_29_gram520_run0_eq : (box12112_29_gram519_left.bind (run row12112Orientation.signs 10 0x51bab1a5b5635182a1526532b132813251322130)) = box12112_29_gram520_run0 := by decide +kernel

private theorem box12112_29_gram520_run : box12112_29_gram519_left.bind (run row12112Orientation.signs 10 0x51bab1a5b5635182a1526532b132813251322130) = box12112_29_gram520_run0 :=
  box12112_29_gram520_run0_eq

def box12112_29_gram520 : Tree 12 := .close 10 0x51bab1a5b5635182a1526532b132813251322130
private theorem box12112_29_gram520_checked : box12112_29_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram519_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram520_run (by decide +kernel)

private def box12112_29_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram519_right.bind (run row12112Orientation.signs 15 0x825151bab1a5a194b563538291825182b372a1526532b132813251322130))).map Grid.toRows)
private def box12112_29_gram521_run0 : Option (Grid 12) := box12112_29_gram521_run0Rows.map Grid.ofRows
private theorem box12112_29_gram521_run0_eq : (box12112_29_gram519_right.bind (run row12112Orientation.signs 15 0x825151bab1a5a194b563538291825182b372a1526532b132813251322130)) = box12112_29_gram521_run0 := by decide +kernel

private theorem box12112_29_gram521_run : box12112_29_gram519_right.bind (run row12112Orientation.signs 15 0x825151bab1a5a194b563538291825182b372a1526532b132813251322130) = box12112_29_gram521_run0 :=
  box12112_29_gram521_run0_eq

def box12112_29_gram521 : Tree 12 := .close 15 0x825151bab1a5a194b563538291825182b372a1526532b132813251322130
private theorem box12112_29_gram521_checked : box12112_29_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram519_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram521_run (by decide +kernel)

def box12112_29_gram519 : Tree 12 := .split 8 0xa285b372a8b5b873b563653272835382 2 3 (52991706374018) box12112_29_gram520 box12112_29_gram521
private theorem box12112_29_gram519_checked : box12112_29_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram518_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram519_run box12112_29_gram519_left_eq box12112_29_gram519_right_eq box12112_29_gram520_checked box12112_29_gram521_checked

private def box12112_29_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram518_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b563b4828452a152b8326532b13251324231a285a265b873b26343b24251b387549695865386a8b54285b873b563b26365825182b372b83286328132))).map Grid.toRows)
private def box12112_29_gram522_run0 : Option (Grid 12) := box12112_29_gram522_run0Rows.map Grid.ofRows
private theorem box12112_29_gram522_run0_eq : (box12112_29_gram518_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b563b4828452a152b8326532b13251324231a285a265b873b26343b24251b387549695865386a8b54285b873b563b26365825182b372b83286328132)) = box12112_29_gram522_run0 := by decide +kernel

private def box12112_29_gram522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram522_run0.bind (run row12112Orientation.signs 2 0x51baa1b8))).map Grid.toRows)
private def box12112_29_gram522_run32 : Option (Grid 12) := box12112_29_gram522_run32Rows.map Grid.ofRows
private theorem box12112_29_gram522_run32_eq : (box12112_29_gram522_run0.bind (run row12112Orientation.signs 2 0x51baa1b8)) = box12112_29_gram522_run32 := by decide +kernel

private theorem box12112_29_gram522_run : box12112_29_gram518_right.bind (run row12112Orientation.signs 34 0x51baa1b8a8b5b1a4b563b4828452a152b8326532b13251324231a285a265b873b26343b24251b387549695865386a8b54285b873b563b26365825182b372b83286328132) = box12112_29_gram522_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51baa1b8a8b5b1a4b563b4828452a152b8326532b13251324231a285a265b873b26343b24251b387549695865386a8b54285b873b563b26365825182b372b83286328132 box12112_29_gram522_run0_eq (box12112_29_gram522_run32_eq)

def box12112_29_gram522 : Tree 12 := .close 34 0x51baa1b8a8b5b1a4b563b4828452a152b8326532b13251324231a285a265b873b26343b24251b387549695865386a8b54285b873b563b26365825182b372b83286328132
private theorem box12112_29_gram522_checked : box12112_29_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram518_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram522_run (by decide +kernel)

def box12112_29_gram518 : Tree 12 := .split 37 0xb2637263b37276b3b2637263b372653276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b372b263b372 2 8 (-108078129635757) box12112_29_gram519 box12112_29_gram522
private theorem box12112_29_gram518_checked : box12112_29_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram512_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram518_run box12112_29_gram518_left_eq box12112_29_gram518_right_eq box12112_29_gram519_checked box12112_29_gram522_checked

def box12112_29_gram512 : Tree 12 := .split 10 0xb276b16576837283816351628632613251322130 3 6 (-13858654528021) box12112_29_gram513 box12112_29_gram518
private theorem box12112_29_gram512_checked : box12112_29_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram510_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram512_run box12112_29_gram512_left_eq box12112_29_gram512_right_eq box12112_29_gram513_checked box12112_29_gram518_checked

def box12112_29_gram510 : Tree 12 := .split 0 0x0 2 3 (45103512470625) box12112_29_gram511 box12112_29_gram512
private theorem box12112_29_gram510_checked : box12112_29_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram509_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram510_run box12112_29_gram510_left_eq box12112_29_gram510_right_eq box12112_29_gram511_checked box12112_29_gram512_checked

private def box12112_29_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram509_right.bind (run row12112Orientation.signs 32 0x5321213051ba53b832b8a1b8b387a8b5b873b563b26381636182a152b832b5326532b132813251322130a2b832b8b3875386a8b586b3b283b873b563b2635163b83265326130b387b873b2636082b832b3875386b873b863b2638063653261326032b3875386b873b863b387b873b173b863b3767683516286326130658260828652))).map Grid.toRows)
private def box12112_29_gram523_run0 : Option (Grid 12) := box12112_29_gram523_run0Rows.map Grid.ofRows
private theorem box12112_29_gram523_run0_eq : (box12112_29_gram509_right.bind (run row12112Orientation.signs 32 0x5321213051ba53b832b8a1b8b387a8b5b873b563b26381636182a152b832b5326532b132813251322130a2b832b8b3875386a8b586b3b283b873b563b2635163b83265326130b387b873b2636082b832b3875386b873b863b2638063653261326032b3875386b873b863b387b873b173b863b3767683516286326130658260828652)) = box12112_29_gram523_run0 := by decide +kernel

private def box12112_29_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram523_run0.bind (run row12112Orientation.signs 32 0x5321213051ba53b832b8a1b8b387a8b5b873b563b26381636182a152b832b5326532b132813251322130a2b832b8b3875386a8b586b3b283b873b563b2635163b832))).map Grid.toRows)
private def box12112_29_gram523_run32 : Option (Grid 12) := box12112_29_gram523_run32Rows.map Grid.ofRows
private theorem box12112_29_gram523_run32_eq : (box12112_29_gram523_run0.bind (run row12112Orientation.signs 32 0x5321213051ba53b832b8a1b8b387a8b5b873b563b26381636182a152b832b5326532b132813251322130a2b832b8b3875386a8b586b3b283b873b563b2635163b832)) = box12112_29_gram523_run32 := by decide +kernel

private def box12112_29_gram523_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram523_run32.bind (run row12112Orientation.signs 1 0x5321))).map Grid.toRows)
private def box12112_29_gram523_run64 : Option (Grid 12) := box12112_29_gram523_run64Rows.map Grid.ofRows
private theorem box12112_29_gram523_run64_eq : (box12112_29_gram523_run32.bind (run row12112Orientation.signs 1 0x5321)) = box12112_29_gram523_run64 := by decide +kernel

private theorem box12112_29_gram523_run : box12112_29_gram509_right.bind (run row12112Orientation.signs 65 0x5321213051ba53b832b8a1b8b387a8b5b873b563b26381636182a152b832b5326532b132813251322130a2b832b8b3875386a8b586b3b283b873b563b2635163b83265326130b387b873b2636082b832b3875386b873b863b2638063653261326032b3875386b873b863b387b873b173b863b3767683516286326130658260828652) = box12112_29_gram523_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0x5321213051ba53b832b8a1b8b387a8b5b873b563b26381636182a152b832b5326532b132813251322130a2b832b8b3875386a8b586b3b283b873b563b2635163b83265326130b387b873b2636082b832b3875386b873b863b2638063653261326032b3875386b873b863b387b873b173b863b3767683516286326130658260828652 box12112_29_gram523_run0_eq (run_from_eq row12112Orientation.signs 32 1 0x5321213051ba53b832b8a1b8b387a8b5b873b563b26381636182a152b832b5326532b132813251322130a2b832b8b3875386a8b586b3b283b873b563b2635163b832 box12112_29_gram523_run32_eq (box12112_29_gram523_run64_eq))

def box12112_29_gram523 : Tree 12 := .close 65 0x5321213051ba53b832b8a1b8b387a8b5b873b563b26381636182a152b832b5326532b132813251322130a2b832b8b3875386a8b586b3b283b873b563b2635163b83265326130b387b873b2636082b832b3875386b873b863b2638063653261326032b3875386b873b863b387b873b173b863b3767683516286326130658260828652
private theorem box12112_29_gram523_checked : box12112_29_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram509_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram523_run (by decide +kernel)

def box12112_29_gram509 : Tree 12 := .split 1 0x7263 2 8 (-96827986068340) box12112_29_gram510 box12112_29_gram523
private theorem box12112_29_gram509_checked : box12112_29_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram508_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram509_run box12112_29_gram509_left_eq box12112_29_gram509_right_eq box12112_29_gram510_checked box12112_29_gram523_checked

private def box12112_29_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram508_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_29_gram524_run0 : Option (Grid 12) := box12112_29_gram524_run0Rows.map Grid.ofRows
private theorem box12112_29_gram524_run0_eq : (box12112_29_gram508_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_29_gram524_run0 := by decide +kernel

private theorem box12112_29_gram524_run : box12112_29_gram508_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_29_gram524_run0 :=
  box12112_29_gram524_run0_eq

private def box12112_29_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram524_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram524_left : Option (Grid 12) := box12112_29_gram524_leftRows.map Grid.ofRows
private theorem box12112_29_gram524_left_eq : splitChild? row12112Orientation.signs box12112_29_gram524_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram524_left := by decide +kernel

private def box12112_29_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram524_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram524_right : Option (Grid 12) := box12112_29_gram524_rightRows.map Grid.ofRows
private theorem box12112_29_gram524_right_eq : splitChild? row12112Orientation.signs box12112_29_gram524_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram524_right := by decide +kernel

private theorem box12112_29_gram525_run : box12112_29_gram524_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram524_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram524_left

private def box12112_29_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram524_left 0 0 2 3 (45103512470625) false).map Grid.toRows)
private def box12112_29_gram525_left : Option (Grid 12) := box12112_29_gram525_leftRows.map Grid.ofRows
private theorem box12112_29_gram525_left_eq : splitChild? row12112Orientation.signs box12112_29_gram524_left 0 0 2 3 (45103512470625) false = box12112_29_gram525_left := by decide +kernel

private def box12112_29_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram524_left 0 0 2 3 (45103512470625) true).map Grid.toRows)
private def box12112_29_gram525_right : Option (Grid 12) := box12112_29_gram525_rightRows.map Grid.ofRows
private theorem box12112_29_gram525_right_eq : splitChild? row12112Orientation.signs box12112_29_gram524_left 0 0 2 3 (45103512470625) true = box12112_29_gram525_right := by decide +kernel

private def box12112_29_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram525_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b873b5638163a653b8326532b132813261325132b3875386b873b387b873b173b863b263816351636382b3726532b2767683728382637263638253825162863261322130))).map Grid.toRows)
private def box12112_29_gram526_run0 : Option (Grid 12) := box12112_29_gram526_run0Rows.map Grid.ofRows
private theorem box12112_29_gram526_run0_eq : (box12112_29_gram525_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b873b5638163a653b8326532b132813261325132b3875386b873b387b873b173b863b263816351636382b3726532b2767683728382637263638253825162863261322130)) = box12112_29_gram526_run0 := by decide +kernel

private def box12112_29_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram526_run0.bind (run row12112Orientation.signs 6 0x51baa1b8a186a8b5b873b563))).map Grid.toRows)
private def box12112_29_gram526_run32 : Option (Grid 12) := box12112_29_gram526_run32Rows.map Grid.ofRows
private theorem box12112_29_gram526_run32_eq : (box12112_29_gram526_run0.bind (run row12112Orientation.signs 6 0x51baa1b8a186a8b5b873b563)) = box12112_29_gram526_run32 := by decide +kernel

private theorem box12112_29_gram526_run : box12112_29_gram525_left.bind (run row12112Orientation.signs 38 0x51baa1b8a186a8b5b873b5638163a653b8326532b132813261325132b3875386b873b387b873b173b863b263816351636382b3726532b2767683728382637263638253825162863261322130) = box12112_29_gram526_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x51baa1b8a186a8b5b873b5638163a653b8326532b132813261325132b3875386b873b387b873b173b863b263816351636382b3726532b2767683728382637263638253825162863261322130 box12112_29_gram526_run0_eq (box12112_29_gram526_run32_eq)

def box12112_29_gram526 : Tree 12 := .close 38 0x51baa1b8a186a8b5b873b5638163a653b8326532b132813261325132b3875386b873b387b873b173b863b263816351636382b3726532b2767683728382637263638253825162863261322130
private theorem box12112_29_gram526_checked : box12112_29_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram525_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram526_run (by decide +kernel)

private def box12112_29_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram525_right.bind (run row12112Orientation.signs 32 0xb38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b372b8326532b263b372b263b372b263b37253869286b276768372837263b16251628632653261322130))).map Grid.toRows)
private def box12112_29_gram527_run0 : Option (Grid 12) := box12112_29_gram527_run0Rows.map Grid.ofRows
private theorem box12112_29_gram527_run0_eq : (box12112_29_gram525_right.bind (run row12112Orientation.signs 32 0xb38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b372b8326532b263b372b263b372b263b37253869286b276768372837263b16251628632653261322130)) = box12112_29_gram527_run0 := by decide +kernel

private def box12112_29_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram527_run0.bind (run row12112Orientation.signs 10 0xb38776b3b873b263b832b387b873b263b832b387))).map Grid.toRows)
private def box12112_29_gram527_run32 : Option (Grid 12) := box12112_29_gram527_run32Rows.map Grid.ofRows
private theorem box12112_29_gram527_run32_eq : (box12112_29_gram527_run0.bind (run row12112Orientation.signs 10 0xb38776b3b873b263b832b387b873b263b832b387)) = box12112_29_gram527_run32 := by decide +kernel

private theorem box12112_29_gram527_run : box12112_29_gram525_right.bind (run row12112Orientation.signs 42 0xb38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b372b8326532b263b372b263b372b263b37253869286b276768372837263b16251628632653261322130) = box12112_29_gram527_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b372b8326532b263b372b263b372b263b37253869286b276768372837263b16251628632653261322130 box12112_29_gram527_run0_eq (box12112_29_gram527_run32_eq)

private def box12112_29_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram527_run32 0 0 3 6 (9634827184666) false).map Grid.toRows)
private def box12112_29_gram527_left : Option (Grid 12) := box12112_29_gram527_leftRows.map Grid.ofRows
private theorem box12112_29_gram527_left_eq : splitChild? row12112Orientation.signs box12112_29_gram527_run32 0 0 3 6 (9634827184666) false = box12112_29_gram527_left := by decide +kernel

private def box12112_29_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram527_run32 0 0 3 6 (9634827184666) true).map Grid.toRows)
private def box12112_29_gram527_right : Option (Grid 12) := box12112_29_gram527_rightRows.map Grid.ofRows
private theorem box12112_29_gram527_right_eq : splitChild? row12112Orientation.signs box12112_29_gram527_run32 0 0 3 6 (9634827184666) true = box12112_29_gram527_right := by decide +kernel

private def box12112_29_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram527_left.bind (run row12112Orientation.signs 32 0x654154314321431054ba51ba4296b1a443b2b4326451425140316480431054bab563845343b2b372a152b4324251403143105496b2637263a25343b2b37251324251403143105386a3b576b3b563b263726343b2b3726532b13251324251403154969586538676b3b263726343b2b37265325132425154969586538676b3b2637263b372653251325386a38576b3b26372636532b3875386a8b576b3b873b5638063b832653261326032))).map Grid.toRows)
private def box12112_29_gram528_run0 : Option (Grid 12) := box12112_29_gram528_run0Rows.map Grid.ofRows
private theorem box12112_29_gram528_run0_eq : (box12112_29_gram527_left.bind (run row12112Orientation.signs 32 0x654154314321431054ba51ba4296b1a443b2b4326451425140316480431054bab563845343b2b372a152b4324251403143105496b2637263a25343b2b37251324251403143105386a3b576b3b563b263726343b2b3726532b13251324251403154969586538676b3b263726343b2b37265325132425154969586538676b3b2637263b372653251325386a38576b3b26372636532b3875386a8b576b3b873b5638063b832653261326032)) = box12112_29_gram528_run0 := by decide +kernel

private def box12112_29_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram528_run0.bind (run row12112Orientation.signs 32 0x654154314321431054ba51ba4296b1a443b2b4326451425140316480431054bab563845343b2b372a152b4324251403143105496b2637263a25343b2b37251324251403143105386a3b576b3b563b263726343b2b3726532b13251324251403154969586538676b3b263))).map Grid.toRows)
private def box12112_29_gram528_run32 : Option (Grid 12) := box12112_29_gram528_run32Rows.map Grid.ofRows
private theorem box12112_29_gram528_run32_eq : (box12112_29_gram528_run0.bind (run row12112Orientation.signs 32 0x654154314321431054ba51ba4296b1a443b2b4326451425140316480431054bab563845343b2b372a152b4324251403143105496b2637263a25343b2b37251324251403143105386a3b576b3b563b263726343b2b3726532b13251324251403154969586538676b3b263)) = box12112_29_gram528_run32 := by decide +kernel

private def box12112_29_gram528_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram528_run32.bind (run row12112Orientation.signs 21 0x654154314321431054ba51ba4296b1a443b2b4326451425140316480431054bab563845343b2b372a152))).map Grid.toRows)
private def box12112_29_gram528_run64 : Option (Grid 12) := box12112_29_gram528_run64Rows.map Grid.ofRows
private theorem box12112_29_gram528_run64_eq : (box12112_29_gram528_run32.bind (run row12112Orientation.signs 21 0x654154314321431054ba51ba4296b1a443b2b4326451425140316480431054bab563845343b2b372a152)) = box12112_29_gram528_run64 := by decide +kernel

private theorem box12112_29_gram528_run : box12112_29_gram527_left.bind (run row12112Orientation.signs 85 0x654154314321431054ba51ba4296b1a443b2b4326451425140316480431054bab563845343b2b372a152b4324251403143105496b2637263a25343b2b37251324251403143105386a3b576b3b563b263726343b2b3726532b13251324251403154969586538676b3b263726343b2b37265325132425154969586538676b3b2637263b372653251325386a38576b3b26372636532b3875386a8b576b3b873b5638063b832653261326032) = box12112_29_gram528_run64 :=
  run_from_eq row12112Orientation.signs 32 53 0x654154314321431054ba51ba4296b1a443b2b4326451425140316480431054bab563845343b2b372a152b4324251403143105496b2637263a25343b2b37251324251403143105386a3b576b3b563b263726343b2b3726532b13251324251403154969586538676b3b263726343b2b37265325132425154969586538676b3b2637263b372653251325386a38576b3b26372636532b3875386a8b576b3b873b5638063b832653261326032 box12112_29_gram528_run0_eq (run_from_eq row12112Orientation.signs 32 21 0x654154314321431054ba51ba4296b1a443b2b4326451425140316480431054bab563845343b2b372a152b4324251403143105496b2637263a25343b2b37251324251403143105386a3b576b3b563b263726343b2b3726532b13251324251403154969586538676b3b263 box12112_29_gram528_run32_eq (box12112_29_gram528_run64_eq))

def box12112_29_gram528 : Tree 12 := .close 85 0x654154314321431054ba51ba4296b1a443b2b4326451425140316480431054bab563845343b2b372a152b4324251403143105496b2637263a25343b2b37251324251403143105386a3b576b3b563b263726343b2b3726532b13251324251403154969586538676b3b263726343b2b37265325132425154969586538676b3b2637263b372653251325386a38576b3b26372636532b3875386a8b576b3b873b5638063b832653261326032
private theorem box12112_29_gram528_checked : box12112_29_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram527_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram528_run (by decide +kernel)

private def box12112_29_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram527_right.bind (run row12112Orientation.signs 27 0x5132325151ba5386a1b5b1a5b563b372a1526532b1325132a2b85386a8b5b873b563b2637263b3726532538676b3b263726386326532))).map Grid.toRows)
private def box12112_29_gram529_run0 : Option (Grid 12) := box12112_29_gram529_run0Rows.map Grid.ofRows
private theorem box12112_29_gram529_run0_eq : (box12112_29_gram527_right.bind (run row12112Orientation.signs 27 0x5132325151ba5386a1b5b1a5b563b372a1526532b1325132a2b85386a8b5b873b563b2637263b3726532538676b3b263726386326532)) = box12112_29_gram529_run0 := by decide +kernel

private theorem box12112_29_gram529_run : box12112_29_gram527_right.bind (run row12112Orientation.signs 27 0x5132325151ba5386a1b5b1a5b563b372a1526532b1325132a2b85386a8b5b873b563b2637263b3726532538676b3b263726386326532) = box12112_29_gram529_run0 :=
  box12112_29_gram529_run0_eq

def box12112_29_gram529 : Tree 12 := .close 27 0x5132325151ba5386a1b5b1a5b563b372a1526532b1325132a2b85386a8b5b873b563b2637263b3726532538676b3b263726386326532
private theorem box12112_29_gram529_checked : box12112_29_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram527_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram529_run (by decide +kernel)

def box12112_29_gram527 : Tree 12 := .split 42 0xb38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b372b8326532b263b372b263b372b263b37253869286b276768372837263b16251628632653261322130 3 6 (9634827184666) box12112_29_gram528 box12112_29_gram529
private theorem box12112_29_gram527_checked : box12112_29_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram525_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram527_run box12112_29_gram527_left_eq box12112_29_gram527_right_eq box12112_29_gram528_checked box12112_29_gram529_checked

def box12112_29_gram525 : Tree 12 := .split 0 0x0 2 3 (45103512470625) box12112_29_gram526 box12112_29_gram527
private theorem box12112_29_gram525_checked : box12112_29_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram524_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram525_run box12112_29_gram525_left_eq box12112_29_gram525_right_eq box12112_29_gram526_checked box12112_29_gram527_checked

private def box12112_29_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram524_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_29_gram530_run0 : Option (Grid 12) := box12112_29_gram530_run0Rows.map Grid.ofRows
private theorem box12112_29_gram530_run0_eq : (box12112_29_gram524_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_29_gram530_run0 := by decide +kernel

private theorem box12112_29_gram530_run : box12112_29_gram524_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_29_gram530_run0 :=
  box12112_29_gram530_run0_eq

def box12112_29_gram530 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_29_gram530_checked : box12112_29_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram524_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram530_run (by decide +kernel)

def box12112_29_gram524 : Tree 12 := .split 2 0x86526532 2 8 (-96827986068340) box12112_29_gram525 box12112_29_gram530
private theorem box12112_29_gram524_checked : box12112_29_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram508_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram524_run box12112_29_gram524_left_eq box12112_29_gram524_right_eq box12112_29_gram525_checked box12112_29_gram530_checked

def box12112_29_gram508 : Tree 12 := .split 2 0x86526532 3 6 (-2111913671677) box12112_29_gram509 box12112_29_gram524
theorem box12112_29_gram508_checked : box12112_29_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram507_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram508_run box12112_29_gram508_left_eq box12112_29_gram508_right_eq box12112_29_gram509_checked box12112_29_gram524_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
