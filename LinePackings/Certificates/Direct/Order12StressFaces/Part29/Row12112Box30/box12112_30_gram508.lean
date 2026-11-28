module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram507_left.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_30_gram508_run0 : Option (Grid 12) := box12112_30_gram508_run0Rows.map Grid.ofRows
private theorem box12112_30_gram508_run0_eq : (box12112_30_gram507_left.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_30_gram508_run0 := by decide +kernel

private theorem box12112_30_gram508_run : box12112_30_gram507_left.bind (run row12112Orientation.signs 2 0x86526532) = box12112_30_gram508_run0 :=
  box12112_30_gram508_run0_eq

private def box12112_30_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram508_run0 0 0 3 6 (-1654642292265) false).map Grid.toRows)
private def box12112_30_gram508_left : Option (Grid 12) := box12112_30_gram508_leftRows.map Grid.ofRows
private theorem box12112_30_gram508_left_eq : splitChild? row12112Orientation.signs box12112_30_gram508_run0 0 0 3 6 (-1654642292265) false = box12112_30_gram508_left := by decide +kernel

private def box12112_30_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram508_run0 0 0 3 6 (-1654642292265) true).map Grid.toRows)
private def box12112_30_gram508_right : Option (Grid 12) := box12112_30_gram508_rightRows.map Grid.ofRows
private theorem box12112_30_gram508_right_eq : splitChild? row12112Orientation.signs box12112_30_gram508_run0 0 0 3 6 (-1654642292265) true = box12112_30_gram508_right := by decide +kernel

private def box12112_30_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram508_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_30_gram509_run0 : Option (Grid 12) := box12112_30_gram509_run0Rows.map Grid.ofRows
private theorem box12112_30_gram509_run0_eq : (box12112_30_gram508_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_30_gram509_run0 := by decide +kernel

private theorem box12112_30_gram509_run : box12112_30_gram508_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_30_gram509_run0 :=
  box12112_30_gram509_run0_eq

private def box12112_30_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram509_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram509_left : Option (Grid 12) := box12112_30_gram509_leftRows.map Grid.ofRows
private theorem box12112_30_gram509_left_eq : splitChild? row12112Orientation.signs box12112_30_gram509_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram509_left := by decide +kernel

private def box12112_30_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram509_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram509_right : Option (Grid 12) := box12112_30_gram509_rightRows.map Grid.ofRows
private theorem box12112_30_gram509_right_eq : splitChild? row12112Orientation.signs box12112_30_gram509_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram509_right := by decide +kernel

private theorem box12112_30_gram510_run : box12112_30_gram509_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram509_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram509_left

private def box12112_30_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram509_left 0 0 2 3 (45618446920480) false).map Grid.toRows)
private def box12112_30_gram510_left : Option (Grid 12) := box12112_30_gram510_leftRows.map Grid.ofRows
private theorem box12112_30_gram510_left_eq : splitChild? row12112Orientation.signs box12112_30_gram509_left 0 0 2 3 (45618446920480) false = box12112_30_gram510_left := by decide +kernel

private def box12112_30_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram509_left 0 0 2 3 (45618446920480) true).map Grid.toRows)
private def box12112_30_gram510_right : Option (Grid 12) := box12112_30_gram510_rightRows.map Grid.ofRows
private theorem box12112_30_gram510_right_eq : splitChild? row12112Orientation.signs box12112_30_gram509_left 0 0 2 3 (45618446920480) true = box12112_30_gram510_right := by decide +kernel

private def box12112_30_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram510_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b563b453a1826532b132513254baa2b8b3875386a8b5b873b563b263b8326532b43242514310b387549695865386b873b263b8326532513240314310b3875386b873b2635163b83265324031b3875386b873b263b372b8324381b387b873b173b863b263b37265328132b27676837283b26381635162863261322130))).map Grid.toRows)
private def box12112_30_gram511_run0 : Option (Grid 12) := box12112_30_gram511_run0Rows.map Grid.ofRows
private theorem box12112_30_gram511_run0_eq : (box12112_30_gram510_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b563b453a1826532b132513254baa2b8b3875386a8b5b873b563b263b8326532b43242514310b387549695865386b873b263b8326532513240314310b3875386b873b2635163b83265324031b3875386b873b263b372b8324381b387b873b173b863b263b37265328132b27676837283b26381635162863261322130)) = box12112_30_gram511_run0 := by decide +kernel

private def box12112_30_gram511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram511_run0.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b563b453a1826532b132513254baa2b8b3875386a8b5b873b563b263b8326532b43242514310b387549695865386b873b263b8326532513240314310))).map Grid.toRows)
private def box12112_30_gram511_run32 : Option (Grid 12) := box12112_30_gram511_run32Rows.map Grid.ofRows
private theorem box12112_30_gram511_run32_eq : (box12112_30_gram511_run0.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b563b453a1826532b132513254baa2b8b3875386a8b5b873b563b263b8326532b43242514310b387549695865386b873b263b8326532513240314310)) = box12112_30_gram511_run32 := by decide +kernel

private def box12112_30_gram511_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram511_run32.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_30_gram511_run64 : Option (Grid 12) := box12112_30_gram511_run64Rows.map Grid.ofRows
private theorem box12112_30_gram511_run64_eq : (box12112_30_gram511_run32.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_30_gram511_run64 := by decide +kernel

private theorem box12112_30_gram511_run : box12112_30_gram510_left.bind (run row12112Orientation.signs 65 0x51baa1b8b1a4b563b453a1826532b132513254baa2b8b3875386a8b5b873b563b263b8326532b43242514310b387549695865386b873b263b8326532513240314310b3875386b873b2635163b83265324031b3875386b873b263b372b8324381b387b873b173b863b263b37265328132b27676837283b26381635162863261322130) = box12112_30_gram511_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0x51baa1b8b1a4b563b453a1826532b132513254baa2b8b3875386a8b5b873b563b263b8326532b43242514310b387549695865386b873b263b8326532513240314310b3875386b873b2635163b83265324031b3875386b873b263b372b8324381b387b873b173b863b263b37265328132b27676837283b26381635162863261322130 box12112_30_gram511_run0_eq (run_from_eq row12112Orientation.signs 32 1 0x51baa1b8b1a4b563b453a1826532b132513254baa2b8b3875386a8b5b873b563b263b8326532b43242514310b387549695865386b873b263b8326532513240314310 box12112_30_gram511_run32_eq (box12112_30_gram511_run64_eq))

def box12112_30_gram511 : Tree 12 := .close 65 0x51baa1b8b1a4b563b453a1826532b132513254baa2b8b3875386a8b5b873b563b263b8326532b43242514310b387549695865386b873b263b8326532513240314310b3875386b873b2635163b83265324031b3875386b873b263b372b8324381b387b873b173b863b263b37265328132b27676837283b26381635162863261322130
private theorem box12112_30_gram511_checked : box12112_30_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram510_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram511_run (by decide +kernel)

private def box12112_30_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram510_right.bind (run row12112Orientation.signs 9 0xb276b1657683728381635162863261322130))).map Grid.toRows)
private def box12112_30_gram512_run0 : Option (Grid 12) := box12112_30_gram512_run0Rows.map Grid.ofRows
private theorem box12112_30_gram512_run0_eq : (box12112_30_gram510_right.bind (run row12112Orientation.signs 9 0xb276b1657683728381635162863261322130)) = box12112_30_gram512_run0 := by decide +kernel

private theorem box12112_30_gram512_run : box12112_30_gram510_right.bind (run row12112Orientation.signs 9 0xb276b1657683728381635162863261322130) = box12112_30_gram512_run0 :=
  box12112_30_gram512_run0_eq

private def box12112_30_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram512_run0 0 0 3 6 (-13386241291612) false).map Grid.toRows)
private def box12112_30_gram512_left : Option (Grid 12) := box12112_30_gram512_leftRows.map Grid.ofRows
private theorem box12112_30_gram512_left_eq : splitChild? row12112Orientation.signs box12112_30_gram512_run0 0 0 3 6 (-13386241291612) false = box12112_30_gram512_left := by decide +kernel

private def box12112_30_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram512_run0 0 0 3 6 (-13386241291612) true).map Grid.toRows)
private def box12112_30_gram512_right : Option (Grid 12) := box12112_30_gram512_rightRows.map Grid.ofRows
private theorem box12112_30_gram512_right_eq : splitChild? row12112Orientation.signs box12112_30_gram512_run0 0 0 3 6 (-13386241291612) true = box12112_30_gram512_right := by decide +kernel

private def box12112_30_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram512_left.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_30_gram513_run0 : Option (Grid 12) := box12112_30_gram513_run0Rows.map Grid.ofRows
private theorem box12112_30_gram513_run0_eq : (box12112_30_gram512_left.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_30_gram513_run0 := by decide +kernel

private theorem box12112_30_gram513_run : box12112_30_gram512_left.bind (run row12112Orientation.signs 2 0xb263b372) = box12112_30_gram513_run0 :=
  box12112_30_gram513_run0_eq

private def box12112_30_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram513_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram513_left : Option (Grid 12) := box12112_30_gram513_leftRows.map Grid.ofRows
private theorem box12112_30_gram513_left_eq : splitChild? row12112Orientation.signs box12112_30_gram513_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram513_left := by decide +kernel

private def box12112_30_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram513_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram513_right : Option (Grid 12) := box12112_30_gram513_rightRows.map Grid.ofRows
private theorem box12112_30_gram513_right_eq : splitChild? row12112Orientation.signs box12112_30_gram513_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram513_right := by decide +kernel

private def box12112_30_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram513_left.bind (run row12112Orientation.signs 4 0xb263b372b263b372))).map Grid.toRows)
private def box12112_30_gram514_run0 : Option (Grid 12) := box12112_30_gram514_run0Rows.map Grid.ofRows
private theorem box12112_30_gram514_run0_eq : (box12112_30_gram513_left.bind (run row12112Orientation.signs 4 0xb263b372b263b372)) = box12112_30_gram514_run0 := by decide +kernel

private theorem box12112_30_gram514_run : box12112_30_gram513_left.bind (run row12112Orientation.signs 4 0xb263b372b263b372) = box12112_30_gram514_run0 :=
  box12112_30_gram514_run0_eq

private def box12112_30_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram514_run0 0 0 2 3 (53489484403919) false).map Grid.toRows)
private def box12112_30_gram514_left : Option (Grid 12) := box12112_30_gram514_leftRows.map Grid.ofRows
private theorem box12112_30_gram514_left_eq : splitChild? row12112Orientation.signs box12112_30_gram514_run0 0 0 2 3 (53489484403919) false = box12112_30_gram514_left := by decide +kernel

private def box12112_30_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram514_run0 0 0 2 3 (53489484403919) true).map Grid.toRows)
private def box12112_30_gram514_right : Option (Grid 12) := box12112_30_gram514_rightRows.map Grid.ofRows
private theorem box12112_30_gram514_right_eq : splitChild? row12112Orientation.signs box12112_30_gram514_run0 0 0 2 3 (53489484403919) true = box12112_30_gram514_right := by decide +kernel

private def box12112_30_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram514_left.bind (run row12112Orientation.signs 6 0x819484619182813261322130))).map Grid.toRows)
private def box12112_30_gram515_run0 : Option (Grid 12) := box12112_30_gram515_run0Rows.map Grid.ofRows
private theorem box12112_30_gram515_run0_eq : (box12112_30_gram514_left.bind (run row12112Orientation.signs 6 0x819484619182813261322130)) = box12112_30_gram515_run0 := by decide +kernel

private theorem box12112_30_gram515_run : box12112_30_gram514_left.bind (run row12112Orientation.signs 6 0x819484619182813261322130) = box12112_30_gram515_run0 :=
  box12112_30_gram515_run0_eq

def box12112_30_gram515 : Tree 12 := .close 6 0x819484619182813261322130
private theorem box12112_30_gram515_checked : box12112_30_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram514_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram515_run (by decide +kernel)

private def box12112_30_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram514_right.bind (run row12112Orientation.signs 18 0xb1a5a194b5639182b372b1726532b1327132513292867283b2635382b372863281322130))).map Grid.toRows)
private def box12112_30_gram516_run0 : Option (Grid 12) := box12112_30_gram516_run0Rows.map Grid.ofRows
private theorem box12112_30_gram516_run0_eq : (box12112_30_gram514_right.bind (run row12112Orientation.signs 18 0xb1a5a194b5639182b372b1726532b1327132513292867283b2635382b372863281322130)) = box12112_30_gram516_run0 := by decide +kernel

private theorem box12112_30_gram516_run : box12112_30_gram514_right.bind (run row12112Orientation.signs 18 0xb1a5a194b5639182b372b1726532b1327132513292867283b2635382b372863281322130) = box12112_30_gram516_run0 :=
  box12112_30_gram516_run0_eq

def box12112_30_gram516 : Tree 12 := .close 18 0xb1a5a194b5639182b372b1726532b1327132513292867283b2635382b372863281322130
private theorem box12112_30_gram516_checked : box12112_30_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram514_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram516_run (by decide +kernel)

def box12112_30_gram514 : Tree 12 := .split 4 0xb263b372b263b372 2 3 (53489484403919) box12112_30_gram515 box12112_30_gram516
private theorem box12112_30_gram514_checked : box12112_30_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram513_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram514_run box12112_30_gram514_left_eq box12112_30_gram514_right_eq box12112_30_gram515_checked box12112_30_gram516_checked

private def box12112_30_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram513_right.bind (run row12112Orientation.signs 32 0xa2b8b387a285b873b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387b873b863b3726532728353828632))).map Grid.toRows)
private def box12112_30_gram517_run0 : Option (Grid 12) := box12112_30_gram517_run0Rows.map Grid.ofRows
private theorem box12112_30_gram517_run0_eq : (box12112_30_gram513_right.bind (run row12112Orientation.signs 32 0xa2b8b387a285b873b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387b873b863b3726532728353828632)) = box12112_30_gram517_run0 := by decide +kernel

private def box12112_30_gram517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram517_run0.bind (run row12112Orientation.signs 10 0xa2b8b387a285b873b832b387a8b5b873b563b263))).map Grid.toRows)
private def box12112_30_gram517_run32 : Option (Grid 12) := box12112_30_gram517_run32Rows.map Grid.ofRows
private theorem box12112_30_gram517_run32_eq : (box12112_30_gram517_run0.bind (run row12112Orientation.signs 10 0xa2b8b387a285b873b832b387a8b5b873b563b263)) = box12112_30_gram517_run32 := by decide +kernel

private theorem box12112_30_gram517_run : box12112_30_gram513_right.bind (run row12112Orientation.signs 42 0xa2b8b387a285b873b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387b873b863b3726532728353828632) = box12112_30_gram517_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xa2b8b387a285b873b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387b873b863b3726532728353828632 box12112_30_gram517_run0_eq (box12112_30_gram517_run32_eq)

private def box12112_30_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram517_run32 0 0 2 3 (53489484403919) false).map Grid.toRows)
private def box12112_30_gram517_left : Option (Grid 12) := box12112_30_gram517_leftRows.map Grid.ofRows
private theorem box12112_30_gram517_left_eq : splitChild? row12112Orientation.signs box12112_30_gram517_run32 0 0 2 3 (53489484403919) false = box12112_30_gram517_left := by decide +kernel

private def box12112_30_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram517_run32 0 0 2 3 (53489484403919) true).map Grid.toRows)
private def box12112_30_gram517_right : Option (Grid 12) := box12112_30_gram517_rightRows.map Grid.ofRows
private theorem box12112_30_gram517_right_eq : splitChild? row12112Orientation.signs box12112_30_gram517_run32 0 0 2 3 (53489484403919) true = box12112_30_gram517_right := by decide +kernel

private def box12112_30_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram517_left.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b1a55182a152b832b132813251322130))).map Grid.toRows)
private def box12112_30_gram518_run0 : Option (Grid 12) := box12112_30_gram518_run0Rows.map Grid.ofRows
private theorem box12112_30_gram518_run0_eq : (box12112_30_gram517_left.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b1a55182a152b832b132813251322130)) = box12112_30_gram518_run0 := by decide +kernel

private theorem box12112_30_gram518_run : box12112_30_gram517_left.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b1a55182a152b832b132813251322130) = box12112_30_gram518_run0 :=
  box12112_30_gram518_run0_eq

def box12112_30_gram518 : Tree 12 := .close 11 0x51baa1b8a8b5b1a55182a152b832b132813251322130
private theorem box12112_30_gram518_checked : box12112_30_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram517_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram518_run (by decide +kernel)

private def box12112_30_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram517_right.bind (run row12112Orientation.signs 13 0x825151baa1b5b1a5b56353825182a1526532b132813251322130))).map Grid.toRows)
private def box12112_30_gram519_run0 : Option (Grid 12) := box12112_30_gram519_run0Rows.map Grid.ofRows
private theorem box12112_30_gram519_run0_eq : (box12112_30_gram517_right.bind (run row12112Orientation.signs 13 0x825151baa1b5b1a5b56353825182a1526532b132813251322130)) = box12112_30_gram519_run0 := by decide +kernel

private theorem box12112_30_gram519_run : box12112_30_gram517_right.bind (run row12112Orientation.signs 13 0x825151baa1b5b1a5b56353825182a1526532b132813251322130) = box12112_30_gram519_run0 :=
  box12112_30_gram519_run0_eq

def box12112_30_gram519 : Tree 12 := .close 13 0x825151baa1b5b1a5b56353825182a1526532b132813251322130
private theorem box12112_30_gram519_checked : box12112_30_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram517_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram519_run (by decide +kernel)

def box12112_30_gram517 : Tree 12 := .split 42 0xa2b8b387a285b873b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387b873b863b3726532728353828632 2 3 (53489484403919) box12112_30_gram518 box12112_30_gram519
private theorem box12112_30_gram517_checked : box12112_30_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram513_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram517_run box12112_30_gram517_left_eq box12112_30_gram517_right_eq box12112_30_gram518_checked box12112_30_gram519_checked

def box12112_30_gram513 : Tree 12 := .split 2 0xb263b372 2 8 (-108467895340889) box12112_30_gram514 box12112_30_gram517
private theorem box12112_30_gram513_checked : box12112_30_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram512_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram513_run box12112_30_gram513_left_eq box12112_30_gram513_right_eq box12112_30_gram514_checked box12112_30_gram517_checked

private def box12112_30_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram512_right.bind (run row12112Orientation.signs 24 0xb2637263b37276b3b2637263b3726532513276b3b2637263b37276b3b263b372b263b372b263b372b2638163b3726132))).map Grid.toRows)
private def box12112_30_gram520_run0 : Option (Grid 12) := box12112_30_gram520_run0Rows.map Grid.ofRows
private theorem box12112_30_gram520_run0_eq : (box12112_30_gram512_right.bind (run row12112Orientation.signs 24 0xb2637263b37276b3b2637263b3726532513276b3b2637263b37276b3b263b372b263b372b263b372b2638163b3726132)) = box12112_30_gram520_run0 := by decide +kernel

private theorem box12112_30_gram520_run : box12112_30_gram512_right.bind (run row12112Orientation.signs 24 0xb2637263b37276b3b2637263b3726532513276b3b2637263b37276b3b263b372b263b372b263b372b2638163b3726132) = box12112_30_gram520_run0 :=
  box12112_30_gram520_run0_eq

private def box12112_30_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram520_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram520_left : Option (Grid 12) := box12112_30_gram520_leftRows.map Grid.ofRows
private theorem box12112_30_gram520_left_eq : splitChild? row12112Orientation.signs box12112_30_gram520_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram520_left := by decide +kernel

private def box12112_30_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram520_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram520_right : Option (Grid 12) := box12112_30_gram520_rightRows.map Grid.ofRows
private theorem box12112_30_gram520_right_eq : splitChild? row12112Orientation.signs box12112_30_gram520_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram520_right := by decide +kernel

private def box12112_30_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram520_left.bind (run row12112Orientation.signs 15 0xa285a8b5b873b563b263b372b263b372b832b263b372a265653272835382))).map Grid.toRows)
private def box12112_30_gram521_run0 : Option (Grid 12) := box12112_30_gram521_run0Rows.map Grid.ofRows
private theorem box12112_30_gram521_run0_eq : (box12112_30_gram520_left.bind (run row12112Orientation.signs 15 0xa285a8b5b873b563b263b372b263b372b832b263b372a265653272835382)) = box12112_30_gram521_run0 := by decide +kernel

private theorem box12112_30_gram521_run : box12112_30_gram520_left.bind (run row12112Orientation.signs 15 0xa285a8b5b873b563b263b372b263b372b832b263b372a265653272835382) = box12112_30_gram521_run0 :=
  box12112_30_gram521_run0_eq

private def box12112_30_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram521_run0 0 0 2 3 (53489484403919) false).map Grid.toRows)
private def box12112_30_gram521_left : Option (Grid 12) := box12112_30_gram521_leftRows.map Grid.ofRows
private theorem box12112_30_gram521_left_eq : splitChild? row12112Orientation.signs box12112_30_gram521_run0 0 0 2 3 (53489484403919) false = box12112_30_gram521_left := by decide +kernel

private def box12112_30_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram521_run0 0 0 2 3 (53489484403919) true).map Grid.toRows)
private def box12112_30_gram521_right : Option (Grid 12) := box12112_30_gram521_rightRows.map Grid.ofRows
private theorem box12112_30_gram521_right_eq : splitChild? row12112Orientation.signs box12112_30_gram521_run0 0 0 2 3 (53489484403919) true = box12112_30_gram521_right := by decide +kernel

private def box12112_30_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram521_left.bind (run row12112Orientation.signs 11 0x51bab1a5b56353825182a1526532b132813251322130))).map Grid.toRows)
private def box12112_30_gram522_run0 : Option (Grid 12) := box12112_30_gram522_run0Rows.map Grid.ofRows
private theorem box12112_30_gram522_run0_eq : (box12112_30_gram521_left.bind (run row12112Orientation.signs 11 0x51bab1a5b56353825182a1526532b132813251322130)) = box12112_30_gram522_run0 := by decide +kernel

private theorem box12112_30_gram522_run : box12112_30_gram521_left.bind (run row12112Orientation.signs 11 0x51bab1a5b56353825182a1526532b132813251322130) = box12112_30_gram522_run0 :=
  box12112_30_gram522_run0_eq

def box12112_30_gram522 : Tree 12 := .close 11 0x51bab1a5b56353825182a1526532b132813251322130
private theorem box12112_30_gram522_checked : box12112_30_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram521_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram522_run (by decide +kernel)

private def box12112_30_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram521_right.bind (run row12112Orientation.signs 25 0x918491838453815284615461532151bab1a5a194b563538291825182b3729362a15286326532b13281326132513292712130))).map Grid.toRows)
private def box12112_30_gram523_run0 : Option (Grid 12) := box12112_30_gram523_run0Rows.map Grid.ofRows
private theorem box12112_30_gram523_run0_eq : (box12112_30_gram521_right.bind (run row12112Orientation.signs 25 0x918491838453815284615461532151bab1a5a194b563538291825182b3729362a15286326532b13281326132513292712130)) = box12112_30_gram523_run0 := by decide +kernel

private theorem box12112_30_gram523_run : box12112_30_gram521_right.bind (run row12112Orientation.signs 25 0x918491838453815284615461532151bab1a5a194b563538291825182b3729362a15286326532b13281326132513292712130) = box12112_30_gram523_run0 :=
  box12112_30_gram523_run0_eq

def box12112_30_gram523 : Tree 12 := .close 25 0x918491838453815284615461532151bab1a5a194b563538291825182b3729362a15286326532b13281326132513292712130
private theorem box12112_30_gram523_checked : box12112_30_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram521_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram523_run (by decide +kernel)

def box12112_30_gram521 : Tree 12 := .split 15 0xa285a8b5b873b563b263b372b263b372b832b263b372a265653272835382 2 3 (53489484403919) box12112_30_gram522 box12112_30_gram523
private theorem box12112_30_gram521_checked : box12112_30_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram520_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram521_run box12112_30_gram521_left_eq box12112_30_gram521_right_eq box12112_30_gram522_checked box12112_30_gram523_checked

private def box12112_30_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram520_right.bind (run row12112Orientation.signs 32 0x8462845254b154616451825142514231431051baa1b8a8b5b1a5b873b56343b2a152b8326532b132513242514031a2b8b387549695865386a8b5b873b863b563b26343b2653251324251b3875496958653864285b873b26365825182b372b83286328132))).map Grid.toRows)
private def box12112_30_gram524_run0 : Option (Grid 12) := box12112_30_gram524_run0Rows.map Grid.ofRows
private theorem box12112_30_gram524_run0_eq : (box12112_30_gram520_right.bind (run row12112Orientation.signs 32 0x8462845254b154616451825142514231431051baa1b8a8b5b1a5b873b56343b2a152b8326532b132513242514031a2b8b387549695865386a8b5b873b863b563b26343b2653251324251b3875496958653864285b873b26365825182b372b83286328132)) = box12112_30_gram524_run0 := by decide +kernel

private def box12112_30_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram524_run0.bind (run row12112Orientation.signs 18 0x8462845254b154616451825142514231431051baa1b8a8b5b1a5b873b56343b2a152b832))).map Grid.toRows)
private def box12112_30_gram524_run32 : Option (Grid 12) := box12112_30_gram524_run32Rows.map Grid.ofRows
private theorem box12112_30_gram524_run32_eq : (box12112_30_gram524_run0.bind (run row12112Orientation.signs 18 0x8462845254b154616451825142514231431051baa1b8a8b5b1a5b873b56343b2a152b832)) = box12112_30_gram524_run32 := by decide +kernel

private theorem box12112_30_gram524_run : box12112_30_gram520_right.bind (run row12112Orientation.signs 50 0x8462845254b154616451825142514231431051baa1b8a8b5b1a5b873b56343b2a152b8326532b132513242514031a2b8b387549695865386a8b5b873b863b563b26343b2653251324251b3875496958653864285b873b26365825182b372b83286328132) = box12112_30_gram524_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x8462845254b154616451825142514231431051baa1b8a8b5b1a5b873b56343b2a152b8326532b132513242514031a2b8b387549695865386a8b5b873b863b563b26343b2653251324251b3875496958653864285b873b26365825182b372b83286328132 box12112_30_gram524_run0_eq (box12112_30_gram524_run32_eq)

def box12112_30_gram524 : Tree 12 := .close 50 0x8462845254b154616451825142514231431051baa1b8a8b5b1a5b873b56343b2a152b8326532b132513242514031a2b8b387549695865386a8b5b873b863b563b26343b2653251324251b3875496958653864285b873b26365825182b372b83286328132
private theorem box12112_30_gram524_checked : box12112_30_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram520_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram524_run (by decide +kernel)

def box12112_30_gram520 : Tree 12 := .split 24 0xb2637263b37276b3b2637263b3726532513276b3b2637263b37276b3b263b372b263b372b263b372b2638163b3726132 2 8 (-108467895340889) box12112_30_gram521 box12112_30_gram524
private theorem box12112_30_gram520_checked : box12112_30_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram512_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram520_run box12112_30_gram520_left_eq box12112_30_gram520_right_eq box12112_30_gram521_checked box12112_30_gram524_checked

def box12112_30_gram512 : Tree 12 := .split 9 0xb276b1657683728381635162863261322130 3 6 (-13386241291612) box12112_30_gram513 box12112_30_gram520
private theorem box12112_30_gram512_checked : box12112_30_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram510_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram512_run box12112_30_gram512_left_eq box12112_30_gram512_right_eq box12112_30_gram513_checked box12112_30_gram520_checked

def box12112_30_gram510 : Tree 12 := .split 0 0x0 2 3 (45618446920480) box12112_30_gram511 box12112_30_gram512
private theorem box12112_30_gram510_checked : box12112_30_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram509_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram510_run box12112_30_gram510_left_eq box12112_30_gram510_right_eq box12112_30_gram511_checked box12112_30_gram512_checked

private def box12112_30_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram509_right.bind (run row12112Orientation.signs 32 0xb194b983b873938291829362b832b1328132213032b8b387928686b382b3b283b873b263b832863232b8b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b173b8633286b376768386328652))).map Grid.toRows)
private def box12112_30_gram525_run0 : Option (Grid 12) := box12112_30_gram525_run0Rows.map Grid.ofRows
private theorem box12112_30_gram525_run0_eq : (box12112_30_gram509_right.bind (run row12112Orientation.signs 32 0xb194b983b873938291829362b832b1328132213032b8b387928686b382b3b283b873b263b832863232b8b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b173b8633286b376768386328652)) = box12112_30_gram525_run0 := by decide +kernel

private def box12112_30_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram525_run0.bind (run row12112Orientation.signs 13 0xb194b983b873938291829362b832b1328132213032b8b3879286))).map Grid.toRows)
private def box12112_30_gram525_run32 : Option (Grid 12) := box12112_30_gram525_run32Rows.map Grid.ofRows
private theorem box12112_30_gram525_run32_eq : (box12112_30_gram525_run0.bind (run row12112Orientation.signs 13 0xb194b983b873938291829362b832b1328132213032b8b3879286)) = box12112_30_gram525_run32 := by decide +kernel

private theorem box12112_30_gram525_run : box12112_30_gram509_right.bind (run row12112Orientation.signs 45 0xb194b983b873938291829362b832b1328132213032b8b387928686b382b3b283b873b263b832863232b8b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b173b8633286b376768386328652) = box12112_30_gram525_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb194b983b873938291829362b832b1328132213032b8b387928686b382b3b283b873b263b832863232b8b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b173b8633286b376768386328652 box12112_30_gram525_run0_eq (box12112_30_gram525_run32_eq)

def box12112_30_gram525 : Tree 12 := .close 45 0xb194b983b873938291829362b832b1328132213032b8b387928686b382b3b283b873b263b832863232b8b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b173b8633286b376768386328652
private theorem box12112_30_gram525_checked : box12112_30_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram509_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram525_run (by decide +kernel)

def box12112_30_gram509 : Tree 12 := .split 1 0x7263 2 8 (-97240534856991) box12112_30_gram510 box12112_30_gram525
private theorem box12112_30_gram509_checked : box12112_30_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram508_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram509_run box12112_30_gram509_left_eq box12112_30_gram509_right_eq box12112_30_gram510_checked box12112_30_gram525_checked

private def box12112_30_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram508_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_30_gram526_run0 : Option (Grid 12) := box12112_30_gram526_run0Rows.map Grid.ofRows
private theorem box12112_30_gram526_run0_eq : (box12112_30_gram508_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_30_gram526_run0 := by decide +kernel

private theorem box12112_30_gram526_run : box12112_30_gram508_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_30_gram526_run0 :=
  box12112_30_gram526_run0_eq

private def box12112_30_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram526_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram526_left : Option (Grid 12) := box12112_30_gram526_leftRows.map Grid.ofRows
private theorem box12112_30_gram526_left_eq : splitChild? row12112Orientation.signs box12112_30_gram526_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram526_left := by decide +kernel

private def box12112_30_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram526_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram526_right : Option (Grid 12) := box12112_30_gram526_rightRows.map Grid.ofRows
private theorem box12112_30_gram526_right_eq : splitChild? row12112Orientation.signs box12112_30_gram526_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram526_right := by decide +kernel

private theorem box12112_30_gram527_run : box12112_30_gram526_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram526_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram526_left

private def box12112_30_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram526_left 0 0 2 3 (45618446920480) false).map Grid.toRows)
private def box12112_30_gram527_left : Option (Grid 12) := box12112_30_gram527_leftRows.map Grid.ofRows
private theorem box12112_30_gram527_left_eq : splitChild? row12112Orientation.signs box12112_30_gram526_left 0 0 2 3 (45618446920480) false = box12112_30_gram527_left := by decide +kernel

private def box12112_30_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram526_left 0 0 2 3 (45618446920480) true).map Grid.toRows)
private def box12112_30_gram527_right : Option (Grid 12) := box12112_30_gram527_rightRows.map Grid.ofRows
private theorem box12112_30_gram527_right_eq : splitChild? row12112Orientation.signs box12112_30_gram526_left 0 0 2 3 (45618446920480) true = box12112_30_gram527_right := by decide +kernel

private def box12112_30_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram527_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b563b832b1325132b3875386a186a8b5b873b563b2635163a653653281325132a3b7b3875386b873b173b863b372b27676837283726381638632653261322130))).map Grid.toRows)
private def box12112_30_gram528_run0 : Option (Grid 12) := box12112_30_gram528_run0Rows.map Grid.ofRows
private theorem box12112_30_gram528_run0_eq : (box12112_30_gram527_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b563b832b1325132b3875386a186a8b5b873b563b2635163a653653281325132a3b7b3875386b873b173b863b372b27676837283726381638632653261322130)) = box12112_30_gram528_run0 := by decide +kernel

private def box12112_30_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram528_run0.bind (run row12112Orientation.signs 4 0x51baa1b8b1a5b873))).map Grid.toRows)
private def box12112_30_gram528_run32 : Option (Grid 12) := box12112_30_gram528_run32Rows.map Grid.ofRows
private theorem box12112_30_gram528_run32_eq : (box12112_30_gram528_run0.bind (run row12112Orientation.signs 4 0x51baa1b8b1a5b873)) = box12112_30_gram528_run32 := by decide +kernel

private theorem box12112_30_gram528_run : box12112_30_gram527_left.bind (run row12112Orientation.signs 36 0x51baa1b8b1a5b873b563b832b1325132b3875386a186a8b5b873b563b2635163a653653281325132a3b7b3875386b873b173b863b372b27676837283726381638632653261322130) = box12112_30_gram528_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51baa1b8b1a5b873b563b832b1325132b3875386a186a8b5b873b563b2635163a653653281325132a3b7b3875386b873b173b863b372b27676837283726381638632653261322130 box12112_30_gram528_run0_eq (box12112_30_gram528_run32_eq)

def box12112_30_gram528 : Tree 12 := .close 36 0x51baa1b8b1a5b873b563b832b1325132b3875386a186a8b5b873b563b2635163a653653281325132a3b7b3875386b873b173b863b372b27676837283726381638632653261322130
private theorem box12112_30_gram528_checked : box12112_30_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram527_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram528_run (by decide +kernel)

private def box12112_30_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram527_right.bind (run row12112Orientation.signs 20 0xb372538676b3b873b263b3726532b263b372b2635386b376768372837263b1625162863261322130))).map Grid.toRows)
private def box12112_30_gram529_run0 : Option (Grid 12) := box12112_30_gram529_run0Rows.map Grid.ofRows
private theorem box12112_30_gram529_run0_eq : (box12112_30_gram527_right.bind (run row12112Orientation.signs 20 0xb372538676b3b873b263b3726532b263b372b2635386b376768372837263b1625162863261322130)) = box12112_30_gram529_run0 := by decide +kernel

private theorem box12112_30_gram529_run : box12112_30_gram527_right.bind (run row12112Orientation.signs 20 0xb372538676b3b873b263b3726532b263b372b2635386b376768372837263b1625162863261322130) = box12112_30_gram529_run0 :=
  box12112_30_gram529_run0_eq

private def box12112_30_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram529_run0 0 0 3 6 (10076956707081) false).map Grid.toRows)
private def box12112_30_gram529_left : Option (Grid 12) := box12112_30_gram529_leftRows.map Grid.ofRows
private theorem box12112_30_gram529_left_eq : splitChild? row12112Orientation.signs box12112_30_gram529_run0 0 0 3 6 (10076956707081) false = box12112_30_gram529_left := by decide +kernel

private def box12112_30_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram529_run0 0 0 3 6 (10076956707081) true).map Grid.toRows)
private def box12112_30_gram529_right : Option (Grid 12) := box12112_30_gram529_rightRows.map Grid.ofRows
private theorem box12112_30_gram529_right_eq : splitChild? row12112Orientation.signs box12112_30_gram529_run0 0 0 3 6 (10076956707081) true = box12112_30_gram529_right := by decide +kernel

private def box12112_30_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram529_left.bind (run row12112Orientation.signs 11 0xa285a2655386a8b5b563b372b83265325386b2638163))).map Grid.toRows)
private def box12112_30_gram530_run0 : Option (Grid 12) := box12112_30_gram530_run0Rows.map Grid.ofRows
private theorem box12112_30_gram530_run0_eq : (box12112_30_gram529_left.bind (run row12112Orientation.signs 11 0xa285a2655386a8b5b563b372b83265325386b2638163)) = box12112_30_gram530_run0 := by decide +kernel

private theorem box12112_30_gram530_run : box12112_30_gram529_left.bind (run row12112Orientation.signs 11 0xa285a2655386a8b5b563b372b83265325386b2638163) = box12112_30_gram530_run0 :=
  box12112_30_gram530_run0_eq

private def box12112_30_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram530_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram530_left : Option (Grid 12) := box12112_30_gram530_leftRows.map Grid.ofRows
private theorem box12112_30_gram530_left_eq : splitChild? row12112Orientation.signs box12112_30_gram530_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram530_left := by decide +kernel

private def box12112_30_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram530_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram530_right : Option (Grid 12) := box12112_30_gram530_rightRows.map Grid.ofRows
private theorem box12112_30_gram530_right_eq : splitChild? row12112Orientation.signs box12112_30_gram530_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram530_right := by decide +kernel

private def box12112_30_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram530_left.bind (run row12112Orientation.signs 3 0xb263b3727283))).map Grid.toRows)
private def box12112_30_gram531_run0 : Option (Grid 12) := box12112_30_gram531_run0Rows.map Grid.ofRows
private theorem box12112_30_gram531_run0_eq : (box12112_30_gram530_left.bind (run row12112Orientation.signs 3 0xb263b3727283)) = box12112_30_gram531_run0 := by decide +kernel

private theorem box12112_30_gram531_run : box12112_30_gram530_left.bind (run row12112Orientation.signs 3 0xb263b3727283) = box12112_30_gram531_run0 :=
  box12112_30_gram531_run0_eq

private def box12112_30_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram531_run0 0 0 2 3 (53489484403919) false).map Grid.toRows)
private def box12112_30_gram531_left : Option (Grid 12) := box12112_30_gram531_leftRows.map Grid.ofRows
private theorem box12112_30_gram531_left_eq : splitChild? row12112Orientation.signs box12112_30_gram531_run0 0 0 2 3 (53489484403919) false = box12112_30_gram531_left := by decide +kernel

private def box12112_30_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram531_run0 0 0 2 3 (53489484403919) true).map Grid.toRows)
private def box12112_30_gram531_right : Option (Grid 12) := box12112_30_gram531_rightRows.map Grid.ofRows
private theorem box12112_30_gram531_right_eq : splitChild? row12112Orientation.signs box12112_30_gram531_run0 0 0 2 3 (53489484403919) true = box12112_30_gram531_right := by decide +kernel

private def box12112_30_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram531_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b5635182b372a1526532b1328132713251322130))).map Grid.toRows)
private def box12112_30_gram532_run0 : Option (Grid 12) := box12112_30_gram532_run0Rows.map Grid.ofRows
private theorem box12112_30_gram532_run0_eq : (box12112_30_gram531_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b5635182b372a1526532b1328132713251322130)) = box12112_30_gram532_run0 := by decide +kernel

private theorem box12112_30_gram532_run : box12112_30_gram531_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b5635182b372a1526532b1328132713251322130) = box12112_30_gram532_run0 :=
  box12112_30_gram532_run0_eq

def box12112_30_gram532 : Tree 12 := .close 13 0x21b7b1a57283b5635182b372a1526532b1328132713251322130
private theorem box12112_30_gram532_checked : box12112_30_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram531_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram532_run (by decide +kernel)

private def box12112_30_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram531_right.bind (run row12112Orientation.signs 15 0x51baa1b5b1a5a194b563538291825182b372a1526532b132813251322130))).map Grid.toRows)
private def box12112_30_gram533_run0 : Option (Grid 12) := box12112_30_gram533_run0Rows.map Grid.ofRows
private theorem box12112_30_gram533_run0_eq : (box12112_30_gram531_right.bind (run row12112Orientation.signs 15 0x51baa1b5b1a5a194b563538291825182b372a1526532b132813251322130)) = box12112_30_gram533_run0 := by decide +kernel

private theorem box12112_30_gram533_run : box12112_30_gram531_right.bind (run row12112Orientation.signs 15 0x51baa1b5b1a5a194b563538291825182b372a1526532b132813251322130) = box12112_30_gram533_run0 :=
  box12112_30_gram533_run0_eq

def box12112_30_gram533 : Tree 12 := .close 15 0x51baa1b5b1a5a194b563538291825182b372a1526532b132813251322130
private theorem box12112_30_gram533_checked : box12112_30_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram531_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram533_run (by decide +kernel)

def box12112_30_gram531 : Tree 12 := .split 3 0xb263b3727283 2 3 (53489484403919) box12112_30_gram532 box12112_30_gram533
private theorem box12112_30_gram531_checked : box12112_30_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram530_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram531_run box12112_30_gram531_left_eq box12112_30_gram531_right_eq box12112_30_gram532_checked box12112_30_gram533_checked

private def box12112_30_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram530_right.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b873b563a1526532b1325132b3875386b83286328132))).map Grid.toRows)
private def box12112_30_gram534_run0 : Option (Grid 12) := box12112_30_gram534_run0Rows.map Grid.ofRows
private theorem box12112_30_gram534_run0_eq : (box12112_30_gram530_right.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b873b563a1526532b1325132b3875386b83286328132)) = box12112_30_gram534_run0 := by decide +kernel

private theorem box12112_30_gram534_run : box12112_30_gram530_right.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b873b563a1526532b1325132b3875386b83286328132) = box12112_30_gram534_run0 :=
  box12112_30_gram534_run0_eq

def box12112_30_gram534 : Tree 12 := .close 15 0x51baa1b8a8b5b1a5b873b563a1526532b1325132b3875386b83286328132
private theorem box12112_30_gram534_checked : box12112_30_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram530_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram534_run (by decide +kernel)

def box12112_30_gram530 : Tree 12 := .split 11 0xa285a2655386a8b5b563b372b83265325386b2638163 2 8 (-108467895340889) box12112_30_gram531 box12112_30_gram534
private theorem box12112_30_gram530_checked : box12112_30_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram529_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram530_run box12112_30_gram530_left_eq box12112_30_gram530_right_eq box12112_30_gram531_checked box12112_30_gram534_checked

private def box12112_30_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram529_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414231431042a5a25343b2b372425140315496a3b5b563b263726343b2b372a15265324251549695865386a385a285a26576b3b2637263b372653251325386a8b576b3b863b563b263726386326532))).map Grid.toRows)
private def box12112_30_gram535_run0 : Option (Grid 12) := box12112_30_gram535_run0Rows.map Grid.ofRows
private theorem box12112_30_gram535_run0_eq : (box12112_30_gram529_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414231431042a5a25343b2b372425140315496a3b5b563b263726343b2b372a15265324251549695865386a385a285a26576b3b2637263b372653251325386a8b576b3b863b563b263726386326532)) = box12112_30_gram535_run0 := by decide +kernel

private def box12112_30_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram535_run0.bind (run row12112Orientation.signs 12 0xb1a4b432b132a132a3414231431042a5a25343b2b3724251))).map Grid.toRows)
private def box12112_30_gram535_run32 : Option (Grid 12) := box12112_30_gram535_run32Rows.map Grid.ofRows
private theorem box12112_30_gram535_run32_eq : (box12112_30_gram535_run0.bind (run row12112Orientation.signs 12 0xb1a4b432b132a132a3414231431042a5a25343b2b3724251)) = box12112_30_gram535_run32 := by decide +kernel

private theorem box12112_30_gram535_run : box12112_30_gram529_right.bind (run row12112Orientation.signs 44 0xb1a4b432b132a132a3414231431042a5a25343b2b372425140315496a3b5b563b263726343b2b372a15265324251549695865386a385a285a26576b3b2637263b372653251325386a8b576b3b863b563b263726386326532) = box12112_30_gram535_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a4b432b132a132a3414231431042a5a25343b2b372425140315496a3b5b563b263726343b2b372a15265324251549695865386a385a285a26576b3b2637263b372653251325386a8b576b3b863b563b263726386326532 box12112_30_gram535_run0_eq (box12112_30_gram535_run32_eq)

def box12112_30_gram535 : Tree 12 := .close 44 0xb1a4b432b132a132a3414231431042a5a25343b2b372425140315496a3b5b563b263726343b2b372a15265324251549695865386a385a285a26576b3b2637263b372653251325386a8b576b3b863b563b263726386326532
private theorem box12112_30_gram535_checked : box12112_30_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram529_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram535_run (by decide +kernel)

def box12112_30_gram529 : Tree 12 := .split 20 0xb372538676b3b873b263b3726532b263b372b2635386b376768372837263b1625162863261322130 3 6 (10076956707081) box12112_30_gram530 box12112_30_gram535
private theorem box12112_30_gram529_checked : box12112_30_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram527_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram529_run box12112_30_gram529_left_eq box12112_30_gram529_right_eq box12112_30_gram530_checked box12112_30_gram535_checked

def box12112_30_gram527 : Tree 12 := .split 0 0x0 2 3 (45618446920480) box12112_30_gram528 box12112_30_gram529
private theorem box12112_30_gram527_checked : box12112_30_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram526_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram527_run box12112_30_gram527_left_eq box12112_30_gram527_right_eq box12112_30_gram528_checked box12112_30_gram529_checked

private def box12112_30_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram526_right.bind (run row12112Orientation.signs 8 0x76b37683863263b7b376768363828632))).map Grid.toRows)
private def box12112_30_gram536_run0 : Option (Grid 12) := box12112_30_gram536_run0Rows.map Grid.ofRows
private theorem box12112_30_gram536_run0_eq : (box12112_30_gram526_right.bind (run row12112Orientation.signs 8 0x76b37683863263b7b376768363828632)) = box12112_30_gram536_run0 := by decide +kernel

private theorem box12112_30_gram536_run : box12112_30_gram526_right.bind (run row12112Orientation.signs 8 0x76b37683863263b7b376768363828632) = box12112_30_gram536_run0 :=
  box12112_30_gram536_run0_eq

def box12112_30_gram536 : Tree 12 := .close 8 0x76b37683863263b7b376768363828632
private theorem box12112_30_gram536_checked : box12112_30_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram526_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram536_run (by decide +kernel)

def box12112_30_gram526 : Tree 12 := .split 2 0x86526532 2 8 (-97240534856991) box12112_30_gram527 box12112_30_gram536
private theorem box12112_30_gram526_checked : box12112_30_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram508_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram526_run box12112_30_gram526_left_eq box12112_30_gram526_right_eq box12112_30_gram527_checked box12112_30_gram536_checked

def box12112_30_gram508 : Tree 12 := .split 2 0x86526532 3 6 (-1654642292265) box12112_30_gram509 box12112_30_gram526
theorem box12112_30_gram508_checked : box12112_30_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram507_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram508_run box12112_30_gram508_left_eq box12112_30_gram508_right_eq box12112_30_gram509_checked box12112_30_gram526_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
