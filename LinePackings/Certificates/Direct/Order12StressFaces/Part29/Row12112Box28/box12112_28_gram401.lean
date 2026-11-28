module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram381_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_28_gram401_run0 : Option (Grid 12) := box12112_28_gram401_run0Rows.map Grid.ofRows
private theorem box12112_28_gram401_run0_eq : (box12112_28_gram381_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_28_gram401_run0 := by decide +kernel

private theorem box12112_28_gram401_run : box12112_28_gram381_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_28_gram401_run0 :=
  box12112_28_gram401_run0_eq

private def box12112_28_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram401_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram401_left : Option (Grid 12) := box12112_28_gram401_leftRows.map Grid.ofRows
private theorem box12112_28_gram401_left_eq : splitChild? row12112Orientation.signs box12112_28_gram401_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram401_left := by decide +kernel

private def box12112_28_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram401_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram401_right : Option (Grid 12) := box12112_28_gram401_rightRows.map Grid.ofRows
private theorem box12112_28_gram401_right_eq : splitChild? row12112Orientation.signs box12112_28_gram401_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram401_right := by decide +kernel

private theorem box12112_28_gram402_run : box12112_28_gram401_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram401_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram401_left

private def box12112_28_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram401_left 0 0 2 3 (44589032599919) false).map Grid.toRows)
private def box12112_28_gram402_left : Option (Grid 12) := box12112_28_gram402_leftRows.map Grid.ofRows
private theorem box12112_28_gram402_left_eq : splitChild? row12112Orientation.signs box12112_28_gram401_left 0 0 2 3 (44589032599919) false = box12112_28_gram402_left := by decide +kernel

private def box12112_28_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram401_left 0 0 2 3 (44589032599919) true).map Grid.toRows)
private def box12112_28_gram402_right : Option (Grid 12) := box12112_28_gram402_rightRows.map Grid.ofRows
private theorem box12112_28_gram402_right_eq : splitChild? row12112Orientation.signs box12112_28_gram401_left 0 0 2 3 (44589032599919) true = box12112_28_gram402_right := by decide +kernel

private def box12112_28_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram402_left.bind (run row12112Orientation.signs 32 0x54bab387b873b263b832b532b432b3874296b873b263b83264804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b372b8324031b263b372b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130))).map Grid.toRows)
private def box12112_28_gram403_run0 : Option (Grid 12) := box12112_28_gram403_run0Rows.map Grid.ofRows
private theorem box12112_28_gram403_run0_eq : (box12112_28_gram402_left.bind (run row12112Orientation.signs 32 0x54bab387b873b263b832b532b432b3874296b873b263b83264804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b372b8324031b263b372b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130)) = box12112_28_gram403_run0 := by decide +kernel

private def box12112_28_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram403_run0.bind (run row12112Orientation.signs 32 0x54bab387b873b263b832b532b432b3874296b873b263b83264804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310))).map Grid.toRows)
private def box12112_28_gram403_run32 : Option (Grid 12) := box12112_28_gram403_run32Rows.map Grid.ofRows
private theorem box12112_28_gram403_run32_eq : (box12112_28_gram403_run0.bind (run row12112Orientation.signs 32 0x54bab387b873b263b832b532b432b3874296b873b263b83264804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310)) = box12112_28_gram403_run32 := by decide +kernel

private def box12112_28_gram403_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram403_run32.bind (run row12112Orientation.signs 13 0x54bab387b873b263b832b532b432b3874296b873b263b8326480))).map Grid.toRows)
private def box12112_28_gram403_run64 : Option (Grid 12) := box12112_28_gram403_run64Rows.map Grid.ofRows
private theorem box12112_28_gram403_run64_eq : (box12112_28_gram403_run32.bind (run row12112Orientation.signs 13 0x54bab387b873b263b832b532b432b3874296b873b263b8326480)) = box12112_28_gram403_run64 := by decide +kernel

private theorem box12112_28_gram403_run : box12112_28_gram402_left.bind (run row12112Orientation.signs 77 0x54bab387b873b263b832b532b432b3874296b873b263b83264804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b372b8324031b263b372b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130) = box12112_28_gram403_run64 :=
  run_from_eq row12112Orientation.signs 32 45 0x54bab387b873b263b832b532b432b3874296b873b263b83264804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b372b8324031b263b372b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130 box12112_28_gram403_run0_eq (run_from_eq row12112Orientation.signs 32 13 0x54bab387b873b263b832b532b432b3874296b873b263b83264804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310 box12112_28_gram403_run32_eq (box12112_28_gram403_run64_eq))

private def box12112_28_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram403_run64 0 0 3 6 (-37853415446960) false).map Grid.toRows)
private def box12112_28_gram403_left : Option (Grid 12) := box12112_28_gram403_leftRows.map Grid.ofRows
private theorem box12112_28_gram403_left_eq : splitChild? row12112Orientation.signs box12112_28_gram403_run64 0 0 3 6 (-37853415446960) false = box12112_28_gram403_left := by decide +kernel

private def box12112_28_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram403_run64 0 0 3 6 (-37853415446960) true).map Grid.toRows)
private def box12112_28_gram403_right : Option (Grid 12) := box12112_28_gram403_rightRows.map Grid.ofRows
private theorem box12112_28_gram403_right_eq : splitChild? row12112Orientation.signs box12112_28_gram403_run64 0 0 3 6 (-37853415446960) true = box12112_28_gram403_right := by decide +kernel

private def box12112_28_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram403_left.bind (run row12112Orientation.signs 32 0x304143b24231b3874296928643b5b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b2635163b453b832b53265325132431054bab387538686b376b3b873b263b832b5326532b43242514031))).map Grid.toRows)
private def box12112_28_gram404_run0 : Option (Grid 12) := box12112_28_gram404_run0Rows.map Grid.ofRows
private theorem box12112_28_gram404_run0_eq : (box12112_28_gram403_left.bind (run row12112Orientation.signs 32 0x304143b24231b3874296928643b5b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b2635163b453b832b53265325132431054bab387538686b376b3b873b263b832b5326532b43242514031)) = box12112_28_gram404_run0 := by decide +kernel

private def box12112_28_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram404_run0.bind (run row12112Orientation.signs 12 0x304143b24231b3874296928643b5b8738673b263b4536453))).map Grid.toRows)
private def box12112_28_gram404_run32 : Option (Grid 12) := box12112_28_gram404_run32Rows.map Grid.ofRows
private theorem box12112_28_gram404_run32_eq : (box12112_28_gram404_run0.bind (run row12112Orientation.signs 12 0x304143b24231b3874296928643b5b8738673b263b4536453)) = box12112_28_gram404_run32 := by decide +kernel

private theorem box12112_28_gram404_run : box12112_28_gram403_left.bind (run row12112Orientation.signs 44 0x304143b24231b3874296928643b5b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b2635163b453b832b53265325132431054bab387538686b376b3b873b263b832b5326532b43242514031) = box12112_28_gram404_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x304143b24231b3874296928643b5b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b2635163b453b832b53265325132431054bab387538686b376b3b873b263b832b5326532b43242514031 box12112_28_gram404_run0_eq (box12112_28_gram404_run32_eq)

def box12112_28_gram404 : Tree 12 := .close 44 0x304143b24231b3874296928643b5b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b2635163b453b832b53265325132431054bab387538686b376b3b873b263b832b5326532b43242514031
private theorem box12112_28_gram404_checked : box12112_28_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram403_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram404_run (by decide +kernel)

private def box12112_28_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram403_right.bind (run row12112Orientation.signs 32 0x532151baa1b821b75386a8b5b1a4a15486b3b873b563b2637263b453b5326532b132513254bab387538686b376b3b873b563b263b453b832b532653254bab387538686b3b873b863b563b26386326532b4324251))).map Grid.toRows)
private def box12112_28_gram405_run0 : Option (Grid 12) := box12112_28_gram405_run0Rows.map Grid.ofRows
private theorem box12112_28_gram405_run0_eq : (box12112_28_gram403_right.bind (run row12112Orientation.signs 32 0x532151baa1b821b75386a8b5b1a4a15486b3b873b563b2637263b453b5326532b132513254bab387538686b376b3b873b563b263b453b832b532653254bab387538686b3b873b863b563b26386326532b4324251)) = box12112_28_gram405_run0 := by decide +kernel

private def box12112_28_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram405_run0.bind (run row12112Orientation.signs 10 0x532151baa1b821b75386a8b5b1a4a15486b3b873))).map Grid.toRows)
private def box12112_28_gram405_run32 : Option (Grid 12) := box12112_28_gram405_run32Rows.map Grid.ofRows
private theorem box12112_28_gram405_run32_eq : (box12112_28_gram405_run0.bind (run row12112Orientation.signs 10 0x532151baa1b821b75386a8b5b1a4a15486b3b873)) = box12112_28_gram405_run32 := by decide +kernel

private theorem box12112_28_gram405_run : box12112_28_gram403_right.bind (run row12112Orientation.signs 42 0x532151baa1b821b75386a8b5b1a4a15486b3b873b563b2637263b453b5326532b132513254bab387538686b376b3b873b563b263b453b832b532653254bab387538686b3b873b863b563b26386326532b4324251) = box12112_28_gram405_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x532151baa1b821b75386a8b5b1a4a15486b3b873b563b2637263b453b5326532b132513254bab387538686b376b3b873b563b263b453b832b532653254bab387538686b3b873b863b563b26386326532b4324251 box12112_28_gram405_run0_eq (box12112_28_gram405_run32_eq)

def box12112_28_gram405 : Tree 12 := .close 42 0x532151baa1b821b75386a8b5b1a4a15486b3b873b563b2637263b453b5326532b132513254bab387538686b376b3b873b563b263b453b832b532653254bab387538686b3b873b863b563b26386326532b4324251
private theorem box12112_28_gram405_checked : box12112_28_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram403_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram405_run (by decide +kernel)

def box12112_28_gram403 : Tree 12 := .split 77 0x54bab387b873b263b832b532b432b3874296b873b263b83264804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b372b8324031b263b372b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130 3 6 (-37853415446960) box12112_28_gram404 box12112_28_gram405
private theorem box12112_28_gram403_checked : box12112_28_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram402_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram403_run box12112_28_gram403_left_eq box12112_28_gram403_right_eq box12112_28_gram404_checked box12112_28_gram405_checked

private def box12112_28_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram402_right.bind (run row12112Orientation.signs 7 0x7283816351628632613251322130))).map Grid.toRows)
private def box12112_28_gram406_run0 : Option (Grid 12) := box12112_28_gram406_run0Rows.map Grid.ofRows
private theorem box12112_28_gram406_run0_eq : (box12112_28_gram402_right.bind (run row12112Orientation.signs 7 0x7283816351628632613251322130)) = box12112_28_gram406_run0 := by decide +kernel

private theorem box12112_28_gram406_run : box12112_28_gram402_right.bind (run row12112Orientation.signs 7 0x7283816351628632613251322130) = box12112_28_gram406_run0 :=
  box12112_28_gram406_run0_eq

private def box12112_28_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram406_run0 0 0 3 6 (-37853415446960) false).map Grid.toRows)
private def box12112_28_gram406_left : Option (Grid 12) := box12112_28_gram406_leftRows.map Grid.ofRows
private theorem box12112_28_gram406_left_eq : splitChild? row12112Orientation.signs box12112_28_gram406_run0 0 0 3 6 (-37853415446960) false = box12112_28_gram406_left := by decide +kernel

private def box12112_28_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram406_run0 0 0 3 6 (-37853415446960) true).map Grid.toRows)
private def box12112_28_gram406_right : Option (Grid 12) := box12112_28_gram406_rightRows.map Grid.ofRows
private theorem box12112_28_gram406_right_eq : splitChild? row12112Orientation.signs box12112_28_gram406_run0 0 0 3 6 (-37853415446960) true = box12112_28_gram406_right := by decide +kernel

private def box12112_28_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram406_left.bind (run row12112Orientation.signs 5 0xb1658063863261326032))).map Grid.toRows)
private def box12112_28_gram407_run0 : Option (Grid 12) := box12112_28_gram407_run0Rows.map Grid.ofRows
private theorem box12112_28_gram407_run0_eq : (box12112_28_gram406_left.bind (run row12112Orientation.signs 5 0xb1658063863261326032)) = box12112_28_gram407_run0 := by decide +kernel

private theorem box12112_28_gram407_run : box12112_28_gram406_left.bind (run row12112Orientation.signs 5 0xb1658063863261326032) = box12112_28_gram407_run0 :=
  box12112_28_gram407_run0_eq

private def box12112_28_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram407_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram407_left : Option (Grid 12) := box12112_28_gram407_leftRows.map Grid.ofRows
private theorem box12112_28_gram407_left_eq : splitChild? row12112Orientation.signs box12112_28_gram407_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram407_left := by decide +kernel

private def box12112_28_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram407_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram407_right : Option (Grid 12) := box12112_28_gram407_rightRows.map Grid.ofRows
private theorem box12112_28_gram407_right_eq : splitChild? row12112Orientation.signs box12112_28_gram407_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram407_right := by decide +kernel

private def box12112_28_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram407_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372a194b2639182b37271329286b27676837283518286328132))).map Grid.toRows)
private def box12112_28_gram408_run0 : Option (Grid 12) := box12112_28_gram408_run0Rows.map Grid.ofRows
private theorem box12112_28_gram408_run0_eq : (box12112_28_gram407_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372a194b2639182b37271329286b27676837283518286328132)) = box12112_28_gram408_run0 := by decide +kernel

private theorem box12112_28_gram408_run : box12112_28_gram407_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372a194b2639182b37271329286b27676837283518286328132) = box12112_28_gram408_run0 :=
  box12112_28_gram408_run0_eq

private def box12112_28_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram408_run0 0 0 2 3 (52494367770524) false).map Grid.toRows)
private def box12112_28_gram408_left : Option (Grid 12) := box12112_28_gram408_leftRows.map Grid.ofRows
private theorem box12112_28_gram408_left_eq : splitChild? row12112Orientation.signs box12112_28_gram408_run0 0 0 2 3 (52494367770524) false = box12112_28_gram408_left := by decide +kernel

private def box12112_28_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram408_run0 0 0 2 3 (52494367770524) true).map Grid.toRows)
private def box12112_28_gram408_right : Option (Grid 12) := box12112_28_gram408_rightRows.map Grid.ofRows
private theorem box12112_28_gram408_right_eq : splitChild? row12112Orientation.signs box12112_28_gram408_run0 0 0 2 3 (52494367770524) true = box12112_28_gram408_right := by decide +kernel

private def box12112_28_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram408_left.bind (run row12112Orientation.signs 6 0x819484618632813261322130))).map Grid.toRows)
private def box12112_28_gram409_run0 : Option (Grid 12) := box12112_28_gram409_run0Rows.map Grid.ofRows
private theorem box12112_28_gram409_run0_eq : (box12112_28_gram408_left.bind (run row12112Orientation.signs 6 0x819484618632813261322130)) = box12112_28_gram409_run0 := by decide +kernel

private theorem box12112_28_gram409_run : box12112_28_gram408_left.bind (run row12112Orientation.signs 6 0x819484618632813261322130) = box12112_28_gram409_run0 :=
  box12112_28_gram409_run0_eq

def box12112_28_gram409 : Tree 12 := .close 6 0x819484618632813261322130
private theorem box12112_28_gram409_checked : box12112_28_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram408_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram409_run (by decide +kernel)

private def box12112_28_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram408_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a982b372653271325132a251a821a1947283b2639263538291825182b3729362813251329271a2512130))).map Grid.toRows)
private def box12112_28_gram410_run0 : Option (Grid 12) := box12112_28_gram410_run0Rows.map Grid.ofRows
private theorem box12112_28_gram410_run0_eq : (box12112_28_gram408_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a982b372653271325132a251a821a1947283b2639263538291825182b3729362813251329271a2512130)) = box12112_28_gram410_run0 := by decide +kernel

private theorem box12112_28_gram410_run : box12112_28_gram408_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a982b372653271325132a251a821a1947283b2639263538291825182b3729362813251329271a2512130) = box12112_28_gram410_run0 :=
  box12112_28_gram410_run0_eq

def box12112_28_gram410 : Tree 12 := .close 26 0x21b7b1a5a194b563b263a982b372653271325132a251a821a1947283b2639263538291825182b3729362813251329271a2512130
private theorem box12112_28_gram410_checked : box12112_28_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram408_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram410_run (by decide +kernel)

def box12112_28_gram408 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372a194b2639182b37271329286b27676837283518286328132 2 3 (52494367770524) box12112_28_gram409 box12112_28_gram410
private theorem box12112_28_gram408_checked : box12112_28_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram407_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram408_run box12112_28_gram408_left_eq box12112_28_gram408_right_eq box12112_28_gram409_checked box12112_28_gram410_checked

private def box12112_28_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram407_right.bind (run row12112Orientation.signs 26 0x61944081648084534310408184534310408184534310403143104031431040314310403191824381928642855382863281328032))).map Grid.toRows)
private def box12112_28_gram411_run0 : Option (Grid 12) := box12112_28_gram411_run0Rows.map Grid.ofRows
private theorem box12112_28_gram411_run0_eq : (box12112_28_gram407_right.bind (run row12112Orientation.signs 26 0x61944081648084534310408184534310408184534310403143104031431040314310403191824381928642855382863281328032)) = box12112_28_gram411_run0 := by decide +kernel

private theorem box12112_28_gram411_run : box12112_28_gram407_right.bind (run row12112Orientation.signs 26 0x61944081648084534310408184534310408184534310403143104031431040314310403191824381928642855382863281328032) = box12112_28_gram411_run0 :=
  box12112_28_gram411_run0_eq

private def box12112_28_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram411_run0 0 0 2 3 (52494367770524) false).map Grid.toRows)
private def box12112_28_gram411_left : Option (Grid 12) := box12112_28_gram411_leftRows.map Grid.ofRows
private theorem box12112_28_gram411_left_eq : splitChild? row12112Orientation.signs box12112_28_gram411_run0 0 0 2 3 (52494367770524) false = box12112_28_gram411_left := by decide +kernel

private def box12112_28_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram411_run0 0 0 2 3 (52494367770524) true).map Grid.toRows)
private def box12112_28_gram411_right : Option (Grid 12) := box12112_28_gram411_rightRows.map Grid.ofRows
private theorem box12112_28_gram411_right_eq : splitChild? row12112Orientation.signs box12112_28_gram411_run0 0 0 2 3 (52494367770524) true = box12112_28_gram411_right := by decide +kernel

private def box12112_28_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram411_left.bind (run row12112Orientation.signs 9 0x643243814281846186418431432121304210))).map Grid.toRows)
private def box12112_28_gram412_run0 : Option (Grid 12) := box12112_28_gram412_run0Rows.map Grid.ofRows
private theorem box12112_28_gram412_run0_eq : (box12112_28_gram411_left.bind (run row12112Orientation.signs 9 0x643243814281846186418431432121304210)) = box12112_28_gram412_run0 := by decide +kernel

private theorem box12112_28_gram412_run : box12112_28_gram411_left.bind (run row12112Orientation.signs 9 0x643243814281846186418431432121304210) = box12112_28_gram412_run0 :=
  box12112_28_gram412_run0_eq

def box12112_28_gram412 : Tree 12 := .close 9 0x643243814281846186418431432121304210
private theorem box12112_28_gram412_checked : box12112_28_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram411_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram412_run (by decide +kernel)

private def box12112_28_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram411_right.bind (run row12112Orientation.signs 8 0x64324281846186418431432121304210))).map Grid.toRows)
private def box12112_28_gram413_run0 : Option (Grid 12) := box12112_28_gram413_run0Rows.map Grid.ofRows
private theorem box12112_28_gram413_run0_eq : (box12112_28_gram411_right.bind (run row12112Orientation.signs 8 0x64324281846186418431432121304210)) = box12112_28_gram413_run0 := by decide +kernel

private theorem box12112_28_gram413_run : box12112_28_gram411_right.bind (run row12112Orientation.signs 8 0x64324281846186418431432121304210) = box12112_28_gram413_run0 :=
  box12112_28_gram413_run0_eq

def box12112_28_gram413 : Tree 12 := .close 8 0x64324281846186418431432121304210
private theorem box12112_28_gram413_checked : box12112_28_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram411_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram413_run (by decide +kernel)

def box12112_28_gram411 : Tree 12 := .split 26 0x61944081648084534310408184534310408184534310403143104031431040314310403191824381928642855382863281328032 2 3 (52494367770524) box12112_28_gram412 box12112_28_gram413
private theorem box12112_28_gram411_checked : box12112_28_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram407_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram411_run box12112_28_gram411_left_eq box12112_28_gram411_right_eq box12112_28_gram412_checked box12112_28_gram413_checked

def box12112_28_gram407 : Tree 12 := .split 5 0xb1658063863261326032 2 8 (-107688636678230) box12112_28_gram408 box12112_28_gram411
private theorem box12112_28_gram407_checked : box12112_28_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram406_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram407_run box12112_28_gram407_left_eq box12112_28_gram407_right_eq box12112_28_gram408_checked box12112_28_gram411_checked

private def box12112_28_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram406_right.bind (run row12112Orientation.signs 9 0xb263b372b263b376b1657683806386326032))).map Grid.toRows)
private def box12112_28_gram414_run0 : Option (Grid 12) := box12112_28_gram414_run0Rows.map Grid.ofRows
private theorem box12112_28_gram414_run0_eq : (box12112_28_gram406_right.bind (run row12112Orientation.signs 9 0xb263b372b263b376b1657683806386326032)) = box12112_28_gram414_run0 := by decide +kernel

private theorem box12112_28_gram414_run : box12112_28_gram406_right.bind (run row12112Orientation.signs 9 0xb263b372b263b376b1657683806386326032) = box12112_28_gram414_run0 :=
  box12112_28_gram414_run0_eq

private def box12112_28_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram414_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram414_left : Option (Grid 12) := box12112_28_gram414_leftRows.map Grid.ofRows
private theorem box12112_28_gram414_left_eq : splitChild? row12112Orientation.signs box12112_28_gram414_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram414_left := by decide +kernel

private def box12112_28_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram414_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram414_right : Option (Grid 12) := box12112_28_gram414_rightRows.map Grid.ofRows
private theorem box12112_28_gram414_right_eq : splitChild? row12112Orientation.signs box12112_28_gram414_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram414_right := by decide +kernel

private def box12112_28_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram414_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b263b372))).map Grid.toRows)
private def box12112_28_gram415_run0 : Option (Grid 12) := box12112_28_gram415_run0Rows.map Grid.ofRows
private theorem box12112_28_gram415_run0_eq : (box12112_28_gram414_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b263b372)) = box12112_28_gram415_run0 := by decide +kernel

private theorem box12112_28_gram415_run : box12112_28_gram414_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b263b372) = box12112_28_gram415_run0 :=
  box12112_28_gram415_run0_eq

private def box12112_28_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram415_run0 0 0 2 3 (52494367770524) false).map Grid.toRows)
private def box12112_28_gram415_left : Option (Grid 12) := box12112_28_gram415_leftRows.map Grid.ofRows
private theorem box12112_28_gram415_left_eq : splitChild? row12112Orientation.signs box12112_28_gram415_run0 0 0 2 3 (52494367770524) false = box12112_28_gram415_left := by decide +kernel

private def box12112_28_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram415_run0 0 0 2 3 (52494367770524) true).map Grid.toRows)
private def box12112_28_gram415_right : Option (Grid 12) := box12112_28_gram415_rightRows.map Grid.ofRows
private theorem box12112_28_gram415_right_eq : splitChild? row12112Orientation.signs box12112_28_gram415_run0 0 0 2 3 (52494367770524) true = box12112_28_gram415_right := by decide +kernel

private def box12112_28_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram415_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130))).map Grid.toRows)
private def box12112_28_gram416_run0 : Option (Grid 12) := box12112_28_gram416_run0Rows.map Grid.ofRows
private theorem box12112_28_gram416_run0_eq : (box12112_28_gram415_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130)) = box12112_28_gram416_run0 := by decide +kernel

private theorem box12112_28_gram416_run : box12112_28_gram415_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130) = box12112_28_gram416_run0 :=
  box12112_28_gram416_run0_eq

def box12112_28_gram416 : Tree 12 := .close 6 0x819491828461813261322130
private theorem box12112_28_gram416_checked : box12112_28_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram415_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram416_run (by decide +kernel)

private def box12112_28_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram415_right.bind (run row12112Orientation.signs 17 0xb1a5a194b5639182b3726532b13292867283b26353825182b3728632813251322130))).map Grid.toRows)
private def box12112_28_gram417_run0 : Option (Grid 12) := box12112_28_gram417_run0Rows.map Grid.ofRows
private theorem box12112_28_gram417_run0_eq : (box12112_28_gram415_right.bind (run row12112Orientation.signs 17 0xb1a5a194b5639182b3726532b13292867283b26353825182b3728632813251322130)) = box12112_28_gram417_run0 := by decide +kernel

private theorem box12112_28_gram417_run : box12112_28_gram415_right.bind (run row12112Orientation.signs 17 0xb1a5a194b5639182b3726532b13292867283b26353825182b3728632813251322130) = box12112_28_gram417_run0 :=
  box12112_28_gram417_run0_eq

def box12112_28_gram417 : Tree 12 := .close 17 0xb1a5a194b5639182b3726532b13292867283b26353825182b3728632813251322130
private theorem box12112_28_gram417_checked : box12112_28_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram415_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram417_run (by decide +kernel)

def box12112_28_gram415 : Tree 12 := .split 9 0xb263b372b263b372b263b3727283b263b372 2 3 (52494367770524) box12112_28_gram416 box12112_28_gram417
private theorem box12112_28_gram415_checked : box12112_28_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram414_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram415_run box12112_28_gram415_left_eq box12112_28_gram415_right_eq box12112_28_gram416_checked box12112_28_gram417_checked

private def box12112_28_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram414_right.bind (run row12112Orientation.signs 32 0x6194845343b2408142516480431054bab387b873b563b2638453b832b43240814251431054bab387b873b2638453b832b432408143104210b387b873b563b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b863b2634031b387b873b863b3726532438142857283b263538291825182b372863281328032))).map Grid.toRows)
private def box12112_28_gram418_run0 : Option (Grid 12) := box12112_28_gram418_run0Rows.map Grid.ofRows
private theorem box12112_28_gram418_run0_eq : (box12112_28_gram414_right.bind (run row12112Orientation.signs 32 0x6194845343b2408142516480431054bab387b873b563b2638453b832b43240814251431054bab387b873b2638453b832b432408143104210b387b873b563b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b863b2634031b387b873b863b3726532438142857283b263538291825182b372863281328032)) = box12112_28_gram418_run0 := by decide +kernel

private def box12112_28_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram418_run0.bind (run row12112Orientation.signs 32 0x6194845343b2408142516480431054bab387b873b563b2638453b832b43240814251431054bab387b873b2638453b832b432408143104210b387b873b563b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240314310b387))).map Grid.toRows)
private def box12112_28_gram418_run32 : Option (Grid 12) := box12112_28_gram418_run32Rows.map Grid.ofRows
private theorem box12112_28_gram418_run32_eq : (box12112_28_gram418_run0.bind (run row12112Orientation.signs 32 0x6194845343b2408142516480431054bab387b873b563b2638453b832b43240814251431054bab387b873b2638453b832b432408143104210b387b873b563b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240314310b387)) = box12112_28_gram418_run32 := by decide +kernel

private def box12112_28_gram418_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram418_run32.bind (run row12112Orientation.signs 26 0x6194845343b2408142516480431054bab387b873b563b2638453b832b43240814251431054bab387b873b2638453b832b4324081))).map Grid.toRows)
private def box12112_28_gram418_run64 : Option (Grid 12) := box12112_28_gram418_run64Rows.map Grid.ofRows
private theorem box12112_28_gram418_run64_eq : (box12112_28_gram418_run32.bind (run row12112Orientation.signs 26 0x6194845343b2408142516480431054bab387b873b563b2638453b832b43240814251431054bab387b873b2638453b832b4324081)) = box12112_28_gram418_run64 := by decide +kernel

private theorem box12112_28_gram418_run : box12112_28_gram414_right.bind (run row12112Orientation.signs 90 0x6194845343b2408142516480431054bab387b873b563b2638453b832b43240814251431054bab387b873b2638453b832b432408143104210b387b873b563b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b863b2634031b387b873b863b3726532438142857283b263538291825182b372863281328032) = box12112_28_gram418_run64 :=
  run_from_eq row12112Orientation.signs 32 58 0x6194845343b2408142516480431054bab387b873b563b2638453b832b43240814251431054bab387b873b2638453b832b432408143104210b387b873b563b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b863b2634031b387b873b863b3726532438142857283b263538291825182b372863281328032 box12112_28_gram418_run0_eq (run_from_eq row12112Orientation.signs 32 26 0x6194845343b2408142516480431054bab387b873b563b2638453b832b43240814251431054bab387b873b2638453b832b432408143104210b387b873b563b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240314310b387 box12112_28_gram418_run32_eq (box12112_28_gram418_run64_eq))

private def box12112_28_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram418_run64 0 0 2 3 (52494367770524) false).map Grid.toRows)
private def box12112_28_gram418_left : Option (Grid 12) := box12112_28_gram418_leftRows.map Grid.ofRows
private theorem box12112_28_gram418_left_eq : splitChild? row12112Orientation.signs box12112_28_gram418_run64 0 0 2 3 (52494367770524) false = box12112_28_gram418_left := by decide +kernel

private def box12112_28_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram418_run64 0 0 2 3 (52494367770524) true).map Grid.toRows)
private def box12112_28_gram418_right : Option (Grid 12) := box12112_28_gram418_rightRows.map Grid.ofRows
private theorem box12112_28_gram418_right_eq : splitChild? row12112Orientation.signs box12112_28_gram418_run64 0 0 2 3 (52494367770524) true = box12112_28_gram418_right := by decide +kernel

private def box12112_28_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram418_left.bind (run row12112Orientation.signs 5 0x63416431432164802130))).map Grid.toRows)
private def box12112_28_gram419_run0 : Option (Grid 12) := box12112_28_gram419_run0Rows.map Grid.ofRows
private theorem box12112_28_gram419_run0_eq : (box12112_28_gram418_left.bind (run row12112Orientation.signs 5 0x63416431432164802130)) = box12112_28_gram419_run0 := by decide +kernel

private theorem box12112_28_gram419_run : box12112_28_gram418_left.bind (run row12112Orientation.signs 5 0x63416431432164802130) = box12112_28_gram419_run0 :=
  box12112_28_gram419_run0_eq

def box12112_28_gram419 : Tree 12 := .close 5 0x63416431432164802130
private theorem box12112_28_gram419_checked : box12112_28_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram418_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram419_run (by decide +kernel)

private def box12112_28_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram418_right.bind (run row12112Orientation.signs 5 0x63416431432164802130))).map Grid.toRows)
private def box12112_28_gram420_run0 : Option (Grid 12) := box12112_28_gram420_run0Rows.map Grid.ofRows
private theorem box12112_28_gram420_run0_eq : (box12112_28_gram418_right.bind (run row12112Orientation.signs 5 0x63416431432164802130)) = box12112_28_gram420_run0 := by decide +kernel

private theorem box12112_28_gram420_run : box12112_28_gram418_right.bind (run row12112Orientation.signs 5 0x63416431432164802130) = box12112_28_gram420_run0 :=
  box12112_28_gram420_run0_eq

def box12112_28_gram420 : Tree 12 := .close 5 0x63416431432164802130
private theorem box12112_28_gram420_checked : box12112_28_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram418_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram420_run (by decide +kernel)

def box12112_28_gram418 : Tree 12 := .split 90 0x6194845343b2408142516480431054bab387b873b563b2638453b832b43240814251431054bab387b873b2638453b832b432408143104210b387b873b563b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240814310b387b873b2638453b83240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b863b2634031b387b873b863b3726532438142857283b263538291825182b372863281328032 2 3 (52494367770524) box12112_28_gram419 box12112_28_gram420
private theorem box12112_28_gram418_checked : box12112_28_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram414_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram418_run box12112_28_gram418_left_eq box12112_28_gram418_right_eq box12112_28_gram419_checked box12112_28_gram420_checked

def box12112_28_gram414 : Tree 12 := .split 9 0xb263b372b263b376b1657683806386326032 2 8 (-107688636678230) box12112_28_gram415 box12112_28_gram418
private theorem box12112_28_gram414_checked : box12112_28_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram406_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram414_run box12112_28_gram414_left_eq box12112_28_gram414_right_eq box12112_28_gram415_checked box12112_28_gram418_checked

def box12112_28_gram406 : Tree 12 := .split 7 0x7283816351628632613251322130 3 6 (-37853415446960) box12112_28_gram407 box12112_28_gram414
private theorem box12112_28_gram406_checked : box12112_28_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram402_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram406_run box12112_28_gram406_left_eq box12112_28_gram406_right_eq box12112_28_gram407_checked box12112_28_gram414_checked

def box12112_28_gram402 : Tree 12 := .split 0 0x0 2 3 (44589032599919) box12112_28_gram403 box12112_28_gram406
private theorem box12112_28_gram402_checked : box12112_28_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram401_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram402_run box12112_28_gram402_left_eq box12112_28_gram402_right_eq box12112_28_gram403_checked box12112_28_gram406_checked

private def box12112_28_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram401_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_28_gram421_run0 : Option (Grid 12) := box12112_28_gram421_run0Rows.map Grid.ofRows
private theorem box12112_28_gram421_run0_eq : (box12112_28_gram401_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_28_gram421_run0 := by decide +kernel

private theorem box12112_28_gram421_run : box12112_28_gram401_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_28_gram421_run0 :=
  box12112_28_gram421_run0_eq

private def box12112_28_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram421_run0 0 0 2 3 (44589032599919) false).map Grid.toRows)
private def box12112_28_gram421_left : Option (Grid 12) := box12112_28_gram421_leftRows.map Grid.ofRows
private theorem box12112_28_gram421_left_eq : splitChild? row12112Orientation.signs box12112_28_gram421_run0 0 0 2 3 (44589032599919) false = box12112_28_gram421_left := by decide +kernel

private def box12112_28_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram421_run0 0 0 2 3 (44589032599919) true).map Grid.toRows)
private def box12112_28_gram421_right : Option (Grid 12) := box12112_28_gram421_rightRows.map Grid.ofRows
private theorem box12112_28_gram421_right_eq : splitChild? row12112Orientation.signs box12112_28_gram421_run0 0 0 2 3 (44589032599919) true = box12112_28_gram421_right := by decide +kernel

private def box12112_28_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram421_left.bind (run row12112Orientation.signs 17 0x32b6b386b873b273863263b7b3877683b873b863b372863263b7b276768372838632))).map Grid.toRows)
private def box12112_28_gram422_run0 : Option (Grid 12) := box12112_28_gram422_run0Rows.map Grid.ofRows
private theorem box12112_28_gram422_run0_eq : (box12112_28_gram421_left.bind (run row12112Orientation.signs 17 0x32b6b386b873b273863263b7b3877683b873b863b372863263b7b276768372838632)) = box12112_28_gram422_run0 := by decide +kernel

private theorem box12112_28_gram422_run : box12112_28_gram421_left.bind (run row12112Orientation.signs 17 0x32b6b386b873b273863263b7b3877683b873b863b372863263b7b276768372838632) = box12112_28_gram422_run0 :=
  box12112_28_gram422_run0_eq

def box12112_28_gram422 : Tree 12 := .close 17 0x32b6b386b873b273863263b7b3877683b873b863b372863263b7b276768372838632
private theorem box12112_28_gram422_checked : box12112_28_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram421_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram422_run (by decide +kernel)

private def box12112_28_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram421_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_28_gram423_run0 : Option (Grid 12) := box12112_28_gram423_run0Rows.map Grid.ofRows
private theorem box12112_28_gram423_run0_eq : (box12112_28_gram421_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_28_gram423_run0 := by decide +kernel

private theorem box12112_28_gram423_run : box12112_28_gram421_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_28_gram423_run0 :=
  box12112_28_gram423_run0_eq

def box12112_28_gram423 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_28_gram423_checked : box12112_28_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram423_run (by decide +kernel)

def box12112_28_gram421 : Tree 12 := .split 3 0x863242858652 2 3 (44589032599919) box12112_28_gram422 box12112_28_gram423
private theorem box12112_28_gram421_checked : box12112_28_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram401_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram421_run box12112_28_gram421_left_eq box12112_28_gram421_right_eq box12112_28_gram422_checked box12112_28_gram423_checked

def box12112_28_gram401 : Tree 12 := .split 3 0x865265326130 2 8 (-96415740332584) box12112_28_gram402 box12112_28_gram421
theorem box12112_28_gram401_checked : box12112_28_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram381_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram401_run box12112_28_gram401_left_eq box12112_28_gram401_right_eq box12112_28_gram402_checked box12112_28_gram421_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
