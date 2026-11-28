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
private def box12112_29_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram385_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_29_gram409_run0 : Option (Grid 12) := box12112_29_gram409_run0Rows.map Grid.ofRows
private theorem box12112_29_gram409_run0_eq : (box12112_29_gram385_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_29_gram409_run0 := by decide +kernel

private theorem box12112_29_gram409_run : box12112_29_gram385_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_29_gram409_run0 :=
  box12112_29_gram409_run0_eq

private def box12112_29_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram409_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram409_left : Option (Grid 12) := box12112_29_gram409_leftRows.map Grid.ofRows
private theorem box12112_29_gram409_left_eq : splitChild? row12112Orientation.signs box12112_29_gram409_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram409_left := by decide +kernel

private def box12112_29_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram409_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram409_right : Option (Grid 12) := box12112_29_gram409_rightRows.map Grid.ofRows
private theorem box12112_29_gram409_right_eq : splitChild? row12112Orientation.signs box12112_29_gram409_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram409_right := by decide +kernel

private theorem box12112_29_gram410_run : box12112_29_gram409_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram409_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram409_left

private def box12112_29_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram409_left 0 0 2 3 (45103512470625) false).map Grid.toRows)
private def box12112_29_gram410_left : Option (Grid 12) := box12112_29_gram410_leftRows.map Grid.ofRows
private theorem box12112_29_gram410_left_eq : splitChild? row12112Orientation.signs box12112_29_gram409_left 0 0 2 3 (45103512470625) false = box12112_29_gram410_left := by decide +kernel

private def box12112_29_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram409_left 0 0 2 3 (45103512470625) true).map Grid.toRows)
private def box12112_29_gram410_right : Option (Grid 12) := box12112_29_gram410_rightRows.map Grid.ofRows
private theorem box12112_29_gram410_right_eq : splitChild? row12112Orientation.signs box12112_29_gram409_left 0 0 2 3 (45103512470625) true = box12112_29_gram410_right := by decide +kernel

private def box12112_29_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram410_left.bind (run row12112Orientation.signs 32 0xb387b873b263b8324031b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372438142989283b173b263b372936281329286b27676837283816353825162863261322130))).map Grid.toRows)
private def box12112_29_gram411_run0 : Option (Grid 12) := box12112_29_gram411_run0Rows.map Grid.ofRows
private theorem box12112_29_gram411_run0_eq : (box12112_29_gram410_left.bind (run row12112Orientation.signs 32 0xb387b873b263b8324031b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372438142989283b173b263b372936281329286b27676837283816353825162863261322130)) = box12112_29_gram411_run0 := by decide +kernel

private def box12112_29_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram411_run0.bind (run row12112Orientation.signs 24 0xb387b873b263b8324031b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263))).map Grid.toRows)
private def box12112_29_gram411_run32 : Option (Grid 12) := box12112_29_gram411_run32Rows.map Grid.ofRows
private theorem box12112_29_gram411_run32_eq : (box12112_29_gram411_run0.bind (run row12112Orientation.signs 24 0xb387b873b263b8324031b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263)) = box12112_29_gram411_run32 := by decide +kernel

private theorem box12112_29_gram411_run : box12112_29_gram410_left.bind (run row12112Orientation.signs 56 0xb387b873b263b8324031b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372438142989283b173b263b372936281329286b27676837283816353825162863261322130) = box12112_29_gram411_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xb387b873b263b8324031b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372438142989283b173b263b372936281329286b27676837283816353825162863261322130 box12112_29_gram411_run0_eq (box12112_29_gram411_run32_eq)

private def box12112_29_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram411_run32 0 0 3 6 (-37352136240708) false).map Grid.toRows)
private def box12112_29_gram411_left : Option (Grid 12) := box12112_29_gram411_leftRows.map Grid.ofRows
private theorem box12112_29_gram411_left_eq : splitChild? row12112Orientation.signs box12112_29_gram411_run32 0 0 3 6 (-37352136240708) false = box12112_29_gram411_left := by decide +kernel

private def box12112_29_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram411_run32 0 0 3 6 (-37352136240708) true).map Grid.toRows)
private def box12112_29_gram411_right : Option (Grid 12) := box12112_29_gram411_rightRows.map Grid.ofRows
private theorem box12112_29_gram411_right_eq : splitChild? row12112Orientation.signs box12112_29_gram411_run32 0 0 3 6 (-37352136240708) true = box12112_29_gram411_right := by decide +kernel

private def box12112_29_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram411_left.bind (run row12112Orientation.signs 32 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b53254bab387538676b3b8738673b263b832b5326532b4325132425154bab387538676b3b8738673b263b832b5326532b43251324251431054bab387538676b3b8738673b2635163b832b5326532b432513242514031431054bab387538676b3b8738673b263b832b5326532b432513240314310b387538676b3b8738673b2635163b832653240314310b387538676b3b8738673b263b832653240314310b387538676b3b8738673b263b83240314310b38776b3b873b263b8326532613240314310))).map Grid.toRows)
private def box12112_29_gram412_run0 : Option (Grid 12) := box12112_29_gram412_run0Rows.map Grid.ofRows
private theorem box12112_29_gram412_run0_eq : (box12112_29_gram411_left.bind (run row12112Orientation.signs 32 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b53254bab387538676b3b8738673b263b832b5326532b4325132425154bab387538676b3b8738673b263b832b5326532b43251324251431054bab387538676b3b8738673b2635163b832b5326532b432513242514031431054bab387538676b3b8738673b263b832b5326532b432513240314310b387538676b3b8738673b2635163b832653240314310b387538676b3b8738673b263b832653240314310b387538676b3b8738673b263b83240314310b38776b3b873b263b8326532613240314310)) = box12112_29_gram412_run0 := by decide +kernel

private def box12112_29_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram412_run0.bind (run row12112Orientation.signs 32 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b53254bab387538676b3b8738673b263b832b5326532b4325132425154bab387538676b3b8738673b263b832b5326532b43251324251431054bab387538676b3b8738673b2635163b832b5326532b432513242514031431054bab387538676b3b8738673b263b832b5326532b432513240314310b387538676b3b8738673b2635163))).map Grid.toRows)
private def box12112_29_gram412_run32 : Option (Grid 12) := box12112_29_gram412_run32Rows.map Grid.ofRows
private theorem box12112_29_gram412_run32_eq : (box12112_29_gram412_run0.bind (run row12112Orientation.signs 32 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b53254bab387538676b3b8738673b263b832b5326532b4325132425154bab387538676b3b8738673b263b832b5326532b43251324251431054bab387538676b3b8738673b2635163b832b5326532b432513242514031431054bab387538676b3b8738673b263b832b5326532b432513240314310b387538676b3b8738673b2635163)) = box12112_29_gram412_run32 := by decide +kernel

private def box12112_29_gram412_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram412_run32.bind (run row12112Orientation.signs 32 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b53254bab387538676b3b8738673b263b832b5326532b4325132425154bab387538676b3b8738673b263b832b5326532b43251324251431054bab387538676b3b873))).map Grid.toRows)
private def box12112_29_gram412_run64 : Option (Grid 12) := box12112_29_gram412_run64Rows.map Grid.ofRows
private theorem box12112_29_gram412_run64_eq : (box12112_29_gram412_run32.bind (run row12112Orientation.signs 32 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b53254bab387538676b3b8738673b263b832b5326532b4325132425154bab387538676b3b8738673b263b832b5326532b43251324251431054bab387538676b3b873)) = box12112_29_gram412_run64 := by decide +kernel

private def box12112_29_gram412_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram412_run64.bind (run row12112Orientation.signs 32 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b532))).map Grid.toRows)
private def box12112_29_gram412_run96 : Option (Grid 12) := box12112_29_gram412_run96Rows.map Grid.ofRows
private theorem box12112_29_gram412_run96_eq : (box12112_29_gram412_run64.bind (run row12112Orientation.signs 32 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b532)) = box12112_29_gram412_run96 := by decide +kernel

private def box12112_29_gram412_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram412_run96.bind (run row12112Orientation.signs 16 0x4263645343b2b43242314031431054bab38742969286b8738673b263b4536453))).map Grid.toRows)
private def box12112_29_gram412_run128 : Option (Grid 12) := box12112_29_gram412_run128Rows.map Grid.ofRows
private theorem box12112_29_gram412_run128_eq : (box12112_29_gram412_run96.bind (run row12112Orientation.signs 16 0x4263645343b2b43242314031431054bab38742969286b8738673b263b4536453)) = box12112_29_gram412_run128 := by decide +kernel

private theorem box12112_29_gram412_run : box12112_29_gram411_left.bind (run row12112Orientation.signs 144 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b53254bab387538676b3b8738673b263b832b5326532b4325132425154bab387538676b3b8738673b263b832b5326532b43251324251431054bab387538676b3b8738673b2635163b832b5326532b432513242514031431054bab387538676b3b8738673b263b832b5326532b432513240314310b387538676b3b8738673b2635163b832653240314310b387538676b3b8738673b263b832653240314310b387538676b3b8738673b263b83240314310b38776b3b873b263b8326532613240314310) = box12112_29_gram412_run128 :=
  run_from_eq row12112Orientation.signs 32 112 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b53254bab387538676b3b8738673b263b832b5326532b4325132425154bab387538676b3b8738673b263b832b5326532b43251324251431054bab387538676b3b8738673b2635163b832b5326532b432513242514031431054bab387538676b3b8738673b263b832b5326532b432513240314310b387538676b3b8738673b2635163b832653240314310b387538676b3b8738673b263b832653240314310b387538676b3b8738673b263b83240314310b38776b3b873b263b8326532613240314310 box12112_29_gram412_run0_eq (run_from_eq row12112Orientation.signs 32 80 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b53254bab387538676b3b8738673b263b832b5326532b4325132425154bab387538676b3b8738673b263b832b5326532b43251324251431054bab387538676b3b8738673b2635163b832b5326532b432513242514031431054bab387538676b3b8738673b263b832b5326532b432513240314310b387538676b3b8738673b2635163 box12112_29_gram412_run32_eq (run_from_eq row12112Orientation.signs 32 48 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b53254bab387538676b3b8738673b263b832b5326532b4325132425154bab387538676b3b8738673b263b832b5326532b43251324251431054bab387538676b3b873 box12112_29_gram412_run64_eq (run_from_eq row12112Orientation.signs 32 16 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b532 box12112_29_gram412_run96_eq (box12112_29_gram412_run128_eq))))

private def box12112_29_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram412_run128 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram412_left : Option (Grid 12) := box12112_29_gram412_leftRows.map Grid.ofRows
private theorem box12112_29_gram412_left_eq : splitChild? row12112Orientation.signs box12112_29_gram412_run128 0 0 2 8 (-108078129635757) false = box12112_29_gram412_left := by decide +kernel

private def box12112_29_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram412_run128 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram412_right : Option (Grid 12) := box12112_29_gram412_rightRows.map Grid.ofRows
private theorem box12112_29_gram412_right_eq : splitChild? row12112Orientation.signs box12112_29_gram412_run128 0 0 2 8 (-108078129635757) true = box12112_29_gram412_right := by decide +kernel

private def box12112_29_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram412_left.bind (run row12112Orientation.signs 5 0x63426432634142314310))).map Grid.toRows)
private def box12112_29_gram413_run0 : Option (Grid 12) := box12112_29_gram413_run0Rows.map Grid.ofRows
private theorem box12112_29_gram413_run0_eq : (box12112_29_gram412_left.bind (run row12112Orientation.signs 5 0x63426432634142314310)) = box12112_29_gram413_run0 := by decide +kernel

private theorem box12112_29_gram413_run : box12112_29_gram412_left.bind (run row12112Orientation.signs 5 0x63426432634142314310) = box12112_29_gram413_run0 :=
  box12112_29_gram413_run0_eq

def box12112_29_gram413 : Tree 12 := .close 5 0x63426432634142314310
private theorem box12112_29_gram413_checked : box12112_29_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram412_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram413_run (by decide +kernel)

private def box12112_29_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram412_right.bind (run row12112Orientation.signs 5 0x63426432634142314310))).map Grid.toRows)
private def box12112_29_gram414_run0 : Option (Grid 12) := box12112_29_gram414_run0Rows.map Grid.ofRows
private theorem box12112_29_gram414_run0_eq : (box12112_29_gram412_right.bind (run row12112Orientation.signs 5 0x63426432634142314310)) = box12112_29_gram414_run0 := by decide +kernel

private theorem box12112_29_gram414_run : box12112_29_gram412_right.bind (run row12112Orientation.signs 5 0x63426432634142314310) = box12112_29_gram414_run0 :=
  box12112_29_gram414_run0_eq

def box12112_29_gram414 : Tree 12 := .close 5 0x63426432634142314310
private theorem box12112_29_gram414_checked : box12112_29_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram412_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram414_run (by decide +kernel)

def box12112_29_gram412 : Tree 12 := .split 144 0x4263645343b2b43242314031431054bab38742969286b8738673b263b453645343b2b832b5324231403154bab38742965386928643b576b3b8738673b263b453645343b2b832b5326532425154bab387538676b3b8738673b263b453b832b53254bab387538676b3b8738673b263b832b5326532b4325132425154bab387538676b3b8738673b263b832b5326532b43251324251431054bab387538676b3b8738673b2635163b832b5326532b432513242514031431054bab387538676b3b8738673b263b832b5326532b432513240314310b387538676b3b8738673b2635163b832653240314310b387538676b3b8738673b263b832653240314310b387538676b3b8738673b263b83240314310b38776b3b873b263b8326532613240314310 2 8 (-108078129635757) box12112_29_gram413 box12112_29_gram414
private theorem box12112_29_gram412_checked : box12112_29_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram411_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram412_run box12112_29_gram412_left_eq box12112_29_gram412_right_eq box12112_29_gram413_checked box12112_29_gram414_checked

private def box12112_29_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram411_right.bind (run row12112Orientation.signs 32 0x543151baa1b85386b1a486b3b873b45343b2a182b832b5326532b1324251431054bab3875386a8b5a28586b3a2b3b873b563b2635163b453b832b532653254baa3b8a3b7b3875386a8b5b8738673b563b263b8326532b432513240314310b387538676b3b873b863b263516386326532613240314310))).map Grid.toRows)
private def box12112_29_gram415_run0 : Option (Grid 12) := box12112_29_gram415_run0Rows.map Grid.ofRows
private theorem box12112_29_gram415_run0_eq : (box12112_29_gram411_right.bind (run row12112Orientation.signs 32 0x543151baa1b85386b1a486b3b873b45343b2a182b832b5326532b1324251431054bab3875386a8b5a28586b3a2b3b873b563b2635163b453b832b532653254baa3b8a3b7b3875386a8b5b8738673b563b263b8326532b432513240314310b387538676b3b873b863b263516386326532613240314310)) = box12112_29_gram415_run0 := by decide +kernel

private def box12112_29_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram415_run0.bind (run row12112Orientation.signs 27 0x543151baa1b85386b1a486b3b873b45343b2a182b832b5326532b1324251431054bab3875386a8b5a28586b3a2b3b873b563b2635163))).map Grid.toRows)
private def box12112_29_gram415_run32 : Option (Grid 12) := box12112_29_gram415_run32Rows.map Grid.ofRows
private theorem box12112_29_gram415_run32_eq : (box12112_29_gram415_run0.bind (run row12112Orientation.signs 27 0x543151baa1b85386b1a486b3b873b45343b2a182b832b5326532b1324251431054bab3875386a8b5a28586b3a2b3b873b563b2635163)) = box12112_29_gram415_run32 := by decide +kernel

private theorem box12112_29_gram415_run : box12112_29_gram411_right.bind (run row12112Orientation.signs 59 0x543151baa1b85386b1a486b3b873b45343b2a182b832b5326532b1324251431054bab3875386a8b5a28586b3a2b3b873b563b2635163b453b832b532653254baa3b8a3b7b3875386a8b5b8738673b563b263b8326532b432513240314310b387538676b3b873b863b263516386326532613240314310) = box12112_29_gram415_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x543151baa1b85386b1a486b3b873b45343b2a182b832b5326532b1324251431054bab3875386a8b5a28586b3a2b3b873b563b2635163b453b832b532653254baa3b8a3b7b3875386a8b5b8738673b563b263b8326532b432513240314310b387538676b3b873b863b263516386326532613240314310 box12112_29_gram415_run0_eq (box12112_29_gram415_run32_eq)

def box12112_29_gram415 : Tree 12 := .close 59 0x543151baa1b85386b1a486b3b873b45343b2a182b832b5326532b1324251431054bab3875386a8b5a28586b3a2b3b873b563b2635163b453b832b532653254baa3b8a3b7b3875386a8b5b8738673b563b263b8326532b432513240314310b387538676b3b873b863b263516386326532613240314310
private theorem box12112_29_gram415_checked : box12112_29_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram411_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram415_run (by decide +kernel)

def box12112_29_gram411 : Tree 12 := .split 56 0xb387b873b263b8324031b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372438142989283b173b263b372936281329286b27676837283816353825162863261322130 3 6 (-37352136240708) box12112_29_gram412 box12112_29_gram415
private theorem box12112_29_gram411_checked : box12112_29_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram410_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram411_run box12112_29_gram411_left_eq box12112_29_gram411_right_eq box12112_29_gram412_checked box12112_29_gram415_checked

private def box12112_29_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram410_right.bind (run row12112Orientation.signs 6 0x815251325382516261322130))).map Grid.toRows)
private def box12112_29_gram416_run0 : Option (Grid 12) := box12112_29_gram416_run0Rows.map Grid.ofRows
private theorem box12112_29_gram416_run0_eq : (box12112_29_gram410_right.bind (run row12112Orientation.signs 6 0x815251325382516261322130)) = box12112_29_gram416_run0 := by decide +kernel

private theorem box12112_29_gram416_run : box12112_29_gram410_right.bind (run row12112Orientation.signs 6 0x815251325382516261322130) = box12112_29_gram416_run0 :=
  box12112_29_gram416_run0_eq

private def box12112_29_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram416_run0 0 0 3 6 (-37352136240708) false).map Grid.toRows)
private def box12112_29_gram416_left : Option (Grid 12) := box12112_29_gram416_leftRows.map Grid.ofRows
private theorem box12112_29_gram416_left_eq : splitChild? row12112Orientation.signs box12112_29_gram416_run0 0 0 3 6 (-37352136240708) false = box12112_29_gram416_left := by decide +kernel

private def box12112_29_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram416_run0 0 0 3 6 (-37352136240708) true).map Grid.toRows)
private def box12112_29_gram416_right : Option (Grid 12) := box12112_29_gram416_rightRows.map Grid.ofRows
private theorem box12112_29_gram416_right_eq : splitChild? row12112Orientation.signs box12112_29_gram416_run0 0 0 3 6 (-37352136240708) true = box12112_29_gram416_right := by decide +kernel

private def box12112_29_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram416_left.bind (run row12112Orientation.signs 1 0xb165))).map Grid.toRows)
private def box12112_29_gram417_run0 : Option (Grid 12) := box12112_29_gram417_run0Rows.map Grid.ofRows
private theorem box12112_29_gram417_run0_eq : (box12112_29_gram416_left.bind (run row12112Orientation.signs 1 0xb165)) = box12112_29_gram417_run0 := by decide +kernel

private theorem box12112_29_gram417_run : box12112_29_gram416_left.bind (run row12112Orientation.signs 1 0xb165) = box12112_29_gram417_run0 :=
  box12112_29_gram417_run0_eq

private def box12112_29_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram417_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram417_left : Option (Grid 12) := box12112_29_gram417_leftRows.map Grid.ofRows
private theorem box12112_29_gram417_left_eq : splitChild? row12112Orientation.signs box12112_29_gram417_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram417_left := by decide +kernel

private def box12112_29_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram417_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram417_right : Option (Grid 12) := box12112_29_gram417_rightRows.map Grid.ofRows
private theorem box12112_29_gram417_right_eq : splitChild? row12112Orientation.signs box12112_29_gram417_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram417_right := by decide +kernel

private def box12112_29_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram417_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372a194b2639182b3729286b27676837283518286328132))).map Grid.toRows)
private def box12112_29_gram418_run0 : Option (Grid 12) := box12112_29_gram418_run0Rows.map Grid.ofRows
private theorem box12112_29_gram418_run0_eq : (box12112_29_gram417_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372a194b2639182b3729286b27676837283518286328132)) = box12112_29_gram418_run0 := by decide +kernel

private theorem box12112_29_gram418_run : box12112_29_gram417_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372a194b2639182b3729286b27676837283518286328132) = box12112_29_gram418_run0 :=
  box12112_29_gram418_run0_eq

private def box12112_29_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram418_run0 0 0 2 3 (52991706374018) false).map Grid.toRows)
private def box12112_29_gram418_left : Option (Grid 12) := box12112_29_gram418_leftRows.map Grid.ofRows
private theorem box12112_29_gram418_left_eq : splitChild? row12112Orientation.signs box12112_29_gram418_run0 0 0 2 3 (52991706374018) false = box12112_29_gram418_left := by decide +kernel

private def box12112_29_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram418_run0 0 0 2 3 (52991706374018) true).map Grid.toRows)
private def box12112_29_gram418_right : Option (Grid 12) := box12112_29_gram418_rightRows.map Grid.ofRows
private theorem box12112_29_gram418_right_eq : splitChild? row12112Orientation.signs box12112_29_gram418_run0 0 0 2 3 (52991706374018) true = box12112_29_gram418_right := by decide +kernel

private def box12112_29_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram418_left.bind (run row12112Orientation.signs 6 0x819484618632813261322130))).map Grid.toRows)
private def box12112_29_gram419_run0 : Option (Grid 12) := box12112_29_gram419_run0Rows.map Grid.ofRows
private theorem box12112_29_gram419_run0_eq : (box12112_29_gram418_left.bind (run row12112Orientation.signs 6 0x819484618632813261322130)) = box12112_29_gram419_run0 := by decide +kernel

private theorem box12112_29_gram419_run : box12112_29_gram418_left.bind (run row12112Orientation.signs 6 0x819484618632813261322130) = box12112_29_gram419_run0 :=
  box12112_29_gram419_run0_eq

def box12112_29_gram419 : Tree 12 := .close 6 0x819484618632813261322130
private theorem box12112_29_gram419_checked : box12112_29_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram418_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram419_run (by decide +kernel)

private def box12112_29_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram418_right.bind (run row12112Orientation.signs 32 0xb154b5a3b4925482b972b372b172b96272b14281b27192714251a32154969286b1a5a395a194b5639563b2638692a9829582b37295629362a3526532b1327132513284919271a251a82192869186a1947283b263538291825182b37286328132713261325132a2512130))).map Grid.toRows)
private def box12112_29_gram420_run0 : Option (Grid 12) := box12112_29_gram420_run0Rows.map Grid.ofRows
private theorem box12112_29_gram420_run0_eq : (box12112_29_gram418_right.bind (run row12112Orientation.signs 32 0xb154b5a3b4925482b972b372b172b96272b14281b27192714251a32154969286b1a5a395a194b5639563b2638692a9829582b37295629362a3526532b1327132513284919271a251a82192869186a1947283b263538291825182b37286328132713261325132a2512130)) = box12112_29_gram420_run0 := by decide +kernel

private def box12112_29_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram420_run0.bind (run row12112Orientation.signs 21 0xb154b5a3b4925482b972b372b172b96272b14281b27192714251a32154969286b1a5a395a194b5639563))).map Grid.toRows)
private def box12112_29_gram420_run32 : Option (Grid 12) := box12112_29_gram420_run32Rows.map Grid.ofRows
private theorem box12112_29_gram420_run32_eq : (box12112_29_gram420_run0.bind (run row12112Orientation.signs 21 0xb154b5a3b4925482b972b372b172b96272b14281b27192714251a32154969286b1a5a395a194b5639563)) = box12112_29_gram420_run32 := by decide +kernel

private theorem box12112_29_gram420_run : box12112_29_gram418_right.bind (run row12112Orientation.signs 53 0xb154b5a3b4925482b972b372b172b96272b14281b27192714251a32154969286b1a5a395a194b5639563b2638692a9829582b37295629362a3526532b1327132513284919271a251a82192869186a1947283b263538291825182b37286328132713261325132a2512130) = box12112_29_gram420_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb154b5a3b4925482b972b372b172b96272b14281b27192714251a32154969286b1a5a395a194b5639563b2638692a9829582b37295629362a3526532b1327132513284919271a251a82192869186a1947283b263538291825182b37286328132713261325132a2512130 box12112_29_gram420_run0_eq (box12112_29_gram420_run32_eq)

def box12112_29_gram420 : Tree 12 := .close 53 0xb154b5a3b4925482b972b372b172b96272b14281b27192714251a32154969286b1a5a395a194b5639563b2638692a9829582b37295629362a3526532b1327132513284919271a251a82192869186a1947283b263538291825182b37286328132713261325132a2512130
private theorem box12112_29_gram420_checked : box12112_29_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram418_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram420_run (by decide +kernel)

def box12112_29_gram418 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372a194b2639182b3729286b27676837283518286328132 2 3 (52991706374018) box12112_29_gram419 box12112_29_gram420
private theorem box12112_29_gram418_checked : box12112_29_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram417_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram418_run box12112_29_gram418_left_eq box12112_29_gram418_right_eq box12112_29_gram419_checked box12112_29_gram420_checked

private def box12112_29_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram417_right.bind (run row12112Orientation.signs 2 0x43818132))).map Grid.toRows)
private def box12112_29_gram421_run0 : Option (Grid 12) := box12112_29_gram421_run0Rows.map Grid.ofRows
private theorem box12112_29_gram421_run0_eq : (box12112_29_gram417_right.bind (run row12112Orientation.signs 2 0x43818132)) = box12112_29_gram421_run0 := by decide +kernel

private theorem box12112_29_gram421_run : box12112_29_gram417_right.bind (run row12112Orientation.signs 2 0x43818132) = box12112_29_gram421_run0 :=
  box12112_29_gram421_run0_eq

private def box12112_29_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram421_run0 0 0 2 3 (52991706374018) false).map Grid.toRows)
private def box12112_29_gram421_left : Option (Grid 12) := box12112_29_gram421_leftRows.map Grid.ofRows
private theorem box12112_29_gram421_left_eq : splitChild? row12112Orientation.signs box12112_29_gram421_run0 0 0 2 3 (52991706374018) false = box12112_29_gram421_left := by decide +kernel

private def box12112_29_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram421_run0 0 0 2 3 (52991706374018) true).map Grid.toRows)
private def box12112_29_gram421_right : Option (Grid 12) := box12112_29_gram421_rightRows.map Grid.ofRows
private theorem box12112_29_gram421_right_eq : splitChild? row12112Orientation.signs box12112_29_gram421_run0 0 0 2 3 (52991706374018) true = box12112_29_gram421_right := by decide +kernel

private def box12112_29_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram421_left.bind (run row12112Orientation.signs 14 0x61949184648384539182438184614310538286328132613240312130))).map Grid.toRows)
private def box12112_29_gram422_run0 : Option (Grid 12) := box12112_29_gram422_run0Rows.map Grid.ofRows
private theorem box12112_29_gram422_run0_eq : (box12112_29_gram421_left.bind (run row12112Orientation.signs 14 0x61949184648384539182438184614310538286328132613240312130)) = box12112_29_gram422_run0 := by decide +kernel

private theorem box12112_29_gram422_run : box12112_29_gram421_left.bind (run row12112Orientation.signs 14 0x61949184648384539182438184614310538286328132613240312130) = box12112_29_gram422_run0 :=
  box12112_29_gram422_run0_eq

def box12112_29_gram422 : Tree 12 := .close 14 0x61949184648384539182438184614310538286328132613240312130
private theorem box12112_29_gram422_checked : box12112_29_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram421_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram422_run (by decide +kernel)

private def box12112_29_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram421_right.bind (run row12112Orientation.signs 13 0x9184845391824381846143109286538286328132613240312130))).map Grid.toRows)
private def box12112_29_gram423_run0 : Option (Grid 12) := box12112_29_gram423_run0Rows.map Grid.ofRows
private theorem box12112_29_gram423_run0_eq : (box12112_29_gram421_right.bind (run row12112Orientation.signs 13 0x9184845391824381846143109286538286328132613240312130)) = box12112_29_gram423_run0 := by decide +kernel

private theorem box12112_29_gram423_run : box12112_29_gram421_right.bind (run row12112Orientation.signs 13 0x9184845391824381846143109286538286328132613240312130) = box12112_29_gram423_run0 :=
  box12112_29_gram423_run0_eq

def box12112_29_gram423 : Tree 12 := .close 13 0x9184845391824381846143109286538286328132613240312130
private theorem box12112_29_gram423_checked : box12112_29_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram423_run (by decide +kernel)

def box12112_29_gram421 : Tree 12 := .split 2 0x43818132 2 3 (52991706374018) box12112_29_gram422 box12112_29_gram423
private theorem box12112_29_gram421_checked : box12112_29_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram417_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram421_run box12112_29_gram421_left_eq box12112_29_gram421_right_eq box12112_29_gram422_checked box12112_29_gram423_checked

def box12112_29_gram417 : Tree 12 := .split 1 0xb165 2 8 (-108078129635757) box12112_29_gram418 box12112_29_gram421
private theorem box12112_29_gram417_checked : box12112_29_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram416_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram417_run box12112_29_gram417_left_eq box12112_29_gram417_right_eq box12112_29_gram418_checked box12112_29_gram421_checked

private def box12112_29_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram416_right.bind (run row12112Orientation.signs 4 0xb376b16576838632))).map Grid.toRows)
private def box12112_29_gram424_run0 : Option (Grid 12) := box12112_29_gram424_run0Rows.map Grid.ofRows
private theorem box12112_29_gram424_run0_eq : (box12112_29_gram416_right.bind (run row12112Orientation.signs 4 0xb376b16576838632)) = box12112_29_gram424_run0 := by decide +kernel

private theorem box12112_29_gram424_run : box12112_29_gram416_right.bind (run row12112Orientation.signs 4 0xb376b16576838632) = box12112_29_gram424_run0 :=
  box12112_29_gram424_run0_eq

private def box12112_29_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram424_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram424_left : Option (Grid 12) := box12112_29_gram424_leftRows.map Grid.ofRows
private theorem box12112_29_gram424_left_eq : splitChild? row12112Orientation.signs box12112_29_gram424_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram424_left := by decide +kernel

private def box12112_29_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram424_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram424_right : Option (Grid 12) := box12112_29_gram424_rightRows.map Grid.ofRows
private theorem box12112_29_gram424_right_eq : splitChild? row12112Orientation.signs box12112_29_gram424_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram424_right := by decide +kernel

private def box12112_29_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram424_left.bind (run row12112Orientation.signs 8 0xb263b372b263b37292867283b2638632))).map Grid.toRows)
private def box12112_29_gram425_run0 : Option (Grid 12) := box12112_29_gram425_run0Rows.map Grid.ofRows
private theorem box12112_29_gram425_run0_eq : (box12112_29_gram424_left.bind (run row12112Orientation.signs 8 0xb263b372b263b37292867283b2638632)) = box12112_29_gram425_run0 := by decide +kernel

private theorem box12112_29_gram425_run : box12112_29_gram424_left.bind (run row12112Orientation.signs 8 0xb263b372b263b37292867283b2638632) = box12112_29_gram425_run0 :=
  box12112_29_gram425_run0_eq

private def box12112_29_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram425_run0 0 0 2 3 (52991706374018) false).map Grid.toRows)
private def box12112_29_gram425_left : Option (Grid 12) := box12112_29_gram425_leftRows.map Grid.ofRows
private theorem box12112_29_gram425_left_eq : splitChild? row12112Orientation.signs box12112_29_gram425_run0 0 0 2 3 (52991706374018) false = box12112_29_gram425_left := by decide +kernel

private def box12112_29_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram425_run0 0 0 2 3 (52991706374018) true).map Grid.toRows)
private def box12112_29_gram425_right : Option (Grid 12) := box12112_29_gram425_rightRows.map Grid.ofRows
private theorem box12112_29_gram425_right_eq : splitChild? row12112Orientation.signs box12112_29_gram425_run0 0 0 2 3 (52991706374018) true = box12112_29_gram425_right := by decide +kernel

private def box12112_29_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram425_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130))).map Grid.toRows)
private def box12112_29_gram426_run0 : Option (Grid 12) := box12112_29_gram426_run0Rows.map Grid.ofRows
private theorem box12112_29_gram426_run0_eq : (box12112_29_gram425_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130)) = box12112_29_gram426_run0 := by decide +kernel

private theorem box12112_29_gram426_run : box12112_29_gram425_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130) = box12112_29_gram426_run0 :=
  box12112_29_gram426_run0_eq

def box12112_29_gram426 : Tree 12 := .close 7 0x8194918284618632813261322130
private theorem box12112_29_gram426_checked : box12112_29_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram425_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram426_run (by decide +kernel)

private def box12112_29_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram425_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563a9829182b372b1726532713251329271a2519286a1947283b263538291825182b37286328132713251322130))).map Grid.toRows)
private def box12112_29_gram427_run0 : Option (Grid 12) := box12112_29_gram427_run0Rows.map Grid.ofRows
private theorem box12112_29_gram427_run0_eq : (box12112_29_gram425_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563a9829182b372b1726532713251329271a2519286a1947283b263538291825182b37286328132713251322130)) = box12112_29_gram427_run0 := by decide +kernel

private theorem box12112_29_gram427_run : box12112_29_gram425_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563a9829182b372b1726532713251329271a2519286a1947283b263538291825182b37286328132713251322130) = box12112_29_gram427_run0 :=
  box12112_29_gram427_run0_eq

def box12112_29_gram427 : Tree 12 := .close 25 0xb1a5a194b563a9829182b372b1726532713251329271a2519286a1947283b263538291825182b37286328132713251322130
private theorem box12112_29_gram427_checked : box12112_29_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram425_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram427_run (by decide +kernel)

def box12112_29_gram425 : Tree 12 := .split 8 0xb263b372b263b37292867283b2638632 2 3 (52991706374018) box12112_29_gram426 box12112_29_gram427
private theorem box12112_29_gram425_checked : box12112_29_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram424_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram425_run box12112_29_gram425_left_eq box12112_29_gram425_right_eq box12112_29_gram426_checked box12112_29_gram427_checked

private def box12112_29_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram424_right.bind (run row12112Orientation.signs 3 0x403143818132))).map Grid.toRows)
private def box12112_29_gram428_run0 : Option (Grid 12) := box12112_29_gram428_run0Rows.map Grid.ofRows
private theorem box12112_29_gram428_run0_eq : (box12112_29_gram424_right.bind (run row12112Orientation.signs 3 0x403143818132)) = box12112_29_gram428_run0 := by decide +kernel

private theorem box12112_29_gram428_run : box12112_29_gram424_right.bind (run row12112Orientation.signs 3 0x403143818132) = box12112_29_gram428_run0 :=
  box12112_29_gram428_run0_eq

private def box12112_29_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram428_run0 0 0 2 3 (52991706374018) false).map Grid.toRows)
private def box12112_29_gram428_left : Option (Grid 12) := box12112_29_gram428_leftRows.map Grid.ofRows
private theorem box12112_29_gram428_left_eq : splitChild? row12112Orientation.signs box12112_29_gram428_run0 0 0 2 3 (52991706374018) false = box12112_29_gram428_left := by decide +kernel

private def box12112_29_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram428_run0 0 0 2 3 (52991706374018) true).map Grid.toRows)
private def box12112_29_gram428_right : Option (Grid 12) := box12112_29_gram428_rightRows.map Grid.ofRows
private theorem box12112_29_gram428_right_eq : splitChild? row12112Orientation.signs box12112_29_gram428_run0 0 0 2 3 (52991706374018) true = box12112_29_gram428_right := by decide +kernel

private def box12112_29_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram428_left.bind (run row12112Orientation.signs 13 0x6194918464834381846184535382918286328132613221304310))).map Grid.toRows)
private def box12112_29_gram429_run0 : Option (Grid 12) := box12112_29_gram429_run0Rows.map Grid.ofRows
private theorem box12112_29_gram429_run0_eq : (box12112_29_gram428_left.bind (run row12112Orientation.signs 13 0x6194918464834381846184535382918286328132613221304310)) = box12112_29_gram429_run0 := by decide +kernel

private theorem box12112_29_gram429_run : box12112_29_gram428_left.bind (run row12112Orientation.signs 13 0x6194918464834381846184535382918286328132613221304310) = box12112_29_gram429_run0 :=
  box12112_29_gram429_run0_eq

def box12112_29_gram429 : Tree 12 := .close 13 0x6194918464834381846184535382918286328132613221304310
private theorem box12112_29_gram429_checked : box12112_29_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram428_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram429_run (by decide +kernel)

private def box12112_29_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram428_right.bind (run row12112Orientation.signs 17 0x91848453918243818461648092868453538286328132613280326032403121304310))).map Grid.toRows)
private def box12112_29_gram430_run0 : Option (Grid 12) := box12112_29_gram430_run0Rows.map Grid.ofRows
private theorem box12112_29_gram430_run0_eq : (box12112_29_gram428_right.bind (run row12112Orientation.signs 17 0x91848453918243818461648092868453538286328132613280326032403121304310)) = box12112_29_gram430_run0 := by decide +kernel

private theorem box12112_29_gram430_run : box12112_29_gram428_right.bind (run row12112Orientation.signs 17 0x91848453918243818461648092868453538286328132613280326032403121304310) = box12112_29_gram430_run0 :=
  box12112_29_gram430_run0_eq

def box12112_29_gram430 : Tree 12 := .close 17 0x91848453918243818461648092868453538286328132613280326032403121304310
private theorem box12112_29_gram430_checked : box12112_29_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram428_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram430_run (by decide +kernel)

def box12112_29_gram428 : Tree 12 := .split 3 0x403143818132 2 3 (52991706374018) box12112_29_gram429 box12112_29_gram430
private theorem box12112_29_gram428_checked : box12112_29_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram424_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram428_run box12112_29_gram428_left_eq box12112_29_gram428_right_eq box12112_29_gram429_checked box12112_29_gram430_checked

def box12112_29_gram424 : Tree 12 := .split 4 0xb376b16576838632 2 8 (-108078129635757) box12112_29_gram425 box12112_29_gram428
private theorem box12112_29_gram424_checked : box12112_29_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram416_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram424_run box12112_29_gram424_left_eq box12112_29_gram424_right_eq box12112_29_gram425_checked box12112_29_gram428_checked

def box12112_29_gram416 : Tree 12 := .split 6 0x815251325382516261322130 3 6 (-37352136240708) box12112_29_gram417 box12112_29_gram424
private theorem box12112_29_gram416_checked : box12112_29_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram410_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram416_run box12112_29_gram416_left_eq box12112_29_gram416_right_eq box12112_29_gram417_checked box12112_29_gram424_checked

def box12112_29_gram410 : Tree 12 := .split 0 0x0 2 3 (45103512470625) box12112_29_gram411 box12112_29_gram416
private theorem box12112_29_gram410_checked : box12112_29_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram409_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram410_run box12112_29_gram410_left_eq box12112_29_gram410_right_eq box12112_29_gram411_checked box12112_29_gram416_checked

private def box12112_29_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram409_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_29_gram431_run0 : Option (Grid 12) := box12112_29_gram431_run0Rows.map Grid.ofRows
private theorem box12112_29_gram431_run0_eq : (box12112_29_gram409_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_29_gram431_run0 := by decide +kernel

private theorem box12112_29_gram431_run : box12112_29_gram409_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_29_gram431_run0 :=
  box12112_29_gram431_run0_eq

private def box12112_29_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram431_run0 0 0 2 3 (45103512470625) false).map Grid.toRows)
private def box12112_29_gram431_left : Option (Grid 12) := box12112_29_gram431_leftRows.map Grid.ofRows
private theorem box12112_29_gram431_left_eq : splitChild? row12112Orientation.signs box12112_29_gram431_run0 0 0 2 3 (45103512470625) false = box12112_29_gram431_left := by decide +kernel

private def box12112_29_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram431_run0 0 0 2 3 (45103512470625) true).map Grid.toRows)
private def box12112_29_gram431_right : Option (Grid 12) := box12112_29_gram431_rightRows.map Grid.ofRows
private theorem box12112_29_gram431_right_eq : splitChild? row12112Orientation.signs box12112_29_gram431_run0 0 0 2 3 (45103512470625) true = box12112_29_gram431_right := by decide +kernel

private def box12112_29_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram431_left.bind (run row12112Orientation.signs 17 0x32b772b67683b273b26363b7b3877683b873b863b372863263b7b276768372838632))).map Grid.toRows)
private def box12112_29_gram432_run0 : Option (Grid 12) := box12112_29_gram432_run0Rows.map Grid.ofRows
private theorem box12112_29_gram432_run0_eq : (box12112_29_gram431_left.bind (run row12112Orientation.signs 17 0x32b772b67683b273b26363b7b3877683b873b863b372863263b7b276768372838632)) = box12112_29_gram432_run0 := by decide +kernel

private theorem box12112_29_gram432_run : box12112_29_gram431_left.bind (run row12112Orientation.signs 17 0x32b772b67683b273b26363b7b3877683b873b863b372863263b7b276768372838632) = box12112_29_gram432_run0 :=
  box12112_29_gram432_run0_eq

def box12112_29_gram432 : Tree 12 := .close 17 0x32b772b67683b273b26363b7b3877683b873b863b372863263b7b276768372838632
private theorem box12112_29_gram432_checked : box12112_29_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram431_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram432_run (by decide +kernel)

private def box12112_29_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram431_right.bind (run row12112Orientation.signs 11 0x43626432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_29_gram433_run0 : Option (Grid 12) := box12112_29_gram433_run0Rows.map Grid.ofRows
private theorem box12112_29_gram433_run0_eq : (box12112_29_gram431_right.bind (run row12112Orientation.signs 11 0x43626432428184314321431042104031438181322130)) = box12112_29_gram433_run0 := by decide +kernel

private theorem box12112_29_gram433_run : box12112_29_gram431_right.bind (run row12112Orientation.signs 11 0x43626432428184314321431042104031438181322130) = box12112_29_gram433_run0 :=
  box12112_29_gram433_run0_eq

def box12112_29_gram433 : Tree 12 := .close 11 0x43626432428184314321431042104031438181322130
private theorem box12112_29_gram433_checked : box12112_29_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram431_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram433_run (by decide +kernel)

def box12112_29_gram431 : Tree 12 := .split 1 0x4285 2 3 (45103512470625) box12112_29_gram432 box12112_29_gram433
private theorem box12112_29_gram431_checked : box12112_29_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram409_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram431_run box12112_29_gram431_left_eq box12112_29_gram431_right_eq box12112_29_gram432_checked box12112_29_gram433_checked

def box12112_29_gram409 : Tree 12 := .split 3 0x865265326130 2 8 (-96827986068340) box12112_29_gram410 box12112_29_gram431
theorem box12112_29_gram409_checked : box12112_29_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram385_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram409_run box12112_29_gram409_left_eq box12112_29_gram409_right_eq box12112_29_gram410_checked box12112_29_gram431_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
