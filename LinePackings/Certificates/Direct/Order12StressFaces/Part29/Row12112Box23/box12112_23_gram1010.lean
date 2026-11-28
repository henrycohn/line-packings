module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_23_gram1010_run : box12112_23_gram990_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram990_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram990_right

private def box12112_23_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram990_right 0 0 2 3 (90138624586391) false).map Grid.toRows)
private def box12112_23_gram1010_left : Option (Grid 12) := box12112_23_gram1010_leftRows.map Grid.ofRows
private theorem box12112_23_gram1010_left_eq : splitChild? row12112Orientation.signs box12112_23_gram990_right 0 0 2 3 (90138624586391) false = box12112_23_gram1010_left := by decide +kernel

private def box12112_23_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram990_right 0 0 2 3 (90138624586391) true).map Grid.toRows)
private def box12112_23_gram1010_right : Option (Grid 12) := box12112_23_gram1010_rightRows.map Grid.ofRows
private theorem box12112_23_gram1010_right_eq : splitChild? row12112Orientation.signs box12112_23_gram990_right 0 0 2 3 (90138624586391) true = box12112_23_gram1010_right := by decide +kernel

private def box12112_23_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1010_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_23_gram1011_run0 : Option (Grid 12) := box12112_23_gram1011_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1011_run0_eq : (box12112_23_gram1010_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_23_gram1011_run0 := by decide +kernel

private theorem box12112_23_gram1011_run : box12112_23_gram1010_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_23_gram1011_run0 :=
  box12112_23_gram1011_run0_eq

private def box12112_23_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1011_run0 0 0 3 6 (160876408654127) false).map Grid.toRows)
private def box12112_23_gram1011_left : Option (Grid 12) := box12112_23_gram1011_leftRows.map Grid.ofRows
private theorem box12112_23_gram1011_left_eq : splitChild? row12112Orientation.signs box12112_23_gram1011_run0 0 0 3 6 (160876408654127) false = box12112_23_gram1011_left := by decide +kernel

private def box12112_23_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1011_run0 0 0 3 6 (160876408654127) true).map Grid.toRows)
private def box12112_23_gram1011_right : Option (Grid 12) := box12112_23_gram1011_rightRows.map Grid.ofRows
private theorem box12112_23_gram1011_right_eq : splitChild? row12112Orientation.signs box12112_23_gram1011_run0 0 0 3 6 (160876408654127) true = box12112_23_gram1011_right := by decide +kernel

private def box12112_23_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1011_left.bind (run row12112Orientation.signs 4 0xb3878673b8636130))).map Grid.toRows)
private def box12112_23_gram1012_run0 : Option (Grid 12) := box12112_23_gram1012_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1012_run0_eq : (box12112_23_gram1011_left.bind (run row12112Orientation.signs 4 0xb3878673b8636130)) = box12112_23_gram1012_run0 := by decide +kernel

private theorem box12112_23_gram1012_run : box12112_23_gram1011_left.bind (run row12112Orientation.signs 4 0xb3878673b8636130) = box12112_23_gram1012_run0 :=
  box12112_23_gram1012_run0_eq

private def box12112_23_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1012_run0 0 0 2 8 (-71586646132274) false).map Grid.toRows)
private def box12112_23_gram1012_left : Option (Grid 12) := box12112_23_gram1012_leftRows.map Grid.ofRows
private theorem box12112_23_gram1012_left_eq : splitChild? row12112Orientation.signs box12112_23_gram1012_run0 0 0 2 8 (-71586646132274) false = box12112_23_gram1012_left := by decide +kernel

private def box12112_23_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1012_run0 0 0 2 8 (-71586646132274) true).map Grid.toRows)
private def box12112_23_gram1012_right : Option (Grid 12) := box12112_23_gram1012_rightRows.map Grid.ofRows
private theorem box12112_23_gram1012_right_eq : splitChild? row12112Orientation.signs box12112_23_gram1012_run0 0 0 2 8 (-71586646132274) true = box12112_23_gram1012_right := by decide +kernel

private def box12112_23_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1012_left.bind (run row12112Orientation.signs 14 0xb263b362b387b873b263b387b873b362b387b873b263b362b2636582))).map Grid.toRows)
private def box12112_23_gram1013_run0 : Option (Grid 12) := box12112_23_gram1013_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1013_run0_eq : (box12112_23_gram1012_left.bind (run row12112Orientation.signs 14 0xb263b362b387b873b263b387b873b362b387b873b263b362b2636582)) = box12112_23_gram1013_run0 := by decide +kernel

private theorem box12112_23_gram1013_run : box12112_23_gram1012_left.bind (run row12112Orientation.signs 14 0xb263b362b387b873b263b387b873b362b387b873b263b362b2636582) = box12112_23_gram1013_run0 :=
  box12112_23_gram1013_run0_eq

private def box12112_23_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1013_run0 0 0 2 3 (58090224044426) false).map Grid.toRows)
private def box12112_23_gram1013_left : Option (Grid 12) := box12112_23_gram1013_leftRows.map Grid.ofRows
private theorem box12112_23_gram1013_left_eq : splitChild? row12112Orientation.signs box12112_23_gram1013_run0 0 0 2 3 (58090224044426) false = box12112_23_gram1013_left := by decide +kernel

private def box12112_23_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1013_run0 0 0 2 3 (58090224044426) true).map Grid.toRows)
private def box12112_23_gram1013_right : Option (Grid 12) := box12112_23_gram1013_rightRows.map Grid.ofRows
private theorem box12112_23_gram1013_right_eq : splitChild? row12112Orientation.signs box12112_23_gram1013_run0 0 0 2 3 (58090224044426) true = box12112_23_gram1013_right := by decide +kernel

private def box12112_23_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1013_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362))).map Grid.toRows)
private def box12112_23_gram1014_run0 : Option (Grid 12) := box12112_23_gram1014_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1014_run0_eq : (box12112_23_gram1013_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362)) = box12112_23_gram1014_run0 := by decide +kernel

private theorem box12112_23_gram1014_run : box12112_23_gram1013_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362) = box12112_23_gram1014_run0 :=
  box12112_23_gram1014_run0_eq

def box12112_23_gram1014 : Tree 12 := .close 8 0x32b6b283b873b362b387b873b263b362
private theorem box12112_23_gram1014_checked : box12112_23_gram1014.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1013_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1014_run (by decide +kernel)

private def box12112_23_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1013_right.bind (run row12112Orientation.signs 21 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b173b263816261322130))).map Grid.toRows)
private def box12112_23_gram1015_run0 : Option (Grid 12) := box12112_23_gram1015_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1015_run0_eq : (box12112_23_gram1013_right.bind (run row12112Orientation.signs 21 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b173b263816261322130)) = box12112_23_gram1015_run0 := by decide +kernel

private theorem box12112_23_gram1015_run : box12112_23_gram1013_right.bind (run row12112Orientation.signs 21 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b173b263816261322130) = box12112_23_gram1015_run0 :=
  box12112_23_gram1015_run0_eq

private def box12112_23_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1015_run0 0 0 3 6 (137204055970337) false).map Grid.toRows)
private def box12112_23_gram1015_left : Option (Grid 12) := box12112_23_gram1015_leftRows.map Grid.ofRows
private theorem box12112_23_gram1015_left_eq : splitChild? row12112Orientation.signs box12112_23_gram1015_run0 0 0 3 6 (137204055970337) false = box12112_23_gram1015_left := by decide +kernel

private def box12112_23_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1015_run0 0 0 3 6 (137204055970337) true).map Grid.toRows)
private def box12112_23_gram1015_right : Option (Grid 12) := box12112_23_gram1015_rightRows.map Grid.ofRows
private theorem box12112_23_gram1015_right_eq : splitChild? row12112Orientation.signs box12112_23_gram1015_run0 0 0 3 6 (137204055970337) true = box12112_23_gram1015_right := by decide +kernel

private def box12112_23_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1015_left.bind (run row12112Orientation.signs 26 0xb873b263b362b387b873b263b362b387b873b263b362b387b873b263b38751867285b87375637263b3627683b263516265326132))).map Grid.toRows)
private def box12112_23_gram1016_run0 : Option (Grid 12) := box12112_23_gram1016_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1016_run0_eq : (box12112_23_gram1015_left.bind (run row12112Orientation.signs 26 0xb873b263b362b387b873b263b362b387b873b263b362b387b873b263b38751867285b87375637263b3627683b263516265326132)) = box12112_23_gram1016_run0 := by decide +kernel

private theorem box12112_23_gram1016_run : box12112_23_gram1015_left.bind (run row12112Orientation.signs 26 0xb873b263b362b387b873b263b362b387b873b263b362b387b873b263b38751867285b87375637263b3627683b263516265326132) = box12112_23_gram1016_run0 :=
  box12112_23_gram1016_run0_eq

private def box12112_23_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1016_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram1016_left : Option (Grid 12) := box12112_23_gram1016_leftRows.map Grid.ofRows
private theorem box12112_23_gram1016_left_eq : splitChild? row12112Orientation.signs box12112_23_gram1016_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram1016_left := by decide +kernel

private def box12112_23_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1016_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram1016_right : Option (Grid 12) := box12112_23_gram1016_rightRows.map Grid.ofRows
private theorem box12112_23_gram1016_right_eq : splitChild? row12112Orientation.signs box12112_23_gram1016_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram1016_right := by decide +kernel

private def box12112_23_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1016_left.bind (run row12112Orientation.signs 3 0xb263b3727285))).map Grid.toRows)
private def box12112_23_gram1017_run0 : Option (Grid 12) := box12112_23_gram1017_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1017_run0_eq : (box12112_23_gram1016_left.bind (run row12112Orientation.signs 3 0xb263b3727285)) = box12112_23_gram1017_run0 := by decide +kernel

private theorem box12112_23_gram1017_run : box12112_23_gram1016_left.bind (run row12112Orientation.signs 3 0xb263b3727285) = box12112_23_gram1017_run0 :=
  box12112_23_gram1017_run0_eq

private def box12112_23_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1017_run0 0 0 2 3 (74114424315408) false).map Grid.toRows)
private def box12112_23_gram1017_left : Option (Grid 12) := box12112_23_gram1017_leftRows.map Grid.ofRows
private theorem box12112_23_gram1017_left_eq : splitChild? row12112Orientation.signs box12112_23_gram1017_run0 0 0 2 3 (74114424315408) false = box12112_23_gram1017_left := by decide +kernel

private def box12112_23_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1017_run0 0 0 2 3 (74114424315408) true).map Grid.toRows)
private def box12112_23_gram1017_right : Option (Grid 12) := box12112_23_gram1017_rightRows.map Grid.ofRows
private theorem box12112_23_gram1017_right_eq : splitChild? row12112Orientation.signs box12112_23_gram1017_run0 0 0 2 3 (74114424315408) true = box12112_23_gram1017_right := by decide +kernel

private def box12112_23_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1017_left.bind (run row12112Orientation.signs 4 0xb283b873b372b362))).map Grid.toRows)
private def box12112_23_gram1018_run0 : Option (Grid 12) := box12112_23_gram1018_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1018_run0_eq : (box12112_23_gram1017_left.bind (run row12112Orientation.signs 4 0xb283b873b372b362)) = box12112_23_gram1018_run0 := by decide +kernel

private theorem box12112_23_gram1018_run : box12112_23_gram1017_left.bind (run row12112Orientation.signs 4 0xb283b873b372b362) = box12112_23_gram1018_run0 :=
  box12112_23_gram1018_run0_eq

def box12112_23_gram1018 : Tree 12 := .close 4 0xb283b873b372b362
private theorem box12112_23_gram1018_checked : box12112_23_gram1018.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1017_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1018_run (by decide +kernel)

private def box12112_23_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1017_right.bind (run row12112Orientation.signs 32 0xb1a4a142a2b142b1b42142304285b1a4b263b453b582b372b172a1524031432184b0421054baa2b8a8b5b873b563b263b582b372b362b432b032403143214210b873b263b372b3624391403172b3b263b063b372b362936243919271425165217285a19471837563b26372635182b372b362936291628162b062653261325132603292712130))).map Grid.toRows)
private def box12112_23_gram1019_run0 : Option (Grid 12) := box12112_23_gram1019_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1019_run0_eq : (box12112_23_gram1017_right.bind (run row12112Orientation.signs 32 0xb1a4a142a2b142b1b42142304285b1a4b263b453b582b372b172a1524031432184b0421054baa2b8a8b5b873b563b263b582b372b362b432b032403143214210b873b263b372b3624391403172b3b263b063b372b362936243919271425165217285a19471837563b26372635182b372b362936291628162b062653261325132603292712130)) = box12112_23_gram1019_run0 := by decide +kernel

private def box12112_23_gram1019_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1019_run0.bind (run row12112Orientation.signs 32 0xb1a4a142a2b142b1b42142304285b1a4b263b453b582b372b172a1524031432184b0421054baa2b8a8b5b873b563b263b582b372b362b432b032403143214210b873b263b372))).map Grid.toRows)
private def box12112_23_gram1019_run32 : Option (Grid 12) := box12112_23_gram1019_run32Rows.map Grid.ofRows
private theorem box12112_23_gram1019_run32_eq : (box12112_23_gram1019_run0.bind (run row12112Orientation.signs 32 0xb1a4a142a2b142b1b42142304285b1a4b263b453b582b372b172a1524031432184b0421054baa2b8a8b5b873b563b263b582b372b362b432b032403143214210b873b263b372)) = box12112_23_gram1019_run32 := by decide +kernel

private def box12112_23_gram1019_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1019_run32.bind (run row12112Orientation.signs 3 0xb1a4a142a2b1))).map Grid.toRows)
private def box12112_23_gram1019_run64 : Option (Grid 12) := box12112_23_gram1019_run64Rows.map Grid.ofRows
private theorem box12112_23_gram1019_run64_eq : (box12112_23_gram1019_run32.bind (run row12112Orientation.signs 3 0xb1a4a142a2b1)) = box12112_23_gram1019_run64 := by decide +kernel

private theorem box12112_23_gram1019_run : box12112_23_gram1017_right.bind (run row12112Orientation.signs 67 0xb1a4a142a2b142b1b42142304285b1a4b263b453b582b372b172a1524031432184b0421054baa2b8a8b5b873b563b263b582b372b362b432b032403143214210b873b263b372b3624391403172b3b263b063b372b362936243919271425165217285a19471837563b26372635182b372b362936291628162b062653261325132603292712130) = box12112_23_gram1019_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0xb1a4a142a2b142b1b42142304285b1a4b263b453b582b372b172a1524031432184b0421054baa2b8a8b5b873b563b263b582b372b362b432b032403143214210b873b263b372b3624391403172b3b263b063b372b362936243919271425165217285a19471837563b26372635182b372b362936291628162b062653261325132603292712130 box12112_23_gram1019_run0_eq (run_from_eq row12112Orientation.signs 32 3 0xb1a4a142a2b142b1b42142304285b1a4b263b453b582b372b172a1524031432184b0421054baa2b8a8b5b873b563b263b582b372b362b432b032403143214210b873b263b372 box12112_23_gram1019_run32_eq (box12112_23_gram1019_run64_eq))

def box12112_23_gram1019 : Tree 12 := .close 67 0xb1a4a142a2b142b1b42142304285b1a4b263b453b582b372b172a1524031432184b0421054baa2b8a8b5b873b563b263b582b372b362b432b032403143214210b873b263b372b3624391403172b3b263b063b372b362936243919271425165217285a19471837563b26372635182b372b362936291628162b062653261325132603292712130
private theorem box12112_23_gram1019_checked : box12112_23_gram1019.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1017_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1019_run (by decide +kernel)

def box12112_23_gram1017 : Tree 12 := .split 3 0xb263b3727285 2 3 (74114424315408) box12112_23_gram1018 box12112_23_gram1019
private theorem box12112_23_gram1017_checked : box12112_23_gram1017.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1016_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1017_run box12112_23_gram1017_left_eq box12112_23_gram1017_right_eq box12112_23_gram1018_checked box12112_23_gram1019_checked

private def box12112_23_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1016_right.bind (run row12112Orientation.signs 3 0x72b37283b382))).map Grid.toRows)
private def box12112_23_gram1020_run0 : Option (Grid 12) := box12112_23_gram1020_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1020_run0_eq : (box12112_23_gram1016_right.bind (run row12112Orientation.signs 3 0x72b37283b382)) = box12112_23_gram1020_run0 := by decide +kernel

private theorem box12112_23_gram1020_run : box12112_23_gram1016_right.bind (run row12112Orientation.signs 3 0x72b37283b382) = box12112_23_gram1020_run0 :=
  box12112_23_gram1020_run0_eq

def box12112_23_gram1020 : Tree 12 := .close 3 0x72b37283b382
private theorem box12112_23_gram1020_checked : box12112_23_gram1020.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1016_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1020_run (by decide +kernel)

def box12112_23_gram1016 : Tree 12 := .split 26 0xb873b263b362b387b873b263b362b387b873b263b362b387b873b263b38751867285b87375637263b3627683b263516265326132 2 8 (-94359057447180) box12112_23_gram1017 box12112_23_gram1020
private theorem box12112_23_gram1016_checked : box12112_23_gram1016.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1015_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1016_run box12112_23_gram1016_left_eq box12112_23_gram1016_right_eq box12112_23_gram1017_checked box12112_23_gram1020_checked

private def box12112_23_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1015_right.bind (run row12112Orientation.signs 32 0xb372b36232b6b286728582b3b8738673b263b36276212130b38732b6b2867285b87386737563b362613282317621723081302130b38732b6b286728576837083b873756370638653b3628062653261326032))).map Grid.toRows)
private def box12112_23_gram1021_run0 : Option (Grid 12) := box12112_23_gram1021_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1021_run0_eq : (box12112_23_gram1015_right.bind (run row12112Orientation.signs 32 0xb372b36232b6b286728582b3b8738673b263b36276212130b38732b6b2867285b87386737563b362613282317621723081302130b38732b6b286728576837083b873756370638653b3628062653261326032)) = box12112_23_gram1021_run0 := by decide +kernel

private def box12112_23_gram1021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1021_run0.bind (run row12112Orientation.signs 9 0xb372b36232b6b286728582b3b8738673b263))).map Grid.toRows)
private def box12112_23_gram1021_run32 : Option (Grid 12) := box12112_23_gram1021_run32Rows.map Grid.ofRows
private theorem box12112_23_gram1021_run32_eq : (box12112_23_gram1021_run0.bind (run row12112Orientation.signs 9 0xb372b36232b6b286728582b3b8738673b263)) = box12112_23_gram1021_run32 := by decide +kernel

private theorem box12112_23_gram1021_run : box12112_23_gram1015_right.bind (run row12112Orientation.signs 41 0xb372b36232b6b286728582b3b8738673b263b36276212130b38732b6b2867285b87386737563b362613282317621723081302130b38732b6b286728576837083b873756370638653b3628062653261326032) = box12112_23_gram1021_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb372b36232b6b286728582b3b8738673b263b36276212130b38732b6b2867285b87386737563b362613282317621723081302130b38732b6b286728576837083b873756370638653b3628062653261326032 box12112_23_gram1021_run0_eq (box12112_23_gram1021_run32_eq)

def box12112_23_gram1021 : Tree 12 := .close 41 0xb372b36232b6b286728582b3b8738673b263b36276212130b38732b6b2867285b87386737563b362613282317621723081302130b38732b6b286728576837083b873756370638653b3628062653261326032
private theorem box12112_23_gram1021_checked : box12112_23_gram1021.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1015_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1021_run (by decide +kernel)

def box12112_23_gram1015 : Tree 12 := .split 21 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b173b263816261322130 3 6 (137204055970337) box12112_23_gram1016 box12112_23_gram1021
private theorem box12112_23_gram1015_checked : box12112_23_gram1015.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1013_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1015_run box12112_23_gram1015_left_eq box12112_23_gram1015_right_eq box12112_23_gram1016_checked box12112_23_gram1021_checked

def box12112_23_gram1013 : Tree 12 := .split 14 0xb263b362b387b873b263b387b873b362b387b873b263b362b2636582 2 3 (58090224044426) box12112_23_gram1014 box12112_23_gram1015
private theorem box12112_23_gram1013_checked : box12112_23_gram1013.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1012_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1013_run box12112_23_gram1013_left_eq box12112_23_gram1013_right_eq box12112_23_gram1014_checked box12112_23_gram1015_checked

private def box12112_23_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1012_right.bind (run row12112Orientation.signs 4 0xb387b386b8638620))).map Grid.toRows)
private def box12112_23_gram1022_run0 : Option (Grid 12) := box12112_23_gram1022_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1022_run0_eq : (box12112_23_gram1012_right.bind (run row12112Orientation.signs 4 0xb387b386b8638620)) = box12112_23_gram1022_run0 := by decide +kernel

private theorem box12112_23_gram1022_run : box12112_23_gram1012_right.bind (run row12112Orientation.signs 4 0xb387b386b8638620) = box12112_23_gram1022_run0 :=
  box12112_23_gram1022_run0_eq

def box12112_23_gram1022 : Tree 12 := .close 4 0xb387b386b8638620
private theorem box12112_23_gram1022_checked : box12112_23_gram1022.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1012_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1022_run (by decide +kernel)

def box12112_23_gram1012 : Tree 12 := .split 4 0xb3878673b8636130 2 8 (-71586646132274) box12112_23_gram1013 box12112_23_gram1022
private theorem box12112_23_gram1012_checked : box12112_23_gram1012.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1011_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1012_run box12112_23_gram1012_left_eq box12112_23_gram1012_right_eq box12112_23_gram1013_checked box12112_23_gram1022_checked

private def box12112_23_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1011_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_23_gram1023_run0 : Option (Grid 12) := box12112_23_gram1023_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1023_run0_eq : (box12112_23_gram1011_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_23_gram1023_run0 := by decide +kernel

private theorem box12112_23_gram1023_run : box12112_23_gram1011_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_23_gram1023_run0 :=
  box12112_23_gram1023_run0_eq

def box12112_23_gram1023 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_23_gram1023_checked : box12112_23_gram1023.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1011_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1023_run (by decide +kernel)

def box12112_23_gram1011 : Tree 12 := .split 1 0x6032 3 6 (160876408654127) box12112_23_gram1012 box12112_23_gram1023
private theorem box12112_23_gram1011_checked : box12112_23_gram1011.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1010_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1011_run box12112_23_gram1011_left_eq box12112_23_gram1011_right_eq box12112_23_gram1012_checked box12112_23_gram1023_checked

private def box12112_23_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1010_right.bind (run row12112Orientation.signs 32 0x72837183916281629271823172837183867391628162613292718231762121303210728386738162613282317621213032107283867382317621213081627632613232107283867321306120321021303210425372302130))).map Grid.toRows)
private def box12112_23_gram1024_run0 : Option (Grid 12) := box12112_23_gram1024_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1024_run0_eq : (box12112_23_gram1010_right.bind (run row12112Orientation.signs 32 0x72837183916281629271823172837183867391628162613292718231762121303210728386738162613282317621213032107283867382317621213081627632613232107283867321306120321021303210425372302130)) = box12112_23_gram1024_run0 := by decide +kernel

private def box12112_23_gram1024_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1024_run0.bind (run row12112Orientation.signs 12 0x728371839162816292718231728371838673916281626132))).map Grid.toRows)
private def box12112_23_gram1024_run32 : Option (Grid 12) := box12112_23_gram1024_run32Rows.map Grid.ofRows
private theorem box12112_23_gram1024_run32_eq : (box12112_23_gram1024_run0.bind (run row12112Orientation.signs 12 0x728371839162816292718231728371838673916281626132)) = box12112_23_gram1024_run32 := by decide +kernel

private theorem box12112_23_gram1024_run : box12112_23_gram1010_right.bind (run row12112Orientation.signs 44 0x72837183916281629271823172837183867391628162613292718231762121303210728386738162613282317621213032107283867382317621213081627632613232107283867321306120321021303210425372302130) = box12112_23_gram1024_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x72837183916281629271823172837183867391628162613292718231762121303210728386738162613282317621213032107283867382317621213081627632613232107283867321306120321021303210425372302130 box12112_23_gram1024_run0_eq (box12112_23_gram1024_run32_eq)

private def box12112_23_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1024_run32 0 0 3 6 (160876408654127) false).map Grid.toRows)
private def box12112_23_gram1024_left : Option (Grid 12) := box12112_23_gram1024_leftRows.map Grid.ofRows
private theorem box12112_23_gram1024_left_eq : splitChild? row12112Orientation.signs box12112_23_gram1024_run32 0 0 3 6 (160876408654127) false = box12112_23_gram1024_left := by decide +kernel

private def box12112_23_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1024_run32 0 0 3 6 (160876408654127) true).map Grid.toRows)
private def box12112_23_gram1024_right : Option (Grid 12) := box12112_23_gram1024_rightRows.map Grid.ofRows
private theorem box12112_23_gram1024_right_eq : splitChild? row12112Orientation.signs box12112_23_gram1024_run32 0 0 3 6 (160876408654127) true = box12112_23_gram1024_right := by decide +kernel

private def box12112_23_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1024_left.bind (run row12112Orientation.signs 32 0x4296b1a484536482b172a142b2614031432142304296b1a484536482b432b26140314321b3874296b1a4b87384536482b172b362a142b43243214230b3874296b87384536482b261403143214230b387b1a4b8738453b1324251403143214230b362a142b4325132403143214230b3875186b8736532403165214321423051424031432142304210b387658240314321b12042104391823140315198a19495837183b8738673b2637263b063b362936291628162439192717621b38776838673b863b263726393629162613260329271))).map Grid.toRows)
private def box12112_23_gram1025_run0 : Option (Grid 12) := box12112_23_gram1025_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1025_run0_eq : (box12112_23_gram1024_left.bind (run row12112Orientation.signs 32 0x4296b1a484536482b172a142b2614031432142304296b1a484536482b432b26140314321b3874296b1a4b87384536482b172b362a142b43243214230b3874296b87384536482b261403143214230b387b1a4b8738453b1324251403143214230b362a142b4325132403143214230b3875186b8736532403165214321423051424031432142304210b387658240314321b12042104391823140315198a19495837183b8738673b2637263b063b362936291628162439192717621b38776838673b863b263726393629162613260329271)) = box12112_23_gram1025_run0 := by decide +kernel

private def box12112_23_gram1025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1025_run0.bind (run row12112Orientation.signs 32 0x4296b1a484536482b172a142b2614031432142304296b1a484536482b432b26140314321b3874296b1a4b87384536482b172b362a142b43243214230b3874296b87384536482b261403143214230b387b1a4b8738453b1324251403143214230b362a142b4325132403143214230b3875186b8736532403165214321423051424031432142304210b387658240314321))).map Grid.toRows)
private def box12112_23_gram1025_run32 : Option (Grid 12) := box12112_23_gram1025_run32Rows.map Grid.ofRows
private theorem box12112_23_gram1025_run32_eq : (box12112_23_gram1025_run0.bind (run row12112Orientation.signs 32 0x4296b1a484536482b172a142b2614031432142304296b1a484536482b432b26140314321b3874296b1a4b87384536482b172b362a142b43243214230b3874296b87384536482b261403143214230b387b1a4b8738453b1324251403143214230b362a142b4325132403143214230b3875186b8736532403165214321423051424031432142304210b387658240314321)) = box12112_23_gram1025_run32 := by decide +kernel

private def box12112_23_gram1025_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1025_run32.bind (run row12112Orientation.signs 32 0x4296b1a484536482b172a142b2614031432142304296b1a484536482b432b26140314321b3874296b1a4b87384536482b172b362a142b43243214230b3874296b87384536482b261403143214230b387))).map Grid.toRows)
private def box12112_23_gram1025_run64 : Option (Grid 12) := box12112_23_gram1025_run64Rows.map Grid.ofRows
private theorem box12112_23_gram1025_run64_eq : (box12112_23_gram1025_run32.bind (run row12112Orientation.signs 32 0x4296b1a484536482b172a142b2614031432142304296b1a484536482b432b26140314321b3874296b1a4b87384536482b172b362a142b43243214230b3874296b87384536482b261403143214230b387)) = box12112_23_gram1025_run64 := by decide +kernel

private def box12112_23_gram1025_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1025_run64.bind (run row12112Orientation.signs 8 0x4296b1a484536482b172a142b2614031))).map Grid.toRows)
private def box12112_23_gram1025_run96 : Option (Grid 12) := box12112_23_gram1025_run96Rows.map Grid.ofRows
private theorem box12112_23_gram1025_run96_eq : (box12112_23_gram1025_run64.bind (run row12112Orientation.signs 8 0x4296b1a484536482b172a142b2614031)) = box12112_23_gram1025_run96 := by decide +kernel

private theorem box12112_23_gram1025_run : box12112_23_gram1024_left.bind (run row12112Orientation.signs 104 0x4296b1a484536482b172a142b2614031432142304296b1a484536482b432b26140314321b3874296b1a4b87384536482b172b362a142b43243214230b3874296b87384536482b261403143214230b387b1a4b8738453b1324251403143214230b362a142b4325132403143214230b3875186b8736532403165214321423051424031432142304210b387658240314321b12042104391823140315198a19495837183b8738673b2637263b063b362936291628162439192717621b38776838673b863b263726393629162613260329271) = box12112_23_gram1025_run96 :=
  run_from_eq row12112Orientation.signs 32 72 0x4296b1a484536482b172a142b2614031432142304296b1a484536482b432b26140314321b3874296b1a4b87384536482b172b362a142b43243214230b3874296b87384536482b261403143214230b387b1a4b8738453b1324251403143214230b362a142b4325132403143214230b3875186b8736532403165214321423051424031432142304210b387658240314321b12042104391823140315198a19495837183b8738673b2637263b063b362936291628162439192717621b38776838673b863b263726393629162613260329271 box12112_23_gram1025_run0_eq (run_from_eq row12112Orientation.signs 32 40 0x4296b1a484536482b172a142b2614031432142304296b1a484536482b432b26140314321b3874296b1a4b87384536482b172b362a142b43243214230b3874296b87384536482b261403143214230b387b1a4b8738453b1324251403143214230b362a142b4325132403143214230b3875186b8736532403165214321423051424031432142304210b387658240314321 box12112_23_gram1025_run32_eq (run_from_eq row12112Orientation.signs 32 8 0x4296b1a484536482b172a142b2614031432142304296b1a484536482b432b26140314321b3874296b1a4b87384536482b172b362a142b43243214230b3874296b87384536482b261403143214230b387 box12112_23_gram1025_run64_eq (box12112_23_gram1025_run96_eq)))

private def box12112_23_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1025_run96 0 0 2 8 (-87414350428881) false).map Grid.toRows)
private def box12112_23_gram1025_left : Option (Grid 12) := box12112_23_gram1025_leftRows.map Grid.ofRows
private theorem box12112_23_gram1025_left_eq : splitChild? row12112Orientation.signs box12112_23_gram1025_run96 0 0 2 8 (-87414350428881) false = box12112_23_gram1025_left := by decide +kernel

private def box12112_23_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1025_run96 0 0 2 8 (-87414350428881) true).map Grid.toRows)
private def box12112_23_gram1025_right : Option (Grid 12) := box12112_23_gram1025_rightRows.map Grid.ofRows
private theorem box12112_23_gram1025_right_eq : splitChild? row12112Orientation.signs box12112_23_gram1025_run96 0 0 2 8 (-87414350428881) true = box12112_23_gram1025_right := by decide +kernel

private def box12112_23_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1025_left.bind (run row12112Orientation.signs 32 0x108551b45174b5835483b87384738173754374b271b2b172b362b43272b1b271b261b5217421b3214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4a194b87384536482b1729162a142b2614031b42143214230b3874296b1a4b873845364826182b172b362a142b261403143214230))).map Grid.toRows)
private def box12112_23_gram1026_run0 : Option (Grid 12) := box12112_23_gram1026_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1026_run0_eq : (box12112_23_gram1025_left.bind (run row12112Orientation.signs 32 0x108551b45174b5835483b87384738173754374b271b2b172b362b43272b1b271b261b5217421b3214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4a194b87384536482b1729162a142b2614031b42143214230b3874296b1a4b873845364826182b172b362a142b261403143214230)) = box12112_23_gram1026_run0 := by decide +kernel

private def box12112_23_gram1026_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1026_run0.bind (run row12112Orientation.signs 32 0x108551b45174b5835483b87384738173754374b271b2b172b362b43272b1b271b261b5217421b3214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031))).map Grid.toRows)
private def box12112_23_gram1026_run32 : Option (Grid 12) := box12112_23_gram1026_run32Rows.map Grid.ofRows
private theorem box12112_23_gram1026_run32_eq : (box12112_23_gram1026_run0.bind (run row12112Orientation.signs 32 0x108551b45174b5835483b87384738173754374b271b2b172b362b43272b1b271b261b5217421b3214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031)) = box12112_23_gram1026_run32 := by decide +kernel

private def box12112_23_gram1026_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1026_run32.bind (run row12112Orientation.signs 28 0x108551b45174b5835483b87384738173754374b271b2b172b362b43272b1b271b261b5217421b3214321423054bab38742967483b873b172))).map Grid.toRows)
private def box12112_23_gram1026_run64 : Option (Grid 12) := box12112_23_gram1026_run64Rows.map Grid.ofRows
private theorem box12112_23_gram1026_run64_eq : (box12112_23_gram1026_run32.bind (run row12112Orientation.signs 28 0x108551b45174b5835483b87384738173754374b271b2b172b362b43272b1b271b261b5217421b3214321423054bab38742967483b873b172)) = box12112_23_gram1026_run64 := by decide +kernel

private theorem box12112_23_gram1026_run : box12112_23_gram1025_left.bind (run row12112Orientation.signs 92 0x108551b45174b5835483b87384738173754374b271b2b172b362b43272b1b271b261b5217421b3214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4a194b87384536482b1729162a142b2614031b42143214230b3874296b1a4b873845364826182b172b362a142b261403143214230) = box12112_23_gram1026_run64 :=
  run_from_eq row12112Orientation.signs 32 60 0x108551b45174b5835483b87384738173754374b271b2b172b362b43272b1b271b261b5217421b3214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4a194b87384536482b1729162a142b2614031b42143214230b3874296b1a4b873845364826182b172b362a142b261403143214230 box12112_23_gram1026_run0_eq (run_from_eq row12112Orientation.signs 32 28 0x108551b45174b5835483b87384738173754374b271b2b172b362b43272b1b271b261b5217421b3214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031 box12112_23_gram1026_run32_eq (box12112_23_gram1026_run64_eq))

def box12112_23_gram1026 : Tree 12 := .close 92 0x108551b45174b5835483b87384738173754374b271b2b172b362b43272b1b271b261b5217421b3214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4a194b87384536482b1729162a142b2614031b42143214230b3874296b1a4b873845364826182b172b362a142b261403143214230
private theorem box12112_23_gram1026_checked : box12112_23_gram1026.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1025_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1026_run (by decide +kernel)

private def box12112_23_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1025_right.bind (run row12112Orientation.signs 2 0x81628132))).map Grid.toRows)
private def box12112_23_gram1027_run0 : Option (Grid 12) := box12112_23_gram1027_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1027_run0_eq : (box12112_23_gram1025_right.bind (run row12112Orientation.signs 2 0x81628132)) = box12112_23_gram1027_run0 := by decide +kernel

private theorem box12112_23_gram1027_run : box12112_23_gram1025_right.bind (run row12112Orientation.signs 2 0x81628132) = box12112_23_gram1027_run0 :=
  box12112_23_gram1027_run0_eq

def box12112_23_gram1027 : Tree 12 := .close 2 0x81628132
private theorem box12112_23_gram1027_checked : box12112_23_gram1027.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1025_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1027_run (by decide +kernel)

def box12112_23_gram1025 : Tree 12 := .split 104 0x4296b1a484536482b172a142b2614031432142304296b1a484536482b432b26140314321b3874296b1a4b87384536482b172b362a142b43243214230b3874296b87384536482b261403143214230b387b1a4b8738453b1324251403143214230b362a142b4325132403143214230b3875186b8736532403165214321423051424031432142304210b387658240314321b12042104391823140315198a19495837183b8738673b2637263b063b362936291628162439192717621b38776838673b863b263726393629162613260329271 2 8 (-87414350428881) box12112_23_gram1026 box12112_23_gram1027
private theorem box12112_23_gram1025_checked : box12112_23_gram1025.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1024_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1025_run box12112_23_gram1025_left_eq box12112_23_gram1025_right_eq box12112_23_gram1026_checked box12112_23_gram1027_checked

private def box12112_23_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1024_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_23_gram1028_run0 : Option (Grid 12) := box12112_23_gram1028_run0Rows.map Grid.ofRows
private theorem box12112_23_gram1028_run0_eq : (box12112_23_gram1024_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_23_gram1028_run0 := by decide +kernel

private theorem box12112_23_gram1028_run : box12112_23_gram1024_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_23_gram1028_run0 :=
  box12112_23_gram1028_run0_eq

def box12112_23_gram1028 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_23_gram1028_checked : box12112_23_gram1028.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1024_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram1028_run (by decide +kernel)

def box12112_23_gram1024 : Tree 12 := .split 44 0x72837183916281629271823172837183867391628162613292718231762121303210728386738162613282317621213032107283867382317621213081627632613232107283867321306120321021303210425372302130 3 6 (160876408654127) box12112_23_gram1025 box12112_23_gram1028
private theorem box12112_23_gram1024_checked : box12112_23_gram1024.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1010_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1024_run box12112_23_gram1024_left_eq box12112_23_gram1024_right_eq box12112_23_gram1025_checked box12112_23_gram1028_checked

def box12112_23_gram1010 : Tree 12 := .split 0 0x0 2 3 (90138624586391) box12112_23_gram1011 box12112_23_gram1024
theorem box12112_23_gram1010_checked : box12112_23_gram1010.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram990_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1010_run box12112_23_gram1010_left_eq box12112_23_gram1010_right_eq box12112_23_gram1011_checked box12112_23_gram1024_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
