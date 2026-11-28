module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_20_gram890_run : box12112_20_gram870_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram870_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram870_right

private def box12112_20_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram870_right 0 0 2 3 (88910632826944) false).map Grid.toRows)
private def box12112_20_gram890_left : Option (Grid 12) := box12112_20_gram890_leftRows.map Grid.ofRows
private theorem box12112_20_gram890_left_eq : splitChild? row12112Orientation.signs box12112_20_gram870_right 0 0 2 3 (88910632826944) false = box12112_20_gram890_left := by decide +kernel

private def box12112_20_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram870_right 0 0 2 3 (88910632826944) true).map Grid.toRows)
private def box12112_20_gram890_right : Option (Grid 12) := box12112_20_gram890_rightRows.map Grid.ofRows
private theorem box12112_20_gram890_right_eq : splitChild? row12112Orientation.signs box12112_20_gram870_right 0 0 2 3 (88910632826944) true = box12112_20_gram890_right := by decide +kernel

private def box12112_20_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram890_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_20_gram891_run0 : Option (Grid 12) := box12112_20_gram891_run0Rows.map Grid.ofRows
private theorem box12112_20_gram891_run0_eq : (box12112_20_gram890_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_20_gram891_run0 := by decide +kernel

private theorem box12112_20_gram891_run : box12112_20_gram890_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_20_gram891_run0 :=
  box12112_20_gram891_run0_eq

private def box12112_20_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram891_run0 0 0 3 6 (160147013345163) false).map Grid.toRows)
private def box12112_20_gram891_left : Option (Grid 12) := box12112_20_gram891_leftRows.map Grid.ofRows
private theorem box12112_20_gram891_left_eq : splitChild? row12112Orientation.signs box12112_20_gram891_run0 0 0 3 6 (160147013345163) false = box12112_20_gram891_left := by decide +kernel

private def box12112_20_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram891_run0 0 0 3 6 (160147013345163) true).map Grid.toRows)
private def box12112_20_gram891_right : Option (Grid 12) := box12112_20_gram891_rightRows.map Grid.ofRows
private theorem box12112_20_gram891_right_eq : splitChild? row12112Orientation.signs box12112_20_gram891_run0 0 0 3 6 (160147013345163) true = box12112_20_gram891_right := by decide +kernel

private def box12112_20_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram891_left.bind (run row12112Orientation.signs 15 0xb387b873b362b387b873b263b362b387b873b263b36276838673b2636130))).map Grid.toRows)
private def box12112_20_gram892_run0 : Option (Grid 12) := box12112_20_gram892_run0Rows.map Grid.ofRows
private theorem box12112_20_gram892_run0_eq : (box12112_20_gram891_left.bind (run row12112Orientation.signs 15 0xb387b873b362b387b873b263b362b387b873b263b36276838673b2636130)) = box12112_20_gram892_run0 := by decide +kernel

private theorem box12112_20_gram892_run : box12112_20_gram891_left.bind (run row12112Orientation.signs 15 0xb387b873b362b387b873b263b362b387b873b263b36276838673b2636130) = box12112_20_gram892_run0 :=
  box12112_20_gram892_run0_eq

private def box12112_20_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram892_run0 0 0 2 8 (-70221029188515) false).map Grid.toRows)
private def box12112_20_gram892_left : Option (Grid 12) := box12112_20_gram892_leftRows.map Grid.ofRows
private theorem box12112_20_gram892_left_eq : splitChild? row12112Orientation.signs box12112_20_gram892_run0 0 0 2 8 (-70221029188515) false = box12112_20_gram892_left := by decide +kernel

private def box12112_20_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram892_run0 0 0 2 8 (-70221029188515) true).map Grid.toRows)
private def box12112_20_gram892_right : Option (Grid 12) := box12112_20_gram892_rightRows.map Grid.ofRows
private theorem box12112_20_gram892_right_eq : splitChild? row12112Orientation.signs box12112_20_gram892_run0 0 0 2 8 (-70221029188515) true = box12112_20_gram892_right := by decide +kernel

private def box12112_20_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram892_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_20_gram893_run0 : Option (Grid 12) := box12112_20_gram893_run0Rows.map Grid.ofRows
private theorem box12112_20_gram893_run0_eq : (box12112_20_gram892_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_20_gram893_run0 := by decide +kernel

private theorem box12112_20_gram893_run : box12112_20_gram892_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_20_gram893_run0 :=
  box12112_20_gram893_run0_eq

private def box12112_20_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram893_run0 0 0 2 3 (56658175845597) false).map Grid.toRows)
private def box12112_20_gram893_left : Option (Grid 12) := box12112_20_gram893_leftRows.map Grid.ofRows
private theorem box12112_20_gram893_left_eq : splitChild? row12112Orientation.signs box12112_20_gram893_run0 0 0 2 3 (56658175845597) false = box12112_20_gram893_left := by decide +kernel

private def box12112_20_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram893_run0 0 0 2 3 (56658175845597) true).map Grid.toRows)
private def box12112_20_gram893_right : Option (Grid 12) := box12112_20_gram893_rightRows.map Grid.ofRows
private theorem box12112_20_gram893_right_eq : splitChild? row12112Orientation.signs box12112_20_gram893_run0 0 0 2 3 (56658175845597) true = box12112_20_gram893_right := by decide +kernel

private def box12112_20_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram893_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362))).map Grid.toRows)
private def box12112_20_gram894_run0 : Option (Grid 12) := box12112_20_gram894_run0Rows.map Grid.ofRows
private theorem box12112_20_gram894_run0_eq : (box12112_20_gram893_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362)) = box12112_20_gram894_run0 := by decide +kernel

private theorem box12112_20_gram894_run : box12112_20_gram893_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362) = box12112_20_gram894_run0 :=
  box12112_20_gram894_run0_eq

def box12112_20_gram894 : Tree 12 := .close 8 0x32b6b283b873b362b387b873b263b362
private theorem box12112_20_gram894_checked : box12112_20_gram894.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram893_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram894_run (by decide +kernel)

private def box12112_20_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram893_right.bind (run row12112Orientation.signs 21 0xb387b873b263b387b873b173b3628130b387b873b263b3628062b26386538162b0626532613260322130))).map Grid.toRows)
private def box12112_20_gram895_run0 : Option (Grid 12) := box12112_20_gram895_run0Rows.map Grid.ofRows
private theorem box12112_20_gram895_run0_eq : (box12112_20_gram893_right.bind (run row12112Orientation.signs 21 0xb387b873b263b387b873b173b3628130b387b873b263b3628062b26386538162b0626532613260322130)) = box12112_20_gram895_run0 := by decide +kernel

private theorem box12112_20_gram895_run : box12112_20_gram893_right.bind (run row12112Orientation.signs 21 0xb387b873b263b387b873b173b3628130b387b873b263b3628062b26386538162b0626532613260322130) = box12112_20_gram895_run0 :=
  box12112_20_gram895_run0_eq

private def box12112_20_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram895_run0 0 0 3 6 (136387039937091) false).map Grid.toRows)
private def box12112_20_gram895_left : Option (Grid 12) := box12112_20_gram895_leftRows.map Grid.ofRows
private theorem box12112_20_gram895_left_eq : splitChild? row12112Orientation.signs box12112_20_gram895_run0 0 0 3 6 (136387039937091) false = box12112_20_gram895_left := by decide +kernel

private def box12112_20_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram895_run0 0 0 3 6 (136387039937091) true).map Grid.toRows)
private def box12112_20_gram895_right : Option (Grid 12) := box12112_20_gram895_rightRows.map Grid.ofRows
private theorem box12112_20_gram895_right_eq : splitChild? row12112Orientation.signs box12112_20_gram895_run0 0 0 3 6 (136387039937091) true = box12112_20_gram895_right := by decide +kernel

private def box12112_20_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram895_left.bind (run row12112Orientation.signs 29 0xb387b873b263b362b387b8735132b3875186b87386737563b2637263b3627632b387728576837083b8737563b2637063b3625162653261326032))).map Grid.toRows)
private def box12112_20_gram896_run0 : Option (Grid 12) := box12112_20_gram896_run0Rows.map Grid.ofRows
private theorem box12112_20_gram896_run0_eq : (box12112_20_gram895_left.bind (run row12112Orientation.signs 29 0xb387b873b263b362b387b8735132b3875186b87386737563b2637263b3627632b387728576837083b8737563b2637063b3625162653261326032)) = box12112_20_gram896_run0 := by decide +kernel

private theorem box12112_20_gram896_run : box12112_20_gram895_left.bind (run row12112Orientation.signs 29 0xb387b873b263b362b387b8735132b3875186b87386737563b2637263b3627632b387728576837083b8737563b2637063b3625162653261326032) = box12112_20_gram896_run0 :=
  box12112_20_gram896_run0_eq

private def box12112_20_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram896_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram896_left : Option (Grid 12) := box12112_20_gram896_leftRows.map Grid.ofRows
private theorem box12112_20_gram896_left_eq : splitChild? row12112Orientation.signs box12112_20_gram896_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram896_left := by decide +kernel

private def box12112_20_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram896_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram896_right : Option (Grid 12) := box12112_20_gram896_rightRows.map Grid.ofRows
private theorem box12112_20_gram896_right_eq : splitChild? row12112Orientation.signs box12112_20_gram896_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram896_right := by decide +kernel

private def box12112_20_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram896_left.bind (run row12112Orientation.signs 32 0x93b632b672b3b263b3729172b362b980213032b6728572b3b873b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b063b372b3627521728572b3b263b372b362752172b3b263b372b362b263b372b362b263b372b362906292717285b26351826082b362))).map Grid.toRows)
private def box12112_20_gram897_run0 : Option (Grid 12) := box12112_20_gram897_run0Rows.map Grid.ofRows
private theorem box12112_20_gram897_run0_eq : (box12112_20_gram896_left.bind (run row12112Orientation.signs 32 0x93b632b672b3b263b3729172b362b980213032b6728572b3b873b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b063b372b3627521728572b3b263b372b362752172b3b263b372b362b263b372b362b263b372b362906292717285b26351826082b362)) = box12112_20_gram897_run0 := by decide +kernel

private def box12112_20_gram897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram897_run0.bind (run row12112Orientation.signs 32 0x93b632b672b3b263b3729172b362b980213032b6728572b3b873b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372))).map Grid.toRows)
private def box12112_20_gram897_run32 : Option (Grid 12) := box12112_20_gram897_run32Rows.map Grid.ofRows
private theorem box12112_20_gram897_run32_eq : (box12112_20_gram897_run0.bind (run row12112Orientation.signs 32 0x93b632b672b3b263b3729172b362b980213032b6728572b3b873b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372)) = box12112_20_gram897_run32 := by decide +kernel

private def box12112_20_gram897_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram897_run32.bind (run row12112Orientation.signs 7 0x93b632b672b3b263b3729172b362))).map Grid.toRows)
private def box12112_20_gram897_run64 : Option (Grid 12) := box12112_20_gram897_run64Rows.map Grid.ofRows
private theorem box12112_20_gram897_run64_eq : (box12112_20_gram897_run32.bind (run row12112Orientation.signs 7 0x93b632b672b3b263b3729172b362)) = box12112_20_gram897_run64 := by decide +kernel

private theorem box12112_20_gram897_run : box12112_20_gram896_left.bind (run row12112Orientation.signs 71 0x93b632b672b3b263b3729172b362b980213032b6728572b3b873b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b063b372b3627521728572b3b263b372b362752172b3b263b372b362b263b372b362b263b372b362906292717285b26351826082b362) = box12112_20_gram897_run64 :=
  run_from_eq row12112Orientation.signs 32 39 0x93b632b672b3b263b3729172b362b980213032b6728572b3b873b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b063b372b3627521728572b3b263b372b362752172b3b263b372b362b263b372b362b263b372b362906292717285b26351826082b362 box12112_20_gram897_run0_eq (run_from_eq row12112Orientation.signs 32 7 0x93b632b672b3b263b3729172b362b980213032b6728572b3b873b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372 box12112_20_gram897_run32_eq (box12112_20_gram897_run64_eq))

private def box12112_20_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram897_run64 0 0 2 3 (73246870593664) false).map Grid.toRows)
private def box12112_20_gram897_left : Option (Grid 12) := box12112_20_gram897_leftRows.map Grid.ofRows
private theorem box12112_20_gram897_left_eq : splitChild? row12112Orientation.signs box12112_20_gram897_run64 0 0 2 3 (73246870593664) false = box12112_20_gram897_left := by decide +kernel

private def box12112_20_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram897_run64 0 0 2 3 (73246870593664) true).map Grid.toRows)
private def box12112_20_gram897_right : Option (Grid 12) := box12112_20_gram897_rightRows.map Grid.ofRows
private theorem box12112_20_gram897_right_eq : splitChild? row12112Orientation.signs box12112_20_gram897_run64 0 0 2 3 (73246870593664) true = box12112_20_gram897_right := by decide +kernel

private def box12112_20_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram897_left.bind (run row12112Orientation.signs 1 0xb832))).map Grid.toRows)
private def box12112_20_gram898_run0 : Option (Grid 12) := box12112_20_gram898_run0Rows.map Grid.ofRows
private theorem box12112_20_gram898_run0_eq : (box12112_20_gram897_left.bind (run row12112Orientation.signs 1 0xb832)) = box12112_20_gram898_run0 := by decide +kernel

private theorem box12112_20_gram898_run : box12112_20_gram897_left.bind (run row12112Orientation.signs 1 0xb832) = box12112_20_gram898_run0 :=
  box12112_20_gram898_run0_eq

def box12112_20_gram898 : Tree 12 := .close 1 0xb832
private theorem box12112_20_gram898_checked : box12112_20_gram898.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram897_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram898_run (by decide +kernel)

private def box12112_20_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram897_right.bind (run row12112Orientation.signs 32 0xb071b031b1a4a194a982b372b172a152b432b032927143214210a2b8a8b572b3b583b873b563b263b372b3624391a251425140316521a19472b371837083b2635182b372b36291628162806261325132603243912130))).map Grid.toRows)
private def box12112_20_gram899_run0 : Option (Grid 12) := box12112_20_gram899_run0Rows.map Grid.ofRows
private theorem box12112_20_gram899_run0_eq : (box12112_20_gram897_right.bind (run row12112Orientation.signs 32 0xb071b031b1a4a194a982b372b172a152b432b032927143214210a2b8a8b572b3b583b873b563b263b372b3624391a251425140316521a19472b371837083b2635182b372b36291628162806261325132603243912130)) = box12112_20_gram899_run0 := by decide +kernel

private def box12112_20_gram899_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram899_run0.bind (run row12112Orientation.signs 11 0xb071b031b1a4a194a982b372b172a152b432b0329271))).map Grid.toRows)
private def box12112_20_gram899_run32 : Option (Grid 12) := box12112_20_gram899_run32Rows.map Grid.ofRows
private theorem box12112_20_gram899_run32_eq : (box12112_20_gram899_run0.bind (run row12112Orientation.signs 11 0xb071b031b1a4a194a982b372b172a152b432b0329271)) = box12112_20_gram899_run32 := by decide +kernel

private theorem box12112_20_gram899_run : box12112_20_gram897_right.bind (run row12112Orientation.signs 43 0xb071b031b1a4a194a982b372b172a152b432b032927143214210a2b8a8b572b3b583b873b563b263b372b3624391a251425140316521a19472b371837083b2635182b372b36291628162806261325132603243912130) = box12112_20_gram899_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb071b031b1a4a194a982b372b172a152b432b032927143214210a2b8a8b572b3b583b873b563b263b372b3624391a251425140316521a19472b371837083b2635182b372b36291628162806261325132603243912130 box12112_20_gram899_run0_eq (box12112_20_gram899_run32_eq)

def box12112_20_gram899 : Tree 12 := .close 43 0xb071b031b1a4a194a982b372b172a152b432b032927143214210a2b8a8b572b3b583b873b563b263b372b3624391a251425140316521a19472b371837083b2635182b372b36291628162806261325132603243912130
private theorem box12112_20_gram899_checked : box12112_20_gram899.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram897_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram899_run (by decide +kernel)

def box12112_20_gram897 : Tree 12 := .split 71 0x93b632b672b3b263b3729172b362b980213032b6728572b3b873b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b372b3627521728572b3b263b063b372b3627521728572b3b263b372b362752172b3b263b372b362b263b372b362b263b372b362906292717285b26351826082b362 2 3 (73246870593664) box12112_20_gram898 box12112_20_gram899
private theorem box12112_20_gram897_checked : box12112_20_gram897.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram896_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram897_run box12112_20_gram897_left_eq box12112_20_gram897_right_eq box12112_20_gram898_checked box12112_20_gram899_checked

private def box12112_20_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram896_right.bind (run row12112Orientation.signs 3 0xb382b3727280))).map Grid.toRows)
private def box12112_20_gram900_run0 : Option (Grid 12) := box12112_20_gram900_run0Rows.map Grid.ofRows
private theorem box12112_20_gram900_run0_eq : (box12112_20_gram896_right.bind (run row12112Orientation.signs 3 0xb382b3727280)) = box12112_20_gram900_run0 := by decide +kernel

private theorem box12112_20_gram900_run : box12112_20_gram896_right.bind (run row12112Orientation.signs 3 0xb382b3727280) = box12112_20_gram900_run0 :=
  box12112_20_gram900_run0_eq

def box12112_20_gram900 : Tree 12 := .close 3 0xb382b3727280
private theorem box12112_20_gram900_checked : box12112_20_gram900.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram896_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram900_run (by decide +kernel)

def box12112_20_gram896 : Tree 12 := .split 29 0xb387b873b263b362b387b8735132b3875186b87386737563b2637263b3627632b387728576837083b8737563b2637063b3625162653261326032 2 8 (-93128684350647) box12112_20_gram897 box12112_20_gram900
private theorem box12112_20_gram896_checked : box12112_20_gram896.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram895_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram896_run box12112_20_gram896_left_eq box12112_20_gram896_right_eq box12112_20_gram897_checked box12112_20_gram900_checked

private def box12112_20_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram895_right.bind (run row12112Orientation.signs 32 0xb365b583b873b372b36265216130213032b6b28651867285b8738673756361826082b3626132513260328231762172808230723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032))).map Grid.toRows)
private def box12112_20_gram901_run0 : Option (Grid 12) := box12112_20_gram901_run0Rows.map Grid.ofRows
private theorem box12112_20_gram901_run0_eq : (box12112_20_gram895_right.bind (run row12112Orientation.signs 32 0xb365b583b873b372b36265216130213032b6b28651867285b8738673756361826082b3626132513260328231762172808230723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032)) = box12112_20_gram901_run0 := by decide +kernel

private def box12112_20_gram901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram901_run0.bind (run row12112Orientation.signs 12 0xb365b583b873b372b36265216130213032b6b28651867285))).map Grid.toRows)
private def box12112_20_gram901_run32 : Option (Grid 12) := box12112_20_gram901_run32Rows.map Grid.ofRows
private theorem box12112_20_gram901_run32_eq : (box12112_20_gram901_run0.bind (run row12112Orientation.signs 12 0xb365b583b873b372b36265216130213032b6b28651867285)) = box12112_20_gram901_run32 := by decide +kernel

private theorem box12112_20_gram901_run : box12112_20_gram895_right.bind (run row12112Orientation.signs 44 0xb365b583b873b372b36265216130213032b6b28651867285b8738673756361826082b3626132513260328231762172808230723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032) = box12112_20_gram901_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb365b583b873b372b36265216130213032b6b28651867285b8738673756361826082b3626132513260328231762172808230723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032 box12112_20_gram901_run0_eq (box12112_20_gram901_run32_eq)

def box12112_20_gram901 : Tree 12 := .close 44 0xb365b583b873b372b36265216130213032b6b28651867285b8738673756361826082b3626132513260328231762172808230723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032
private theorem box12112_20_gram901_checked : box12112_20_gram901.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram895_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram901_run (by decide +kernel)

def box12112_20_gram895 : Tree 12 := .split 21 0xb387b873b263b387b873b173b3628130b387b873b263b3628062b26386538162b0626532613260322130 3 6 (136387039937091) box12112_20_gram896 box12112_20_gram901
private theorem box12112_20_gram895_checked : box12112_20_gram895.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram893_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram895_run box12112_20_gram895_left_eq box12112_20_gram895_right_eq box12112_20_gram896_checked box12112_20_gram901_checked

def box12112_20_gram893 : Tree 12 := .split 1 0x6582 2 3 (56658175845597) box12112_20_gram894 box12112_20_gram895
private theorem box12112_20_gram893_checked : box12112_20_gram893.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram892_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram893_run box12112_20_gram893_left_eq box12112_20_gram893_right_eq box12112_20_gram894_checked box12112_20_gram895_checked

private def box12112_20_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram892_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620))).map Grid.toRows)
private def box12112_20_gram902_run0 : Option (Grid 12) := box12112_20_gram902_run0Rows.map Grid.ofRows
private theorem box12112_20_gram902_run0_eq : (box12112_20_gram892_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620)) = box12112_20_gram902_run0 := by decide +kernel

private theorem box12112_20_gram902_run : box12112_20_gram892_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620) = box12112_20_gram902_run0 :=
  box12112_20_gram902_run0_eq

def box12112_20_gram902 : Tree 12 := .close 4 0x32b6b283b8638620
private theorem box12112_20_gram902_checked : box12112_20_gram902.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram892_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram902_run (by decide +kernel)

def box12112_20_gram892 : Tree 12 := .split 15 0xb387b873b362b387b873b263b362b387b873b263b36276838673b2636130 2 8 (-70221029188515) box12112_20_gram893 box12112_20_gram902
private theorem box12112_20_gram892_checked : box12112_20_gram892.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram891_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram892_run box12112_20_gram892_left_eq box12112_20_gram892_right_eq box12112_20_gram893_checked box12112_20_gram902_checked

private def box12112_20_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram891_right.bind (run row12112Orientation.signs 3 0x83b7b3868673))).map Grid.toRows)
private def box12112_20_gram903_run0 : Option (Grid 12) := box12112_20_gram903_run0Rows.map Grid.ofRows
private theorem box12112_20_gram903_run0_eq : (box12112_20_gram891_right.bind (run row12112Orientation.signs 3 0x83b7b3868673)) = box12112_20_gram903_run0 := by decide +kernel

private theorem box12112_20_gram903_run : box12112_20_gram891_right.bind (run row12112Orientation.signs 3 0x83b7b3868673) = box12112_20_gram903_run0 :=
  box12112_20_gram903_run0_eq

def box12112_20_gram903 : Tree 12 := .close 3 0x83b7b3868673
private theorem box12112_20_gram903_checked : box12112_20_gram903.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram891_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram903_run (by decide +kernel)

def box12112_20_gram891 : Tree 12 := .split 1 0x6032 3 6 (160147013345163) box12112_20_gram892 box12112_20_gram903
private theorem box12112_20_gram891_checked : box12112_20_gram891.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram890_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram891_run box12112_20_gram891_left_eq box12112_20_gram891_right_eq box12112_20_gram892_checked box12112_20_gram903_checked

private def box12112_20_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram890_right.bind (run row12112Orientation.signs 32 0x21303210728386739162816292718231762121303210728381628231213032108673816276326132213032107283867321306120321021303210425372302130))).map Grid.toRows)
private def box12112_20_gram904_run0 : Option (Grid 12) := box12112_20_gram904_run0Rows.map Grid.ofRows
private theorem box12112_20_gram904_run0_eq : (box12112_20_gram890_right.bind (run row12112Orientation.signs 32 0x21303210728386739162816292718231762121303210728381628231213032108673816276326132213032107283867321306120321021303210425372302130)) = box12112_20_gram904_run0 := by decide +kernel

private theorem box12112_20_gram904_run : box12112_20_gram890_right.bind (run row12112Orientation.signs 32 0x21303210728386739162816292718231762121303210728381628231213032108673816276326132213032107283867321306120321021303210425372302130) = box12112_20_gram904_run0 :=
  box12112_20_gram904_run0_eq

private def box12112_20_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram904_run0 0 0 3 6 (160147013345163) false).map Grid.toRows)
private def box12112_20_gram904_left : Option (Grid 12) := box12112_20_gram904_leftRows.map Grid.ofRows
private theorem box12112_20_gram904_left_eq : splitChild? row12112Orientation.signs box12112_20_gram904_run0 0 0 3 6 (160147013345163) false = box12112_20_gram904_left := by decide +kernel

private def box12112_20_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram904_run0 0 0 3 6 (160147013345163) true).map Grid.toRows)
private def box12112_20_gram904_right : Option (Grid 12) := box12112_20_gram904_rightRows.map Grid.ofRows
private theorem box12112_20_gram904_right_eq : splitChild? row12112Orientation.signs box12112_20_gram904_run0 0 0 3 6 (160147013345163) true = box12112_20_gram904_right := by decide +kernel

private def box12112_20_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram904_left.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432403143214230b3874296b873b26384536482b3624031432164804230b387b873b2638453b36240314321423040317521432142304210b387a1949162513240314321b12042105186b873b263b0636182653243918231723140315198b38795837183b8736582b3629362916281624391927182318621b26372639362916281626132603292718231))).map Grid.toRows)
private def box12112_20_gram905_run0 : Option (Grid 12) := box12112_20_gram905_run0Rows.map Grid.ofRows
private theorem box12112_20_gram905_run0_eq : (box12112_20_gram904_left.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432403143214230b3874296b873b26384536482b3624031432164804230b387b873b2638453b36240314321423040317521432142304210b387a1949162513240314321b12042105186b873b263b0636182653243918231723140315198b38795837183b8736582b3629362916281624391927182318621b26372639362916281626132603292718231)) = box12112_20_gram905_run0 := by decide +kernel

private def box12112_20_gram905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram905_run0.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432403143214230b3874296b873b26384536482b3624031432164804230b387b873b2638453b36240314321423040317521432142304210b387a1949162513240314321b12042105186))).map Grid.toRows)
private def box12112_20_gram905_run32 : Option (Grid 12) := box12112_20_gram905_run32Rows.map Grid.ofRows
private theorem box12112_20_gram905_run32_eq : (box12112_20_gram905_run0.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432403143214230b3874296b873b26384536482b3624031432164804230b387b873b2638453b36240314321423040317521432142304210b387a1949162513240314321b12042105186)) = box12112_20_gram905_run32 := by decide +kernel

private def box12112_20_gram905_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram905_run32.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432403143214230b387))).map Grid.toRows)
private def box12112_20_gram905_run64 : Option (Grid 12) := box12112_20_gram905_run64Rows.map Grid.ofRows
private theorem box12112_20_gram905_run64_eq : (box12112_20_gram905_run32.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432403143214230b387)) = box12112_20_gram905_run64 := by decide +kernel

private def box12112_20_gram905_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram905_run64.bind (run row12112Orientation.signs 30 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873))).map Grid.toRows)
private def box12112_20_gram905_run96 : Option (Grid 12) := box12112_20_gram905_run96Rows.map Grid.ofRows
private theorem box12112_20_gram905_run96_eq : (box12112_20_gram905_run64.bind (run row12112Orientation.signs 30 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873)) = box12112_20_gram905_run96 := by decide +kernel

private theorem box12112_20_gram905_run : box12112_20_gram904_left.bind (run row12112Orientation.signs 126 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432403143214230b3874296b873b26384536482b3624031432164804230b387b873b2638453b36240314321423040317521432142304210b387a1949162513240314321b12042105186b873b263b0636182653243918231723140315198b38795837183b8736582b3629362916281624391927182318621b26372639362916281626132603292718231) = box12112_20_gram905_run96 :=
  run_from_eq row12112Orientation.signs 32 94 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432403143214230b3874296b873b26384536482b3624031432164804230b387b873b2638453b36240314321423040317521432142304210b387a1949162513240314321b12042105186b873b263b0636182653243918231723140315198b38795837183b8736582b3629362916281624391927182318621b26372639362916281626132603292718231 box12112_20_gram905_run0_eq (run_from_eq row12112Orientation.signs 32 62 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432403143214230b3874296b873b26384536482b3624031432164804230b387b873b2638453b36240314321423040317521432142304210b387a1949162513240314321b12042105186 box12112_20_gram905_run32_eq (run_from_eq row12112Orientation.signs 32 30 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432403143214230b387 box12112_20_gram905_run64_eq (box12112_20_gram905_run96_eq)))

private def box12112_20_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram905_run96 0 0 2 8 (-88108020951998) false).map Grid.toRows)
private def box12112_20_gram905_left : Option (Grid 12) := box12112_20_gram905_leftRows.map Grid.ofRows
private theorem box12112_20_gram905_left_eq : splitChild? row12112Orientation.signs box12112_20_gram905_run96 0 0 2 8 (-88108020951998) false = box12112_20_gram905_left := by decide +kernel

private def box12112_20_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram905_run96 0 0 2 8 (-88108020951998) true).map Grid.toRows)
private def box12112_20_gram905_right : Option (Grid 12) := box12112_20_gram905_rightRows.map Grid.ofRows
private theorem box12112_20_gram905_right_eq : splitChild? row12112Orientation.signs box12112_20_gram905_run96 0 0 2 8 (-88108020951998) true = box12112_20_gram905_right := by decide +kernel

private def box12112_20_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram905_left.bind (run row12112Orientation.signs 16 0xb162b132b271b261b321b3877285b8736182b172b342b142b261b42143214230))).map Grid.toRows)
private def box12112_20_gram906_run0 : Option (Grid 12) := box12112_20_gram906_run0Rows.map Grid.ofRows
private theorem box12112_20_gram906_run0_eq : (box12112_20_gram905_left.bind (run row12112Orientation.signs 16 0xb162b132b271b261b321b3877285b8736182b172b342b142b261b42143214230)) = box12112_20_gram906_run0 := by decide +kernel

private theorem box12112_20_gram906_run : box12112_20_gram905_left.bind (run row12112Orientation.signs 16 0xb162b132b271b261b321b3877285b8736182b172b342b142b261b42143214230) = box12112_20_gram906_run0 :=
  box12112_20_gram906_run0_eq

def box12112_20_gram906 : Tree 12 := .close 16 0xb162b132b271b261b321b3877285b8736182b172b342b142b261b42143214230
private theorem box12112_20_gram906_checked : box12112_20_gram906.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram905_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram906_run (by decide +kernel)

private def box12112_20_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram905_right.bind (run row12112Orientation.signs 2 0x81628132))).map Grid.toRows)
private def box12112_20_gram907_run0 : Option (Grid 12) := box12112_20_gram907_run0Rows.map Grid.ofRows
private theorem box12112_20_gram907_run0_eq : (box12112_20_gram905_right.bind (run row12112Orientation.signs 2 0x81628132)) = box12112_20_gram907_run0 := by decide +kernel

private theorem box12112_20_gram907_run : box12112_20_gram905_right.bind (run row12112Orientation.signs 2 0x81628132) = box12112_20_gram907_run0 :=
  box12112_20_gram907_run0_eq

def box12112_20_gram907 : Tree 12 := .close 2 0x81628132
private theorem box12112_20_gram907_checked : box12112_20_gram907.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram905_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram907_run (by decide +kernel)

def box12112_20_gram905 : Tree 12 := .split 126 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432403143214230b3874296b873b26384536482b3624031432164804230b387b873b2638453b36240314321423040317521432142304210b387a1949162513240314321b12042105186b873b263b0636182653243918231723140315198b38795837183b8736582b3629362916281624391927182318621b26372639362916281626132603292718231 2 8 (-88108020951998) box12112_20_gram906 box12112_20_gram907
private theorem box12112_20_gram905_checked : box12112_20_gram905.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram904_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram905_run box12112_20_gram905_left_eq box12112_20_gram905_right_eq box12112_20_gram906_checked box12112_20_gram907_checked

private def box12112_20_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram904_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_20_gram908_run0 : Option (Grid 12) := box12112_20_gram908_run0Rows.map Grid.ofRows
private theorem box12112_20_gram908_run0_eq : (box12112_20_gram904_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_20_gram908_run0 := by decide +kernel

private theorem box12112_20_gram908_run : box12112_20_gram904_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_20_gram908_run0 :=
  box12112_20_gram908_run0_eq

def box12112_20_gram908 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_20_gram908_checked : box12112_20_gram908.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram904_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram908_run (by decide +kernel)

def box12112_20_gram904 : Tree 12 := .split 32 0x21303210728386739162816292718231762121303210728381628231213032108673816276326132213032107283867321306120321021303210425372302130 3 6 (160147013345163) box12112_20_gram905 box12112_20_gram908
private theorem box12112_20_gram904_checked : box12112_20_gram904.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram890_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram904_run box12112_20_gram904_left_eq box12112_20_gram904_right_eq box12112_20_gram905_checked box12112_20_gram908_checked

def box12112_20_gram890 : Tree 12 := .split 0 0x0 2 3 (88910632826944) box12112_20_gram891 box12112_20_gram904
theorem box12112_20_gram890_checked : box12112_20_gram890.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram870_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram890_run box12112_20_gram890_left_eq box12112_20_gram890_right_eq box12112_20_gram891_checked box12112_20_gram904_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
