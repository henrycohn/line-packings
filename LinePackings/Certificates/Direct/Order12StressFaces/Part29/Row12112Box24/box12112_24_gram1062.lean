module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_24_gram1062_run : box12112_24_gram1040_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram1040_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram1040_right

private def box12112_24_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1040_right 0 0 2 3 (90548682865285) false).map Grid.toRows)
private def box12112_24_gram1062_left : Option (Grid 12) := box12112_24_gram1062_leftRows.map Grid.ofRows
private theorem box12112_24_gram1062_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1040_right 0 0 2 3 (90548682865285) false = box12112_24_gram1062_left := by decide +kernel

private def box12112_24_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1040_right 0 0 2 3 (90548682865285) true).map Grid.toRows)
private def box12112_24_gram1062_right : Option (Grid 12) := box12112_24_gram1062_rightRows.map Grid.ofRows
private theorem box12112_24_gram1062_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1040_right 0 0 2 3 (90548682865285) true = box12112_24_gram1062_right := by decide +kernel

private def box12112_24_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1062_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_24_gram1063_run0 : Option (Grid 12) := box12112_24_gram1063_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1063_run0_eq : (box12112_24_gram1062_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_24_gram1063_run0 := by decide +kernel

private theorem box12112_24_gram1063_run : box12112_24_gram1062_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_24_gram1063_run0 :=
  box12112_24_gram1063_run0_eq

private def box12112_24_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1063_run0 0 0 3 6 (161120077335500) false).map Grid.toRows)
private def box12112_24_gram1063_left : Option (Grid 12) := box12112_24_gram1063_leftRows.map Grid.ofRows
private theorem box12112_24_gram1063_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1063_run0 0 0 3 6 (161120077335500) false = box12112_24_gram1063_left := by decide +kernel

private def box12112_24_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1063_run0 0 0 3 6 (161120077335500) true).map Grid.toRows)
private def box12112_24_gram1063_right : Option (Grid 12) := box12112_24_gram1063_rightRows.map Grid.ofRows
private theorem box12112_24_gram1063_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1063_run0 0 0 3 6 (161120077335500) true = box12112_24_gram1063_right := by decide +kernel

private def box12112_24_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1063_left.bind (run row12112Orientation.signs 6 0xb387b863b3878673b8636130))).map Grid.toRows)
private def box12112_24_gram1064_run0 : Option (Grid 12) := box12112_24_gram1064_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1064_run0_eq : (box12112_24_gram1063_left.bind (run row12112Orientation.signs 6 0xb387b863b3878673b8636130)) = box12112_24_gram1064_run0 := by decide +kernel

private theorem box12112_24_gram1064_run : box12112_24_gram1063_left.bind (run row12112Orientation.signs 6 0xb387b863b3878673b8636130) = box12112_24_gram1064_run0 :=
  box12112_24_gram1064_run0_eq

private def box12112_24_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1064_run0 0 0 2 8 (-72042579107137) false).map Grid.toRows)
private def box12112_24_gram1064_left : Option (Grid 12) := box12112_24_gram1064_leftRows.map Grid.ofRows
private theorem box12112_24_gram1064_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1064_run0 0 0 2 8 (-72042579107137) false = box12112_24_gram1064_left := by decide +kernel

private def box12112_24_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1064_run0 0 0 2 8 (-72042579107137) true).map Grid.toRows)
private def box12112_24_gram1064_right : Option (Grid 12) := box12112_24_gram1064_rightRows.map Grid.ofRows
private theorem box12112_24_gram1064_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1064_run0 0 0 2 8 (-72042579107137) true = box12112_24_gram1064_right := by decide +kernel

private def box12112_24_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1064_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_24_gram1065_run0 : Option (Grid 12) := box12112_24_gram1065_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1065_run0_eq : (box12112_24_gram1064_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_24_gram1065_run0 := by decide +kernel

private theorem box12112_24_gram1065_run : box12112_24_gram1064_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_24_gram1065_run0 :=
  box12112_24_gram1065_run0_eq

private def box12112_24_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1065_run0 0 0 2 3 (58568422174871) false).map Grid.toRows)
private def box12112_24_gram1065_left : Option (Grid 12) := box12112_24_gram1065_leftRows.map Grid.ofRows
private theorem box12112_24_gram1065_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1065_run0 0 0 2 3 (58568422174871) false = box12112_24_gram1065_left := by decide +kernel

private def box12112_24_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1065_run0 0 0 2 3 (58568422174871) true).map Grid.toRows)
private def box12112_24_gram1065_right : Option (Grid 12) := box12112_24_gram1065_rightRows.map Grid.ofRows
private theorem box12112_24_gram1065_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1065_run0 0 0 2 3 (58568422174871) true = box12112_24_gram1065_right := by decide +kernel

private def box12112_24_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1065_left.bind (run row12112Orientation.signs 10 0x32b6b283b873b362b387b873b263b362b263b362))).map Grid.toRows)
private def box12112_24_gram1066_run0 : Option (Grid 12) := box12112_24_gram1066_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1066_run0_eq : (box12112_24_gram1065_left.bind (run row12112Orientation.signs 10 0x32b6b283b873b362b387b873b263b362b263b362)) = box12112_24_gram1066_run0 := by decide +kernel

private theorem box12112_24_gram1066_run : box12112_24_gram1065_left.bind (run row12112Orientation.signs 10 0x32b6b283b873b362b387b873b263b362b263b362) = box12112_24_gram1066_run0 :=
  box12112_24_gram1066_run0_eq

def box12112_24_gram1066 : Tree 12 := .close 10 0x32b6b283b873b362b387b873b263b362b263b362
private theorem box12112_24_gram1066_checked : box12112_24_gram1066.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1065_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1066_run (by decide +kernel)

private def box12112_24_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1065_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b173b263816261322130))).map Grid.toRows)
private def box12112_24_gram1067_run0 : Option (Grid 12) := box12112_24_gram1067_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1067_run0_eq : (box12112_24_gram1065_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b173b263816261322130)) = box12112_24_gram1067_run0 := by decide +kernel

private def box12112_24_gram1067_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1067_run0.bind (run row12112Orientation.signs 3 0xb387b873b263))).map Grid.toRows)
private def box12112_24_gram1067_run32 : Option (Grid 12) := box12112_24_gram1067_run32Rows.map Grid.ofRows
private theorem box12112_24_gram1067_run32_eq : (box12112_24_gram1067_run0.bind (run row12112Orientation.signs 3 0xb387b873b263)) = box12112_24_gram1067_run32 := by decide +kernel

private theorem box12112_24_gram1067_run : box12112_24_gram1065_right.bind (run row12112Orientation.signs 35 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b173b263816261322130) = box12112_24_gram1067_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b173b263816261322130 box12112_24_gram1067_run0_eq (box12112_24_gram1067_run32_eq)

private def box12112_24_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1067_run32 0 0 3 6 (137477200015664) false).map Grid.toRows)
private def box12112_24_gram1067_left : Option (Grid 12) := box12112_24_gram1067_leftRows.map Grid.ofRows
private theorem box12112_24_gram1067_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1067_run32 0 0 3 6 (137477200015664) false = box12112_24_gram1067_left := by decide +kernel

private def box12112_24_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1067_run32 0 0 3 6 (137477200015664) true).map Grid.toRows)
private def box12112_24_gram1067_right : Option (Grid 12) := box12112_24_gram1067_rightRows.map Grid.ofRows
private theorem box12112_24_gram1067_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1067_run32 0 0 3 6 (137477200015664) true = box12112_24_gram1067_right := by decide +kernel

private def box12112_24_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1067_left.bind (run row12112Orientation.signs 7 0x7563726351867683516265326132))).map Grid.toRows)
private def box12112_24_gram1068_run0 : Option (Grid 12) := box12112_24_gram1068_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1068_run0_eq : (box12112_24_gram1067_left.bind (run row12112Orientation.signs 7 0x7563726351867683516265326132)) = box12112_24_gram1068_run0 := by decide +kernel

private theorem box12112_24_gram1068_run : box12112_24_gram1067_left.bind (run row12112Orientation.signs 7 0x7563726351867683516265326132) = box12112_24_gram1068_run0 :=
  box12112_24_gram1068_run0_eq

private def box12112_24_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1068_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram1068_left : Option (Grid 12) := box12112_24_gram1068_leftRows.map Grid.ofRows
private theorem box12112_24_gram1068_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1068_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram1068_left := by decide +kernel

private def box12112_24_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1068_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram1068_right : Option (Grid 12) := box12112_24_gram1068_rightRows.map Grid.ofRows
private theorem box12112_24_gram1068_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1068_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram1068_right := by decide +kernel

private def box12112_24_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1068_left.bind (run row12112Orientation.signs 6 0xb263b372b263b3627285b263))).map Grid.toRows)
private def box12112_24_gram1069_run0 : Option (Grid 12) := box12112_24_gram1069_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1069_run0_eq : (box12112_24_gram1068_left.bind (run row12112Orientation.signs 6 0xb263b372b263b3627285b263)) = box12112_24_gram1069_run0 := by decide +kernel

private theorem box12112_24_gram1069_run : box12112_24_gram1068_left.bind (run row12112Orientation.signs 6 0xb263b372b263b3627285b263) = box12112_24_gram1069_run0 :=
  box12112_24_gram1069_run0_eq

private def box12112_24_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1069_run0 0 0 2 3 (74558552520078) false).map Grid.toRows)
private def box12112_24_gram1069_left : Option (Grid 12) := box12112_24_gram1069_leftRows.map Grid.ofRows
private theorem box12112_24_gram1069_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1069_run0 0 0 2 3 (74558552520078) false = box12112_24_gram1069_left := by decide +kernel

private def box12112_24_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1069_run0 0 0 2 3 (74558552520078) true).map Grid.toRows)
private def box12112_24_gram1069_right : Option (Grid 12) := box12112_24_gram1069_rightRows.map Grid.ofRows
private theorem box12112_24_gram1069_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1069_run0 0 0 2 3 (74558552520078) true = box12112_24_gram1069_right := by decide +kernel

private def box12112_24_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1069_left.bind (run row12112Orientation.signs 5 0x72b37283b263b372b362))).map Grid.toRows)
private def box12112_24_gram1070_run0 : Option (Grid 12) := box12112_24_gram1070_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1070_run0_eq : (box12112_24_gram1069_left.bind (run row12112Orientation.signs 5 0x72b37283b263b372b362)) = box12112_24_gram1070_run0 := by decide +kernel

private theorem box12112_24_gram1070_run : box12112_24_gram1069_left.bind (run row12112Orientation.signs 5 0x72b37283b263b372b362) = box12112_24_gram1070_run0 :=
  box12112_24_gram1070_run0_eq

def box12112_24_gram1070 : Tree 12 := .close 5 0x72b37283b263b372b362
private theorem box12112_24_gram1070_checked : box12112_24_gram1070.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1069_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1070_run (by decide +kernel)

private def box12112_24_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1069_right.bind (run row12112Orientation.signs 32 0x217371b2b14242b1b241b42142304296b194b17264514031b4214321b980423054ba4296b563b263b453b582b372b172b362b132b0329071645140314321423054ba5386b8738673b563b263b372b3627632b432403143214210b263b372b362403143214210538672b3b263b372b3624391403193b68673b263b372b3624391425176216521b98072857183b8737563b2637263b06370635182b372b362936291628162b06290628062653261325132603292712130))).map Grid.toRows)
private def box12112_24_gram1071_run0 : Option (Grid 12) := box12112_24_gram1071_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1071_run0_eq : (box12112_24_gram1069_right.bind (run row12112Orientation.signs 32 0x217371b2b14242b1b241b42142304296b194b17264514031b4214321b980423054ba4296b563b263b453b582b372b172b362b132b0329071645140314321423054ba5386b8738673b563b263b372b3627632b432403143214210b263b372b362403143214210538672b3b263b372b3624391403193b68673b263b372b3624391425176216521b98072857183b8737563b2637263b06370635182b372b362936291628162b06290628062653261325132603292712130)) = box12112_24_gram1071_run0 := by decide +kernel

private def box12112_24_gram1071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1071_run0.bind (run row12112Orientation.signs 32 0x217371b2b14242b1b241b42142304296b194b17264514031b4214321b980423054ba4296b563b263b453b582b372b172b362b132b0329071645140314321423054ba5386b8738673b563b263b372b3627632b432403143214210b263b372b362403143214210538672b3b263b372b3624391403193b6))).map Grid.toRows)
private def box12112_24_gram1071_run32 : Option (Grid 12) := box12112_24_gram1071_run32Rows.map Grid.ofRows
private theorem box12112_24_gram1071_run32_eq : (box12112_24_gram1071_run0.bind (run row12112Orientation.signs 32 0x217371b2b14242b1b241b42142304296b194b17264514031b4214321b980423054ba4296b563b263b453b582b372b172b362b132b0329071645140314321423054ba5386b8738673b563b263b372b3627632b432403143214210b263b372b362403143214210538672b3b263b372b3624391403193b6)) = box12112_24_gram1071_run32 := by decide +kernel

private def box12112_24_gram1071_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1071_run32.bind (run row12112Orientation.signs 27 0x217371b2b14242b1b241b42142304296b194b17264514031b4214321b980423054ba4296b563b263b453b582b372b172b362b132b032))).map Grid.toRows)
private def box12112_24_gram1071_run64 : Option (Grid 12) := box12112_24_gram1071_run64Rows.map Grid.ofRows
private theorem box12112_24_gram1071_run64_eq : (box12112_24_gram1071_run32.bind (run row12112Orientation.signs 27 0x217371b2b14242b1b241b42142304296b194b17264514031b4214321b980423054ba4296b563b263b453b582b372b172b362b132b032)) = box12112_24_gram1071_run64 := by decide +kernel

private theorem box12112_24_gram1071_run : box12112_24_gram1069_right.bind (run row12112Orientation.signs 91 0x217371b2b14242b1b241b42142304296b194b17264514031b4214321b980423054ba4296b563b263b453b582b372b172b362b132b0329071645140314321423054ba5386b8738673b563b263b372b3627632b432403143214210b263b372b362403143214210538672b3b263b372b3624391403193b68673b263b372b3624391425176216521b98072857183b8737563b2637263b06370635182b372b362936291628162b06290628062653261325132603292712130) = box12112_24_gram1071_run64 :=
  run_from_eq row12112Orientation.signs 32 59 0x217371b2b14242b1b241b42142304296b194b17264514031b4214321b980423054ba4296b563b263b453b582b372b172b362b132b0329071645140314321423054ba5386b8738673b563b263b372b3627632b432403143214210b263b372b362403143214210538672b3b263b372b3624391403193b68673b263b372b3624391425176216521b98072857183b8737563b2637263b06370635182b372b362936291628162b06290628062653261325132603292712130 box12112_24_gram1071_run0_eq (run_from_eq row12112Orientation.signs 32 27 0x217371b2b14242b1b241b42142304296b194b17264514031b4214321b980423054ba4296b563b263b453b582b372b172b362b132b0329071645140314321423054ba5386b8738673b563b263b372b3627632b432403143214210b263b372b362403143214210538672b3b263b372b3624391403193b6 box12112_24_gram1071_run32_eq (box12112_24_gram1071_run64_eq))

def box12112_24_gram1071 : Tree 12 := .close 91 0x217371b2b14242b1b241b42142304296b194b17264514031b4214321b980423054ba4296b563b263b453b582b372b172b362b132b0329071645140314321423054ba5386b8738673b563b263b372b3627632b432403143214210b263b372b362403143214210538672b3b263b372b3624391403193b68673b263b372b3624391425176216521b98072857183b8737563b2637263b06370635182b372b362936291628162b06290628062653261325132603292712130
private theorem box12112_24_gram1071_checked : box12112_24_gram1071.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1069_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1071_run (by decide +kernel)

def box12112_24_gram1069 : Tree 12 := .split 6 0xb263b372b263b3627285b263 2 3 (74558552520078) box12112_24_gram1070 box12112_24_gram1071
private theorem box12112_24_gram1069_checked : box12112_24_gram1069.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1068_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1069_run box12112_24_gram1069_left_eq box12112_24_gram1069_right_eq box12112_24_gram1070_checked box12112_24_gram1071_checked

private def box12112_24_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1068_right.bind (run row12112Orientation.signs 3 0x321021838162))).map Grid.toRows)
private def box12112_24_gram1072_run0 : Option (Grid 12) := box12112_24_gram1072_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1072_run0_eq : (box12112_24_gram1068_right.bind (run row12112Orientation.signs 3 0x321021838162)) = box12112_24_gram1072_run0 := by decide +kernel

private theorem box12112_24_gram1072_run : box12112_24_gram1068_right.bind (run row12112Orientation.signs 3 0x321021838162) = box12112_24_gram1072_run0 :=
  box12112_24_gram1072_run0_eq

def box12112_24_gram1072 : Tree 12 := .close 3 0x321021838162
private theorem box12112_24_gram1072_checked : box12112_24_gram1072.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1068_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1072_run (by decide +kernel)

def box12112_24_gram1068 : Tree 12 := .split 7 0x7563726351867683516265326132 2 8 (-94769787918477) box12112_24_gram1069 box12112_24_gram1072
private theorem box12112_24_gram1068_checked : box12112_24_gram1068.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1067_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1068_run box12112_24_gram1068_left_eq box12112_24_gram1068_right_eq box12112_24_gram1069_checked box12112_24_gram1072_checked

private def box12112_24_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1067_right.bind (run row12112Orientation.signs 32 0xb273b263b372b36232b6b2866385728582b3b8738673b263b362762165212130b38732b65386b28651867285b8738673756372636182b3626532613251328231762181302130b38732b65386b2865186728576836583b873756372638653b362816251628062653261326032))).map Grid.toRows)
private def box12112_24_gram1073_run0 : Option (Grid 12) := box12112_24_gram1073_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1073_run0_eq : (box12112_24_gram1067_right.bind (run row12112Orientation.signs 32 0xb273b263b372b36232b6b2866385728582b3b8738673b263b362762165212130b38732b65386b28651867285b8738673756372636182b3626532613251328231762181302130b38732b65386b2865186728576836583b873756372638653b362816251628062653261326032)) = box12112_24_gram1073_run0 := by decide +kernel

private def box12112_24_gram1073_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1073_run0.bind (run row12112Orientation.signs 22 0xb273b263b372b36232b6b2866385728582b3b8738673b263b362762165212130b38732b65386b28651867285))).map Grid.toRows)
private def box12112_24_gram1073_run32 : Option (Grid 12) := box12112_24_gram1073_run32Rows.map Grid.ofRows
private theorem box12112_24_gram1073_run32_eq : (box12112_24_gram1073_run0.bind (run row12112Orientation.signs 22 0xb273b263b372b36232b6b2866385728582b3b8738673b263b362762165212130b38732b65386b28651867285)) = box12112_24_gram1073_run32 := by decide +kernel

private theorem box12112_24_gram1073_run : box12112_24_gram1067_right.bind (run row12112Orientation.signs 54 0xb273b263b372b36232b6b2866385728582b3b8738673b263b362762165212130b38732b65386b28651867285b8738673756372636182b3626532613251328231762181302130b38732b65386b2865186728576836583b873756372638653b362816251628062653261326032) = box12112_24_gram1073_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb273b263b372b36232b6b2866385728582b3b8738673b263b362762165212130b38732b65386b28651867285b8738673756372636182b3626532613251328231762181302130b38732b65386b2865186728576836583b873756372638653b362816251628062653261326032 box12112_24_gram1073_run0_eq (box12112_24_gram1073_run32_eq)

def box12112_24_gram1073 : Tree 12 := .close 54 0xb273b263b372b36232b6b2866385728582b3b8738673b263b362762165212130b38732b65386b28651867285b8738673756372636182b3626532613251328231762181302130b38732b65386b2865186728576836583b873756372638653b362816251628062653261326032
private theorem box12112_24_gram1073_checked : box12112_24_gram1073.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1067_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1073_run (by decide +kernel)

def box12112_24_gram1067 : Tree 12 := .split 35 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b173b263816261322130 3 6 (137477200015664) box12112_24_gram1068 box12112_24_gram1073
private theorem box12112_24_gram1067_checked : box12112_24_gram1067.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1065_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1067_run box12112_24_gram1067_left_eq box12112_24_gram1067_right_eq box12112_24_gram1068_checked box12112_24_gram1073_checked

def box12112_24_gram1065 : Tree 12 := .split 1 0x6582 2 3 (58568422174871) box12112_24_gram1066 box12112_24_gram1067
private theorem box12112_24_gram1065_checked : box12112_24_gram1065.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1064_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1065_run box12112_24_gram1065_left_eq box12112_24_gram1065_right_eq box12112_24_gram1066_checked box12112_24_gram1067_checked

private def box12112_24_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1064_right.bind (run row12112Orientation.signs 4 0xb387b386b8638620))).map Grid.toRows)
private def box12112_24_gram1074_run0 : Option (Grid 12) := box12112_24_gram1074_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1074_run0_eq : (box12112_24_gram1064_right.bind (run row12112Orientation.signs 4 0xb387b386b8638620)) = box12112_24_gram1074_run0 := by decide +kernel

private theorem box12112_24_gram1074_run : box12112_24_gram1064_right.bind (run row12112Orientation.signs 4 0xb387b386b8638620) = box12112_24_gram1074_run0 :=
  box12112_24_gram1074_run0_eq

def box12112_24_gram1074 : Tree 12 := .close 4 0xb387b386b8638620
private theorem box12112_24_gram1074_checked : box12112_24_gram1074.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1064_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1074_run (by decide +kernel)

def box12112_24_gram1064 : Tree 12 := .split 6 0xb387b863b3878673b8636130 2 8 (-72042579107137) box12112_24_gram1065 box12112_24_gram1074
private theorem box12112_24_gram1064_checked : box12112_24_gram1064.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1063_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1064_run box12112_24_gram1064_left_eq box12112_24_gram1064_right_eq box12112_24_gram1065_checked box12112_24_gram1074_checked

private def box12112_24_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1063_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_24_gram1075_run0 : Option (Grid 12) := box12112_24_gram1075_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1075_run0_eq : (box12112_24_gram1063_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_24_gram1075_run0 := by decide +kernel

private theorem box12112_24_gram1075_run : box12112_24_gram1063_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_24_gram1075_run0 :=
  box12112_24_gram1075_run0_eq

def box12112_24_gram1075 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_24_gram1075_checked : box12112_24_gram1075.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1063_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1075_run (by decide +kernel)

def box12112_24_gram1063 : Tree 12 := .split 1 0x6032 3 6 (161120077335500) box12112_24_gram1064 box12112_24_gram1075
private theorem box12112_24_gram1063_checked : box12112_24_gram1063.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1062_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1063_run box12112_24_gram1063_left_eq box12112_24_gram1063_right_eq box12112_24_gram1064_checked box12112_24_gram1075_checked

private def box12112_24_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1062_right.bind (run row12112Orientation.signs 32 0x728371839162816292718231867391628162613292718231762121303210728386738162613282317621213032107283867381626132823176212130321081627632613221303210728386737632213061203210728321303210425372302130))).map Grid.toRows)
private def box12112_24_gram1076_run0 : Option (Grid 12) := box12112_24_gram1076_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1076_run0_eq : (box12112_24_gram1062_right.bind (run row12112Orientation.signs 32 0x728371839162816292718231867391628162613292718231762121303210728386738162613282317621213032107283867381626132823176212130321081627632613221303210728386737632213061203210728321303210425372302130)) = box12112_24_gram1076_run0 := by decide +kernel

private def box12112_24_gram1076_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1076_run0.bind (run row12112Orientation.signs 16 0x7283718391628162927182318673916281626132927182317621213032107283))).map Grid.toRows)
private def box12112_24_gram1076_run32 : Option (Grid 12) := box12112_24_gram1076_run32Rows.map Grid.ofRows
private theorem box12112_24_gram1076_run32_eq : (box12112_24_gram1076_run0.bind (run row12112Orientation.signs 16 0x7283718391628162927182318673916281626132927182317621213032107283)) = box12112_24_gram1076_run32 := by decide +kernel

private theorem box12112_24_gram1076_run : box12112_24_gram1062_right.bind (run row12112Orientation.signs 48 0x728371839162816292718231867391628162613292718231762121303210728386738162613282317621213032107283867381626132823176212130321081627632613221303210728386737632213061203210728321303210425372302130) = box12112_24_gram1076_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x728371839162816292718231867391628162613292718231762121303210728386738162613282317621213032107283867381626132823176212130321081627632613221303210728386737632213061203210728321303210425372302130 box12112_24_gram1076_run0_eq (box12112_24_gram1076_run32_eq)

private def box12112_24_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1076_run32 0 0 3 6 (161120077335500) false).map Grid.toRows)
private def box12112_24_gram1076_left : Option (Grid 12) := box12112_24_gram1076_leftRows.map Grid.ofRows
private theorem box12112_24_gram1076_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1076_run32 0 0 3 6 (161120077335500) false = box12112_24_gram1076_left := by decide +kernel

private def box12112_24_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1076_run32 0 0 3 6 (161120077335500) true).map Grid.toRows)
private def box12112_24_gram1076_right : Option (Grid 12) := box12112_24_gram1076_rightRows.map Grid.ofRows
private theorem box12112_24_gram1076_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1076_run32 0 0 3 6 (161120077335500) true = box12112_24_gram1076_right := by decide +kernel

private def box12112_24_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1076_left.bind (run row12112Orientation.signs 32 0xb1a48453a142b432b26143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362b432b26140314321b387b1a4b873b172b362a142b432b26142514230b387b1a4b873b362a142b432513240314321423051866532b1324031652143214230b387b873b263b36251424031432142304210b387b873b2636582b3624031432142105198b387b8738673b2634391823140317621b120b387a19495837183b8737263b063b3629362916281624391927176838673b263726393629162613260329271))).map Grid.toRows)
private def box12112_24_gram1077_run0 : Option (Grid 12) := box12112_24_gram1077_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1077_run0_eq : (box12112_24_gram1076_left.bind (run row12112Orientation.signs 32 0xb1a48453a142b432b26143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362b432b26140314321b387b1a4b873b172b362a142b432b26142514230b387b1a4b873b362a142b432513240314321423051866532b1324031652143214230b387b873b263b36251424031432142304210b387b873b2636582b3624031432142105198b387b8738673b2634391823140317621b120b387a19495837183b8737263b063b3629362916281624391927176838673b263726393629162613260329271)) = box12112_24_gram1077_run0 := by decide +kernel

private def box12112_24_gram1077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1077_run0.bind (run row12112Orientation.signs 32 0xb1a48453a142b432b26143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362b432b26140314321b387b1a4b873b172b362a142b432b26142514230b387b1a4b873b362a142b432513240314321423051866532b1324031652143214230b387b873b263b36251424031432142304210b387b873b2636582b362403143214210))).map Grid.toRows)
private def box12112_24_gram1077_run32 : Option (Grid 12) := box12112_24_gram1077_run32Rows.map Grid.ofRows
private theorem box12112_24_gram1077_run32_eq : (box12112_24_gram1077_run0.bind (run row12112Orientation.signs 32 0xb1a48453a142b432b26143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362b432b26140314321b387b1a4b873b172b362a142b432b26142514230b387b1a4b873b362a142b432513240314321423051866532b1324031652143214230b387b873b263b36251424031432142304210b387b873b2636582b362403143214210)) = box12112_24_gram1077_run32 := by decide +kernel

private def box12112_24_gram1077_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1077_run32.bind (run row12112Orientation.signs 32 0xb1a48453a142b432b26143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362b432b26140314321b387b1a4b873b172b362a142b432b26142514230b387b1a4))).map Grid.toRows)
private def box12112_24_gram1077_run64 : Option (Grid 12) := box12112_24_gram1077_run64Rows.map Grid.ofRows
private theorem box12112_24_gram1077_run64_eq : (box12112_24_gram1077_run32.bind (run row12112Orientation.signs 32 0xb1a48453a142b432b26143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362b432b26140314321b387b1a4b873b172b362a142b432b26142514230b387b1a4)) = box12112_24_gram1077_run64 := by decide +kernel

private def box12112_24_gram1077_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1077_run64.bind (run row12112Orientation.signs 7 0xb1a48453a142b432b26143214230))).map Grid.toRows)
private def box12112_24_gram1077_run96 : Option (Grid 12) := box12112_24_gram1077_run96Rows.map Grid.ofRows
private theorem box12112_24_gram1077_run96_eq : (box12112_24_gram1077_run64.bind (run row12112Orientation.signs 7 0xb1a48453a142b432b26143214230)) = box12112_24_gram1077_run96 := by decide +kernel

private theorem box12112_24_gram1077_run : box12112_24_gram1076_left.bind (run row12112Orientation.signs 103 0xb1a48453a142b432b26143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362b432b26140314321b387b1a4b873b172b362a142b432b26142514230b387b1a4b873b362a142b432513240314321423051866532b1324031652143214230b387b873b263b36251424031432142304210b387b873b2636582b3624031432142105198b387b8738673b2634391823140317621b120b387a19495837183b8737263b063b3629362916281624391927176838673b263726393629162613260329271) = box12112_24_gram1077_run96 :=
  run_from_eq row12112Orientation.signs 32 71 0xb1a48453a142b432b26143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362b432b26140314321b387b1a4b873b172b362a142b432b26142514230b387b1a4b873b362a142b432513240314321423051866532b1324031652143214230b387b873b263b36251424031432142304210b387b873b2636582b3624031432142105198b387b8738673b2634391823140317621b120b387a19495837183b8737263b063b3629362916281624391927176838673b263726393629162613260329271 box12112_24_gram1077_run0_eq (run_from_eq row12112Orientation.signs 32 39 0xb1a48453a142b432b26143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362b432b26140314321b387b1a4b873b172b362a142b432b26142514230b387b1a4b873b362a142b432513240314321423051866532b1324031652143214230b387b873b263b36251424031432142304210b387b873b2636582b362403143214210 box12112_24_gram1077_run32_eq (run_from_eq row12112Orientation.signs 32 7 0xb1a48453a142b432b26143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362b432b26140314321b387b1a4b873b172b362a142b432b26142514230b387b1a4 box12112_24_gram1077_run64_eq (box12112_24_gram1077_run96_eq)))

private def box12112_24_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1077_run96 0 0 2 8 (-87179290574611) false).map Grid.toRows)
private def box12112_24_gram1077_left : Option (Grid 12) := box12112_24_gram1077_leftRows.map Grid.ofRows
private theorem box12112_24_gram1077_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1077_run96 0 0 2 8 (-87179290574611) false = box12112_24_gram1077_left := by decide +kernel

private def box12112_24_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1077_run96 0 0 2 8 (-87179290574611) true).map Grid.toRows)
private def box12112_24_gram1077_right : Option (Grid 12) := box12112_24_gram1077_rightRows.map Grid.ofRows
private theorem box12112_24_gram1077_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1077_run96 0 0 2 8 (-87179290574611) true = box12112_24_gram1077_right := by decide +kernel

private def box12112_24_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1077_left.bind (run row12112Orientation.signs 32 0xb062b032b271b241b321b38742967285b873754374b271b2b172b362b1427432643272b1b271b261b4214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b421432142304296b1a484536482b172b2614031b421432142304296b1a46482b1724031b421))).map Grid.toRows)
private def box12112_24_gram1078_run0 : Option (Grid 12) := box12112_24_gram1078_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1078_run0_eq : (box12112_24_gram1077_left.bind (run row12112Orientation.signs 32 0xb062b032b271b241b321b38742967285b873754374b271b2b172b362b1427432643272b1b271b261b4214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b421432142304296b1a484536482b172b2614031b421432142304296b1a46482b1724031b421)) = box12112_24_gram1078_run0 := by decide +kernel

private def box12112_24_gram1078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1078_run0.bind (run row12112Orientation.signs 32 0xb062b032b271b241b321b38742967285b873754374b271b2b172b362b1427432643272b1b271b261b4214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b421))).map Grid.toRows)
private def box12112_24_gram1078_run32 : Option (Grid 12) := box12112_24_gram1078_run32Rows.map Grid.ofRows
private theorem box12112_24_gram1078_run32_eq : (box12112_24_gram1078_run0.bind (run row12112Orientation.signs 32 0xb062b032b271b241b321b38742967285b873754374b271b2b172b362b1427432643272b1b271b261b4214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b421)) = box12112_24_gram1078_run32 := by decide +kernel

private def box12112_24_gram1078_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1078_run32.bind (run row12112Orientation.signs 30 0xb062b032b271b241b321b38742967285b873754374b271b2b172b362b1427432643272b1b271b261b4214321423054bab38742967483b873b172b342))).map Grid.toRows)
private def box12112_24_gram1078_run64 : Option (Grid 12) := box12112_24_gram1078_run64Rows.map Grid.ofRows
private theorem box12112_24_gram1078_run64_eq : (box12112_24_gram1078_run32.bind (run row12112Orientation.signs 30 0xb062b032b271b241b321b38742967285b873754374b271b2b172b362b1427432643272b1b271b261b4214321423054bab38742967483b873b172b342)) = box12112_24_gram1078_run64 := by decide +kernel

private theorem box12112_24_gram1078_run : box12112_24_gram1077_left.bind (run row12112Orientation.signs 94 0xb062b032b271b241b321b38742967285b873754374b271b2b172b362b1427432643272b1b271b261b4214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b421432142304296b1a484536482b172b2614031b421432142304296b1a46482b1724031b421) = box12112_24_gram1078_run64 :=
  run_from_eq row12112Orientation.signs 32 62 0xb062b032b271b241b321b38742967285b873754374b271b2b172b362b1427432643272b1b271b261b4214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b421432142304296b1a484536482b172b2614031b421432142304296b1a46482b1724031b421 box12112_24_gram1078_run0_eq (run_from_eq row12112Orientation.signs 32 30 0xb062b032b271b241b321b38742967285b873754374b271b2b172b362b1427432643272b1b271b261b4214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b421 box12112_24_gram1078_run32_eq (box12112_24_gram1078_run64_eq))

def box12112_24_gram1078 : Tree 12 := .close 94 0xb062b032b271b241b321b38742967285b873754374b271b2b172b362b1427432643272b1b271b261b4214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b421432142304296b1a484536482b172b2614031b421432142304296b1a46482b1724031b421
private theorem box12112_24_gram1078_checked : box12112_24_gram1078.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1077_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1078_run (by decide +kernel)

private def box12112_24_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1077_right.bind (run row12112Orientation.signs 2 0x81628132))).map Grid.toRows)
private def box12112_24_gram1079_run0 : Option (Grid 12) := box12112_24_gram1079_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1079_run0_eq : (box12112_24_gram1077_right.bind (run row12112Orientation.signs 2 0x81628132)) = box12112_24_gram1079_run0 := by decide +kernel

private theorem box12112_24_gram1079_run : box12112_24_gram1077_right.bind (run row12112Orientation.signs 2 0x81628132) = box12112_24_gram1079_run0 :=
  box12112_24_gram1079_run0_eq

def box12112_24_gram1079 : Tree 12 := .close 2 0x81628132
private theorem box12112_24_gram1079_checked : box12112_24_gram1079.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1077_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1079_run (by decide +kernel)

def box12112_24_gram1077 : Tree 12 := .split 103 0xb1a48453a142b432b26143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362b432b26140314321b387b1a4b873b172b362a142b432b26142514230b387b1a4b873b362a142b432513240314321423051866532b1324031652143214230b387b873b263b36251424031432142304210b387b873b2636582b3624031432142105198b387b8738673b2634391823140317621b120b387a19495837183b8737263b063b3629362916281624391927176838673b263726393629162613260329271 2 8 (-87179290574611) box12112_24_gram1078 box12112_24_gram1079
private theorem box12112_24_gram1077_checked : box12112_24_gram1077.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1076_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1077_run box12112_24_gram1077_left_eq box12112_24_gram1077_right_eq box12112_24_gram1078_checked box12112_24_gram1079_checked

private def box12112_24_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1076_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_24_gram1080_run0 : Option (Grid 12) := box12112_24_gram1080_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1080_run0_eq : (box12112_24_gram1076_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_24_gram1080_run0 := by decide +kernel

private theorem box12112_24_gram1080_run : box12112_24_gram1076_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_24_gram1080_run0 :=
  box12112_24_gram1080_run0_eq

def box12112_24_gram1080 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_24_gram1080_checked : box12112_24_gram1080.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1076_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1080_run (by decide +kernel)

def box12112_24_gram1076 : Tree 12 := .split 48 0x728371839162816292718231867391628162613292718231762121303210728386738162613282317621213032107283867381626132823176212130321081627632613221303210728386737632213061203210728321303210425372302130 3 6 (161120077335500) box12112_24_gram1077 box12112_24_gram1080
private theorem box12112_24_gram1076_checked : box12112_24_gram1076.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1062_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1076_run box12112_24_gram1076_left_eq box12112_24_gram1076_right_eq box12112_24_gram1077_checked box12112_24_gram1080_checked

def box12112_24_gram1062 : Tree 12 := .split 0 0x0 2 3 (90548682865285) box12112_24_gram1063 box12112_24_gram1076
theorem box12112_24_gram1062_checked : box12112_24_gram1062.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1040_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1062_run box12112_24_gram1062_left_eq box12112_24_gram1062_right_eq box12112_24_gram1063_checked box12112_24_gram1076_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
