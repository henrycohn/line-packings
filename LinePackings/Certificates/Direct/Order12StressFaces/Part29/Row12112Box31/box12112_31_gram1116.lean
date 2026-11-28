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
private def box12112_31_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1052_right.bind (run row12112Orientation.signs 6 0x51207683b263506365326032))).map Grid.toRows)
private def box12112_31_gram1116_run0 : Option (Grid 12) := box12112_31_gram1116_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1116_run0_eq : (box12112_31_gram1052_right.bind (run row12112Orientation.signs 6 0x51207683b263506365326032)) = box12112_31_gram1116_run0 := by decide +kernel

private theorem box12112_31_gram1116_run : box12112_31_gram1052_right.bind (run row12112Orientation.signs 6 0x51207683b263506365326032) = box12112_31_gram1116_run0 :=
  box12112_31_gram1116_run0_eq

private def box12112_31_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1116_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram1116_left : Option (Grid 12) := box12112_31_gram1116_leftRows.map Grid.ofRows
private theorem box12112_31_gram1116_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1116_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram1116_left := by decide +kernel

private def box12112_31_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1116_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram1116_right : Option (Grid 12) := box12112_31_gram1116_rightRows.map Grid.ofRows
private theorem box12112_31_gram1116_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1116_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram1116_right := by decide +kernel

private theorem box12112_31_gram1117_run : box12112_31_gram1116_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1116_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1116_left

private def box12112_31_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1116_left 0 0 2 3 (77678484929731) false).map Grid.toRows)
private def box12112_31_gram1117_left : Option (Grid 12) := box12112_31_gram1117_leftRows.map Grid.ofRows
private theorem box12112_31_gram1117_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1116_left 0 0 2 3 (77678484929731) false = box12112_31_gram1117_left := by decide +kernel

private def box12112_31_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1116_left 0 0 2 3 (77678484929731) true).map Grid.toRows)
private def box12112_31_gram1117_right : Option (Grid 12) := box12112_31_gram1117_rightRows.map Grid.ofRows
private theorem box12112_31_gram1117_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1116_left 0 0 2 3 (77678484929731) true = box12112_31_gram1117_right := by decide +kernel

private def box12112_31_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1117_left.bind (run row12112Orientation.signs 3 0xb16261322130))).map Grid.toRows)
private def box12112_31_gram1118_run0 : Option (Grid 12) := box12112_31_gram1118_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1118_run0_eq : (box12112_31_gram1117_left.bind (run row12112Orientation.signs 3 0xb16261322130)) = box12112_31_gram1118_run0 := by decide +kernel

private theorem box12112_31_gram1118_run : box12112_31_gram1117_left.bind (run row12112Orientation.signs 3 0xb16261322130) = box12112_31_gram1118_run0 :=
  box12112_31_gram1118_run0_eq

private def box12112_31_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1118_run0 0 0 3 6 (57385793225457) false).map Grid.toRows)
private def box12112_31_gram1118_left : Option (Grid 12) := box12112_31_gram1118_leftRows.map Grid.ofRows
private theorem box12112_31_gram1118_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1118_run0 0 0 3 6 (57385793225457) false = box12112_31_gram1118_left := by decide +kernel

private def box12112_31_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1118_run0 0 0 3 6 (57385793225457) true).map Grid.toRows)
private def box12112_31_gram1118_right : Option (Grid 12) := box12112_31_gram1118_rightRows.map Grid.ofRows
private theorem box12112_31_gram1118_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1118_run0 0 0 3 6 (57385793225457) true = box12112_31_gram1118_right := by decide +kernel

private def box12112_31_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1118_left.bind (run row12112Orientation.signs 11 0x7285756372639163936292717683b263726365326132))).map Grid.toRows)
private def box12112_31_gram1119_run0 : Option (Grid 12) := box12112_31_gram1119_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1119_run0_eq : (box12112_31_gram1118_left.bind (run row12112Orientation.signs 11 0x7285756372639163936292717683b263726365326132)) = box12112_31_gram1119_run0 := by decide +kernel

private theorem box12112_31_gram1119_run : box12112_31_gram1118_left.bind (run row12112Orientation.signs 11 0x7285756372639163936292717683b263726365326132) = box12112_31_gram1119_run0 :=
  box12112_31_gram1119_run0_eq

private def box12112_31_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1119_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1119_left : Option (Grid 12) := box12112_31_gram1119_leftRows.map Grid.ofRows
private theorem box12112_31_gram1119_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1119_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1119_left := by decide +kernel

private def box12112_31_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1119_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1119_right : Option (Grid 12) := box12112_31_gram1119_rightRows.map Grid.ofRows
private theorem box12112_31_gram1119_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1119_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1119_right := by decide +kernel

private def box12112_31_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1119_left.bind (run row12112Orientation.signs 3 0x916292717283))).map Grid.toRows)
private def box12112_31_gram1120_run0 : Option (Grid 12) := box12112_31_gram1120_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1120_run0_eq : (box12112_31_gram1119_left.bind (run row12112Orientation.signs 3 0x916292717283)) = box12112_31_gram1120_run0 := by decide +kernel

private theorem box12112_31_gram1120_run : box12112_31_gram1119_left.bind (run row12112Orientation.signs 3 0x916292717283) = box12112_31_gram1120_run0 :=
  box12112_31_gram1120_run0_eq

private def box12112_31_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1120_run0 0 0 2 3 (69803088129441) false).map Grid.toRows)
private def box12112_31_gram1120_left : Option (Grid 12) := box12112_31_gram1120_leftRows.map Grid.ofRows
private theorem box12112_31_gram1120_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1120_run0 0 0 2 3 (69803088129441) false = box12112_31_gram1120_left := by decide +kernel

private def box12112_31_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1120_run0 0 0 2 3 (69803088129441) true).map Grid.toRows)
private def box12112_31_gram1120_right : Option (Grid 12) := box12112_31_gram1120_rightRows.map Grid.ofRows
private theorem box12112_31_gram1120_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1120_run0 0 0 2 3 (69803088129441) true = box12112_31_gram1120_right := by decide +kernel

private def box12112_31_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1120_left.bind (run row12112Orientation.signs 20 0x217371b272b1b271b1a5b563b263b372b172653271325132a1947283b26353829162613292712130))).map Grid.toRows)
private def box12112_31_gram1121_run0 : Option (Grid 12) := box12112_31_gram1121_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1121_run0_eq : (box12112_31_gram1120_left.bind (run row12112Orientation.signs 20 0x217371b272b1b271b1a5b563b263b372b172653271325132a1947283b26353829162613292712130)) = box12112_31_gram1121_run0 := by decide +kernel

private theorem box12112_31_gram1121_run : box12112_31_gram1120_left.bind (run row12112Orientation.signs 20 0x217371b272b1b271b1a5b563b263b372b172653271325132a1947283b26353829162613292712130) = box12112_31_gram1121_run0 :=
  box12112_31_gram1121_run0_eq

def box12112_31_gram1121 : Tree 12 := .close 20 0x217371b272b1b271b1a5b563b263b372b172653271325132a1947283b26353829162613292712130
private theorem box12112_31_gram1121_checked : box12112_31_gram1121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1120_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1121_run (by decide +kernel)

private def box12112_31_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1120_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372728575217283718381528132513292712130))).map Grid.toRows)
private def box12112_31_gram1122_run0 : Option (Grid 12) := box12112_31_gram1122_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1122_run0_eq : (box12112_31_gram1120_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372728575217283718381528132513292712130)) = box12112_31_gram1122_run0 := by decide +kernel

private theorem box12112_31_gram1122_run : box12112_31_gram1120_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372728575217283718381528132513292712130) = box12112_31_gram1122_run0 :=
  box12112_31_gram1122_run0_eq

private def box12112_31_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1122_run0 0 0 3 6 (51527598439919) false).map Grid.toRows)
private def box12112_31_gram1122_left : Option (Grid 12) := box12112_31_gram1122_leftRows.map Grid.ofRows
private theorem box12112_31_gram1122_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1122_run0 0 0 3 6 (51527598439919) false = box12112_31_gram1122_left := by decide +kernel

private def box12112_31_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1122_run0 0 0 3 6 (51527598439919) true).map Grid.toRows)
private def box12112_31_gram1122_right : Option (Grid 12) := box12112_31_gram1122_rightRows.map Grid.ofRows
private theorem box12112_31_gram1122_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1122_run0 0 0 3 6 (51527598439919) true = box12112_31_gram1122_right := by decide +kernel

private def box12112_31_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1122_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b37293629261b26391626132))).map Grid.toRows)
private def box12112_31_gram1123_run0 : Option (Grid 12) := box12112_31_gram1123_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1123_run0_eq : (box12112_31_gram1122_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b37293629261b26391626132)) = box12112_31_gram1123_run0 := by decide +kernel

private theorem box12112_31_gram1123_run : box12112_31_gram1122_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b37293629261b26391626132) = box12112_31_gram1123_run0 :=
  box12112_31_gram1123_run0_eq

private def box12112_31_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1123_run0 0 0 2 8 (-114460207341170) false).map Grid.toRows)
private def box12112_31_gram1123_left : Option (Grid 12) := box12112_31_gram1123_leftRows.map Grid.ofRows
private theorem box12112_31_gram1123_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1123_run0 0 0 2 8 (-114460207341170) false = box12112_31_gram1123_left := by decide +kernel

private def box12112_31_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1123_run0 0 0 2 8 (-114460207341170) true).map Grid.toRows)
private def box12112_31_gram1123_right : Option (Grid 12) := box12112_31_gram1123_rightRows.map Grid.ofRows
private theorem box12112_31_gram1123_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1123_run0 0 0 2 8 (-114460207341170) true = box12112_31_gram1123_right := by decide +kernel

private def box12112_31_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1123_left.bind (run row12112Orientation.signs 21 0x85323251532151bab1a5a194b563a982b372b172653271325132a251a19472839183b2635382b3728132))).map Grid.toRows)
private def box12112_31_gram1124_run0 : Option (Grid 12) := box12112_31_gram1124_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1124_run0_eq : (box12112_31_gram1123_left.bind (run row12112Orientation.signs 21 0x85323251532151bab1a5a194b563a982b372b172653271325132a251a19472839183b2635382b3728132)) = box12112_31_gram1124_run0 := by decide +kernel

private theorem box12112_31_gram1124_run : box12112_31_gram1123_left.bind (run row12112Orientation.signs 21 0x85323251532151bab1a5a194b563a982b372b172653271325132a251a19472839183b2635382b3728132) = box12112_31_gram1124_run0 :=
  box12112_31_gram1124_run0_eq

def box12112_31_gram1124 : Tree 12 := .close 21 0x85323251532151bab1a5a194b563a982b372b172653271325132a251a19472839183b2635382b3728132
private theorem box12112_31_gram1124_checked : box12112_31_gram1124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1123_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1124_run (by decide +kernel)

private def box12112_31_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1123_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5635182b372b172653281327132728353828152))).map Grid.toRows)
private def box12112_31_gram1125_run0 : Option (Grid 12) := box12112_31_gram1125_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1125_run0_eq : (box12112_31_gram1123_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5635182b372b172653281327132728353828152)) = box12112_31_gram1125_run0 := by decide +kernel

private theorem box12112_31_gram1125_run : box12112_31_gram1123_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5635182b372b172653281327132728353828152) = box12112_31_gram1125_run0 :=
  box12112_31_gram1125_run0_eq

def box12112_31_gram1125 : Tree 12 := .close 12 0xb1a5a194b5635182b372b172653281327132728353828152
private theorem box12112_31_gram1125_checked : box12112_31_gram1125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1123_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1125_run (by decide +kernel)

def box12112_31_gram1123 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b37293629261b26391626132 2 8 (-114460207341170) box12112_31_gram1124 box12112_31_gram1125
private theorem box12112_31_gram1123_checked : box12112_31_gram1123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1122_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1123_run box12112_31_gram1123_left_eq box12112_31_gram1123_right_eq box12112_31_gram1124_checked box12112_31_gram1125_checked

private def box12112_31_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1122_right.bind (run row12112Orientation.signs 32 0xb142b43242616451425154ba6194b563b4634263b172b4324361432164304210b263b372403143214210b263b37243914031b263b372936243919261b263b37293629162653261326032))).map Grid.toRows)
private def box12112_31_gram1126_run0 : Option (Grid 12) := box12112_31_gram1126_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1126_run0_eq : (box12112_31_gram1122_right.bind (run row12112Orientation.signs 32 0xb142b43242616451425154ba6194b563b4634263b172b4324361432164304210b263b372403143214210b263b37243914031b263b372936243919261b263b37293629162653261326032)) = box12112_31_gram1126_run0 := by decide +kernel

private def box12112_31_gram1126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1126_run0.bind (run row12112Orientation.signs 5 0xb142b432426164514251))).map Grid.toRows)
private def box12112_31_gram1126_run32 : Option (Grid 12) := box12112_31_gram1126_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1126_run32_eq : (box12112_31_gram1126_run0.bind (run row12112Orientation.signs 5 0xb142b432426164514251)) = box12112_31_gram1126_run32 := by decide +kernel

private theorem box12112_31_gram1126_run : box12112_31_gram1122_right.bind (run row12112Orientation.signs 37 0xb142b43242616451425154ba6194b563b4634263b172b4324361432164304210b263b372403143214210b263b37243914031b263b372936243919261b263b37293629162653261326032) = box12112_31_gram1126_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb142b43242616451425154ba6194b563b4634263b172b4324361432164304210b263b372403143214210b263b37243914031b263b372936243919261b263b37293629162653261326032 box12112_31_gram1126_run0_eq (box12112_31_gram1126_run32_eq)

def box12112_31_gram1126 : Tree 12 := .close 37 0xb142b43242616451425154ba6194b563b4634263b172b4324361432164304210b263b372403143214210b263b37243914031b263b372936243919261b263b37293629162653261326032
private theorem box12112_31_gram1126_checked : box12112_31_gram1126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1122_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1126_run (by decide +kernel)

def box12112_31_gram1122 : Tree 12 := .split 13 0xb263b372b263b372728575217283718381528132513292712130 3 6 (51527598439919) box12112_31_gram1123 box12112_31_gram1126
private theorem box12112_31_gram1122_checked : box12112_31_gram1122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1120_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1122_run box12112_31_gram1122_left_eq box12112_31_gram1122_right_eq box12112_31_gram1123_checked box12112_31_gram1126_checked

def box12112_31_gram1120 : Tree 12 := .split 3 0x916292717283 2 3 (69803088129441) box12112_31_gram1121 box12112_31_gram1122
private theorem box12112_31_gram1120_checked : box12112_31_gram1120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1119_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1120_run box12112_31_gram1120_left_eq box12112_31_gram1120_right_eq box12112_31_gram1121_checked box12112_31_gram1122_checked

private def box12112_31_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1119_right.bind (run row12112Orientation.signs 32 0xb1949164b963b482b3728452b142b432648143815461423151ba4296b986a186a8b584656194b863b563b26343b29182b372b17293626532b132813251326481425154969586938653869286a6858465b26381636582b3728632713251324285728353828652))).map Grid.toRows)
private def box12112_31_gram1127_run0 : Option (Grid 12) := box12112_31_gram1127_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1127_run0_eq : (box12112_31_gram1119_right.bind (run row12112Orientation.signs 32 0xb1949164b963b482b3728452b142b432648143815461423151ba4296b986a186a8b584656194b863b563b26343b29182b372b17293626532b132813251326481425154969586938653869286a6858465b26381636582b3728632713251324285728353828652)) = box12112_31_gram1127_run0 := by decide +kernel

private def box12112_31_gram1127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1127_run0.bind (run row12112Orientation.signs 19 0xb1949164b963b482b3728452b142b432648143815461423151ba4296b986a186a8b584656194))).map Grid.toRows)
private def box12112_31_gram1127_run32 : Option (Grid 12) := box12112_31_gram1127_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1127_run32_eq : (box12112_31_gram1127_run0.bind (run row12112Orientation.signs 19 0xb1949164b963b482b3728452b142b432648143815461423151ba4296b986a186a8b584656194)) = box12112_31_gram1127_run32 := by decide +kernel

private theorem box12112_31_gram1127_run : box12112_31_gram1119_right.bind (run row12112Orientation.signs 51 0xb1949164b963b482b3728452b142b432648143815461423151ba4296b986a186a8b584656194b863b563b26343b29182b372b17293626532b132813251326481425154969586938653869286a6858465b26381636582b3728632713251324285728353828652) = box12112_31_gram1127_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb1949164b963b482b3728452b142b432648143815461423151ba4296b986a186a8b584656194b863b563b26343b29182b372b17293626532b132813251326481425154969586938653869286a6858465b26381636582b3728632713251324285728353828652 box12112_31_gram1127_run0_eq (box12112_31_gram1127_run32_eq)

def box12112_31_gram1127 : Tree 12 := .close 51 0xb1949164b963b482b3728452b142b432648143815461423151ba4296b986a186a8b584656194b863b563b26343b29182b372b17293626532b132813251326481425154969586938653869286a6858465b26381636582b3728632713251324285728353828652
private theorem box12112_31_gram1127_checked : box12112_31_gram1127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1119_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1127_run (by decide +kernel)

def box12112_31_gram1119 : Tree 12 := .split 11 0x7285756372639163936292717683b263726365326132 2 8 (-108857933793625) box12112_31_gram1120 box12112_31_gram1127
private theorem box12112_31_gram1119_checked : box12112_31_gram1119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1118_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1119_run box12112_31_gram1119_left_eq box12112_31_gram1119_right_eq box12112_31_gram1120_checked box12112_31_gram1127_checked

private def box12112_31_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1118_right.bind (run row12112Orientation.signs 4 0x7563726376836532))).map Grid.toRows)
private def box12112_31_gram1128_run0 : Option (Grid 12) := box12112_31_gram1128_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1128_run0_eq : (box12112_31_gram1118_right.bind (run row12112Orientation.signs 4 0x7563726376836532)) = box12112_31_gram1128_run0 := by decide +kernel

private theorem box12112_31_gram1128_run : box12112_31_gram1118_right.bind (run row12112Orientation.signs 4 0x7563726376836532) = box12112_31_gram1128_run0 :=
  box12112_31_gram1128_run0_eq

private def box12112_31_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1128_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1128_left : Option (Grid 12) := box12112_31_gram1128_leftRows.map Grid.ofRows
private theorem box12112_31_gram1128_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1128_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1128_left := by decide +kernel

private def box12112_31_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1128_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1128_right : Option (Grid 12) := box12112_31_gram1128_rightRows.map Grid.ofRows
private theorem box12112_31_gram1128_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1128_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1128_right := by decide +kernel

private def box12112_31_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1128_left.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b2637285))).map Grid.toRows)
private def box12112_31_gram1129_run0 : Option (Grid 12) := box12112_31_gram1129_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1129_run0_eq : (box12112_31_gram1128_left.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b2637285)) = box12112_31_gram1129_run0 := by decide +kernel

private theorem box12112_31_gram1129_run : box12112_31_gram1128_left.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b2637285) = box12112_31_gram1129_run0 :=
  box12112_31_gram1129_run0_eq

private def box12112_31_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1129_run0 0 0 2 3 (69803088129441) false).map Grid.toRows)
private def box12112_31_gram1129_left : Option (Grid 12) := box12112_31_gram1129_leftRows.map Grid.ofRows
private theorem box12112_31_gram1129_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1129_run0 0 0 2 3 (69803088129441) false = box12112_31_gram1129_left := by decide +kernel

private def box12112_31_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1129_run0 0 0 2 3 (69803088129441) true).map Grid.toRows)
private def box12112_31_gram1129_right : Option (Grid 12) := box12112_31_gram1129_rightRows.map Grid.ofRows
private theorem box12112_31_gram1129_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1129_run0 0 0 2 3 (69803088129441) true = box12112_31_gram1129_right := by decide +kernel

private def box12112_31_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1129_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372b172653271325132a1947283b26372635382b3729162613292712130))).map Grid.toRows)
private def box12112_31_gram1130_run0 : Option (Grid 12) := box12112_31_gram1130_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1130_run0_eq : (box12112_31_gram1129_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372b172653271325132a1947283b26372635382b3729162613292712130)) = box12112_31_gram1130_run0 := by decide +kernel

private theorem box12112_31_gram1130_run : box12112_31_gram1129_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372b172653271325132a1947283b26372635382b3729162613292712130) = box12112_31_gram1130_run0 :=
  box12112_31_gram1130_run0_eq

def box12112_31_gram1130 : Tree 12 := .close 17 0xb1a5b563b372b172653271325132a1947283b26372635382b3729162613292712130
private theorem box12112_31_gram1130_checked : box12112_31_gram1130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1129_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1130_run (by decide +kernel)

private def box12112_31_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1129_right.bind (run row12112Orientation.signs 32 0xb241b421b2634263b372b17242514321423054ba4296b563b263b372b4324031432164304210b263b372403143217285b263b37243917521421072837183b263b372936291628152813261325132603292712130))).map Grid.toRows)
private def box12112_31_gram1131_run0 : Option (Grid 12) := box12112_31_gram1131_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1131_run0_eq : (box12112_31_gram1129_right.bind (run row12112Orientation.signs 32 0xb241b421b2634263b372b17242514321423054ba4296b563b263b372b4324031432164304210b263b372403143217285b263b37243917521421072837183b263b372936291628152813261325132603292712130)) = box12112_31_gram1131_run0 := by decide +kernel

private def box12112_31_gram1131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1131_run0.bind (run row12112Orientation.signs 10 0xb241b421b2634263b372b17242514321423054ba))).map Grid.toRows)
private def box12112_31_gram1131_run32 : Option (Grid 12) := box12112_31_gram1131_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1131_run32_eq : (box12112_31_gram1131_run0.bind (run row12112Orientation.signs 10 0xb241b421b2634263b372b17242514321423054ba)) = box12112_31_gram1131_run32 := by decide +kernel

private theorem box12112_31_gram1131_run : box12112_31_gram1129_right.bind (run row12112Orientation.signs 42 0xb241b421b2634263b372b17242514321423054ba4296b563b263b372b4324031432164304210b263b372403143217285b263b37243917521421072837183b263b372936291628152813261325132603292712130) = box12112_31_gram1131_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb241b421b2634263b372b17242514321423054ba4296b563b263b372b4324031432164304210b263b372403143217285b263b37243917521421072837183b263b372936291628152813261325132603292712130 box12112_31_gram1131_run0_eq (box12112_31_gram1131_run32_eq)

def box12112_31_gram1131 : Tree 12 := .close 42 0xb241b421b2634263b372b17242514321423054ba4296b563b263b372b4324031432164304210b263b372403143217285b263b37243917521421072837183b263b372936291628152813261325132603292712130
private theorem box12112_31_gram1131_checked : box12112_31_gram1131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1129_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1131_run (by decide +kernel)

def box12112_31_gram1129 : Tree 12 := .split 8 0xb263b372b263b372b263b372b2637285 2 3 (69803088129441) box12112_31_gram1130 box12112_31_gram1131
private theorem box12112_31_gram1129_checked : box12112_31_gram1129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1128_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1129_run box12112_31_gram1129_left_eq box12112_31_gram1129_right_eq box12112_31_gram1130_checked box12112_31_gram1131_checked

private def box12112_31_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1128_right.bind (run row12112Orientation.signs 24 0x814281324281846142512130549884969586328684658263816386326532613251325496958642856582638253828652))).map Grid.toRows)
private def box12112_31_gram1132_run0 : Option (Grid 12) := box12112_31_gram1132_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1132_run0_eq : (box12112_31_gram1128_right.bind (run row12112Orientation.signs 24 0x814281324281846142512130549884969586328684658263816386326532613251325496958642856582638253828652)) = box12112_31_gram1132_run0 := by decide +kernel

private theorem box12112_31_gram1132_run : box12112_31_gram1128_right.bind (run row12112Orientation.signs 24 0x814281324281846142512130549884969586328684658263816386326532613251325496958642856582638253828652) = box12112_31_gram1132_run0 :=
  box12112_31_gram1132_run0_eq

def box12112_31_gram1132 : Tree 12 := .close 24 0x814281324281846142512130549884969586328684658263816386326532613251325496958642856582638253828652
private theorem box12112_31_gram1132_checked : box12112_31_gram1132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1128_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1132_run (by decide +kernel)

def box12112_31_gram1128 : Tree 12 := .split 4 0x7563726376836532 2 8 (-108857933793625) box12112_31_gram1129 box12112_31_gram1132
private theorem box12112_31_gram1128_checked : box12112_31_gram1128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1118_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1128_run box12112_31_gram1128_left_eq box12112_31_gram1128_right_eq box12112_31_gram1129_checked box12112_31_gram1132_checked

def box12112_31_gram1118 : Tree 12 := .split 3 0xb16261322130 3 6 (57385793225457) box12112_31_gram1119 box12112_31_gram1128
private theorem box12112_31_gram1118_checked : box12112_31_gram1118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1117_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1118_run box12112_31_gram1118_left_eq box12112_31_gram1118_right_eq box12112_31_gram1119_checked box12112_31_gram1128_checked

private def box12112_31_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1117_right.bind (run row12112Orientation.signs 7 0x92717283b1626132513272302130))).map Grid.toRows)
private def box12112_31_gram1133_run0 : Option (Grid 12) := box12112_31_gram1133_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1133_run0_eq : (box12112_31_gram1117_right.bind (run row12112Orientation.signs 7 0x92717283b1626132513272302130)) = box12112_31_gram1133_run0 := by decide +kernel

private theorem box12112_31_gram1133_run : box12112_31_gram1117_right.bind (run row12112Orientation.signs 7 0x92717283b1626132513272302130) = box12112_31_gram1133_run0 :=
  box12112_31_gram1133_run0_eq

private def box12112_31_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1133_run0 0 0 3 6 (57385793225457) false).map Grid.toRows)
private def box12112_31_gram1133_left : Option (Grid 12) := box12112_31_gram1133_leftRows.map Grid.ofRows
private theorem box12112_31_gram1133_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1133_run0 0 0 3 6 (57385793225457) false = box12112_31_gram1133_left := by decide +kernel

private def box12112_31_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1133_run0 0 0 3 6 (57385793225457) true).map Grid.toRows)
private def box12112_31_gram1133_right : Option (Grid 12) := box12112_31_gram1133_rightRows.map Grid.ofRows
private theorem box12112_31_gram1133_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1133_run0 0 0 3 6 (57385793225457) true = box12112_31_gram1133_right := by decide +kernel

private def box12112_31_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1133_left.bind (run row12112Orientation.signs 4 0x9162927191639362))).map Grid.toRows)
private def box12112_31_gram1134_run0 : Option (Grid 12) := box12112_31_gram1134_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1134_run0_eq : (box12112_31_gram1133_left.bind (run row12112Orientation.signs 4 0x9162927191639362)) = box12112_31_gram1134_run0 := by decide +kernel

private theorem box12112_31_gram1134_run : box12112_31_gram1133_left.bind (run row12112Orientation.signs 4 0x9162927191639362) = box12112_31_gram1134_run0 :=
  box12112_31_gram1134_run0_eq

private def box12112_31_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1134_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1134_left : Option (Grid 12) := box12112_31_gram1134_leftRows.map Grid.ofRows
private theorem box12112_31_gram1134_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1134_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1134_left := by decide +kernel

private def box12112_31_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1134_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1134_right : Option (Grid 12) := box12112_31_gram1134_rightRows.map Grid.ofRows
private theorem box12112_31_gram1134_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1134_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1134_right := by decide +kernel

private theorem box12112_31_gram1135_run : box12112_31_gram1134_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1134_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1134_left

private def box12112_31_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1134_left 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1135_left : Option (Grid 12) := box12112_31_gram1135_leftRows.map Grid.ofRows
private theorem box12112_31_gram1135_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1134_left 0 0 2 3 (85553881730021) false = box12112_31_gram1135_left := by decide +kernel

private def box12112_31_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1134_left 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1135_right : Option (Grid 12) := box12112_31_gram1135_rightRows.map Grid.ofRows
private theorem box12112_31_gram1135_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1134_left 0 0 2 3 (85553881730021) true = box12112_31_gram1135_right := by decide +kernel

private def box12112_31_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1135_left.bind (run row12112Orientation.signs 21 0x603163216194643040634031432142104031432143914251421091839362813261325132603292712130))).map Grid.toRows)
private def box12112_31_gram1136_run0 : Option (Grid 12) := box12112_31_gram1136_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1136_run0_eq : (box12112_31_gram1135_left.bind (run row12112Orientation.signs 21 0x603163216194643040634031432142104031432143914251421091839362813261325132603292712130)) = box12112_31_gram1136_run0 := by decide +kernel

private theorem box12112_31_gram1136_run : box12112_31_gram1135_left.bind (run row12112Orientation.signs 21 0x603163216194643040634031432142104031432143914251421091839362813261325132603292712130) = box12112_31_gram1136_run0 :=
  box12112_31_gram1136_run0_eq

def box12112_31_gram1136 : Tree 12 := .close 21 0x603163216194643040634031432142104031432143914251421091839362813261325132603292712130
private theorem box12112_31_gram1136_checked : box12112_31_gram1136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1135_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1136_run (by decide +kernel)

private def box12112_31_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1135_right.bind (run row12112Orientation.signs 13 0x6194643040634031432143914210918342538132613260322130))).map Grid.toRows)
private def box12112_31_gram1137_run0 : Option (Grid 12) := box12112_31_gram1137_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1137_run0_eq : (box12112_31_gram1135_right.bind (run row12112Orientation.signs 13 0x6194643040634031432143914210918342538132613260322130)) = box12112_31_gram1137_run0 := by decide +kernel

private theorem box12112_31_gram1137_run : box12112_31_gram1135_right.bind (run row12112Orientation.signs 13 0x6194643040634031432143914210918342538132613260322130) = box12112_31_gram1137_run0 :=
  box12112_31_gram1137_run0_eq

def box12112_31_gram1137 : Tree 12 := .close 13 0x6194643040634031432143914210918342538132613260322130
private theorem box12112_31_gram1137_checked : box12112_31_gram1137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1135_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1137_run (by decide +kernel)

def box12112_31_gram1135 : Tree 12 := .split 0 0x0 2 3 (85553881730021) box12112_31_gram1136 box12112_31_gram1137
private theorem box12112_31_gram1135_checked : box12112_31_gram1135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1134_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1135_run box12112_31_gram1135_left_eq box12112_31_gram1135_right_eq box12112_31_gram1136_checked box12112_31_gram1137_checked

private theorem box12112_31_gram1138_run : box12112_31_gram1134_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1134_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1134_right

private def box12112_31_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1134_right 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1138_left : Option (Grid 12) := box12112_31_gram1138_leftRows.map Grid.ofRows
private theorem box12112_31_gram1138_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1134_right 0 0 2 3 (85553881730021) false = box12112_31_gram1138_left := by decide +kernel

private def box12112_31_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1134_right 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1138_right : Option (Grid 12) := box12112_31_gram1138_rightRows.map Grid.ofRows
private theorem box12112_31_gram1138_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1134_right 0 0 2 3 (85553881730021) true = box12112_31_gram1138_right := by decide +kernel

private def box12112_31_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1138_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1949164b563b463b372b172b432648142518431432154969586b3764285b263b3728632763281327132439154614251549672839362865281526532513292617285768375839582538291626132927175212130))).map Grid.toRows)
private def box12112_31_gram1139_run0 : Option (Grid 12) := box12112_31_gram1139_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1139_run0_eq : (box12112_31_gram1138_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1949164b563b463b372b172b432648142518431432154969586b3764285b263b3728632763281327132439154614251549672839362865281526532513292617285768375839582538291626132927175212130)) = box12112_31_gram1139_run0 := by decide +kernel

private def box12112_31_gram1139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1139_run0.bind (run row12112Orientation.signs 12 0xb1a5a1b4a1949164b563b463b372b172b432648142518431))).map Grid.toRows)
private def box12112_31_gram1139_run32 : Option (Grid 12) := box12112_31_gram1139_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1139_run32_eq : (box12112_31_gram1139_run0.bind (run row12112Orientation.signs 12 0xb1a5a1b4a1949164b563b463b372b172b432648142518431)) = box12112_31_gram1139_run32 := by decide +kernel

private theorem box12112_31_gram1139_run : box12112_31_gram1138_left.bind (run row12112Orientation.signs 44 0xb1a5a1b4a1949164b563b463b372b172b432648142518431432154969586b3764285b263b3728632763281327132439154614251549672839362865281526532513292617285768375839582538291626132927175212130) = box12112_31_gram1139_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a5a1b4a1949164b563b463b372b172b432648142518431432154969586b3764285b263b3728632763281327132439154614251549672839362865281526532513292617285768375839582538291626132927175212130 box12112_31_gram1139_run0_eq (box12112_31_gram1139_run32_eq)

def box12112_31_gram1139 : Tree 12 := .close 44 0xb1a5a1b4a1949164b563b463b372b172b432648142518431432154969586b3764285b263b3728632763281327132439154614251549672839362865281526532513292617285768375839582538291626132927175212130
private theorem box12112_31_gram1139_checked : box12112_31_gram1139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1138_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1139_run (by decide +kernel)

private def box12112_31_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1138_right.bind (run row12112Orientation.signs 8 0x92614251421091626132513292712130))).map Grid.toRows)
private def box12112_31_gram1140_run0 : Option (Grid 12) := box12112_31_gram1140_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1140_run0_eq : (box12112_31_gram1138_right.bind (run row12112Orientation.signs 8 0x92614251421091626132513292712130)) = box12112_31_gram1140_run0 := by decide +kernel

private theorem box12112_31_gram1140_run : box12112_31_gram1138_right.bind (run row12112Orientation.signs 8 0x92614251421091626132513292712130) = box12112_31_gram1140_run0 :=
  box12112_31_gram1140_run0_eq

private def box12112_31_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1140_run0 0 0 3 6 (51527598439919) false).map Grid.toRows)
private def box12112_31_gram1140_left : Option (Grid 12) := box12112_31_gram1140_leftRows.map Grid.ofRows
private theorem box12112_31_gram1140_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1140_run0 0 0 3 6 (51527598439919) false = box12112_31_gram1140_left := by decide +kernel

private def box12112_31_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1140_run0 0 0 3 6 (51527598439919) true).map Grid.toRows)
private def box12112_31_gram1140_right : Option (Grid 12) := box12112_31_gram1140_rightRows.map Grid.ofRows
private theorem box12112_31_gram1140_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1140_run0 0 0 3 6 (51527598439919) true = box12112_31_gram1140_right := by decide +kernel

private def box12112_31_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1140_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032))).map Grid.toRows)
private def box12112_31_gram1141_run0 : Option (Grid 12) := box12112_31_gram1141_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1141_run0_eq : (box12112_31_gram1140_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032)) = box12112_31_gram1141_run0 := by decide +kernel

private theorem box12112_31_gram1141_run : box12112_31_gram1140_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032) = box12112_31_gram1141_run0 :=
  box12112_31_gram1141_run0_eq

def box12112_31_gram1141 : Tree 12 := .close 9 0x619464304031432143919362916261326032
private theorem box12112_31_gram1141_checked : box12112_31_gram1141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1140_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1141_run (by decide +kernel)

private def box12112_31_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1140_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032))).map Grid.toRows)
private def box12112_31_gram1142_run0 : Option (Grid 12) := box12112_31_gram1142_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1142_run0_eq : (box12112_31_gram1140_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032)) = box12112_31_gram1142_run0 := by decide +kernel

private theorem box12112_31_gram1142_run : box12112_31_gram1140_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032) = box12112_31_gram1142_run0 :=
  box12112_31_gram1142_run0_eq

def box12112_31_gram1142 : Tree 12 := .close 7 0x6194643040314321439193626032
private theorem box12112_31_gram1142_checked : box12112_31_gram1142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1140_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1142_run (by decide +kernel)

def box12112_31_gram1140 : Tree 12 := .split 8 0x92614251421091626132513292712130 3 6 (51527598439919) box12112_31_gram1141 box12112_31_gram1142
private theorem box12112_31_gram1140_checked : box12112_31_gram1140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1138_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1140_run box12112_31_gram1140_left_eq box12112_31_gram1140_right_eq box12112_31_gram1141_checked box12112_31_gram1142_checked

def box12112_31_gram1138 : Tree 12 := .split 0 0x0 2 3 (85553881730021) box12112_31_gram1139 box12112_31_gram1140
private theorem box12112_31_gram1138_checked : box12112_31_gram1138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1134_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1138_run box12112_31_gram1138_left_eq box12112_31_gram1138_right_eq box12112_31_gram1139_checked box12112_31_gram1140_checked

def box12112_31_gram1134 : Tree 12 := .split 4 0x9162927191639362 2 8 (-108857933793625) box12112_31_gram1135 box12112_31_gram1138
private theorem box12112_31_gram1134_checked : box12112_31_gram1134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1133_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1134_run box12112_31_gram1134_left_eq box12112_31_gram1134_right_eq box12112_31_gram1135_checked box12112_31_gram1138_checked

private def box12112_31_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1133_right.bind (run row12112Orientation.signs 2 0x72637683))).map Grid.toRows)
private def box12112_31_gram1143_run0 : Option (Grid 12) := box12112_31_gram1143_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1143_run0_eq : (box12112_31_gram1133_right.bind (run row12112Orientation.signs 2 0x72637683)) = box12112_31_gram1143_run0 := by decide +kernel

private theorem box12112_31_gram1143_run : box12112_31_gram1133_right.bind (run row12112Orientation.signs 2 0x72637683) = box12112_31_gram1143_run0 :=
  box12112_31_gram1143_run0_eq

private def box12112_31_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1143_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1143_left : Option (Grid 12) := box12112_31_gram1143_leftRows.map Grid.ofRows
private theorem box12112_31_gram1143_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1143_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1143_left := by decide +kernel

private def box12112_31_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1143_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1143_right : Option (Grid 12) := box12112_31_gram1143_rightRows.map Grid.ofRows
private theorem box12112_31_gram1143_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1143_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1143_right := by decide +kernel

private def box12112_31_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1143_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_31_gram1144_run0 : Option (Grid 12) := box12112_31_gram1144_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1144_run0_eq : (box12112_31_gram1143_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_31_gram1144_run0 := by decide +kernel

private theorem box12112_31_gram1144_run : box12112_31_gram1143_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_31_gram1144_run0 :=
  box12112_31_gram1144_run0_eq

private def box12112_31_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1144_run0 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1144_left : Option (Grid 12) := box12112_31_gram1144_leftRows.map Grid.ofRows
private theorem box12112_31_gram1144_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1144_run0 0 0 2 3 (85553881730021) false = box12112_31_gram1144_left := by decide +kernel

private def box12112_31_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1144_run0 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1144_right : Option (Grid 12) := box12112_31_gram1144_rightRows.map Grid.ofRows
private theorem box12112_31_gram1144_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1144_run0 0 0 2 3 (85553881730021) true = box12112_31_gram1144_right := by decide +kernel

private def box12112_31_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1144_left.bind (run row12112Orientation.signs 32 0xb241b4214230b2634263b372b172b342b432403143214230b2634263b372432164304210b263b372403143217285b263b372439142517521421072857283b2639362916261325132603275212130))).map Grid.toRows)
private def box12112_31_gram1145_run0 : Option (Grid 12) := box12112_31_gram1145_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1145_run0_eq : (box12112_31_gram1144_left.bind (run row12112Orientation.signs 32 0xb241b4214230b2634263b372b172b342b432403143214230b2634263b372432164304210b263b372403143217285b263b372439142517521421072857283b2639362916261325132603275212130)) = box12112_31_gram1145_run0 := by decide +kernel

private def box12112_31_gram1145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1145_run0.bind (run row12112Orientation.signs 7 0xb241b4214230b2634263b372b172))).map Grid.toRows)
private def box12112_31_gram1145_run32 : Option (Grid 12) := box12112_31_gram1145_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1145_run32_eq : (box12112_31_gram1145_run0.bind (run row12112Orientation.signs 7 0xb241b4214230b2634263b372b172)) = box12112_31_gram1145_run32 := by decide +kernel

private theorem box12112_31_gram1145_run : box12112_31_gram1144_left.bind (run row12112Orientation.signs 39 0xb241b4214230b2634263b372b172b342b432403143214230b2634263b372432164304210b263b372403143217285b263b372439142517521421072857283b2639362916261325132603275212130) = box12112_31_gram1145_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb241b4214230b2634263b372b172b342b432403143214230b2634263b372432164304210b263b372403143217285b263b372439142517521421072857283b2639362916261325132603275212130 box12112_31_gram1145_run0_eq (box12112_31_gram1145_run32_eq)

def box12112_31_gram1145 : Tree 12 := .close 39 0xb241b4214230b2634263b372b172b342b432403143214230b2634263b372432164304210b263b372403143217285b263b372439142517521421072857283b2639362916261325132603275212130
private theorem box12112_31_gram1145_checked : box12112_31_gram1145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1144_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1145_run (by decide +kernel)

private def box12112_31_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1144_right.bind (run row12112Orientation.signs 20 0x94616430619491644321643042304063403143214391425142109362916261325132603292712130))).map Grid.toRows)
private def box12112_31_gram1146_run0 : Option (Grid 12) := box12112_31_gram1146_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1146_run0_eq : (box12112_31_gram1144_right.bind (run row12112Orientation.signs 20 0x94616430619491644321643042304063403143214391425142109362916261325132603292712130)) = box12112_31_gram1146_run0 := by decide +kernel

private theorem box12112_31_gram1146_run : box12112_31_gram1144_right.bind (run row12112Orientation.signs 20 0x94616430619491644321643042304063403143214391425142109362916261325132603292712130) = box12112_31_gram1146_run0 :=
  box12112_31_gram1146_run0_eq

def box12112_31_gram1146 : Tree 12 := .close 20 0x94616430619491644321643042304063403143214391425142109362916261325132603292712130
private theorem box12112_31_gram1146_checked : box12112_31_gram1146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1144_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1146_run (by decide +kernel)

def box12112_31_gram1144 : Tree 12 := .split 1 0x7283 2 3 (85553881730021) box12112_31_gram1145 box12112_31_gram1146
private theorem box12112_31_gram1144_checked : box12112_31_gram1144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1143_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1144_run box12112_31_gram1144_left_eq box12112_31_gram1144_right_eq box12112_31_gram1145_checked box12112_31_gram1146_checked

private theorem box12112_31_gram1147_run : box12112_31_gram1143_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1143_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1143_right

private def box12112_31_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1143_right 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1147_left : Option (Grid 12) := box12112_31_gram1147_leftRows.map Grid.ofRows
private theorem box12112_31_gram1147_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1143_right 0 0 2 3 (85553881730021) false = box12112_31_gram1147_left := by decide +kernel

private def box12112_31_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1143_right 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1147_right : Option (Grid 12) := box12112_31_gram1147_rightRows.map Grid.ofRows
private theorem box12112_31_gram1147_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1143_right 0 0 2 3 (85553881730021) true = box12112_31_gram1147_right := by decide +kernel

private def box12112_31_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1147_left.bind (run row12112Orientation.signs 32 0xb241b42142104296b1a5b563b263b453b372b1727132648164514031432154967283b563b26384539582b37286528152653251324391926142107285a19475837563b263726381635382936291626532613292712130))).map Grid.toRows)
private def box12112_31_gram1148_run0 : Option (Grid 12) := box12112_31_gram1148_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1148_run0_eq : (box12112_31_gram1147_left.bind (run row12112Orientation.signs 32 0xb241b42142104296b1a5b563b263b453b372b1727132648164514031432154967283b563b26384539582b37286528152653251324391926142107285a19475837563b263726381635382936291626532613292712130)) = box12112_31_gram1148_run0 := by decide +kernel

private def box12112_31_gram1148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1148_run0.bind (run row12112Orientation.signs 11 0xb241b42142104296b1a5b563b263b453b372b1727132))).map Grid.toRows)
private def box12112_31_gram1148_run32 : Option (Grid 12) := box12112_31_gram1148_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1148_run32_eq : (box12112_31_gram1148_run0.bind (run row12112Orientation.signs 11 0xb241b42142104296b1a5b563b263b453b372b1727132)) = box12112_31_gram1148_run32 := by decide +kernel

private theorem box12112_31_gram1148_run : box12112_31_gram1147_left.bind (run row12112Orientation.signs 43 0xb241b42142104296b1a5b563b263b453b372b1727132648164514031432154967283b563b26384539582b37286528152653251324391926142107285a19475837563b263726381635382936291626532613292712130) = box12112_31_gram1148_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb241b42142104296b1a5b563b263b453b372b1727132648164514031432154967283b563b26384539582b37286528152653251324391926142107285a19475837563b263726381635382936291626532613292712130 box12112_31_gram1148_run0_eq (box12112_31_gram1148_run32_eq)

def box12112_31_gram1148 : Tree 12 := .close 43 0xb241b42142104296b1a5b563b263b453b372b1727132648164514031432154967283b563b26384539582b37286528152653251324391926142107285a19475837563b263726381635382936291626532613292712130
private theorem box12112_31_gram1148_checked : box12112_31_gram1148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1147_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1148_run (by decide +kernel)

private def box12112_31_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1147_right.bind (run row12112Orientation.signs 21 0x946164306194916440634031432164304210403143214391425142109362916261325132603292712130))).map Grid.toRows)
private def box12112_31_gram1149_run0 : Option (Grid 12) := box12112_31_gram1149_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1149_run0_eq : (box12112_31_gram1147_right.bind (run row12112Orientation.signs 21 0x946164306194916440634031432164304210403143214391425142109362916261325132603292712130)) = box12112_31_gram1149_run0 := by decide +kernel

private theorem box12112_31_gram1149_run : box12112_31_gram1147_right.bind (run row12112Orientation.signs 21 0x946164306194916440634031432164304210403143214391425142109362916261325132603292712130) = box12112_31_gram1149_run0 :=
  box12112_31_gram1149_run0_eq

def box12112_31_gram1149 : Tree 12 := .close 21 0x946164306194916440634031432164304210403143214391425142109362916261325132603292712130
private theorem box12112_31_gram1149_checked : box12112_31_gram1149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1147_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1149_run (by decide +kernel)

def box12112_31_gram1147 : Tree 12 := .split 0 0x0 2 3 (85553881730021) box12112_31_gram1148 box12112_31_gram1149
private theorem box12112_31_gram1147_checked : box12112_31_gram1147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1143_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1147_run box12112_31_gram1147_left_eq box12112_31_gram1147_right_eq box12112_31_gram1148_checked box12112_31_gram1149_checked

def box12112_31_gram1143 : Tree 12 := .split 2 0x72637683 2 8 (-108857933793625) box12112_31_gram1144 box12112_31_gram1147
private theorem box12112_31_gram1143_checked : box12112_31_gram1143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1133_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1143_run box12112_31_gram1143_left_eq box12112_31_gram1143_right_eq box12112_31_gram1144_checked box12112_31_gram1147_checked

def box12112_31_gram1133 : Tree 12 := .split 7 0x92717283b1626132513272302130 3 6 (57385793225457) box12112_31_gram1134 box12112_31_gram1143
private theorem box12112_31_gram1133_checked : box12112_31_gram1133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1117_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1133_run box12112_31_gram1133_left_eq box12112_31_gram1133_right_eq box12112_31_gram1134_checked box12112_31_gram1143_checked

def box12112_31_gram1117 : Tree 12 := .split 0 0x0 2 3 (77678484929731) box12112_31_gram1118 box12112_31_gram1133
private theorem box12112_31_gram1117_checked : box12112_31_gram1117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1116_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1117_run box12112_31_gram1117_left_eq box12112_31_gram1117_right_eq box12112_31_gram1118_checked box12112_31_gram1133_checked

private theorem box12112_31_gram1150_run : box12112_31_gram1116_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1116_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1116_right

private def box12112_31_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1116_right 0 0 2 3 (77678484929731) false).map Grid.toRows)
private def box12112_31_gram1150_left : Option (Grid 12) := box12112_31_gram1150_leftRows.map Grid.ofRows
private theorem box12112_31_gram1150_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1116_right 0 0 2 3 (77678484929731) false = box12112_31_gram1150_left := by decide +kernel

private def box12112_31_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1116_right 0 0 2 3 (77678484929731) true).map Grid.toRows)
private def box12112_31_gram1150_right : Option (Grid 12) := box12112_31_gram1150_rightRows.map Grid.ofRows
private theorem box12112_31_gram1150_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1116_right 0 0 2 3 (77678484929731) true = box12112_31_gram1150_right := by decide +kernel

private def box12112_31_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1150_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_31_gram1151_run0 : Option (Grid 12) := box12112_31_gram1151_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1151_run0_eq : (box12112_31_gram1150_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_31_gram1151_run0 := by decide +kernel

private theorem box12112_31_gram1151_run : box12112_31_gram1150_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_31_gram1151_run0 :=
  box12112_31_gram1151_run0_eq

def box12112_31_gram1151 : Tree 12 := .close 3 0x865286326532
private theorem box12112_31_gram1151_checked : box12112_31_gram1151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1150_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1151_run (by decide +kernel)

private def box12112_31_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1150_right.bind (run row12112Orientation.signs 2 0xb1622130))).map Grid.toRows)
private def box12112_31_gram1152_run0 : Option (Grid 12) := box12112_31_gram1152_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1152_run0_eq : (box12112_31_gram1150_right.bind (run row12112Orientation.signs 2 0xb1622130)) = box12112_31_gram1152_run0 := by decide +kernel

private theorem box12112_31_gram1152_run : box12112_31_gram1150_right.bind (run row12112Orientation.signs 2 0xb1622130) = box12112_31_gram1152_run0 :=
  box12112_31_gram1152_run0_eq

private def box12112_31_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1152_run0 0 0 3 6 (57385793225457) false).map Grid.toRows)
private def box12112_31_gram1152_left : Option (Grid 12) := box12112_31_gram1152_leftRows.map Grid.ofRows
private theorem box12112_31_gram1152_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1152_run0 0 0 3 6 (57385793225457) false = box12112_31_gram1152_left := by decide +kernel

private def box12112_31_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1152_run0 0 0 3 6 (57385793225457) true).map Grid.toRows)
private def box12112_31_gram1152_right : Option (Grid 12) := box12112_31_gram1152_rightRows.map Grid.ofRows
private theorem box12112_31_gram1152_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1152_run0 0 0 3 6 (57385793225457) true = box12112_31_gram1152_right := by decide +kernel

private def box12112_31_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1152_left.bind (run row12112Orientation.signs 2 0x81636132))).map Grid.toRows)
private def box12112_31_gram1153_run0 : Option (Grid 12) := box12112_31_gram1153_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1153_run0_eq : (box12112_31_gram1152_left.bind (run row12112Orientation.signs 2 0x81636132)) = box12112_31_gram1153_run0 := by decide +kernel

private theorem box12112_31_gram1153_run : box12112_31_gram1152_left.bind (run row12112Orientation.signs 2 0x81636132) = box12112_31_gram1153_run0 :=
  box12112_31_gram1153_run0_eq

private def box12112_31_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1153_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram1153_left : Option (Grid 12) := box12112_31_gram1153_leftRows.map Grid.ofRows
private theorem box12112_31_gram1153_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1153_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram1153_left := by decide +kernel

private def box12112_31_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1153_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram1153_right : Option (Grid 12) := box12112_31_gram1153_rightRows.map Grid.ofRows
private theorem box12112_31_gram1153_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1153_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram1153_right := by decide +kernel

private def box12112_31_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1153_left.bind (run row12112Orientation.signs 32 0xb1a4a1949164a954b4535482b372b1724352a14264814281429684656194b563b2639182648195869286b37684657683728371837263863281327683865281526532513265825382))).map Grid.toRows)
private def box12112_31_gram1154_run0 : Option (Grid 12) := box12112_31_gram1154_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1154_run0_eq : (box12112_31_gram1153_left.bind (run row12112Orientation.signs 32 0xb1a4a1949164a954b4535482b372b1724352a14264814281429684656194b563b2639182648195869286b37684657683728371837263863281327683865281526532513265825382)) = box12112_31_gram1154_run0 := by decide +kernel

private def box12112_31_gram1154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1154_run0.bind (run row12112Orientation.signs 4 0xb1a4a1949164a954))).map Grid.toRows)
private def box12112_31_gram1154_run32 : Option (Grid 12) := box12112_31_gram1154_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1154_run32_eq : (box12112_31_gram1154_run0.bind (run row12112Orientation.signs 4 0xb1a4a1949164a954)) = box12112_31_gram1154_run32 := by decide +kernel

private theorem box12112_31_gram1154_run : box12112_31_gram1153_left.bind (run row12112Orientation.signs 36 0xb1a4a1949164a954b4535482b372b1724352a14264814281429684656194b563b2639182648195869286b37684657683728371837263863281327683865281526532513265825382) = box12112_31_gram1154_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4a1949164a954b4535482b372b1724352a14264814281429684656194b563b2639182648195869286b37684657683728371837263863281327683865281526532513265825382 box12112_31_gram1154_run0_eq (box12112_31_gram1154_run32_eq)

def box12112_31_gram1154 : Tree 12 := .close 36 0xb1a4a1949164a954b4535482b372b1724352a14264814281429684656194b563b2639182648195869286b37684657683728371837263863281327683865281526532513265825382
private theorem box12112_31_gram1154_checked : box12112_31_gram1154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1153_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1154_run (by decide +kernel)

private def box12112_31_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1153_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_31_gram1155_run0 : Option (Grid 12) := box12112_31_gram1155_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1155_run0_eq : (box12112_31_gram1153_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_31_gram1155_run0 := by decide +kernel

private theorem box12112_31_gram1155_run : box12112_31_gram1153_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_31_gram1155_run0 :=
  box12112_31_gram1155_run0_eq

def box12112_31_gram1155 : Tree 12 := .close 2 0x86528632
private theorem box12112_31_gram1155_checked : box12112_31_gram1155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1153_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1155_run (by decide +kernel)

def box12112_31_gram1153 : Tree 12 := .split 2 0x81636132 2 8 (-86448839603444) box12112_31_gram1154 box12112_31_gram1155
private theorem box12112_31_gram1153_checked : box12112_31_gram1153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1152_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1153_run box12112_31_gram1153_left_eq box12112_31_gram1153_right_eq box12112_31_gram1154_checked box12112_31_gram1155_checked

private def box12112_31_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1152_right.bind (run row12112Orientation.signs 5 0x76837263865261326032))).map Grid.toRows)
private def box12112_31_gram1156_run0 : Option (Grid 12) := box12112_31_gram1156_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1156_run0_eq : (box12112_31_gram1152_right.bind (run row12112Orientation.signs 5 0x76837263865261326032)) = box12112_31_gram1156_run0 := by decide +kernel

private theorem box12112_31_gram1156_run : box12112_31_gram1152_right.bind (run row12112Orientation.signs 5 0x76837263865261326032) = box12112_31_gram1156_run0 :=
  box12112_31_gram1156_run0_eq

private def box12112_31_gram1156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1156_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram1156_left : Option (Grid 12) := box12112_31_gram1156_leftRows.map Grid.ofRows
private theorem box12112_31_gram1156_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1156_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram1156_left := by decide +kernel

private def box12112_31_gram1156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1156_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram1156_right : Option (Grid 12) := box12112_31_gram1156_rightRows.map Grid.ofRows
private theorem box12112_31_gram1156_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1156_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram1156_right := by decide +kernel

private def box12112_31_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1156_left.bind (run row12112Orientation.signs 32 0xb1a4a1949164a954b4825482b17291628452a14264814281425154969586928684657183b863b263816365826182b3728632813272838652815265325132728575837563b2635382))).map Grid.toRows)
private def box12112_31_gram1157_run0 : Option (Grid 12) := box12112_31_gram1157_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1157_run0_eq : (box12112_31_gram1156_left.bind (run row12112Orientation.signs 32 0xb1a4a1949164a954b4825482b17291628452a14264814281425154969586928684657183b863b263816365826182b3728632813272838652815265325132728575837563b2635382)) = box12112_31_gram1157_run0 := by decide +kernel

private def box12112_31_gram1157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1157_run0.bind (run row12112Orientation.signs 4 0xb1a4a1949164a954))).map Grid.toRows)
private def box12112_31_gram1157_run32 : Option (Grid 12) := box12112_31_gram1157_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1157_run32_eq : (box12112_31_gram1157_run0.bind (run row12112Orientation.signs 4 0xb1a4a1949164a954)) = box12112_31_gram1157_run32 := by decide +kernel

private theorem box12112_31_gram1157_run : box12112_31_gram1156_left.bind (run row12112Orientation.signs 36 0xb1a4a1949164a954b4825482b17291628452a14264814281425154969586928684657183b863b263816365826182b3728632813272838652815265325132728575837563b2635382) = box12112_31_gram1157_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4a1949164a954b4825482b17291628452a14264814281425154969586928684657183b863b263816365826182b3728632813272838652815265325132728575837563b2635382 box12112_31_gram1157_run0_eq (box12112_31_gram1157_run32_eq)

def box12112_31_gram1157 : Tree 12 := .close 36 0xb1a4a1949164a954b4825482b17291628452a14264814281425154969586928684657183b863b263816365826182b3728632813272838652815265325132728575837563b2635382
private theorem box12112_31_gram1157_checked : box12112_31_gram1157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1156_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1157_run (by decide +kernel)

private def box12112_31_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1156_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_31_gram1158_run0 : Option (Grid 12) := box12112_31_gram1158_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1158_run0_eq : (box12112_31_gram1156_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_31_gram1158_run0 := by decide +kernel

private theorem box12112_31_gram1158_run : box12112_31_gram1156_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_31_gram1158_run0 :=
  box12112_31_gram1158_run0_eq

def box12112_31_gram1158 : Tree 12 := .close 2 0x86328620
private theorem box12112_31_gram1158_checked : box12112_31_gram1158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1156_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1158_run (by decide +kernel)

def box12112_31_gram1156 : Tree 12 := .split 5 0x76837263865261326032 2 8 (-86448839603444) box12112_31_gram1157 box12112_31_gram1158
private theorem box12112_31_gram1156_checked : box12112_31_gram1156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1152_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1156_run box12112_31_gram1156_left_eq box12112_31_gram1156_right_eq box12112_31_gram1157_checked box12112_31_gram1158_checked

def box12112_31_gram1152 : Tree 12 := .split 2 0xb1622130 3 6 (57385793225457) box12112_31_gram1153 box12112_31_gram1156
private theorem box12112_31_gram1152_checked : box12112_31_gram1152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1150_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1152_run box12112_31_gram1152_left_eq box12112_31_gram1152_right_eq box12112_31_gram1153_checked box12112_31_gram1156_checked

def box12112_31_gram1150 : Tree 12 := .split 0 0x0 2 3 (77678484929731) box12112_31_gram1151 box12112_31_gram1152
private theorem box12112_31_gram1150_checked : box12112_31_gram1150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1116_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1150_run box12112_31_gram1150_left_eq box12112_31_gram1150_right_eq box12112_31_gram1151_checked box12112_31_gram1152_checked

def box12112_31_gram1116 : Tree 12 := .split 6 0x51207683b263506365326032 2 8 (-97653386698534) box12112_31_gram1117 box12112_31_gram1150
theorem box12112_31_gram1116_checked : box12112_31_gram1116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1052_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1116_run box12112_31_gram1116_left_eq box12112_31_gram1116_right_eq box12112_31_gram1117_checked box12112_31_gram1150_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
