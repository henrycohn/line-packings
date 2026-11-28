module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_27_gram1109_run : box12112_27_gram1108_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1108_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1108_left

private def box12112_27_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1108_left 0 0 2 3 (77755739981108) false).map Grid.toRows)
private def box12112_27_gram1109_left : Option (Grid 12) := box12112_27_gram1109_leftRows.map Grid.ofRows
private theorem box12112_27_gram1109_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1108_left 0 0 2 3 (77755739981108) false = box12112_27_gram1109_left := by decide +kernel

private def box12112_27_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1108_left 0 0 2 3 (77755739981108) true).map Grid.toRows)
private def box12112_27_gram1109_right : Option (Grid 12) := box12112_27_gram1109_rightRows.map Grid.ofRows
private theorem box12112_27_gram1109_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1108_left 0 0 2 3 (77755739981108) true = box12112_27_gram1109_right := by decide +kernel

private theorem box12112_27_gram1110_run : box12112_27_gram1109_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1109_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1109_left

private def box12112_27_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1109_left 0 0 3 6 (161852697455138) false).map Grid.toRows)
private def box12112_27_gram1110_left : Option (Grid 12) := box12112_27_gram1110_leftRows.map Grid.ofRows
private theorem box12112_27_gram1110_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1109_left 0 0 3 6 (161852697455138) false = box12112_27_gram1110_left := by decide +kernel

private def box12112_27_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1109_left 0 0 3 6 (161852697455138) true).map Grid.toRows)
private def box12112_27_gram1110_right : Option (Grid 12) := box12112_27_gram1110_rightRows.map Grid.ofRows
private theorem box12112_27_gram1110_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1109_left 0 0 3 6 (161852697455138) true = box12112_27_gram1110_right := by decide +kernel

private def box12112_27_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1110_left.bind (run row12112Orientation.signs 17 0xb387b873b263b362b387b873b263b362b387b873b263b362b263b387b3868673b863))).map Grid.toRows)
private def box12112_27_gram1111_run0 : Option (Grid 12) := box12112_27_gram1111_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1111_run0_eq : (box12112_27_gram1110_left.bind (run row12112Orientation.signs 17 0xb387b873b263b362b387b873b263b362b387b873b263b362b263b387b3868673b863)) = box12112_27_gram1111_run0 := by decide +kernel

private theorem box12112_27_gram1111_run : box12112_27_gram1110_left.bind (run row12112Orientation.signs 17 0xb387b873b263b362b387b873b263b362b387b873b263b362b263b387b3868673b863) = box12112_27_gram1111_run0 :=
  box12112_27_gram1111_run0_eq

private def box12112_27_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1111_run0 0 0 2 8 (-163777510561231) false).map Grid.toRows)
private def box12112_27_gram1111_left : Option (Grid 12) := box12112_27_gram1111_leftRows.map Grid.ofRows
private theorem box12112_27_gram1111_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1111_run0 0 0 2 8 (-163777510561231) false = box12112_27_gram1111_left := by decide +kernel

private def box12112_27_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1111_run0 0 0 2 8 (-163777510561231) true).map Grid.toRows)
private def box12112_27_gram1111_right : Option (Grid 12) := box12112_27_gram1111_rightRows.map Grid.ofRows
private theorem box12112_27_gram1111_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1111_run0 0 0 2 8 (-163777510561231) true = box12112_27_gram1111_right := by decide +kernel

private def box12112_27_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1111_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280))).map Grid.toRows)
private def box12112_27_gram1112_run0 : Option (Grid 12) := box12112_27_gram1112_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1112_run0_eq : (box12112_27_gram1111_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280)) = box12112_27_gram1112_run0 := by decide +kernel

private theorem box12112_27_gram1112_run : box12112_27_gram1111_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280) = box12112_27_gram1112_run0 :=
  box12112_27_gram1112_run0_eq

def box12112_27_gram1112 : Tree 12 := .close 6 0x803232b6b387b873b3623280
private theorem box12112_27_gram1112_checked : box12112_27_gram1112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1111_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1112_run (by decide +kernel)

private def box12112_27_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1111_right.bind (run row12112Orientation.signs 26 0xb387b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b2636582b362))).map Grid.toRows)
private def box12112_27_gram1113_run0 : Option (Grid 12) := box12112_27_gram1113_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1113_run0_eq : (box12112_27_gram1111_right.bind (run row12112Orientation.signs 26 0xb387b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b2636582b362)) = box12112_27_gram1113_run0 := by decide +kernel

private theorem box12112_27_gram1113_run : box12112_27_gram1111_right.bind (run row12112Orientation.signs 26 0xb387b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b2636582b362) = box12112_27_gram1113_run0 :=
  box12112_27_gram1113_run0_eq

private def box12112_27_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1113_run0 0 0 3 6 (138299053264921) false).map Grid.toRows)
private def box12112_27_gram1113_left : Option (Grid 12) := box12112_27_gram1113_leftRows.map Grid.ofRows
private theorem box12112_27_gram1113_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1113_run0 0 0 3 6 (138299053264921) false = box12112_27_gram1113_left := by decide +kernel

private def box12112_27_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1113_run0 0 0 3 6 (138299053264921) true).map Grid.toRows)
private def box12112_27_gram1113_right : Option (Grid 12) := box12112_27_gram1113_rightRows.map Grid.ofRows
private theorem box12112_27_gram1113_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1113_run0 0 0 3 6 (138299053264921) true = box12112_27_gram1113_right := by decide +kernel

private def box12112_27_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1113_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632653261322130b38732b6b873b263b3625162653261322130b38732b6b873b263b362b3877285b8737563b263b3626532b38732b6b873b387b873b2637263b36232b67683b2636130))).map Grid.toRows)
private def box12112_27_gram1114_run0 : Option (Grid 12) := box12112_27_gram1114_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1114_run0_eq : (box12112_27_gram1113_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632653261322130b38732b6b873b263b3625162653261322130b38732b6b873b263b362b3877285b8737563b263b3626532b38732b6b873b387b873b2637263b36232b67683b2636130)) = box12112_27_gram1114_run0 := by decide +kernel

private def box12112_27_gram1114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1114_run0.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632653261322130b387))).map Grid.toRows)
private def box12112_27_gram1114_run32 : Option (Grid 12) := box12112_27_gram1114_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1114_run32_eq : (box12112_27_gram1114_run0.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632653261322130b387)) = box12112_27_gram1114_run32 := by decide +kernel

private def box12112_27_gram1114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1114_run32.bind (run row12112Orientation.signs 6 0xb38732b6b873b263b362b387))).map Grid.toRows)
private def box12112_27_gram1114_run64 : Option (Grid 12) := box12112_27_gram1114_run64Rows.map Grid.ofRows
private theorem box12112_27_gram1114_run64_eq : (box12112_27_gram1114_run32.bind (run row12112Orientation.signs 6 0xb38732b6b873b263b362b387)) = box12112_27_gram1114_run64 := by decide +kernel

private theorem box12112_27_gram1114_run : box12112_27_gram1113_left.bind (run row12112Orientation.signs 70 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632653261322130b38732b6b873b263b3625162653261322130b38732b6b873b263b362b3877285b8737563b263b3626532b38732b6b873b387b873b2637263b36232b67683b2636130) = box12112_27_gram1114_run64 :=
  run_from_eq row12112Orientation.signs 32 38 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632653261322130b38732b6b873b263b3625162653261322130b38732b6b873b263b362b3877285b8737563b263b3626532b38732b6b873b387b873b2637263b36232b67683b2636130 box12112_27_gram1114_run0_eq (run_from_eq row12112Orientation.signs 32 6 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632653261322130b387 box12112_27_gram1114_run32_eq (box12112_27_gram1114_run64_eq))

private def box12112_27_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1114_run64 0 0 2 8 (-141186272924060) false).map Grid.toRows)
private def box12112_27_gram1114_left : Option (Grid 12) := box12112_27_gram1114_leftRows.map Grid.ofRows
private theorem box12112_27_gram1114_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1114_run64 0 0 2 8 (-141186272924060) false = box12112_27_gram1114_left := by decide +kernel

private def box12112_27_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1114_run64 0 0 2 8 (-141186272924060) true).map Grid.toRows)
private def box12112_27_gram1114_right : Option (Grid 12) := box12112_27_gram1114_rightRows.map Grid.ofRows
private theorem box12112_27_gram1114_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1114_run64 0 0 2 8 (-141186272924060) true = box12112_27_gram1114_right := by decide +kernel

private def box12112_27_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1114_left.bind (run row12112Orientation.signs 5 0x32b6b38776b3b873b362))).map Grid.toRows)
private def box12112_27_gram1115_run0 : Option (Grid 12) := box12112_27_gram1115_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1115_run0_eq : (box12112_27_gram1114_left.bind (run row12112Orientation.signs 5 0x32b6b38776b3b873b362)) = box12112_27_gram1115_run0 := by decide +kernel

private theorem box12112_27_gram1115_run : box12112_27_gram1114_left.bind (run row12112Orientation.signs 5 0x32b6b38776b3b873b362) = box12112_27_gram1115_run0 :=
  box12112_27_gram1115_run0_eq

private def box12112_27_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1115_run0 0 0 3 6 (126522231169812) false).map Grid.toRows)
private def box12112_27_gram1115_left : Option (Grid 12) := box12112_27_gram1115_leftRows.map Grid.ofRows
private theorem box12112_27_gram1115_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1115_run0 0 0 3 6 (126522231169812) false = box12112_27_gram1115_left := by decide +kernel

private def box12112_27_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1115_run0 0 0 3 6 (126522231169812) true).map Grid.toRows)
private def box12112_27_gram1115_right : Option (Grid 12) := box12112_27_gram1115_rightRows.map Grid.ofRows
private theorem box12112_27_gram1115_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1115_run0 0 0 3 6 (126522231169812) true = box12112_27_gram1115_right := by decide +kernel

private def box12112_27_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1115_left.bind (run row12112Orientation.signs 7 0x803232b6b37272857563b2636532))).map Grid.toRows)
private def box12112_27_gram1116_run0 : Option (Grid 12) := box12112_27_gram1116_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1116_run0_eq : (box12112_27_gram1115_left.bind (run row12112Orientation.signs 7 0x803232b6b37272857563b2636532)) = box12112_27_gram1116_run0 := by decide +kernel

private theorem box12112_27_gram1116_run : box12112_27_gram1115_left.bind (run row12112Orientation.signs 7 0x803232b6b37272857563b2636532) = box12112_27_gram1116_run0 :=
  box12112_27_gram1116_run0_eq

def box12112_27_gram1116 : Tree 12 := .close 7 0x803232b6b37272857563b2636532
private theorem box12112_27_gram1116_checked : box12112_27_gram1116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1115_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1116_run (by decide +kernel)

private def box12112_27_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1115_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_27_gram1117_run0 : Option (Grid 12) := box12112_27_gram1117_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1117_run0_eq : (box12112_27_gram1115_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_27_gram1117_run0 := by decide +kernel

private theorem box12112_27_gram1117_run : box12112_27_gram1115_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_27_gram1117_run0 :=
  box12112_27_gram1117_run0_eq

def box12112_27_gram1117 : Tree 12 := .close 2 0x803232b6
private theorem box12112_27_gram1117_checked : box12112_27_gram1117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1115_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1117_run (by decide +kernel)

def box12112_27_gram1115 : Tree 12 := .split 5 0x32b6b38776b3b873b362 3 6 (126522231169812) box12112_27_gram1116 box12112_27_gram1117
private theorem box12112_27_gram1115_checked : box12112_27_gram1115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1114_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1115_run box12112_27_gram1115_left_eq box12112_27_gram1115_right_eq box12112_27_gram1116_checked box12112_27_gram1117_checked

private def box12112_27_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1114_right.bind (run row12112Orientation.signs 32 0xb172b142713242b142a1a2514251b421b4802130421084ba51baa2b832b6549642a5a865a165a19472b39583b873b263b372b1729172b362b532b132713261325132b03265212130a6b853b8a2b832b6a8b572b3b583b87386739273b263a653b372b3627632b53261325132213053b8a3b793b632b6b873b263b063b372b362a7b832b6a8b5728572b37563b263b362b532))).map Grid.toRows)
private def box12112_27_gram1118_run0 : Option (Grid 12) := box12112_27_gram1118_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1118_run0_eq : (box12112_27_gram1114_right.bind (run row12112Orientation.signs 32 0xb172b142713242b142a1a2514251b421b4802130421084ba51baa2b832b6549642a5a865a165a19472b39583b873b263b372b1729172b362b532b132713261325132b03265212130a6b853b8a2b832b6a8b572b3b583b87386739273b263a653b372b3627632b53261325132213053b8a3b793b632b6b873b263b063b372b362a7b832b6a8b5728572b37563b263b362b532)) = box12112_27_gram1118_run0 := by decide +kernel

private def box12112_27_gram1118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1118_run0.bind (run row12112Orientation.signs 32 0xb172b142713242b142a1a2514251b421b4802130421084ba51baa2b832b6549642a5a865a165a19472b39583b873b263b372b1729172b362b532b132713261325132b03265212130a6b853b8a2b832b6a8b5))).map Grid.toRows)
private def box12112_27_gram1118_run32 : Option (Grid 12) := box12112_27_gram1118_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1118_run32_eq : (box12112_27_gram1118_run0.bind (run row12112Orientation.signs 32 0xb172b142713242b142a1a2514251b421b4802130421084ba51baa2b832b6549642a5a865a165a19472b39583b873b263b372b1729172b362b532b132713261325132b03265212130a6b853b8a2b832b6a8b5)) = box12112_27_gram1118_run32 := by decide +kernel

private def box12112_27_gram1118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1118_run32.bind (run row12112Orientation.signs 9 0xb172b142713242b142a1a2514251b421b480))).map Grid.toRows)
private def box12112_27_gram1118_run64 : Option (Grid 12) := box12112_27_gram1118_run64Rows.map Grid.ofRows
private theorem box12112_27_gram1118_run64_eq : (box12112_27_gram1118_run32.bind (run row12112Orientation.signs 9 0xb172b142713242b142a1a2514251b421b480)) = box12112_27_gram1118_run64 := by decide +kernel

private theorem box12112_27_gram1118_run : box12112_27_gram1114_right.bind (run row12112Orientation.signs 73 0xb172b142713242b142a1a2514251b421b4802130421084ba51baa2b832b6549642a5a865a165a19472b39583b873b263b372b1729172b362b532b132713261325132b03265212130a6b853b8a2b832b6a8b572b3b583b87386739273b263a653b372b3627632b53261325132213053b8a3b793b632b6b873b263b063b372b362a7b832b6a8b5728572b37563b263b362b532) = box12112_27_gram1118_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0xb172b142713242b142a1a2514251b421b4802130421084ba51baa2b832b6549642a5a865a165a19472b39583b873b263b372b1729172b362b532b132713261325132b03265212130a6b853b8a2b832b6a8b572b3b583b87386739273b263a653b372b3627632b53261325132213053b8a3b793b632b6b873b263b063b372b362a7b832b6a8b5728572b37563b263b362b532 box12112_27_gram1118_run0_eq (run_from_eq row12112Orientation.signs 32 9 0xb172b142713242b142a1a2514251b421b4802130421084ba51baa2b832b6549642a5a865a165a19472b39583b873b263b372b1729172b362b532b132713261325132b03265212130a6b853b8a2b832b6a8b5 box12112_27_gram1118_run32_eq (box12112_27_gram1118_run64_eq))

def box12112_27_gram1118 : Tree 12 := .close 73 0xb172b142713242b142a1a2514251b421b4802130421084ba51baa2b832b6549642a5a865a165a19472b39583b873b263b372b1729172b362b532b132713261325132b03265212130a6b853b8a2b832b6a8b572b3b583b87386739273b263a653b372b3627632b53261325132213053b8a3b793b632b6b873b263b063b372b362a7b832b6a8b5728572b37563b263b362b532
private theorem box12112_27_gram1118_checked : box12112_27_gram1118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1114_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1118_run (by decide +kernel)

def box12112_27_gram1114 : Tree 12 := .split 70 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632653261322130b38732b6b873b263b3625162653261322130b38732b6b873b263b362b3877285b8737563b263b3626532b38732b6b873b387b873b2637263b36232b67683b2636130 2 8 (-141186272924060) box12112_27_gram1115 box12112_27_gram1118
private theorem box12112_27_gram1114_checked : box12112_27_gram1114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1113_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1114_run box12112_27_gram1114_left_eq box12112_27_gram1114_right_eq box12112_27_gram1115_checked box12112_27_gram1118_checked

private def box12112_27_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1113_right.bind (run row12112Orientation.signs 5 0x65836352653232b66583))).map Grid.toRows)
private def box12112_27_gram1119_run0 : Option (Grid 12) := box12112_27_gram1119_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1119_run0_eq : (box12112_27_gram1113_right.bind (run row12112Orientation.signs 5 0x65836352653232b66583)) = box12112_27_gram1119_run0 := by decide +kernel

private theorem box12112_27_gram1119_run : box12112_27_gram1113_right.bind (run row12112Orientation.signs 5 0x65836352653232b66583) = box12112_27_gram1119_run0 :=
  box12112_27_gram1119_run0_eq

def box12112_27_gram1119 : Tree 12 := .close 5 0x65836352653232b66583
private theorem box12112_27_gram1119_checked : box12112_27_gram1119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1113_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1119_run (by decide +kernel)

def box12112_27_gram1113 : Tree 12 := .split 26 0xb387b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b2636582b362 3 6 (138299053264921) box12112_27_gram1114 box12112_27_gram1119
private theorem box12112_27_gram1113_checked : box12112_27_gram1113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1111_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1113_run box12112_27_gram1113_left_eq box12112_27_gram1113_right_eq box12112_27_gram1114_checked box12112_27_gram1119_checked

def box12112_27_gram1111 : Tree 12 := .split 17 0xb387b873b263b362b387b873b263b362b387b873b263b362b263b387b3868673b863 2 8 (-163777510561231) box12112_27_gram1112 box12112_27_gram1113
private theorem box12112_27_gram1111_checked : box12112_27_gram1111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1110_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1111_run box12112_27_gram1111_left_eq box12112_27_gram1111_right_eq box12112_27_gram1112_checked box12112_27_gram1113_checked

private def box12112_27_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1110_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_27_gram1120_run0 : Option (Grid 12) := box12112_27_gram1120_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1120_run0_eq : (box12112_27_gram1110_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_27_gram1120_run0 := by decide +kernel

private theorem box12112_27_gram1120_run : box12112_27_gram1110_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_27_gram1120_run0 :=
  box12112_27_gram1120_run0_eq

def box12112_27_gram1120 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_27_gram1120_checked : box12112_27_gram1120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1110_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1120_run (by decide +kernel)

def box12112_27_gram1110 : Tree 12 := .split 0 0x0 3 6 (161852697455138) box12112_27_gram1111 box12112_27_gram1120
private theorem box12112_27_gram1110_checked : box12112_27_gram1110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1109_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1110_run box12112_27_gram1110_left_eq box12112_27_gram1110_right_eq box12112_27_gram1111_checked box12112_27_gram1120_checked

private def box12112_27_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1109_right.bind (run row12112Orientation.signs 11 0x21307283658286323210213061203210425382312130))).map Grid.toRows)
private def box12112_27_gram1121_run0 : Option (Grid 12) := box12112_27_gram1121_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1121_run0_eq : (box12112_27_gram1109_right.bind (run row12112Orientation.signs 11 0x21307283658286323210213061203210425382312130)) = box12112_27_gram1121_run0 := by decide +kernel

private theorem box12112_27_gram1121_run : box12112_27_gram1109_right.bind (run row12112Orientation.signs 11 0x21307283658286323210213061203210425382312130) = box12112_27_gram1121_run0 :=
  box12112_27_gram1121_run0_eq

private def box12112_27_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1121_run0 0 0 3 6 (161852697455138) false).map Grid.toRows)
private def box12112_27_gram1121_left : Option (Grid 12) := box12112_27_gram1121_leftRows.map Grid.ofRows
private theorem box12112_27_gram1121_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1121_run0 0 0 3 6 (161852697455138) false = box12112_27_gram1121_left := by decide +kernel

private def box12112_27_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1121_run0 0 0 3 6 (161852697455138) true).map Grid.toRows)
private def box12112_27_gram1121_right : Option (Grid 12) := box12112_27_gram1121_rightRows.map Grid.ofRows
private theorem box12112_27_gram1121_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1121_run0 0 0 3 6 (161852697455138) true = box12112_27_gram1121_right := by decide +kernel

private theorem box12112_27_gram1122_run : box12112_27_gram1121_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1121_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1121_left

private def box12112_27_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1121_left 0 0 3 6 (138299053264921) false).map Grid.toRows)
private def box12112_27_gram1122_left : Option (Grid 12) := box12112_27_gram1122_leftRows.map Grid.ofRows
private theorem box12112_27_gram1122_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1121_left 0 0 3 6 (138299053264921) false = box12112_27_gram1122_left := by decide +kernel

private def box12112_27_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1121_left 0 0 3 6 (138299053264921) true).map Grid.toRows)
private def box12112_27_gram1122_right : Option (Grid 12) := box12112_27_gram1122_rightRows.map Grid.ofRows
private theorem box12112_27_gram1122_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1121_left 0 0 3 6 (138299053264921) true = box12112_27_gram1122_right := by decide +kernel

private def box12112_27_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1122_left.bind (run row12112Orientation.signs 11 0xb387b863b263b120b3877683b863b063516261326032))).map Grid.toRows)
private def box12112_27_gram1123_run0 : Option (Grid 12) := box12112_27_gram1123_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1123_run0_eq : (box12112_27_gram1122_left.bind (run row12112Orientation.signs 11 0xb387b863b263b120b3877683b863b063516261326032)) = box12112_27_gram1123_run0 := by decide +kernel

private theorem box12112_27_gram1123_run : box12112_27_gram1122_left.bind (run row12112Orientation.signs 11 0xb387b863b263b120b3877683b863b063516261326032) = box12112_27_gram1123_run0 :=
  box12112_27_gram1123_run0_eq

private def box12112_27_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1123_run0 0 0 2 8 (-134501029272587) false).map Grid.toRows)
private def box12112_27_gram1123_left : Option (Grid 12) := box12112_27_gram1123_leftRows.map Grid.ofRows
private theorem box12112_27_gram1123_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1123_run0 0 0 2 8 (-134501029272587) false = box12112_27_gram1123_left := by decide +kernel

private def box12112_27_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1123_run0 0 0 2 8 (-134501029272587) true).map Grid.toRows)
private def box12112_27_gram1123_right : Option (Grid 12) := box12112_27_gram1123_rightRows.map Grid.ofRows
private theorem box12112_27_gram1123_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1123_run0 0 0 2 8 (-134501029272587) true = box12112_27_gram1123_right := by decide +kernel

private def box12112_27_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1123_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram1124_run0 : Option (Grid 12) := box12112_27_gram1124_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1124_run0_eq : (box12112_27_gram1123_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram1124_run0 := by decide +kernel

private theorem box12112_27_gram1124_run : box12112_27_gram1123_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram1124_run0 :=
  box12112_27_gram1124_run0_eq

def box12112_27_gram1124 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram1124_checked : box12112_27_gram1124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1123_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1124_run (by decide +kernel)

private def box12112_27_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1123_right.bind (run row12112Orientation.signs 32 0x518672857563b263b387b873b36293629271b387b873b2636582b362b387b8738673b2639172b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b3628132))).map Grid.toRows)
private def box12112_27_gram1125_run0 : Option (Grid 12) := box12112_27_gram1125_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1125_run0_eq : (box12112_27_gram1123_right.bind (run row12112Orientation.signs 32 0x518672857563b263b387b873b36293629271b387b873b2636582b362b387b8738673b2639172b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b3628132)) = box12112_27_gram1125_run0 := by decide +kernel

private def box12112_27_gram1125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1125_run0.bind (run row12112Orientation.signs 32 0x518672857563b263b387b873b36293629271b387b873b2636582b362b387b8738673b2639172b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285))).map Grid.toRows)
private def box12112_27_gram1125_run32 : Option (Grid 12) := box12112_27_gram1125_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1125_run32_eq : (box12112_27_gram1125_run0.bind (run row12112Orientation.signs 32 0x518672857563b263b387b873b36293629271b387b873b2636582b362b387b8738673b2639172b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285)) = box12112_27_gram1125_run32 := by decide +kernel

private def box12112_27_gram1125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1125_run32.bind (run row12112Orientation.signs 4 0x518672857563b263))).map Grid.toRows)
private def box12112_27_gram1125_run64 : Option (Grid 12) := box12112_27_gram1125_run64Rows.map Grid.ofRows
private theorem box12112_27_gram1125_run64_eq : (box12112_27_gram1125_run32.bind (run row12112Orientation.signs 4 0x518672857563b263)) = box12112_27_gram1125_run64 := by decide +kernel

private theorem box12112_27_gram1125_run : box12112_27_gram1123_right.bind (run row12112Orientation.signs 68 0x518672857563b263b387b873b36293629271b387b873b2636582b362b387b8738673b2639172b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b3628132) = box12112_27_gram1125_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0x518672857563b263b387b873b36293629271b387b873b2636582b362b387b8738673b2639172b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b3628132 box12112_27_gram1125_run0_eq (run_from_eq row12112Orientation.signs 32 4 0x518672857563b263b387b873b36293629271b387b873b2636582b362b387b8738673b2639172b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285 box12112_27_gram1125_run32_eq (box12112_27_gram1125_run64_eq))

private def box12112_27_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1125_run64 0 0 2 3 (93286471108234) false).map Grid.toRows)
private def box12112_27_gram1125_left : Option (Grid 12) := box12112_27_gram1125_leftRows.map Grid.ofRows
private theorem box12112_27_gram1125_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1125_run64 0 0 2 3 (93286471108234) false = box12112_27_gram1125_left := by decide +kernel

private def box12112_27_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1125_run64 0 0 2 3 (93286471108234) true).map Grid.toRows)
private def box12112_27_gram1125_right : Option (Grid 12) := box12112_27_gram1125_rightRows.map Grid.ofRows
private theorem box12112_27_gram1125_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1125_run64 0 0 2 3 (93286471108234) true = box12112_27_gram1125_right := by decide +kernel

private def box12112_27_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1125_left.bind (run row12112Orientation.signs 32 0x71545483518384738173754374b243b271b2b372b14272b142b1b241b4217421432154ba4296b1a47483b263b372b172a142a2b142b16451b541b421423054ba4296b194b2638453b582b372b172b36264514031b4214321b980423054ba4296b873b263b063b582b372b172b362b432b132645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b362403143214210b263b372b36243919071403165217285a194728371837563b2637063b372b36293629162b06290626532813261325132603243912130))).map Grid.toRows)
private def box12112_27_gram1126_run0 : Option (Grid 12) := box12112_27_gram1126_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1126_run0_eq : (box12112_27_gram1125_left.bind (run row12112Orientation.signs 32 0x71545483518384738173754374b243b271b2b372b14272b142b1b241b4217421432154ba4296b1a47483b263b372b172a142a2b142b16451b541b421423054ba4296b194b2638453b582b372b172b36264514031b4214321b980423054ba4296b873b263b063b582b372b172b362b432b132645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b362403143214210b263b372b36243919071403165217285a194728371837563b2637063b372b36293629162b06290626532813261325132603243912130)) = box12112_27_gram1126_run0 := by decide +kernel

private def box12112_27_gram1126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1126_run0.bind (run row12112Orientation.signs 32 0x71545483518384738173754374b243b271b2b372b14272b142b1b241b4217421432154ba4296b1a47483b263b372b172a142a2b142b16451b541b421423054ba4296b194b2638453b582b372b172b36264514031b4214321b980423054ba4296b873b263b063b582b372b172b362b432b132645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362403143214210b263))).map Grid.toRows)
private def box12112_27_gram1126_run32 : Option (Grid 12) := box12112_27_gram1126_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1126_run32_eq : (box12112_27_gram1126_run0.bind (run row12112Orientation.signs 32 0x71545483518384738173754374b243b271b2b372b14272b142b1b241b4217421432154ba4296b1a47483b263b372b172a142a2b142b16451b541b421423054ba4296b194b2638453b582b372b172b36264514031b4214321b980423054ba4296b873b263b063b582b372b172b362b432b132645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362403143214210b263)) = box12112_27_gram1126_run32 := by decide +kernel

private def box12112_27_gram1126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1126_run32.bind (run row12112Orientation.signs 32 0x71545483518384738173754374b243b271b2b372b14272b142b1b241b4217421432154ba4296b1a47483b263b372b172a142a2b142b16451b541b421423054ba4296b194b2638453b582b372b172b36264514031b4214321b980423054ba))).map Grid.toRows)
private def box12112_27_gram1126_run64 : Option (Grid 12) := box12112_27_gram1126_run64Rows.map Grid.ofRows
private theorem box12112_27_gram1126_run64_eq : (box12112_27_gram1126_run32.bind (run row12112Orientation.signs 32 0x71545483518384738173754374b243b271b2b372b14272b142b1b241b4217421432154ba4296b1a47483b263b372b172a142a2b142b16451b541b421423054ba4296b194b2638453b582b372b172b36264514031b4214321b980423054ba)) = box12112_27_gram1126_run64 := by decide +kernel

private def box12112_27_gram1126_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1126_run64.bind (run row12112Orientation.signs 15 0x71545483518384738173754374b243b271b2b372b14272b142b1b241b421))).map Grid.toRows)
private def box12112_27_gram1126_run96 : Option (Grid 12) := box12112_27_gram1126_run96Rows.map Grid.ofRows
private theorem box12112_27_gram1126_run96_eq : (box12112_27_gram1126_run64.bind (run row12112Orientation.signs 15 0x71545483518384738173754374b243b271b2b372b14272b142b1b241b421)) = box12112_27_gram1126_run96 := by decide +kernel

private theorem box12112_27_gram1126_run : box12112_27_gram1125_left.bind (run row12112Orientation.signs 111 0x71545483518384738173754374b243b271b2b372b14272b142b1b241b4217421432154ba4296b1a47483b263b372b172a142a2b142b16451b541b421423054ba4296b194b2638453b582b372b172b36264514031b4214321b980423054ba4296b873b263b063b582b372b172b362b432b132645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b362403143214210b263b372b36243919071403165217285a194728371837563b2637063b372b36293629162b06290626532813261325132603243912130) = box12112_27_gram1126_run96 :=
  run_from_eq row12112Orientation.signs 32 79 0x71545483518384738173754374b243b271b2b372b14272b142b1b241b4217421432154ba4296b1a47483b263b372b172a142a2b142b16451b541b421423054ba4296b194b2638453b582b372b172b36264514031b4214321b980423054ba4296b873b263b063b582b372b172b362b432b132645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b362403143214210b263b372b36243919071403165217285a194728371837563b2637063b372b36293629162b06290626532813261325132603243912130 box12112_27_gram1126_run0_eq (run_from_eq row12112Orientation.signs 32 47 0x71545483518384738173754374b243b271b2b372b14272b142b1b241b4217421432154ba4296b1a47483b263b372b172a142a2b142b16451b541b421423054ba4296b194b2638453b582b372b172b36264514031b4214321b980423054ba4296b873b263b063b582b372b172b362b432b132645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362403143214210b263 box12112_27_gram1126_run32_eq (run_from_eq row12112Orientation.signs 32 15 0x71545483518384738173754374b243b271b2b372b14272b142b1b241b4217421432154ba4296b1a47483b263b372b172a142a2b142b16451b541b421423054ba4296b194b2638453b582b372b172b36264514031b4214321b980423054ba box12112_27_gram1126_run64_eq (box12112_27_gram1126_run96_eq)))

def box12112_27_gram1126 : Tree 12 := .close 111 0x71545483518384738173754374b243b271b2b372b14272b142b1b241b4217421432154ba4296b1a47483b263b372b172a142a2b142b16451b541b421423054ba4296b194b2638453b582b372b172b36264514031b4214321b980423054ba4296b873b263b063b582b372b172b362b432b132645140314321423054bab873b263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b362403143214210b263b372b36243919071403165217285a194728371837563b2637063b372b36293629162b06290626532813261325132603243912130
private theorem box12112_27_gram1126_checked : box12112_27_gram1126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1125_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1126_run (by decide +kernel)

private def box12112_27_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1125_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram1127_run0 : Option (Grid 12) := box12112_27_gram1127_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1127_run0_eq : (box12112_27_gram1125_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram1127_run0 := by decide +kernel

private theorem box12112_27_gram1127_run : box12112_27_gram1125_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram1127_run0 :=
  box12112_27_gram1127_run0_eq

def box12112_27_gram1127 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram1127_checked : box12112_27_gram1127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1125_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1127_run (by decide +kernel)

def box12112_27_gram1125 : Tree 12 := .split 68 0x518672857563b263b387b873b36293629271b387b873b2636582b362b387b8738673b2639172b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b362b387b8738673b263b3627632b3877285b8737563b2636582b3628132 2 3 (93286471108234) box12112_27_gram1126 box12112_27_gram1127
private theorem box12112_27_gram1125_checked : box12112_27_gram1125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1123_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1125_run box12112_27_gram1125_left_eq box12112_27_gram1125_right_eq box12112_27_gram1126_checked box12112_27_gram1127_checked

def box12112_27_gram1123 : Tree 12 := .split 11 0xb387b863b263b120b3877683b863b063516261326032 2 8 (-134501029272587) box12112_27_gram1124 box12112_27_gram1125
private theorem box12112_27_gram1123_checked : box12112_27_gram1123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1122_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1123_run box12112_27_gram1123_left_eq box12112_27_gram1123_right_eq box12112_27_gram1124_checked box12112_27_gram1125_checked

private def box12112_27_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1122_right.bind (run row12112Orientation.signs 11 0x803232b6b387b873b387b873b387b3868673b863b263))).map Grid.toRows)
private def box12112_27_gram1128_run0 : Option (Grid 12) := box12112_27_gram1128_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1128_run0_eq : (box12112_27_gram1122_right.bind (run row12112Orientation.signs 11 0x803232b6b387b873b387b873b387b3868673b863b263)) = box12112_27_gram1128_run0 := by decide +kernel

private theorem box12112_27_gram1128_run : box12112_27_gram1122_right.bind (run row12112Orientation.signs 11 0x803232b6b387b873b387b873b387b3868673b863b263) = box12112_27_gram1128_run0 :=
  box12112_27_gram1128_run0_eq

def box12112_27_gram1128 : Tree 12 := .close 11 0x803232b6b387b873b387b873b387b3868673b863b263
private theorem box12112_27_gram1128_checked : box12112_27_gram1128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1122_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1128_run (by decide +kernel)

def box12112_27_gram1122 : Tree 12 := .split 0 0x0 3 6 (138299053264921) box12112_27_gram1123 box12112_27_gram1128
private theorem box12112_27_gram1122_checked : box12112_27_gram1122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1121_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1122_run box12112_27_gram1122_left_eq box12112_27_gram1122_right_eq box12112_27_gram1123_checked box12112_27_gram1128_checked

private def box12112_27_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1121_right.bind (run row12112Orientation.signs 1 0x6283))).map Grid.toRows)
private def box12112_27_gram1129_run0 : Option (Grid 12) := box12112_27_gram1129_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1129_run0_eq : (box12112_27_gram1121_right.bind (run row12112Orientation.signs 1 0x6283)) = box12112_27_gram1129_run0 := by decide +kernel

private theorem box12112_27_gram1129_run : box12112_27_gram1121_right.bind (run row12112Orientation.signs 1 0x6283) = box12112_27_gram1129_run0 :=
  box12112_27_gram1129_run0_eq

def box12112_27_gram1129 : Tree 12 := .close 1 0x6283
private theorem box12112_27_gram1129_checked : box12112_27_gram1129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1121_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1129_run (by decide +kernel)

def box12112_27_gram1121 : Tree 12 := .split 11 0x21307283658286323210213061203210425382312130 3 6 (161852697455138) box12112_27_gram1122 box12112_27_gram1129
private theorem box12112_27_gram1121_checked : box12112_27_gram1121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1109_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1121_run box12112_27_gram1121_left_eq box12112_27_gram1121_right_eq box12112_27_gram1122_checked box12112_27_gram1129_checked

def box12112_27_gram1109 : Tree 12 := .split 0 0x0 2 3 (77755739981108) box12112_27_gram1110 box12112_27_gram1121
theorem box12112_27_gram1109_checked : box12112_27_gram1109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1108_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1109_run box12112_27_gram1109_left_eq box12112_27_gram1109_right_eq box12112_27_gram1110_checked box12112_27_gram1121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
