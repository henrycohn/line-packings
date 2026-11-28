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
private theorem box12112_31_gram1314_run : box12112_31_gram1288_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1288_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1288_right

private def box12112_31_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1288_right 0 0 2 3 (93429278530312) false).map Grid.toRows)
private def box12112_31_gram1314_left : Option (Grid 12) := box12112_31_gram1314_leftRows.map Grid.ofRows
private theorem box12112_31_gram1314_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1288_right 0 0 2 3 (93429278530312) false = box12112_31_gram1314_left := by decide +kernel

private def box12112_31_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1288_right 0 0 2 3 (93429278530312) true).map Grid.toRows)
private def box12112_31_gram1314_right : Option (Grid 12) := box12112_31_gram1314_rightRows.map Grid.ofRows
private theorem box12112_31_gram1314_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1288_right 0 0 2 3 (93429278530312) true = box12112_31_gram1314_right := by decide +kernel

private def box12112_31_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1314_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_31_gram1315_run0 : Option (Grid 12) := box12112_31_gram1315_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1315_run0_eq : (box12112_31_gram1314_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_31_gram1315_run0 := by decide +kernel

private theorem box12112_31_gram1315_run : box12112_31_gram1314_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_31_gram1315_run0 :=
  box12112_31_gram1315_run0_eq

private def box12112_31_gram1315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1315_run0 0 0 3 6 (162833299365137) false).map Grid.toRows)
private def box12112_31_gram1315_left : Option (Grid 12) := box12112_31_gram1315_leftRows.map Grid.ofRows
private theorem box12112_31_gram1315_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1315_run0 0 0 3 6 (162833299365137) false = box12112_31_gram1315_left := by decide +kernel

private def box12112_31_gram1315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1315_run0 0 0 3 6 (162833299365137) true).map Grid.toRows)
private def box12112_31_gram1315_right : Option (Grid 12) := box12112_31_gram1315_rightRows.map Grid.ofRows
private theorem box12112_31_gram1315_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1315_run0 0 0 3 6 (162833299365137) true = box12112_31_gram1315_right := by decide +kernel

private def box12112_31_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1315_left.bind (run row12112Orientation.signs 5 0xb387b873b38686736130))).map Grid.toRows)
private def box12112_31_gram1316_run0 : Option (Grid 12) := box12112_31_gram1316_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1316_run0_eq : (box12112_31_gram1315_left.bind (run row12112Orientation.signs 5 0xb387b873b38686736130)) = box12112_31_gram1316_run0 := by decide +kernel

private theorem box12112_31_gram1316_run : box12112_31_gram1315_left.bind (run row12112Orientation.signs 5 0xb387b873b38686736130) = box12112_31_gram1316_run0 :=
  box12112_31_gram1316_run0_eq

private def box12112_31_gram1316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1316_run0 0 0 2 8 (-75244292508353) false).map Grid.toRows)
private def box12112_31_gram1316_left : Option (Grid 12) := box12112_31_gram1316_leftRows.map Grid.ofRows
private theorem box12112_31_gram1316_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1316_run0 0 0 2 8 (-75244292508353) false = box12112_31_gram1316_left := by decide +kernel

private def box12112_31_gram1316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1316_run0 0 0 2 8 (-75244292508353) true).map Grid.toRows)
private def box12112_31_gram1316_right : Option (Grid 12) := box12112_31_gram1316_rightRows.map Grid.ofRows
private theorem box12112_31_gram1316_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1316_run0 0 0 2 8 (-75244292508353) true = box12112_31_gram1316_right := by decide +kernel

private def box12112_31_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1316_left.bind (run row12112Orientation.signs 6 0xb387b873b263b387b8736582))).map Grid.toRows)
private def box12112_31_gram1317_run0 : Option (Grid 12) := box12112_31_gram1317_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1317_run0_eq : (box12112_31_gram1316_left.bind (run row12112Orientation.signs 6 0xb387b873b263b387b8736582)) = box12112_31_gram1317_run0 := by decide +kernel

private theorem box12112_31_gram1317_run : box12112_31_gram1316_left.bind (run row12112Orientation.signs 6 0xb387b873b263b387b8736582) = box12112_31_gram1317_run0 :=
  box12112_31_gram1317_run0_eq

private def box12112_31_gram1317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1317_run0 0 0 2 3 (61927691329151) false).map Grid.toRows)
private def box12112_31_gram1317_left : Option (Grid 12) := box12112_31_gram1317_leftRows.map Grid.ofRows
private theorem box12112_31_gram1317_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1317_run0 0 0 2 3 (61927691329151) false = box12112_31_gram1317_left := by decide +kernel

private def box12112_31_gram1317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1317_run0 0 0 2 3 (61927691329151) true).map Grid.toRows)
private def box12112_31_gram1317_right : Option (Grid 12) := box12112_31_gram1317_rightRows.map Grid.ofRows
private theorem box12112_31_gram1317_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1317_run0 0 0 2 3 (61927691329151) true = box12112_31_gram1317_right := by decide +kernel

private def box12112_31_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1317_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_31_gram1318_run0 : Option (Grid 12) := box12112_31_gram1318_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1318_run0_eq : (box12112_31_gram1317_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362)) = box12112_31_gram1318_run0 := by decide +kernel

private theorem box12112_31_gram1318_run : box12112_31_gram1317_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362) = box12112_31_gram1318_run0 :=
  box12112_31_gram1318_run0_eq

def box12112_31_gram1318 : Tree 12 := .close 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362
private theorem box12112_31_gram1318_checked : box12112_31_gram1318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1317_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1318_run (by decide +kernel)

private def box12112_31_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1317_right.bind (run row12112Orientation.signs 3 0x816261322130))).map Grid.toRows)
private def box12112_31_gram1319_run0 : Option (Grid 12) := box12112_31_gram1319_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1319_run0_eq : (box12112_31_gram1317_right.bind (run row12112Orientation.signs 3 0x816261322130)) = box12112_31_gram1319_run0 := by decide +kernel

private theorem box12112_31_gram1319_run : box12112_31_gram1317_right.bind (run row12112Orientation.signs 3 0x816261322130) = box12112_31_gram1319_run0 :=
  box12112_31_gram1319_run0_eq

private def box12112_31_gram1319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1319_run0 0 0 3 6 (139400520222986) false).map Grid.toRows)
private def box12112_31_gram1319_left : Option (Grid 12) := box12112_31_gram1319_leftRows.map Grid.ofRows
private theorem box12112_31_gram1319_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1319_run0 0 0 3 6 (139400520222986) false = box12112_31_gram1319_left := by decide +kernel

private def box12112_31_gram1319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1319_run0 0 0 3 6 (139400520222986) true).map Grid.toRows)
private def box12112_31_gram1319_right : Option (Grid 12) := box12112_31_gram1319_rightRows.map Grid.ofRows
private theorem box12112_31_gram1319_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1319_run0 0 0 3 6 (139400520222986) true = box12112_31_gram1319_right := by decide +kernel

private def box12112_31_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1319_left.bind (run row12112Orientation.signs 9 0x7563726376838673b1735162653261326032))).map Grid.toRows)
private def box12112_31_gram1320_run0 : Option (Grid 12) := box12112_31_gram1320_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1320_run0_eq : (box12112_31_gram1319_left.bind (run row12112Orientation.signs 9 0x7563726376838673b1735162653261326032)) = box12112_31_gram1320_run0 := by decide +kernel

private theorem box12112_31_gram1320_run : box12112_31_gram1319_left.bind (run row12112Orientation.signs 9 0x7563726376838673b1735162653261326032) = box12112_31_gram1320_run0 :=
  box12112_31_gram1320_run0_eq

private def box12112_31_gram1320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1320_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram1320_left : Option (Grid 12) := box12112_31_gram1320_leftRows.map Grid.ofRows
private theorem box12112_31_gram1320_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1320_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram1320_left := by decide +kernel

private def box12112_31_gram1320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1320_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram1320_right : Option (Grid 12) := box12112_31_gram1320_rightRows.map Grid.ofRows
private theorem box12112_31_gram1320_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1320_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram1320_right := by decide +kernel

private def box12112_31_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1320_left.bind (run row12112Orientation.signs 13 0xb263b387b873b362b387b873b263b36251868673b26376217285))).map Grid.toRows)
private def box12112_31_gram1321_run0 : Option (Grid 12) := box12112_31_gram1321_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1321_run0_eq : (box12112_31_gram1320_left.bind (run row12112Orientation.signs 13 0xb263b387b873b362b387b873b263b36251868673b26376217285)) = box12112_31_gram1321_run0 := by decide +kernel

private theorem box12112_31_gram1321_run : box12112_31_gram1320_left.bind (run row12112Orientation.signs 13 0xb263b387b873b362b387b873b263b36251868673b26376217285) = box12112_31_gram1321_run0 :=
  box12112_31_gram1321_run0_eq

private def box12112_31_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1321_run0 0 0 2 3 (77678484929731) false).map Grid.toRows)
private def box12112_31_gram1321_left : Option (Grid 12) := box12112_31_gram1321_leftRows.map Grid.ofRows
private theorem box12112_31_gram1321_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1321_run0 0 0 2 3 (77678484929731) false = box12112_31_gram1321_left := by decide +kernel

private def box12112_31_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1321_run0 0 0 2 3 (77678484929731) true).map Grid.toRows)
private def box12112_31_gram1321_right : Option (Grid 12) := box12112_31_gram1321_rightRows.map Grid.ofRows
private theorem box12112_31_gram1321_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1321_run0 0 0 2 3 (77678484929731) true = box12112_31_gram1321_right := by decide +kernel

private def box12112_31_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1321_left.bind (run row12112Orientation.signs 32 0x21b77285b1a4a19482b3b283b3729172b362a152b43271325132432121304210a2b832b6a8b5728582b372b3b583b283b873b563b263b372b3624391425140316521538651868673b263b372b36293627632439192716521813072857563b26372635182b372b3629362916281628062653261325132603292712130))).map Grid.toRows)
private def box12112_31_gram1322_run0 : Option (Grid 12) := box12112_31_gram1322_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1322_run0_eq : (box12112_31_gram1321_left.bind (run row12112Orientation.signs 32 0x21b77285b1a4a19482b3b283b3729172b362a152b43271325132432121304210a2b832b6a8b5728582b372b3b583b283b873b563b263b372b3624391425140316521538651868673b263b372b36293627632439192716521813072857563b26372635182b372b3629362916281628062653261325132603292712130)) = box12112_31_gram1322_run0 := by decide +kernel

private def box12112_31_gram1322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1322_run0.bind (run row12112Orientation.signs 30 0x21b77285b1a4a19482b3b283b3729172b362a152b43271325132432121304210a2b832b6a8b5728582b372b3b583b283b873b563b263b372b3624391))).map Grid.toRows)
private def box12112_31_gram1322_run32 : Option (Grid 12) := box12112_31_gram1322_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1322_run32_eq : (box12112_31_gram1322_run0.bind (run row12112Orientation.signs 30 0x21b77285b1a4a19482b3b283b3729172b362a152b43271325132432121304210a2b832b6a8b5728582b372b3b583b283b873b563b263b372b3624391)) = box12112_31_gram1322_run32 := by decide +kernel

private theorem box12112_31_gram1322_run : box12112_31_gram1321_left.bind (run row12112Orientation.signs 62 0x21b77285b1a4a19482b3b283b3729172b362a152b43271325132432121304210a2b832b6a8b5728582b372b3b583b283b873b563b263b372b3624391425140316521538651868673b263b372b36293627632439192716521813072857563b26372635182b372b3629362916281628062653261325132603292712130) = box12112_31_gram1322_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x21b77285b1a4a19482b3b283b3729172b362a152b43271325132432121304210a2b832b6a8b5728582b372b3b583b283b873b563b263b372b3624391425140316521538651868673b263b372b36293627632439192716521813072857563b26372635182b372b3629362916281628062653261325132603292712130 box12112_31_gram1322_run0_eq (box12112_31_gram1322_run32_eq)

def box12112_31_gram1322 : Tree 12 := .close 62 0x21b77285b1a4a19482b3b283b3729172b362a152b43271325132432121304210a2b832b6a8b5728582b372b3b583b283b873b563b263b372b3624391425140316521538651868673b263b372b36293627632439192716521813072857563b26372635182b372b3629362916281628062653261325132603292712130
private theorem box12112_31_gram1322_checked : box12112_31_gram1322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1321_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1322_run (by decide +kernel)

private def box12112_31_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1321_right.bind (run row12112Orientation.signs 32 0x403143214230b387b873b263b362403143214230b387b873b263403143214210b387b873b3624031432143916521421072857563b263425393629162b062653261325132603292712130))).map Grid.toRows)
private def box12112_31_gram1323_run0 : Option (Grid 12) := box12112_31_gram1323_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1323_run0_eq : (box12112_31_gram1321_right.bind (run row12112Orientation.signs 32 0x403143214230b387b873b263b362403143214230b387b873b263403143214210b387b873b3624031432143916521421072857563b263425393629162b062653261325132603292712130)) = box12112_31_gram1323_run0 := by decide +kernel

private def box12112_31_gram1323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1323_run0.bind (run row12112Orientation.signs 5 0x403143214230b387b873))).map Grid.toRows)
private def box12112_31_gram1323_run32 : Option (Grid 12) := box12112_31_gram1323_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1323_run32_eq : (box12112_31_gram1323_run0.bind (run row12112Orientation.signs 5 0x403143214230b387b873)) = box12112_31_gram1323_run32 := by decide +kernel

private theorem box12112_31_gram1323_run : box12112_31_gram1321_right.bind (run row12112Orientation.signs 37 0x403143214230b387b873b263b362403143214230b387b873b263403143214210b387b873b3624031432143916521421072857563b263425393629162b062653261325132603292712130) = box12112_31_gram1323_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x403143214230b387b873b263b362403143214230b387b873b263403143214210b387b873b3624031432143916521421072857563b263425393629162b062653261325132603292712130 box12112_31_gram1323_run0_eq (box12112_31_gram1323_run32_eq)

private def box12112_31_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1323_run32 0 0 3 6 (127684130651910) false).map Grid.toRows)
private def box12112_31_gram1323_left : Option (Grid 12) := box12112_31_gram1323_leftRows.map Grid.ofRows
private theorem box12112_31_gram1323_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1323_run32 0 0 3 6 (127684130651910) false = box12112_31_gram1323_left := by decide +kernel

private def box12112_31_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1323_run32 0 0 3 6 (127684130651910) true).map Grid.toRows)
private def box12112_31_gram1323_right : Option (Grid 12) := box12112_31_gram1323_rightRows.map Grid.ofRows
private theorem box12112_31_gram1323_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1323_run32 0 0 3 6 (127684130651910) true = box12112_31_gram1323_right := by decide +kernel

private def box12112_31_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1323_left.bind (run row12112Orientation.signs 32 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b42143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b372b172b36251324031b4214321b970643042304296b98653868673b263b0637063b372b172b3627632b432b13290714031432164304230a1947683b26372637063b3629162906261326032403143214230))).map Grid.toRows)
private def box12112_31_gram1324_run0 : Option (Grid 12) := box12112_31_gram1324_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1324_run0_eq : (box12112_31_gram1323_left.bind (run row12112Orientation.signs 32 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b42143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b372b172b36251324031b4214321b970643042304296b98653868673b263b0637063b372b172b3627632b432b13290714031432164304230a1947683b26372637063b3629162906261326032403143214230)) = box12112_31_gram1324_run0 := by decide +kernel

private def box12112_31_gram1324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1324_run0.bind (run row12112Orientation.signs 32 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b42143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b372b172b36251324031b4214321b9706430))).map Grid.toRows)
private def box12112_31_gram1324_run32 : Option (Grid 12) := box12112_31_gram1324_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1324_run32_eq : (box12112_31_gram1324_run0.bind (run row12112Orientation.signs 32 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b42143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b372b172b36251324031b4214321b9706430)) = box12112_31_gram1324_run32 := by decide +kernel

private def box12112_31_gram1324_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1324_run32.bind (run row12112Orientation.signs 7 0xb271b2414296b1a471b2b172b142))).map Grid.toRows)
private def box12112_31_gram1324_run64 : Option (Grid 12) := box12112_31_gram1324_run64Rows.map Grid.ofRows
private theorem box12112_31_gram1324_run64_eq : (box12112_31_gram1324_run32.bind (run row12112Orientation.signs 7 0xb271b2414296b1a471b2b172b142)) = box12112_31_gram1324_run64 := by decide +kernel

private theorem box12112_31_gram1324_run : box12112_31_gram1323_left.bind (run row12112Orientation.signs 71 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b42143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b372b172b36251324031b4214321b970643042304296b98653868673b263b0637063b372b172b3627632b432b13290714031432164304230a1947683b26372637063b3629162906261326032403143214230) = box12112_31_gram1324_run64 :=
  run_from_eq row12112Orientation.signs 32 39 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b42143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b372b172b36251324031b4214321b970643042304296b98653868673b263b0637063b372b172b3627632b432b13290714031432164304230a1947683b26372637063b3629162906261326032403143214230 box12112_31_gram1324_run0_eq (run_from_eq row12112Orientation.signs 32 7 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b42143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b372b172b36251324031b4214321b9706430 box12112_31_gram1324_run32_eq (box12112_31_gram1324_run64_eq))

def box12112_31_gram1324 : Tree 12 := .close 71 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b42143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b372b172b36251324031b4214321b970643042304296b98653868673b263b0637063b372b172b3627632b432b13290714031432164304230a1947683b26372637063b3629162906261326032403143214230
private theorem box12112_31_gram1324_checked : box12112_31_gram1324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1323_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1324_run (by decide +kernel)

private def box12112_31_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1323_right.bind (run row12112Orientation.signs 32 0x321021b7b1949174b26374b2b37242b14251b4217421b98074ba54baa7b87483b873b563b2637263b0634253b372b172b362b13290716521b421b48053867683b183b8738673b263b06370638453b172b3629162b062906261326032))).map Grid.toRows)
private def box12112_31_gram1325_run0 : Option (Grid 12) := box12112_31_gram1325_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1325_run0_eq : (box12112_31_gram1323_right.bind (run row12112Orientation.signs 32 0x321021b7b1949174b26374b2b37242b14251b4217421b98074ba54baa7b87483b873b563b2637263b0634253b372b172b362b13290716521b421b48053867683b183b8738673b263b06370638453b172b3629162b062906261326032)) = box12112_31_gram1325_run0 := by decide +kernel

private def box12112_31_gram1325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1325_run0.bind (run row12112Orientation.signs 14 0x321021b7b1949174b26374b2b37242b14251b4217421b98074ba54ba))).map Grid.toRows)
private def box12112_31_gram1325_run32 : Option (Grid 12) := box12112_31_gram1325_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1325_run32_eq : (box12112_31_gram1325_run0.bind (run row12112Orientation.signs 14 0x321021b7b1949174b26374b2b37242b14251b4217421b98074ba54ba)) = box12112_31_gram1325_run32 := by decide +kernel

private theorem box12112_31_gram1325_run : box12112_31_gram1323_right.bind (run row12112Orientation.signs 46 0x321021b7b1949174b26374b2b37242b14251b4217421b98074ba54baa7b87483b873b563b2637263b0634253b372b172b362b13290716521b421b48053867683b183b8738673b263b06370638453b172b3629162b062906261326032) = box12112_31_gram1325_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x321021b7b1949174b26374b2b37242b14251b4217421b98074ba54baa7b87483b873b563b2637263b0634253b372b172b362b13290716521b421b48053867683b183b8738673b263b06370638453b172b3629162b062906261326032 box12112_31_gram1325_run0_eq (box12112_31_gram1325_run32_eq)

def box12112_31_gram1325 : Tree 12 := .close 46 0x321021b7b1949174b26374b2b37242b14251b4217421b98074ba54baa7b87483b873b563b2637263b0634253b372b172b362b13290716521b421b48053867683b183b8738673b263b06370638453b172b3629162b062906261326032
private theorem box12112_31_gram1325_checked : box12112_31_gram1325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1323_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1325_run (by decide +kernel)

def box12112_31_gram1323 : Tree 12 := .split 37 0x403143214230b387b873b263b362403143214230b387b873b263403143214210b387b873b3624031432143916521421072857563b263425393629162b062653261325132603292712130 3 6 (127684130651910) box12112_31_gram1324 box12112_31_gram1325
private theorem box12112_31_gram1323_checked : box12112_31_gram1323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1321_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1323_run box12112_31_gram1323_left_eq box12112_31_gram1323_right_eq box12112_31_gram1324_checked box12112_31_gram1325_checked

def box12112_31_gram1321 : Tree 12 := .split 13 0xb263b387b873b362b387b873b263b36251868673b26376217285 2 3 (77678484929731) box12112_31_gram1322 box12112_31_gram1323
private theorem box12112_31_gram1321_checked : box12112_31_gram1321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1320_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1321_run box12112_31_gram1321_left_eq box12112_31_gram1321_right_eq box12112_31_gram1322_checked box12112_31_gram1323_checked

private def box12112_31_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1320_right.bind (run row12112Orientation.signs 9 0x873272803280326072307083706360828062))).map Grid.toRows)
private def box12112_31_gram1326_run0 : Option (Grid 12) := box12112_31_gram1326_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1326_run0_eq : (box12112_31_gram1320_right.bind (run row12112Orientation.signs 9 0x873272803280326072307083706360828062)) = box12112_31_gram1326_run0 := by decide +kernel

private theorem box12112_31_gram1326_run : box12112_31_gram1320_right.bind (run row12112Orientation.signs 9 0x873272803280326072307083706360828062) = box12112_31_gram1326_run0 :=
  box12112_31_gram1326_run0_eq

def box12112_31_gram1326 : Tree 12 := .close 9 0x873272803280326072307083706360828062
private theorem box12112_31_gram1326_checked : box12112_31_gram1326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1320_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1326_run (by decide +kernel)

def box12112_31_gram1320 : Tree 12 := .split 9 0x7563726376838673b1735162653261326032 2 8 (-97653386698534) box12112_31_gram1321 box12112_31_gram1326
private theorem box12112_31_gram1320_checked : box12112_31_gram1320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1319_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1320_run box12112_31_gram1320_left_eq box12112_31_gram1320_right_eq box12112_31_gram1321_checked box12112_31_gram1326_checked

private def box12112_31_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1319_right.bind (run row12112Orientation.signs 18 0x32b6b387b873b362b38732b6b286b87386737621b387b386728575938673b86372639362))).map Grid.toRows)
private def box12112_31_gram1327_run0 : Option (Grid 12) := box12112_31_gram1327_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1327_run0_eq : (box12112_31_gram1319_right.bind (run row12112Orientation.signs 18 0x32b6b387b873b362b38732b6b286b87386737621b387b386728575938673b86372639362)) = box12112_31_gram1327_run0 := by decide +kernel

private theorem box12112_31_gram1327_run : box12112_31_gram1319_right.bind (run row12112Orientation.signs 18 0x32b6b387b873b362b38732b6b286b87386737621b387b386728575938673b86372639362) = box12112_31_gram1327_run0 :=
  box12112_31_gram1327_run0_eq

def box12112_31_gram1327 : Tree 12 := .close 18 0x32b6b387b873b362b38732b6b286b87386737621b387b386728575938673b86372639362
private theorem box12112_31_gram1327_checked : box12112_31_gram1327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1319_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1327_run (by decide +kernel)

def box12112_31_gram1319 : Tree 12 := .split 3 0x816261322130 3 6 (139400520222986) box12112_31_gram1320 box12112_31_gram1327
private theorem box12112_31_gram1319_checked : box12112_31_gram1319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1317_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1319_run box12112_31_gram1319_left_eq box12112_31_gram1319_right_eq box12112_31_gram1320_checked box12112_31_gram1327_checked

def box12112_31_gram1317 : Tree 12 := .split 6 0xb387b873b263b387b8736582 2 3 (61927691329151) box12112_31_gram1318 box12112_31_gram1319
private theorem box12112_31_gram1317_checked : box12112_31_gram1317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1316_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1317_run box12112_31_gram1317_left_eq box12112_31_gram1317_right_eq box12112_31_gram1318_checked box12112_31_gram1319_checked

private def box12112_31_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1316_right.bind (run row12112Orientation.signs 5 0xb387b386b86386208062))).map Grid.toRows)
private def box12112_31_gram1328_run0 : Option (Grid 12) := box12112_31_gram1328_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1328_run0_eq : (box12112_31_gram1316_right.bind (run row12112Orientation.signs 5 0xb387b386b86386208062)) = box12112_31_gram1328_run0 := by decide +kernel

private theorem box12112_31_gram1328_run : box12112_31_gram1316_right.bind (run row12112Orientation.signs 5 0xb387b386b86386208062) = box12112_31_gram1328_run0 :=
  box12112_31_gram1328_run0_eq

def box12112_31_gram1328 : Tree 12 := .close 5 0xb387b386b86386208062
private theorem box12112_31_gram1328_checked : box12112_31_gram1328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1316_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1328_run (by decide +kernel)

def box12112_31_gram1316 : Tree 12 := .split 5 0xb387b873b38686736130 2 8 (-75244292508353) box12112_31_gram1317 box12112_31_gram1328
private theorem box12112_31_gram1316_checked : box12112_31_gram1316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1315_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1316_run box12112_31_gram1316_left_eq box12112_31_gram1316_right_eq box12112_31_gram1317_checked box12112_31_gram1328_checked

private def box12112_31_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1315_right.bind (run row12112Orientation.signs 1 0x9063))).map Grid.toRows)
private def box12112_31_gram1329_run0 : Option (Grid 12) := box12112_31_gram1329_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1329_run0_eq : (box12112_31_gram1315_right.bind (run row12112Orientation.signs 1 0x9063)) = box12112_31_gram1329_run0 := by decide +kernel

private theorem box12112_31_gram1329_run : box12112_31_gram1315_right.bind (run row12112Orientation.signs 1 0x9063) = box12112_31_gram1329_run0 :=
  box12112_31_gram1329_run0_eq

def box12112_31_gram1329 : Tree 12 := .close 1 0x9063
private theorem box12112_31_gram1329_checked : box12112_31_gram1329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1315_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1329_run (by decide +kernel)

def box12112_31_gram1315 : Tree 12 := .split 1 0x6032 3 6 (162833299365137) box12112_31_gram1316 box12112_31_gram1329
private theorem box12112_31_gram1315_checked : box12112_31_gram1315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1314_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1315_run box12112_31_gram1315_left_eq box12112_31_gram1315_right_eq box12112_31_gram1316_checked box12112_31_gram1329_checked

private def box12112_31_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1314_right.bind (run row12112Orientation.signs 14 0x42103210213032102130321021306120321021303210425372302130))).map Grid.toRows)
private def box12112_31_gram1330_run0 : Option (Grid 12) := box12112_31_gram1330_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1330_run0_eq : (box12112_31_gram1314_right.bind (run row12112Orientation.signs 14 0x42103210213032102130321021306120321021303210425372302130)) = box12112_31_gram1330_run0 := by decide +kernel

private theorem box12112_31_gram1330_run : box12112_31_gram1314_right.bind (run row12112Orientation.signs 14 0x42103210213032102130321021306120321021303210425372302130) = box12112_31_gram1330_run0 :=
  box12112_31_gram1330_run0_eq

private def box12112_31_gram1330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1330_run0 0 0 3 6 (162833299365137) false).map Grid.toRows)
private def box12112_31_gram1330_left : Option (Grid 12) := box12112_31_gram1330_leftRows.map Grid.ofRows
private theorem box12112_31_gram1330_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1330_run0 0 0 3 6 (162833299365137) false = box12112_31_gram1330_left := by decide +kernel

private def box12112_31_gram1330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1330_run0 0 0 3 6 (162833299365137) true).map Grid.toRows)
private def box12112_31_gram1330_right : Option (Grid 12) := box12112_31_gram1330_rightRows.map Grid.ofRows
private theorem box12112_31_gram1330_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1330_run0 0 0 3 6 (162833299365137) true = box12112_31_gram1330_right := by decide +kernel

private def box12112_31_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1330_left.bind (run row12112Orientation.signs 32 0x4251b432b13251324321b387b873b263b36251424230b387b873b263403143214210b387b87340314321b387b386b873867343917621b387b386b8738673726393629162927172617621b120b386768386737263b06361326032))).map Grid.toRows)
private def box12112_31_gram1331_run0 : Option (Grid 12) := box12112_31_gram1331_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1331_run0_eq : (box12112_31_gram1330_left.bind (run row12112Orientation.signs 32 0x4251b432b13251324321b387b873b263b36251424230b387b873b263403143214210b387b87340314321b387b386b873867343917621b387b386b8738673726393629162927172617621b120b386768386737263b06361326032)) = box12112_31_gram1331_run0 := by decide +kernel

private def box12112_31_gram1331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1331_run0.bind (run row12112Orientation.signs 13 0x4251b432b13251324321b387b873b263b36251424230b387b873))).map Grid.toRows)
private def box12112_31_gram1331_run32 : Option (Grid 12) := box12112_31_gram1331_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1331_run32_eq : (box12112_31_gram1331_run0.bind (run row12112Orientation.signs 13 0x4251b432b13251324321b387b873b263b36251424230b387b873)) = box12112_31_gram1331_run32 := by decide +kernel

private theorem box12112_31_gram1331_run : box12112_31_gram1330_left.bind (run row12112Orientation.signs 45 0x4251b432b13251324321b387b873b263b36251424230b387b873b263403143214210b387b87340314321b387b386b873867343917621b387b386b8738673726393629162927172617621b120b386768386737263b06361326032) = box12112_31_gram1331_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x4251b432b13251324321b387b873b263b36251424230b387b873b263403143214210b387b87340314321b387b386b873867343917621b387b386b8738673726393629162927172617621b120b386768386737263b06361326032 box12112_31_gram1331_run0_eq (box12112_31_gram1331_run32_eq)

private def box12112_31_gram1331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1331_run32 0 0 2 8 (-85479190796378) false).map Grid.toRows)
private def box12112_31_gram1331_left : Option (Grid 12) := box12112_31_gram1331_leftRows.map Grid.ofRows
private theorem box12112_31_gram1331_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1331_run32 0 0 2 8 (-85479190796378) false = box12112_31_gram1331_left := by decide +kernel

private def box12112_31_gram1331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1331_run32 0 0 2 8 (-85479190796378) true).map Grid.toRows)
private def box12112_31_gram1331_right : Option (Grid 12) := box12112_31_gram1331_rightRows.map Grid.ofRows
private theorem box12112_31_gram1331_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1331_run32 0 0 2 8 (-85479190796378) true = box12112_31_gram1331_right := by decide +kernel

private def box12112_31_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1331_left.bind (run row12112Orientation.signs 32 0xb387b1a4b873b172b261b421b387b1a4b873b172b261b421b387b1a4b873b172b362b261b421b387b1a4b873b172b261b421b1a4b172b362b261b421b1a4b421b172a142b26143214230b1a4a154a142543240314321423040314321423040314321))).map Grid.toRows)
private def box12112_31_gram1332_run0 : Option (Grid 12) := box12112_31_gram1332_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1332_run0_eq : (box12112_31_gram1331_left.bind (run row12112Orientation.signs 32 0xb387b1a4b873b172b261b421b387b1a4b873b172b261b421b387b1a4b873b172b362b261b421b387b1a4b873b172b261b421b1a4b172b362b261b421b1a4b421b172a142b26143214230b1a4a154a142543240314321423040314321423040314321)) = box12112_31_gram1332_run0 := by decide +kernel

private def box12112_31_gram1332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1332_run0.bind (run row12112Orientation.signs 17 0xb387b1a4b873b172b261b421b387b1a4b873b172b261b421b387b1a4b873b172b362))).map Grid.toRows)
private def box12112_31_gram1332_run32 : Option (Grid 12) := box12112_31_gram1332_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1332_run32_eq : (box12112_31_gram1332_run0.bind (run row12112Orientation.signs 17 0xb387b1a4b873b172b261b421b387b1a4b873b172b261b421b387b1a4b873b172b362)) = box12112_31_gram1332_run32 := by decide +kernel

private theorem box12112_31_gram1332_run : box12112_31_gram1331_left.bind (run row12112Orientation.signs 49 0xb387b1a4b873b172b261b421b387b1a4b873b172b261b421b387b1a4b873b172b362b261b421b387b1a4b873b172b261b421b1a4b172b362b261b421b1a4b421b172a142b26143214230b1a4a154a142543240314321423040314321423040314321) = box12112_31_gram1332_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb387b1a4b873b172b261b421b387b1a4b873b172b261b421b387b1a4b873b172b362b261b421b387b1a4b873b172b261b421b1a4b172b362b261b421b1a4b421b172a142b26143214230b1a4a154a142543240314321423040314321423040314321 box12112_31_gram1332_run0_eq (box12112_31_gram1332_run32_eq)

private def box12112_31_gram1332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1332_run32 0 0 3 6 (139400520222986) false).map Grid.toRows)
private def box12112_31_gram1332_left : Option (Grid 12) := box12112_31_gram1332_leftRows.map Grid.ofRows
private theorem box12112_31_gram1332_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1332_run32 0 0 3 6 (139400520222986) false = box12112_31_gram1332_left := by decide +kernel

private def box12112_31_gram1332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1332_run32 0 0 3 6 (139400520222986) true).map Grid.toRows)
private def box12112_31_gram1332_right : Option (Grid 12) := box12112_31_gram1332_rightRows.map Grid.ofRows
private theorem box12112_31_gram1332_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1332_run32 0 0 3 6 (139400520222986) true = box12112_31_gram1332_right := by decide +kernel

private def box12112_31_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1332_left.bind (run row12112Orientation.signs 32 0x21b7b1a4a154548351838473817374b271b2b142a142a2b172b142b1b241b4217421432142304296b172b142a142a2b172b1b2614031b4216421432142304296b172b142b26172614031b421642143214296b1a4a1947683b2638163b172b362916264326132b261b421))).map Grid.toRows)
private def box12112_31_gram1333_run0 : Option (Grid 12) := box12112_31_gram1333_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1333_run0_eq : (box12112_31_gram1332_left.bind (run row12112Orientation.signs 32 0x21b7b1a4a154548351838473817374b271b2b142a142a2b172b142b1b241b4217421432142304296b172b142a142a2b172b1b2614031b4216421432142304296b172b142b26172614031b421642143214296b1a4a1947683b2638163b172b362916264326132b261b421)) = box12112_31_gram1333_run0 := by decide +kernel

private def box12112_31_gram1333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1333_run0.bind (run row12112Orientation.signs 21 0x21b7b1a4a154548351838473817374b271b2b142a142a2b172b142b1b241b4217421432142304296b172))).map Grid.toRows)
private def box12112_31_gram1333_run32 : Option (Grid 12) := box12112_31_gram1333_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1333_run32_eq : (box12112_31_gram1333_run0.bind (run row12112Orientation.signs 21 0x21b7b1a4a154548351838473817374b271b2b142a142a2b172b142b1b241b4217421432142304296b172)) = box12112_31_gram1333_run32 := by decide +kernel

private theorem box12112_31_gram1333_run : box12112_31_gram1332_left.bind (run row12112Orientation.signs 53 0x21b7b1a4a154548351838473817374b271b2b142a142a2b172b142b1b241b4217421432142304296b172b142a142a2b172b1b2614031b4216421432142304296b172b142b26172614031b421642143214296b1a4a1947683b2638163b172b362916264326132b261b421) = box12112_31_gram1333_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x21b7b1a4a154548351838473817374b271b2b142a142a2b172b142b1b241b4217421432142304296b172b142a142a2b172b1b2614031b4216421432142304296b172b142b26172614031b421642143214296b1a4a1947683b2638163b172b362916264326132b261b421 box12112_31_gram1333_run0_eq (box12112_31_gram1333_run32_eq)

def box12112_31_gram1333 : Tree 12 := .close 53 0x21b7b1a4a154548351838473817374b271b2b142a142a2b172b142b1b241b4217421432142304296b172b142a142a2b172b1b2614031b4216421432142304296b172b142b26172614031b421642143214296b1a4a1947683b2638163b172b362916264326132b261b421
private theorem box12112_31_gram1333_checked : box12112_31_gram1333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1332_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1333_run (by decide +kernel)

private def box12112_31_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1332_right.bind (run row12112Orientation.signs 25 0xb172b14242b14251b421b286b1a4a154b8738673b1725162726176217260b387b386b2867683658360838673b86370636132))).map Grid.toRows)
private def box12112_31_gram1334_run0 : Option (Grid 12) := box12112_31_gram1334_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1334_run0_eq : (box12112_31_gram1332_right.bind (run row12112Orientation.signs 25 0xb172b14242b14251b421b286b1a4a154b8738673b1725162726176217260b387b386b2867683658360838673b86370636132)) = box12112_31_gram1334_run0 := by decide +kernel

private theorem box12112_31_gram1334_run : box12112_31_gram1332_right.bind (run row12112Orientation.signs 25 0xb172b14242b14251b421b286b1a4a154b8738673b1725162726176217260b387b386b2867683658360838673b86370636132) = box12112_31_gram1334_run0 :=
  box12112_31_gram1334_run0_eq

def box12112_31_gram1334 : Tree 12 := .close 25 0xb172b14242b14251b421b286b1a4a154b8738673b1725162726176217260b387b386b2867683658360838673b86370636132
private theorem box12112_31_gram1334_checked : box12112_31_gram1334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1332_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1334_run (by decide +kernel)

def box12112_31_gram1332 : Tree 12 := .split 49 0xb387b1a4b873b172b261b421b387b1a4b873b172b261b421b387b1a4b873b172b362b261b421b387b1a4b873b172b261b421b1a4b172b362b261b421b1a4b421b172a142b26143214230b1a4a154a142543240314321423040314321423040314321 3 6 (139400520222986) box12112_31_gram1333 box12112_31_gram1334
private theorem box12112_31_gram1332_checked : box12112_31_gram1332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1331_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1332_run box12112_31_gram1332_left_eq box12112_31_gram1332_right_eq box12112_31_gram1333_checked box12112_31_gram1334_checked

private def box12112_31_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1331_right.bind (run row12112Orientation.signs 2 0x21838162))).map Grid.toRows)
private def box12112_31_gram1335_run0 : Option (Grid 12) := box12112_31_gram1335_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1335_run0_eq : (box12112_31_gram1331_right.bind (run row12112Orientation.signs 2 0x21838162)) = box12112_31_gram1335_run0 := by decide +kernel

private theorem box12112_31_gram1335_run : box12112_31_gram1331_right.bind (run row12112Orientation.signs 2 0x21838162) = box12112_31_gram1335_run0 :=
  box12112_31_gram1335_run0_eq

def box12112_31_gram1335 : Tree 12 := .close 2 0x21838162
private theorem box12112_31_gram1335_checked : box12112_31_gram1335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1331_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1335_run (by decide +kernel)

def box12112_31_gram1331 : Tree 12 := .split 45 0x4251b432b13251324321b387b873b263b36251424230b387b873b263403143214210b387b87340314321b387b386b873867343917621b387b386b8738673726393629162927172617621b120b386768386737263b06361326032 2 8 (-85479190796378) box12112_31_gram1332 box12112_31_gram1335
private theorem box12112_31_gram1331_checked : box12112_31_gram1331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1330_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1331_run box12112_31_gram1331_left_eq box12112_31_gram1331_right_eq box12112_31_gram1332_checked box12112_31_gram1335_checked

private def box12112_31_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1330_right.bind (run row12112Orientation.signs 1 0x9063))).map Grid.toRows)
private def box12112_31_gram1336_run0 : Option (Grid 12) := box12112_31_gram1336_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1336_run0_eq : (box12112_31_gram1330_right.bind (run row12112Orientation.signs 1 0x9063)) = box12112_31_gram1336_run0 := by decide +kernel

private theorem box12112_31_gram1336_run : box12112_31_gram1330_right.bind (run row12112Orientation.signs 1 0x9063) = box12112_31_gram1336_run0 :=
  box12112_31_gram1336_run0_eq

def box12112_31_gram1336 : Tree 12 := .close 1 0x9063
private theorem box12112_31_gram1336_checked : box12112_31_gram1336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1330_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1336_run (by decide +kernel)

def box12112_31_gram1330 : Tree 12 := .split 14 0x42103210213032102130321021306120321021303210425372302130 3 6 (162833299365137) box12112_31_gram1331 box12112_31_gram1336
private theorem box12112_31_gram1330_checked : box12112_31_gram1330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1314_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1330_run box12112_31_gram1330_left_eq box12112_31_gram1330_right_eq box12112_31_gram1331_checked box12112_31_gram1336_checked

def box12112_31_gram1314 : Tree 12 := .split 0 0x0 2 3 (93429278530312) box12112_31_gram1315 box12112_31_gram1330
theorem box12112_31_gram1314_checked : box12112_31_gram1314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1288_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1314_run box12112_31_gram1314_left_eq box12112_31_gram1314_right_eq box12112_31_gram1315_checked box12112_31_gram1330_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
