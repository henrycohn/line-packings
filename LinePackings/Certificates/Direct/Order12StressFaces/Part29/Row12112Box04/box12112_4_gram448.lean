module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_4_gram448_run : box12112_4_gram432_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram432_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram432_right

private def box12112_4_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram432_right 0 0 2 3 (82416647891463) false).map Grid.toRows)
private def box12112_4_gram448_left : Option (Grid 12) := box12112_4_gram448_leftRows.map Grid.ofRows
private theorem box12112_4_gram448_left_eq : splitChild? row12112Orientation.signs box12112_4_gram432_right 0 0 2 3 (82416647891463) false = box12112_4_gram448_left := by decide +kernel

private def box12112_4_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram432_right 0 0 2 3 (82416647891463) true).map Grid.toRows)
private def box12112_4_gram448_right : Option (Grid 12) := box12112_4_gram448_rightRows.map Grid.ofRows
private theorem box12112_4_gram448_right_eq : splitChild? row12112Orientation.signs box12112_4_gram432_right 0 0 2 3 (82416647891463) true = box12112_4_gram448_right := by decide +kernel

private def box12112_4_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram448_left.bind (run row12112Orientation.signs 3 0xb387b873b362))).map Grid.toRows)
private def box12112_4_gram449_run0 : Option (Grid 12) := box12112_4_gram449_run0Rows.map Grid.ofRows
private theorem box12112_4_gram449_run0_eq : (box12112_4_gram448_left.bind (run row12112Orientation.signs 3 0xb387b873b362)) = box12112_4_gram449_run0 := by decide +kernel

private theorem box12112_4_gram449_run : box12112_4_gram448_left.bind (run row12112Orientation.signs 3 0xb387b873b362) = box12112_4_gram449_run0 :=
  box12112_4_gram449_run0_eq

private def box12112_4_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram449_run0 0 0 3 6 (156297468538858) false).map Grid.toRows)
private def box12112_4_gram449_left : Option (Grid 12) := box12112_4_gram449_leftRows.map Grid.ofRows
private theorem box12112_4_gram449_left_eq : splitChild? row12112Orientation.signs box12112_4_gram449_run0 0 0 3 6 (156297468538858) false = box12112_4_gram449_left := by decide +kernel

private def box12112_4_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram449_run0 0 0 3 6 (156297468538858) true).map Grid.toRows)
private def box12112_4_gram449_right : Option (Grid 12) := box12112_4_gram449_rightRows.map Grid.ofRows
private theorem box12112_4_gram449_right_eq : splitChild? row12112Orientation.signs box12112_4_gram449_run0 0 0 3 6 (156297468538858) true = box12112_4_gram449_right := by decide +kernel

private def box12112_4_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram449_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b2636130))).map Grid.toRows)
private def box12112_4_gram450_run0 : Option (Grid 12) := box12112_4_gram450_run0Rows.map Grid.ofRows
private theorem box12112_4_gram450_run0_eq : (box12112_4_gram449_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b2636130)) = box12112_4_gram450_run0 := by decide +kernel

private def box12112_4_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram450_run0.bind (run row12112Orientation.signs 25 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_4_gram450_run32 : Option (Grid 12) := box12112_4_gram450_run32Rows.map Grid.ofRows
private theorem box12112_4_gram450_run32_eq : (box12112_4_gram450_run0.bind (run row12112Orientation.signs 25 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_4_gram450_run32 := by decide +kernel

private theorem box12112_4_gram450_run : box12112_4_gram449_left.bind (run row12112Orientation.signs 57 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b2636130) = box12112_4_gram450_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b2636130 box12112_4_gram450_run0_eq (box12112_4_gram450_run32_eq)

private def box12112_4_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram450_run32 0 0 2 8 (-73251169240568) false).map Grid.toRows)
private def box12112_4_gram450_left : Option (Grid 12) := box12112_4_gram450_leftRows.map Grid.ofRows
private theorem box12112_4_gram450_left_eq : splitChild? row12112Orientation.signs box12112_4_gram450_run32 0 0 2 8 (-73251169240568) false = box12112_4_gram450_left := by decide +kernel

private def box12112_4_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram450_run32 0 0 2 8 (-73251169240568) true).map Grid.toRows)
private def box12112_4_gram450_right : Option (Grid 12) := box12112_4_gram450_rightRows.map Grid.ofRows
private theorem box12112_4_gram450_right_eq : splitChild? row12112Orientation.signs box12112_4_gram450_run32 0 0 2 8 (-73251169240568) true = box12112_4_gram450_right := by decide +kernel

private def box12112_4_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram450_left.bind (run row12112Orientation.signs 30 0x72833271723172802170723072857183708375637081813281308162806261326032213032b6b387b8738653b3626532b38732b6b873b2636582b362))).map Grid.toRows)
private def box12112_4_gram451_run0 : Option (Grid 12) := box12112_4_gram451_run0Rows.map Grid.ofRows
private theorem box12112_4_gram451_run0_eq : (box12112_4_gram450_left.bind (run row12112Orientation.signs 30 0x72833271723172802170723072857183708375637081813281308162806261326032213032b6b387b8738653b3626532b38732b6b873b2636582b362)) = box12112_4_gram451_run0 := by decide +kernel

private theorem box12112_4_gram451_run : box12112_4_gram450_left.bind (run row12112Orientation.signs 30 0x72833271723172802170723072857183708375637081813281308162806261326032213032b6b387b8738653b3626532b38732b6b873b2636582b362) = box12112_4_gram451_run0 :=
  box12112_4_gram451_run0_eq

def box12112_4_gram451 : Tree 12 := .close 30 0x72833271723172802170723072857183708375637081813281308162806261326032213032b6b387b8738653b3626532b38732b6b873b2636582b362
private theorem box12112_4_gram451_checked : box12112_4_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram450_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram451_run (by decide +kernel)

private def box12112_4_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram450_right.bind (run row12112Orientation.signs 2 0xb382b832))).map Grid.toRows)
private def box12112_4_gram452_run0 : Option (Grid 12) := box12112_4_gram452_run0Rows.map Grid.ofRows
private theorem box12112_4_gram452_run0_eq : (box12112_4_gram450_right.bind (run row12112Orientation.signs 2 0xb382b832)) = box12112_4_gram452_run0 := by decide +kernel

private theorem box12112_4_gram452_run : box12112_4_gram450_right.bind (run row12112Orientation.signs 2 0xb382b832) = box12112_4_gram452_run0 :=
  box12112_4_gram452_run0_eq

def box12112_4_gram452 : Tree 12 := .close 2 0xb382b832
private theorem box12112_4_gram452_checked : box12112_4_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram450_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram452_run (by decide +kernel)

def box12112_4_gram450 : Tree 12 := .split 57 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b2636130 2 8 (-73251169240568) box12112_4_gram451 box12112_4_gram452
private theorem box12112_4_gram450_checked : box12112_4_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram449_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram450_run box12112_4_gram450_left_eq box12112_4_gram450_right_eq box12112_4_gram451_checked box12112_4_gram452_checked

private def box12112_4_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram449_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b660838673))).map Grid.toRows)
private def box12112_4_gram453_run0 : Option (Grid 12) := box12112_4_gram453_run0Rows.map Grid.ofRows
private theorem box12112_4_gram453_run0_eq : (box12112_4_gram449_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b660838673)) = box12112_4_gram453_run0 := by decide +kernel

private theorem box12112_4_gram453_run : box12112_4_gram449_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b660838673) = box12112_4_gram453_run0 :=
  box12112_4_gram453_run0_eq

def box12112_4_gram453 : Tree 12 := .close 8 0x2183816261326130213032b660838673
private theorem box12112_4_gram453_checked : box12112_4_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram449_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram453_run (by decide +kernel)

def box12112_4_gram449 : Tree 12 := .split 3 0xb387b873b362 3 6 (156297468538858) box12112_4_gram450 box12112_4_gram453
private theorem box12112_4_gram449_checked : box12112_4_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram448_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram449_run box12112_4_gram449_left_eq box12112_4_gram449_right_eq box12112_4_gram450_checked box12112_4_gram453_checked

private def box12112_4_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram448_right.bind (run row12112Orientation.signs 32 0xb387a194b873b263b06351829362916251324391927182317231728063206120b387518671837083b87361826082b36293628162b062806261326032213032105198b387b276b8738673958265829172b3627621728021303210b387b2767083b873806270326032927182317231762121303210b38772837183b8738673b36281628231816282317621867381626132762121303210728386738231762121303210728381626132823121303210867381627632613221306120321086732130321072302130))).map Grid.toRows)
private def box12112_4_gram454_run0 : Option (Grid 12) := box12112_4_gram454_run0Rows.map Grid.ofRows
private theorem box12112_4_gram454_run0_eq : (box12112_4_gram448_right.bind (run row12112Orientation.signs 32 0xb387a194b873b263b06351829362916251324391927182317231728063206120b387518671837083b87361826082b36293628162b062806261326032213032105198b387b276b8738673958265829172b3627621728021303210b387b2767083b873806270326032927182317231762121303210b38772837183b8738673b36281628231816282317621867381626132762121303210728386738231762121303210728381626132823121303210867381627632613221306120321086732130321072302130)) = box12112_4_gram454_run0 := by decide +kernel

private def box12112_4_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram454_run0.bind (run row12112Orientation.signs 32 0xb387a194b873b263b06351829362916251324391927182317231728063206120b387518671837083b87361826082b36293628162b062806261326032213032105198b387b276b8738673958265829172b3627621728021303210b387b2767083b873806270326032927182317231762121303210b38772837183b8738673b362816282318162))).map Grid.toRows)
private def box12112_4_gram454_run32 : Option (Grid 12) := box12112_4_gram454_run32Rows.map Grid.ofRows
private theorem box12112_4_gram454_run32_eq : (box12112_4_gram454_run0.bind (run row12112Orientation.signs 32 0xb387a194b873b263b06351829362916251324391927182317231728063206120b387518671837083b87361826082b36293628162b062806261326032213032105198b387b276b8738673958265829172b3627621728021303210b387b2767083b873806270326032927182317231762121303210b38772837183b8738673b362816282318162)) = box12112_4_gram454_run32 := by decide +kernel

private def box12112_4_gram454_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram454_run32.bind (run row12112Orientation.signs 32 0xb387a194b873b263b06351829362916251324391927182317231728063206120b387518671837083b87361826082b36293628162b062806261326032213032105198b387b276))).map Grid.toRows)
private def box12112_4_gram454_run64 : Option (Grid 12) := box12112_4_gram454_run64Rows.map Grid.ofRows
private theorem box12112_4_gram454_run64_eq : (box12112_4_gram454_run32.bind (run row12112Orientation.signs 32 0xb387a194b873b263b06351829362916251324391927182317231728063206120b387518671837083b87361826082b36293628162b062806261326032213032105198b387b276)) = box12112_4_gram454_run64 := by decide +kernel

private def box12112_4_gram454_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram454_run64.bind (run row12112Orientation.signs 3 0xb387a194b873))).map Grid.toRows)
private def box12112_4_gram454_run96 : Option (Grid 12) := box12112_4_gram454_run96Rows.map Grid.ofRows
private theorem box12112_4_gram454_run96_eq : (box12112_4_gram454_run64.bind (run row12112Orientation.signs 3 0xb387a194b873)) = box12112_4_gram454_run96 := by decide +kernel

private theorem box12112_4_gram454_run : box12112_4_gram448_right.bind (run row12112Orientation.signs 99 0xb387a194b873b263b06351829362916251324391927182317231728063206120b387518671837083b87361826082b36293628162b062806261326032213032105198b387b276b8738673958265829172b3627621728021303210b387b2767083b873806270326032927182317231762121303210b38772837183b8738673b36281628231816282317621867381626132762121303210728386738231762121303210728381626132823121303210867381627632613221306120321086732130321072302130) = box12112_4_gram454_run96 :=
  run_from_eq row12112Orientation.signs 32 67 0xb387a194b873b263b06351829362916251324391927182317231728063206120b387518671837083b87361826082b36293628162b062806261326032213032105198b387b276b8738673958265829172b3627621728021303210b387b2767083b873806270326032927182317231762121303210b38772837183b8738673b36281628231816282317621867381626132762121303210728386738231762121303210728381626132823121303210867381627632613221306120321086732130321072302130 box12112_4_gram454_run0_eq (run_from_eq row12112Orientation.signs 32 35 0xb387a194b873b263b06351829362916251324391927182317231728063206120b387518671837083b87361826082b36293628162b062806261326032213032105198b387b276b8738673958265829172b3627621728021303210b387b2767083b873806270326032927182317231762121303210b38772837183b8738673b362816282318162 box12112_4_gram454_run32_eq (run_from_eq row12112Orientation.signs 32 3 0xb387a194b873b263b06351829362916251324391927182317231728063206120b387518671837083b87361826082b36293628162b062806261326032213032105198b387b276 box12112_4_gram454_run64_eq (box12112_4_gram454_run96_eq)))

private def box12112_4_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram454_run96 0 0 3 6 (132952308390055) false).map Grid.toRows)
private def box12112_4_gram454_left : Option (Grid 12) := box12112_4_gram454_leftRows.map Grid.ofRows
private theorem box12112_4_gram454_left_eq : splitChild? row12112Orientation.signs box12112_4_gram454_run96 0 0 3 6 (132952308390055) false = box12112_4_gram454_left := by decide +kernel

private def box12112_4_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram454_run96 0 0 3 6 (132952308390055) true).map Grid.toRows)
private def box12112_4_gram454_right : Option (Grid 12) := box12112_4_gram454_rightRows.map Grid.ofRows
private theorem box12112_4_gram454_right_eq : splitChild? row12112Orientation.signs box12112_4_gram454_run96 0 0 3 6 (132952308390055) true = box12112_4_gram454_right := by decide +kernel

private def box12112_4_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram454_left.bind (run row12112Orientation.signs 32 0x21b77285b1a482b3b873b263b372b362a132a3417521b480a2b8a3b7a8b572b3b873b563b263b063b372b362849143914031a721b263b362916261324391a2516521b120))).map Grid.toRows)
private def box12112_4_gram455_run0 : Option (Grid 12) := box12112_4_gram455_run0Rows.map Grid.ofRows
private theorem box12112_4_gram455_run0_eq : (box12112_4_gram454_left.bind (run row12112Orientation.signs 32 0x21b77285b1a482b3b873b263b372b362a132a3417521b480a2b8a3b7a8b572b3b873b563b263b063b372b362849143914031a721b263b362916261324391a2516521b120)) = box12112_4_gram455_run0 := by decide +kernel

private def box12112_4_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram455_run0.bind (run row12112Orientation.signs 2 0x21b77285))).map Grid.toRows)
private def box12112_4_gram455_run32 : Option (Grid 12) := box12112_4_gram455_run32Rows.map Grid.ofRows
private theorem box12112_4_gram455_run32_eq : (box12112_4_gram455_run0.bind (run row12112Orientation.signs 2 0x21b77285)) = box12112_4_gram455_run32 := by decide +kernel

private theorem box12112_4_gram455_run : box12112_4_gram454_left.bind (run row12112Orientation.signs 34 0x21b77285b1a482b3b873b263b372b362a132a3417521b480a2b8a3b7a8b572b3b873b563b263b063b372b362849143914031a721b263b362916261324391a2516521b120) = box12112_4_gram455_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x21b77285b1a482b3b873b263b372b362a132a3417521b480a2b8a3b7a8b572b3b873b563b263b063b372b362849143914031a721b263b362916261324391a2516521b120 box12112_4_gram455_run0_eq (box12112_4_gram455_run32_eq)

def box12112_4_gram455 : Tree 12 := .close 34 0x21b77285b1a482b3b873b263b372b362a132a3417521b480a2b8a3b7a8b572b3b873b563b263b063b372b362849143914031a721b263b362916261324391a2516521b120
private theorem box12112_4_gram455_checked : box12112_4_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram454_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram455_run (by decide +kernel)

private def box12112_4_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram454_right.bind (run row12112Orientation.signs 32 0xb194b483b372b172b962849143919271934184b072b0b98097807280b870b170b286b08671837083b8738673b362936291628162b06290628062613260324031))).map Grid.toRows)
private def box12112_4_gram456_run0 : Option (Grid 12) := box12112_4_gram456_run0Rows.map Grid.ofRows
private theorem box12112_4_gram456_run0_eq : (box12112_4_gram454_right.bind (run row12112Orientation.signs 32 0xb194b483b372b172b962849143919271934184b072b0b98097807280b870b170b286b08671837083b8738673b362936291628162b06290628062613260324031)) = box12112_4_gram456_run0 := by decide +kernel

private theorem box12112_4_gram456_run : box12112_4_gram454_right.bind (run row12112Orientation.signs 32 0xb194b483b372b172b962849143919271934184b072b0b98097807280b870b170b286b08671837083b8738673b362936291628162b06290628062613260324031) = box12112_4_gram456_run0 :=
  box12112_4_gram456_run0_eq

def box12112_4_gram456 : Tree 12 := .close 32 0xb194b483b372b172b962849143919271934184b072b0b98097807280b870b170b286b08671837083b8738673b362936291628162b06290628062613260324031
private theorem box12112_4_gram456_checked : box12112_4_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram454_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram456_run (by decide +kernel)

def box12112_4_gram454 : Tree 12 := .split 99 0xb387a194b873b263b06351829362916251324391927182317231728063206120b387518671837083b87361826082b36293628162b062806261326032213032105198b387b276b8738673958265829172b3627621728021303210b387b2767083b873806270326032927182317231762121303210b38772837183b8738673b36281628231816282317621867381626132762121303210728386738231762121303210728381626132823121303210867381627632613221306120321086732130321072302130 3 6 (132952308390055) box12112_4_gram455 box12112_4_gram456
private theorem box12112_4_gram454_checked : box12112_4_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram448_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram454_run box12112_4_gram454_left_eq box12112_4_gram454_right_eq box12112_4_gram455_checked box12112_4_gram456_checked

def box12112_4_gram448 : Tree 12 := .split 0 0x0 2 3 (82416647891463) box12112_4_gram449 box12112_4_gram454
theorem box12112_4_gram448_checked : box12112_4_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram432_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram448_run box12112_4_gram448_left_eq box12112_4_gram448_right_eq box12112_4_gram449_checked box12112_4_gram454_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
