module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram420_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_15_gram421_run0 : Option (Grid 12) := box12112_15_gram421_run0Rows.map Grid.ofRows
private theorem box12112_15_gram421_run0_eq : (box12112_15_gram420_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_15_gram421_run0 := by decide +kernel

private theorem box12112_15_gram421_run : box12112_15_gram420_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_15_gram421_run0 :=
  box12112_15_gram421_run0_eq

private def box12112_15_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram421_run0 0 0 2 3 (47701517836434) false).map Grid.toRows)
private def box12112_15_gram421_left : Option (Grid 12) := box12112_15_gram421_leftRows.map Grid.ofRows
private theorem box12112_15_gram421_left_eq : splitChild? row12112Orientation.signs box12112_15_gram421_run0 0 0 2 3 (47701517836434) false = box12112_15_gram421_left := by decide +kernel

private def box12112_15_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram421_run0 0 0 2 3 (47701517836434) true).map Grid.toRows)
private def box12112_15_gram421_right : Option (Grid 12) := box12112_15_gram421_rightRows.map Grid.ofRows
private theorem box12112_15_gram421_right_eq : splitChild? row12112Orientation.signs box12112_15_gram421_run0 0 0 2 3 (47701517836434) true = box12112_15_gram421_right := by decide +kernel

private def box12112_15_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram421_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_15_gram422_run0 : Option (Grid 12) := box12112_15_gram422_run0Rows.map Grid.ofRows
private theorem box12112_15_gram422_run0_eq : (box12112_15_gram421_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_15_gram422_run0 := by decide +kernel

private theorem box12112_15_gram422_run : box12112_15_gram421_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_15_gram422_run0 :=
  box12112_15_gram422_run0_eq

private def box12112_15_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram422_run0 0 0 3 6 (39420056558376) false).map Grid.toRows)
private def box12112_15_gram422_left : Option (Grid 12) := box12112_15_gram422_leftRows.map Grid.ofRows
private theorem box12112_15_gram422_left_eq : splitChild? row12112Orientation.signs box12112_15_gram422_run0 0 0 3 6 (39420056558376) false = box12112_15_gram422_left := by decide +kernel

private def box12112_15_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram422_run0 0 0 3 6 (39420056558376) true).map Grid.toRows)
private def box12112_15_gram422_right : Option (Grid 12) := box12112_15_gram422_rightRows.map Grid.ofRows
private theorem box12112_15_gram422_right_eq : splitChild? row12112Orientation.signs box12112_15_gram422_run0 0 0 3 6 (39420056558376) true = box12112_15_gram422_right := by decide +kernel

private def box12112_15_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram422_left.bind (run row12112Orientation.signs 5 0x75635162763265326132))).map Grid.toRows)
private def box12112_15_gram423_run0 : Option (Grid 12) := box12112_15_gram423_run0Rows.map Grid.ofRows
private theorem box12112_15_gram423_run0_eq : (box12112_15_gram422_left.bind (run row12112Orientation.signs 5 0x75635162763265326132)) = box12112_15_gram423_run0 := by decide +kernel

private theorem box12112_15_gram423_run : box12112_15_gram422_left.bind (run row12112Orientation.signs 5 0x75635162763265326132) = box12112_15_gram423_run0 :=
  box12112_15_gram423_run0_eq

private def box12112_15_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram423_run0 0 0 2 8 (-183611521031369) false).map Grid.toRows)
private def box12112_15_gram423_left : Option (Grid 12) := box12112_15_gram423_leftRows.map Grid.ofRows
private theorem box12112_15_gram423_left_eq : splitChild? row12112Orientation.signs box12112_15_gram423_run0 0 0 2 8 (-183611521031369) false = box12112_15_gram423_left := by decide +kernel

private def box12112_15_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram423_run0 0 0 2 8 (-183611521031369) true).map Grid.toRows)
private def box12112_15_gram423_right : Option (Grid 12) := box12112_15_gram423_rightRows.map Grid.ofRows
private theorem box12112_15_gram423_right_eq : splitChild? row12112Orientation.signs box12112_15_gram423_run0 0 0 2 8 (-183611521031369) true = box12112_15_gram423_right := by decide +kernel

private def box12112_15_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram423_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_15_gram424_run0 : Option (Grid 12) := box12112_15_gram424_run0Rows.map Grid.ofRows
private theorem box12112_15_gram424_run0_eq : (box12112_15_gram423_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_15_gram424_run0 := by decide +kernel

private theorem box12112_15_gram424_run : box12112_15_gram423_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_15_gram424_run0 :=
  box12112_15_gram424_run0_eq

def box12112_15_gram424 : Tree 12 := .close 1 0x8120
private theorem box12112_15_gram424_checked : box12112_15_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram423_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram424_run (by decide +kernel)

private def box12112_15_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram423_right.bind (run row12112Orientation.signs 3 0x7285a2855082))).map Grid.toRows)
private def box12112_15_gram425_run0 : Option (Grid 12) := box12112_15_gram425_run0Rows.map Grid.ofRows
private theorem box12112_15_gram425_run0_eq : (box12112_15_gram423_right.bind (run row12112Orientation.signs 3 0x7285a2855082)) = box12112_15_gram425_run0 := by decide +kernel

private theorem box12112_15_gram425_run : box12112_15_gram423_right.bind (run row12112Orientation.signs 3 0x7285a2855082) = box12112_15_gram425_run0 :=
  box12112_15_gram425_run0_eq

private def box12112_15_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram425_run0 0 0 2 3 (34695046664777) false).map Grid.toRows)
private def box12112_15_gram425_left : Option (Grid 12) := box12112_15_gram425_leftRows.map Grid.ofRows
private theorem box12112_15_gram425_left_eq : splitChild? row12112Orientation.signs box12112_15_gram425_run0 0 0 2 3 (34695046664777) false = box12112_15_gram425_left := by decide +kernel

private def box12112_15_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram425_run0 0 0 2 3 (34695046664777) true).map Grid.toRows)
private def box12112_15_gram425_right : Option (Grid 12) := box12112_15_gram425_rightRows.map Grid.ofRows
private theorem box12112_15_gram425_right_eq : splitChild? row12112Orientation.signs box12112_15_gram425_run0 0 0 2 3 (34695046664777) true = box12112_15_gram425_right := by decide +kernel

private def box12112_15_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram425_left.bind (run row12112Orientation.signs 11 0x7285753242107285b1657283b5635163753265322130))).map Grid.toRows)
private def box12112_15_gram426_run0 : Option (Grid 12) := box12112_15_gram426_run0Rows.map Grid.ofRows
private theorem box12112_15_gram426_run0_eq : (box12112_15_gram425_left.bind (run row12112Orientation.signs 11 0x7285753242107285b1657283b5635163753265322130)) = box12112_15_gram426_run0 := by decide +kernel

private theorem box12112_15_gram426_run : box12112_15_gram425_left.bind (run row12112Orientation.signs 11 0x7285753242107285b1657283b5635163753265322130) = box12112_15_gram426_run0 :=
  box12112_15_gram426_run0_eq

private def box12112_15_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram426_run0 0 0 3 6 (27468391284405) false).map Grid.toRows)
private def box12112_15_gram426_left : Option (Grid 12) := box12112_15_gram426_leftRows.map Grid.ofRows
private theorem box12112_15_gram426_left_eq : splitChild? row12112Orientation.signs box12112_15_gram426_run0 0 0 3 6 (27468391284405) false = box12112_15_gram426_left := by decide +kernel

private def box12112_15_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram426_run0 0 0 3 6 (27468391284405) true).map Grid.toRows)
private def box12112_15_gram426_right : Option (Grid 12) := box12112_15_gram426_rightRows.map Grid.ofRows
private theorem box12112_15_gram426_right_eq : splitChild? row12112Orientation.signs box12112_15_gram426_run0 0 0 3 6 (27468391284405) true = box12112_15_gram426_right := by decide +kernel

private def box12112_15_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram426_left.bind (run row12112Orientation.signs 18 0x54baa8b5b563b372b832b263b372b263b372b263b372b263516386535062653261326032))).map Grid.toRows)
private def box12112_15_gram427_run0 : Option (Grid 12) := box12112_15_gram427_run0Rows.map Grid.ofRows
private theorem box12112_15_gram427_run0_eq : (box12112_15_gram426_left.bind (run row12112Orientation.signs 18 0x54baa8b5b563b372b832b263b372b263b372b263b372b263516386535062653261326032)) = box12112_15_gram427_run0 := by decide +kernel

private theorem box12112_15_gram427_run : box12112_15_gram426_left.bind (run row12112Orientation.signs 18 0x54baa8b5b563b372b832b263b372b263b372b263b372b263516386535062653261326032) = box12112_15_gram427_run0 :=
  box12112_15_gram427_run0_eq

private def box12112_15_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram427_run0 0 0 2 8 (-172045596350066) false).map Grid.toRows)
private def box12112_15_gram427_left : Option (Grid 12) := box12112_15_gram427_leftRows.map Grid.ofRows
private theorem box12112_15_gram427_left_eq : splitChild? row12112Orientation.signs box12112_15_gram427_run0 0 0 2 8 (-172045596350066) false = box12112_15_gram427_left := by decide +kernel

private def box12112_15_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram427_run0 0 0 2 8 (-172045596350066) true).map Grid.toRows)
private def box12112_15_gram427_right : Option (Grid 12) := box12112_15_gram427_rightRows.map Grid.ofRows
private theorem box12112_15_gram427_right_eq : splitChild? row12112Orientation.signs box12112_15_gram427_run0 0 0 2 8 (-172045596350066) true = box12112_15_gram427_right := by decide +kernel

private def box12112_15_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram427_left.bind (run row12112Orientation.signs 28 0x51baa1b8a8b5b1a5a194b873b56351635382b372a17291726532b1327132328081309286a7b5a285728575837283b5638653538280628632))).map Grid.toRows)
private def box12112_15_gram428_run0 : Option (Grid 12) := box12112_15_gram428_run0Rows.map Grid.ofRows
private theorem box12112_15_gram428_run0_eq : (box12112_15_gram427_left.bind (run row12112Orientation.signs 28 0x51baa1b8a8b5b1a5a194b873b56351635382b372a17291726532b1327132328081309286a7b5a285728575837283b5638653538280628632)) = box12112_15_gram428_run0 := by decide +kernel

private theorem box12112_15_gram428_run : box12112_15_gram427_left.bind (run row12112Orientation.signs 28 0x51baa1b8a8b5b1a5a194b873b56351635382b372a17291726532b1327132328081309286a7b5a285728575837283b5638653538280628632) = box12112_15_gram428_run0 :=
  box12112_15_gram428_run0_eq

def box12112_15_gram428 : Tree 12 := .close 28 0x51baa1b8a8b5b1a5a194b873b56351635382b372a17291726532b1327132328081309286a7b5a285728575837283b5638653538280628632
private theorem box12112_15_gram428_checked : box12112_15_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram427_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram428_run (by decide +kernel)

private def box12112_15_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram427_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054ba42966453b43242314031431054ba43b2b372b43242514051431054ba9265b563b263b372b43242514051431054bab563b263b372405172855082))).map Grid.toRows)
private def box12112_15_gram429_run0 : Option (Grid 12) := box12112_15_gram429_run0Rows.map Grid.ofRows
private theorem box12112_15_gram429_run0_eq : (box12112_15_gram427_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054ba42966453b43242314031431054ba43b2b372b43242514051431054ba9265b563b263b372b43242514051431054bab563b263b372405172855082)) = box12112_15_gram429_run0 := by decide +kernel

private def box12112_15_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram429_run0.bind (run row12112Orientation.signs 3 0xb1a4a154b432))).map Grid.toRows)
private def box12112_15_gram429_run32 : Option (Grid 12) := box12112_15_gram429_run32Rows.map Grid.ofRows
private theorem box12112_15_gram429_run32_eq : (box12112_15_gram429_run0.bind (run row12112Orientation.signs 3 0xb1a4a154b432)) = box12112_15_gram429_run32 := by decide +kernel

private theorem box12112_15_gram429_run : box12112_15_gram427_right.bind (run row12112Orientation.signs 35 0xb1a4a154b432b132431054ba42966453b43242314031431054ba43b2b372b43242514051431054ba9265b563b263b372b43242514051431054bab563b263b372405172855082) = box12112_15_gram429_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4a154b432b132431054ba42966453b43242314031431054ba43b2b372b43242514051431054ba9265b563b263b372b43242514051431054bab563b263b372405172855082 box12112_15_gram429_run0_eq (box12112_15_gram429_run32_eq)

def box12112_15_gram429 : Tree 12 := .close 35 0xb1a4a154b432b132431054ba42966453b43242314031431054ba43b2b372b43242514051431054ba9265b563b263b372b43242514051431054bab563b263b372405172855082
private theorem box12112_15_gram429_checked : box12112_15_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram427_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram429_run (by decide +kernel)

def box12112_15_gram427 : Tree 12 := .split 18 0x54baa8b5b563b372b832b263b372b263b372b263b372b263516386535062653261326032 2 8 (-172045596350066) box12112_15_gram428 box12112_15_gram429
private theorem box12112_15_gram427_checked : box12112_15_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram426_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram427_run box12112_15_gram427_left_eq box12112_15_gram427_right_eq box12112_15_gram428_checked box12112_15_gram429_checked

private def box12112_15_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram426_right.bind (run row12112Orientation.signs 27 0xa8b5b832b263b063b372b132b263b37254bab563b263b372b263b372b263b372b263b372b263b372a052b26351635063653261326032))).map Grid.toRows)
private def box12112_15_gram430_run0 : Option (Grid 12) := box12112_15_gram430_run0Rows.map Grid.ofRows
private theorem box12112_15_gram430_run0_eq : (box12112_15_gram426_right.bind (run row12112Orientation.signs 27 0xa8b5b832b263b063b372b132b263b37254bab563b263b372b263b372b263b372b263b372b263b372a052b26351635063653261326032)) = box12112_15_gram430_run0 := by decide +kernel

private theorem box12112_15_gram430_run : box12112_15_gram426_right.bind (run row12112Orientation.signs 27 0xa8b5b832b263b063b372b132b263b37254bab563b263b372b263b372b263b372b263b372b263b372a052b26351635063653261326032) = box12112_15_gram430_run0 :=
  box12112_15_gram430_run0_eq

private def box12112_15_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram430_run0 0 0 2 8 (-172045596350066) false).map Grid.toRows)
private def box12112_15_gram430_left : Option (Grid 12) := box12112_15_gram430_leftRows.map Grid.ofRows
private theorem box12112_15_gram430_left_eq : splitChild? row12112Orientation.signs box12112_15_gram430_run0 0 0 2 8 (-172045596350066) false = box12112_15_gram430_left := by decide +kernel

private def box12112_15_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram430_run0 0 0 2 8 (-172045596350066) true).map Grid.toRows)
private def box12112_15_gram430_right : Option (Grid 12) := box12112_15_gram430_rightRows.map Grid.ofRows
private theorem box12112_15_gram430_right_eq : splitChild? row12112Orientation.signs box12112_15_gram430_run0 0 0 2 8 (-172045596350066) true = box12112_15_gram430_right := by decide +kernel

private def box12112_15_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram430_left.bind (run row12112Orientation.signs 32 0x851051bab1a5a194b563516350636082b372a1729172806265327132a721a150a2b8a0b853869286a8b5a7b5a285728575837283b5635163506386535382b08250828062b83286328132))).map Grid.toRows)
private def box12112_15_gram431_run0 : Option (Grid 12) := box12112_15_gram431_run0Rows.map Grid.ofRows
private theorem box12112_15_gram431_run0_eq : (box12112_15_gram430_left.bind (run row12112Orientation.signs 32 0x851051bab1a5a194b563516350636082b372a1729172806265327132a721a150a2b8a0b853869286a8b5a7b5a285728575837283b5635163506386535382b08250828062b83286328132)) = box12112_15_gram431_run0 := by decide +kernel

private def box12112_15_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram431_run0.bind (run row12112Orientation.signs 5 0x851051bab1a5a194b563))).map Grid.toRows)
private def box12112_15_gram431_run32 : Option (Grid 12) := box12112_15_gram431_run32Rows.map Grid.ofRows
private theorem box12112_15_gram431_run32_eq : (box12112_15_gram431_run0.bind (run row12112Orientation.signs 5 0x851051bab1a5a194b563)) = box12112_15_gram431_run32 := by decide +kernel

private theorem box12112_15_gram431_run : box12112_15_gram430_left.bind (run row12112Orientation.signs 37 0x851051bab1a5a194b563516350636082b372a1729172806265327132a721a150a2b8a0b853869286a8b5a7b5a285728575837283b5635163506386535382b08250828062b83286328132) = box12112_15_gram431_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x851051bab1a5a194b563516350636082b372a1729172806265327132a721a150a2b8a0b853869286a8b5a7b5a285728575837283b5635163506386535382b08250828062b83286328132 box12112_15_gram431_run0_eq (box12112_15_gram431_run32_eq)

def box12112_15_gram431 : Tree 12 := .close 37 0x851051bab1a5a194b563516350636082b372a1729172806265327132a721a150a2b8a0b853869286a8b5a7b5a285728575837283b5635163506386535382b08250828062b83286328132
private theorem box12112_15_gram431_checked : box12112_15_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram430_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram431_run (by decide +kernel)

private def box12112_15_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram430_right.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a3414310a3b54031a3b643b2b372a172425154bab563b263a6b2b372b43242514310a7b5a2857285b563b263b3727532405172855082))).map Grid.toRows)
private def box12112_15_gram432_run0 : Option (Grid 12) := box12112_15_gram432_run0Rows.map Grid.ofRows
private theorem box12112_15_gram432_run0_eq : (box12112_15_gram430_right.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a3414310a3b54031a3b643b2b372a172425154bab563b263a6b2b372b43242514310a7b5a2857285b563b263b3727532405172855082)) = box12112_15_gram432_run0 := by decide +kernel

private theorem box12112_15_gram432_run : box12112_15_gram430_right.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a3414310a3b54031a3b643b2b372a172425154bab563b263a6b2b372b43242514310a7b5a2857285b563b263b3727532405172855082) = box12112_15_gram432_run0 :=
  box12112_15_gram432_run0_eq

def box12112_15_gram432 : Tree 12 := .close 31 0xb1a4b432b132a132a3414310a3b54031a3b643b2b372a172425154bab563b263a6b2b372b43242514310a7b5a2857285b563b263b3727532405172855082
private theorem box12112_15_gram432_checked : box12112_15_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram430_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram432_run (by decide +kernel)

def box12112_15_gram430 : Tree 12 := .split 27 0xa8b5b832b263b063b372b132b263b37254bab563b263b372b263b372b263b372b263b372b263b372a052b26351635063653261326032 2 8 (-172045596350066) box12112_15_gram431 box12112_15_gram432
private theorem box12112_15_gram430_checked : box12112_15_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram426_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram430_run box12112_15_gram430_left_eq box12112_15_gram430_right_eq box12112_15_gram431_checked box12112_15_gram432_checked

def box12112_15_gram426 : Tree 12 := .split 11 0x7285753242107285b1657283b5635163753265322130 3 6 (27468391284405) box12112_15_gram427 box12112_15_gram430
private theorem box12112_15_gram426_checked : box12112_15_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram425_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram426_run box12112_15_gram426_left_eq box12112_15_gram426_right_eq box12112_15_gram427_checked box12112_15_gram430_checked

private def box12112_15_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram425_right.bind (run row12112Orientation.signs 32 0x21a5a165a164a6b3a2b3b263a653b372a372a632a251a721b321a3216480a3b7a387b1a57285a194b563b263b372a17275324081a251a941403172859183b263b372a1729362805275325032849143919271a251a7215120b3877285a1947283918371835063865353829362b1628152b8327532813261325132603292712130))).map Grid.toRows)
private def box12112_15_gram433_run0 : Option (Grid 12) := box12112_15_gram433_run0Rows.map Grid.ofRows
private theorem box12112_15_gram433_run0_eq : (box12112_15_gram425_right.bind (run row12112Orientation.signs 32 0x21a5a165a164a6b3a2b3b263a653b372a372a632a251a721b321a3216480a3b7a387b1a57285a194b563b263b372a17275324081a251a941403172859183b263b372a1729362805275325032849143919271a251a7215120b3877285a1947283918371835063865353829362b1628152b8327532813261325132603292712130)) = box12112_15_gram433_run0 := by decide +kernel

private def box12112_15_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram433_run0.bind (run row12112Orientation.signs 32 0x21a5a165a164a6b3a2b3b263a653b372a372a632a251a721b321a3216480a3b7a387b1a57285a194b563b263b372a17275324081a251a941403172859183b263))).map Grid.toRows)
private def box12112_15_gram433_run32 : Option (Grid 12) := box12112_15_gram433_run32Rows.map Grid.ofRows
private theorem box12112_15_gram433_run32_eq : (box12112_15_gram433_run0.bind (run row12112Orientation.signs 32 0x21a5a165a164a6b3a2b3b263a653b372a372a632a251a721b321a3216480a3b7a387b1a57285a194b563b263b372a17275324081a251a941403172859183b263)) = box12112_15_gram433_run32 := by decide +kernel

private theorem box12112_15_gram433_run : box12112_15_gram425_right.bind (run row12112Orientation.signs 64 0x21a5a165a164a6b3a2b3b263a653b372a372a632a251a721b321a3216480a3b7a387b1a57285a194b563b263b372a17275324081a251a941403172859183b263b372a1729362805275325032849143919271a251a7215120b3877285a1947283918371835063865353829362b1628152b8327532813261325132603292712130) = box12112_15_gram433_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0x21a5a165a164a6b3a2b3b263a653b372a372a632a251a721b321a3216480a3b7a387b1a57285a194b563b263b372a17275324081a251a941403172859183b263b372a1729362805275325032849143919271a251a7215120b3877285a1947283918371835063865353829362b1628152b8327532813261325132603292712130 box12112_15_gram433_run0_eq (box12112_15_gram433_run32_eq)

def box12112_15_gram433 : Tree 12 := .close 64 0x21a5a165a164a6b3a2b3b263a653b372a372a632a251a721b321a3216480a3b7a387b1a57285a194b563b263b372a17275324081a251a941403172859183b263b372a1729362805275325032849143919271a251a7215120b3877285a1947283918371835063865353829362b1628152b8327532813261325132603292712130
private theorem box12112_15_gram433_checked : box12112_15_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram425_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram433_run (by decide +kernel)

def box12112_15_gram425 : Tree 12 := .split 3 0x7285a2855082 2 3 (34695046664777) box12112_15_gram426 box12112_15_gram433
private theorem box12112_15_gram425_checked : box12112_15_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram423_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram425_run box12112_15_gram425_left_eq box12112_15_gram425_right_eq box12112_15_gram426_checked box12112_15_gram433_checked

def box12112_15_gram423 : Tree 12 := .split 5 0x75635162763265326132 2 8 (-183611521031369) box12112_15_gram424 box12112_15_gram425
private theorem box12112_15_gram423_checked : box12112_15_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram422_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram423_run box12112_15_gram423_left_eq box12112_15_gram423_right_eq box12112_15_gram424_checked box12112_15_gram425_checked

private def box12112_15_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram422_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_15_gram434_run0 : Option (Grid 12) := box12112_15_gram434_run0Rows.map Grid.ofRows
private theorem box12112_15_gram434_run0_eq : (box12112_15_gram422_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_15_gram434_run0 := by decide +kernel

private theorem box12112_15_gram434_run : box12112_15_gram422_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_15_gram434_run0 :=
  box12112_15_gram434_run0_eq

private def box12112_15_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram434_run0 0 0 2 8 (-183611521031369) false).map Grid.toRows)
private def box12112_15_gram434_left : Option (Grid 12) := box12112_15_gram434_leftRows.map Grid.ofRows
private theorem box12112_15_gram434_left_eq : splitChild? row12112Orientation.signs box12112_15_gram434_run0 0 0 2 8 (-183611521031369) false = box12112_15_gram434_left := by decide +kernel

private def box12112_15_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram434_run0 0 0 2 8 (-183611521031369) true).map Grid.toRows)
private def box12112_15_gram434_right : Option (Grid 12) := box12112_15_gram434_rightRows.map Grid.ofRows
private theorem box12112_15_gram434_right_eq : splitChild? row12112Orientation.signs box12112_15_gram434_run0 0 0 2 8 (-183611521031369) true = box12112_15_gram434_right := by decide +kernel

private def box12112_15_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram434_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_15_gram435_run0 : Option (Grid 12) := box12112_15_gram435_run0Rows.map Grid.ofRows
private theorem box12112_15_gram435_run0_eq : (box12112_15_gram434_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_15_gram435_run0 := by decide +kernel

private theorem box12112_15_gram435_run : box12112_15_gram434_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_15_gram435_run0 :=
  box12112_15_gram435_run0_eq

def box12112_15_gram435 : Tree 12 := .close 1 0x8120
private theorem box12112_15_gram435_checked : box12112_15_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram434_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram435_run (by decide +kernel)

private def box12112_15_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram434_right.bind (run row12112Orientation.signs 14 0x7285b263b3727532b173b263b3727285b26375327285753272855082))).map Grid.toRows)
private def box12112_15_gram436_run0 : Option (Grid 12) := box12112_15_gram436_run0Rows.map Grid.ofRows
private theorem box12112_15_gram436_run0_eq : (box12112_15_gram434_right.bind (run row12112Orientation.signs 14 0x7285b263b3727532b173b263b3727285b26375327285753272855082)) = box12112_15_gram436_run0 := by decide +kernel

private theorem box12112_15_gram436_run : box12112_15_gram434_right.bind (run row12112Orientation.signs 14 0x7285b263b3727532b173b263b3727285b26375327285753272855082) = box12112_15_gram436_run0 :=
  box12112_15_gram436_run0_eq

private def box12112_15_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram436_run0 0 0 2 3 (34695046664777) false).map Grid.toRows)
private def box12112_15_gram436_left : Option (Grid 12) := box12112_15_gram436_leftRows.map Grid.ofRows
private theorem box12112_15_gram436_left_eq : splitChild? row12112Orientation.signs box12112_15_gram436_run0 0 0 2 3 (34695046664777) false = box12112_15_gram436_left := by decide +kernel

private def box12112_15_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram436_run0 0 0 2 3 (34695046664777) true).map Grid.toRows)
private def box12112_15_gram436_right : Option (Grid 12) := box12112_15_gram436_rightRows.map Grid.ofRows
private theorem box12112_15_gram436_right_eq : splitChild? row12112Orientation.signs box12112_15_gram436_run0 0 0 2 3 (34695046664777) true = box12112_15_gram436_right := by decide +kernel

private def box12112_15_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram436_left.bind (run row12112Orientation.signs 17 0xb26376b2b372b263b3727285b263b3727532421072857283b263b372753251322130))).map Grid.toRows)
private def box12112_15_gram437_run0 : Option (Grid 12) := box12112_15_gram437_run0Rows.map Grid.ofRows
private theorem box12112_15_gram437_run0_eq : (box12112_15_gram436_left.bind (run row12112Orientation.signs 17 0xb26376b2b372b263b3727285b263b3727532421072857283b263b372753251322130)) = box12112_15_gram437_run0 := by decide +kernel

private theorem box12112_15_gram437_run : box12112_15_gram436_left.bind (run row12112Orientation.signs 17 0xb26376b2b372b263b3727285b263b3727532421072857283b263b372753251322130) = box12112_15_gram437_run0 :=
  box12112_15_gram437_run0_eq

private def box12112_15_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram437_run0 0 0 3 6 (51371721832347) false).map Grid.toRows)
private def box12112_15_gram437_left : Option (Grid 12) := box12112_15_gram437_leftRows.map Grid.ofRows
private theorem box12112_15_gram437_left_eq : splitChild? row12112Orientation.signs box12112_15_gram437_run0 0 0 3 6 (51371721832347) false = box12112_15_gram437_left := by decide +kernel

private def box12112_15_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram437_run0 0 0 3 6 (51371721832347) true).map Grid.toRows)
private def box12112_15_gram437_right : Option (Grid 12) := box12112_15_gram437_rightRows.map Grid.ofRows
private theorem box12112_15_gram437_right_eq : splitChild? row12112Orientation.signs box12112_15_gram437_run0 0 0 3 6 (51371721832347) true = box12112_15_gram437_right := by decide +kernel

private def box12112_15_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram437_left.bind (run row12112Orientation.signs 16 0x7563b263a28576b2b37254baa8b57285b5637563b26351635063b83265326132))).map Grid.toRows)
private def box12112_15_gram438_run0 : Option (Grid 12) := box12112_15_gram438_run0Rows.map Grid.ofRows
private theorem box12112_15_gram438_run0_eq : (box12112_15_gram437_left.bind (run row12112Orientation.signs 16 0x7563b263a28576b2b37254baa8b57285b5637563b26351635063b83265326132)) = box12112_15_gram438_run0 := by decide +kernel

private theorem box12112_15_gram438_run : box12112_15_gram437_left.bind (run row12112Orientation.signs 16 0x7563b263a28576b2b37254baa8b57285b5637563b26351635063b83265326132) = box12112_15_gram438_run0 :=
  box12112_15_gram438_run0_eq

private def box12112_15_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram438_run0 0 0 2 8 (-172045596350066) false).map Grid.toRows)
private def box12112_15_gram438_left : Option (Grid 12) := box12112_15_gram438_leftRows.map Grid.ofRows
private theorem box12112_15_gram438_left_eq : splitChild? row12112Orientation.signs box12112_15_gram438_run0 0 0 2 8 (-172045596350066) false = box12112_15_gram438_left := by decide +kernel

private def box12112_15_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram438_run0 0 0 2 8 (-172045596350066) true).map Grid.toRows)
private def box12112_15_gram438_right : Option (Grid 12) := box12112_15_gram438_rightRows.map Grid.ofRows
private theorem box12112_15_gram438_right_eq : splitChild? row12112Orientation.signs box12112_15_gram438_run0 0 0 2 8 (-172045596350066) true = box12112_15_gram438_right := by decide +kernel

private def box12112_15_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram438_left.bind (run row12112Orientation.signs 24 0x51bab1a4b563b432b132a13242514310a3b5a285b372a172405154baa3b7a8b5a7b57285a36575837283b56353825082))).map Grid.toRows)
private def box12112_15_gram439_run0 : Option (Grid 12) := box12112_15_gram439_run0Rows.map Grid.ofRows
private theorem box12112_15_gram439_run0_eq : (box12112_15_gram438_left.bind (run row12112Orientation.signs 24 0x51bab1a4b563b432b132a13242514310a3b5a285b372a172405154baa3b7a8b5a7b57285a36575837283b56353825082)) = box12112_15_gram439_run0 := by decide +kernel

private theorem box12112_15_gram439_run : box12112_15_gram438_left.bind (run row12112Orientation.signs 24 0x51bab1a4b563b432b132a13242514310a3b5a285b372a172405154baa3b7a8b5a7b57285a36575837283b56353825082) = box12112_15_gram439_run0 :=
  box12112_15_gram439_run0_eq

def box12112_15_gram439 : Tree 12 := .close 24 0x51bab1a4b563b432b132a13242514310a3b5a285b372a172405154baa3b7a8b5a7b57285a36575837283b56353825082
private theorem box12112_15_gram439_checked : box12112_15_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram438_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram439_run (by decide +kernel)

private def box12112_15_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram438_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310429643b2a17264514251405154baa7b5a3b59265b563b372b432713242514310a3b672857563b26376b2b37240517285a6b25082))).map Grid.toRows)
private def box12112_15_gram440_run0 : Option (Grid 12) := box12112_15_gram440_run0Rows.map Grid.ofRows
private theorem box12112_15_gram440_run0_eq : (box12112_15_gram438_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310429643b2a17264514251405154baa7b5a3b59265b563b372b432713242514310a3b672857563b26376b2b37240517285a6b25082)) = box12112_15_gram440_run0 := by decide +kernel

private def box12112_15_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram440_run0.bind (run row12112Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12112_15_gram440_run32 : Option (Grid 12) := box12112_15_gram440_run32Rows.map Grid.ofRows
private theorem box12112_15_gram440_run32_eq : (box12112_15_gram440_run0.bind (run row12112Orientation.signs 1 0xb1a4)) = box12112_15_gram440_run32 := by decide +kernel

private theorem box12112_15_gram440_run : box12112_15_gram438_right.bind (run row12112Orientation.signs 33 0xb1a4b432b132a132a34142314310429643b2a17264514251405154baa7b5a3b59265b563b372b432713242514310a3b672857563b26376b2b37240517285a6b25082) = box12112_15_gram440_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a4b432b132a132a34142314310429643b2a17264514251405154baa7b5a3b59265b563b372b432713242514310a3b672857563b26376b2b37240517285a6b25082 box12112_15_gram440_run0_eq (box12112_15_gram440_run32_eq)

def box12112_15_gram440 : Tree 12 := .close 33 0xb1a4b432b132a132a34142314310429643b2a17264514251405154baa7b5a3b59265b563b372b432713242514310a3b672857563b26376b2b37240517285a6b25082
private theorem box12112_15_gram440_checked : box12112_15_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram438_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram440_run (by decide +kernel)

def box12112_15_gram438 : Tree 12 := .split 16 0x7563b263a28576b2b37254baa8b57285b5637563b26351635063b83265326132 2 8 (-172045596350066) box12112_15_gram439 box12112_15_gram440
private theorem box12112_15_gram438_checked : box12112_15_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram437_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram438_run box12112_15_gram438_left_eq box12112_15_gram438_right_eq box12112_15_gram439_checked box12112_15_gram440_checked

private def box12112_15_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram437_right.bind (run row12112Orientation.signs 32 0x325151bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5a285728572b3b873b5637563b26376b2b372b362a8b57285b873b5637563b2635163b372b36265326132))).map Grid.toRows)
private def box12112_15_gram441_run0 : Option (Grid 12) := box12112_15_gram441_run0Rows.map Grid.ofRows
private theorem box12112_15_gram441_run0_eq : (box12112_15_gram437_right.bind (run row12112Orientation.signs 32 0x325151bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5a285728572b3b873b5637563b26376b2b372b362a8b57285b873b5637563b2635163b372b36265326132)) = box12112_15_gram441_run0 := by decide +kernel

private def box12112_15_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram441_run0.bind (run row12112Orientation.signs 14 0x325151bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b563))).map Grid.toRows)
private def box12112_15_gram441_run32 : Option (Grid 12) := box12112_15_gram441_run32Rows.map Grid.ofRows
private theorem box12112_15_gram441_run32_eq : (box12112_15_gram441_run0.bind (run row12112Orientation.signs 14 0x325151bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b563)) = box12112_15_gram441_run32 := by decide +kernel

private theorem box12112_15_gram441_run : box12112_15_gram437_right.bind (run row12112Orientation.signs 46 0x325151bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5a285728572b3b873b5637563b26376b2b372b362a8b57285b873b5637563b2635163b372b36265326132) = box12112_15_gram441_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x325151bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5a285728572b3b873b5637563b26376b2b372b362a8b57285b873b5637563b2635163b372b36265326132 box12112_15_gram441_run0_eq (box12112_15_gram441_run32_eq)

def box12112_15_gram441 : Tree 12 := .close 46 0x325151bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5a285728572b3b873b5637563b26376b2b372b362a8b57285b873b5637563b2635163b372b36265326132
private theorem box12112_15_gram441_checked : box12112_15_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram437_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram441_run (by decide +kernel)

def box12112_15_gram437 : Tree 12 := .split 17 0xb26376b2b372b263b3727285b263b3727532421072857283b263b372753251322130 3 6 (51371721832347) box12112_15_gram438 box12112_15_gram441
private theorem box12112_15_gram437_checked : box12112_15_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram436_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram437_run box12112_15_gram437_left_eq box12112_15_gram437_right_eq box12112_15_gram438_checked box12112_15_gram441_checked

private def box12112_15_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram436_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b372a1729362b1329271a721a2857285b263b3727532653251207285a194728391837183b2635382b3729362815275328132513292712130))).map Grid.toRows)
private def box12112_15_gram442_run0 : Option (Grid 12) := box12112_15_gram442_run0Rows.map Grid.ofRows
private theorem box12112_15_gram442_run0_eq : (box12112_15_gram436_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b372a1729362b1329271a721a2857285b263b3727532653251207285a194728391837183b2635382b3729362815275328132513292712130)) = box12112_15_gram442_run0 := by decide +kernel

private def box12112_15_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram442_run0.bind (run row12112Orientation.signs 9 0x51bab1a5b563b372a152b132a2b1b321b1a5))).map Grid.toRows)
private def box12112_15_gram442_run32 : Option (Grid 12) := box12112_15_gram442_run32Rows.map Grid.ofRows
private theorem box12112_15_gram442_run32_eq : (box12112_15_gram442_run0.bind (run row12112Orientation.signs 9 0x51bab1a5b563b372a152b132a2b1b321b1a5)) = box12112_15_gram442_run32 := by decide +kernel

private theorem box12112_15_gram442_run : box12112_15_gram436_right.bind (run row12112Orientation.signs 41 0x51bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b372a1729362b1329271a721a2857285b263b3727532653251207285a194728391837183b2635382b3729362815275328132513292712130) = box12112_15_gram442_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b372a1729362b1329271a721a2857285b263b3727532653251207285a194728391837183b2635382b3729362815275328132513292712130 box12112_15_gram442_run0_eq (box12112_15_gram442_run32_eq)

def box12112_15_gram442 : Tree 12 := .close 41 0x51bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b372a1729362b1329271a721a2857285b263b3727532653251207285a194728391837183b2635382b3729362815275328132513292712130
private theorem box12112_15_gram442_checked : box12112_15_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram436_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram442_run (by decide +kernel)

def box12112_15_gram436 : Tree 12 := .split 14 0x7285b263b3727532b173b263b3727285b26375327285753272855082 2 3 (34695046664777) box12112_15_gram437 box12112_15_gram442
private theorem box12112_15_gram436_checked : box12112_15_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram434_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram436_run box12112_15_gram436_left_eq box12112_15_gram436_right_eq box12112_15_gram437_checked box12112_15_gram442_checked

def box12112_15_gram434 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-183611521031369) box12112_15_gram435 box12112_15_gram436
private theorem box12112_15_gram434_checked : box12112_15_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram422_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram434_run box12112_15_gram434_left_eq box12112_15_gram434_right_eq box12112_15_gram435_checked box12112_15_gram436_checked

def box12112_15_gram422 : Tree 12 := .split 2 0x72832130 3 6 (39420056558376) box12112_15_gram423 box12112_15_gram434
private theorem box12112_15_gram422_checked : box12112_15_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram421_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram422_run box12112_15_gram422_left_eq box12112_15_gram422_right_eq box12112_15_gram423_checked box12112_15_gram434_checked

private def box12112_15_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram421_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_15_gram443_run0 : Option (Grid 12) := box12112_15_gram443_run0Rows.map Grid.ofRows
private theorem box12112_15_gram443_run0_eq : (box12112_15_gram421_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_15_gram443_run0 := by decide +kernel

private theorem box12112_15_gram443_run : box12112_15_gram421_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_15_gram443_run0 :=
  box12112_15_gram443_run0_eq

def box12112_15_gram443 : Tree 12 := .close 1 0x8032
private theorem box12112_15_gram443_checked : box12112_15_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram443_run (by decide +kernel)

def box12112_15_gram421 : Tree 12 := .split 1 0x8652 2 3 (47701517836434) box12112_15_gram422 box12112_15_gram443
theorem box12112_15_gram421_checked : box12112_15_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram420_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram421_run box12112_15_gram421_left_eq box12112_15_gram421_right_eq box12112_15_gram422_checked box12112_15_gram443_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
