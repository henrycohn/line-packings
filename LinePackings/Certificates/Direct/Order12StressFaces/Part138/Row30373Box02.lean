module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30373 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30373_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30373Pattern row30373Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30373_2_start : Option (Grid 12) := box30373_2_startRows.map Grid.ofRows
private theorem box30373_2_start_eq : (some (angleStart row30373Pattern row30373Cuts (204526754952379, 204896190859312))) = box30373_2_start := by decide +kernel

private def box30373_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_start.bind (run row30373Orientation.signs 3 0x95739273a072))).map Grid.toRows)
private def box30373_2_gram0_run0 : Option (Grid 12) := box30373_2_gram0_run0Rows.map Grid.ofRows
private theorem box30373_2_gram0_run0_eq : (box30373_2_start.bind (run row30373Orientation.signs 3 0x95739273a072)) = box30373_2_gram0_run0 := by decide +kernel

private theorem box30373_2_gram0_run : box30373_2_start.bind (run row30373Orientation.signs 3 0x95739273a072) = box30373_2_gram0_run0 :=
  box30373_2_gram0_run0_eq

private def box30373_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram0_run0 0 0 0 5 (104845912805828) false).map Grid.toRows)
private def box30373_2_gram0_left : Option (Grid 12) := box30373_2_gram0_leftRows.map Grid.ofRows
private theorem box30373_2_gram0_left_eq : splitChild? row30373Orientation.signs box30373_2_gram0_run0 0 0 0 5 (104845912805828) false = box30373_2_gram0_left := by decide +kernel

private def box30373_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram0_run0 0 0 0 5 (104845912805828) true).map Grid.toRows)
private def box30373_2_gram0_right : Option (Grid 12) := box30373_2_gram0_rightRows.map Grid.ofRows
private theorem box30373_2_gram0_right_eq : splitChild? row30373Orientation.signs box30373_2_gram0_run0 0 0 0 5 (104845912805828) true = box30373_2_gram0_right := by decide +kernel

private theorem box30373_2_gram1_run : box30373_2_gram0_left.bind (run row30373Orientation.signs 0 0x0) = box30373_2_gram0_left :=
  run_from_zero row30373Orientation.signs 0 box30373_2_gram0_left

private def box30373_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram0_left 0 0 0 9 (116711954347780) false).map Grid.toRows)
private def box30373_2_gram1_left : Option (Grid 12) := box30373_2_gram1_leftRows.map Grid.ofRows
private theorem box30373_2_gram1_left_eq : splitChild? row30373Orientation.signs box30373_2_gram0_left 0 0 0 9 (116711954347780) false = box30373_2_gram1_left := by decide +kernel

private def box30373_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram0_left 0 0 0 9 (116711954347780) true).map Grid.toRows)
private def box30373_2_gram1_right : Option (Grid 12) := box30373_2_gram1_rightRows.map Grid.ofRows
private theorem box30373_2_gram1_right_eq : splitChild? row30373Orientation.signs box30373_2_gram0_left 0 0 0 9 (116711954347780) true = box30373_2_gram1_right := by decide +kernel

private def box30373_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram1_left.bind (run row30373Orientation.signs 2 0x32707093))).map Grid.toRows)
private def box30373_2_gram2_run0 : Option (Grid 12) := box30373_2_gram2_run0Rows.map Grid.ofRows
private theorem box30373_2_gram2_run0_eq : (box30373_2_gram1_left.bind (run row30373Orientation.signs 2 0x32707093)) = box30373_2_gram2_run0 := by decide +kernel

private theorem box30373_2_gram2_run : box30373_2_gram1_left.bind (run row30373Orientation.signs 2 0x32707093) = box30373_2_gram2_run0 :=
  box30373_2_gram2_run0_eq

private def box30373_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram2_run0 0 0 0 5 (60299721364857) false).map Grid.toRows)
private def box30373_2_gram2_left : Option (Grid 12) := box30373_2_gram2_leftRows.map Grid.ofRows
private theorem box30373_2_gram2_left_eq : splitChild? row30373Orientation.signs box30373_2_gram2_run0 0 0 0 5 (60299721364857) false = box30373_2_gram2_left := by decide +kernel

private def box30373_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram2_run0 0 0 0 5 (60299721364857) true).map Grid.toRows)
private def box30373_2_gram2_right : Option (Grid 12) := box30373_2_gram2_rightRows.map Grid.ofRows
private theorem box30373_2_gram2_right_eq : splitChild? row30373Orientation.signs box30373_2_gram2_run0 0 0 0 5 (60299721364857) true = box30373_2_gram2_right := by decide +kernel

private def box30373_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram2_left.bind (run row30373Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box30373_2_gram3_run0 : Option (Grid 12) := box30373_2_gram3_run0Rows.map Grid.ofRows
private theorem box30373_2_gram3_run0_eq : (box30373_2_gram2_left.bind (run row30373Orientation.signs 2 0x20512150)) = box30373_2_gram3_run0 := by decide +kernel

private theorem box30373_2_gram3_run : box30373_2_gram2_left.bind (run row30373Orientation.signs 2 0x20512150) = box30373_2_gram3_run0 :=
  box30373_2_gram3_run0_eq

def box30373_2_gram3 : Tree 12 := .close 2 0x20512150
private theorem box30373_2_gram3_checked : box30373_2_gram3.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box30373_2_gram3_run (by decide +kernel)

private def box30373_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram2_right.bind (run row30373Orientation.signs 13 0x607292b7b2977285825392303210318031208210807370532150))).map Grid.toRows)
private def box30373_2_gram4_run0 : Option (Grid 12) := box30373_2_gram4_run0Rows.map Grid.ofRows
private theorem box30373_2_gram4_run0_eq : (box30373_2_gram2_right.bind (run row30373Orientation.signs 13 0x607292b7b2977285825392303210318031208210807370532150)) = box30373_2_gram4_run0 := by decide +kernel

private theorem box30373_2_gram4_run : box30373_2_gram2_right.bind (run row30373Orientation.signs 13 0x607292b7b2977285825392303210318031208210807370532150) = box30373_2_gram4_run0 :=
  box30373_2_gram4_run0_eq

private def box30373_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram4_run0 0 0 0 9 (82286903730252) false).map Grid.toRows)
private def box30373_2_gram4_left : Option (Grid 12) := box30373_2_gram4_leftRows.map Grid.ofRows
private theorem box30373_2_gram4_left_eq : splitChild? row30373Orientation.signs box30373_2_gram4_run0 0 0 0 9 (82286903730252) false = box30373_2_gram4_left := by decide +kernel

private def box30373_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram4_run0 0 0 0 9 (82286903730252) true).map Grid.toRows)
private def box30373_2_gram4_right : Option (Grid 12) := box30373_2_gram4_rightRows.map Grid.ofRows
private theorem box30373_2_gram4_right_eq : splitChild? row30373Orientation.signs box30373_2_gram4_run0 0 0 0 9 (82286903730252) true = box30373_2_gram4_right := by decide +kernel

private def box30373_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram4_left.bind (run row30373Orientation.signs 10 0x9230321092b79783985331909830953095209120))).map Grid.toRows)
private def box30373_2_gram5_run0 : Option (Grid 12) := box30373_2_gram5_run0Rows.map Grid.ofRows
private theorem box30373_2_gram5_run0_eq : (box30373_2_gram4_left.bind (run row30373Orientation.signs 10 0x9230321092b79783985331909830953095209120)) = box30373_2_gram5_run0 := by decide +kernel

private theorem box30373_2_gram5_run : box30373_2_gram4_left.bind (run row30373Orientation.signs 10 0x9230321092b79783985331909830953095209120) = box30373_2_gram5_run0 :=
  box30373_2_gram5_run0_eq

def box30373_2_gram5 : Tree 12 := .close 10 0x9230321092b79783985331909830953095209120
private theorem box30373_2_gram5_checked : box30373_2_gram5.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box30373_2_gram5_run (by decide +kernel)

private def box30373_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram4_right.bind (run row30373Orientation.signs 32 0xa372a3203210a2b6b2a6a294a972ba62a081ba8031509230321031a8a2b6a194a972a372a072ba62b062a081ba80a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a194a08465b2ba72a972b062b5808450a2b660b565b2b06240818490ba80b58092b7b297b097a084978380739853a0726072b0629532703242514051849054909230912092b7b297728598538453825343929532425140515490439032509230321095834091319098309120))).map Grid.toRows)
private def box30373_2_gram6_run0 : Option (Grid 12) := box30373_2_gram6_run0Rows.map Grid.ofRows
private theorem box30373_2_gram6_run0_eq : (box30373_2_gram4_right.bind (run row30373Orientation.signs 32 0xa372a3203210a2b6b2a6a294a972ba62a081ba8031509230321031a8a2b6a194a972a372a072ba62b062a081ba80a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a194a08465b2ba72a972b062b5808450a2b660b565b2b06240818490ba80b58092b7b297b097a084978380739853a0726072b0629532703242514051849054909230912092b7b297728598538453825343929532425140515490439032509230321095834091319098309120)) = box30373_2_gram6_run0 := by decide +kernel

private def box30373_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram6_run0.bind (run row30373Orientation.signs 32 0xa372a3203210a2b6b2a6a294a972ba62a081ba8031509230321031a8a2b6a194a972a372a072ba62b062a081ba80a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a194a08465b2ba72a972b062b5808450a2b660b565b2b06240818490ba80b58092b7b297b097a08497838073))).map Grid.toRows)
private def box30373_2_gram6_run32 : Option (Grid 12) := box30373_2_gram6_run32Rows.map Grid.ofRows
private theorem box30373_2_gram6_run32_eq : (box30373_2_gram6_run0.bind (run row30373Orientation.signs 32 0xa372a3203210a2b6b2a6a294a972ba62a081ba8031509230321031a8a2b6a194a972a372a072ba62b062a081ba80a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a194a08465b2ba72a972b062b5808450a2b660b565b2b06240818490ba80b58092b7b297b097a08497838073)) = box30373_2_gram6_run32 := by decide +kernel

private def box30373_2_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram6_run32.bind (run row30373Orientation.signs 25 0xa372a3203210a2b6b2a6a294a972ba62a081ba8031509230321031a8a2b6a194a972a372a072ba62b062a081ba80a2b660b5))).map Grid.toRows)
private def box30373_2_gram6_run64 : Option (Grid 12) := box30373_2_gram6_run64Rows.map Grid.ofRows
private theorem box30373_2_gram6_run64_eq : (box30373_2_gram6_run32.bind (run row30373Orientation.signs 25 0xa372a3203210a2b6b2a6a294a972ba62a081ba8031509230321031a8a2b6a194a972a372a072ba62b062a081ba80a2b660b5)) = box30373_2_gram6_run64 := by decide +kernel

private theorem box30373_2_gram6_run : box30373_2_gram4_right.bind (run row30373Orientation.signs 89 0xa372a3203210a2b6b2a6a294a972ba62a081ba8031509230321031a8a2b6a194a972a372a072ba62b062a081ba80a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a194a08465b2ba72a972b062b5808450a2b660b565b2b06240818490ba80b58092b7b297b097a084978380739853a0726072b0629532703242514051849054909230912092b7b297728598538453825343929532425140515490439032509230321095834091319098309120) = box30373_2_gram6_run64 :=
  run_from_eq row30373Orientation.signs 32 57 0xa372a3203210a2b6b2a6a294a972ba62a081ba8031509230321031a8a2b6a194a972a372a072ba62b062a081ba80a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a194a08465b2ba72a972b062b5808450a2b660b565b2b06240818490ba80b58092b7b297b097a084978380739853a0726072b0629532703242514051849054909230912092b7b297728598538453825343929532425140515490439032509230321095834091319098309120 box30373_2_gram6_run0_eq (run_from_eq row30373Orientation.signs 32 25 0xa372a3203210a2b6b2a6a294a972ba62a081ba8031509230321031a8a2b6a194a972a372a072ba62b062a081ba80a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a194a08465b2ba72a972b062b5808450a2b660b565b2b06240818490ba80b58092b7b297b097a08497838073 box30373_2_gram6_run32_eq (box30373_2_gram6_run64_eq))

def box30373_2_gram6 : Tree 12 := .close 89 0xa372a3203210a2b6b2a6a294a972ba62a081ba8031509230321031a8a2b6a194a972a372a072ba62b062a081ba80a2b660b5a19465b2a972a072b062a081ba80b580a2b660b5a194a08465b2ba72a972b062b5808450a2b660b565b2b06240818490ba80b58092b7b297b097a084978380739853a0726072b0629532703242514051849054909230912092b7b297728598538453825343929532425140515490439032509230321095834091319098309120
private theorem box30373_2_gram6_checked : box30373_2_gram6.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box30373_2_gram6_run (by decide +kernel)

def box30373_2_gram4 : Tree 12 := .split 13 0x607292b7b2977285825392303210318031208210807370532150 0 9 (82286903730252) box30373_2_gram5 box30373_2_gram6
private theorem box30373_2_gram4_checked : box30373_2_gram4.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box30373_2_gram4_run box30373_2_gram4_left_eq box30373_2_gram4_right_eq box30373_2_gram5_checked box30373_2_gram6_checked

def box30373_2_gram2 : Tree 12 := .split 2 0x32707093 0 5 (60299721364857) box30373_2_gram3 box30373_2_gram4
private theorem box30373_2_gram2_checked : box30373_2_gram2.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box30373_2_gram2_run box30373_2_gram2_left_eq box30373_2_gram2_right_eq box30373_2_gram3_checked box30373_2_gram4_checked

private theorem box30373_2_gram7_run : box30373_2_gram1_right.bind (run row30373Orientation.signs 0 0x0) = box30373_2_gram1_right :=
  run_from_zero row30373Orientation.signs 0 box30373_2_gram1_right

private def box30373_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram1_right 0 0 0 5 (60299721364857) false).map Grid.toRows)
private def box30373_2_gram7_left : Option (Grid 12) := box30373_2_gram7_leftRows.map Grid.ofRows
private theorem box30373_2_gram7_left_eq : splitChild? row30373Orientation.signs box30373_2_gram1_right 0 0 0 5 (60299721364857) false = box30373_2_gram7_left := by decide +kernel

private def box30373_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram1_right 0 0 0 5 (60299721364857) true).map Grid.toRows)
private def box30373_2_gram7_right : Option (Grid 12) := box30373_2_gram7_rightRows.map Grid.ofRows
private theorem box30373_2_gram7_right_eq : splitChild? row30373Orientation.signs box30373_2_gram1_right 0 0 0 5 (60299721364857) true = box30373_2_gram7_right := by decide +kernel

private def box30373_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram7_left.bind (run row30373Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box30373_2_gram8_run0 : Option (Grid 12) := box30373_2_gram8_run0Rows.map Grid.ofRows
private theorem box30373_2_gram8_run0_eq : (box30373_2_gram7_left.bind (run row30373Orientation.signs 2 0x20512150)) = box30373_2_gram8_run0 := by decide +kernel

private theorem box30373_2_gram8_run : box30373_2_gram7_left.bind (run row30373Orientation.signs 2 0x20512150) = box30373_2_gram8_run0 :=
  box30373_2_gram8_run0_eq

def box30373_2_gram8 : Tree 12 := .close 2 0x20512150
private theorem box30373_2_gram8_checked : box30373_2_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box30373_2_gram8_run (by decide +kernel)

private def box30373_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram7_right.bind (run row30373Orientation.signs 15 0x917292b7b297728582539230321031877180807370533120821070852150))).map Grid.toRows)
private def box30373_2_gram9_run0 : Option (Grid 12) := box30373_2_gram9_run0Rows.map Grid.ofRows
private theorem box30373_2_gram9_run0_eq : (box30373_2_gram7_right.bind (run row30373Orientation.signs 15 0x917292b7b297728582539230321031877180807370533120821070852150)) = box30373_2_gram9_run0 := by decide +kernel

private theorem box30373_2_gram9_run : box30373_2_gram7_right.bind (run row30373Orientation.signs 15 0x917292b7b297728582539230321031877180807370533120821070852150) = box30373_2_gram9_run0 :=
  box30373_2_gram9_run0_eq

private def box30373_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram9_run0 0 0 0 9 (160804072603546) false).map Grid.toRows)
private def box30373_2_gram9_left : Option (Grid 12) := box30373_2_gram9_leftRows.map Grid.ofRows
private theorem box30373_2_gram9_left_eq : splitChild? row30373Orientation.signs box30373_2_gram9_run0 0 0 0 9 (160804072603546) false = box30373_2_gram9_left := by decide +kernel

private def box30373_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram9_run0 0 0 0 9 (160804072603546) true).map Grid.toRows)
private def box30373_2_gram9_right : Option (Grid 12) := box30373_2_gram9_rightRows.map Grid.ofRows
private theorem box30373_2_gram9_right_eq : splitChild? row30373Orientation.signs box30373_2_gram9_run0 0 0 0 9 (160804072603546) true = box30373_2_gram9_right := by decide +kernel

private def box30373_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram9_left.bind (run row30373Orientation.signs 3 0xb197b0939180))).map Grid.toRows)
private def box30373_2_gram10_run0 : Option (Grid 12) := box30373_2_gram10_run0Rows.map Grid.ofRows
private theorem box30373_2_gram10_run0_eq : (box30373_2_gram9_left.bind (run row30373Orientation.signs 3 0xb197b0939180)) = box30373_2_gram10_run0 := by decide +kernel

private theorem box30373_2_gram10_run : box30373_2_gram9_left.bind (run row30373Orientation.signs 3 0xb197b0939180) = box30373_2_gram10_run0 :=
  box30373_2_gram10_run0_eq

private def box30373_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram10_run0 0 0 0 5 (82572817085342) false).map Grid.toRows)
private def box30373_2_gram10_left : Option (Grid 12) := box30373_2_gram10_leftRows.map Grid.ofRows
private theorem box30373_2_gram10_left_eq : splitChild? row30373Orientation.signs box30373_2_gram10_run0 0 0 0 5 (82572817085342) false = box30373_2_gram10_left := by decide +kernel

private def box30373_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram10_run0 0 0 0 5 (82572817085342) true).map Grid.toRows)
private def box30373_2_gram10_right : Option (Grid 12) := box30373_2_gram10_rightRows.map Grid.ofRows
private theorem box30373_2_gram10_right_eq : splitChild? row30373Orientation.signs box30373_2_gram10_run0 0 0 0 5 (82572817085342) true = box30373_2_gram10_right := by decide +kernel

private def box30373_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram10_left.bind (run row30373Orientation.signs 5 0x72307285825370533250))).map Grid.toRows)
private def box30373_2_gram11_run0 : Option (Grid 12) := box30373_2_gram11_run0Rows.map Grid.ofRows
private theorem box30373_2_gram11_run0_eq : (box30373_2_gram10_left.bind (run row30373Orientation.signs 5 0x72307285825370533250)) = box30373_2_gram11_run0 := by decide +kernel

private theorem box30373_2_gram11_run : box30373_2_gram10_left.bind (run row30373Orientation.signs 5 0x72307285825370533250) = box30373_2_gram11_run0 :=
  box30373_2_gram11_run0_eq

def box30373_2_gram11 : Tree 12 := .close 5 0x72307285825370533250
private theorem box30373_2_gram11_checked : box30373_2_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box30373_2_gram11_run (by decide +kernel)

private def box30373_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram10_right.bind (run row30373Orientation.signs 32 0x91a4a9839853a372a1727180815095103210a2b672858073825395327032ba81913071302130321092b7b297b1977285a194a9839783985382537153a372b172b18071808150315031209810951092103210b297b097a2767285807382537053769231529250325091503150215095309510))).map Grid.toRows)
private def box30373_2_gram12_run0 : Option (Grid 12) := box30373_2_gram12_run0Rows.map Grid.ofRows
private theorem box30373_2_gram12_run0_eq : (box30373_2_gram10_right.bind (run row30373Orientation.signs 32 0x91a4a9839853a372a1727180815095103210a2b672858073825395327032ba81913071302130321092b7b297b1977285a194a9839783985382537153a372b172b18071808150315031209810951092103210b297b097a2767285807382537053769231529250325091503150215095309510)) = box30373_2_gram12_run0 := by decide +kernel

private def box30373_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram12_run0.bind (run row30373Orientation.signs 25 0x91a4a9839853a372a1727180815095103210a2b672858073825395327032ba81913071302130321092b7b297b1977285a194))).map Grid.toRows)
private def box30373_2_gram12_run32 : Option (Grid 12) := box30373_2_gram12_run32Rows.map Grid.ofRows
private theorem box30373_2_gram12_run32_eq : (box30373_2_gram12_run0.bind (run row30373Orientation.signs 25 0x91a4a9839853a372a1727180815095103210a2b672858073825395327032ba81913071302130321092b7b297b1977285a194)) = box30373_2_gram12_run32 := by decide +kernel

private theorem box30373_2_gram12_run : box30373_2_gram10_right.bind (run row30373Orientation.signs 57 0x91a4a9839853a372a1727180815095103210a2b672858073825395327032ba81913071302130321092b7b297b1977285a194a9839783985382537153a372b172b18071808150315031209810951092103210b297b097a2767285807382537053769231529250325091503150215095309510) = box30373_2_gram12_run32 :=
  run_from_eq row30373Orientation.signs 32 25 0x91a4a9839853a372a1727180815095103210a2b672858073825395327032ba81913071302130321092b7b297b1977285a194a9839783985382537153a372b172b18071808150315031209810951092103210b297b097a2767285807382537053769231529250325091503150215095309510 box30373_2_gram12_run0_eq (box30373_2_gram12_run32_eq)

def box30373_2_gram12 : Tree 12 := .close 57 0x91a4a9839853a372a1727180815095103210a2b672858073825395327032ba81913071302130321092b7b297b1977285a194a9839783985382537153a372b172b18071808150315031209810951092103210b297b097a2767285807382537053769231529250325091503150215095309510
private theorem box30373_2_gram12_checked : box30373_2_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box30373_2_gram12_run (by decide +kernel)

def box30373_2_gram10 : Tree 12 := .split 3 0xb197b0939180 0 5 (82572817085342) box30373_2_gram11 box30373_2_gram12
private theorem box30373_2_gram10_checked : box30373_2_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box30373_2_gram10_run box30373_2_gram10_left_eq box30373_2_gram10_right_eq box30373_2_gram11_checked box30373_2_gram12_checked

private def box30373_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram9_right.bind (run row30373Orientation.signs 13 0x9530951050939053905191809530913095109853905395309510))).map Grid.toRows)
private def box30373_2_gram13_run0 : Option (Grid 12) := box30373_2_gram13_run0Rows.map Grid.ofRows
private theorem box30373_2_gram13_run0_eq : (box30373_2_gram9_right.bind (run row30373Orientation.signs 13 0x9530951050939053905191809530913095109853905395309510)) = box30373_2_gram13_run0 := by decide +kernel

private theorem box30373_2_gram13_run : box30373_2_gram9_right.bind (run row30373Orientation.signs 13 0x9530951050939053905191809530913095109853905395309510) = box30373_2_gram13_run0 :=
  box30373_2_gram13_run0_eq

def box30373_2_gram13 : Tree 12 := .close 13 0x9530951050939053905191809530913095109853905395309510
private theorem box30373_2_gram13_checked : box30373_2_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box30373_2_gram13_run (by decide +kernel)

def box30373_2_gram9 : Tree 12 := .split 15 0x917292b7b297728582539230321031877180807370533120821070852150 0 9 (160804072603546) box30373_2_gram10 box30373_2_gram13
private theorem box30373_2_gram9_checked : box30373_2_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box30373_2_gram9_run box30373_2_gram9_left_eq box30373_2_gram9_right_eq box30373_2_gram10_checked box30373_2_gram13_checked

def box30373_2_gram7 : Tree 12 := .split 0 0x0 0 5 (60299721364857) box30373_2_gram8 box30373_2_gram9
private theorem box30373_2_gram7_checked : box30373_2_gram7.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30373_2_gram7_run box30373_2_gram7_left_eq box30373_2_gram7_right_eq box30373_2_gram8_checked box30373_2_gram9_checked

def box30373_2_gram1 : Tree 12 := .split 0 0x0 0 9 (116711954347780) box30373_2_gram2 box30373_2_gram7
private theorem box30373_2_gram1_checked : box30373_2_gram1.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30373_2_gram1_run box30373_2_gram1_left_eq box30373_2_gram1_right_eq box30373_2_gram2_checked box30373_2_gram7_checked

private def box30373_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram0_right.bind (run row30373Orientation.signs 4 0x9230327090537053))).map Grid.toRows)
private def box30373_2_gram14_run0 : Option (Grid 12) := box30373_2_gram14_run0Rows.map Grid.ofRows
private theorem box30373_2_gram14_run0_eq : (box30373_2_gram0_right.bind (run row30373Orientation.signs 4 0x9230327090537053)) = box30373_2_gram14_run0 := by decide +kernel

private theorem box30373_2_gram14_run : box30373_2_gram0_right.bind (run row30373Orientation.signs 4 0x9230327090537053) = box30373_2_gram14_run0 :=
  box30373_2_gram14_run0_eq

private def box30373_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram14_run0 0 0 0 9 (142975557931080) false).map Grid.toRows)
private def box30373_2_gram14_left : Option (Grid 12) := box30373_2_gram14_leftRows.map Grid.ofRows
private theorem box30373_2_gram14_left_eq : splitChild? row30373Orientation.signs box30373_2_gram14_run0 0 0 0 9 (142975557931080) false = box30373_2_gram14_left := by decide +kernel

private def box30373_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram14_run0 0 0 0 9 (142975557931080) true).map Grid.toRows)
private def box30373_2_gram14_right : Option (Grid 12) := box30373_2_gram14_rightRows.map Grid.ofRows
private theorem box30373_2_gram14_right_eq : splitChild? row30373Orientation.signs box30373_2_gram14_run0 0 0 0 9 (142975557931080) true = box30373_2_gram14_right := by decide +kernel

private def box30373_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram14_left.bind (run row30373Orientation.signs 13 0x98539152b0529870927032702150953092b7b297709350939230))).map Grid.toRows)
private def box30373_2_gram15_run0 : Option (Grid 12) := box30373_2_gram15_run0Rows.map Grid.ofRows
private theorem box30373_2_gram15_run0_eq : (box30373_2_gram14_left.bind (run row30373Orientation.signs 13 0x98539152b0529870927032702150953092b7b297709350939230)) = box30373_2_gram15_run0 := by decide +kernel

private theorem box30373_2_gram15_run : box30373_2_gram14_left.bind (run row30373Orientation.signs 13 0x98539152b0529870927032702150953092b7b297709350939230) = box30373_2_gram15_run0 :=
  box30373_2_gram15_run0_eq

private def box30373_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram15_run0 0 0 0 9 (112233712602030) false).map Grid.toRows)
private def box30373_2_gram15_left : Option (Grid 12) := box30373_2_gram15_leftRows.map Grid.ofRows
private theorem box30373_2_gram15_left_eq : splitChild? row30373Orientation.signs box30373_2_gram15_run0 0 0 0 9 (112233712602030) false = box30373_2_gram15_left := by decide +kernel

private def box30373_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram15_run0 0 0 0 9 (112233712602030) true).map Grid.toRows)
private def box30373_2_gram15_right : Option (Grid 12) := box30373_2_gram15_rightRows.map Grid.ofRows
private theorem box30373_2_gram15_right_eq : splitChild? row30373Orientation.signs box30373_2_gram15_run0 0 0 0 9 (112233712602030) true = box30373_2_gram15_right := by decide +kernel

private def box30373_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram15_left.bind (run row30373Orientation.signs 8 0x952092b7b29772959753905395309520))).map Grid.toRows)
private def box30373_2_gram16_run0 : Option (Grid 12) := box30373_2_gram16_run0Rows.map Grid.ofRows
private theorem box30373_2_gram16_run0_eq : (box30373_2_gram15_left.bind (run row30373Orientation.signs 8 0x952092b7b29772959753905395309520)) = box30373_2_gram16_run0 := by decide +kernel

private theorem box30373_2_gram16_run : box30373_2_gram15_left.bind (run row30373Orientation.signs 8 0x952092b7b29772959753905395309520) = box30373_2_gram16_run0 :=
  box30373_2_gram16_run0_eq

def box30373_2_gram16 : Tree 12 := .close 8 0x952092b7b29772959753905395309520
private theorem box30373_2_gram16_checked : box30373_2_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box30373_2_gram16_run (by decide +kernel)

private def box30373_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram15_right.bind (run row30373Orientation.signs 32 0x91a491a2a972a941a1809120921021a892b7a2b6a1949783a972a072ba80a2b6b072a072a081ba80a2b67285a1948253a972b072a072a081ba803270a2b67285a1948253b072ba803270912092b7b29772858253b072a0818210b297b097a194809391509210))).map Grid.toRows)
private def box30373_2_gram17_run0 : Option (Grid 12) := box30373_2_gram17_run0Rows.map Grid.ofRows
private theorem box30373_2_gram17_run0_eq : (box30373_2_gram15_right.bind (run row30373Orientation.signs 32 0x91a491a2a972a941a1809120921021a892b7a2b6a1949783a972a072ba80a2b6b072a072a081ba80a2b67285a1948253a972b072a072a081ba803270a2b67285a1948253b072ba803270912092b7b29772858253b072a0818210b297b097a194809391509210)) = box30373_2_gram17_run0 := by decide +kernel

private def box30373_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram17_run0.bind (run row30373Orientation.signs 19 0x91a491a2a972a941a1809120921021a892b7a2b6a1949783a972a072ba80a2b6b072a072a081))).map Grid.toRows)
private def box30373_2_gram17_run32 : Option (Grid 12) := box30373_2_gram17_run32Rows.map Grid.ofRows
private theorem box30373_2_gram17_run32_eq : (box30373_2_gram17_run0.bind (run row30373Orientation.signs 19 0x91a491a2a972a941a1809120921021a892b7a2b6a1949783a972a072ba80a2b6b072a072a081)) = box30373_2_gram17_run32 := by decide +kernel

private theorem box30373_2_gram17_run : box30373_2_gram15_right.bind (run row30373Orientation.signs 51 0x91a491a2a972a941a1809120921021a892b7a2b6a1949783a972a072ba80a2b6b072a072a081ba80a2b67285a1948253a972b072a072a081ba803270a2b67285a1948253b072ba803270912092b7b29772858253b072a0818210b297b097a194809391509210) = box30373_2_gram17_run32 :=
  run_from_eq row30373Orientation.signs 32 19 0x91a491a2a972a941a1809120921021a892b7a2b6a1949783a972a072ba80a2b6b072a072a081ba80a2b67285a1948253a972b072a072a081ba803270a2b67285a1948253b072ba803270912092b7b29772858253b072a0818210b297b097a194809391509210 box30373_2_gram17_run0_eq (box30373_2_gram17_run32_eq)

def box30373_2_gram17 : Tree 12 := .close 51 0x91a491a2a972a941a1809120921021a892b7a2b6a1949783a972a072ba80a2b6b072a072a081ba80a2b67285a1948253a972b072a072a081ba803270a2b67285a1948253b072ba803270912092b7b29772858253b072a0818210b297b097a194809391509210
private theorem box30373_2_gram17_checked : box30373_2_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box30373_2_gram17_run (by decide +kernel)

def box30373_2_gram15 : Tree 12 := .split 13 0x98539152b0529870927032702150953092b7b297709350939230 0 9 (112233712602030) box30373_2_gram16 box30373_2_gram17
private theorem box30373_2_gram15_checked : box30373_2_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box30373_2_gram15_run box30373_2_gram15_left_eq box30373_2_gram15_right_eq box30373_2_gram16_checked box30373_2_gram17_checked

private theorem box30373_2_gram18_run : box30373_2_gram14_right.bind (run row30373Orientation.signs 0 0x0) = box30373_2_gram14_right :=
  run_from_zero row30373Orientation.signs 0 box30373_2_gram14_right

private def box30373_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram14_right 0 0 0 5 (145712608732212) false).map Grid.toRows)
private def box30373_2_gram18_left : Option (Grid 12) := box30373_2_gram18_leftRows.map Grid.ofRows
private theorem box30373_2_gram18_left_eq : splitChild? row30373Orientation.signs box30373_2_gram14_right 0 0 0 5 (145712608732212) false = box30373_2_gram18_left := by decide +kernel

private def box30373_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram14_right 0 0 0 5 (145712608732212) true).map Grid.toRows)
private def box30373_2_gram18_right : Option (Grid 12) := box30373_2_gram18_rightRows.map Grid.ofRows
private theorem box30373_2_gram18_right_eq : splitChild? row30373Orientation.signs box30373_2_gram14_right 0 0 0 5 (145712608732212) true = box30373_2_gram18_right := by decide +kernel

private def box30373_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram18_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_2_gram19_run0 : Option (Grid 12) := box30373_2_gram19_run0Rows.map Grid.ofRows
private theorem box30373_2_gram19_run0_eq : (box30373_2_gram18_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_2_gram19_run0 := by decide +kernel

private theorem box30373_2_gram19_run : box30373_2_gram18_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_2_gram19_run0 :=
  box30373_2_gram19_run0_eq

private def box30373_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram19_run0 0 0 0 9 (173935874395196) false).map Grid.toRows)
private def box30373_2_gram19_left : Option (Grid 12) := box30373_2_gram19_leftRows.map Grid.ofRows
private theorem box30373_2_gram19_left_eq : splitChild? row30373Orientation.signs box30373_2_gram19_run0 0 0 0 9 (173935874395196) false = box30373_2_gram19_left := by decide +kernel

private def box30373_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram19_run0 0 0 0 9 (173935874395196) true).map Grid.toRows)
private def box30373_2_gram19_right : Option (Grid 12) := box30373_2_gram19_rightRows.map Grid.ofRows
private theorem box30373_2_gram19_right_eq : splitChild? row30373Orientation.signs box30373_2_gram19_run0 0 0 0 9 (173935874395196) true = box30373_2_gram19_right := by decide +kernel

private def box30373_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram19_left.bind (run row30373Orientation.signs 9 0x319091303180821092b7b297809398709270))).map Grid.toRows)
private def box30373_2_gram20_run0 : Option (Grid 12) := box30373_2_gram20_run0Rows.map Grid.ofRows
private theorem box30373_2_gram20_run0_eq : (box30373_2_gram19_left.bind (run row30373Orientation.signs 9 0x319091303180821092b7b297809398709270)) = box30373_2_gram20_run0 := by decide +kernel

private theorem box30373_2_gram20_run : box30373_2_gram19_left.bind (run row30373Orientation.signs 9 0x319091303180821092b7b297809398709270) = box30373_2_gram20_run0 :=
  box30373_2_gram20_run0_eq

private def box30373_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram20_run0 0 0 0 5 (125279260769020) false).map Grid.toRows)
private def box30373_2_gram20_left : Option (Grid 12) := box30373_2_gram20_leftRows.map Grid.ofRows
private theorem box30373_2_gram20_left_eq : splitChild? row30373Orientation.signs box30373_2_gram20_run0 0 0 0 5 (125279260769020) false = box30373_2_gram20_left := by decide +kernel

private def box30373_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram20_run0 0 0 0 5 (125279260769020) true).map Grid.toRows)
private def box30373_2_gram20_right : Option (Grid 12) := box30373_2_gram20_rightRows.map Grid.ofRows
private theorem box30373_2_gram20_right_eq : splitChild? row30373Orientation.signs box30373_2_gram20_run0 0 0 0 5 (125279260769020) true = box30373_2_gram20_right := by decide +kernel

private def box30373_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram20_left.bind (run row30373Orientation.signs 32 0x904343a24392a372409191309210321092b742a7a2b642317490ba803150b297b09772858253705331524091a081439032509150815032857085a194978398538053915242514051549092508250215095309510))).map Grid.toRows)
private def box30373_2_gram21_run0 : Option (Grid 12) := box30373_2_gram21_run0Rows.map Grid.ofRows
private theorem box30373_2_gram21_run0_eq : (box30373_2_gram20_left.bind (run row30373Orientation.signs 32 0x904343a24392a372409191309210321092b742a7a2b642317490ba803150b297b09772858253705331524091a081439032509150815032857085a194978398538053915242514051549092508250215095309510)) = box30373_2_gram21_run0 := by decide +kernel

private def box30373_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram21_run0.bind (run row30373Orientation.signs 10 0x904343a24392a372409191309210321092b742a7))).map Grid.toRows)
private def box30373_2_gram21_run32 : Option (Grid 12) := box30373_2_gram21_run32Rows.map Grid.ofRows
private theorem box30373_2_gram21_run32_eq : (box30373_2_gram21_run0.bind (run row30373Orientation.signs 10 0x904343a24392a372409191309210321092b742a7)) = box30373_2_gram21_run32 := by decide +kernel

private theorem box30373_2_gram21_run : box30373_2_gram20_left.bind (run row30373Orientation.signs 42 0x904343a24392a372409191309210321092b742a7a2b642317490ba803150b297b09772858253705331524091a081439032509150815032857085a194978398538053915242514051549092508250215095309510) = box30373_2_gram21_run32 :=
  run_from_eq row30373Orientation.signs 32 10 0x904343a24392a372409191309210321092b742a7a2b642317490ba803150b297b09772858253705331524091a081439032509150815032857085a194978398538053915242514051549092508250215095309510 box30373_2_gram21_run0_eq (box30373_2_gram21_run32_eq)

def box30373_2_gram21 : Tree 12 := .close 42 0x904343a24392a372409191309210321092b742a7a2b642317490ba803150b297b09772858253705331524091a081439032509150815032857085a194978398538053915242514051549092508250215095309510
private theorem box30373_2_gram21_checked : box30373_2_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box30373_2_gram21_run (by decide +kernel)

private def box30373_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram20_right.bind (run row30373Orientation.signs 28 0x91a4a182a972a2b6ba80b297b097b072a072a081b7809210a2767285a1947692b072825091508210b0979783985370539152925021509510))).map Grid.toRows)
private def box30373_2_gram22_run0 : Option (Grid 12) := box30373_2_gram22_run0Rows.map Grid.ofRows
private theorem box30373_2_gram22_run0_eq : (box30373_2_gram20_right.bind (run row30373Orientation.signs 28 0x91a4a182a972a2b6ba80b297b097b072a072a081b7809210a2767285a1947692b072825091508210b0979783985370539152925021509510)) = box30373_2_gram22_run0 := by decide +kernel

private theorem box30373_2_gram22_run : box30373_2_gram20_right.bind (run row30373Orientation.signs 28 0x91a4a182a972a2b6ba80b297b097b072a072a081b7809210a2767285a1947692b072825091508210b0979783985370539152925021509510) = box30373_2_gram22_run0 :=
  box30373_2_gram22_run0_eq

def box30373_2_gram22 : Tree 12 := .close 28 0x91a4a182a972a2b6ba80b297b097b072a072a081b7809210a2767285a1947692b072825091508210b0979783985370539152925021509510
private theorem box30373_2_gram22_checked : box30373_2_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box30373_2_gram22_run (by decide +kernel)

def box30373_2_gram20 : Tree 12 := .split 9 0x319091303180821092b7b297809398709270 0 5 (125279260769020) box30373_2_gram21 box30373_2_gram22
private theorem box30373_2_gram20_checked : box30373_2_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box30373_2_gram20_run box30373_2_gram20_left_eq box30373_2_gram20_right_eq box30373_2_gram21_checked box30373_2_gram22_checked

private def box30373_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram19_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
private def box30373_2_gram23_run0 : Option (Grid 12) := box30373_2_gram23_run0Rows.map Grid.ofRows
private theorem box30373_2_gram23_run0_eq : (box30373_2_gram19_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_2_gram23_run0 := by decide +kernel

private theorem box30373_2_gram23_run : box30373_2_gram19_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_2_gram23_run0 :=
  box30373_2_gram23_run0_eq

private def box30373_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram23_run0 0 0 0 5 (125279260769020) false).map Grid.toRows)
private def box30373_2_gram23_left : Option (Grid 12) := box30373_2_gram23_leftRows.map Grid.ofRows
private theorem box30373_2_gram23_left_eq : splitChild? row30373Orientation.signs box30373_2_gram23_run0 0 0 0 5 (125279260769020) false = box30373_2_gram23_left := by decide +kernel

private def box30373_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram23_run0 0 0 0 5 (125279260769020) true).map Grid.toRows)
private def box30373_2_gram23_right : Option (Grid 12) := box30373_2_gram23_rightRows.map Grid.ofRows
private theorem box30373_2_gram23_right_eq : splitChild? row30373Orientation.signs box30373_2_gram23_run0 0 0 0 5 (125279260769020) true = box30373_2_gram23_right := by decide +kernel

private def box30373_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram23_left.bind (run row30373Orientation.signs 6 0x905191509152925095309510))).map Grid.toRows)
private def box30373_2_gram24_run0 : Option (Grid 12) := box30373_2_gram24_run0Rows.map Grid.ofRows
private theorem box30373_2_gram24_run0_eq : (box30373_2_gram23_left.bind (run row30373Orientation.signs 6 0x905191509152925095309510)) = box30373_2_gram24_run0 := by decide +kernel

private theorem box30373_2_gram24_run : box30373_2_gram23_left.bind (run row30373Orientation.signs 6 0x905191509152925095309510) = box30373_2_gram24_run0 :=
  box30373_2_gram24_run0_eq

def box30373_2_gram24 : Tree 12 := .close 6 0x905191509152925095309510
private theorem box30373_2_gram24_checked : box30373_2_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box30373_2_gram24_run (by decide +kernel)

private def box30373_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram23_right.bind (run row30373Orientation.signs 12 0x9783985395109583917298709270712092b7b29770532150))).map Grid.toRows)
private def box30373_2_gram25_run0 : Option (Grid 12) := box30373_2_gram25_run0Rows.map Grid.ofRows
private theorem box30373_2_gram25_run0_eq : (box30373_2_gram23_right.bind (run row30373Orientation.signs 12 0x9783985395109583917298709270712092b7b29770532150)) = box30373_2_gram25_run0 := by decide +kernel

private theorem box30373_2_gram25_run : box30373_2_gram23_right.bind (run row30373Orientation.signs 12 0x9783985395109583917298709270712092b7b29770532150) = box30373_2_gram25_run0 :=
  box30373_2_gram25_run0_eq

private def box30373_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram25_run0 0 0 0 9 (189416032627254) false).map Grid.toRows)
private def box30373_2_gram25_left : Option (Grid 12) := box30373_2_gram25_leftRows.map Grid.ofRows
private theorem box30373_2_gram25_left_eq : splitChild? row30373Orientation.signs box30373_2_gram25_run0 0 0 0 9 (189416032627254) false = box30373_2_gram25_left := by decide +kernel

private def box30373_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_2_gram25_run0 0 0 0 9 (189416032627254) true).map Grid.toRows)
private def box30373_2_gram25_right : Option (Grid 12) := box30373_2_gram25_rightRows.map Grid.ofRows
private theorem box30373_2_gram25_right_eq : splitChild? row30373Orientation.signs box30373_2_gram25_run0 0 0 0 9 (189416032627254) true = box30373_2_gram25_right := by decide +kernel

private def box30373_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram25_left.bind (run row30373Orientation.signs 32 0xba62a281ba80a12021a8a2b6a194a972a072ba80a2b6a072ba8092b7b297b097a2b6a081ba80b78092108210b297b097a097a194809397839853915095109210))).map Grid.toRows)
private def box30373_2_gram26_run0 : Option (Grid 12) := box30373_2_gram26_run0Rows.map Grid.ofRows
private theorem box30373_2_gram26_run0_eq : (box30373_2_gram25_left.bind (run row30373Orientation.signs 32 0xba62a281ba80a12021a8a2b6a194a972a072ba80a2b6a072ba8092b7b297b097a2b6a081ba80b78092108210b297b097a097a194809397839853915095109210)) = box30373_2_gram26_run0 := by decide +kernel

private theorem box30373_2_gram26_run : box30373_2_gram25_left.bind (run row30373Orientation.signs 32 0xba62a281ba80a12021a8a2b6a194a972a072ba80a2b6a072ba8092b7b297b097a2b6a081ba80b78092108210b297b097a097a194809397839853915095109210) = box30373_2_gram26_run0 :=
  box30373_2_gram26_run0_eq

def box30373_2_gram26 : Tree 12 := .close 32 0xba62a281ba80a12021a8a2b6a194a972a072ba80a2b6a072ba8092b7b297b097a2b6a081ba80b78092108210b297b097a097a194809397839853915095109210
private theorem box30373_2_gram26_checked : box30373_2_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box30373_2_gram26_run (by decide +kernel)

private def box30373_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram25_right.bind (run row30373Orientation.signs 32 0xba72ba6272a1a281a120712021a8b297a2b6b2a67285a194a972a07282a1a281a081ba80b780a180a2b6a194a972a072ba80a2b6a072ba80a2b6a072ba80b297b097a2b6ba80b780b297b097b78092108210b097a0978093709397839853b78091509510b0978093978398539172927095109210))).map Grid.toRows)
private def box30373_2_gram27_run0 : Option (Grid 12) := box30373_2_gram27_run0Rows.map Grid.ofRows
private theorem box30373_2_gram27_run0_eq : (box30373_2_gram25_right.bind (run row30373Orientation.signs 32 0xba72ba6272a1a281a120712021a8b297a2b6b2a67285a194a972a07282a1a281a081ba80b780a180a2b6a194a972a072ba80a2b6a072ba80a2b6a072ba80b297b097a2b6ba80b780b297b097b78092108210b097a0978093709397839853b78091509510b0978093978398539172927095109210)) = box30373_2_gram27_run0 := by decide +kernel

private def box30373_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram27_run0.bind (run row30373Orientation.signs 26 0xba72ba6272a1a281a120712021a8b297a2b6b2a67285a194a972a07282a1a281a081ba80b780a180a2b6a194a972a072ba80a2b6))).map Grid.toRows)
private def box30373_2_gram27_run32 : Option (Grid 12) := box30373_2_gram27_run32Rows.map Grid.ofRows
private theorem box30373_2_gram27_run32_eq : (box30373_2_gram27_run0.bind (run row30373Orientation.signs 26 0xba72ba6272a1a281a120712021a8b297a2b6b2a67285a194a972a07282a1a281a081ba80b780a180a2b6a194a972a072ba80a2b6)) = box30373_2_gram27_run32 := by decide +kernel

private theorem box30373_2_gram27_run : box30373_2_gram25_right.bind (run row30373Orientation.signs 58 0xba72ba6272a1a281a120712021a8b297a2b6b2a67285a194a972a07282a1a281a081ba80b780a180a2b6a194a972a072ba80a2b6a072ba80a2b6a072ba80b297b097a2b6ba80b780b297b097b78092108210b097a0978093709397839853b78091509510b0978093978398539172927095109210) = box30373_2_gram27_run32 :=
  run_from_eq row30373Orientation.signs 32 26 0xba72ba6272a1a281a120712021a8b297a2b6b2a67285a194a972a07282a1a281a081ba80b780a180a2b6a194a972a072ba80a2b6a072ba80a2b6a072ba80b297b097a2b6ba80b780b297b097b78092108210b097a0978093709397839853b78091509510b0978093978398539172927095109210 box30373_2_gram27_run0_eq (box30373_2_gram27_run32_eq)

def box30373_2_gram27 : Tree 12 := .close 58 0xba72ba6272a1a281a120712021a8b297a2b6b2a67285a194a972a07282a1a281a081ba80b780a180a2b6a194a972a072ba80a2b6a072ba80a2b6a072ba80b297b097a2b6ba80b780b297b097b78092108210b097a0978093709397839853b78091509510b0978093978398539172927095109210
private theorem box30373_2_gram27_checked : box30373_2_gram27.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box30373_2_gram27_run (by decide +kernel)

def box30373_2_gram25 : Tree 12 := .split 12 0x9783985395109583917298709270712092b7b29770532150 0 9 (189416032627254) box30373_2_gram26 box30373_2_gram27
private theorem box30373_2_gram25_checked : box30373_2_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box30373_2_gram25_run box30373_2_gram25_left_eq box30373_2_gram25_right_eq box30373_2_gram26_checked box30373_2_gram27_checked

def box30373_2_gram23 : Tree 12 := .split 1 0x9130 0 5 (125279260769020) box30373_2_gram24 box30373_2_gram25
private theorem box30373_2_gram23_checked : box30373_2_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box30373_2_gram23_run box30373_2_gram23_left_eq box30373_2_gram23_right_eq box30373_2_gram24_checked box30373_2_gram25_checked

def box30373_2_gram19 : Tree 12 := .split 1 0x2150 0 9 (173935874395196) box30373_2_gram20 box30373_2_gram23
private theorem box30373_2_gram19_checked : box30373_2_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box30373_2_gram19_run box30373_2_gram19_left_eq box30373_2_gram19_right_eq box30373_2_gram20_checked box30373_2_gram23_checked

private def box30373_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_2_gram18_right.bind (run row30373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30373_2_gram28_run0 : Option (Grid 12) := box30373_2_gram28_run0Rows.map Grid.ofRows
private theorem box30373_2_gram28_run0_eq : (box30373_2_gram18_right.bind (run row30373Orientation.signs 1 0x5130)) = box30373_2_gram28_run0 := by decide +kernel

private theorem box30373_2_gram28_run : box30373_2_gram18_right.bind (run row30373Orientation.signs 1 0x5130) = box30373_2_gram28_run0 :=
  box30373_2_gram28_run0_eq

def box30373_2_gram28 : Tree 12 := .close 1 0x5130
private theorem box30373_2_gram28_checked : box30373_2_gram28.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box30373_2_gram28_run (by decide +kernel)

def box30373_2_gram18 : Tree 12 := .split 0 0x0 0 5 (145712608732212) box30373_2_gram19 box30373_2_gram28
private theorem box30373_2_gram18_checked : box30373_2_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box30373_2_gram18_run box30373_2_gram18_left_eq box30373_2_gram18_right_eq box30373_2_gram19_checked box30373_2_gram28_checked

def box30373_2_gram14 : Tree 12 := .split 4 0x9230327090537053 0 9 (142975557931080) box30373_2_gram15 box30373_2_gram18
private theorem box30373_2_gram14_checked : box30373_2_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_2_gram14_run box30373_2_gram14_left_eq box30373_2_gram14_right_eq box30373_2_gram15_checked box30373_2_gram18_checked

def box30373_2_gram0 : Tree 12 := .split 3 0x95739273a072 0 5 (104845912805828) box30373_2_gram1 box30373_2_gram14
private theorem box30373_2_gram0_checked : box30373_2_gram0.checkToFrom row30373Orientation.signs (fun _ => false) box30373_2_start = true :=
  Tree.checkToFrom_split_eq box30373_2_gram0_run box30373_2_gram0_left_eq box30373_2_gram0_right_eq box30373_2_gram1_checked box30373_2_gram14_checked

def box30373_2 : CoherenceTree 12 := .box box30373_2_gram0

theorem box30373_2_checked : box30373_2.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30373Pattern) (s := row30373Orientation.signs) (cuts := row30373Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30373_2_gram0)
    box30373_2_start_eq box30373_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
