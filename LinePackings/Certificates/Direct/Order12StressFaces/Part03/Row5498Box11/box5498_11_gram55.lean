module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box11.Bounds

/-! # Gram checks for row 5498 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5498_11_gram55_run : box5498_11_gram1_right.bind (run row5498Orientation.signs 0 0x0) = box5498_11_gram1_right :=
  run_from_zero row5498Orientation.signs 0 box5498_11_gram1_right

private def box5498_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram1_right 0 0 2 8 (-162539828117555) false).map Grid.toRows)
private def box5498_11_gram55_left : Option (Grid 12) := box5498_11_gram55_leftRows.map Grid.ofRows
private theorem box5498_11_gram55_left_eq : splitChild? row5498Orientation.signs box5498_11_gram1_right 0 0 2 8 (-162539828117555) false = box5498_11_gram55_left := by decide +kernel

private def box5498_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram1_right 0 0 2 8 (-162539828117555) true).map Grid.toRows)
private def box5498_11_gram55_right : Option (Grid 12) := box5498_11_gram55_rightRows.map Grid.ofRows
private theorem box5498_11_gram55_right_eq : splitChild? row5498Orientation.signs box5498_11_gram1_right 0 0 2 8 (-162539828117555) true = box5498_11_gram55_right := by decide +kernel

private def box5498_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram55_left.bind (run row5498Orientation.signs 1 0x8652))).map Grid.toRows)
private def box5498_11_gram56_run0 : Option (Grid 12) := box5498_11_gram56_run0Rows.map Grid.ofRows
private theorem box5498_11_gram56_run0_eq : (box5498_11_gram55_left.bind (run row5498Orientation.signs 1 0x8652)) = box5498_11_gram56_run0 := by decide +kernel

private theorem box5498_11_gram56_run : box5498_11_gram55_left.bind (run row5498Orientation.signs 1 0x8652) = box5498_11_gram56_run0 :=
  box5498_11_gram56_run0_eq

private def box5498_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram56_run0 0 0 3 8 (159830800097917) false).map Grid.toRows)
private def box5498_11_gram56_left : Option (Grid 12) := box5498_11_gram56_leftRows.map Grid.ofRows
private theorem box5498_11_gram56_left_eq : splitChild? row5498Orientation.signs box5498_11_gram56_run0 0 0 3 8 (159830800097917) false = box5498_11_gram56_left := by decide +kernel

private def box5498_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram56_run0 0 0 3 8 (159830800097917) true).map Grid.toRows)
private def box5498_11_gram56_right : Option (Grid 12) := box5498_11_gram56_rightRows.map Grid.ofRows
private theorem box5498_11_gram56_right_eq : splitChild? row5498Orientation.signs box5498_11_gram56_run0 0 0 3 8 (159830800097917) true = box5498_11_gram56_right := by decide +kernel

private theorem box5498_11_gram57_run : box5498_11_gram56_left.bind (run row5498Orientation.signs 0 0x0) = box5498_11_gram56_left :=
  run_from_zero row5498Orientation.signs 0 box5498_11_gram56_left

private def box5498_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram56_left 0 0 2 3 (85062988375065) false).map Grid.toRows)
private def box5498_11_gram57_left : Option (Grid 12) := box5498_11_gram57_leftRows.map Grid.ofRows
private theorem box5498_11_gram57_left_eq : splitChild? row5498Orientation.signs box5498_11_gram56_left 0 0 2 3 (85062988375065) false = box5498_11_gram57_left := by decide +kernel

private def box5498_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram56_left 0 0 2 3 (85062988375065) true).map Grid.toRows)
private def box5498_11_gram57_right : Option (Grid 12) := box5498_11_gram57_rightRows.map Grid.ofRows
private theorem box5498_11_gram57_right_eq : splitChild? row5498Orientation.signs box5498_11_gram56_left 0 0 2 3 (85062988375065) true = box5498_11_gram57_right := by decide +kernel

private def box5498_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram57_left.bind (run row5498Orientation.signs 8 0x32612130603232616130213060323261613021306032))).map Grid.toRows)
private def box5498_11_gram58_run0 : Option (Grid 12) := box5498_11_gram58_run0Rows.map Grid.ofRows
private theorem box5498_11_gram58_run0_eq : (box5498_11_gram57_left.bind (run row5498Orientation.signs 8 0x32612130603232616130213060323261613021306032)) = box5498_11_gram58_run0 := by decide +kernel

private def box5498_11_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram58_run0.bind (run row5498Orientation.signs 3 0x326121306032))).map Grid.toRows)
private def box5498_11_gram58_run8 : Option (Grid 12) := box5498_11_gram58_run8Rows.map Grid.ofRows
private theorem box5498_11_gram58_run8_eq : (box5498_11_gram58_run0.bind (run row5498Orientation.signs 3 0x326121306032)) = box5498_11_gram58_run8 := by decide +kernel

private theorem box5498_11_gram58_run : box5498_11_gram57_left.bind (run row5498Orientation.signs 11 0x32612130603232616130213060323261613021306032) = box5498_11_gram58_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x32612130603232616130213060323261613021306032 box5498_11_gram58_run0_eq (box5498_11_gram58_run8_eq)

private def box5498_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram58_run8 0 0 2 8 (-185380471069631) false).map Grid.toRows)
private def box5498_11_gram58_left : Option (Grid 12) := box5498_11_gram58_leftRows.map Grid.ofRows
private theorem box5498_11_gram58_left_eq : splitChild? row5498Orientation.signs box5498_11_gram58_run8 0 0 2 8 (-185380471069631) false = box5498_11_gram58_left := by decide +kernel

private def box5498_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram58_run8 0 0 2 8 (-185380471069631) true).map Grid.toRows)
private def box5498_11_gram58_right : Option (Grid 12) := box5498_11_gram58_rightRows.map Grid.ofRows
private theorem box5498_11_gram58_right_eq : splitChild? row5498Orientation.signs box5498_11_gram58_run8 0 0 2 8 (-185380471069631) true = box5498_11_gram58_right := by decide +kernel

private def box5498_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram58_left.bind (run row5498Orientation.signs 8 0xb1848163b453815261525132435153205120431053875063514265324251403175b05320512042b8b495b385b58350634352538775b0b5825362b162b062506242b8b283658286528632))).map Grid.toRows)
private def box5498_11_gram59_run0 : Option (Grid 12) := box5498_11_gram59_run0Rows.map Grid.ofRows
private theorem box5498_11_gram59_run0_eq : (box5498_11_gram58_left.bind (run row5498Orientation.signs 8 0xb1848163b453815261525132435153205120431053875063514265324251403175b05320512042b8b495b385b58350634352538775b0b5825362b162b062506242b8b283658286528632)) = box5498_11_gram59_run0 := by decide +kernel

private def box5498_11_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram59_run0.bind (run row5498Orientation.signs 8 0xb1848163b453815261525132435153205120431053875063514265324251403175b05320512042b8b495b385b58350634352538775b0b5825362))).map Grid.toRows)
private def box5498_11_gram59_run8 : Option (Grid 12) := box5498_11_gram59_run8Rows.map Grid.ofRows
private theorem box5498_11_gram59_run8_eq : (box5498_11_gram59_run0.bind (run row5498Orientation.signs 8 0xb1848163b453815261525132435153205120431053875063514265324251403175b05320512042b8b495b385b58350634352538775b0b5825362)) = box5498_11_gram59_run8 := by decide +kernel

private def box5498_11_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram59_run8.bind (run row5498Orientation.signs 8 0xb1848163b453815261525132435153205120431053875063514265324251403175b05320512042b8b495))).map Grid.toRows)
private def box5498_11_gram59_run16 : Option (Grid 12) := box5498_11_gram59_run16Rows.map Grid.ofRows
private theorem box5498_11_gram59_run16_eq : (box5498_11_gram59_run8.bind (run row5498Orientation.signs 8 0xb1848163b453815261525132435153205120431053875063514265324251403175b05320512042b8b495)) = box5498_11_gram59_run16 := by decide +kernel

private def box5498_11_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram59_run16.bind (run row5498Orientation.signs 8 0xb1848163b4538152615251324351532051204310538750635142))).map Grid.toRows)
private def box5498_11_gram59_run24 : Option (Grid 12) := box5498_11_gram59_run24Rows.map Grid.ofRows
private theorem box5498_11_gram59_run24_eq : (box5498_11_gram59_run16.bind (run row5498Orientation.signs 8 0xb1848163b4538152615251324351532051204310538750635142)) = box5498_11_gram59_run24 := by decide +kernel

private def box5498_11_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram59_run24.bind (run row5498Orientation.signs 5 0xb1848163b45381526152))).map Grid.toRows)
private def box5498_11_gram59_run32 : Option (Grid 12) := box5498_11_gram59_run32Rows.map Grid.ofRows
private theorem box5498_11_gram59_run32_eq : (box5498_11_gram59_run24.bind (run row5498Orientation.signs 5 0xb1848163b45381526152)) = box5498_11_gram59_run32 := by decide +kernel

private theorem box5498_11_gram59_run : box5498_11_gram58_left.bind (run row5498Orientation.signs 37 0xb1848163b453815261525132435153205120431053875063514265324251403175b05320512042b8b495b385b58350634352538775b0b5825362b162b062506242b8b283658286528632) = box5498_11_gram59_run32 :=
  run_from_eq row5498Orientation.signs 8 29 0xb1848163b453815261525132435153205120431053875063514265324251403175b05320512042b8b495b385b58350634352538775b0b5825362b162b062506242b8b283658286528632 box5498_11_gram59_run0_eq (run_from_eq row5498Orientation.signs 8 21 0xb1848163b453815261525132435153205120431053875063514265324251403175b05320512042b8b495b385b58350634352538775b0b5825362 box5498_11_gram59_run8_eq (run_from_eq row5498Orientation.signs 8 13 0xb1848163b453815261525132435153205120431053875063514265324251403175b05320512042b8b495 box5498_11_gram59_run16_eq (run_from_eq row5498Orientation.signs 8 5 0xb1848163b4538152615251324351532051204310538750635142 box5498_11_gram59_run24_eq (box5498_11_gram59_run32_eq))))

def box5498_11_gram59 : Tree 12 := .close 37 0xb1848163b453815261525132435153205120431053875063514265324251403175b05320512042b8b495b385b58350634352538775b0b5825362b162b062506242b8b283658286528632
private theorem box5498_11_gram59_checked : box5498_11_gram59.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box5498_11_gram59_run (by decide +kernel)

private theorem box5498_11_gram60_run : box5498_11_gram58_right.bind (run row5498Orientation.signs 0 0x0) = box5498_11_gram58_right :=
  run_from_zero row5498Orientation.signs 0 box5498_11_gram58_right

private def box5498_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram58_right 0 0 3 8 (137441661815780) false).map Grid.toRows)
private def box5498_11_gram60_left : Option (Grid 12) := box5498_11_gram60_leftRows.map Grid.ofRows
private theorem box5498_11_gram60_left_eq : splitChild? row5498Orientation.signs box5498_11_gram58_right 0 0 3 8 (137441661815780) false = box5498_11_gram60_left := by decide +kernel

private def box5498_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram58_right 0 0 3 8 (137441661815780) true).map Grid.toRows)
private def box5498_11_gram60_right : Option (Grid 12) := box5498_11_gram60_rightRows.map Grid.ofRows
private theorem box5498_11_gram60_right_eq : splitChild? row5498Orientation.signs box5498_11_gram58_right 0 0 3 8 (137441661815780) true = box5498_11_gram60_right := by decide +kernel

private theorem box5498_11_gram61_run : box5498_11_gram60_left.bind (run row5498Orientation.signs 0 0x0) = box5498_11_gram60_left :=
  run_from_zero row5498Orientation.signs 0 box5498_11_gram60_left

private def box5498_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram60_left 0 0 2 3 (69701475472169) false).map Grid.toRows)
private def box5498_11_gram61_left : Option (Grid 12) := box5498_11_gram61_leftRows.map Grid.ofRows
private theorem box5498_11_gram61_left_eq : splitChild? row5498Orientation.signs box5498_11_gram60_left 0 0 2 3 (69701475472169) false = box5498_11_gram61_left := by decide +kernel

private def box5498_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram60_left 0 0 2 3 (69701475472169) true).map Grid.toRows)
private def box5498_11_gram61_right : Option (Grid 12) := box5498_11_gram61_rightRows.map Grid.ofRows
private theorem box5498_11_gram61_right_eq : splitChild? row5498Orientation.signs box5498_11_gram60_left 0 0 2 3 (69701475472169) true = box5498_11_gram61_right := by decide +kernel

private def box5498_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram61_left.bind (run row5498Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5498_11_gram62_run0 : Option (Grid 12) := box5498_11_gram62_run0Rows.map Grid.ofRows
private theorem box5498_11_gram62_run0_eq : (box5498_11_gram61_left.bind (run row5498Orientation.signs 2 0x32102163)) = box5498_11_gram62_run0 := by decide +kernel

private theorem box5498_11_gram62_run : box5498_11_gram61_left.bind (run row5498Orientation.signs 2 0x32102163) = box5498_11_gram62_run0 :=
  box5498_11_gram62_run0_eq

def box5498_11_gram62 : Tree 12 := .close 2 0x32102163
private theorem box5498_11_gram62_checked : box5498_11_gram62.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box5498_11_gram62_run (by decide +kernel)

private def box5498_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram61_right.bind (run row5498Orientation.signs 8 0x42b77285b465b284b27475837483b453645342537543643143215387728574834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130))).map Grid.toRows)
private def box5498_11_gram63_run0 : Option (Grid 12) := box5498_11_gram63_run0Rows.map Grid.ofRows
private theorem box5498_11_gram63_run0_eq : (box5498_11_gram61_right.bind (run row5498Orientation.signs 8 0x42b77285b465b284b27475837483b453645342537543643143215387728574834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130)) = box5498_11_gram63_run0 := by decide +kernel

private def box5498_11_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram63_run0.bind (run row5498Orientation.signs 8 0x42b77285b465b284b27475837483b453645342537543643143215387728574834283438175b0b5825362b0625062813264b8))).map Grid.toRows)
private def box5498_11_gram63_run8 : Option (Grid 12) := box5498_11_gram63_run8Rows.map Grid.ofRows
private theorem box5498_11_gram63_run8_eq : (box5498_11_gram63_run0.bind (run row5498Orientation.signs 8 0x42b77285b465b284b27475837483b453645342537543643143215387728574834283438175b0b5825362b0625062813264b8)) = box5498_11_gram63_run8 := by decide +kernel

private def box5498_11_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram63_run8.bind (run row5498Orientation.signs 8 0x42b77285b465b284b27475837483b453645342537543643143215387728574834283))).map Grid.toRows)
private def box5498_11_gram63_run16 : Option (Grid 12) := box5498_11_gram63_run16Rows.map Grid.ofRows
private theorem box5498_11_gram63_run16_eq : (box5498_11_gram63_run8.bind (run row5498Orientation.signs 8 0x42b77285b465b284b27475837483b453645342537543643143215387728574834283)) = box5498_11_gram63_run16 := by decide +kernel

private def box5498_11_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram63_run16.bind (run row5498Orientation.signs 8 0x42b77285b465b284b27475837483b4536453))).map Grid.toRows)
private def box5498_11_gram63_run24 : Option (Grid 12) := box5498_11_gram63_run24Rows.map Grid.ofRows
private theorem box5498_11_gram63_run24_eq : (box5498_11_gram63_run16.bind (run row5498Orientation.signs 8 0x42b77285b465b284b27475837483b4536453)) = box5498_11_gram63_run24 := by decide +kernel

private def box5498_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram63_run24.bind (run row5498Orientation.signs 1 0x42b7))).map Grid.toRows)
private def box5498_11_gram63_run32 : Option (Grid 12) := box5498_11_gram63_run32Rows.map Grid.ofRows
private theorem box5498_11_gram63_run32_eq : (box5498_11_gram63_run24.bind (run row5498Orientation.signs 1 0x42b7)) = box5498_11_gram63_run32 := by decide +kernel

private theorem box5498_11_gram63_run : box5498_11_gram61_right.bind (run row5498Orientation.signs 33 0x42b77285b465b284b27475837483b453645342537543643143215387728574834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130) = box5498_11_gram63_run32 :=
  run_from_eq row5498Orientation.signs 8 25 0x42b77285b465b284b27475837483b453645342537543643143215387728574834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130 box5498_11_gram63_run0_eq (run_from_eq row5498Orientation.signs 8 17 0x42b77285b465b284b27475837483b453645342537543643143215387728574834283438175b0b5825362b0625062813264b8 box5498_11_gram63_run8_eq (run_from_eq row5498Orientation.signs 8 9 0x42b77285b465b284b27475837483b453645342537543643143215387728574834283 box5498_11_gram63_run16_eq (run_from_eq row5498Orientation.signs 8 1 0x42b77285b465b284b27475837483b4536453 box5498_11_gram63_run24_eq (box5498_11_gram63_run32_eq))))

def box5498_11_gram63 : Tree 12 := .close 33 0x42b77285b465b284b27475837483b453645342537543643143215387728574834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130
private theorem box5498_11_gram63_checked : box5498_11_gram63.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box5498_11_gram63_run (by decide +kernel)

def box5498_11_gram61 : Tree 12 := .split 0 0x0 2 3 (69701475472169) box5498_11_gram62 box5498_11_gram63
private theorem box5498_11_gram61_checked : box5498_11_gram61.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box5498_11_gram61_run box5498_11_gram61_left_eq box5498_11_gram61_right_eq box5498_11_gram62_checked box5498_11_gram63_checked

private def box5498_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram60_right.bind (run row5498Orientation.signs 8 0x74317421432142b84287b4957285b58375837483756371324381723176215387728575b0b5825362b0625062b2837183817365828632))).map Grid.toRows)
private def box5498_11_gram64_run0 : Option (Grid 12) := box5498_11_gram64_run0Rows.map Grid.ofRows
private theorem box5498_11_gram64_run0_eq : (box5498_11_gram60_right.bind (run row5498Orientation.signs 8 0x74317421432142b84287b4957285b58375837483756371324381723176215387728575b0b5825362b0625062b2837183817365828632)) = box5498_11_gram64_run0 := by decide +kernel

private def box5498_11_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram64_run0.bind (run row5498Orientation.signs 8 0x74317421432142b84287b4957285b58375837483756371324381723176215387728575b0b582))).map Grid.toRows)
private def box5498_11_gram64_run8 : Option (Grid 12) := box5498_11_gram64_run8Rows.map Grid.ofRows
private theorem box5498_11_gram64_run8_eq : (box5498_11_gram64_run0.bind (run row5498Orientation.signs 8 0x74317421432142b84287b4957285b58375837483756371324381723176215387728575b0b582)) = box5498_11_gram64_run8 := by decide +kernel

private def box5498_11_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram64_run8.bind (run row5498Orientation.signs 8 0x74317421432142b84287b4957285b583758374837563))).map Grid.toRows)
private def box5498_11_gram64_run16 : Option (Grid 12) := box5498_11_gram64_run16Rows.map Grid.ofRows
private theorem box5498_11_gram64_run16_eq : (box5498_11_gram64_run8.bind (run row5498Orientation.signs 8 0x74317421432142b84287b4957285b583758374837563)) = box5498_11_gram64_run16 := by decide +kernel

private def box5498_11_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram64_run16.bind (run row5498Orientation.signs 3 0x743174214321))).map Grid.toRows)
private def box5498_11_gram64_run24 : Option (Grid 12) := box5498_11_gram64_run24Rows.map Grid.ofRows
private theorem box5498_11_gram64_run24_eq : (box5498_11_gram64_run16.bind (run row5498Orientation.signs 3 0x743174214321)) = box5498_11_gram64_run24 := by decide +kernel

private theorem box5498_11_gram64_run : box5498_11_gram60_right.bind (run row5498Orientation.signs 27 0x74317421432142b84287b4957285b58375837483756371324381723176215387728575b0b5825362b0625062b2837183817365828632) = box5498_11_gram64_run24 :=
  run_from_eq row5498Orientation.signs 8 19 0x74317421432142b84287b4957285b58375837483756371324381723176215387728575b0b5825362b0625062b2837183817365828632 box5498_11_gram64_run0_eq (run_from_eq row5498Orientation.signs 8 11 0x74317421432142b84287b4957285b58375837483756371324381723176215387728575b0b582 box5498_11_gram64_run8_eq (run_from_eq row5498Orientation.signs 8 3 0x74317421432142b84287b4957285b583758374837563 box5498_11_gram64_run16_eq (box5498_11_gram64_run24_eq)))

def box5498_11_gram64 : Tree 12 := .close 27 0x74317421432142b84287b4957285b58375837483756371324381723176215387728575b0b5825362b0625062b2837183817365828632
private theorem box5498_11_gram64_checked : box5498_11_gram64.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box5498_11_gram64_run (by decide +kernel)

def box5498_11_gram60 : Tree 12 := .split 0 0x0 3 8 (137441661815780) box5498_11_gram61 box5498_11_gram64
private theorem box5498_11_gram60_checked : box5498_11_gram60.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box5498_11_gram60_run box5498_11_gram60_left_eq box5498_11_gram60_right_eq box5498_11_gram61_checked box5498_11_gram64_checked

def box5498_11_gram58 : Tree 12 := .split 11 0x32612130603232616130213060323261613021306032 2 8 (-185380471069631) box5498_11_gram59 box5498_11_gram60
private theorem box5498_11_gram58_checked : box5498_11_gram58.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box5498_11_gram58_run box5498_11_gram58_left_eq box5498_11_gram58_right_eq box5498_11_gram59_checked box5498_11_gram60_checked

private def box5498_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram57_right.bind (run row5498Orientation.signs 8 0x613260323210b362b162b0625062603221303210213032106582863221303210b2832130))).map Grid.toRows)
private def box5498_11_gram65_run0 : Option (Grid 12) := box5498_11_gram65_run0Rows.map Grid.ofRows
private theorem box5498_11_gram65_run0_eq : (box5498_11_gram57_right.bind (run row5498Orientation.signs 8 0x613260323210b362b162b0625062603221303210213032106582863221303210b2832130)) = box5498_11_gram65_run0 := by decide +kernel

private def box5498_11_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram65_run0.bind (run row5498Orientation.signs 8 0x613260323210b362b162b0625062603221303210))).map Grid.toRows)
private def box5498_11_gram65_run8 : Option (Grid 12) := box5498_11_gram65_run8Rows.map Grid.ofRows
private theorem box5498_11_gram65_run8_eq : (box5498_11_gram65_run0.bind (run row5498Orientation.signs 8 0x613260323210b362b162b0625062603221303210)) = box5498_11_gram65_run8 := by decide +kernel

private def box5498_11_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram65_run8.bind (run row5498Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box5498_11_gram65_run16 : Option (Grid 12) := box5498_11_gram65_run16Rows.map Grid.ofRows
private theorem box5498_11_gram65_run16_eq : (box5498_11_gram65_run8.bind (run row5498Orientation.signs 2 0x61326032)) = box5498_11_gram65_run16 := by decide +kernel

private theorem box5498_11_gram65_run : box5498_11_gram57_right.bind (run row5498Orientation.signs 18 0x613260323210b362b162b0625062603221303210213032106582863221303210b2832130) = box5498_11_gram65_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x613260323210b362b162b0625062603221303210213032106582863221303210b2832130 box5498_11_gram65_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x613260323210b362b162b0625062603221303210 box5498_11_gram65_run8_eq (box5498_11_gram65_run16_eq))

private def box5498_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram65_run16 0 0 2 8 (-185380471069631) false).map Grid.toRows)
private def box5498_11_gram65_left : Option (Grid 12) := box5498_11_gram65_leftRows.map Grid.ofRows
private theorem box5498_11_gram65_left_eq : splitChild? row5498Orientation.signs box5498_11_gram65_run16 0 0 2 8 (-185380471069631) false = box5498_11_gram65_left := by decide +kernel

private def box5498_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram65_run16 0 0 2 8 (-185380471069631) true).map Grid.toRows)
private def box5498_11_gram65_right : Option (Grid 12) := box5498_11_gram65_rightRows.map Grid.ofRows
private theorem box5498_11_gram65_right_eq : splitChild? row5498Orientation.signs box5498_11_gram65_run16 0 0 2 8 (-185380471069631) true = box5498_11_gram65_right := by decide +kernel

private def box5498_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram65_left.bind (run row5498Orientation.signs 8 0x324142b8438774b5b485b583b53275b05387b582b36275b0b283b582))).map Grid.toRows)
private def box5498_11_gram66_run0 : Option (Grid 12) := box5498_11_gram66_run0Rows.map Grid.ofRows
private theorem box5498_11_gram66_run0_eq : (box5498_11_gram65_left.bind (run row5498Orientation.signs 8 0x324142b8438774b5b485b583b53275b05387b582b36275b0b283b582)) = box5498_11_gram66_run0 := by decide +kernel

private def box5498_11_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram66_run0.bind (run row5498Orientation.signs 6 0x324142b8438774b5b485b583))).map Grid.toRows)
private def box5498_11_gram66_run8 : Option (Grid 12) := box5498_11_gram66_run8Rows.map Grid.ofRows
private theorem box5498_11_gram66_run8_eq : (box5498_11_gram66_run0.bind (run row5498Orientation.signs 6 0x324142b8438774b5b485b583)) = box5498_11_gram66_run8 := by decide +kernel

private theorem box5498_11_gram66_run : box5498_11_gram65_left.bind (run row5498Orientation.signs 14 0x324142b8438774b5b485b583b53275b05387b582b36275b0b283b582) = box5498_11_gram66_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x324142b8438774b5b485b583b53275b05387b582b36275b0b283b582 box5498_11_gram66_run0_eq (box5498_11_gram66_run8_eq)

def box5498_11_gram66 : Tree 12 := .close 14 0x324142b8438774b5b485b583b53275b05387b582b36275b0b283b582
private theorem box5498_11_gram66_checked : box5498_11_gram66.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box5498_11_gram66_run (by decide +kernel)

private def box5498_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram65_right.bind (run row5498Orientation.signs 6 0x75b053625062b58265828632))).map Grid.toRows)
private def box5498_11_gram67_run0 : Option (Grid 12) := box5498_11_gram67_run0Rows.map Grid.ofRows
private theorem box5498_11_gram67_run0_eq : (box5498_11_gram65_right.bind (run row5498Orientation.signs 6 0x75b053625062b58265828632)) = box5498_11_gram67_run0 := by decide +kernel

private theorem box5498_11_gram67_run : box5498_11_gram65_right.bind (run row5498Orientation.signs 6 0x75b053625062b58265828632) = box5498_11_gram67_run0 :=
  box5498_11_gram67_run0_eq

private def box5498_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram67_run0 0 0 3 8 (137441661815780) false).map Grid.toRows)
private def box5498_11_gram67_left : Option (Grid 12) := box5498_11_gram67_leftRows.map Grid.ofRows
private theorem box5498_11_gram67_left_eq : splitChild? row5498Orientation.signs box5498_11_gram67_run0 0 0 3 8 (137441661815780) false = box5498_11_gram67_left := by decide +kernel

private def box5498_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram67_run0 0 0 3 8 (137441661815780) true).map Grid.toRows)
private def box5498_11_gram67_right : Option (Grid 12) := box5498_11_gram67_rightRows.map Grid.ofRows
private theorem box5498_11_gram67_right_eq : splitChild? row5498Orientation.signs box5498_11_gram67_run0 0 0 3 8 (137441661815780) true = box5498_11_gram67_right := by decide +kernel

private def box5498_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram67_left.bind (run row5498Orientation.signs 8 0x21b6b284b184b453425381524351532051205387b365506351426532425175b05320512042b8b495b58350635362506265325387))).map Grid.toRows)
private def box5498_11_gram68_run0 : Option (Grid 12) := box5498_11_gram68_run0Rows.map Grid.ofRows
private theorem box5498_11_gram68_run0_eq : (box5498_11_gram67_left.bind (run row5498Orientation.signs 8 0x21b6b284b184b453425381524351532051205387b365506351426532425175b05320512042b8b495b58350635362506265325387)) = box5498_11_gram68_run0 := by decide +kernel

private def box5498_11_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram68_run0.bind (run row5498Orientation.signs 8 0x21b6b284b184b453425381524351532051205387b365506351426532425175b053205120))).map Grid.toRows)
private def box5498_11_gram68_run8 : Option (Grid 12) := box5498_11_gram68_run8Rows.map Grid.ofRows
private theorem box5498_11_gram68_run8_eq : (box5498_11_gram68_run0.bind (run row5498Orientation.signs 8 0x21b6b284b184b453425381524351532051205387b365506351426532425175b053205120)) = box5498_11_gram68_run8 := by decide +kernel

private def box5498_11_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram68_run8.bind (run row5498Orientation.signs 8 0x21b6b284b184b453425381524351532051205387))).map Grid.toRows)
private def box5498_11_gram68_run16 : Option (Grid 12) := box5498_11_gram68_run16Rows.map Grid.ofRows
private theorem box5498_11_gram68_run16_eq : (box5498_11_gram68_run8.bind (run row5498Orientation.signs 8 0x21b6b284b184b453425381524351532051205387)) = box5498_11_gram68_run16 := by decide +kernel

private def box5498_11_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram68_run16.bind (run row5498Orientation.signs 2 0x21b6b284))).map Grid.toRows)
private def box5498_11_gram68_run24 : Option (Grid 12) := box5498_11_gram68_run24Rows.map Grid.ofRows
private theorem box5498_11_gram68_run24_eq : (box5498_11_gram68_run16.bind (run row5498Orientation.signs 2 0x21b6b284)) = box5498_11_gram68_run24 := by decide +kernel

private theorem box5498_11_gram68_run : box5498_11_gram67_left.bind (run row5498Orientation.signs 26 0x21b6b284b184b453425381524351532051205387b365506351426532425175b05320512042b8b495b58350635362506265325387) = box5498_11_gram68_run24 :=
  run_from_eq row5498Orientation.signs 8 18 0x21b6b284b184b453425381524351532051205387b365506351426532425175b05320512042b8b495b58350635362506265325387 box5498_11_gram68_run0_eq (run_from_eq row5498Orientation.signs 8 10 0x21b6b284b184b453425381524351532051205387b365506351426532425175b053205120 box5498_11_gram68_run8_eq (run_from_eq row5498Orientation.signs 8 2 0x21b6b284b184b453425381524351532051205387 box5498_11_gram68_run16_eq (box5498_11_gram68_run24_eq)))

def box5498_11_gram68 : Tree 12 := .close 26 0x21b6b284b184b453425381524351532051205387b365506351426532425175b05320512042b8b495b58350635362506265325387
private theorem box5498_11_gram68_checked : box5498_11_gram68.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box5498_11_gram68_run (by decide +kernel)

private def box5498_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram67_right.bind (run row5498Orientation.signs 8 0x2143435242717431432142b85387728575b34283b453b582b362438153b8538781b3b2837183))).map Grid.toRows)
private def box5498_11_gram69_run0 : Option (Grid 12) := box5498_11_gram69_run0Rows.map Grid.ofRows
private theorem box5498_11_gram69_run0_eq : (box5498_11_gram67_right.bind (run row5498Orientation.signs 8 0x2143435242717431432142b85387728575b34283b453b582b362438153b8538781b3b2837183)) = box5498_11_gram69_run0 := by decide +kernel

private def box5498_11_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram69_run0.bind (run row5498Orientation.signs 8 0x2143435242717431432142b85387728575b34283b453))).map Grid.toRows)
private def box5498_11_gram69_run8 : Option (Grid 12) := box5498_11_gram69_run8Rows.map Grid.ofRows
private theorem box5498_11_gram69_run8_eq : (box5498_11_gram69_run0.bind (run row5498Orientation.signs 8 0x2143435242717431432142b85387728575b34283b453)) = box5498_11_gram69_run8 := by decide +kernel

private def box5498_11_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram69_run8.bind (run row5498Orientation.signs 3 0x214343524271))).map Grid.toRows)
private def box5498_11_gram69_run16 : Option (Grid 12) := box5498_11_gram69_run16Rows.map Grid.ofRows
private theorem box5498_11_gram69_run16_eq : (box5498_11_gram69_run8.bind (run row5498Orientation.signs 3 0x214343524271)) = box5498_11_gram69_run16 := by decide +kernel

private theorem box5498_11_gram69_run : box5498_11_gram67_right.bind (run row5498Orientation.signs 19 0x2143435242717431432142b85387728575b34283b453b582b362438153b8538781b3b2837183) = box5498_11_gram69_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x2143435242717431432142b85387728575b34283b453b582b362438153b8538781b3b2837183 box5498_11_gram69_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x2143435242717431432142b85387728575b34283b453 box5498_11_gram69_run8_eq (box5498_11_gram69_run16_eq))

def box5498_11_gram69 : Tree 12 := .close 19 0x2143435242717431432142b85387728575b34283b453b582b362438153b8538781b3b2837183
private theorem box5498_11_gram69_checked : box5498_11_gram69.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box5498_11_gram69_run (by decide +kernel)

def box5498_11_gram67 : Tree 12 := .split 6 0x75b053625062b58265828632 3 8 (137441661815780) box5498_11_gram68 box5498_11_gram69
private theorem box5498_11_gram67_checked : box5498_11_gram67.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram65_right = true :=
  Tree.checkToFrom_split_eq box5498_11_gram67_run box5498_11_gram67_left_eq box5498_11_gram67_right_eq box5498_11_gram68_checked box5498_11_gram69_checked

def box5498_11_gram65 : Tree 12 := .split 18 0x613260323210b362b162b0625062603221303210213032106582863221303210b2832130 2 8 (-185380471069631) box5498_11_gram66 box5498_11_gram67
private theorem box5498_11_gram65_checked : box5498_11_gram65.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box5498_11_gram65_run box5498_11_gram65_left_eq box5498_11_gram65_right_eq box5498_11_gram66_checked box5498_11_gram67_checked

def box5498_11_gram57 : Tree 12 := .split 0 0x0 2 3 (85062988375065) box5498_11_gram58 box5498_11_gram65
private theorem box5498_11_gram57_checked : box5498_11_gram57.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box5498_11_gram57_run box5498_11_gram57_left_eq box5498_11_gram57_right_eq box5498_11_gram58_checked box5498_11_gram65_checked

private def box5498_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram56_right.bind (run row5498Orientation.signs 8 0x40b770b440317480b470431040b7438780b3b483b06280627481438186314031b3874387b28371838163))).map Grid.toRows)
private def box5498_11_gram70_run0 : Option (Grid 12) := box5498_11_gram70_run0Rows.map Grid.ofRows
private theorem box5498_11_gram70_run0_eq : (box5498_11_gram56_right.bind (run row5498Orientation.signs 8 0x40b770b440317480b470431040b7438780b3b483b06280627481438186314031b3874387b28371838163)) = box5498_11_gram70_run0 := by decide +kernel

private def box5498_11_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram70_run0.bind (run row5498Orientation.signs 8 0x40b770b440317480b470431040b7438780b3b483b06280627481))).map Grid.toRows)
private def box5498_11_gram70_run8 : Option (Grid 12) := box5498_11_gram70_run8Rows.map Grid.ofRows
private theorem box5498_11_gram70_run8_eq : (box5498_11_gram70_run0.bind (run row5498Orientation.signs 8 0x40b770b440317480b470431040b7438780b3b483b06280627481)) = box5498_11_gram70_run8 := by decide +kernel

private def box5498_11_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram70_run8.bind (run row5498Orientation.signs 5 0x40b770b440317480b470))).map Grid.toRows)
private def box5498_11_gram70_run16 : Option (Grid 12) := box5498_11_gram70_run16Rows.map Grid.ofRows
private theorem box5498_11_gram70_run16_eq : (box5498_11_gram70_run8.bind (run row5498Orientation.signs 5 0x40b770b440317480b470)) = box5498_11_gram70_run16 := by decide +kernel

private theorem box5498_11_gram70_run : box5498_11_gram56_right.bind (run row5498Orientation.signs 21 0x40b770b440317480b470431040b7438780b3b483b06280627481438186314031b3874387b28371838163) = box5498_11_gram70_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x40b770b440317480b470431040b7438780b3b483b06280627481438186314031b3874387b28371838163 box5498_11_gram70_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x40b770b440317480b470431040b7438780b3b483b06280627481 box5498_11_gram70_run8_eq (box5498_11_gram70_run16_eq))

def box5498_11_gram70 : Tree 12 := .close 21 0x40b770b440317480b470431040b7438780b3b483b06280627481438186314031b3874387b28371838163
private theorem box5498_11_gram70_checked : box5498_11_gram70.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box5498_11_gram70_run (by decide +kernel)

def box5498_11_gram56 : Tree 12 := .split 1 0x8652 3 8 (159830800097917) box5498_11_gram57 box5498_11_gram70
private theorem box5498_11_gram56_checked : box5498_11_gram56.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box5498_11_gram56_run box5498_11_gram56_left_eq box5498_11_gram56_right_eq box5498_11_gram57_checked box5498_11_gram70_checked

private theorem box5498_11_gram71_run : box5498_11_gram55_right.bind (run row5498Orientation.signs 0 0x0) = box5498_11_gram55_right :=
  run_from_zero row5498Orientation.signs 0 box5498_11_gram55_right

private def box5498_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram55_right 0 0 3 8 (159830800097917) false).map Grid.toRows)
private def box5498_11_gram71_left : Option (Grid 12) := box5498_11_gram71_leftRows.map Grid.ofRows
private theorem box5498_11_gram71_left_eq : splitChild? row5498Orientation.signs box5498_11_gram55_right 0 0 3 8 (159830800097917) false = box5498_11_gram71_left := by decide +kernel

private def box5498_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram55_right 0 0 3 8 (159830800097917) true).map Grid.toRows)
private def box5498_11_gram71_right : Option (Grid 12) := box5498_11_gram71_rightRows.map Grid.ofRows
private theorem box5498_11_gram71_right_eq : splitChild? row5498Orientation.signs box5498_11_gram55_right 0 0 3 8 (159830800097917) true = box5498_11_gram71_right := by decide +kernel

private def box5498_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram71_left.bind (run row5498Orientation.signs 2 0x53877183))).map Grid.toRows)
private def box5498_11_gram72_run0 : Option (Grid 12) := box5498_11_gram72_run0Rows.map Grid.ofRows
private theorem box5498_11_gram72_run0_eq : (box5498_11_gram71_left.bind (run row5498Orientation.signs 2 0x53877183)) = box5498_11_gram72_run0 := by decide +kernel

private theorem box5498_11_gram72_run : box5498_11_gram71_left.bind (run row5498Orientation.signs 2 0x53877183) = box5498_11_gram72_run0 :=
  box5498_11_gram72_run0_eq

private def box5498_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram72_run0 0 0 2 3 (85062988375065) false).map Grid.toRows)
private def box5498_11_gram72_left : Option (Grid 12) := box5498_11_gram72_leftRows.map Grid.ofRows
private theorem box5498_11_gram72_left_eq : splitChild? row5498Orientation.signs box5498_11_gram72_run0 0 0 2 3 (85062988375065) false = box5498_11_gram72_left := by decide +kernel

private def box5498_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram72_run0 0 0 2 3 (85062988375065) true).map Grid.toRows)
private def box5498_11_gram72_right : Option (Grid 12) := box5498_11_gram72_rightRows.map Grid.ofRows
private theorem box5498_11_gram72_right_eq : splitChild? row5498Orientation.signs box5498_11_gram72_run0 0 0 2 3 (85062988375065) true = box5498_11_gram72_right := by decide +kernel

private def box5498_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram72_left.bind (run row5498Orientation.signs 8 0x43818162213086323261613021306032326172312130))).map Grid.toRows)
private def box5498_11_gram73_run0 : Option (Grid 12) := box5498_11_gram73_run0Rows.map Grid.ofRows
private theorem box5498_11_gram73_run0_eq : (box5498_11_gram72_left.bind (run row5498Orientation.signs 8 0x43818162213086323261613021306032326172312130)) = box5498_11_gram73_run0 := by decide +kernel

private def box5498_11_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram73_run0.bind (run row5498Orientation.signs 3 0x438181622130))).map Grid.toRows)
private def box5498_11_gram73_run8 : Option (Grid 12) := box5498_11_gram73_run8Rows.map Grid.ofRows
private theorem box5498_11_gram73_run8_eq : (box5498_11_gram73_run0.bind (run row5498Orientation.signs 3 0x438181622130)) = box5498_11_gram73_run8 := by decide +kernel

private theorem box5498_11_gram73_run : box5498_11_gram72_left.bind (run row5498Orientation.signs 11 0x43818162213086323261613021306032326172312130) = box5498_11_gram73_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x43818162213086323261613021306032326172312130 box5498_11_gram73_run0_eq (box5498_11_gram73_run8_eq)

private def box5498_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram73_run8 0 0 2 8 (-139699185165479) false).map Grid.toRows)
private def box5498_11_gram73_left : Option (Grid 12) := box5498_11_gram73_leftRows.map Grid.ofRows
private theorem box5498_11_gram73_left_eq : splitChild? row5498Orientation.signs box5498_11_gram73_run8 0 0 2 8 (-139699185165479) false = box5498_11_gram73_left := by decide +kernel

private def box5498_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram73_run8 0 0 2 8 (-139699185165479) true).map Grid.toRows)
private def box5498_11_gram73_right : Option (Grid 12) := box5498_11_gram73_rightRows.map Grid.ofRows
private theorem box5498_11_gram73_right_eq : splitChild? row5498Orientation.signs box5498_11_gram73_run8 0 0 2 8 (-139699185165479) true = box5498_11_gram73_right := by decide +kernel

private def box5498_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram73_left.bind (run row5498Orientation.signs 8 0xb763b372b27172617621b187b1737132728575407483403143215062438142b8b2864285658281628632))).map Grid.toRows)
private def box5498_11_gram74_run0 : Option (Grid 12) := box5498_11_gram74_run0Rows.map Grid.ofRows
private theorem box5498_11_gram74_run0_eq : (box5498_11_gram73_left.bind (run row5498Orientation.signs 8 0xb763b372b27172617621b187b1737132728575407483403143215062438142b8b2864285658281628632)) = box5498_11_gram74_run0 := by decide +kernel

private def box5498_11_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram74_run0.bind (run row5498Orientation.signs 8 0xb763b372b27172617621b187b173713272857540748340314321))).map Grid.toRows)
private def box5498_11_gram74_run8 : Option (Grid 12) := box5498_11_gram74_run8Rows.map Grid.ofRows
private theorem box5498_11_gram74_run8_eq : (box5498_11_gram74_run0.bind (run row5498Orientation.signs 8 0xb763b372b27172617621b187b173713272857540748340314321)) = box5498_11_gram74_run8 := by decide +kernel

private def box5498_11_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram74_run8.bind (run row5498Orientation.signs 5 0xb763b372b27172617621))).map Grid.toRows)
private def box5498_11_gram74_run16 : Option (Grid 12) := box5498_11_gram74_run16Rows.map Grid.ofRows
private theorem box5498_11_gram74_run16_eq : (box5498_11_gram74_run8.bind (run row5498Orientation.signs 5 0xb763b372b27172617621)) = box5498_11_gram74_run16 := by decide +kernel

private theorem box5498_11_gram74_run : box5498_11_gram73_left.bind (run row5498Orientation.signs 21 0xb763b372b27172617621b187b1737132728575407483403143215062438142b8b2864285658281628632) = box5498_11_gram74_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0xb763b372b27172617621b187b1737132728575407483403143215062438142b8b2864285658281628632 box5498_11_gram74_run0_eq (run_from_eq row5498Orientation.signs 8 5 0xb763b372b27172617621b187b173713272857540748340314321 box5498_11_gram74_run8_eq (box5498_11_gram74_run16_eq))

def box5498_11_gram74 : Tree 12 := .close 21 0xb763b372b27172617621b187b1737132728575407483403143215062438142b8b2864285658281628632
private theorem box5498_11_gram74_checked : box5498_11_gram74.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box5498_11_gram74_run (by decide +kernel)

private def box5498_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram73_right.bind (run row5498Orientation.signs 8 0x745374b2748253824382b47283724372534242717241748042107132748180314031432142b8b28672854285816280628632))).map Grid.toRows)
private def box5498_11_gram75_run0 : Option (Grid 12) := box5498_11_gram75_run0Rows.map Grid.ofRows
private theorem box5498_11_gram75_run0_eq : (box5498_11_gram73_right.bind (run row5498Orientation.signs 8 0x745374b2748253824382b47283724372534242717241748042107132748180314031432142b8b28672854285816280628632)) = box5498_11_gram75_run0 := by decide +kernel

private def box5498_11_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram75_run0.bind (run row5498Orientation.signs 8 0x745374b2748253824382b47283724372534242717241748042107132748180314031))).map Grid.toRows)
private def box5498_11_gram75_run8 : Option (Grid 12) := box5498_11_gram75_run8Rows.map Grid.ofRows
private theorem box5498_11_gram75_run8_eq : (box5498_11_gram75_run0.bind (run row5498Orientation.signs 8 0x745374b2748253824382b47283724372534242717241748042107132748180314031)) = box5498_11_gram75_run8 := by decide +kernel

private def box5498_11_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram75_run8.bind (run row5498Orientation.signs 8 0x745374b2748253824382b472837243725342))).map Grid.toRows)
private def box5498_11_gram75_run16 : Option (Grid 12) := box5498_11_gram75_run16Rows.map Grid.ofRows
private theorem box5498_11_gram75_run16_eq : (box5498_11_gram75_run8.bind (run row5498Orientation.signs 8 0x745374b2748253824382b472837243725342)) = box5498_11_gram75_run16 := by decide +kernel

private def box5498_11_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram75_run16.bind (run row5498Orientation.signs 1 0x7453))).map Grid.toRows)
private def box5498_11_gram75_run24 : Option (Grid 12) := box5498_11_gram75_run24Rows.map Grid.ofRows
private theorem box5498_11_gram75_run24_eq : (box5498_11_gram75_run16.bind (run row5498Orientation.signs 1 0x7453)) = box5498_11_gram75_run24 := by decide +kernel

private theorem box5498_11_gram75_run : box5498_11_gram73_right.bind (run row5498Orientation.signs 25 0x745374b2748253824382b47283724372534242717241748042107132748180314031432142b8b28672854285816280628632) = box5498_11_gram75_run24 :=
  run_from_eq row5498Orientation.signs 8 17 0x745374b2748253824382b47283724372534242717241748042107132748180314031432142b8b28672854285816280628632 box5498_11_gram75_run0_eq (run_from_eq row5498Orientation.signs 8 9 0x745374b2748253824382b47283724372534242717241748042107132748180314031 box5498_11_gram75_run8_eq (run_from_eq row5498Orientation.signs 8 1 0x745374b2748253824382b472837243725342 box5498_11_gram75_run16_eq (box5498_11_gram75_run24_eq)))

def box5498_11_gram75 : Tree 12 := .close 25 0x745374b2748253824382b47283724372534242717241748042107132748180314031432142b8b28672854285816280628632
private theorem box5498_11_gram75_checked : box5498_11_gram75.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram73_right = true :=
  Tree.checkToFrom_close_eq box5498_11_gram75_run (by decide +kernel)

def box5498_11_gram73 : Tree 12 := .split 11 0x43818162213086323261613021306032326172312130 2 8 (-139699185165479) box5498_11_gram74 box5498_11_gram75
private theorem box5498_11_gram73_checked : box5498_11_gram73.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box5498_11_gram73_run box5498_11_gram73_left_eq box5498_11_gram73_right_eq box5498_11_gram74_checked box5498_11_gram75_checked

private def box5498_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram72_right.bind (run row5498Orientation.signs 8 0x4031438132108162863221303210213032102130))).map Grid.toRows)
private def box5498_11_gram76_run0 : Option (Grid 12) := box5498_11_gram76_run0Rows.map Grid.ofRows
private theorem box5498_11_gram76_run0_eq : (box5498_11_gram72_right.bind (run row5498Orientation.signs 8 0x4031438132108162863221303210213032102130)) = box5498_11_gram76_run0 := by decide +kernel

private def box5498_11_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram76_run0.bind (run row5498Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box5498_11_gram76_run8 : Option (Grid 12) := box5498_11_gram76_run8Rows.map Grid.ofRows
private theorem box5498_11_gram76_run8_eq : (box5498_11_gram76_run0.bind (run row5498Orientation.signs 2 0x40314381)) = box5498_11_gram76_run8 := by decide +kernel

private theorem box5498_11_gram76_run : box5498_11_gram72_right.bind (run row5498Orientation.signs 10 0x4031438132108162863221303210213032102130) = box5498_11_gram76_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x4031438132108162863221303210213032102130 box5498_11_gram76_run0_eq (box5498_11_gram76_run8_eq)

private def box5498_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram76_run8 0 0 2 8 (-139699185165479) false).map Grid.toRows)
private def box5498_11_gram76_left : Option (Grid 12) := box5498_11_gram76_leftRows.map Grid.ofRows
private theorem box5498_11_gram76_left_eq : splitChild? row5498Orientation.signs box5498_11_gram76_run8 0 0 2 8 (-139699185165479) false = box5498_11_gram76_left := by decide +kernel

private def box5498_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram76_run8 0 0 2 8 (-139699185165479) true).map Grid.toRows)
private def box5498_11_gram76_right : Option (Grid 12) := box5498_11_gram76_rightRows.map Grid.ofRows
private theorem box5498_11_gram76_right_eq : splitChild? row5498Orientation.signs box5498_11_gram76_run8 0 0 2 8 (-139699185165479) true = box5498_11_gram76_right := by decide +kernel

private def box5498_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram76_left.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582))).map Grid.toRows)
private def box5498_11_gram77_run0 : Option (Grid 12) := box5498_11_gram77_run0Rows.map Grid.ofRows
private theorem box5498_11_gram77_run0_eq : (box5498_11_gram76_left.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582)) = box5498_11_gram77_run0 := by decide +kernel

private def box5498_11_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram77_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b47042304210))).map Grid.toRows)
private def box5498_11_gram77_run8 : Option (Grid 12) := box5498_11_gram77_run8Rows.map Grid.ofRows
private theorem box5498_11_gram77_run8_eq : (box5498_11_gram77_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b47042304210)) = box5498_11_gram77_run8 := by decide +kernel

private def box5498_11_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram77_run8.bind (run row5498Orientation.signs 3 0x543243214230))).map Grid.toRows)
private def box5498_11_gram77_run16 : Option (Grid 12) := box5498_11_gram77_run16Rows.map Grid.ofRows
private theorem box5498_11_gram77_run16_eq : (box5498_11_gram77_run8.bind (run row5498Orientation.signs 3 0x543243214230)) = box5498_11_gram77_run16 := by decide +kernel

private theorem box5498_11_gram77_run : box5498_11_gram76_left.bind (run row5498Orientation.signs 19 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582) = box5498_11_gram77_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582 box5498_11_gram77_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x54324321423042b85387754353424321b47042304210 box5498_11_gram77_run8_eq (box5498_11_gram77_run16_eq))

def box5498_11_gram77 : Tree 12 := .close 19 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582
private theorem box5498_11_gram77_checked : box5498_11_gram77.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram76_left = true :=
  Tree.checkToFrom_close_eq box5498_11_gram77_run (by decide +kernel)

private def box5498_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram76_right.bind (run row5498Orientation.signs 8 0x547374b25342428142717241742143217480423042b8b487728575847483718381628632803140318321432142b8b2868162806286324210))).map Grid.toRows)
private def box5498_11_gram78_run0 : Option (Grid 12) := box5498_11_gram78_run0Rows.map Grid.ofRows
private theorem box5498_11_gram78_run0_eq : (box5498_11_gram76_right.bind (run row5498Orientation.signs 8 0x547374b25342428142717241742143217480423042b8b487728575847483718381628632803140318321432142b8b2868162806286324210)) = box5498_11_gram78_run0 := by decide +kernel

private def box5498_11_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram78_run0.bind (run row5498Orientation.signs 8 0x547374b25342428142717241742143217480423042b8b48772857584748371838162863280314031))).map Grid.toRows)
private def box5498_11_gram78_run8 : Option (Grid 12) := box5498_11_gram78_run8Rows.map Grid.ofRows
private theorem box5498_11_gram78_run8_eq : (box5498_11_gram78_run0.bind (run row5498Orientation.signs 8 0x547374b25342428142717241742143217480423042b8b48772857584748371838162863280314031)) = box5498_11_gram78_run8 := by decide +kernel

private def box5498_11_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram78_run8.bind (run row5498Orientation.signs 8 0x547374b25342428142717241742143217480423042b8b487))).map Grid.toRows)
private def box5498_11_gram78_run16 : Option (Grid 12) := box5498_11_gram78_run16Rows.map Grid.ofRows
private theorem box5498_11_gram78_run16_eq : (box5498_11_gram78_run8.bind (run row5498Orientation.signs 8 0x547374b25342428142717241742143217480423042b8b487)) = box5498_11_gram78_run16 := by decide +kernel

private def box5498_11_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram78_run16.bind (run row5498Orientation.signs 4 0x547374b253424281))).map Grid.toRows)
private def box5498_11_gram78_run24 : Option (Grid 12) := box5498_11_gram78_run24Rows.map Grid.ofRows
private theorem box5498_11_gram78_run24_eq : (box5498_11_gram78_run16.bind (run row5498Orientation.signs 4 0x547374b253424281)) = box5498_11_gram78_run24 := by decide +kernel

private theorem box5498_11_gram78_run : box5498_11_gram76_right.bind (run row5498Orientation.signs 28 0x547374b25342428142717241742143217480423042b8b487728575847483718381628632803140318321432142b8b2868162806286324210) = box5498_11_gram78_run24 :=
  run_from_eq row5498Orientation.signs 8 20 0x547374b25342428142717241742143217480423042b8b487728575847483718381628632803140318321432142b8b2868162806286324210 box5498_11_gram78_run0_eq (run_from_eq row5498Orientation.signs 8 12 0x547374b25342428142717241742143217480423042b8b48772857584748371838162863280314031 box5498_11_gram78_run8_eq (run_from_eq row5498Orientation.signs 8 4 0x547374b25342428142717241742143217480423042b8b487 box5498_11_gram78_run16_eq (box5498_11_gram78_run24_eq)))

def box5498_11_gram78 : Tree 12 := .close 28 0x547374b25342428142717241742143217480423042b8b487728575847483718381628632803140318321432142b8b2868162806286324210
private theorem box5498_11_gram78_checked : box5498_11_gram78.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram76_right = true :=
  Tree.checkToFrom_close_eq box5498_11_gram78_run (by decide +kernel)

def box5498_11_gram76 : Tree 12 := .split 10 0x4031438132108162863221303210213032102130 2 8 (-139699185165479) box5498_11_gram77 box5498_11_gram78
private theorem box5498_11_gram76_checked : box5498_11_gram76.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box5498_11_gram76_run box5498_11_gram76_left_eq box5498_11_gram76_right_eq box5498_11_gram77_checked box5498_11_gram78_checked

def box5498_11_gram72 : Tree 12 := .split 2 0x53877183 2 3 (85062988375065) box5498_11_gram73 box5498_11_gram76
private theorem box5498_11_gram72_checked : box5498_11_gram72.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box5498_11_gram72_run box5498_11_gram72_left_eq box5498_11_gram72_right_eq box5498_11_gram73_checked box5498_11_gram76_checked

private def box5498_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram71_right.bind (run row5498Orientation.signs 8 0x326132412130321042b8438721b6b18461737480b47076b380b3b062748180314031b3874387b28371838163))).map Grid.toRows)
private def box5498_11_gram79_run0 : Option (Grid 12) := box5498_11_gram79_run0Rows.map Grid.ofRows
private theorem box5498_11_gram79_run0_eq : (box5498_11_gram71_right.bind (run row5498Orientation.signs 8 0x326132412130321042b8438721b6b18461737480b47076b380b3b062748180314031b3874387b28371838163)) = box5498_11_gram79_run0 := by decide +kernel

private def box5498_11_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram79_run0.bind (run row5498Orientation.signs 8 0x326132412130321042b8438721b6b18461737480b47076b380b3b062))).map Grid.toRows)
private def box5498_11_gram79_run8 : Option (Grid 12) := box5498_11_gram79_run8Rows.map Grid.ofRows
private theorem box5498_11_gram79_run8_eq : (box5498_11_gram79_run0.bind (run row5498Orientation.signs 8 0x326132412130321042b8438721b6b18461737480b47076b380b3b062)) = box5498_11_gram79_run8 := by decide +kernel

private def box5498_11_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram79_run8.bind (run row5498Orientation.signs 6 0x326132412130321042b84387))).map Grid.toRows)
private def box5498_11_gram79_run16 : Option (Grid 12) := box5498_11_gram79_run16Rows.map Grid.ofRows
private theorem box5498_11_gram79_run16_eq : (box5498_11_gram79_run8.bind (run row5498Orientation.signs 6 0x326132412130321042b84387)) = box5498_11_gram79_run16 := by decide +kernel

private theorem box5498_11_gram79_run : box5498_11_gram71_right.bind (run row5498Orientation.signs 22 0x326132412130321042b8438721b6b18461737480b47076b380b3b062748180314031b3874387b28371838163) = box5498_11_gram79_run16 :=
  run_from_eq row5498Orientation.signs 8 14 0x326132412130321042b8438721b6b18461737480b47076b380b3b062748180314031b3874387b28371838163 box5498_11_gram79_run0_eq (run_from_eq row5498Orientation.signs 8 6 0x326132412130321042b8438721b6b18461737480b47076b380b3b062 box5498_11_gram79_run8_eq (box5498_11_gram79_run16_eq))

def box5498_11_gram79 : Tree 12 := .close 22 0x326132412130321042b8438721b6b18461737480b47076b380b3b062748180314031b3874387b28371838163
private theorem box5498_11_gram79_checked : box5498_11_gram79.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box5498_11_gram79_run (by decide +kernel)

def box5498_11_gram71 : Tree 12 := .split 0 0x0 3 8 (159830800097917) box5498_11_gram72 box5498_11_gram79
private theorem box5498_11_gram71_checked : box5498_11_gram71.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box5498_11_gram71_run box5498_11_gram71_left_eq box5498_11_gram71_right_eq box5498_11_gram72_checked box5498_11_gram79_checked

def box5498_11_gram55 : Tree 12 := .split 0 0x0 2 8 (-162539828117555) box5498_11_gram56 box5498_11_gram71
theorem box5498_11_gram55_checked : box5498_11_gram55.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_11_gram55_run box5498_11_gram55_left_eq box5498_11_gram55_right_eq box5498_11_gram56_checked box5498_11_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
