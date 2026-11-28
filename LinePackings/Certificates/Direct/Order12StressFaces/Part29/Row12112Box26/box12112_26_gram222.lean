module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_26_gram222_run : box12112_26_gram221_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram221_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram221_left

private def box12112_26_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram221_left 0 0 2 3 (40203911896087) false).map Grid.toRows)
private def box12112_26_gram222_left : Option (Grid 12) := box12112_26_gram222_leftRows.map Grid.ofRows
private theorem box12112_26_gram222_left_eq : splitChild? row12112Orientation.signs box12112_26_gram221_left 0 0 2 3 (40203911896087) false = box12112_26_gram222_left := by decide +kernel

private def box12112_26_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram221_left 0 0 2 3 (40203911896087) true).map Grid.toRows)
private def box12112_26_gram222_right : Option (Grid 12) := box12112_26_gram222_rightRows.map Grid.ofRows
private theorem box12112_26_gram222_right_eq : splitChild? row12112Orientation.signs box12112_26_gram221_left 0 0 2 3 (40203911896087) true = box12112_26_gram222_right := by decide +kernel

private def box12112_26_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram222_left.bind (run row12112Orientation.signs 3 0x763272832130))).map Grid.toRows)
private def box12112_26_gram223_run0 : Option (Grid 12) := box12112_26_gram223_run0Rows.map Grid.ofRows
private theorem box12112_26_gram223_run0_eq : (box12112_26_gram222_left.bind (run row12112Orientation.signs 3 0x763272832130)) = box12112_26_gram223_run0 := by decide +kernel

private theorem box12112_26_gram223_run : box12112_26_gram222_left.bind (run row12112Orientation.signs 3 0x763272832130) = box12112_26_gram223_run0 :=
  box12112_26_gram223_run0_eq

private def box12112_26_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram223_run0 0 0 3 6 (-15268202445207) false).map Grid.toRows)
private def box12112_26_gram223_left : Option (Grid 12) := box12112_26_gram223_leftRows.map Grid.ofRows
private theorem box12112_26_gram223_left_eq : splitChild? row12112Orientation.signs box12112_26_gram223_run0 0 0 3 6 (-15268202445207) false = box12112_26_gram223_left := by decide +kernel

private def box12112_26_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram223_run0 0 0 3 6 (-15268202445207) true).map Grid.toRows)
private def box12112_26_gram223_right : Option (Grid 12) := box12112_26_gram223_rightRows.map Grid.ofRows
private theorem box12112_26_gram223_right_eq : splitChild? row12112Orientation.signs box12112_26_gram223_run0 0 0 3 6 (-15268202445207) true = box12112_26_gram223_right := by decide +kernel

private def box12112_26_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram223_left.bind (run row12112Orientation.signs 3 0x756372636532))).map Grid.toRows)
private def box12112_26_gram224_run0 : Option (Grid 12) := box12112_26_gram224_run0Rows.map Grid.ofRows
private theorem box12112_26_gram224_run0_eq : (box12112_26_gram223_left.bind (run row12112Orientation.signs 3 0x756372636532)) = box12112_26_gram224_run0 := by decide +kernel

private theorem box12112_26_gram224_run : box12112_26_gram223_left.bind (run row12112Orientation.signs 3 0x756372636532) = box12112_26_gram224_run0 :=
  box12112_26_gram224_run0_eq

private def box12112_26_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram224_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram224_left : Option (Grid 12) := box12112_26_gram224_leftRows.map Grid.ofRows
private theorem box12112_26_gram224_left_eq : splitChild? row12112Orientation.signs box12112_26_gram224_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram224_left := by decide +kernel

private def box12112_26_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram224_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram224_right : Option (Grid 12) := box12112_26_gram224_rightRows.map Grid.ofRows
private theorem box12112_26_gram224_right_eq : splitChild? row12112Orientation.signs box12112_26_gram224_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram224_right := by decide +kernel

private def box12112_26_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram224_left.bind (run row12112Orientation.signs 4 0x7285753272857532))).map Grid.toRows)
private def box12112_26_gram225_run0 : Option (Grid 12) := box12112_26_gram225_run0Rows.map Grid.ofRows
private theorem box12112_26_gram225_run0_eq : (box12112_26_gram224_left.bind (run row12112Orientation.signs 4 0x7285753272857532)) = box12112_26_gram225_run0 := by decide +kernel

private theorem box12112_26_gram225_run : box12112_26_gram224_left.bind (run row12112Orientation.signs 4 0x7285753272857532) = box12112_26_gram225_run0 :=
  box12112_26_gram225_run0_eq

private def box12112_26_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram225_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram225_left : Option (Grid 12) := box12112_26_gram225_leftRows.map Grid.ofRows
private theorem box12112_26_gram225_left_eq : splitChild? row12112Orientation.signs box12112_26_gram225_run0 0 0 2 3 (33943101999207) false = box12112_26_gram225_left := by decide +kernel

private def box12112_26_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram225_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram225_right : Option (Grid 12) := box12112_26_gram225_rightRows.map Grid.ofRows
private theorem box12112_26_gram225_right_eq : splitChild? row12112Orientation.signs box12112_26_gram225_run0 0 0 2 3 (33943101999207) true = box12112_26_gram225_right := by decide +kernel

private def box12112_26_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram225_left.bind (run row12112Orientation.signs 7 0x7285753271327283865286322130))).map Grid.toRows)
private def box12112_26_gram226_run0 : Option (Grid 12) := box12112_26_gram226_run0Rows.map Grid.ofRows
private theorem box12112_26_gram226_run0_eq : (box12112_26_gram225_left.bind (run row12112Orientation.signs 7 0x7285753271327283865286322130)) = box12112_26_gram226_run0 := by decide +kernel

private theorem box12112_26_gram226_run : box12112_26_gram225_left.bind (run row12112Orientation.signs 7 0x7285753271327283865286322130) = box12112_26_gram226_run0 :=
  box12112_26_gram226_run0_eq

private def box12112_26_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram226_run0 0 0 3 6 (-21164083243294) false).map Grid.toRows)
private def box12112_26_gram226_left : Option (Grid 12) := box12112_26_gram226_leftRows.map Grid.ofRows
private theorem box12112_26_gram226_left_eq : splitChild? row12112Orientation.signs box12112_26_gram226_run0 0 0 3 6 (-21164083243294) false = box12112_26_gram226_left := by decide +kernel

private def box12112_26_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram226_run0 0 0 3 6 (-21164083243294) true).map Grid.toRows)
private def box12112_26_gram226_right : Option (Grid 12) := box12112_26_gram226_rightRows.map Grid.ofRows
private theorem box12112_26_gram226_right_eq : splitChild? row12112Orientation.signs box12112_26_gram226_run0 0 0 3 6 (-21164083243294) true = box12112_26_gram226_right := by decide +kernel

private def box12112_26_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram226_left.bind (run row12112Orientation.signs 3 0x763265326132))).map Grid.toRows)
private def box12112_26_gram227_run0 : Option (Grid 12) := box12112_26_gram227_run0Rows.map Grid.ofRows
private theorem box12112_26_gram227_run0_eq : (box12112_26_gram226_left.bind (run row12112Orientation.signs 3 0x763265326132)) = box12112_26_gram227_run0 := by decide +kernel

private theorem box12112_26_gram227_run : box12112_26_gram226_left.bind (run row12112Orientation.signs 3 0x763265326132) = box12112_26_gram227_run0 :=
  box12112_26_gram227_run0_eq

private def box12112_26_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram227_run0 0 0 2 8 (-157842868444044) false).map Grid.toRows)
private def box12112_26_gram227_left : Option (Grid 12) := box12112_26_gram227_leftRows.map Grid.ofRows
private theorem box12112_26_gram227_left_eq : splitChild? row12112Orientation.signs box12112_26_gram227_run0 0 0 2 8 (-157842868444044) false = box12112_26_gram227_left := by decide +kernel

private def box12112_26_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram227_run0 0 0 2 8 (-157842868444044) true).map Grid.toRows)
private def box12112_26_gram227_right : Option (Grid 12) := box12112_26_gram227_rightRows.map Grid.ofRows
private theorem box12112_26_gram227_right_eq : splitChild? row12112Orientation.signs box12112_26_gram227_run0 0 0 2 8 (-157842868444044) true = box12112_26_gram227_right := by decide +kernel

private def box12112_26_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram227_left.bind (run row12112Orientation.signs 32 0xa285b263b372a8b5b563b263b372b263b872b372b263b372b263b372b863b263b163b372b263b372b263b372b263b372b263b3727285a194b2639172753265329286b37676837283538286528632))).map Grid.toRows)
private def box12112_26_gram228_run0 : Option (Grid 12) := box12112_26_gram228_run0Rows.map Grid.ofRows
private theorem box12112_26_gram228_run0_eq : (box12112_26_gram227_left.bind (run row12112Orientation.signs 32 0xa285b263b372a8b5b563b263b372b263b872b372b263b372b263b372b863b263b163b372b263b372b263b372b263b372b263b3727285a194b2639172753265329286b37676837283538286528632)) = box12112_26_gram228_run0 := by decide +kernel

private def box12112_26_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram228_run0.bind (run row12112Orientation.signs 7 0xa285b263b372a8b5b563b263b372))).map Grid.toRows)
private def box12112_26_gram228_run32 : Option (Grid 12) := box12112_26_gram228_run32Rows.map Grid.ofRows
private theorem box12112_26_gram228_run32_eq : (box12112_26_gram228_run0.bind (run row12112Orientation.signs 7 0xa285b263b372a8b5b563b263b372)) = box12112_26_gram228_run32 := by decide +kernel

private theorem box12112_26_gram228_run : box12112_26_gram227_left.bind (run row12112Orientation.signs 39 0xa285b263b372a8b5b563b263b372b263b872b372b263b372b263b372b863b263b163b372b263b372b263b372b263b372b263b3727285a194b2639172753265329286b37676837283538286528632) = box12112_26_gram228_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xa285b263b372a8b5b563b263b372b263b872b372b263b372b263b372b863b263b163b372b263b372b263b372b263b372b263b3727285a194b2639172753265329286b37676837283538286528632 box12112_26_gram228_run0_eq (box12112_26_gram228_run32_eq)

private def box12112_26_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram228_run32 0 0 2 3 (30812697050767) false).map Grid.toRows)
private def box12112_26_gram228_left : Option (Grid 12) := box12112_26_gram228_leftRows.map Grid.ofRows
private theorem box12112_26_gram228_left_eq : splitChild? row12112Orientation.signs box12112_26_gram228_run32 0 0 2 3 (30812697050767) false = box12112_26_gram228_left := by decide +kernel

private def box12112_26_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram228_run32 0 0 2 3 (30812697050767) true).map Grid.toRows)
private def box12112_26_gram228_right : Option (Grid 12) := box12112_26_gram228_rightRows.map Grid.ofRows
private theorem box12112_26_gram228_right_eq : splitChild? row12112Orientation.signs box12112_26_gram228_run32 0 0 2 3 (30812697050767) true = box12112_26_gram228_right := by decide +kernel

private def box12112_26_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram228_left.bind (run row12112Orientation.signs 25 0xb1a5a194b563b163b372a94151baa1b8a8b5b1a57283b563b263816351635382b872b372a17286326532b132713261322130))).map Grid.toRows)
private def box12112_26_gram229_run0 : Option (Grid 12) := box12112_26_gram229_run0Rows.map Grid.ofRows
private theorem box12112_26_gram229_run0_eq : (box12112_26_gram228_left.bind (run row12112Orientation.signs 25 0xb1a5a194b563b163b372a94151baa1b8a8b5b1a57283b563b263816351635382b872b372a17286326532b132713261322130)) = box12112_26_gram229_run0 := by decide +kernel

private theorem box12112_26_gram229_run : box12112_26_gram228_left.bind (run row12112Orientation.signs 25 0xb1a5a194b563b163b372a94151baa1b8a8b5b1a57283b563b263816351635382b872b372a17286326532b132713261322130) = box12112_26_gram229_run0 :=
  box12112_26_gram229_run0_eq

def box12112_26_gram229 : Tree 12 := .close 25 0xb1a5a194b563b163b372a94151baa1b8a8b5b1a57283b563b263816351635382b872b372a17286326532b132713261322130
private theorem box12112_26_gram229_checked : box12112_26_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram228_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram229_run (by decide +kernel)

private def box12112_26_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram228_right.bind (run row12112Orientation.signs 15 0x51baa1b7b1a5b56351635382b372a1726532b132713261325132a7212130))).map Grid.toRows)
private def box12112_26_gram230_run0 : Option (Grid 12) := box12112_26_gram230_run0Rows.map Grid.ofRows
private theorem box12112_26_gram230_run0_eq : (box12112_26_gram228_right.bind (run row12112Orientation.signs 15 0x51baa1b7b1a5b56351635382b372a1726532b132713261325132a7212130)) = box12112_26_gram230_run0 := by decide +kernel

private theorem box12112_26_gram230_run : box12112_26_gram228_right.bind (run row12112Orientation.signs 15 0x51baa1b7b1a5b56351635382b372a1726532b132713261325132a7212130) = box12112_26_gram230_run0 :=
  box12112_26_gram230_run0_eq

def box12112_26_gram230 : Tree 12 := .close 15 0x51baa1b7b1a5b56351635382b372a1726532b132713261325132a7212130
private theorem box12112_26_gram230_checked : box12112_26_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram228_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram230_run (by decide +kernel)

def box12112_26_gram228 : Tree 12 := .split 39 0xa285b263b372a8b5b563b263b372b263b872b372b263b372b263b372b863b263b163b372b263b372b263b372b263b372b263b3727285a194b2639172753265329286b37676837283538286528632 2 3 (30812697050767) box12112_26_gram229 box12112_26_gram230
private theorem box12112_26_gram228_checked : box12112_26_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram227_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram228_run box12112_26_gram228_left_eq box12112_26_gram228_right_eq box12112_26_gram229_checked box12112_26_gram230_checked

private def box12112_26_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram227_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b872b372b172a194b863b263b1635163b37291729286b276768372838163658253828632))).map Grid.toRows)
private def box12112_26_gram231_run0 : Option (Grid 12) := box12112_26_gram231_run0Rows.map Grid.ofRows
private theorem box12112_26_gram231_run0_eq : (box12112_26_gram227_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b872b372b172a194b863b263b1635163b37291729286b276768372838163658253828632)) = box12112_26_gram231_run0 := by decide +kernel

private theorem box12112_26_gram231_run : box12112_26_gram227_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b872b372b172a194b863b263b1635163b37291729286b276768372838163658253828632) = box12112_26_gram231_run0 :=
  box12112_26_gram231_run0_eq

def box12112_26_gram231 : Tree 12 := .close 23 0x51baa1b8a8b5b1a5b563b872b372b172a194b863b263b1635163b37291729286b276768372838163658253828632
private theorem box12112_26_gram231_checked : box12112_26_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram227_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram231_run (by decide +kernel)

def box12112_26_gram227 : Tree 12 := .split 3 0x763265326132 2 8 (-157842868444044) box12112_26_gram228 box12112_26_gram231
private theorem box12112_26_gram227_checked : box12112_26_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram226_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram227_run box12112_26_gram227_left_eq box12112_26_gram227_right_eq box12112_26_gram228_checked box12112_26_gram231_checked

private def box12112_26_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram226_right.bind (run row12112Orientation.signs 32 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b2639172a0529286b376506286527632653261326032))).map Grid.toRows)
private def box12112_26_gram232_run0 : Option (Grid 12) := box12112_26_gram232_run0Rows.map Grid.ofRows
private theorem box12112_26_gram232_run0_eq : (box12112_26_gram226_right.bind (run row12112Orientation.signs 32 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b2639172a0529286b376506286527632653261326032)) = box12112_26_gram232_run0 := by decide +kernel

private def box12112_26_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram232_run0.bind (run row12112Orientation.signs 6 0xa8b5b863b563b263b372b263))).map Grid.toRows)
private def box12112_26_gram232_run32 : Option (Grid 12) := box12112_26_gram232_run32Rows.map Grid.ofRows
private theorem box12112_26_gram232_run32_eq : (box12112_26_gram232_run0.bind (run row12112Orientation.signs 6 0xa8b5b863b563b263b372b263)) = box12112_26_gram232_run32 := by decide +kernel

private theorem box12112_26_gram232_run : box12112_26_gram226_right.bind (run row12112Orientation.signs 38 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b2639172a0529286b376506286527632653261326032) = box12112_26_gram232_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b2639172a0529286b376506286527632653261326032 box12112_26_gram232_run0_eq (box12112_26_gram232_run32_eq)

private def box12112_26_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram232_run32 0 0 2 8 (-157842868444044) false).map Grid.toRows)
private def box12112_26_gram232_left : Option (Grid 12) := box12112_26_gram232_leftRows.map Grid.ofRows
private theorem box12112_26_gram232_left_eq : splitChild? row12112Orientation.signs box12112_26_gram232_run32 0 0 2 8 (-157842868444044) false = box12112_26_gram232_left := by decide +kernel

private def box12112_26_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram232_run32 0 0 2 8 (-157842868444044) true).map Grid.toRows)
private def box12112_26_gram232_right : Option (Grid 12) := box12112_26_gram232_rightRows.map Grid.ofRows
private theorem box12112_26_gram232_right_eq : splitChild? row12112Orientation.signs box12112_26_gram232_run32 0 0 2 8 (-157842868444044) true = box12112_26_gram232_right := by decide +kernel

private def box12112_26_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram232_left.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b563b263b872b372a051a941a15051baa0b8a8b5b1a57285a194b5637563b2635163b063b872b372a17291726532b1327132a0519286a2857285a1947683758372839183b2638163516353825082b37286328032))).map Grid.toRows)
private def box12112_26_gram233_run0 : Option (Grid 12) := box12112_26_gram233_run0Rows.map Grid.ofRows
private theorem box12112_26_gram233_run0_eq : (box12112_26_gram232_left.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b563b263b872b372a051a941a15051baa0b8a8b5b1a57285a194b5637563b2635163b063b872b372a17291726532b1327132a0519286a2857285a1947683758372839183b2638163516353825082b37286328032)) = box12112_26_gram233_run0 := by decide +kernel

private def box12112_26_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram233_run0.bind (run row12112Orientation.signs 21 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b563b263b872b372a051a941a15051baa0b8a8b5))).map Grid.toRows)
private def box12112_26_gram233_run32 : Option (Grid 12) := box12112_26_gram233_run32Rows.map Grid.ofRows
private theorem box12112_26_gram233_run32_eq : (box12112_26_gram233_run0.bind (run row12112Orientation.signs 21 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b563b263b872b372a051a941a15051baa0b8a8b5)) = box12112_26_gram233_run32 := by decide +kernel

private theorem box12112_26_gram233_run : box12112_26_gram232_left.bind (run row12112Orientation.signs 53 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b563b263b872b372a051a941a15051baa0b8a8b5b1a57285a194b5637563b2635163b063b872b372a17291726532b1327132a0519286a2857285a1947683758372839183b2638163516353825082b37286328032) = box12112_26_gram233_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b563b263b872b372a051a941a15051baa0b8a8b5b1a57285a194b5637563b2635163b063b872b372a17291726532b1327132a0519286a2857285a1947683758372839183b2638163516353825082b37286328032 box12112_26_gram233_run0_eq (box12112_26_gram233_run32_eq)

def box12112_26_gram233 : Tree 12 := .close 53 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b563b263b872b372a051a941a15051baa0b8a8b5b1a57285a194b5637563b2635163b063b872b372a17291726532b1327132a0519286a2857285a1947683758372839183b2638163516353825082b37286328032
private theorem box12112_26_gram233_checked : box12112_26_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram232_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram233_run (by decide +kernel)

private def box12112_26_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram232_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b5635163b872b372b172917292867283816353828632))).map Grid.toRows)
private def box12112_26_gram234_run0 : Option (Grid 12) := box12112_26_gram234_run0Rows.map Grid.ofRows
private theorem box12112_26_gram234_run0_eq : (box12112_26_gram232_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b5635163b872b372b172917292867283816353828632)) = box12112_26_gram234_run0 := by decide +kernel

private theorem box12112_26_gram234_run : box12112_26_gram232_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b5635163b872b372b172917292867283816353828632) = box12112_26_gram234_run0 :=
  box12112_26_gram234_run0_eq

def box12112_26_gram234 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5a194b5635163b872b372b172917292867283816353828632
private theorem box12112_26_gram234_checked : box12112_26_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram232_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram234_run (by decide +kernel)

def box12112_26_gram232 : Tree 12 := .split 38 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b2639172a0529286b376506286527632653261326032 2 8 (-157842868444044) box12112_26_gram233 box12112_26_gram234
private theorem box12112_26_gram232_checked : box12112_26_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram226_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram232_run box12112_26_gram232_left_eq box12112_26_gram232_right_eq box12112_26_gram233_checked box12112_26_gram234_checked

def box12112_26_gram226 : Tree 12 := .split 7 0x7285753271327283865286322130 3 6 (-21164083243294) box12112_26_gram227 box12112_26_gram232
private theorem box12112_26_gram226_checked : box12112_26_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram225_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram226_run box12112_26_gram226_left_eq box12112_26_gram226_right_eq box12112_26_gram227_checked box12112_26_gram232_checked

private def box12112_26_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram225_right.bind (run row12112Orientation.signs 32 0x6194648186908692906284919271907161977285978391837183936276327532703292718196928672857283918393628652815286327532653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_26_gram235_run0 : Option (Grid 12) := box12112_26_gram235_run0Rows.map Grid.ofRows
private theorem box12112_26_gram235_run0_eq : (box12112_26_gram225_right.bind (run row12112Orientation.signs 32 0x6194648186908692906284919271907161977285978391837183936276327532703292718196928672857283918393628652815286327532653281327132613251328032603292712130)) = box12112_26_gram235_run0 := by decide +kernel

private def box12112_26_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram235_run0.bind (run row12112Orientation.signs 5 0x61946481869086929062))).map Grid.toRows)
private def box12112_26_gram235_run32 : Option (Grid 12) := box12112_26_gram235_run32Rows.map Grid.ofRows
private theorem box12112_26_gram235_run32_eq : (box12112_26_gram235_run0.bind (run row12112Orientation.signs 5 0x61946481869086929062)) = box12112_26_gram235_run32 := by decide +kernel

private theorem box12112_26_gram235_run : box12112_26_gram225_right.bind (run row12112Orientation.signs 37 0x6194648186908692906284919271907161977285978391837183936276327532703292718196928672857283918393628652815286327532653281327132613251328032603292712130) = box12112_26_gram235_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x6194648186908692906284919271907161977285978391837183936276327532703292718196928672857283918393628652815286327532653281327132613251328032603292712130 box12112_26_gram235_run0_eq (box12112_26_gram235_run32_eq)

def box12112_26_gram235 : Tree 12 := .close 37 0x6194648186908692906284919271907161977285978391837183936276327532703292718196928672857283918393628652815286327532653281327132613251328032603292712130
private theorem box12112_26_gram235_checked : box12112_26_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram225_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram235_run (by decide +kernel)

def box12112_26_gram225 : Tree 12 := .split 4 0x7285753272857532 2 3 (33943101999207) box12112_26_gram226 box12112_26_gram235
private theorem box12112_26_gram225_checked : box12112_26_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram224_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram225_run box12112_26_gram225_left_eq box12112_26_gram225_right_eq box12112_26_gram226_checked box12112_26_gram235_checked

private def box12112_26_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram224_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b173b276763272838652))).map Grid.toRows)
private def box12112_26_gram236_run0 : Option (Grid 12) := box12112_26_gram236_run0Rows.map Grid.ofRows
private theorem box12112_26_gram236_run0_eq : (box12112_26_gram224_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b173b276763272838652)) = box12112_26_gram236_run0 := by decide +kernel

private theorem box12112_26_gram236_run : box12112_26_gram224_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b173b276763272838652) = box12112_26_gram236_run0 :=
  box12112_26_gram236_run0_eq

private def box12112_26_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram236_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram236_left : Option (Grid 12) := box12112_26_gram236_leftRows.map Grid.ofRows
private theorem box12112_26_gram236_left_eq : splitChild? row12112Orientation.signs box12112_26_gram236_run0 0 0 2 3 (33943101999207) false = box12112_26_gram236_left := by decide +kernel

private def box12112_26_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram236_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram236_right : Option (Grid 12) := box12112_26_gram236_rightRows.map Grid.ofRows
private theorem box12112_26_gram236_right_eq : splitChild? row12112Orientation.signs box12112_26_gram236_run0 0 0 2 3 (33943101999207) true = box12112_26_gram236_right := by decide +kernel

private def box12112_26_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram236_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b832b432b1324251431054bab372b532b4324251405154bab563b2635163b372653242107283b26381635382b3728632613250322130))).map Grid.toRows)
private def box12112_26_gram237_run0 : Option (Grid 12) := box12112_26_gram237_run0Rows.map Grid.ofRows
private theorem box12112_26_gram237_run0_eq : (box12112_26_gram236_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b832b432b1324251431054bab372b532b4324251405154bab563b2635163b372653242107283b26381635382b3728632613250322130)) = box12112_26_gram237_run0 := by decide +kernel

private theorem box12112_26_gram237_run : box12112_26_gram236_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b832b432b1324251431054bab372b532b4324251405154bab563b2635163b372653242107283b26381635382b3728632613250322130) = box12112_26_gram237_run0 :=
  box12112_26_gram237_run0_eq

def box12112_26_gram237 : Tree 12 := .close 32 0x51baa1b8a8b5b1a4a154b832b432b1324251431054bab372b532b4324251405154bab563b2635163b372653242107283b26381635382b3728632613250322130
private theorem box12112_26_gram237_checked : box12112_26_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram236_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram237_run (by decide +kernel)

private def box12112_26_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram236_right.bind (run row12112Orientation.signs 16 0xb231b1a5a194b563b263b37291726532513292867283b2635382b37286322130))).map Grid.toRows)
private def box12112_26_gram238_run0 : Option (Grid 12) := box12112_26_gram238_run0Rows.map Grid.ofRows
private theorem box12112_26_gram238_run0_eq : (box12112_26_gram236_right.bind (run row12112Orientation.signs 16 0xb231b1a5a194b563b263b37291726532513292867283b2635382b37286322130)) = box12112_26_gram238_run0 := by decide +kernel

private theorem box12112_26_gram238_run : box12112_26_gram236_right.bind (run row12112Orientation.signs 16 0xb231b1a5a194b563b263b37291726532513292867283b2635382b37286322130) = box12112_26_gram238_run0 :=
  box12112_26_gram238_run0_eq

def box12112_26_gram238 : Tree 12 := .close 16 0xb231b1a5a194b563b263b37291726532513292867283b2635382b37286322130
private theorem box12112_26_gram238_checked : box12112_26_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram236_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram238_run (by decide +kernel)

def box12112_26_gram236 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b372b173b276763272838652 2 3 (33943101999207) box12112_26_gram237 box12112_26_gram238
private theorem box12112_26_gram236_checked : box12112_26_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram224_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram236_run box12112_26_gram236_left_eq box12112_26_gram236_right_eq box12112_26_gram237_checked box12112_26_gram238_checked

def box12112_26_gram224 : Tree 12 := .split 3 0x756372636532 2 8 (-152183712950926) box12112_26_gram225 box12112_26_gram236
private theorem box12112_26_gram224_checked : box12112_26_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram223_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram224_run box12112_26_gram224_left_eq box12112_26_gram224_right_eq box12112_26_gram225_checked box12112_26_gram236_checked

private def box12112_26_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram223_right.bind (run row12112Orientation.signs 4 0x7285756386526532))).map Grid.toRows)
private def box12112_26_gram239_run0 : Option (Grid 12) := box12112_26_gram239_run0Rows.map Grid.ofRows
private theorem box12112_26_gram239_run0_eq : (box12112_26_gram223_right.bind (run row12112Orientation.signs 4 0x7285756386526532)) = box12112_26_gram239_run0 := by decide +kernel

private theorem box12112_26_gram239_run : box12112_26_gram223_right.bind (run row12112Orientation.signs 4 0x7285756386526532) = box12112_26_gram239_run0 :=
  box12112_26_gram239_run0_eq

private def box12112_26_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram239_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram239_left : Option (Grid 12) := box12112_26_gram239_leftRows.map Grid.ofRows
private theorem box12112_26_gram239_left_eq : splitChild? row12112Orientation.signs box12112_26_gram239_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram239_left := by decide +kernel

private def box12112_26_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram239_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram239_right : Option (Grid 12) := box12112_26_gram239_rightRows.map Grid.ofRows
private theorem box12112_26_gram239_right_eq : splitChild? row12112Orientation.signs box12112_26_gram239_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram239_right := by decide +kernel

private def box12112_26_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram239_left.bind (run row12112Orientation.signs 7 0x9172713272857532928672838632))).map Grid.toRows)
private def box12112_26_gram240_run0 : Option (Grid 12) := box12112_26_gram240_run0Rows.map Grid.ofRows
private theorem box12112_26_gram240_run0_eq : (box12112_26_gram239_left.bind (run row12112Orientation.signs 7 0x9172713272857532928672838632)) = box12112_26_gram240_run0 := by decide +kernel

private theorem box12112_26_gram240_run : box12112_26_gram239_left.bind (run row12112Orientation.signs 7 0x9172713272857532928672838632) = box12112_26_gram240_run0 :=
  box12112_26_gram240_run0_eq

private def box12112_26_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram240_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram240_left : Option (Grid 12) := box12112_26_gram240_leftRows.map Grid.ofRows
private theorem box12112_26_gram240_left_eq : splitChild? row12112Orientation.signs box12112_26_gram240_run0 0 0 2 3 (33943101999207) false = box12112_26_gram240_left := by decide +kernel

private def box12112_26_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram240_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram240_right : Option (Grid 12) := box12112_26_gram240_rightRows.map Grid.ofRows
private theorem box12112_26_gram240_right_eq : splitChild? row12112Orientation.signs box12112_26_gram240_run0 0 0 2 3 (33943101999207) true = box12112_26_gram240_right := by decide +kernel

private def box12112_26_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram240_left.bind (run row12112Orientation.signs 5 0xb3767632b16572832130))).map Grid.toRows)
private def box12112_26_gram241_run0 : Option (Grid 12) := box12112_26_gram241_run0Rows.map Grid.ofRows
private theorem box12112_26_gram241_run0_eq : (box12112_26_gram240_left.bind (run row12112Orientation.signs 5 0xb3767632b16572832130)) = box12112_26_gram241_run0 := by decide +kernel

private theorem box12112_26_gram241_run : box12112_26_gram240_left.bind (run row12112Orientation.signs 5 0xb3767632b16572832130) = box12112_26_gram241_run0 :=
  box12112_26_gram241_run0_eq

private def box12112_26_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram241_run0 0 0 3 6 (-9372321647120) false).map Grid.toRows)
private def box12112_26_gram241_left : Option (Grid 12) := box12112_26_gram241_leftRows.map Grid.ofRows
private theorem box12112_26_gram241_left_eq : splitChild? row12112Orientation.signs box12112_26_gram241_run0 0 0 3 6 (-9372321647120) false = box12112_26_gram241_left := by decide +kernel

private def box12112_26_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram241_run0 0 0 3 6 (-9372321647120) true).map Grid.toRows)
private def box12112_26_gram241_right : Option (Grid 12) := box12112_26_gram241_rightRows.map Grid.ofRows
private theorem box12112_26_gram241_right_eq : splitChild? row12112Orientation.signs box12112_26_gram241_run0 0 0 3 6 (-9372321647120) true = box12112_26_gram241_right := by decide +kernel

private def box12112_26_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram241_left.bind (run row12112Orientation.signs 20 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26365326132))).map Grid.toRows)
private def box12112_26_gram242_run0 : Option (Grid 12) := box12112_26_gram242_run0Rows.map Grid.ofRows
private theorem box12112_26_gram242_run0_eq : (box12112_26_gram241_left.bind (run row12112Orientation.signs 20 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26365326132)) = box12112_26_gram242_run0 := by decide +kernel

private theorem box12112_26_gram242_run : box12112_26_gram241_left.bind (run row12112Orientation.signs 20 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26365326132) = box12112_26_gram242_run0 :=
  box12112_26_gram242_run0_eq

private def box12112_26_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram242_run0 0 0 2 8 (-157842868444044) false).map Grid.toRows)
private def box12112_26_gram242_left : Option (Grid 12) := box12112_26_gram242_leftRows.map Grid.ofRows
private theorem box12112_26_gram242_left_eq : splitChild? row12112Orientation.signs box12112_26_gram242_run0 0 0 2 8 (-157842868444044) false = box12112_26_gram242_left := by decide +kernel

private def box12112_26_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram242_run0 0 0 2 8 (-157842868444044) true).map Grid.toRows)
private def box12112_26_gram242_right : Option (Grid 12) := box12112_26_gram242_rightRows.map Grid.ofRows
private theorem box12112_26_gram242_right_eq : splitChild? row12112Orientation.signs box12112_26_gram242_run0 0 0 2 8 (-157842868444044) true = box12112_26_gram242_right := by decide +kernel

private def box12112_26_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram242_left.bind (run row12112Orientation.signs 27 0xb1a5b563b372b13251bab1a57285a194b5637563b2635163b372a17291727632653271329286a285728575837283538286528632b132))).map Grid.toRows)
private def box12112_26_gram243_run0 : Option (Grid 12) := box12112_26_gram243_run0Rows.map Grid.ofRows
private theorem box12112_26_gram243_run0_eq : (box12112_26_gram242_left.bind (run row12112Orientation.signs 27 0xb1a5b563b372b13251bab1a57285a194b5637563b2635163b372a17291727632653271329286a285728575837283538286528632b132)) = box12112_26_gram243_run0 := by decide +kernel

private theorem box12112_26_gram243_run : box12112_26_gram242_left.bind (run row12112Orientation.signs 27 0xb1a5b563b372b13251bab1a57285a194b5637563b2635163b372a17291727632653271329286a285728575837283538286528632b132) = box12112_26_gram243_run0 :=
  box12112_26_gram243_run0_eq

def box12112_26_gram243 : Tree 12 := .close 27 0xb1a5b563b372b13251bab1a57285a194b5637563b2635163b372a17291727632653271329286a285728575837283538286528632b132
private theorem box12112_26_gram243_checked : box12112_26_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram242_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram243_run (by decide +kernel)

private def box12112_26_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram242_right.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5a194b863b563b372b172917292867283816351638632))).map Grid.toRows)
private def box12112_26_gram244_run0 : Option (Grid 12) := box12112_26_gram244_run0Rows.map Grid.ofRows
private theorem box12112_26_gram244_run0_eq : (box12112_26_gram242_right.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5a194b863b563b372b172917292867283816351638632)) = box12112_26_gram244_run0 := by decide +kernel

private theorem box12112_26_gram244_run : box12112_26_gram242_right.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5a194b863b563b372b172917292867283816351638632) = box12112_26_gram244_run0 :=
  box12112_26_gram244_run0_eq

def box12112_26_gram244 : Tree 12 := .close 15 0x51baa1b8a8b5b1a5a194b863b563b372b172917292867283816351638632
private theorem box12112_26_gram244_checked : box12112_26_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram242_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram244_run (by decide +kernel)

def box12112_26_gram242 : Tree 12 := .split 20 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26365326132 2 8 (-157842868444044) box12112_26_gram243 box12112_26_gram244
private theorem box12112_26_gram242_checked : box12112_26_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram241_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram242_run box12112_26_gram242_left_eq box12112_26_gram242_right_eq box12112_26_gram243_checked box12112_26_gram244_checked

private def box12112_26_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram241_right.bind (run row12112Orientation.signs 19 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b26350628652653261326032))).map Grid.toRows)
private def box12112_26_gram245_run0 : Option (Grid 12) := box12112_26_gram245_run0Rows.map Grid.ofRows
private theorem box12112_26_gram245_run0_eq : (box12112_26_gram241_right.bind (run row12112Orientation.signs 19 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b26350628652653261326032)) = box12112_26_gram245_run0 := by decide +kernel

private theorem box12112_26_gram245_run : box12112_26_gram241_right.bind (run row12112Orientation.signs 19 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b26350628652653261326032) = box12112_26_gram245_run0 :=
  box12112_26_gram245_run0_eq

private def box12112_26_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram245_run0 0 0 2 8 (-157842868444044) false).map Grid.toRows)
private def box12112_26_gram245_left : Option (Grid 12) := box12112_26_gram245_leftRows.map Grid.ofRows
private theorem box12112_26_gram245_left_eq : splitChild? row12112Orientation.signs box12112_26_gram245_run0 0 0 2 8 (-157842868444044) false = box12112_26_gram245_left := by decide +kernel

private def box12112_26_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram245_run0 0 0 2 8 (-157842868444044) true).map Grid.toRows)
private def box12112_26_gram245_right : Option (Grid 12) := box12112_26_gram245_rightRows.map Grid.ofRows
private theorem box12112_26_gram245_right_eq : splitChild? row12112Orientation.signs box12112_26_gram245_run0 0 0 2 8 (-157842868444044) true = box12112_26_gram245_right := by decide +kernel

private def box12112_26_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram245_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1327132a150a0b89286a8b57285a08575837283b563b26381635163b06353825082b372b83286328032))).map Grid.toRows)
private def box12112_26_gram246_run0 : Option (Grid 12) := box12112_26_gram246_run0Rows.map Grid.ofRows
private theorem box12112_26_gram246_run0_eq : (box12112_26_gram245_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1327132a150a0b89286a8b57285a08575837283b563b26381635163b06353825082b372b83286328032)) = box12112_26_gram246_run0 := by decide +kernel

private theorem box12112_26_gram246_run : box12112_26_gram245_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1327132a150a0b89286a8b57285a08575837283b563b26381635163b06353825082b372b83286328032) = box12112_26_gram246_run0 :=
  box12112_26_gram246_run0_eq

def box12112_26_gram246 : Tree 12 := .close 32 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1327132a150a0b89286a8b57285a08575837283b563b26381635163b06353825082b372b83286328032
private theorem box12112_26_gram246_checked : box12112_26_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram245_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram246_run (by decide +kernel)

private def box12112_26_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram245_right.bind (run row12112Orientation.signs 14 0x31b6b1a5a194b563b1635163b372b172917265329286728353828632))).map Grid.toRows)
private def box12112_26_gram247_run0 : Option (Grid 12) := box12112_26_gram247_run0Rows.map Grid.ofRows
private theorem box12112_26_gram247_run0_eq : (box12112_26_gram245_right.bind (run row12112Orientation.signs 14 0x31b6b1a5a194b563b1635163b372b172917265329286728353828632)) = box12112_26_gram247_run0 := by decide +kernel

private theorem box12112_26_gram247_run : box12112_26_gram245_right.bind (run row12112Orientation.signs 14 0x31b6b1a5a194b563b1635163b372b172917265329286728353828632) = box12112_26_gram247_run0 :=
  box12112_26_gram247_run0_eq

def box12112_26_gram247 : Tree 12 := .close 14 0x31b6b1a5a194b563b1635163b372b172917265329286728353828632
private theorem box12112_26_gram247_checked : box12112_26_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram245_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram247_run (by decide +kernel)

def box12112_26_gram245 : Tree 12 := .split 19 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b26350628652653261326032 2 8 (-157842868444044) box12112_26_gram246 box12112_26_gram247
private theorem box12112_26_gram245_checked : box12112_26_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram241_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram245_run box12112_26_gram245_left_eq box12112_26_gram245_right_eq box12112_26_gram246_checked box12112_26_gram247_checked

def box12112_26_gram241 : Tree 12 := .split 5 0xb3767632b16572832130 3 6 (-9372321647120) box12112_26_gram242 box12112_26_gram245
private theorem box12112_26_gram241_checked : box12112_26_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram240_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram241_run box12112_26_gram241_left_eq box12112_26_gram241_right_eq box12112_26_gram242_checked box12112_26_gram245_checked

private def box12112_26_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram240_right.bind (run row12112Orientation.signs 29 0x94619164643242814321429681966194648184904081907170328491819692869086918393629062815286328132613251328032603292712130))).map Grid.toRows)
private def box12112_26_gram248_run0 : Option (Grid 12) := box12112_26_gram248_run0Rows.map Grid.ofRows
private theorem box12112_26_gram248_run0_eq : (box12112_26_gram240_right.bind (run row12112Orientation.signs 29 0x94619164643242814321429681966194648184904081907170328491819692869086918393629062815286328132613251328032603292712130)) = box12112_26_gram248_run0 := by decide +kernel

private theorem box12112_26_gram248_run : box12112_26_gram240_right.bind (run row12112Orientation.signs 29 0x94619164643242814321429681966194648184904081907170328491819692869086918393629062815286328132613251328032603292712130) = box12112_26_gram248_run0 :=
  box12112_26_gram248_run0_eq

def box12112_26_gram248 : Tree 12 := .close 29 0x94619164643242814321429681966194648184904081907170328491819692869086918393629062815286328132613251328032603292712130
private theorem box12112_26_gram248_checked : box12112_26_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram240_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram248_run (by decide +kernel)

def box12112_26_gram240 : Tree 12 := .split 7 0x9172713272857532928672838632 2 3 (33943101999207) box12112_26_gram241 box12112_26_gram248
private theorem box12112_26_gram240_checked : box12112_26_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram239_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram240_run box12112_26_gram240_left_eq box12112_26_gram240_right_eq box12112_26_gram241_checked box12112_26_gram248_checked

private def box12112_26_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram239_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b173b263b372b276763272838652))).map Grid.toRows)
private def box12112_26_gram249_run0 : Option (Grid 12) := box12112_26_gram249_run0Rows.map Grid.ofRows
private theorem box12112_26_gram249_run0_eq : (box12112_26_gram239_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b173b263b372b276763272838652)) = box12112_26_gram249_run0 := by decide +kernel

private theorem box12112_26_gram249_run : box12112_26_gram239_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b173b263b372b276763272838652) = box12112_26_gram249_run0 :=
  box12112_26_gram249_run0_eq

private def box12112_26_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram249_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram249_left : Option (Grid 12) := box12112_26_gram249_leftRows.map Grid.ofRows
private theorem box12112_26_gram249_left_eq : splitChild? row12112Orientation.signs box12112_26_gram249_run0 0 0 2 3 (33943101999207) false = box12112_26_gram249_left := by decide +kernel

private def box12112_26_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram249_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram249_right : Option (Grid 12) := box12112_26_gram249_rightRows.map Grid.ofRows
private theorem box12112_26_gram249_right_eq : splitChild? row12112Orientation.signs box12112_26_gram249_run0 0 0 2 3 (33943101999207) true = box12112_26_gram249_right := by decide +kernel

private def box12112_26_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram249_left.bind (run row12112Orientation.signs 30 0x51baa1b8b1a4a152b432b13242514310a2b8a8b5b873b563b263b372b8324051421054ba7283b563b263816351635382b37286326532613250322130))).map Grid.toRows)
private def box12112_26_gram250_run0 : Option (Grid 12) := box12112_26_gram250_run0Rows.map Grid.ofRows
private theorem box12112_26_gram250_run0_eq : (box12112_26_gram249_left.bind (run row12112Orientation.signs 30 0x51baa1b8b1a4a152b432b13242514310a2b8a8b5b873b563b263b372b8324051421054ba7283b563b263816351635382b37286326532613250322130)) = box12112_26_gram250_run0 := by decide +kernel

private theorem box12112_26_gram250_run : box12112_26_gram249_left.bind (run row12112Orientation.signs 30 0x51baa1b8b1a4a152b432b13242514310a2b8a8b5b873b563b263b372b8324051421054ba7283b563b263816351635382b37286326532613250322130) = box12112_26_gram250_run0 :=
  box12112_26_gram250_run0_eq

def box12112_26_gram250 : Tree 12 := .close 30 0x51baa1b8b1a4a152b432b13242514310a2b8a8b5b873b563b263b372b8324051421054ba7283b563b263816351635382b37286326532613250322130
private theorem box12112_26_gram250_checked : box12112_26_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram249_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram250_run (by decide +kernel)

private def box12112_26_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram249_right.bind (run row12112Orientation.signs 22 0xb1a5a1949183b563b37293626532b13251329271928672839183b2635382b372936286328132713292712130))).map Grid.toRows)
private def box12112_26_gram251_run0 : Option (Grid 12) := box12112_26_gram251_run0Rows.map Grid.ofRows
private theorem box12112_26_gram251_run0_eq : (box12112_26_gram249_right.bind (run row12112Orientation.signs 22 0xb1a5a1949183b563b37293626532b13251329271928672839183b2635382b372936286328132713292712130)) = box12112_26_gram251_run0 := by decide +kernel

private theorem box12112_26_gram251_run : box12112_26_gram249_right.bind (run row12112Orientation.signs 22 0xb1a5a1949183b563b37293626532b13251329271928672839183b2635382b372936286328132713292712130) = box12112_26_gram251_run0 :=
  box12112_26_gram251_run0_eq

def box12112_26_gram251 : Tree 12 := .close 22 0xb1a5a1949183b563b37293626532b13251329271928672839183b2635382b372936286328132713292712130
private theorem box12112_26_gram251_checked : box12112_26_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram249_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram251_run (by decide +kernel)

def box12112_26_gram249 : Tree 12 := .split 11 0xb263b372b263b372b173b263b372b276763272838652 2 3 (33943101999207) box12112_26_gram250 box12112_26_gram251
private theorem box12112_26_gram249_checked : box12112_26_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram239_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram249_run box12112_26_gram249_left_eq box12112_26_gram249_right_eq box12112_26_gram250_checked box12112_26_gram251_checked

def box12112_26_gram239 : Tree 12 := .split 4 0x7285756386526532 2 8 (-152183712950926) box12112_26_gram240 box12112_26_gram249
private theorem box12112_26_gram239_checked : box12112_26_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram223_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram239_run box12112_26_gram239_left_eq box12112_26_gram239_right_eq box12112_26_gram240_checked box12112_26_gram249_checked

def box12112_26_gram223 : Tree 12 := .split 3 0x763272832130 3 6 (-15268202445207) box12112_26_gram224 box12112_26_gram239
private theorem box12112_26_gram223_checked : box12112_26_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram222_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram223_run box12112_26_gram223_left_eq box12112_26_gram223_right_eq box12112_26_gram224_checked box12112_26_gram239_checked

private def box12112_26_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram222_right.bind (run row12112Orientation.signs 8 0x92717532713272857521728351322130))).map Grid.toRows)
private def box12112_26_gram252_run0 : Option (Grid 12) := box12112_26_gram252_run0Rows.map Grid.ofRows
private theorem box12112_26_gram252_run0_eq : (box12112_26_gram222_right.bind (run row12112Orientation.signs 8 0x92717532713272857521728351322130)) = box12112_26_gram252_run0 := by decide +kernel

private theorem box12112_26_gram252_run : box12112_26_gram222_right.bind (run row12112Orientation.signs 8 0x92717532713272857521728351322130) = box12112_26_gram252_run0 :=
  box12112_26_gram252_run0_eq

private def box12112_26_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram252_run0 0 0 3 6 (-15268202445207) false).map Grid.toRows)
private def box12112_26_gram252_left : Option (Grid 12) := box12112_26_gram252_leftRows.map Grid.ofRows
private theorem box12112_26_gram252_left_eq : splitChild? row12112Orientation.signs box12112_26_gram252_run0 0 0 3 6 (-15268202445207) false = box12112_26_gram252_left := by decide +kernel

private def box12112_26_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram252_run0 0 0 3 6 (-15268202445207) true).map Grid.toRows)
private def box12112_26_gram252_right : Option (Grid 12) := box12112_26_gram252_rightRows.map Grid.ofRows
private theorem box12112_26_gram252_right_eq : splitChild? row12112Orientation.signs box12112_26_gram252_run0 0 0 3 6 (-15268202445207) true = box12112_26_gram252_right := by decide +kernel

private def box12112_26_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram252_left.bind (run row12112Orientation.signs 4 0x8673936286326132))).map Grid.toRows)
private def box12112_26_gram253_run0 : Option (Grid 12) := box12112_26_gram253_run0Rows.map Grid.ofRows
private theorem box12112_26_gram253_run0_eq : (box12112_26_gram252_left.bind (run row12112Orientation.signs 4 0x8673936286326132)) = box12112_26_gram253_run0 := by decide +kernel

private theorem box12112_26_gram253_run : box12112_26_gram252_left.bind (run row12112Orientation.signs 4 0x8673936286326132) = box12112_26_gram253_run0 :=
  box12112_26_gram253_run0_eq

private def box12112_26_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram253_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram253_left : Option (Grid 12) := box12112_26_gram253_leftRows.map Grid.ofRows
private theorem box12112_26_gram253_left_eq : splitChild? row12112Orientation.signs box12112_26_gram253_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram253_left := by decide +kernel

private def box12112_26_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram253_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram253_right : Option (Grid 12) := box12112_26_gram253_rightRows.map Grid.ofRows
private theorem box12112_26_gram253_right_eq : splitChild? row12112Orientation.signs box12112_26_gram253_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram253_right := by decide +kernel

private def box12112_26_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram253_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132))).map Grid.toRows)
private def box12112_26_gram254_run0 : Option (Grid 12) := box12112_26_gram254_run0Rows.map Grid.ofRows
private theorem box12112_26_gram254_run0_eq : (box12112_26_gram253_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132)) = box12112_26_gram254_run0 := by decide +kernel

private theorem box12112_26_gram254_run : box12112_26_gram253_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132) = box12112_26_gram254_run0 :=
  box12112_26_gram254_run0_eq

def box12112_26_gram254 : Tree 12 := .close 6 0x619881969183815286328132
private theorem box12112_26_gram254_checked : box12112_26_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram253_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram254_run (by decide +kernel)

private def box12112_26_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram253_right.bind (run row12112Orientation.signs 5 0x71329286728591838132))).map Grid.toRows)
private def box12112_26_gram255_run0 : Option (Grid 12) := box12112_26_gram255_run0Rows.map Grid.ofRows
private theorem box12112_26_gram255_run0_eq : (box12112_26_gram253_right.bind (run row12112Orientation.signs 5 0x71329286728591838132)) = box12112_26_gram255_run0 := by decide +kernel

private theorem box12112_26_gram255_run : box12112_26_gram253_right.bind (run row12112Orientation.signs 5 0x71329286728591838132) = box12112_26_gram255_run0 :=
  box12112_26_gram255_run0_eq

private def box12112_26_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram255_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram255_left : Option (Grid 12) := box12112_26_gram255_leftRows.map Grid.ofRows
private theorem box12112_26_gram255_left_eq : splitChild? row12112Orientation.signs box12112_26_gram255_run0 0 0 2 3 (46464721792967) false = box12112_26_gram255_left := by decide +kernel

private def box12112_26_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram255_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram255_right : Option (Grid 12) := box12112_26_gram255_rightRows.map Grid.ofRows
private theorem box12112_26_gram255_right_eq : splitChild? row12112Orientation.signs box12112_26_gram255_run0 0 0 2 3 (46464721792967) true = box12112_26_gram255_right := by decide +kernel

private def box12112_26_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram255_left.bind (run row12112Orientation.signs 27 0x619464818690648090628052503284919271907181969286918370639362906250628652815276326532813271326132603292712130))).map Grid.toRows)
private def box12112_26_gram256_run0 : Option (Grid 12) := box12112_26_gram256_run0Rows.map Grid.ofRows
private theorem box12112_26_gram256_run0_eq : (box12112_26_gram255_left.bind (run row12112Orientation.signs 27 0x619464818690648090628052503284919271907181969286918370639362906250628652815276326532813271326132603292712130)) = box12112_26_gram256_run0 := by decide +kernel

private theorem box12112_26_gram256_run : box12112_26_gram255_left.bind (run row12112Orientation.signs 27 0x619464818690648090628052503284919271907181969286918370639362906250628652815276326532813271326132603292712130) = box12112_26_gram256_run0 :=
  box12112_26_gram256_run0_eq

def box12112_26_gram256 : Tree 12 := .close 27 0x619464818690648090628052503284919271907181969286918370639362906250628652815276326532813271326132603292712130
private theorem box12112_26_gram256_checked : box12112_26_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram255_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram256_run (by decide +kernel)

private def box12112_26_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram255_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_26_gram257_run0 : Option (Grid 12) := box12112_26_gram257_run0Rows.map Grid.ofRows
private theorem box12112_26_gram257_run0_eq : (box12112_26_gram255_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_26_gram257_run0 := by decide +kernel

private theorem box12112_26_gram257_run : box12112_26_gram255_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_26_gram257_run0 :=
  box12112_26_gram257_run0_eq

def box12112_26_gram257 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_26_gram257_checked : box12112_26_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram255_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram257_run (by decide +kernel)

def box12112_26_gram255 : Tree 12 := .split 5 0x71329286728591838132 2 3 (46464721792967) box12112_26_gram256 box12112_26_gram257
private theorem box12112_26_gram255_checked : box12112_26_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram253_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram255_run box12112_26_gram255_left_eq box12112_26_gram255_right_eq box12112_26_gram256_checked box12112_26_gram257_checked

def box12112_26_gram253 : Tree 12 := .split 4 0x8673936286326132 2 8 (-152183712950926) box12112_26_gram254 box12112_26_gram255
private theorem box12112_26_gram253_checked : box12112_26_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram252_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram253_run box12112_26_gram253_left_eq box12112_26_gram253_right_eq box12112_26_gram254_checked box12112_26_gram255_checked

private def box12112_26_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram252_right.bind (run row12112Orientation.signs 3 0x867393626132))).map Grid.toRows)
private def box12112_26_gram258_run0 : Option (Grid 12) := box12112_26_gram258_run0Rows.map Grid.ofRows
private theorem box12112_26_gram258_run0_eq : (box12112_26_gram252_right.bind (run row12112Orientation.signs 3 0x867393626132)) = box12112_26_gram258_run0 := by decide +kernel

private theorem box12112_26_gram258_run : box12112_26_gram252_right.bind (run row12112Orientation.signs 3 0x867393626132) = box12112_26_gram258_run0 :=
  box12112_26_gram258_run0_eq

private def box12112_26_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram258_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram258_left : Option (Grid 12) := box12112_26_gram258_leftRows.map Grid.ofRows
private theorem box12112_26_gram258_left_eq : splitChild? row12112Orientation.signs box12112_26_gram258_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram258_left := by decide +kernel

private def box12112_26_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram258_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram258_right : Option (Grid 12) := box12112_26_gram258_rightRows.map Grid.ofRows
private theorem box12112_26_gram258_right_eq : splitChild? row12112Orientation.signs box12112_26_gram258_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram258_right := by decide +kernel

private def box12112_26_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram258_left.bind (run row12112Orientation.signs 7 0x3261619881969183815286328132))).map Grid.toRows)
private def box12112_26_gram259_run0 : Option (Grid 12) := box12112_26_gram259_run0Rows.map Grid.ofRows
private theorem box12112_26_gram259_run0_eq : (box12112_26_gram258_left.bind (run row12112Orientation.signs 7 0x3261619881969183815286328132)) = box12112_26_gram259_run0 := by decide +kernel

private theorem box12112_26_gram259_run : box12112_26_gram258_left.bind (run row12112Orientation.signs 7 0x3261619881969183815286328132) = box12112_26_gram259_run0 :=
  box12112_26_gram259_run0_eq

def box12112_26_gram259 : Tree 12 := .close 7 0x3261619881969183815286328132
private theorem box12112_26_gram259_checked : box12112_26_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram258_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram259_run (by decide +kernel)

private theorem box12112_26_gram260_run : box12112_26_gram258_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram258_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram258_right

private def box12112_26_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram258_right 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram260_left : Option (Grid 12) := box12112_26_gram260_leftRows.map Grid.ofRows
private theorem box12112_26_gram260_left_eq : splitChild? row12112Orientation.signs box12112_26_gram258_right 0 0 2 3 (46464721792967) false = box12112_26_gram260_left := by decide +kernel

private def box12112_26_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram258_right 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram260_right : Option (Grid 12) := box12112_26_gram260_rightRows.map Grid.ofRows
private theorem box12112_26_gram260_right_eq : splitChild? row12112Orientation.signs box12112_26_gram258_right 0 0 2 3 (46464721792967) true = box12112_26_gram260_right := by decide +kernel

private def box12112_26_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram260_left.bind (run row12112Orientation.signs 31 0x6194648184906480849140819071403181969183936284914391927191839362906271329286865281528632653281326132513280327032603292712130))).map Grid.toRows)
private def box12112_26_gram261_run0 : Option (Grid 12) := box12112_26_gram261_run0Rows.map Grid.ofRows
private theorem box12112_26_gram261_run0_eq : (box12112_26_gram260_left.bind (run row12112Orientation.signs 31 0x6194648184906480849140819071403181969183936284914391927191839362906271329286865281528632653281326132513280327032603292712130)) = box12112_26_gram261_run0 := by decide +kernel

private theorem box12112_26_gram261_run : box12112_26_gram260_left.bind (run row12112Orientation.signs 31 0x6194648184906480849140819071403181969183936284914391927191839362906271329286865281528632653281326132513280327032603292712130) = box12112_26_gram261_run0 :=
  box12112_26_gram261_run0_eq

def box12112_26_gram261 : Tree 12 := .close 31 0x6194648184906480849140819071403181969183936284914391927191839362906271329286865281528632653281326132513280327032603292712130
private theorem box12112_26_gram261_checked : box12112_26_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram260_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram261_run (by decide +kernel)

private def box12112_26_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram260_right.bind (run row12112Orientation.signs 12 0x819686216198819691838652815286326532813261322130))).map Grid.toRows)
private def box12112_26_gram262_run0 : Option (Grid 12) := box12112_26_gram262_run0Rows.map Grid.ofRows
private theorem box12112_26_gram262_run0_eq : (box12112_26_gram260_right.bind (run row12112Orientation.signs 12 0x819686216198819691838652815286326532813261322130)) = box12112_26_gram262_run0 := by decide +kernel

private theorem box12112_26_gram262_run : box12112_26_gram260_right.bind (run row12112Orientation.signs 12 0x819686216198819691838652815286326532813261322130) = box12112_26_gram262_run0 :=
  box12112_26_gram262_run0_eq

def box12112_26_gram262 : Tree 12 := .close 12 0x819686216198819691838652815286326532813261322130
private theorem box12112_26_gram262_checked : box12112_26_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram260_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram262_run (by decide +kernel)

def box12112_26_gram260 : Tree 12 := .split 0 0x0 2 3 (46464721792967) box12112_26_gram261 box12112_26_gram262
private theorem box12112_26_gram260_checked : box12112_26_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram258_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram260_run box12112_26_gram260_left_eq box12112_26_gram260_right_eq box12112_26_gram261_checked box12112_26_gram262_checked

def box12112_26_gram258 : Tree 12 := .split 3 0x867393626132 2 8 (-152183712950926) box12112_26_gram259 box12112_26_gram260
private theorem box12112_26_gram258_checked : box12112_26_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram252_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram258_run box12112_26_gram258_left_eq box12112_26_gram258_right_eq box12112_26_gram259_checked box12112_26_gram260_checked

def box12112_26_gram252 : Tree 12 := .split 8 0x92717532713272857521728351322130 3 6 (-15268202445207) box12112_26_gram253 box12112_26_gram258
private theorem box12112_26_gram252_checked : box12112_26_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram222_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram252_run box12112_26_gram252_left_eq box12112_26_gram252_right_eq box12112_26_gram253_checked box12112_26_gram258_checked

def box12112_26_gram222 : Tree 12 := .split 0 0x0 2 3 (40203911896087) box12112_26_gram223 box12112_26_gram252
theorem box12112_26_gram222_checked : box12112_26_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram221_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram222_run box12112_26_gram222_left_eq box12112_26_gram222_right_eq box12112_26_gram223_checked box12112_26_gram252_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
