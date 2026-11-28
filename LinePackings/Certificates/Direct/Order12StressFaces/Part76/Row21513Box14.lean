module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21513 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21513_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21513Pattern row21513Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box21513_14_start : Option (Grid 12) := box21513_14_startRows.map Grid.ofRows
private theorem box21513_14_start_eq : (some (angleStart row21513Pattern row21513Cuts (208959985835573, 209329421742506))) = box21513_14_start := by decide +kernel

private def box21513_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_start.bind (run row21513Orientation.signs 14 0x54324231213032102153213032102153423021303210215373823280))).map Grid.toRows)
private def box21513_14_gram0_run0 : Option (Grid 12) := box21513_14_gram0_run0Rows.map Grid.ofRows
private theorem box21513_14_gram0_run0_eq : (box21513_14_start.bind (run row21513Orientation.signs 14 0x54324231213032102153213032102153423021303210215373823280)) = box21513_14_gram0_run0 := by decide +kernel

private theorem box21513_14_gram0_run : box21513_14_start.bind (run row21513Orientation.signs 14 0x54324231213032102153213032102153423021303210215373823280) = box21513_14_gram0_run0 :=
  box21513_14_gram0_run0_eq

private def box21513_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram0_run0 0 0 4 7 (-119053892000608) false).map Grid.toRows)
private def box21513_14_gram0_left : Option (Grid 12) := box21513_14_gram0_leftRows.map Grid.ofRows
private theorem box21513_14_gram0_left_eq : splitChild? row21513Orientation.signs box21513_14_gram0_run0 0 0 4 7 (-119053892000608) false = box21513_14_gram0_left := by decide +kernel

private def box21513_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram0_run0 0 0 4 7 (-119053892000608) true).map Grid.toRows)
private def box21513_14_gram0_right : Option (Grid 12) := box21513_14_gram0_rightRows.map Grid.ofRows
private theorem box21513_14_gram0_right_eq : splitChild? row21513Orientation.signs box21513_14_gram0_run0 0 0 4 7 (-119053892000608) true = box21513_14_gram0_right := by decide +kernel

private def box21513_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram0_left.bind (run row21513Orientation.signs 11 0x42102153502121305410321071942153502121303210))).map Grid.toRows)
private def box21513_14_gram1_run0 : Option (Grid 12) := box21513_14_gram1_run0Rows.map Grid.ofRows
private theorem box21513_14_gram1_run0_eq : (box21513_14_gram0_left.bind (run row21513Orientation.signs 11 0x42102153502121305410321071942153502121303210)) = box21513_14_gram1_run0 := by decide +kernel

private theorem box21513_14_gram1_run : box21513_14_gram0_left.bind (run row21513Orientation.signs 11 0x42102153502121305410321071942153502121303210) = box21513_14_gram1_run0 :=
  box21513_14_gram1_run0_eq

private def box21513_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram1_run0 0 0 0 7 (125248379162900) false).map Grid.toRows)
private def box21513_14_gram1_left : Option (Grid 12) := box21513_14_gram1_leftRows.map Grid.ofRows
private theorem box21513_14_gram1_left_eq : splitChild? row21513Orientation.signs box21513_14_gram1_run0 0 0 0 7 (125248379162900) false = box21513_14_gram1_left := by decide +kernel

private def box21513_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram1_run0 0 0 0 7 (125248379162900) true).map Grid.toRows)
private def box21513_14_gram1_right : Option (Grid 12) := box21513_14_gram1_rightRows.map Grid.ofRows
private theorem box21513_14_gram1_right_eq : splitChild? row21513Orientation.signs box21513_14_gram1_run0 0 0 0 7 (125248379162900) true = box21513_14_gram1_right := by decide +kernel

private theorem box21513_14_gram2_run : box21513_14_gram1_left.bind (run row21513Orientation.signs 0 0x0) = box21513_14_gram1_left :=
  run_from_zero row21513Orientation.signs 0 box21513_14_gram1_left

private def box21513_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram1_left 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box21513_14_gram2_left : Option (Grid 12) := box21513_14_gram2_leftRows.map Grid.ofRows
private theorem box21513_14_gram2_left_eq : splitChild? row21513Orientation.signs box21513_14_gram1_left 0 0 4 7 (-164191656871557) false = box21513_14_gram2_left := by decide +kernel

private def box21513_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram1_left 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box21513_14_gram2_right : Option (Grid 12) := box21513_14_gram2_rightRows.map Grid.ofRows
private theorem box21513_14_gram2_right_eq : splitChild? row21513Orientation.signs box21513_14_gram1_left 0 0 4 7 (-164191656871557) true = box21513_14_gram2_right := by decide +kernel

private def box21513_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram2_left.bind (run row21513Orientation.signs 1 0x7194))).map Grid.toRows)
private def box21513_14_gram3_run0 : Option (Grid 12) := box21513_14_gram3_run0Rows.map Grid.ofRows
private theorem box21513_14_gram3_run0_eq : (box21513_14_gram2_left.bind (run row21513Orientation.signs 1 0x7194)) = box21513_14_gram3_run0 := by decide +kernel

private theorem box21513_14_gram3_run : box21513_14_gram2_left.bind (run row21513Orientation.signs 1 0x7194) = box21513_14_gram3_run0 :=
  box21513_14_gram3_run0_eq

private def box21513_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram3_run0 0 0 0 7 (83207857873097) false).map Grid.toRows)
private def box21513_14_gram3_left : Option (Grid 12) := box21513_14_gram3_leftRows.map Grid.ofRows
private theorem box21513_14_gram3_left_eq : splitChild? row21513Orientation.signs box21513_14_gram3_run0 0 0 0 7 (83207857873097) false = box21513_14_gram3_left := by decide +kernel

private def box21513_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram3_run0 0 0 0 7 (83207857873097) true).map Grid.toRows)
private def box21513_14_gram3_right : Option (Grid 12) := box21513_14_gram3_rightRows.map Grid.ofRows
private theorem box21513_14_gram3_right_eq : splitChild? row21513Orientation.signs box21513_14_gram3_run0 0 0 0 7 (83207857873097) true = box21513_14_gram3_right := by decide +kernel

private def box21513_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram3_left.bind (run row21513Orientation.signs 4 0x7530504154707340))).map Grid.toRows)
private def box21513_14_gram4_run0 : Option (Grid 12) := box21513_14_gram4_run0Rows.map Grid.ofRows
private theorem box21513_14_gram4_run0_eq : (box21513_14_gram3_left.bind (run row21513Orientation.signs 4 0x7530504154707340)) = box21513_14_gram4_run0 := by decide +kernel

private theorem box21513_14_gram4_run : box21513_14_gram3_left.bind (run row21513Orientation.signs 4 0x7530504154707340) = box21513_14_gram4_run0 :=
  box21513_14_gram4_run0_eq

def box21513_14_gram4 : Tree 12 := .close 4 0x7530504154707340
private theorem box21513_14_gram4_checked : box21513_14_gram4.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box21513_14_gram4_run (by decide +kernel)

private theorem box21513_14_gram5_run : box21513_14_gram3_right.bind (run row21513Orientation.signs 0 0x0) = box21513_14_gram3_right :=
  run_from_zero row21513Orientation.signs 0 box21513_14_gram3_right

private def box21513_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram3_right 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box21513_14_gram5_left : Option (Grid 12) := box21513_14_gram5_leftRows.map Grid.ofRows
private theorem box21513_14_gram5_left_eq : splitChild? row21513Orientation.signs box21513_14_gram3_right 0 0 4 7 (-186760539307032) false = box21513_14_gram5_left := by decide +kernel

private def box21513_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram3_right 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box21513_14_gram5_right : Option (Grid 12) := box21513_14_gram5_rightRows.map Grid.ofRows
private theorem box21513_14_gram5_right_eq : splitChild? row21513Orientation.signs box21513_14_gram3_right 0 0 4 7 (-186760539307032) true = box21513_14_gram5_right := by decide +kernel

private def box21513_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram5_left.bind (run row21513Orientation.signs 23 0x21402130321042979243214332402130931042104297214390729231903132404297928193419041917471947140))).map Grid.toRows)
private def box21513_14_gram6_run0 : Option (Grid 12) := box21513_14_gram6_run0Rows.map Grid.ofRows
private theorem box21513_14_gram6_run0_eq : (box21513_14_gram5_left.bind (run row21513Orientation.signs 23 0x21402130321042979243214332402130931042104297214390729231903132404297928193419041917471947140)) = box21513_14_gram6_run0 := by decide +kernel

private theorem box21513_14_gram6_run : box21513_14_gram5_left.bind (run row21513Orientation.signs 23 0x21402130321042979243214332402130931042104297214390729231903132404297928193419041917471947140) = box21513_14_gram6_run0 :=
  box21513_14_gram6_run0_eq

def box21513_14_gram6 : Tree 12 := .close 23 0x21402130321042979243214332402130931042104297214390729231903132404297928193419041917471947140
private theorem box21513_14_gram6_checked : box21513_14_gram6.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box21513_14_gram6_run (by decide +kernel)

private def box21513_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram5_right.bind (run row21513Orientation.signs 12 0x907490727042423190313240429792819341904191747140))).map Grid.toRows)
private def box21513_14_gram7_run0 : Option (Grid 12) := box21513_14_gram7_run0Rows.map Grid.ofRows
private theorem box21513_14_gram7_run0_eq : (box21513_14_gram5_right.bind (run row21513Orientation.signs 12 0x907490727042423190313240429792819341904191747140)) = box21513_14_gram7_run0 := by decide +kernel

private theorem box21513_14_gram7_run : box21513_14_gram5_right.bind (run row21513Orientation.signs 12 0x907490727042423190313240429792819341904191747140) = box21513_14_gram7_run0 :=
  box21513_14_gram7_run0_eq

def box21513_14_gram7 : Tree 12 := .close 12 0x907490727042423190313240429792819341904191747140
private theorem box21513_14_gram7_checked : box21513_14_gram7.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box21513_14_gram7_run (by decide +kernel)

def box21513_14_gram5 : Tree 12 := .split 0 0x0 4 7 (-186760539307032) box21513_14_gram6 box21513_14_gram7
private theorem box21513_14_gram5_checked : box21513_14_gram5.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box21513_14_gram5_run box21513_14_gram5_left_eq box21513_14_gram5_right_eq box21513_14_gram6_checked box21513_14_gram7_checked

def box21513_14_gram3 : Tree 12 := .split 1 0x7194 0 7 (83207857873097) box21513_14_gram4 box21513_14_gram5
private theorem box21513_14_gram3_checked : box21513_14_gram3.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box21513_14_gram3_run box21513_14_gram3_left_eq box21513_14_gram3_right_eq box21513_14_gram4_checked box21513_14_gram5_checked

private def box21513_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram2_right.bind (run row21513Orientation.signs 3 0x205150415470))).map Grid.toRows)
private def box21513_14_gram8_run0 : Option (Grid 12) := box21513_14_gram8_run0Rows.map Grid.ofRows
private theorem box21513_14_gram8_run0_eq : (box21513_14_gram2_right.bind (run row21513Orientation.signs 3 0x205150415470)) = box21513_14_gram8_run0 := by decide +kernel

private theorem box21513_14_gram8_run : box21513_14_gram2_right.bind (run row21513Orientation.signs 3 0x205150415470) = box21513_14_gram8_run0 :=
  box21513_14_gram8_run0_eq

def box21513_14_gram8 : Tree 12 := .close 3 0x205150415470
private theorem box21513_14_gram8_checked : box21513_14_gram8.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box21513_14_gram8_run (by decide +kernel)

def box21513_14_gram2 : Tree 12 := .split 0 0x0 4 7 (-164191656871557) box21513_14_gram3 box21513_14_gram8
private theorem box21513_14_gram2_checked : box21513_14_gram2.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box21513_14_gram2_run box21513_14_gram2_left_eq box21513_14_gram2_right_eq box21513_14_gram3_checked box21513_14_gram8_checked

private def box21513_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram1_right.bind (run row21513Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21513_14_gram9_run0 : Option (Grid 12) := box21513_14_gram9_run0Rows.map Grid.ofRows
private theorem box21513_14_gram9_run0_eq : (box21513_14_gram1_right.bind (run row21513Orientation.signs 1 0x7320)) = box21513_14_gram9_run0 := by decide +kernel

private theorem box21513_14_gram9_run : box21513_14_gram1_right.bind (run row21513Orientation.signs 1 0x7320) = box21513_14_gram9_run0 :=
  box21513_14_gram9_run0_eq

private def box21513_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram9_run0 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box21513_14_gram9_left : Option (Grid 12) := box21513_14_gram9_leftRows.map Grid.ofRows
private theorem box21513_14_gram9_left_eq : splitChild? row21513Orientation.signs box21513_14_gram9_run0 0 0 4 7 (-164191656871557) false = box21513_14_gram9_left := by decide +kernel

private def box21513_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram9_run0 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box21513_14_gram9_right : Option (Grid 12) := box21513_14_gram9_rightRows.map Grid.ofRows
private theorem box21513_14_gram9_right_eq : splitChild? row21513Orientation.signs box21513_14_gram9_run0 0 0 4 7 (-164191656871557) true = box21513_14_gram9_right := by decide +kernel

private def box21513_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram9_left.bind (run row21513Orientation.signs 1 0x7194))).map Grid.toRows)
private def box21513_14_gram10_run0 : Option (Grid 12) := box21513_14_gram10_run0Rows.map Grid.ofRows
private theorem box21513_14_gram10_run0_eq : (box21513_14_gram9_left.bind (run row21513Orientation.signs 1 0x7194)) = box21513_14_gram10_run0 := by decide +kernel

private theorem box21513_14_gram10_run : box21513_14_gram9_left.bind (run row21513Orientation.signs 1 0x7194) = box21513_14_gram10_run0 :=
  box21513_14_gram10_run0_eq

private def box21513_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram10_run0 0 0 0 7 (162144135099628) false).map Grid.toRows)
private def box21513_14_gram10_left : Option (Grid 12) := box21513_14_gram10_leftRows.map Grid.ofRows
private theorem box21513_14_gram10_left_eq : splitChild? row21513Orientation.signs box21513_14_gram10_run0 0 0 0 7 (162144135099628) false = box21513_14_gram10_left := by decide +kernel

private def box21513_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram10_run0 0 0 0 7 (162144135099628) true).map Grid.toRows)
private def box21513_14_gram10_right : Option (Grid 12) := box21513_14_gram10_rightRows.map Grid.ofRows
private theorem box21513_14_gram10_right_eq : splitChild? row21513Orientation.signs box21513_14_gram10_run0 0 0 0 7 (162144135099628) true = box21513_14_gram10_right := by decide +kernel

private theorem box21513_14_gram11_run : box21513_14_gram10_left.bind (run row21513Orientation.signs 0 0x0) = box21513_14_gram10_left :=
  run_from_zero row21513Orientation.signs 0 box21513_14_gram10_left

private def box21513_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram10_left 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box21513_14_gram11_left : Option (Grid 12) := box21513_14_gram11_leftRows.map Grid.ofRows
private theorem box21513_14_gram11_left_eq : splitChild? row21513Orientation.signs box21513_14_gram10_left 0 0 4 7 (-186760539307032) false = box21513_14_gram11_left := by decide +kernel

private def box21513_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram10_left 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box21513_14_gram11_right : Option (Grid 12) := box21513_14_gram11_rightRows.map Grid.ofRows
private theorem box21513_14_gram11_right_eq : splitChild? row21513Orientation.signs box21513_14_gram10_left 0 0 4 7 (-186760539307032) true = box21513_14_gram11_right := by decide +kernel

private def box21513_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram11_left.bind (run row21513Orientation.signs 29 0x30949354905495439043937290729562928198715371907193417341703165407140213054103210917421538732537150717341704171947140))).map Grid.toRows)
private def box21513_14_gram12_run0 : Option (Grid 12) := box21513_14_gram12_run0Rows.map Grid.ofRows
private theorem box21513_14_gram12_run0_eq : (box21513_14_gram11_left.bind (run row21513Orientation.signs 29 0x30949354905495439043937290729562928198715371907193417341703165407140213054103210917421538732537150717341704171947140)) = box21513_14_gram12_run0 := by decide +kernel

private theorem box21513_14_gram12_run : box21513_14_gram11_left.bind (run row21513Orientation.signs 29 0x30949354905495439043937290729562928198715371907193417341703165407140213054103210917421538732537150717341704171947140) = box21513_14_gram12_run0 :=
  box21513_14_gram12_run0_eq

def box21513_14_gram12 : Tree 12 := .close 29 0x30949354905495439043937290729562928198715371907193417341703165407140213054103210917421538732537150717341704171947140
private theorem box21513_14_gram12_checked : box21513_14_gram12.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box21513_14_gram12_run (by decide +kernel)

private def box21513_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram11_right.bind (run row21513Orientation.signs 8 0x21402130321021434297928191747140))).map Grid.toRows)
private def box21513_14_gram13_run0 : Option (Grid 12) := box21513_14_gram13_run0Rows.map Grid.ofRows
private theorem box21513_14_gram13_run0_eq : (box21513_14_gram11_right.bind (run row21513Orientation.signs 8 0x21402130321021434297928191747140)) = box21513_14_gram13_run0 := by decide +kernel

private theorem box21513_14_gram13_run : box21513_14_gram11_right.bind (run row21513Orientation.signs 8 0x21402130321021434297928191747140) = box21513_14_gram13_run0 :=
  box21513_14_gram13_run0_eq

def box21513_14_gram13 : Tree 12 := .close 8 0x21402130321021434297928191747140
private theorem box21513_14_gram13_checked : box21513_14_gram13.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box21513_14_gram13_run (by decide +kernel)

def box21513_14_gram11 : Tree 12 := .split 0 0x0 4 7 (-186760539307032) box21513_14_gram12 box21513_14_gram13
private theorem box21513_14_gram11_checked : box21513_14_gram11.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box21513_14_gram11_run box21513_14_gram11_left_eq box21513_14_gram11_right_eq box21513_14_gram12_checked box21513_14_gram13_checked

private def box21513_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram10_right.bind (run row21513Orientation.signs 1 0x4170))).map Grid.toRows)
private def box21513_14_gram14_run0 : Option (Grid 12) := box21513_14_gram14_run0Rows.map Grid.ofRows
private theorem box21513_14_gram14_run0_eq : (box21513_14_gram10_right.bind (run row21513Orientation.signs 1 0x4170)) = box21513_14_gram14_run0 := by decide +kernel

private theorem box21513_14_gram14_run : box21513_14_gram10_right.bind (run row21513Orientation.signs 1 0x4170) = box21513_14_gram14_run0 :=
  box21513_14_gram14_run0_eq

def box21513_14_gram14 : Tree 12 := .close 1 0x4170
private theorem box21513_14_gram14_checked : box21513_14_gram14.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box21513_14_gram14_run (by decide +kernel)

def box21513_14_gram10 : Tree 12 := .split 1 0x7194 0 7 (162144135099628) box21513_14_gram11 box21513_14_gram14
private theorem box21513_14_gram10_checked : box21513_14_gram10.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box21513_14_gram10_run box21513_14_gram10_left_eq box21513_14_gram10_right_eq box21513_14_gram11_checked box21513_14_gram14_checked

private theorem box21513_14_gram15_run : box21513_14_gram9_right.bind (run row21513Orientation.signs 0 0x0) = box21513_14_gram9_right :=
  run_from_zero row21513Orientation.signs 0 box21513_14_gram9_right

private def box21513_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram9_right 0 0 0 7 (167288900452703) false).map Grid.toRows)
private def box21513_14_gram15_left : Option (Grid 12) := box21513_14_gram15_leftRows.map Grid.ofRows
private theorem box21513_14_gram15_left_eq : splitChild? row21513Orientation.signs box21513_14_gram9_right 0 0 0 7 (167288900452703) false = box21513_14_gram15_left := by decide +kernel

private def box21513_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram9_right 0 0 0 7 (167288900452703) true).map Grid.toRows)
private def box21513_14_gram15_right : Option (Grid 12) := box21513_14_gram15_rightRows.map Grid.ofRows
private theorem box21513_14_gram15_right_eq : splitChild? row21513Orientation.signs box21513_14_gram9_right 0 0 0 7 (167288900452703) true = box21513_14_gram15_right := by decide +kernel

private theorem box21513_14_gram16_run : box21513_14_gram15_left.bind (run row21513Orientation.signs 0 0x0) = box21513_14_gram15_left :=
  run_from_zero row21513Orientation.signs 0 box21513_14_gram15_left

private def box21513_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram15_left 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box21513_14_gram16_left : Option (Grid 12) := box21513_14_gram16_leftRows.map Grid.ofRows
private theorem box21513_14_gram16_left_eq : splitChild? row21513Orientation.signs box21513_14_gram15_left 0 0 4 7 (-141622774436083) false = box21513_14_gram16_left := by decide +kernel

private def box21513_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram15_left 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box21513_14_gram16_right : Option (Grid 12) := box21513_14_gram16_rightRows.map Grid.ofRows
private theorem box21513_14_gram16_right_eq : splitChild? row21513Orientation.signs box21513_14_gram15_left 0 0 4 7 (-141622774436083) true = box21513_14_gram16_right := by decide +kernel

private def box21513_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram16_left.bind (run row21513Orientation.signs 7 0x5021214042979281917471947140))).map Grid.toRows)
private def box21513_14_gram17_run0 : Option (Grid 12) := box21513_14_gram17_run0Rows.map Grid.ofRows
private theorem box21513_14_gram17_run0_eq : (box21513_14_gram16_left.bind (run row21513Orientation.signs 7 0x5021214042979281917471947140)) = box21513_14_gram17_run0 := by decide +kernel

private theorem box21513_14_gram17_run : box21513_14_gram16_left.bind (run row21513Orientation.signs 7 0x5021214042979281917471947140) = box21513_14_gram17_run0 :=
  box21513_14_gram17_run0_eq

def box21513_14_gram17 : Tree 12 := .close 7 0x5021214042979281917471947140
private theorem box21513_14_gram17_checked : box21513_14_gram17.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box21513_14_gram17_run (by decide +kernel)

private def box21513_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram16_right.bind (run row21513Orientation.signs 7 0x7240742042979281917442707140))).map Grid.toRows)
private def box21513_14_gram18_run0 : Option (Grid 12) := box21513_14_gram18_run0Rows.map Grid.ofRows
private theorem box21513_14_gram18_run0_eq : (box21513_14_gram16_right.bind (run row21513Orientation.signs 7 0x7240742042979281917442707140)) = box21513_14_gram18_run0 := by decide +kernel

private theorem box21513_14_gram18_run : box21513_14_gram16_right.bind (run row21513Orientation.signs 7 0x7240742042979281917442707140) = box21513_14_gram18_run0 :=
  box21513_14_gram18_run0_eq

def box21513_14_gram18 : Tree 12 := .close 7 0x7240742042979281917442707140
private theorem box21513_14_gram18_checked : box21513_14_gram18.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box21513_14_gram18_run (by decide +kernel)

def box21513_14_gram16 : Tree 12 := .split 0 0x0 4 7 (-141622774436083) box21513_14_gram17 box21513_14_gram18
private theorem box21513_14_gram16_checked : box21513_14_gram16.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box21513_14_gram16_run box21513_14_gram16_left_eq box21513_14_gram16_right_eq box21513_14_gram17_checked box21513_14_gram18_checked

private def box21513_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram15_right.bind (run row21513Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21513_14_gram19_run0 : Option (Grid 12) := box21513_14_gram19_run0Rows.map Grid.ofRows
private theorem box21513_14_gram19_run0_eq : (box21513_14_gram15_right.bind (run row21513Orientation.signs 1 0x7320)) = box21513_14_gram19_run0 := by decide +kernel

private theorem box21513_14_gram19_run : box21513_14_gram15_right.bind (run row21513Orientation.signs 1 0x7320) = box21513_14_gram19_run0 :=
  box21513_14_gram19_run0_eq

private def box21513_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram19_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box21513_14_gram19_left : Option (Grid 12) := box21513_14_gram19_leftRows.map Grid.ofRows
private theorem box21513_14_gram19_left_eq : splitChild? row21513Orientation.signs box21513_14_gram19_run0 0 0 4 7 (-141622774436083) false = box21513_14_gram19_left := by decide +kernel

private def box21513_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram19_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box21513_14_gram19_right : Option (Grid 12) := box21513_14_gram19_rightRows.map Grid.ofRows
private theorem box21513_14_gram19_right_eq : splitChild? row21513Orientation.signs box21513_14_gram19_run0 0 0 4 7 (-141622774436083) true = box21513_14_gram19_right := by decide +kernel

private def box21513_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram19_left.bind (run row21513Orientation.signs 25 0x4210429721439231324021304210321042979275957491742153753295715471537173407194937491747532703273407140))).map Grid.toRows)
private def box21513_14_gram20_run0 : Option (Grid 12) := box21513_14_gram20_run0Rows.map Grid.ofRows
private theorem box21513_14_gram20_run0_eq : (box21513_14_gram19_left.bind (run row21513Orientation.signs 25 0x4210429721439231324021304210321042979275957491742153753295715471537173407194937491747532703273407140)) = box21513_14_gram20_run0 := by decide +kernel

private theorem box21513_14_gram20_run : box21513_14_gram19_left.bind (run row21513Orientation.signs 25 0x4210429721439231324021304210321042979275957491742153753295715471537173407194937491747532703273407140) = box21513_14_gram20_run0 :=
  box21513_14_gram20_run0_eq

def box21513_14_gram20 : Tree 12 := .close 25 0x4210429721439231324021304210321042979275957491742153753295715471537173407194937491747532703273407140
private theorem box21513_14_gram20_checked : box21513_14_gram20.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box21513_14_gram20_run (by decide +kernel)

private def box21513_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram19_right.bind (run row21513Orientation.signs 7 0x4021214042979281987191747140))).map Grid.toRows)
private def box21513_14_gram21_run0 : Option (Grid 12) := box21513_14_gram21_run0Rows.map Grid.ofRows
private theorem box21513_14_gram21_run0_eq : (box21513_14_gram19_right.bind (run row21513Orientation.signs 7 0x4021214042979281987191747140)) = box21513_14_gram21_run0 := by decide +kernel

private theorem box21513_14_gram21_run : box21513_14_gram19_right.bind (run row21513Orientation.signs 7 0x4021214042979281987191747140) = box21513_14_gram21_run0 :=
  box21513_14_gram21_run0_eq

def box21513_14_gram21 : Tree 12 := .close 7 0x4021214042979281987191747140
private theorem box21513_14_gram21_checked : box21513_14_gram21.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box21513_14_gram21_run (by decide +kernel)

def box21513_14_gram19 : Tree 12 := .split 1 0x7320 4 7 (-141622774436083) box21513_14_gram20 box21513_14_gram21
private theorem box21513_14_gram19_checked : box21513_14_gram19.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box21513_14_gram19_run box21513_14_gram19_left_eq box21513_14_gram19_right_eq box21513_14_gram20_checked box21513_14_gram21_checked

def box21513_14_gram15 : Tree 12 := .split 0 0x0 0 7 (167288900452703) box21513_14_gram16 box21513_14_gram19
private theorem box21513_14_gram15_checked : box21513_14_gram15.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box21513_14_gram15_run box21513_14_gram15_left_eq box21513_14_gram15_right_eq box21513_14_gram16_checked box21513_14_gram19_checked

def box21513_14_gram9 : Tree 12 := .split 1 0x7320 4 7 (-164191656871557) box21513_14_gram10 box21513_14_gram15
private theorem box21513_14_gram9_checked : box21513_14_gram9.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box21513_14_gram9_run box21513_14_gram9_left_eq box21513_14_gram9_right_eq box21513_14_gram10_checked box21513_14_gram15_checked

def box21513_14_gram1 : Tree 12 := .split 11 0x42102153502121305410321071942153502121303210 0 7 (125248379162900) box21513_14_gram2 box21513_14_gram9
private theorem box21513_14_gram1_checked : box21513_14_gram1.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box21513_14_gram1_run box21513_14_gram1_left_eq box21513_14_gram1_right_eq box21513_14_gram2_checked box21513_14_gram9_checked

private def box21513_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram0_right.bind (run row21513Orientation.signs 16 0x2130421032107054215321305410321021535021213032102153213032102153))).map Grid.toRows)
private def box21513_14_gram22_run0 : Option (Grid 12) := box21513_14_gram22_run0Rows.map Grid.ofRows
private theorem box21513_14_gram22_run0_eq : (box21513_14_gram0_right.bind (run row21513Orientation.signs 16 0x2130421032107054215321305410321021535021213032102153213032102153)) = box21513_14_gram22_run0 := by decide +kernel

private theorem box21513_14_gram22_run : box21513_14_gram0_right.bind (run row21513Orientation.signs 16 0x2130421032107054215321305410321021535021213032102153213032102153) = box21513_14_gram22_run0 :=
  box21513_14_gram22_run0_eq

private def box21513_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram22_run0 0 0 0 7 (151420522594180) false).map Grid.toRows)
private def box21513_14_gram22_left : Option (Grid 12) := box21513_14_gram22_leftRows.map Grid.ofRows
private theorem box21513_14_gram22_left_eq : splitChild? row21513Orientation.signs box21513_14_gram22_run0 0 0 0 7 (151420522594180) false = box21513_14_gram22_left := by decide +kernel

private def box21513_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram22_run0 0 0 0 7 (151420522594180) true).map Grid.toRows)
private def box21513_14_gram22_right : Option (Grid 12) := box21513_14_gram22_rightRows.map Grid.ofRows
private theorem box21513_14_gram22_right_eq : splitChild? row21513Orientation.signs box21513_14_gram22_run0 0 0 0 7 (151420522594180) true = box21513_14_gram22_right := by decide +kernel

private def box21513_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram22_left.bind (run row21513Orientation.signs 1 0x7540))).map Grid.toRows)
private def box21513_14_gram23_run0 : Option (Grid 12) := box21513_14_gram23_run0Rows.map Grid.ofRows
private theorem box21513_14_gram23_run0_eq : (box21513_14_gram22_left.bind (run row21513Orientation.signs 1 0x7540)) = box21513_14_gram23_run0 := by decide +kernel

private theorem box21513_14_gram23_run : box21513_14_gram22_left.bind (run row21513Orientation.signs 1 0x7540) = box21513_14_gram23_run0 :=
  box21513_14_gram23_run0_eq

def box21513_14_gram23 : Tree 12 := .close 1 0x7540
private theorem box21513_14_gram23_checked : box21513_14_gram23.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box21513_14_gram23_run (by decide +kernel)

private def box21513_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram22_right.bind (run row21513Orientation.signs 1 0x7120))).map Grid.toRows)
private def box21513_14_gram24_run0 : Option (Grid 12) := box21513_14_gram24_run0Rows.map Grid.ofRows
private theorem box21513_14_gram24_run0_eq : (box21513_14_gram22_right.bind (run row21513Orientation.signs 1 0x7120)) = box21513_14_gram24_run0 := by decide +kernel

private theorem box21513_14_gram24_run : box21513_14_gram22_right.bind (run row21513Orientation.signs 1 0x7120) = box21513_14_gram24_run0 :=
  box21513_14_gram24_run0_eq

private def box21513_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram24_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box21513_14_gram24_left : Option (Grid 12) := box21513_14_gram24_leftRows.map Grid.ofRows
private theorem box21513_14_gram24_left_eq : splitChild? row21513Orientation.signs box21513_14_gram24_run0 0 0 4 7 (-73916127129659) false = box21513_14_gram24_left := by decide +kernel

private def box21513_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram24_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box21513_14_gram24_right : Option (Grid 12) := box21513_14_gram24_rightRows.map Grid.ofRows
private theorem box21513_14_gram24_right_eq : splitChild? row21513Orientation.signs box21513_14_gram24_run0 0 0 4 7 (-73916127129659) true = box21513_14_gram24_right := by decide +kernel

private theorem box21513_14_gram25_run : box21513_14_gram24_left.bind (run row21513Orientation.signs 0 0x0) = box21513_14_gram24_left :=
  run_from_zero row21513Orientation.signs 0 box21513_14_gram24_left

private def box21513_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram24_left 0 0 0 7 (180374972168343) false).map Grid.toRows)
private def box21513_14_gram25_left : Option (Grid 12) := box21513_14_gram25_leftRows.map Grid.ofRows
private theorem box21513_14_gram25_left_eq : splitChild? row21513Orientation.signs box21513_14_gram24_left 0 0 0 7 (180374972168343) false = box21513_14_gram25_left := by decide +kernel

private def box21513_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram24_left 0 0 0 7 (180374972168343) true).map Grid.toRows)
private def box21513_14_gram25_right : Option (Grid 12) := box21513_14_gram25_rightRows.map Grid.ofRows
private theorem box21513_14_gram25_right_eq : splitChild? row21513Orientation.signs box21513_14_gram24_left 0 0 0 7 (180374972168343) true = box21513_14_gram25_right := by decide +kernel

private def box21513_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram25_left.bind (run row21513Orientation.signs 8 0x72407420429792819174427071407120))).map Grid.toRows)
private def box21513_14_gram26_run0 : Option (Grid 12) := box21513_14_gram26_run0Rows.map Grid.ofRows
private theorem box21513_14_gram26_run0_eq : (box21513_14_gram25_left.bind (run row21513Orientation.signs 8 0x72407420429792819174427071407120)) = box21513_14_gram26_run0 := by decide +kernel

private theorem box21513_14_gram26_run : box21513_14_gram25_left.bind (run row21513Orientation.signs 8 0x72407420429792819174427071407120) = box21513_14_gram26_run0 :=
  box21513_14_gram26_run0_eq

def box21513_14_gram26 : Tree 12 := .close 8 0x72407420429792819174427071407120
private theorem box21513_14_gram26_checked : box21513_14_gram26.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box21513_14_gram26_run (by decide +kernel)

private def box21513_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram25_right.bind (run row21513Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21513_14_gram27_run0 : Option (Grid 12) := box21513_14_gram27_run0Rows.map Grid.ofRows
private theorem box21513_14_gram27_run0_eq : (box21513_14_gram25_right.bind (run row21513Orientation.signs 1 0x7320)) = box21513_14_gram27_run0 := by decide +kernel

private theorem box21513_14_gram27_run : box21513_14_gram25_right.bind (run row21513Orientation.signs 1 0x7320) = box21513_14_gram27_run0 :=
  box21513_14_gram27_run0_eq

private def box21513_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram27_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box21513_14_gram27_left : Option (Grid 12) := box21513_14_gram27_leftRows.map Grid.ofRows
private theorem box21513_14_gram27_left_eq : splitChild? row21513Orientation.signs box21513_14_gram27_run0 0 0 4 7 (-96485009565134) false = box21513_14_gram27_left := by decide +kernel

private def box21513_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram27_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box21513_14_gram27_right : Option (Grid 12) := box21513_14_gram27_rightRows.map Grid.ofRows
private theorem box21513_14_gram27_right_eq : splitChild? row21513Orientation.signs box21513_14_gram27_run0 0 0 4 7 (-96485009565134) true = box21513_14_gram27_right := by decide +kernel

private def box21513_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram27_left.bind (run row21513Orientation.signs 12 0x421042972143923132404297917492817194937491747140))).map Grid.toRows)
private def box21513_14_gram28_run0 : Option (Grid 12) := box21513_14_gram28_run0Rows.map Grid.ofRows
private theorem box21513_14_gram28_run0_eq : (box21513_14_gram27_left.bind (run row21513Orientation.signs 12 0x421042972143923132404297917492817194937491747140)) = box21513_14_gram28_run0 := by decide +kernel

private theorem box21513_14_gram28_run : box21513_14_gram27_left.bind (run row21513Orientation.signs 12 0x421042972143923132404297917492817194937491747140) = box21513_14_gram28_run0 :=
  box21513_14_gram28_run0_eq

def box21513_14_gram28 : Tree 12 := .close 12 0x421042972143923132404297917492817194937491747140
private theorem box21513_14_gram28_checked : box21513_14_gram28.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box21513_14_gram28_run (by decide +kernel)

private def box21513_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram27_right.bind (run row21513Orientation.signs 7 0x7420429792319374917473407140))).map Grid.toRows)
private def box21513_14_gram29_run0 : Option (Grid 12) := box21513_14_gram29_run0Rows.map Grid.ofRows
private theorem box21513_14_gram29_run0_eq : (box21513_14_gram27_right.bind (run row21513Orientation.signs 7 0x7420429792319374917473407140)) = box21513_14_gram29_run0 := by decide +kernel

private theorem box21513_14_gram29_run : box21513_14_gram27_right.bind (run row21513Orientation.signs 7 0x7420429792319374917473407140) = box21513_14_gram29_run0 :=
  box21513_14_gram29_run0_eq

def box21513_14_gram29 : Tree 12 := .close 7 0x7420429792319374917473407140
private theorem box21513_14_gram29_checked : box21513_14_gram29.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box21513_14_gram29_run (by decide +kernel)

def box21513_14_gram27 : Tree 12 := .split 1 0x7320 4 7 (-96485009565134) box21513_14_gram28 box21513_14_gram29
private theorem box21513_14_gram27_checked : box21513_14_gram27.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box21513_14_gram27_run box21513_14_gram27_left_eq box21513_14_gram27_right_eq box21513_14_gram28_checked box21513_14_gram29_checked

def box21513_14_gram25 : Tree 12 := .split 0 0x0 0 7 (180374972168343) box21513_14_gram26 box21513_14_gram27
private theorem box21513_14_gram25_checked : box21513_14_gram25.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box21513_14_gram25_run box21513_14_gram25_left_eq box21513_14_gram25_right_eq box21513_14_gram26_checked box21513_14_gram27_checked

private def box21513_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram24_right.bind (run row21513Orientation.signs 2 0x54717140))).map Grid.toRows)
private def box21513_14_gram30_run0 : Option (Grid 12) := box21513_14_gram30_run0Rows.map Grid.ofRows
private theorem box21513_14_gram30_run0_eq : (box21513_14_gram24_right.bind (run row21513Orientation.signs 2 0x54717140)) = box21513_14_gram30_run0 := by decide +kernel

private theorem box21513_14_gram30_run : box21513_14_gram24_right.bind (run row21513Orientation.signs 2 0x54717140) = box21513_14_gram30_run0 :=
  box21513_14_gram30_run0_eq

private def box21513_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram30_run0 0 0 0 7 (180374972168343) false).map Grid.toRows)
private def box21513_14_gram30_left : Option (Grid 12) := box21513_14_gram30_leftRows.map Grid.ofRows
private theorem box21513_14_gram30_left_eq : splitChild? row21513Orientation.signs box21513_14_gram30_run0 0 0 0 7 (180374972168343) false = box21513_14_gram30_left := by decide +kernel

private def box21513_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram30_run0 0 0 0 7 (180374972168343) true).map Grid.toRows)
private def box21513_14_gram30_right : Option (Grid 12) := box21513_14_gram30_rightRows.map Grid.ofRows
private theorem box21513_14_gram30_right_eq : splitChild? row21513Orientation.signs box21513_14_gram30_run0 0 0 0 7 (180374972168343) true = box21513_14_gram30_right := by decide +kernel

private def box21513_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram30_left.bind (run row21513Orientation.signs 7 0x7543745273525341547042707540))).map Grid.toRows)
private def box21513_14_gram31_run0 : Option (Grid 12) := box21513_14_gram31_run0Rows.map Grid.ofRows
private theorem box21513_14_gram31_run0_eq : (box21513_14_gram30_left.bind (run row21513Orientation.signs 7 0x7543745273525341547042707540)) = box21513_14_gram31_run0 := by decide +kernel

private theorem box21513_14_gram31_run : box21513_14_gram30_left.bind (run row21513Orientation.signs 7 0x7543745273525341547042707540) = box21513_14_gram31_run0 :=
  box21513_14_gram31_run0_eq

def box21513_14_gram31 : Tree 12 := .close 7 0x7543745273525341547042707540
private theorem box21513_14_gram31_checked : box21513_14_gram31.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box21513_14_gram31_run (by decide +kernel)

private theorem box21513_14_gram32_run : box21513_14_gram30_right.bind (run row21513Orientation.signs 0 0x0) = box21513_14_gram30_right :=
  run_from_zero row21513Orientation.signs 0 box21513_14_gram30_right

private def box21513_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram30_right 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box21513_14_gram32_left : Option (Grid 12) := box21513_14_gram32_leftRows.map Grid.ofRows
private theorem box21513_14_gram32_left_eq : splitChild? row21513Orientation.signs box21513_14_gram30_right 0 0 4 7 (-51347244694185) false = box21513_14_gram32_left := by decide +kernel

private def box21513_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_14_gram30_right 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box21513_14_gram32_right : Option (Grid 12) := box21513_14_gram32_rightRows.map Grid.ofRows
private theorem box21513_14_gram32_right_eq : splitChild? row21513Orientation.signs box21513_14_gram30_right 0 0 4 7 (-51347244694185) true = box21513_14_gram32_right := by decide +kernel

private def box21513_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram32_left.bind (run row21513Orientation.signs 3 0x742042979274))).map Grid.toRows)
private def box21513_14_gram33_run0 : Option (Grid 12) := box21513_14_gram33_run0Rows.map Grid.ofRows
private theorem box21513_14_gram33_run0_eq : (box21513_14_gram32_left.bind (run row21513Orientation.signs 3 0x742042979274)) = box21513_14_gram33_run0 := by decide +kernel

private theorem box21513_14_gram33_run : box21513_14_gram32_left.bind (run row21513Orientation.signs 3 0x742042979274) = box21513_14_gram33_run0 :=
  box21513_14_gram33_run0_eq

def box21513_14_gram33 : Tree 12 := .close 3 0x742042979274
private theorem box21513_14_gram33_checked : box21513_14_gram33.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box21513_14_gram33_run (by decide +kernel)

private def box21513_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_14_gram32_right.bind (run row21513Orientation.signs 6 0x742042979274742042974270))).map Grid.toRows)
private def box21513_14_gram34_run0 : Option (Grid 12) := box21513_14_gram34_run0Rows.map Grid.ofRows
private theorem box21513_14_gram34_run0_eq : (box21513_14_gram32_right.bind (run row21513Orientation.signs 6 0x742042979274742042974270)) = box21513_14_gram34_run0 := by decide +kernel

private theorem box21513_14_gram34_run : box21513_14_gram32_right.bind (run row21513Orientation.signs 6 0x742042979274742042974270) = box21513_14_gram34_run0 :=
  box21513_14_gram34_run0_eq

def box21513_14_gram34 : Tree 12 := .close 6 0x742042979274742042974270
private theorem box21513_14_gram34_checked : box21513_14_gram34.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box21513_14_gram34_run (by decide +kernel)

def box21513_14_gram32 : Tree 12 := .split 0 0x0 4 7 (-51347244694185) box21513_14_gram33 box21513_14_gram34
private theorem box21513_14_gram32_checked : box21513_14_gram32.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box21513_14_gram32_run box21513_14_gram32_left_eq box21513_14_gram32_right_eq box21513_14_gram33_checked box21513_14_gram34_checked

def box21513_14_gram30 : Tree 12 := .split 2 0x54717140 0 7 (180374972168343) box21513_14_gram31 box21513_14_gram32
private theorem box21513_14_gram30_checked : box21513_14_gram30.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box21513_14_gram30_run box21513_14_gram30_left_eq box21513_14_gram30_right_eq box21513_14_gram31_checked box21513_14_gram32_checked

def box21513_14_gram24 : Tree 12 := .split 1 0x7120 4 7 (-73916127129659) box21513_14_gram25 box21513_14_gram30
private theorem box21513_14_gram24_checked : box21513_14_gram24.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box21513_14_gram24_run box21513_14_gram24_left_eq box21513_14_gram24_right_eq box21513_14_gram25_checked box21513_14_gram30_checked

def box21513_14_gram22 : Tree 12 := .split 16 0x2130421032107054215321305410321021535021213032102153213032102153 0 7 (151420522594180) box21513_14_gram23 box21513_14_gram24
private theorem box21513_14_gram22_checked : box21513_14_gram22.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box21513_14_gram22_run box21513_14_gram22_left_eq box21513_14_gram22_right_eq box21513_14_gram23_checked box21513_14_gram24_checked

def box21513_14_gram0 : Tree 12 := .split 14 0x54324231213032102153213032102153423021303210215373823280 4 7 (-119053892000608) box21513_14_gram1 box21513_14_gram22
private theorem box21513_14_gram0_checked : box21513_14_gram0.checkToFrom row21513Orientation.signs (fun _ => false) box21513_14_start = true :=
  Tree.checkToFrom_split_eq box21513_14_gram0_run box21513_14_gram0_left_eq box21513_14_gram0_right_eq box21513_14_gram1_checked box21513_14_gram22_checked

def box21513_14 : CoherenceTree 12 := .box box21513_14_gram0

theorem box21513_14_checked : box21513_14.withAngles row21513Pattern row21513Orientation.signs row21513Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21513Pattern) (s := row21513Orientation.signs) (cuts := row21513Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21513_14_gram0)
    box21513_14_start_eq box21513_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
