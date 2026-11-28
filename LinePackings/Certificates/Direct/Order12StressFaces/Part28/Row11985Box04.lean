module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11985_4_start : Option (Grid 12) := box11985_4_startRows.map Grid.ofRows
private theorem box11985_4_start_eq : (some (angleStart row11985Pattern row11985Cuts (205265626766245, 205635062673177))) = box11985_4_start := by decide +kernel

private def box11985_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_start.bind (run row11985Orientation.signs 6 0x213092b6b276b37293723270))).map Grid.toRows)
private def box11985_4_gram0_run0 : Option (Grid 12) := box11985_4_gram0_run0Rows.map Grid.ofRows
private theorem box11985_4_gram0_run0_eq : (box11985_4_start.bind (run row11985Orientation.signs 6 0x213092b6b276b37293723270)) = box11985_4_gram0_run0 := by decide +kernel

private theorem box11985_4_gram0_run : box11985_4_start.bind (run row11985Orientation.signs 6 0x213092b6b276b37293723270) = box11985_4_gram0_run0 :=
  box11985_4_gram0_run0_eq

private def box11985_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram0_run0 0 0 5 11 (-111770001300544) false).map Grid.toRows)
private def box11985_4_gram0_left : Option (Grid 12) := box11985_4_gram0_leftRows.map Grid.ofRows
private theorem box11985_4_gram0_left_eq : splitChild? row11985Orientation.signs box11985_4_gram0_run0 0 0 5 11 (-111770001300544) false = box11985_4_gram0_left := by decide +kernel

private def box11985_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram0_run0 0 0 5 11 (-111770001300544) true).map Grid.toRows)
private def box11985_4_gram0_right : Option (Grid 12) := box11985_4_gram0_rightRows.map Grid.ofRows
private theorem box11985_4_gram0_right_eq : splitChild? row11985Orientation.signs box11985_4_gram0_run0 0 0 5 11 (-111770001300544) true = box11985_4_gram0_right := by decide +kernel

private def box11985_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram0_left.bind (run row11985Orientation.signs 2 0x53b8b495))).map Grid.toRows)
private def box11985_4_gram1_run0 : Option (Grid 12) := box11985_4_gram1_run0Rows.map Grid.ofRows
private theorem box11985_4_gram1_run0_eq : (box11985_4_gram0_left.bind (run row11985Orientation.signs 2 0x53b8b495)) = box11985_4_gram1_run0 := by decide +kernel

private theorem box11985_4_gram1_run : box11985_4_gram0_left.bind (run row11985Orientation.signs 2 0x53b8b495) = box11985_4_gram1_run0 :=
  box11985_4_gram1_run0_eq

private def box11985_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram1_run0 0 0 5 9 (-77887043195767) false).map Grid.toRows)
private def box11985_4_gram1_left : Option (Grid 12) := box11985_4_gram1_leftRows.map Grid.ofRows
private theorem box11985_4_gram1_left_eq : splitChild? row11985Orientation.signs box11985_4_gram1_run0 0 0 5 9 (-77887043195767) false = box11985_4_gram1_left := by decide +kernel

private def box11985_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram1_run0 0 0 5 9 (-77887043195767) true).map Grid.toRows)
private def box11985_4_gram1_right : Option (Grid 12) := box11985_4_gram1_rightRows.map Grid.ofRows
private theorem box11985_4_gram1_right_eq : splitChild? row11985Orientation.signs box11985_4_gram1_run0 0 0 5 9 (-77887043195767) true = box11985_4_gram1_right := by decide +kernel

private def box11985_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_4_gram2_run0 : Option (Grid 12) := box11985_4_gram2_run0Rows.map Grid.ofRows
private theorem box11985_4_gram2_run0_eq : (box11985_4_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_4_gram2_run0 := by decide +kernel

private theorem box11985_4_gram2_run : box11985_4_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_4_gram2_run0 :=
  box11985_4_gram2_run0_eq

def box11985_4_gram2 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_4_gram2_checked : box11985_4_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box11985_4_gram2_run (by decide +kernel)

private theorem box11985_4_gram3_run : box11985_4_gram1_right.bind (run row11985Orientation.signs 0 0x0) = box11985_4_gram1_right :=
  run_from_zero row11985Orientation.signs 0 box11985_4_gram1_right

private def box11985_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram1_right 0 0 5 11 (-154693966911602) false).map Grid.toRows)
private def box11985_4_gram3_left : Option (Grid 12) := box11985_4_gram3_leftRows.map Grid.ofRows
private theorem box11985_4_gram3_left_eq : splitChild? row11985Orientation.signs box11985_4_gram1_right 0 0 5 11 (-154693966911602) false = box11985_4_gram3_left := by decide +kernel

private def box11985_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram1_right 0 0 5 11 (-154693966911602) true).map Grid.toRows)
private def box11985_4_gram3_right : Option (Grid 12) := box11985_4_gram3_rightRows.map Grid.ofRows
private theorem box11985_4_gram3_right_eq : splitChild? row11985Orientation.signs box11985_4_gram1_right 0 0 5 11 (-154693966911602) true = box11985_4_gram3_right := by decide +kernel

private def box11985_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_4_gram4_run0 : Option (Grid 12) := box11985_4_gram4_run0Rows.map Grid.ofRows
private theorem box11985_4_gram4_run0_eq : (box11985_4_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_4_gram4_run0 := by decide +kernel

private theorem box11985_4_gram4_run : box11985_4_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_4_gram4_run0 :=
  box11985_4_gram4_run0_eq

def box11985_4_gram4 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_4_gram4_checked : box11985_4_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box11985_4_gram4_run (by decide +kernel)

private def box11985_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram3_right.bind (run row11985Orientation.signs 5 0x429674ba54ba53b7a7b5))).map Grid.toRows)
private def box11985_4_gram5_run0 : Option (Grid 12) := box11985_4_gram5_run0Rows.map Grid.ofRows
private theorem box11985_4_gram5_run0_eq : (box11985_4_gram3_right.bind (run row11985Orientation.signs 5 0x429674ba54ba53b7a7b5)) = box11985_4_gram5_run0 := by decide +kernel

private theorem box11985_4_gram5_run : box11985_4_gram3_right.bind (run row11985Orientation.signs 5 0x429674ba54ba53b7a7b5) = box11985_4_gram5_run0 :=
  box11985_4_gram5_run0_eq

private def box11985_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram5_run0 0 0 5 9 (-47895991561839) false).map Grid.toRows)
private def box11985_4_gram5_left : Option (Grid 12) := box11985_4_gram5_leftRows.map Grid.ofRows
private theorem box11985_4_gram5_left_eq : splitChild? row11985Orientation.signs box11985_4_gram5_run0 0 0 5 9 (-47895991561839) false = box11985_4_gram5_left := by decide +kernel

private def box11985_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram5_run0 0 0 5 9 (-47895991561839) true).map Grid.toRows)
private def box11985_4_gram5_right : Option (Grid 12) := box11985_4_gram5_rightRows.map Grid.ofRows
private theorem box11985_4_gram5_right_eq : splitChild? row11985Orientation.signs box11985_4_gram5_run0 0 0 5 9 (-47895991561839) true = box11985_4_gram5_right := by decide +kernel

private def box11985_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram5_left.bind (run row11985Orientation.signs 19 0x51b7b194519451b2b172b4525142427142b9b19792b6b2967495917254ba92b6b29692b5b495))).map Grid.toRows)
private def box11985_4_gram6_run0 : Option (Grid 12) := box11985_4_gram6_run0Rows.map Grid.ofRows
private theorem box11985_4_gram6_run0_eq : (box11985_4_gram5_left.bind (run row11985Orientation.signs 19 0x51b7b194519451b2b172b4525142427142b9b19792b6b2967495917254ba92b6b29692b5b495)) = box11985_4_gram6_run0 := by decide +kernel

private theorem box11985_4_gram6_run : box11985_4_gram5_left.bind (run row11985Orientation.signs 19 0x51b7b194519451b2b172b4525142427142b9b19792b6b2967495917254ba92b6b29692b5b495) = box11985_4_gram6_run0 :=
  box11985_4_gram6_run0_eq

def box11985_4_gram6 : Tree 12 := .close 19 0x51b7b194519451b2b172b4525142427142b9b19792b6b2967495917254ba92b6b29692b5b495
private theorem box11985_4_gram6_checked : box11985_4_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box11985_4_gram6_run (by decide +kernel)

private def box11985_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram5_right.bind (run row11985Orientation.signs 4 0x92b67495b2959385))).map Grid.toRows)
private def box11985_4_gram7_run0 : Option (Grid 12) := box11985_4_gram7_run0Rows.map Grid.ofRows
private theorem box11985_4_gram7_run0_eq : (box11985_4_gram5_right.bind (run row11985Orientation.signs 4 0x92b67495b2959385)) = box11985_4_gram7_run0 := by decide +kernel

private theorem box11985_4_gram7_run : box11985_4_gram5_right.bind (run row11985Orientation.signs 4 0x92b67495b2959385) = box11985_4_gram7_run0 :=
  box11985_4_gram7_run0_eq

private def box11985_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram7_run0 0 0 5 11 (-133231984106073) false).map Grid.toRows)
private def box11985_4_gram7_left : Option (Grid 12) := box11985_4_gram7_leftRows.map Grid.ofRows
private theorem box11985_4_gram7_left_eq : splitChild? row11985Orientation.signs box11985_4_gram7_run0 0 0 5 11 (-133231984106073) false = box11985_4_gram7_left := by decide +kernel

private def box11985_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram7_run0 0 0 5 11 (-133231984106073) true).map Grid.toRows)
private def box11985_4_gram7_right : Option (Grid 12) := box11985_4_gram7_rightRows.map Grid.ofRows
private theorem box11985_4_gram7_right_eq : splitChild? row11985Orientation.signs box11985_4_gram7_run0 0 0 5 11 (-133231984106073) true = box11985_4_gram7_right := by decide +kernel

private def box11985_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram7_left.bind (run row11985Orientation.signs 18 0x7194915451b2b172917251424271213054ba42b93298b19792b6b29692b582b5b4959172))).map Grid.toRows)
private def box11985_4_gram8_run0 : Option (Grid 12) := box11985_4_gram8_run0Rows.map Grid.ofRows
private theorem box11985_4_gram8_run0_eq : (box11985_4_gram7_left.bind (run row11985Orientation.signs 18 0x7194915451b2b172917251424271213054ba42b93298b19792b6b29692b582b5b4959172)) = box11985_4_gram8_run0 := by decide +kernel

private theorem box11985_4_gram8_run : box11985_4_gram7_left.bind (run row11985Orientation.signs 18 0x7194915451b2b172917251424271213054ba42b93298b19792b6b29692b582b5b4959172) = box11985_4_gram8_run0 :=
  box11985_4_gram8_run0_eq

def box11985_4_gram8 : Tree 12 := .close 18 0x7194915451b2b172917251424271213054ba42b93298b19792b6b29692b582b5b4959172
private theorem box11985_4_gram8_checked : box11985_4_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box11985_4_gram8_run (by decide +kernel)

private def box11985_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram7_right.bind (run row11985Orientation.signs 19 0x93212130321091a721a7a19791a4a194a172917292b6a9b5b295a975a27592b6a7b5a2b5b295))).map Grid.toRows)
private def box11985_4_gram9_run0 : Option (Grid 12) := box11985_4_gram9_run0Rows.map Grid.ofRows
private theorem box11985_4_gram9_run0_eq : (box11985_4_gram7_right.bind (run row11985Orientation.signs 19 0x93212130321091a721a7a19791a4a194a172917292b6a9b5b295a975a27592b6a7b5a2b5b295)) = box11985_4_gram9_run0 := by decide +kernel

private theorem box11985_4_gram9_run : box11985_4_gram7_right.bind (run row11985Orientation.signs 19 0x93212130321091a721a7a19791a4a194a172917292b6a9b5b295a975a27592b6a7b5a2b5b295) = box11985_4_gram9_run0 :=
  box11985_4_gram9_run0_eq

def box11985_4_gram9 : Tree 12 := .close 19 0x93212130321091a721a7a19791a4a194a172917292b6a9b5b295a975a27592b6a7b5a2b5b295
private theorem box11985_4_gram9_checked : box11985_4_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box11985_4_gram9_run (by decide +kernel)

def box11985_4_gram7 : Tree 12 := .split 4 0x92b67495b2959385 5 11 (-133231984106073) box11985_4_gram8 box11985_4_gram9
private theorem box11985_4_gram7_checked : box11985_4_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box11985_4_gram7_run box11985_4_gram7_left_eq box11985_4_gram7_right_eq box11985_4_gram8_checked box11985_4_gram9_checked

def box11985_4_gram5 : Tree 12 := .split 5 0x429674ba54ba53b7a7b5 5 9 (-47895991561839) box11985_4_gram6 box11985_4_gram7
private theorem box11985_4_gram5_checked : box11985_4_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box11985_4_gram5_run box11985_4_gram5_left_eq box11985_4_gram5_right_eq box11985_4_gram6_checked box11985_4_gram7_checked

def box11985_4_gram3 : Tree 12 := .split 0 0x0 5 11 (-154693966911602) box11985_4_gram4 box11985_4_gram5
private theorem box11985_4_gram3_checked : box11985_4_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11985_4_gram3_run box11985_4_gram3_left_eq box11985_4_gram3_right_eq box11985_4_gram4_checked box11985_4_gram5_checked

def box11985_4_gram1 : Tree 12 := .split 2 0x53b8b495 5 9 (-77887043195767) box11985_4_gram2 box11985_4_gram3
private theorem box11985_4_gram1_checked : box11985_4_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11985_4_gram1_run box11985_4_gram1_left_eq box11985_4_gram1_right_eq box11985_4_gram2_checked box11985_4_gram3_checked

private theorem box11985_4_gram10_run : box11985_4_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_4_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_4_gram0_right

private def box11985_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram0_right 0 0 5 9 (-103887390030451) false).map Grid.toRows)
private def box11985_4_gram10_left : Option (Grid 12) := box11985_4_gram10_leftRows.map Grid.ofRows
private theorem box11985_4_gram10_left_eq : splitChild? row11985Orientation.signs box11985_4_gram0_right 0 0 5 9 (-103887390030451) false = box11985_4_gram10_left := by decide +kernel

private def box11985_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram0_right 0 0 5 9 (-103887390030451) true).map Grid.toRows)
private def box11985_4_gram10_right : Option (Grid 12) := box11985_4_gram10_rightRows.map Grid.ofRows
private theorem box11985_4_gram10_right_eq : splitChild? row11985Orientation.signs box11985_4_gram0_right 0 0 5 9 (-103887390030451) true = box11985_4_gram10_right := by decide +kernel

private def box11985_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram10_left.bind (run row11985Orientation.signs 2 0x7495b495))).map Grid.toRows)
private def box11985_4_gram11_run0 : Option (Grid 12) := box11985_4_gram11_run0Rows.map Grid.ofRows
private theorem box11985_4_gram11_run0_eq : (box11985_4_gram10_left.bind (run row11985Orientation.signs 2 0x7495b495)) = box11985_4_gram11_run0 := by decide +kernel

private theorem box11985_4_gram11_run : box11985_4_gram10_left.bind (run row11985Orientation.signs 2 0x7495b495) = box11985_4_gram11_run0 :=
  box11985_4_gram11_run0_eq

private def box11985_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram11_run0 0 0 5 11 (-64837470614227) false).map Grid.toRows)
private def box11985_4_gram11_left : Option (Grid 12) := box11985_4_gram11_leftRows.map Grid.ofRows
private theorem box11985_4_gram11_left_eq : splitChild? row11985Orientation.signs box11985_4_gram11_run0 0 0 5 11 (-64837470614227) false = box11985_4_gram11_left := by decide +kernel

private def box11985_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram11_run0 0 0 5 11 (-64837470614227) true).map Grid.toRows)
private def box11985_4_gram11_right : Option (Grid 12) := box11985_4_gram11_rightRows.map Grid.ofRows
private theorem box11985_4_gram11_right_eq : splitChild? row11985Orientation.signs box11985_4_gram11_run0 0 0 5 11 (-64837470614227) true = box11985_4_gram11_right := by decide +kernel

private def box11985_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram11_left.bind (run row11985Orientation.signs 11 0x9174917297417194917274ba92b6b296a7b592b5b495))).map Grid.toRows)
private def box11985_4_gram12_run0 : Option (Grid 12) := box11985_4_gram12_run0Rows.map Grid.ofRows
private theorem box11985_4_gram12_run0_eq : (box11985_4_gram11_left.bind (run row11985Orientation.signs 11 0x9174917297417194917274ba92b6b296a7b592b5b495)) = box11985_4_gram12_run0 := by decide +kernel

private theorem box11985_4_gram12_run : box11985_4_gram11_left.bind (run row11985Orientation.signs 11 0x9174917297417194917274ba92b6b296a7b592b5b495) = box11985_4_gram12_run0 :=
  box11985_4_gram12_run0_eq

def box11985_4_gram12 : Tree 12 := .close 11 0x9174917297417194917274ba92b6b296a7b592b5b495
private theorem box11985_4_gram12_checked : box11985_4_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box11985_4_gram12_run (by decide +kernel)

private def box11985_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram11_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5))).map Grid.toRows)
private def box11985_4_gram13_run0 : Option (Grid 12) := box11985_4_gram13_run0Rows.map Grid.ofRows
private theorem box11985_4_gram13_run0_eq : (box11985_4_gram11_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5)) = box11985_4_gram13_run0 := by decide +kernel

private theorem box11985_4_gram13_run : box11985_4_gram11_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5) = box11985_4_gram13_run0 :=
  box11985_4_gram13_run0_eq

def box11985_4_gram13 : Tree 12 := .close 5 0x31202197917474baa7b5
private theorem box11985_4_gram13_checked : box11985_4_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box11985_4_gram13_run (by decide +kernel)

def box11985_4_gram11 : Tree 12 := .split 2 0x7495b495 5 11 (-64837470614227) box11985_4_gram12 box11985_4_gram13
private theorem box11985_4_gram11_checked : box11985_4_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box11985_4_gram11_run box11985_4_gram11_left_eq box11985_4_gram11_right_eq box11985_4_gram12_checked box11985_4_gram13_checked

private theorem box11985_4_gram14_run : box11985_4_gram10_right.bind (run row11985Orientation.signs 0 0x0) = box11985_4_gram10_right :=
  run_from_zero row11985Orientation.signs 0 box11985_4_gram10_right

private def box11985_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram10_right 0 0 5 11 (-64837470614227) false).map Grid.toRows)
private def box11985_4_gram14_left : Option (Grid 12) := box11985_4_gram14_leftRows.map Grid.ofRows
private theorem box11985_4_gram14_left_eq : splitChild? row11985Orientation.signs box11985_4_gram10_right 0 0 5 11 (-64837470614227) false = box11985_4_gram14_left := by decide +kernel

private def box11985_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram10_right 0 0 5 11 (-64837470614227) true).map Grid.toRows)
private def box11985_4_gram14_right : Option (Grid 12) := box11985_4_gram14_rightRows.map Grid.ofRows
private theorem box11985_4_gram14_right_eq : splitChild? row11985Orientation.signs box11985_4_gram10_right 0 0 5 11 (-64837470614227) true = box11985_4_gram14_right := by decide +kernel

private theorem box11985_4_gram15_run : box11985_4_gram14_left.bind (run row11985Orientation.signs 0 0x0) = box11985_4_gram14_left :=
  run_from_zero row11985Orientation.signs 0 box11985_4_gram14_left

private def box11985_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram14_left 0 0 5 9 (-60896164979181) false).map Grid.toRows)
private def box11985_4_gram15_left : Option (Grid 12) := box11985_4_gram15_leftRows.map Grid.ofRows
private theorem box11985_4_gram15_left_eq : splitChild? row11985Orientation.signs box11985_4_gram14_left 0 0 5 9 (-60896164979181) false = box11985_4_gram15_left := by decide +kernel

private def box11985_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram14_left 0 0 5 9 (-60896164979181) true).map Grid.toRows)
private def box11985_4_gram15_right : Option (Grid 12) := box11985_4_gram15_rightRows.map Grid.ofRows
private theorem box11985_4_gram15_right_eq : splitChild? row11985Orientation.signs box11985_4_gram14_left 0 0 5 9 (-60896164979181) true = box11985_4_gram15_right := by decide +kernel

private theorem box11985_4_gram16_run : box11985_4_gram15_left.bind (run row11985Orientation.signs 0 0x0) = box11985_4_gram15_left :=
  run_from_zero row11985Orientation.signs 0 box11985_4_gram15_left

private def box11985_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram15_left 0 0 5 11 (-88303735957386) false).map Grid.toRows)
private def box11985_4_gram16_left : Option (Grid 12) := box11985_4_gram16_leftRows.map Grid.ofRows
private theorem box11985_4_gram16_left_eq : splitChild? row11985Orientation.signs box11985_4_gram15_left 0 0 5 11 (-88303735957386) false = box11985_4_gram16_left := by decide +kernel

private def box11985_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram15_left 0 0 5 11 (-88303735957386) true).map Grid.toRows)
private def box11985_4_gram16_right : Option (Grid 12) := box11985_4_gram16_rightRows.map Grid.ofRows
private theorem box11985_4_gram16_right_eq : splitChild? row11985Orientation.signs box11985_4_gram15_left 0 0 5 11 (-88303735957386) true = box11985_4_gram16_right := by decide +kernel

private def box11985_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram16_left.bind (run row11985Orientation.signs 16 0x76b2917292b6b29692b6b29692b6b296429674ba54ba92b6b296a7b592b5b495))).map Grid.toRows)
private def box11985_4_gram17_run0 : Option (Grid 12) := box11985_4_gram17_run0Rows.map Grid.ofRows
private theorem box11985_4_gram17_run0_eq : (box11985_4_gram16_left.bind (run row11985Orientation.signs 16 0x76b2917292b6b29692b6b29692b6b296429674ba54ba92b6b296a7b592b5b495)) = box11985_4_gram17_run0 := by decide +kernel

private theorem box11985_4_gram17_run : box11985_4_gram16_left.bind (run row11985Orientation.signs 16 0x76b2917292b6b29692b6b29692b6b296429674ba54ba92b6b296a7b592b5b495) = box11985_4_gram17_run0 :=
  box11985_4_gram17_run0_eq

private def box11985_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram17_run0 0 0 5 9 (-82391777504816) false).map Grid.toRows)
private def box11985_4_gram17_left : Option (Grid 12) := box11985_4_gram17_leftRows.map Grid.ofRows
private theorem box11985_4_gram17_left_eq : splitChild? row11985Orientation.signs box11985_4_gram17_run0 0 0 5 9 (-82391777504816) false = box11985_4_gram17_left := by decide +kernel

private def box11985_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram17_run0 0 0 5 9 (-82391777504816) true).map Grid.toRows)
private def box11985_4_gram17_right : Option (Grid 12) := box11985_4_gram17_rightRows.map Grid.ofRows
private theorem box11985_4_gram17_right_eq : splitChild? row11985Orientation.signs box11985_4_gram17_run0 0 0 5 9 (-82391777504816) true = box11985_4_gram17_right := by decide +kernel

private def box11985_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram17_left.bind (run row11985Orientation.signs 8 0xb572724174ba42b992b6b29692b5b495))).map Grid.toRows)
private def box11985_4_gram18_run0 : Option (Grid 12) := box11985_4_gram18_run0Rows.map Grid.ofRows
private theorem box11985_4_gram18_run0_eq : (box11985_4_gram17_left.bind (run row11985Orientation.signs 8 0xb572724174ba42b992b6b29692b5b495)) = box11985_4_gram18_run0 := by decide +kernel

private theorem box11985_4_gram18_run : box11985_4_gram17_left.bind (run row11985Orientation.signs 8 0xb572724174ba42b992b6b29692b5b495) = box11985_4_gram18_run0 :=
  box11985_4_gram18_run0_eq

def box11985_4_gram18 : Tree 12 := .close 8 0xb572724174ba42b992b6b29692b5b495
private theorem box11985_4_gram18_checked : box11985_4_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box11985_4_gram18_run (by decide +kernel)

private def box11985_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram17_right.bind (run row11985Orientation.signs 4 0xa19471947495a975))).map Grid.toRows)
private def box11985_4_gram19_run0 : Option (Grid 12) := box11985_4_gram19_run0Rows.map Grid.ofRows
private theorem box11985_4_gram19_run0_eq : (box11985_4_gram17_right.bind (run row11985Orientation.signs 4 0xa19471947495a975)) = box11985_4_gram19_run0 := by decide +kernel

private theorem box11985_4_gram19_run : box11985_4_gram17_right.bind (run row11985Orientation.signs 4 0xa19471947495a975) = box11985_4_gram19_run0 :=
  box11985_4_gram19_run0_eq

private def box11985_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram19_run0 0 0 5 11 (-100036868628965) false).map Grid.toRows)
private def box11985_4_gram19_left : Option (Grid 12) := box11985_4_gram19_leftRows.map Grid.ofRows
private theorem box11985_4_gram19_left_eq : splitChild? row11985Orientation.signs box11985_4_gram19_run0 0 0 5 11 (-100036868628965) false = box11985_4_gram19_left := by decide +kernel

private def box11985_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram19_run0 0 0 5 11 (-100036868628965) true).map Grid.toRows)
private def box11985_4_gram19_right : Option (Grid 12) := box11985_4_gram19_rightRows.map Grid.ofRows
private theorem box11985_4_gram19_right_eq : splitChild? row11985Orientation.signs box11985_4_gram19_run0 0 0 5 11 (-100036868628965) true = box11985_4_gram19_right := by decide +kernel

private def box11985_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram19_left.bind (run row11985Orientation.signs 17 0x2174749242719741724174ba42b991a7429792b674a6b296a9b5a7b597b592b5b495))).map Grid.toRows)
private def box11985_4_gram20_run0 : Option (Grid 12) := box11985_4_gram20_run0Rows.map Grid.ofRows
private theorem box11985_4_gram20_run0_eq : (box11985_4_gram19_left.bind (run row11985Orientation.signs 17 0x2174749242719741724174ba42b991a7429792b674a6b296a9b5a7b597b592b5b495)) = box11985_4_gram20_run0 := by decide +kernel

private theorem box11985_4_gram20_run : box11985_4_gram19_left.bind (run row11985Orientation.signs 17 0x2174749242719741724174ba42b991a7429792b674a6b296a9b5a7b597b592b5b495) = box11985_4_gram20_run0 :=
  box11985_4_gram20_run0_eq

def box11985_4_gram20 : Tree 12 := .close 17 0x2174749242719741724174ba42b991a7429792b674a6b296a9b5a7b597b592b5b495
private theorem box11985_4_gram20_checked : box11985_4_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box11985_4_gram20_run (by decide +kernel)

private def box11985_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram19_right.bind (run row11985Orientation.signs 8 0x974174ba91a7a197a9b5a7b597b5b495))).map Grid.toRows)
private def box11985_4_gram21_run0 : Option (Grid 12) := box11985_4_gram21_run0Rows.map Grid.ofRows
private theorem box11985_4_gram21_run0_eq : (box11985_4_gram19_right.bind (run row11985Orientation.signs 8 0x974174ba91a7a197a9b5a7b597b5b495)) = box11985_4_gram21_run0 := by decide +kernel

private theorem box11985_4_gram21_run : box11985_4_gram19_right.bind (run row11985Orientation.signs 8 0x974174ba91a7a197a9b5a7b597b5b495) = box11985_4_gram21_run0 :=
  box11985_4_gram21_run0_eq

def box11985_4_gram21 : Tree 12 := .close 8 0x974174ba91a7a197a9b5a7b597b5b495
private theorem box11985_4_gram21_checked : box11985_4_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box11985_4_gram21_run (by decide +kernel)

def box11985_4_gram19 : Tree 12 := .split 4 0xa19471947495a975 5 11 (-100036868628965) box11985_4_gram20 box11985_4_gram21
private theorem box11985_4_gram19_checked : box11985_4_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box11985_4_gram19_run box11985_4_gram19_left_eq box11985_4_gram19_right_eq box11985_4_gram20_checked box11985_4_gram21_checked

def box11985_4_gram17 : Tree 12 := .split 16 0x76b2917292b6b29692b6b29692b6b296429674ba54ba92b6b296a7b592b5b495 5 9 (-82391777504816) box11985_4_gram18 box11985_4_gram19
private theorem box11985_4_gram17_checked : box11985_4_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box11985_4_gram17_run box11985_4_gram17_left_eq box11985_4_gram17_right_eq box11985_4_gram18_checked box11985_4_gram19_checked

private def box11985_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_4_gram22_run0 : Option (Grid 12) := box11985_4_gram22_run0Rows.map Grid.ofRows
private theorem box11985_4_gram22_run0_eq : (box11985_4_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_4_gram22_run0 := by decide +kernel

private theorem box11985_4_gram22_run : box11985_4_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_4_gram22_run0 :=
  box11985_4_gram22_run0_eq

private def box11985_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram22_run0 0 0 5 9 (-82391777504816) false).map Grid.toRows)
private def box11985_4_gram22_left : Option (Grid 12) := box11985_4_gram22_leftRows.map Grid.ofRows
private theorem box11985_4_gram22_left_eq : splitChild? row11985Orientation.signs box11985_4_gram22_run0 0 0 5 9 (-82391777504816) false = box11985_4_gram22_left := by decide +kernel

private def box11985_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram22_run0 0 0 5 9 (-82391777504816) true).map Grid.toRows)
private def box11985_4_gram22_right : Option (Grid 12) := box11985_4_gram22_rightRows.map Grid.ofRows
private theorem box11985_4_gram22_right_eq : splitChild? row11985Orientation.signs box11985_4_gram22_run0 0 0 5 9 (-82391777504816) true = box11985_4_gram22_right := by decide +kernel

private def box11985_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram22_left.bind (run row11985Orientation.signs 8 0x917292b6b29692b6b29697b592b5b495))).map Grid.toRows)
private def box11985_4_gram23_run0 : Option (Grid 12) := box11985_4_gram23_run0Rows.map Grid.ofRows
private theorem box11985_4_gram23_run0_eq : (box11985_4_gram22_left.bind (run row11985Orientation.signs 8 0x917292b6b29692b6b29697b592b5b495)) = box11985_4_gram23_run0 := by decide +kernel

private theorem box11985_4_gram23_run : box11985_4_gram22_left.bind (run row11985Orientation.signs 8 0x917292b6b29692b6b29697b592b5b495) = box11985_4_gram23_run0 :=
  box11985_4_gram23_run0_eq

private def box11985_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram23_run0 0 0 5 11 (-76570603285807) false).map Grid.toRows)
private def box11985_4_gram23_left : Option (Grid 12) := box11985_4_gram23_leftRows.map Grid.ofRows
private theorem box11985_4_gram23_left_eq : splitChild? row11985Orientation.signs box11985_4_gram23_run0 0 0 5 11 (-76570603285807) false = box11985_4_gram23_left := by decide +kernel

private def box11985_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram23_run0 0 0 5 11 (-76570603285807) true).map Grid.toRows)
private def box11985_4_gram23_right : Option (Grid 12) := box11985_4_gram23_rightRows.map Grid.ofRows
private theorem box11985_4_gram23_right_eq : splitChild? row11985Orientation.signs box11985_4_gram23_run0 0 0 5 11 (-76570603285807) true = box11985_4_gram23_right := by decide +kernel

private def box11985_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram23_left.bind (run row11985Orientation.signs 9 0x9174917274ba92b6b296a7b597b592b5b495))).map Grid.toRows)
private def box11985_4_gram24_run0 : Option (Grid 12) := box11985_4_gram24_run0Rows.map Grid.ofRows
private theorem box11985_4_gram24_run0_eq : (box11985_4_gram23_left.bind (run row11985Orientation.signs 9 0x9174917274ba92b6b296a7b597b592b5b495)) = box11985_4_gram24_run0 := by decide +kernel

private theorem box11985_4_gram24_run : box11985_4_gram23_left.bind (run row11985Orientation.signs 9 0x9174917274ba92b6b296a7b597b592b5b495) = box11985_4_gram24_run0 :=
  box11985_4_gram24_run0_eq

def box11985_4_gram24 : Tree 12 := .close 9 0x9174917274ba92b6b296a7b597b592b5b495
private theorem box11985_4_gram24_checked : box11985_4_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box11985_4_gram24_run (by decide +kernel)

private def box11985_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram23_right.bind (run row11985Orientation.signs 8 0x91749172974174ba92b6b296a7b597b5))).map Grid.toRows)
private def box11985_4_gram25_run0 : Option (Grid 12) := box11985_4_gram25_run0Rows.map Grid.ofRows
private theorem box11985_4_gram25_run0_eq : (box11985_4_gram23_right.bind (run row11985Orientation.signs 8 0x91749172974174ba92b6b296a7b597b5)) = box11985_4_gram25_run0 := by decide +kernel

private theorem box11985_4_gram25_run : box11985_4_gram23_right.bind (run row11985Orientation.signs 8 0x91749172974174ba92b6b296a7b597b5) = box11985_4_gram25_run0 :=
  box11985_4_gram25_run0_eq

def box11985_4_gram25 : Tree 12 := .close 8 0x91749172974174ba92b6b296a7b597b5
private theorem box11985_4_gram25_checked : box11985_4_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box11985_4_gram25_run (by decide +kernel)

def box11985_4_gram23 : Tree 12 := .split 8 0x917292b6b29692b6b29697b592b5b495 5 11 (-76570603285807) box11985_4_gram24 box11985_4_gram25
private theorem box11985_4_gram23_checked : box11985_4_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box11985_4_gram23_run box11985_4_gram23_left_eq box11985_4_gram23_right_eq box11985_4_gram24_checked box11985_4_gram25_checked

private def box11985_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram22_right.bind (run row11985Orientation.signs 1 0xa975))).map Grid.toRows)
private def box11985_4_gram26_run0 : Option (Grid 12) := box11985_4_gram26_run0Rows.map Grid.ofRows
private theorem box11985_4_gram26_run0_eq : (box11985_4_gram22_right.bind (run row11985Orientation.signs 1 0xa975)) = box11985_4_gram26_run0 := by decide +kernel

private theorem box11985_4_gram26_run : box11985_4_gram22_right.bind (run row11985Orientation.signs 1 0xa975) = box11985_4_gram26_run0 :=
  box11985_4_gram26_run0_eq

private def box11985_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram26_run0 0 0 5 11 (-76570603285807) false).map Grid.toRows)
private def box11985_4_gram26_left : Option (Grid 12) := box11985_4_gram26_leftRows.map Grid.ofRows
private theorem box11985_4_gram26_left_eq : splitChild? row11985Orientation.signs box11985_4_gram26_run0 0 0 5 11 (-76570603285807) false = box11985_4_gram26_left := by decide +kernel

private def box11985_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram26_run0 0 0 5 11 (-76570603285807) true).map Grid.toRows)
private def box11985_4_gram26_right : Option (Grid 12) := box11985_4_gram26_rightRows.map Grid.ofRows
private theorem box11985_4_gram26_right_eq : splitChild? row11985Orientation.signs box11985_4_gram26_run0 0 0 5 11 (-76570603285807) true = box11985_4_gram26_right := by decide +kernel

private def box11985_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram26_left.bind (run row11985Orientation.signs 10 0x974191a791a4a194917274baa9b5a7b597b5b495))).map Grid.toRows)
private def box11985_4_gram27_run0 : Option (Grid 12) := box11985_4_gram27_run0Rows.map Grid.ofRows
private theorem box11985_4_gram27_run0_eq : (box11985_4_gram26_left.bind (run row11985Orientation.signs 10 0x974191a791a4a194917274baa9b5a7b597b5b495)) = box11985_4_gram27_run0 := by decide +kernel

private theorem box11985_4_gram27_run : box11985_4_gram26_left.bind (run row11985Orientation.signs 10 0x974191a791a4a194917274baa9b5a7b597b5b495) = box11985_4_gram27_run0 :=
  box11985_4_gram27_run0_eq

def box11985_4_gram27 : Tree 12 := .close 10 0x974191a791a4a194917274baa9b5a7b597b5b495
private theorem box11985_4_gram27_checked : box11985_4_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box11985_4_gram27_run (by decide +kernel)

private def box11985_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram26_right.bind (run row11985Orientation.signs 10 0x974191a7a1947194917274bab4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_4_gram28_run0 : Option (Grid 12) := box11985_4_gram28_run0Rows.map Grid.ofRows
private theorem box11985_4_gram28_run0_eq : (box11985_4_gram26_right.bind (run row11985Orientation.signs 10 0x974191a7a1947194917274bab4a9a9b5a7b597b5)) = box11985_4_gram28_run0 := by decide +kernel

private theorem box11985_4_gram28_run : box11985_4_gram26_right.bind (run row11985Orientation.signs 10 0x974191a7a1947194917274bab4a9a9b5a7b597b5) = box11985_4_gram28_run0 :=
  box11985_4_gram28_run0_eq

def box11985_4_gram28 : Tree 12 := .close 10 0x974191a7a1947194917274bab4a9a9b5a7b597b5
private theorem box11985_4_gram28_checked : box11985_4_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box11985_4_gram28_run (by decide +kernel)

def box11985_4_gram26 : Tree 12 := .split 1 0xa975 5 11 (-76570603285807) box11985_4_gram27 box11985_4_gram28
private theorem box11985_4_gram26_checked : box11985_4_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box11985_4_gram26_run box11985_4_gram26_left_eq box11985_4_gram26_right_eq box11985_4_gram27_checked box11985_4_gram28_checked

def box11985_4_gram22 : Tree 12 := .split 1 0xa7b5 5 9 (-82391777504816) box11985_4_gram23 box11985_4_gram26
private theorem box11985_4_gram22_checked : box11985_4_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box11985_4_gram22_run box11985_4_gram22_left_eq box11985_4_gram22_right_eq box11985_4_gram23_checked box11985_4_gram26_checked

def box11985_4_gram16 : Tree 12 := .split 0 0x0 5 11 (-88303735957386) box11985_4_gram17 box11985_4_gram22
private theorem box11985_4_gram16_checked : box11985_4_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box11985_4_gram16_run box11985_4_gram16_left_eq box11985_4_gram16_right_eq box11985_4_gram17_checked box11985_4_gram22_checked

private theorem box11985_4_gram29_run : box11985_4_gram15_right.bind (run row11985Orientation.signs 0 0x0) = box11985_4_gram15_right :=
  run_from_zero row11985Orientation.signs 0 box11985_4_gram15_right

private def box11985_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram15_right 0 0 5 11 (-88303735957386) false).map Grid.toRows)
private def box11985_4_gram29_left : Option (Grid 12) := box11985_4_gram29_leftRows.map Grid.ofRows
private theorem box11985_4_gram29_left_eq : splitChild? row11985Orientation.signs box11985_4_gram15_right 0 0 5 11 (-88303735957386) false = box11985_4_gram29_left := by decide +kernel

private def box11985_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram15_right 0 0 5 11 (-88303735957386) true).map Grid.toRows)
private def box11985_4_gram29_right : Option (Grid 12) := box11985_4_gram29_rightRows.map Grid.ofRows
private theorem box11985_4_gram29_right_eq : splitChild? row11985Orientation.signs box11985_4_gram15_right 0 0 5 11 (-88303735957386) true = box11985_4_gram29_right := by decide +kernel

private def box11985_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram29_left.bind (run row11985Orientation.signs 3 0x54baa7b5b495))).map Grid.toRows)
private def box11985_4_gram30_run0 : Option (Grid 12) := box11985_4_gram30_run0Rows.map Grid.ofRows
private theorem box11985_4_gram30_run0_eq : (box11985_4_gram29_left.bind (run row11985Orientation.signs 3 0x54baa7b5b495)) = box11985_4_gram30_run0 := by decide +kernel

private theorem box11985_4_gram30_run : box11985_4_gram29_left.bind (run row11985Orientation.signs 3 0x54baa7b5b495) = box11985_4_gram30_run0 :=
  box11985_4_gram30_run0_eq

private def box11985_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram30_run0 0 0 5 9 (-39400552453546) false).map Grid.toRows)
private def box11985_4_gram30_left : Option (Grid 12) := box11985_4_gram30_leftRows.map Grid.ofRows
private theorem box11985_4_gram30_left_eq : splitChild? row11985Orientation.signs box11985_4_gram30_run0 0 0 5 9 (-39400552453546) false = box11985_4_gram30_left := by decide +kernel

private def box11985_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram30_run0 0 0 5 9 (-39400552453546) true).map Grid.toRows)
private def box11985_4_gram30_right : Option (Grid 12) := box11985_4_gram30_rightRows.map Grid.ofRows
private theorem box11985_4_gram30_right_eq : splitChild? row11985Orientation.signs box11985_4_gram30_run0 0 0 5 9 (-39400552453546) true = box11985_4_gram30_right := by decide +kernel

private def box11985_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram30_left.bind (run row11985Orientation.signs 9 0xa19491a4917287ba54baa9b597b5b495a975))).map Grid.toRows)
private def box11985_4_gram31_run0 : Option (Grid 12) := box11985_4_gram31_run0Rows.map Grid.ofRows
private theorem box11985_4_gram31_run0_eq : (box11985_4_gram30_left.bind (run row11985Orientation.signs 9 0xa19491a4917287ba54baa9b597b5b495a975)) = box11985_4_gram31_run0 := by decide +kernel

private theorem box11985_4_gram31_run : box11985_4_gram30_left.bind (run row11985Orientation.signs 9 0xa19491a4917287ba54baa9b597b5b495a975) = box11985_4_gram31_run0 :=
  box11985_4_gram31_run0_eq

private def box11985_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram31_run0 0 0 5 11 (-100036868628965) false).map Grid.toRows)
private def box11985_4_gram31_left : Option (Grid 12) := box11985_4_gram31_leftRows.map Grid.ofRows
private theorem box11985_4_gram31_left_eq : splitChild? row11985Orientation.signs box11985_4_gram31_run0 0 0 5 11 (-100036868628965) false = box11985_4_gram31_left := by decide +kernel

private def box11985_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram31_run0 0 0 5 11 (-100036868628965) true).map Grid.toRows)
private def box11985_4_gram31_right : Option (Grid 12) := box11985_4_gram31_rightRows.map Grid.ofRows
private theorem box11985_4_gram31_right_eq : splitChild? row11985Orientation.signs box11985_4_gram31_run0 0 0 5 11 (-100036868628965) true = box11985_4_gram31_right := by decide +kernel

private def box11985_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram31_left.bind (run row11985Orientation.signs 9 0x9174718374ba91a781a7a7b597b587b5b495))).map Grid.toRows)
private def box11985_4_gram32_run0 : Option (Grid 12) := box11985_4_gram32_run0Rows.map Grid.ofRows
private theorem box11985_4_gram32_run0_eq : (box11985_4_gram31_left.bind (run row11985Orientation.signs 9 0x9174718374ba91a781a7a7b597b587b5b495)) = box11985_4_gram32_run0 := by decide +kernel

private theorem box11985_4_gram32_run : box11985_4_gram31_left.bind (run row11985Orientation.signs 9 0x9174718374ba91a781a7a7b597b587b5b495) = box11985_4_gram32_run0 :=
  box11985_4_gram32_run0_eq

def box11985_4_gram32 : Tree 12 := .close 9 0x9174718374ba91a781a7a7b597b587b5b495
private theorem box11985_4_gram32_checked : box11985_4_gram32.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box11985_4_gram32_run (by decide +kernel)

private def box11985_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram31_right.bind (run row11985Orientation.signs 7 0x917474ba91a7a9b5a7b597b5b495))).map Grid.toRows)
private def box11985_4_gram33_run0 : Option (Grid 12) := box11985_4_gram33_run0Rows.map Grid.ofRows
private theorem box11985_4_gram33_run0_eq : (box11985_4_gram31_right.bind (run row11985Orientation.signs 7 0x917474ba91a7a9b5a7b597b5b495)) = box11985_4_gram33_run0 := by decide +kernel

private theorem box11985_4_gram33_run : box11985_4_gram31_right.bind (run row11985Orientation.signs 7 0x917474ba91a7a9b5a7b597b5b495) = box11985_4_gram33_run0 :=
  box11985_4_gram33_run0_eq

def box11985_4_gram33 : Tree 12 := .close 7 0x917474ba91a7a9b5a7b597b5b495
private theorem box11985_4_gram33_checked : box11985_4_gram33.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box11985_4_gram33_run (by decide +kernel)

def box11985_4_gram31 : Tree 12 := .split 9 0xa19491a4917287ba54baa9b597b5b495a975 5 11 (-100036868628965) box11985_4_gram32 box11985_4_gram33
private theorem box11985_4_gram31_checked : box11985_4_gram31.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box11985_4_gram31_run box11985_4_gram31_left_eq box11985_4_gram31_right_eq box11985_4_gram32_checked box11985_4_gram33_checked

private def box11985_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram30_right.bind (run row11985Orientation.signs 22 0x51bab197519751a4b194a19471949172213051203210219774a67695926591a474ba65b9a9b597b57495a975))).map Grid.toRows)
private def box11985_4_gram34_run0 : Option (Grid 12) := box11985_4_gram34_run0Rows.map Grid.ofRows
private theorem box11985_4_gram34_run0_eq : (box11985_4_gram30_right.bind (run row11985Orientation.signs 22 0x51bab197519751a4b194a19471949172213051203210219774a67695926591a474ba65b9a9b597b57495a975)) = box11985_4_gram34_run0 := by decide +kernel

private theorem box11985_4_gram34_run : box11985_4_gram30_right.bind (run row11985Orientation.signs 22 0x51bab197519751a4b194a19471949172213051203210219774a67695926591a474ba65b9a9b597b57495a975) = box11985_4_gram34_run0 :=
  box11985_4_gram34_run0_eq

def box11985_4_gram34 : Tree 12 := .close 22 0x51bab197519751a4b194a19471949172213051203210219774a67695926591a474ba65b9a9b597b57495a975
private theorem box11985_4_gram34_checked : box11985_4_gram34.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box11985_4_gram34_run (by decide +kernel)

def box11985_4_gram30 : Tree 12 := .split 3 0x54baa7b5b495 5 9 (-39400552453546) box11985_4_gram31 box11985_4_gram34
private theorem box11985_4_gram30_checked : box11985_4_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box11985_4_gram30_run box11985_4_gram30_left_eq box11985_4_gram30_right_eq box11985_4_gram31_checked box11985_4_gram34_checked

private def box11985_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram29_right.bind (run row11985Orientation.signs 3 0x87ba74baa7b5))).map Grid.toRows)
private def box11985_4_gram35_run0 : Option (Grid 12) := box11985_4_gram35_run0Rows.map Grid.ofRows
private theorem box11985_4_gram35_run0_eq : (box11985_4_gram29_right.bind (run row11985Orientation.signs 3 0x87ba74baa7b5)) = box11985_4_gram35_run0 := by decide +kernel

private theorem box11985_4_gram35_run : box11985_4_gram29_right.bind (run row11985Orientation.signs 3 0x87ba74baa7b5) = box11985_4_gram35_run0 :=
  box11985_4_gram35_run0_eq

private def box11985_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram35_run0 0 0 5 9 (-39400552453546) false).map Grid.toRows)
private def box11985_4_gram35_left : Option (Grid 12) := box11985_4_gram35_leftRows.map Grid.ofRows
private theorem box11985_4_gram35_left_eq : splitChild? row11985Orientation.signs box11985_4_gram35_run0 0 0 5 9 (-39400552453546) false = box11985_4_gram35_left := by decide +kernel

private def box11985_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram35_run0 0 0 5 9 (-39400552453546) true).map Grid.toRows)
private def box11985_4_gram35_right : Option (Grid 12) := box11985_4_gram35_rightRows.map Grid.ofRows
private theorem box11985_4_gram35_right_eq : splitChild? row11985Orientation.signs box11985_4_gram35_run0 0 0 5 9 (-39400552453546) true = box11985_4_gram35_right := by decide +kernel

private def box11985_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram35_left.bind (run row11985Orientation.signs 25 0x40a1a0714071703171949172a052703274a1a27121303210a194917221303210219774a67695926591a465b9a9b597b5a975))).map Grid.toRows)
private def box11985_4_gram36_run0 : Option (Grid 12) := box11985_4_gram36_run0Rows.map Grid.ofRows
private theorem box11985_4_gram36_run0_eq : (box11985_4_gram35_left.bind (run row11985Orientation.signs 25 0x40a1a0714071703171949172a052703274a1a27121303210a194917221303210219774a67695926591a465b9a9b597b5a975)) = box11985_4_gram36_run0 := by decide +kernel

private theorem box11985_4_gram36_run : box11985_4_gram35_left.bind (run row11985Orientation.signs 25 0x40a1a0714071703171949172a052703274a1a27121303210a194917221303210219774a67695926591a465b9a9b597b5a975) = box11985_4_gram36_run0 :=
  box11985_4_gram36_run0_eq

def box11985_4_gram36 : Tree 12 := .close 25 0x40a1a0714071703171949172a052703274a1a27121303210a194917221303210219774a67695926591a465b9a9b597b5a975
private theorem box11985_4_gram36_checked : box11985_4_gram36.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box11985_4_gram36_run (by decide +kernel)

private def box11985_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram35_right.bind (run row11985Orientation.signs 20 0x904292714271213032104297219774a6429676957285926591a4a19465b9a9b587b5b8958295a975))).map Grid.toRows)
private def box11985_4_gram37_run0 : Option (Grid 12) := box11985_4_gram37_run0Rows.map Grid.ofRows
private theorem box11985_4_gram37_run0_eq : (box11985_4_gram35_right.bind (run row11985Orientation.signs 20 0x904292714271213032104297219774a6429676957285926591a4a19465b9a9b587b5b8958295a975)) = box11985_4_gram37_run0 := by decide +kernel

private theorem box11985_4_gram37_run : box11985_4_gram35_right.bind (run row11985Orientation.signs 20 0x904292714271213032104297219774a6429676957285926591a4a19465b9a9b587b5b8958295a975) = box11985_4_gram37_run0 :=
  box11985_4_gram37_run0_eq

def box11985_4_gram37 : Tree 12 := .close 20 0x904292714271213032104297219774a6429676957285926591a4a19465b9a9b587b5b8958295a975
private theorem box11985_4_gram37_checked : box11985_4_gram37.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box11985_4_gram37_run (by decide +kernel)

def box11985_4_gram35 : Tree 12 := .split 3 0x87ba74baa7b5 5 9 (-39400552453546) box11985_4_gram36 box11985_4_gram37
private theorem box11985_4_gram35_checked : box11985_4_gram35.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box11985_4_gram35_run box11985_4_gram35_left_eq box11985_4_gram35_right_eq box11985_4_gram36_checked box11985_4_gram37_checked

def box11985_4_gram29 : Tree 12 := .split 0 0x0 5 11 (-88303735957386) box11985_4_gram30 box11985_4_gram35
private theorem box11985_4_gram29_checked : box11985_4_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box11985_4_gram29_run box11985_4_gram29_left_eq box11985_4_gram29_right_eq box11985_4_gram30_checked box11985_4_gram35_checked

def box11985_4_gram15 : Tree 12 := .split 0 0x0 5 9 (-60896164979181) box11985_4_gram16 box11985_4_gram29
private theorem box11985_4_gram15_checked : box11985_4_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box11985_4_gram15_run box11985_4_gram15_left_eq box11985_4_gram15_right_eq box11985_4_gram16_checked box11985_4_gram29_checked

private def box11985_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram14_right.bind (run row11985Orientation.signs 10 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5))).map Grid.toRows)
private def box11985_4_gram38_run0 : Option (Grid 12) := box11985_4_gram38_run0Rows.map Grid.ofRows
private theorem box11985_4_gram38_run0_eq : (box11985_4_gram14_right.bind (run row11985Orientation.signs 10 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5)) = box11985_4_gram38_run0 := by decide +kernel

private theorem box11985_4_gram38_run : box11985_4_gram14_right.bind (run row11985Orientation.signs 10 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5) = box11985_4_gram38_run0 :=
  box11985_4_gram38_run0_eq

private def box11985_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram38_run0 0 0 5 9 (-60896164979181) false).map Grid.toRows)
private def box11985_4_gram38_left : Option (Grid 12) := box11985_4_gram38_leftRows.map Grid.ofRows
private theorem box11985_4_gram38_left_eq : splitChild? row11985Orientation.signs box11985_4_gram38_run0 0 0 5 9 (-60896164979181) false = box11985_4_gram38_left := by decide +kernel

private def box11985_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_4_gram38_run0 0 0 5 9 (-60896164979181) true).map Grid.toRows)
private def box11985_4_gram38_right : Option (Grid 12) := box11985_4_gram38_rightRows.map Grid.ofRows
private theorem box11985_4_gram38_right_eq : splitChild? row11985Orientation.signs box11985_4_gram38_run0 0 0 5 9 (-60896164979181) true = box11985_4_gram38_right := by decide +kernel

private def box11985_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram38_left.bind (run row11985Orientation.signs 6 0x31202197917474ba97b5b495))).map Grid.toRows)
private def box11985_4_gram39_run0 : Option (Grid 12) := box11985_4_gram39_run0Rows.map Grid.ofRows
private theorem box11985_4_gram39_run0_eq : (box11985_4_gram38_left.bind (run row11985Orientation.signs 6 0x31202197917474ba97b5b495)) = box11985_4_gram39_run0 := by decide +kernel

private theorem box11985_4_gram39_run : box11985_4_gram38_left.bind (run row11985Orientation.signs 6 0x31202197917474ba97b5b495) = box11985_4_gram39_run0 :=
  box11985_4_gram39_run0_eq

def box11985_4_gram39 : Tree 12 := .close 6 0x31202197917474ba97b5b495
private theorem box11985_4_gram39_checked : box11985_4_gram39.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box11985_4_gram39_run (by decide +kernel)

private def box11985_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_4_gram38_right.bind (run row11985Orientation.signs 15 0x9174917221303210219774a6927697b576b591a465b9b5a7a9b5a7b5a975))).map Grid.toRows)
private def box11985_4_gram40_run0 : Option (Grid 12) := box11985_4_gram40_run0Rows.map Grid.ofRows
private theorem box11985_4_gram40_run0_eq : (box11985_4_gram38_right.bind (run row11985Orientation.signs 15 0x9174917221303210219774a6927697b576b591a465b9b5a7a9b5a7b5a975)) = box11985_4_gram40_run0 := by decide +kernel

private theorem box11985_4_gram40_run : box11985_4_gram38_right.bind (run row11985Orientation.signs 15 0x9174917221303210219774a6927697b576b591a465b9b5a7a9b5a7b5a975) = box11985_4_gram40_run0 :=
  box11985_4_gram40_run0_eq

def box11985_4_gram40 : Tree 12 := .close 15 0x9174917221303210219774a6927697b576b591a465b9b5a7a9b5a7b5a975
private theorem box11985_4_gram40_checked : box11985_4_gram40.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box11985_4_gram40_run (by decide +kernel)

def box11985_4_gram38 : Tree 12 := .split 10 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5 5 9 (-60896164979181) box11985_4_gram39 box11985_4_gram40
private theorem box11985_4_gram38_checked : box11985_4_gram38.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box11985_4_gram38_run box11985_4_gram38_left_eq box11985_4_gram38_right_eq box11985_4_gram39_checked box11985_4_gram40_checked

def box11985_4_gram14 : Tree 12 := .split 0 0x0 5 11 (-64837470614227) box11985_4_gram15 box11985_4_gram38
private theorem box11985_4_gram14_checked : box11985_4_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box11985_4_gram14_run box11985_4_gram14_left_eq box11985_4_gram14_right_eq box11985_4_gram15_checked box11985_4_gram38_checked

def box11985_4_gram10 : Tree 12 := .split 0 0x0 5 9 (-103887390030451) box11985_4_gram11 box11985_4_gram14
private theorem box11985_4_gram10_checked : box11985_4_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_4_gram10_run box11985_4_gram10_left_eq box11985_4_gram10_right_eq box11985_4_gram11_checked box11985_4_gram14_checked

def box11985_4_gram0 : Tree 12 := .split 6 0x213092b6b276b37293723270 5 11 (-111770001300544) box11985_4_gram1 box11985_4_gram10
private theorem box11985_4_gram0_checked : box11985_4_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_4_start = true :=
  Tree.checkToFrom_split_eq box11985_4_gram0_run box11985_4_gram0_left_eq box11985_4_gram0_right_eq box11985_4_gram1_checked box11985_4_gram10_checked

def box11985_4 : CoherenceTree 12 := .box box11985_4_gram0

theorem box11985_4_checked : box11985_4.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11985_4_gram0)
    box11985_4_start_eq box11985_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
