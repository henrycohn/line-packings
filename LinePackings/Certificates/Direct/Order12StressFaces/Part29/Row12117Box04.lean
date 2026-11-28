module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12117_4_start : Option (Grid 12) := box12117_4_startRows.map Grid.ofRows
private theorem box12117_4_start_eq : (some (angleStart row12117Pattern row12117Cuts (205265626766245, 205635062673177))) = box12117_4_start := by decide +kernel

private def box12117_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_start.bind (run row12117Orientation.signs 11 0x81732130321063b7b38774a67496a96487b321305120))).map Grid.toRows)
private def box12117_4_gram0_run0 : Option (Grid 12) := box12117_4_gram0_run0Rows.map Grid.ofRows
private theorem box12117_4_gram0_run0_eq : (box12117_4_start.bind (run row12117Orientation.signs 11 0x81732130321063b7b38774a67496a96487b321305120)) = box12117_4_gram0_run0 := by decide +kernel

private theorem box12117_4_gram0_run : box12117_4_start.bind (run row12117Orientation.signs 11 0x81732130321063b7b38774a67496a96487b321305120) = box12117_4_gram0_run0 :=
  box12117_4_gram0_run0_eq

private def box12117_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram0_run0 0 0 5 9 (-111770001300544) false).map Grid.toRows)
private def box12117_4_gram0_left : Option (Grid 12) := box12117_4_gram0_leftRows.map Grid.ofRows
private theorem box12117_4_gram0_left_eq : splitChild? row12117Orientation.signs box12117_4_gram0_run0 0 0 5 9 (-111770001300544) false = box12117_4_gram0_left := by decide +kernel

private def box12117_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram0_run0 0 0 5 9 (-111770001300544) true).map Grid.toRows)
private def box12117_4_gram0_right : Option (Grid 12) := box12117_4_gram0_rightRows.map Grid.ofRows
private theorem box12117_4_gram0_right_eq : splitChild? row12117Orientation.signs box12117_4_gram0_run0 0 0 5 9 (-111770001300544) true = box12117_4_gram0_right := by decide +kernel

private def box12117_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram0_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_4_gram1_run0 : Option (Grid 12) := box12117_4_gram1_run0Rows.map Grid.ofRows
private theorem box12117_4_gram1_run0_eq : (box12117_4_gram0_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_4_gram1_run0 := by decide +kernel

private theorem box12117_4_gram1_run : box12117_4_gram0_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_4_gram1_run0 :=
  box12117_4_gram1_run0_eq

private def box12117_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram1_run0 0 0 5 11 (-81650891485489) false).map Grid.toRows)
private def box12117_4_gram1_left : Option (Grid 12) := box12117_4_gram1_leftRows.map Grid.ofRows
private theorem box12117_4_gram1_left_eq : splitChild? row12117Orientation.signs box12117_4_gram1_run0 0 0 5 11 (-81650891485489) false = box12117_4_gram1_left := by decide +kernel

private def box12117_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram1_run0 0 0 5 11 (-81650891485489) true).map Grid.toRows)
private def box12117_4_gram1_right : Option (Grid 12) := box12117_4_gram1_rightRows.map Grid.ofRows
private theorem box12117_4_gram1_right_eq : splitChild? row12117Orientation.signs box12117_4_gram1_run0 0 0 5 11 (-81650891485489) true = box12117_4_gram1_right := by decide +kernel

private def box12117_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495))).map Grid.toRows)
private def box12117_4_gram2_run0 : Option (Grid 12) := box12117_4_gram2_run0Rows.map Grid.ofRows
private theorem box12117_4_gram2_run0_eq : (box12117_4_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495)) = box12117_4_gram2_run0 := by decide +kernel

private theorem box12117_4_gram2_run : box12117_4_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495) = box12117_4_gram2_run0 :=
  box12117_4_gram2_run0_eq

def box12117_4_gram2 : Tree 12 := .close 10 0x3120219772969174725454ba75b974b992b5b495
private theorem box12117_4_gram2_checked : box12117_4_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram2_run (by decide +kernel)

private theorem box12117_4_gram3_run : box12117_4_gram1_right.bind (run row12117Orientation.signs 0 0x0) = box12117_4_gram1_right :=
  run_from_zero row12117Orientation.signs 0 box12117_4_gram1_right

private def box12117_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram1_right 0 0 5 9 (-158702531986861) false).map Grid.toRows)
private def box12117_4_gram3_left : Option (Grid 12) := box12117_4_gram3_leftRows.map Grid.ofRows
private theorem box12117_4_gram3_left_eq : splitChild? row12117Orientation.signs box12117_4_gram1_right 0 0 5 9 (-158702531986861) false = box12117_4_gram3_left := by decide +kernel

private def box12117_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram1_right 0 0 5 9 (-158702531986861) true).map Grid.toRows)
private def box12117_4_gram3_right : Option (Grid 12) := box12117_4_gram3_rightRows.map Grid.ofRows
private theorem box12117_4_gram3_right_eq : splitChild? row12117Orientation.signs box12117_4_gram1_right 0 0 5 9 (-158702531986861) true = box12117_4_gram3_right := by decide +kernel

private def box12117_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram3_left.bind (run row12117Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12117_4_gram4_run0 : Option (Grid 12) := box12117_4_gram4_run0Rows.map Grid.ofRows
private theorem box12117_4_gram4_run0_eq : (box12117_4_gram3_left.bind (run row12117Orientation.signs 1 0xa095)) = box12117_4_gram4_run0 := by decide +kernel

private theorem box12117_4_gram4_run : box12117_4_gram3_left.bind (run row12117Orientation.signs 1 0xa095) = box12117_4_gram4_run0 :=
  box12117_4_gram4_run0_eq

def box12117_4_gram4 : Tree 12 := .close 1 0xa095
private theorem box12117_4_gram4_checked : box12117_4_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram4_run (by decide +kernel)

private theorem box12117_4_gram5_run : box12117_4_gram3_right.bind (run row12117Orientation.signs 0 0x0) = box12117_4_gram3_right :=
  run_from_zero row12117Orientation.signs 0 box12117_4_gram3_right

private def box12117_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram3_right 0 0 5 11 (-49777915706700) false).map Grid.toRows)
private def box12117_4_gram5_left : Option (Grid 12) := box12117_4_gram5_leftRows.map Grid.ofRows
private theorem box12117_4_gram5_left_eq : splitChild? row12117Orientation.signs box12117_4_gram3_right 0 0 5 11 (-49777915706700) false = box12117_4_gram5_left := by decide +kernel

private def box12117_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram3_right 0 0 5 11 (-49777915706700) true).map Grid.toRows)
private def box12117_4_gram5_right : Option (Grid 12) := box12117_4_gram5_rightRows.map Grid.ofRows
private theorem box12117_4_gram5_right_eq : splitChild? row12117Orientation.signs box12117_4_gram3_right 0 0 5 11 (-49777915706700) true = box12117_4_gram5_right := by decide +kernel

private def box12117_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram5_left.bind (run row12117Orientation.signs 30 0x621021b551b4b1a46031519891b751b7b197a197b176b1a461a4619451949174a197619791a4a1977594a96454baa7b975b974b964b9a796a9b5b495))).map Grid.toRows)
private def box12117_4_gram6_run0 : Option (Grid 12) := box12117_4_gram6_run0Rows.map Grid.ofRows
private theorem box12117_4_gram6_run0_eq : (box12117_4_gram5_left.bind (run row12117Orientation.signs 30 0x621021b551b4b1a46031519891b751b7b197a197b176b1a461a4619451949174a197619791a4a1977594a96454baa7b975b974b964b9a796a9b5b495)) = box12117_4_gram6_run0 := by decide +kernel

private theorem box12117_4_gram6_run : box12117_4_gram5_left.bind (run row12117Orientation.signs 30 0x621021b551b4b1a46031519891b751b7b197a197b176b1a461a4619451949174a197619791a4a1977594a96454baa7b975b974b964b9a796a9b5b495) = box12117_4_gram6_run0 :=
  box12117_4_gram6_run0_eq

def box12117_4_gram6 : Tree 12 := .close 30 0x621021b551b4b1a46031519891b751b7b197a197b176b1a461a4619451949174a197619791a4a1977594a96454baa7b975b974b964b9a796a9b5b495
private theorem box12117_4_gram6_checked : box12117_4_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram6_run (by decide +kernel)

private def box12117_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram5_right.bind (run row12117Orientation.signs 24 0x51b2b1522130321021b851985197b1769176b1a461a451a46194a197619791a4a19791a475baa7b9a197a796a9b582b5))).map Grid.toRows)
private def box12117_4_gram7_run0 : Option (Grid 12) := box12117_4_gram7_run0Rows.map Grid.ofRows
private theorem box12117_4_gram7_run0_eq : (box12117_4_gram5_right.bind (run row12117Orientation.signs 24 0x51b2b1522130321021b851985197b1769176b1a461a451a46194a197619791a4a19791a475baa7b9a197a796a9b582b5)) = box12117_4_gram7_run0 := by decide +kernel

private theorem box12117_4_gram7_run : box12117_4_gram5_right.bind (run row12117Orientation.signs 24 0x51b2b1522130321021b851985197b1769176b1a461a451a46194a197619791a4a19791a475baa7b9a197a796a9b582b5) = box12117_4_gram7_run0 :=
  box12117_4_gram7_run0_eq

def box12117_4_gram7 : Tree 12 := .close 24 0x51b2b1522130321021b851985197b1769176b1a461a451a46194a197619791a4a19791a475baa7b9a197a796a9b582b5
private theorem box12117_4_gram7_checked : box12117_4_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box12117_4_gram7_run (by decide +kernel)

def box12117_4_gram5 : Tree 12 := .split 0 0x0 5 11 (-49777915706700) box12117_4_gram6 box12117_4_gram7
private theorem box12117_4_gram5_checked : box12117_4_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box12117_4_gram5_run box12117_4_gram5_left_eq box12117_4_gram5_right_eq box12117_4_gram6_checked box12117_4_gram7_checked

def box12117_4_gram3 : Tree 12 := .split 0 0x0 5 9 (-158702531986861) box12117_4_gram4 box12117_4_gram5
private theorem box12117_4_gram3_checked : box12117_4_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box12117_4_gram3_run box12117_4_gram3_left_eq box12117_4_gram3_right_eq box12117_4_gram4_checked box12117_4_gram5_checked

def box12117_4_gram1 : Tree 12 := .split 1 0xb495 5 11 (-81650891485489) box12117_4_gram2 box12117_4_gram3
private theorem box12117_4_gram1_checked : box12117_4_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_4_gram1_run box12117_4_gram1_left_eq box12117_4_gram1_right_eq box12117_4_gram2_checked box12117_4_gram3_checked

private theorem box12117_4_gram8_run : box12117_4_gram0_right.bind (run row12117Orientation.signs 0 0x0) = box12117_4_gram0_right :=
  run_from_zero row12117Orientation.signs 0 box12117_4_gram0_right

private def box12117_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram0_right 0 0 5 11 (-111770001300544) false).map Grid.toRows)
private def box12117_4_gram8_left : Option (Grid 12) := box12117_4_gram8_leftRows.map Grid.ofRows
private theorem box12117_4_gram8_left_eq : splitChild? row12117Orientation.signs box12117_4_gram0_right 0 0 5 11 (-111770001300544) false = box12117_4_gram8_left := by decide +kernel

private def box12117_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram0_right 0 0 5 11 (-111770001300544) true).map Grid.toRows)
private def box12117_4_gram8_right : Option (Grid 12) := box12117_4_gram8_rightRows.map Grid.ofRows
private theorem box12117_4_gram8_right_eq : splitChild? row12117Orientation.signs box12117_4_gram0_right 0 0 5 11 (-111770001300544) true = box12117_4_gram8_right := by decide +kernel

private def box12117_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram8_left.bind (run row12117Orientation.signs 5 0x54bab5a8a8b5b8a5b495))).map Grid.toRows)
private def box12117_4_gram9_run0 : Option (Grid 12) := box12117_4_gram9_run0Rows.map Grid.ofRows
private theorem box12117_4_gram9_run0_eq : (box12117_4_gram8_left.bind (run row12117Orientation.signs 5 0x54bab5a8a8b5b8a5b495)) = box12117_4_gram9_run0 := by decide +kernel

private theorem box12117_4_gram9_run : box12117_4_gram8_left.bind (run row12117Orientation.signs 5 0x54bab5a8a8b5b8a5b495) = box12117_4_gram9_run0 :=
  box12117_4_gram9_run0_eq

private def box12117_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram9_run0 0 0 5 9 (-64837470614227) false).map Grid.toRows)
private def box12117_4_gram9_left : Option (Grid 12) := box12117_4_gram9_leftRows.map Grid.ofRows
private theorem box12117_4_gram9_left_eq : splitChild? row12117Orientation.signs box12117_4_gram9_run0 0 0 5 9 (-64837470614227) false = box12117_4_gram9_left := by decide +kernel

private def box12117_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram9_run0 0 0 5 9 (-64837470614227) true).map Grid.toRows)
private def box12117_4_gram9_right : Option (Grid 12) := box12117_4_gram9_rightRows.map Grid.ofRows
private theorem box12117_4_gram9_right_eq : splitChild? row12117Orientation.signs box12117_4_gram9_run0 0 0 5 9 (-64837470614227) true = box12117_4_gram9_right := by decide +kernel

private def box12117_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram9_left.bind (run row12117Orientation.signs 4 0x729672b992b5b495))).map Grid.toRows)
private def box12117_4_gram10_run0 : Option (Grid 12) := box12117_4_gram10_run0Rows.map Grid.ofRows
private theorem box12117_4_gram10_run0_eq : (box12117_4_gram9_left.bind (run row12117Orientation.signs 4 0x729672b992b5b495)) = box12117_4_gram10_run0 := by decide +kernel

private theorem box12117_4_gram10_run : box12117_4_gram9_left.bind (run row12117Orientation.signs 4 0x729672b992b5b495) = box12117_4_gram10_run0 :=
  box12117_4_gram10_run0_eq

private def box12117_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram10_run0 0 0 5 11 (-137446224619817) false).map Grid.toRows)
private def box12117_4_gram10_left : Option (Grid 12) := box12117_4_gram10_leftRows.map Grid.ofRows
private theorem box12117_4_gram10_left_eq : splitChild? row12117Orientation.signs box12117_4_gram10_run0 0 0 5 11 (-137446224619817) false = box12117_4_gram10_left := by decide +kernel

private def box12117_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram10_run0 0 0 5 11 (-137446224619817) true).map Grid.toRows)
private def box12117_4_gram10_right : Option (Grid 12) := box12117_4_gram10_rightRows.map Grid.ofRows
private theorem box12117_4_gram10_right_eq : splitChild? row12117Orientation.signs box12117_4_gram10_run0 0 0 5 11 (-137446224619817) true = box12117_4_gram10_right := by decide +kernel

private def box12117_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram10_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_4_gram11_run0 : Option (Grid 12) := box12117_4_gram11_run0Rows.map Grid.ofRows
private theorem box12117_4_gram11_run0_eq : (box12117_4_gram10_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_4_gram11_run0 := by decide +kernel

private theorem box12117_4_gram11_run : box12117_4_gram10_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_4_gram11_run0 :=
  box12117_4_gram11_run0_eq

def box12117_4_gram11 : Tree 12 := .close 1 0xb8a5
private theorem box12117_4_gram11_checked : box12117_4_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram11_run (by decide +kernel)

private def box12117_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram10_right.bind (run row12117Orientation.signs 26 0x43a664b9a3b863b7b4a5a9648173b37254ba64b932b8b4a5b372213054ba32b8b4a5b37254ba32b887b3b183b37232b8a8b582b5))).map Grid.toRows)
private def box12117_4_gram12_run0 : Option (Grid 12) := box12117_4_gram12_run0Rows.map Grid.ofRows
private theorem box12117_4_gram12_run0_eq : (box12117_4_gram10_right.bind (run row12117Orientation.signs 26 0x43a664b9a3b863b7b4a5a9648173b37254ba64b932b8b4a5b372213054ba32b8b4a5b37254ba32b887b3b183b37232b8a8b582b5)) = box12117_4_gram12_run0 := by decide +kernel

private theorem box12117_4_gram12_run : box12117_4_gram10_right.bind (run row12117Orientation.signs 26 0x43a664b9a3b863b7b4a5a9648173b37254ba64b932b8b4a5b372213054ba32b8b4a5b37254ba32b887b3b183b37232b8a8b582b5) = box12117_4_gram12_run0 :=
  box12117_4_gram12_run0_eq

private def box12117_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram12_run0 0 0 5 9 (-88303735957386) false).map Grid.toRows)
private def box12117_4_gram12_left : Option (Grid 12) := box12117_4_gram12_leftRows.map Grid.ofRows
private theorem box12117_4_gram12_left_eq : splitChild? row12117Orientation.signs box12117_4_gram12_run0 0 0 5 9 (-88303735957386) false = box12117_4_gram12_left := by decide +kernel

private def box12117_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram12_run0 0 0 5 9 (-88303735957386) true).map Grid.toRows)
private def box12117_4_gram12_right : Option (Grid 12) := box12117_4_gram12_rightRows.map Grid.ofRows
private theorem box12117_4_gram12_right_eq : splitChild? row12117Orientation.signs box12117_4_gram12_run0 0 0 5 9 (-88303735957386) true = box12117_4_gram12_right := by decide +kernel

private def box12117_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram12_left.bind (run row12117Orientation.signs 12 0x21b77296b1a4a19492749174427174b942b6a9b542b5b495))).map Grid.toRows)
private def box12117_4_gram13_run0 : Option (Grid 12) := box12117_4_gram13_run0Rows.map Grid.ofRows
private theorem box12117_4_gram13_run0_eq : (box12117_4_gram12_left.bind (run row12117Orientation.signs 12 0x21b77296b1a4a19492749174427174b942b6a9b542b5b495)) = box12117_4_gram13_run0 := by decide +kernel

private theorem box12117_4_gram13_run : box12117_4_gram12_left.bind (run row12117Orientation.signs 12 0x21b77296b1a4a19492749174427174b942b6a9b542b5b495) = box12117_4_gram13_run0 :=
  box12117_4_gram13_run0_eq

def box12117_4_gram13 : Tree 12 := .close 12 0x21b77296b1a4a19492749174427174b942b6a9b542b5b495
private theorem box12117_4_gram13_checked : box12117_4_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram13_run (by decide +kernel)

private def box12117_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram12_right.bind (run row12117Orientation.signs 12 0x4310403143104031431086954031431075b965b975964031))).map Grid.toRows)
private def box12117_4_gram14_run0 : Option (Grid 12) := box12117_4_gram14_run0Rows.map Grid.ofRows
private theorem box12117_4_gram14_run0_eq : (box12117_4_gram12_right.bind (run row12117Orientation.signs 12 0x4310403143104031431086954031431075b965b975964031)) = box12117_4_gram14_run0 := by decide +kernel

private theorem box12117_4_gram14_run : box12117_4_gram12_right.bind (run row12117Orientation.signs 12 0x4310403143104031431086954031431075b965b975964031) = box12117_4_gram14_run0 :=
  box12117_4_gram14_run0_eq

private def box12117_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram14_run0 0 0 5 11 (-124608112960181) false).map Grid.toRows)
private def box12117_4_gram14_left : Option (Grid 12) := box12117_4_gram14_leftRows.map Grid.ofRows
private theorem box12117_4_gram14_left_eq : splitChild? row12117Orientation.signs box12117_4_gram14_run0 0 0 5 11 (-124608112960181) false = box12117_4_gram14_left := by decide +kernel

private def box12117_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram14_run0 0 0 5 11 (-124608112960181) true).map Grid.toRows)
private def box12117_4_gram14_right : Option (Grid 12) := box12117_4_gram14_rightRows.map Grid.ofRows
private theorem box12117_4_gram14_right_eq : splitChild? row12117Orientation.signs box12117_4_gram14_run0 0 0 5 11 (-124608112960181) true = box12117_4_gram14_right := by decide +kernel

private def box12117_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram14_left.bind (run row12117Orientation.signs 13 0xb1949174b1729172213074b932b8729692b582b5b8a5b4a5b495))).map Grid.toRows)
private def box12117_4_gram15_run0 : Option (Grid 12) := box12117_4_gram15_run0Rows.map Grid.ofRows
private theorem box12117_4_gram15_run0_eq : (box12117_4_gram14_left.bind (run row12117Orientation.signs 13 0xb1949174b1729172213074b932b8729692b582b5b8a5b4a5b495)) = box12117_4_gram15_run0 := by decide +kernel

private theorem box12117_4_gram15_run : box12117_4_gram14_left.bind (run row12117Orientation.signs 13 0xb1949174b1729172213074b932b8729692b582b5b8a5b4a5b495) = box12117_4_gram15_run0 :=
  box12117_4_gram15_run0_eq

def box12117_4_gram15 : Tree 12 := .close 13 0xb1949174b1729172213074b932b8729692b582b5b8a5b4a5b495
private theorem box12117_4_gram15_checked : box12117_4_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram15_run (by decide +kernel)

private def box12117_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram14_right.bind (run row12117Orientation.signs 32 0x71427432713272b14271425121303210b1a821b7a197519743a642a6a2b5b1a491a451a4a964213074b964b9a7b8a6b8a3b8a2b832b8a197a9b5a8b5a7b582b5b4a5))).map Grid.toRows)
private def box12117_4_gram16_run0 : Option (Grid 12) := box12117_4_gram16_run0Rows.map Grid.ofRows
private theorem box12117_4_gram16_run0_eq : (box12117_4_gram14_right.bind (run row12117Orientation.signs 32 0x71427432713272b14271425121303210b1a821b7a197519743a642a6a2b5b1a491a451a4a964213074b964b9a7b8a6b8a3b8a2b832b8a197a9b5a8b5a7b582b5b4a5)) = box12117_4_gram16_run0 := by decide +kernel

private def box12117_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram16_run0.bind (run row12117Orientation.signs 1 0x7142))).map Grid.toRows)
private def box12117_4_gram16_run32 : Option (Grid 12) := box12117_4_gram16_run32Rows.map Grid.ofRows
private theorem box12117_4_gram16_run32_eq : (box12117_4_gram16_run0.bind (run row12117Orientation.signs 1 0x7142)) = box12117_4_gram16_run32 := by decide +kernel

private theorem box12117_4_gram16_run : box12117_4_gram14_right.bind (run row12117Orientation.signs 33 0x71427432713272b14271425121303210b1a821b7a197519743a642a6a2b5b1a491a451a4a964213074b964b9a7b8a6b8a3b8a2b832b8a197a9b5a8b5a7b582b5b4a5) = box12117_4_gram16_run32 :=
  run_from_eq row12117Orientation.signs 32 1 0x71427432713272b14271425121303210b1a821b7a197519743a642a6a2b5b1a491a451a4a964213074b964b9a7b8a6b8a3b8a2b832b8a197a9b5a8b5a7b582b5b4a5 box12117_4_gram16_run0_eq (box12117_4_gram16_run32_eq)

def box12117_4_gram16 : Tree 12 := .close 33 0x71427432713272b14271425121303210b1a821b7a197519743a642a6a2b5b1a491a451a4a964213074b964b9a7b8a6b8a3b8a2b832b8a197a9b5a8b5a7b582b5b4a5
private theorem box12117_4_gram16_checked : box12117_4_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box12117_4_gram16_run (by decide +kernel)

def box12117_4_gram14 : Tree 12 := .split 12 0x4310403143104031431086954031431075b965b975964031 5 11 (-124608112960181) box12117_4_gram15 box12117_4_gram16
private theorem box12117_4_gram14_checked : box12117_4_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box12117_4_gram14_run box12117_4_gram14_left_eq box12117_4_gram14_right_eq box12117_4_gram15_checked box12117_4_gram16_checked

def box12117_4_gram12 : Tree 12 := .split 26 0x43a664b9a3b863b7b4a5a9648173b37254ba64b932b8b4a5b372213054ba32b8b4a5b37254ba32b887b3b183b37232b8a8b582b5 5 9 (-88303735957386) box12117_4_gram13 box12117_4_gram14
private theorem box12117_4_gram12_checked : box12117_4_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box12117_4_gram12_run box12117_4_gram12_left_eq box12117_4_gram12_right_eq box12117_4_gram13_checked box12117_4_gram14_checked

def box12117_4_gram10 : Tree 12 := .split 4 0x729672b992b5b495 5 11 (-137446224619817) box12117_4_gram11 box12117_4_gram12
private theorem box12117_4_gram10_checked : box12117_4_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box12117_4_gram10_run box12117_4_gram10_left_eq box12117_4_gram10_right_eq box12117_4_gram11_checked box12117_4_gram12_checked

private def box12117_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram9_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_4_gram17_run0 : Option (Grid 12) := box12117_4_gram17_run0Rows.map Grid.ofRows
private theorem box12117_4_gram17_run0_eq : (box12117_4_gram9_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_4_gram17_run0 := by decide +kernel

private theorem box12117_4_gram17_run : box12117_4_gram9_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_4_gram17_run0 :=
  box12117_4_gram17_run0_eq

private def box12117_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram17_run0 0 0 5 11 (-141820553429960) false).map Grid.toRows)
private def box12117_4_gram17_left : Option (Grid 12) := box12117_4_gram17_leftRows.map Grid.ofRows
private theorem box12117_4_gram17_left_eq : splitChild? row12117Orientation.signs box12117_4_gram17_run0 0 0 5 11 (-141820553429960) false = box12117_4_gram17_left := by decide +kernel

private def box12117_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram17_run0 0 0 5 11 (-141820553429960) true).map Grid.toRows)
private def box12117_4_gram17_right : Option (Grid 12) := box12117_4_gram17_rightRows.map Grid.ofRows
private theorem box12117_4_gram17_right_eq : splitChild? row12117Orientation.signs box12117_4_gram17_run0 0 0 5 11 (-141820553429960) true = box12117_4_gram17_right := by decide +kernel

private def box12117_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram17_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_4_gram18_run0 : Option (Grid 12) := box12117_4_gram18_run0Rows.map Grid.ofRows
private theorem box12117_4_gram18_run0_eq : (box12117_4_gram17_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_4_gram18_run0 := by decide +kernel

private theorem box12117_4_gram18_run : box12117_4_gram17_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_4_gram18_run0 :=
  box12117_4_gram18_run0_eq

def box12117_4_gram18 : Tree 12 := .close 1 0xb8a5
private theorem box12117_4_gram18_checked : box12117_4_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram18_run (by decide +kernel)

private theorem box12117_4_gram19_run : box12117_4_gram17_right.bind (run row12117Orientation.signs 0 0x0) = box12117_4_gram17_right :=
  run_from_zero row12117Orientation.signs 0 box12117_4_gram17_right

private def box12117_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram17_right 0 0 5 9 (-41371205271069) false).map Grid.toRows)
private def box12117_4_gram19_left : Option (Grid 12) := box12117_4_gram19_leftRows.map Grid.ofRows
private theorem box12117_4_gram19_left_eq : splitChild? row12117Orientation.signs box12117_4_gram17_right 0 0 5 9 (-41371205271069) false = box12117_4_gram19_left := by decide +kernel

private def box12117_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram17_right 0 0 5 9 (-41371205271069) true).map Grid.toRows)
private def box12117_4_gram19_right : Option (Grid 12) := box12117_4_gram19_rightRows.map Grid.ofRows
private theorem box12117_4_gram19_right_eq : splitChild? row12117Orientation.signs box12117_4_gram17_right 0 0 5 9 (-41371205271069) true = box12117_4_gram19_right := by decide +kernel

private def box12117_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram19_left.bind (run row12117Orientation.signs 32 0x4065605450626054506260545062403143106054506240314310605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495))).map Grid.toRows)
private def box12117_4_gram20_run0 : Option (Grid 12) := box12117_4_gram20_run0Rows.map Grid.ofRows
private theorem box12117_4_gram20_run0_eq : (box12117_4_gram19_left.bind (run row12117Orientation.signs 32 0x4065605450626054506260545062403143106054506240314310605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495)) = box12117_4_gram20_run0 := by decide +kernel

private def box12117_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram20_run0.bind (run row12117Orientation.signs 5 0x40656054506260545062))).map Grid.toRows)
private def box12117_4_gram20_run32 : Option (Grid 12) := box12117_4_gram20_run32Rows.map Grid.ofRows
private theorem box12117_4_gram20_run32_eq : (box12117_4_gram20_run0.bind (run row12117Orientation.signs 5 0x40656054506260545062)) = box12117_4_gram20_run32 := by decide +kernel

private theorem box12117_4_gram20_run : box12117_4_gram19_left.bind (run row12117Orientation.signs 37 0x4065605450626054506260545062403143106054506240314310605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495) = box12117_4_gram20_run32 :=
  run_from_eq row12117Orientation.signs 32 5 0x4065605450626054506260545062403143106054506240314310605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495 box12117_4_gram20_run0_eq (box12117_4_gram20_run32_eq)

private def box12117_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram20_run32 0 0 5 11 (-126795277365252) false).map Grid.toRows)
private def box12117_4_gram20_left : Option (Grid 12) := box12117_4_gram20_leftRows.map Grid.ofRows
private theorem box12117_4_gram20_left_eq : splitChild? row12117Orientation.signs box12117_4_gram20_run32 0 0 5 11 (-126795277365252) false = box12117_4_gram20_left := by decide +kernel

private def box12117_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram20_run32 0 0 5 11 (-126795277365252) true).map Grid.toRows)
private def box12117_4_gram20_right : Option (Grid 12) := box12117_4_gram20_rightRows.map Grid.ofRows
private theorem box12117_4_gram20_right_eq : splitChild? row12117Orientation.signs box12117_4_gram20_run32 0 0 5 11 (-126795277365252) true = box12117_4_gram20_right := by decide +kernel

private def box12117_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram20_left.bind (run row12117Orientation.signs 21 0x807470646054748350624031431084ba54ba87b965b964b9a8b5b8a5b4a5b49540656054506240314310))).map Grid.toRows)
private def box12117_4_gram21_run0 : Option (Grid 12) := box12117_4_gram21_run0Rows.map Grid.ofRows
private theorem box12117_4_gram21_run0_eq : (box12117_4_gram20_left.bind (run row12117Orientation.signs 21 0x807470646054748350624031431084ba54ba87b965b964b9a8b5b8a5b4a5b49540656054506240314310)) = box12117_4_gram21_run0 := by decide +kernel

private theorem box12117_4_gram21_run : box12117_4_gram20_left.bind (run row12117Orientation.signs 21 0x807470646054748350624031431084ba54ba87b965b964b9a8b5b8a5b4a5b49540656054506240314310) = box12117_4_gram21_run0 :=
  box12117_4_gram21_run0_eq

def box12117_4_gram21 : Tree 12 := .close 21 0x807470646054748350624031431084ba54ba87b965b964b9a8b5b8a5b4a5b49540656054506240314310
private theorem box12117_4_gram21_checked : box12117_4_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram21_run (by decide +kernel)

private def box12117_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram20_right.bind (run row12117Orientation.signs 15 0x506460737043506243714031431074b964b9b49540656054506240314310))).map Grid.toRows)
private def box12117_4_gram22_run0 : Option (Grid 12) := box12117_4_gram22_run0Rows.map Grid.ofRows
private theorem box12117_4_gram22_run0_eq : (box12117_4_gram20_right.bind (run row12117Orientation.signs 15 0x506460737043506243714031431074b964b9b49540656054506240314310)) = box12117_4_gram22_run0 := by decide +kernel

private theorem box12117_4_gram22_run : box12117_4_gram20_right.bind (run row12117Orientation.signs 15 0x506460737043506243714031431074b964b9b49540656054506240314310) = box12117_4_gram22_run0 :=
  box12117_4_gram22_run0_eq

def box12117_4_gram22 : Tree 12 := .close 15 0x506460737043506243714031431074b964b9b49540656054506240314310
private theorem box12117_4_gram22_checked : box12117_4_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box12117_4_gram22_run (by decide +kernel)

def box12117_4_gram20 : Tree 12 := .split 37 0x4065605450626054506260545062403143106054506240314310605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495 5 11 (-126795277365252) box12117_4_gram21 box12117_4_gram22
private theorem box12117_4_gram20_checked : box12117_4_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box12117_4_gram20_run box12117_4_gram20_left_eq box12117_4_gram20_right_eq box12117_4_gram21_checked box12117_4_gram22_checked

private def box12117_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram19_right.bind (run row12117Orientation.signs 22 0x4098908590645064605440314310509890646054403143104371403184977495437175b965b974b9b4957495))).map Grid.toRows)
private def box12117_4_gram23_run0 : Option (Grid 12) := box12117_4_gram23_run0Rows.map Grid.ofRows
private theorem box12117_4_gram23_run0_eq : (box12117_4_gram19_right.bind (run row12117Orientation.signs 22 0x4098908590645064605440314310509890646054403143104371403184977495437175b965b974b9b4957495)) = box12117_4_gram23_run0 := by decide +kernel

private theorem box12117_4_gram23_run : box12117_4_gram19_right.bind (run row12117Orientation.signs 22 0x4098908590645064605440314310509890646054403143104371403184977495437175b965b974b9b4957495) = box12117_4_gram23_run0 :=
  box12117_4_gram23_run0_eq

def box12117_4_gram23 : Tree 12 := .close 22 0x4098908590645064605440314310509890646054403143104371403184977495437175b965b974b9b4957495
private theorem box12117_4_gram23_checked : box12117_4_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box12117_4_gram23_run (by decide +kernel)

def box12117_4_gram19 : Tree 12 := .split 0 0x0 5 9 (-41371205271069) box12117_4_gram20 box12117_4_gram23
private theorem box12117_4_gram19_checked : box12117_4_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box12117_4_gram19_run box12117_4_gram19_left_eq box12117_4_gram19_right_eq box12117_4_gram20_checked box12117_4_gram23_checked

def box12117_4_gram17 : Tree 12 := .split 1 0x7596 5 11 (-141820553429960) box12117_4_gram18 box12117_4_gram19
private theorem box12117_4_gram17_checked : box12117_4_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box12117_4_gram17_run box12117_4_gram17_left_eq box12117_4_gram17_right_eq box12117_4_gram18_checked box12117_4_gram19_checked

def box12117_4_gram9 : Tree 12 := .split 5 0x54bab5a8a8b5b8a5b495 5 9 (-64837470614227) box12117_4_gram10 box12117_4_gram17
private theorem box12117_4_gram9_checked : box12117_4_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box12117_4_gram9_run box12117_4_gram9_left_eq box12117_4_gram9_right_eq box12117_4_gram10_checked box12117_4_gram17_checked

private theorem box12117_4_gram24_run : box12117_4_gram8_right.bind (run row12117Orientation.signs 0 0x0) = box12117_4_gram8_right :=
  run_from_zero row12117Orientation.signs 0 box12117_4_gram8_right

private def box12117_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram8_right 0 0 5 9 (-64837470614227) false).map Grid.toRows)
private def box12117_4_gram24_left : Option (Grid 12) := box12117_4_gram24_leftRows.map Grid.ofRows
private theorem box12117_4_gram24_left_eq : splitChild? row12117Orientation.signs box12117_4_gram8_right 0 0 5 9 (-64837470614227) false = box12117_4_gram24_left := by decide +kernel

private def box12117_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram8_right 0 0 5 9 (-64837470614227) true).map Grid.toRows)
private def box12117_4_gram24_right : Option (Grid 12) := box12117_4_gram24_rightRows.map Grid.ofRows
private theorem box12117_4_gram24_right_eq : splitChild? row12117Orientation.signs box12117_4_gram8_right 0 0 5 9 (-64837470614227) true = box12117_4_gram24_right := by decide +kernel

private def box12117_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram24_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_4_gram25_run0 : Option (Grid 12) := box12117_4_gram25_run0Rows.map Grid.ofRows
private theorem box12117_4_gram25_run0_eq : (box12117_4_gram24_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_4_gram25_run0 := by decide +kernel

private theorem box12117_4_gram25_run : box12117_4_gram24_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_4_gram25_run0 :=
  box12117_4_gram25_run0_eq

private def box12117_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram25_run0 0 0 5 11 (-64837470614227) false).map Grid.toRows)
private def box12117_4_gram25_left : Option (Grid 12) := box12117_4_gram25_leftRows.map Grid.ofRows
private theorem box12117_4_gram25_left_eq : splitChild? row12117Orientation.signs box12117_4_gram25_run0 0 0 5 11 (-64837470614227) false = box12117_4_gram25_left := by decide +kernel

private def box12117_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram25_run0 0 0 5 11 (-64837470614227) true).map Grid.toRows)
private def box12117_4_gram25_right : Option (Grid 12) := box12117_4_gram25_rightRows.map Grid.ofRows
private theorem box12117_4_gram25_right_eq : splitChild? row12117Orientation.signs box12117_4_gram25_run0 0 0 5 11 (-64837470614227) true = box12117_4_gram25_right := by decide +kernel

private theorem box12117_4_gram26_run : box12117_4_gram25_left.bind (run row12117Orientation.signs 0 0x0) = box12117_4_gram25_left :=
  run_from_zero row12117Orientation.signs 0 box12117_4_gram25_left

private def box12117_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram25_left 0 0 5 9 (-88303735957386) false).map Grid.toRows)
private def box12117_4_gram26_left : Option (Grid 12) := box12117_4_gram26_leftRows.map Grid.ofRows
private theorem box12117_4_gram26_left_eq : splitChild? row12117Orientation.signs box12117_4_gram25_left 0 0 5 9 (-88303735957386) false = box12117_4_gram26_left := by decide +kernel

private def box12117_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram25_left 0 0 5 9 (-88303735957386) true).map Grid.toRows)
private def box12117_4_gram26_right : Option (Grid 12) := box12117_4_gram26_rightRows.map Grid.ofRows
private theorem box12117_4_gram26_right_eq : splitChild? row12117Orientation.signs box12117_4_gram25_left 0 0 5 9 (-88303735957386) true = box12117_4_gram26_right := by decide +kernel

private def box12117_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram26_left.bind (run row12117Orientation.signs 1 0x75b9))).map Grid.toRows)
private def box12117_4_gram27_run0 : Option (Grid 12) := box12117_4_gram27_run0Rows.map Grid.ofRows
private theorem box12117_4_gram27_run0_eq : (box12117_4_gram26_left.bind (run row12117Orientation.signs 1 0x75b9)) = box12117_4_gram27_run0 := by decide +kernel

private theorem box12117_4_gram27_run : box12117_4_gram26_left.bind (run row12117Orientation.signs 1 0x75b9) = box12117_4_gram27_run0 :=
  box12117_4_gram27_run0_eq

private def box12117_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram27_run0 0 0 5 11 (-88303735957386) false).map Grid.toRows)
private def box12117_4_gram27_left : Option (Grid 12) := box12117_4_gram27_leftRows.map Grid.ofRows
private theorem box12117_4_gram27_left_eq : splitChild? row12117Orientation.signs box12117_4_gram27_run0 0 0 5 11 (-88303735957386) false = box12117_4_gram27_left := by decide +kernel

private def box12117_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram27_run0 0 0 5 11 (-88303735957386) true).map Grid.toRows)
private def box12117_4_gram27_right : Option (Grid 12) := box12117_4_gram27_rightRows.map Grid.ofRows
private theorem box12117_4_gram27_right_eq : splitChild? row12117Orientation.signs box12117_4_gram27_run0 0 0 5 11 (-88303735957386) true = box12117_4_gram27_right := by decide +kernel

private def box12117_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram27_left.bind (run row12117Orientation.signs 22 0x21b7b194917491722130321021b7b1a491a4a197a7b97296a7b57285756454ba75b974b9a9b592b582b5b495))).map Grid.toRows)
private def box12117_4_gram28_run0 : Option (Grid 12) := box12117_4_gram28_run0Rows.map Grid.ofRows
private theorem box12117_4_gram28_run0_eq : (box12117_4_gram27_left.bind (run row12117Orientation.signs 22 0x21b7b194917491722130321021b7b1a491a4a197a7b97296a7b57285756454ba75b974b9a9b592b582b5b495)) = box12117_4_gram28_run0 := by decide +kernel

private theorem box12117_4_gram28_run : box12117_4_gram27_left.bind (run row12117Orientation.signs 22 0x21b7b194917491722130321021b7b1a491a4a197a7b97296a7b57285756454ba75b974b9a9b592b582b5b495) = box12117_4_gram28_run0 :=
  box12117_4_gram28_run0_eq

def box12117_4_gram28 : Tree 12 := .close 22 0x21b7b194917491722130321021b7b1a491a4a197a7b97296a7b57285756454ba75b974b9a9b592b582b5b495
private theorem box12117_4_gram28_checked : box12117_4_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram28_run (by decide +kernel)

private def box12117_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram27_right.bind (run row12117Orientation.signs 5 0x759665b9a2b8a8b582b5))).map Grid.toRows)
private def box12117_4_gram29_run0 : Option (Grid 12) := box12117_4_gram29_run0Rows.map Grid.ofRows
private theorem box12117_4_gram29_run0_eq : (box12117_4_gram27_right.bind (run row12117Orientation.signs 5 0x759665b9a2b8a8b582b5)) = box12117_4_gram29_run0 := by decide +kernel

private theorem box12117_4_gram29_run : box12117_4_gram27_right.bind (run row12117Orientation.signs 5 0x759665b9a2b8a8b582b5) = box12117_4_gram29_run0 :=
  box12117_4_gram29_run0_eq

private def box12117_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram29_run0 0 0 5 11 (-76570603285807) false).map Grid.toRows)
private def box12117_4_gram29_left : Option (Grid 12) := box12117_4_gram29_leftRows.map Grid.ofRows
private theorem box12117_4_gram29_left_eq : splitChild? row12117Orientation.signs box12117_4_gram29_run0 0 0 5 11 (-76570603285807) false = box12117_4_gram29_left := by decide +kernel

private def box12117_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram29_run0 0 0 5 11 (-76570603285807) true).map Grid.toRows)
private def box12117_4_gram29_right : Option (Grid 12) := box12117_4_gram29_rightRows.map Grid.ofRows
private theorem box12117_4_gram29_right_eq : splitChild? row12117Orientation.signs box12117_4_gram29_run0 0 0 5 11 (-76570603285807) true = box12117_4_gram29_right := by decide +kernel

private def box12117_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram29_left.bind (run row12117Orientation.signs 28 0x542121303210519821b751979176b1a461a461949174a1977296a7b542b572a542a591a451a454ba75b974b9a197a9b5a7b5a2b592b5b495))).map Grid.toRows)
private def box12117_4_gram30_run0 : Option (Grid 12) := box12117_4_gram30_run0Rows.map Grid.ofRows
private theorem box12117_4_gram30_run0_eq : (box12117_4_gram29_left.bind (run row12117Orientation.signs 28 0x542121303210519821b751979176b1a461a461949174a1977296a7b542b572a542a591a451a454ba75b974b9a197a9b5a7b5a2b592b5b495)) = box12117_4_gram30_run0 := by decide +kernel

private theorem box12117_4_gram30_run : box12117_4_gram29_left.bind (run row12117Orientation.signs 28 0x542121303210519821b751979176b1a461a461949174a1977296a7b542b572a542a591a451a454ba75b974b9a197a9b5a7b5a2b592b5b495) = box12117_4_gram30_run0 :=
  box12117_4_gram30_run0_eq

def box12117_4_gram30 : Tree 12 := .close 28 0x542121303210519821b751979176b1a461a461949174a1977296a7b542b572a542a591a451a454ba75b974b9a197a9b5a7b5a2b592b5b495
private theorem box12117_4_gram30_checked : box12117_4_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram30_run (by decide +kernel)

private def box12117_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram29_right.bind (run row12117Orientation.signs 22 0x9721213032102197729672a591a4a1979276a7b572b572a5926591a4a7b975b965b9a197a796a9b5a2b592b5))).map Grid.toRows)
private def box12117_4_gram31_run0 : Option (Grid 12) := box12117_4_gram31_run0Rows.map Grid.ofRows
private theorem box12117_4_gram31_run0_eq : (box12117_4_gram29_right.bind (run row12117Orientation.signs 22 0x9721213032102197729672a591a4a1979276a7b572b572a5926591a4a7b975b965b9a197a796a9b5a2b592b5)) = box12117_4_gram31_run0 := by decide +kernel

private theorem box12117_4_gram31_run : box12117_4_gram29_right.bind (run row12117Orientation.signs 22 0x9721213032102197729672a591a4a1979276a7b572b572a5926591a4a7b975b965b9a197a796a9b5a2b592b5) = box12117_4_gram31_run0 :=
  box12117_4_gram31_run0_eq

def box12117_4_gram31 : Tree 12 := .close 22 0x9721213032102197729672a591a4a1979276a7b572b572a5926591a4a7b975b965b9a197a796a9b5a2b592b5
private theorem box12117_4_gram31_checked : box12117_4_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box12117_4_gram31_run (by decide +kernel)

def box12117_4_gram29 : Tree 12 := .split 5 0x759665b9a2b8a8b582b5 5 11 (-76570603285807) box12117_4_gram30 box12117_4_gram31
private theorem box12117_4_gram29_checked : box12117_4_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box12117_4_gram29_run box12117_4_gram29_left_eq box12117_4_gram29_right_eq box12117_4_gram30_checked box12117_4_gram31_checked

def box12117_4_gram27 : Tree 12 := .split 1 0x75b9 5 11 (-88303735957386) box12117_4_gram28 box12117_4_gram29
private theorem box12117_4_gram27_checked : box12117_4_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box12117_4_gram27_run box12117_4_gram27_left_eq box12117_4_gram27_right_eq box12117_4_gram28_checked box12117_4_gram29_checked

private def box12117_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram26_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_4_gram32_run0 : Option (Grid 12) := box12117_4_gram32_run0Rows.map Grid.ofRows
private theorem box12117_4_gram32_run0_eq : (box12117_4_gram26_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_4_gram32_run0 := by decide +kernel

private theorem box12117_4_gram32_run : box12117_4_gram26_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_4_gram32_run0 :=
  box12117_4_gram32_run0_eq

private def box12117_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram32_run0 0 0 5 11 (-88303735957386) false).map Grid.toRows)
private def box12117_4_gram32_left : Option (Grid 12) := box12117_4_gram32_leftRows.map Grid.ofRows
private theorem box12117_4_gram32_left_eq : splitChild? row12117Orientation.signs box12117_4_gram32_run0 0 0 5 11 (-88303735957386) false = box12117_4_gram32_left := by decide +kernel

private def box12117_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram32_run0 0 0 5 11 (-88303735957386) true).map Grid.toRows)
private def box12117_4_gram32_right : Option (Grid 12) := box12117_4_gram32_rightRows.map Grid.ofRows
private theorem box12117_4_gram32_right_eq : splitChild? row12117Orientation.signs box12117_4_gram32_run0 0 0 5 11 (-88303735957386) true = box12117_4_gram32_right := by decide +kernel

private def box12117_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram32_left.bind (run row12117Orientation.signs 2 0x54bab495))).map Grid.toRows)
private def box12117_4_gram33_run0 : Option (Grid 12) := box12117_4_gram33_run0Rows.map Grid.ofRows
private theorem box12117_4_gram33_run0_eq : (box12117_4_gram32_left.bind (run row12117Orientation.signs 2 0x54bab495)) = box12117_4_gram33_run0 := by decide +kernel

private theorem box12117_4_gram33_run : box12117_4_gram32_left.bind (run row12117Orientation.signs 2 0x54bab495) = box12117_4_gram33_run0 :=
  box12117_4_gram33_run0_eq

private def box12117_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram33_run0 0 0 5 9 (-76570603285807) false).map Grid.toRows)
private def box12117_4_gram33_left : Option (Grid 12) := box12117_4_gram33_leftRows.map Grid.ofRows
private theorem box12117_4_gram33_left_eq : splitChild? row12117Orientation.signs box12117_4_gram33_run0 0 0 5 9 (-76570603285807) false = box12117_4_gram33_left := by decide +kernel

private def box12117_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram33_run0 0 0 5 9 (-76570603285807) true).map Grid.toRows)
private def box12117_4_gram33_right : Option (Grid 12) := box12117_4_gram33_rightRows.map Grid.ofRows
private theorem box12117_4_gram33_right_eq : splitChild? row12117Orientation.signs box12117_4_gram33_run0 0 0 5 9 (-76570603285807) true = box12117_4_gram33_right := by decide +kernel

private def box12117_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram33_left.bind (run row12117Orientation.signs 3 0x817387b375b9))).map Grid.toRows)
private def box12117_4_gram34_run0 : Option (Grid 12) := box12117_4_gram34_run0Rows.map Grid.ofRows
private theorem box12117_4_gram34_run0_eq : (box12117_4_gram33_left.bind (run row12117Orientation.signs 3 0x817387b375b9)) = box12117_4_gram34_run0 := by decide +kernel

private theorem box12117_4_gram34_run : box12117_4_gram33_left.bind (run row12117Orientation.signs 3 0x817387b375b9) = box12117_4_gram34_run0 :=
  box12117_4_gram34_run0_eq

private def box12117_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram34_run0 0 0 5 11 (-100036868628965) false).map Grid.toRows)
private def box12117_4_gram34_left : Option (Grid 12) := box12117_4_gram34_leftRows.map Grid.ofRows
private theorem box12117_4_gram34_left_eq : splitChild? row12117Orientation.signs box12117_4_gram34_run0 0 0 5 11 (-100036868628965) false = box12117_4_gram34_left := by decide +kernel

private def box12117_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram34_run0 0 0 5 11 (-100036868628965) true).map Grid.toRows)
private def box12117_4_gram34_right : Option (Grid 12) := box12117_4_gram34_rightRows.map Grid.ofRows
private theorem box12117_4_gram34_right_eq : splitChild? row12117Orientation.signs box12117_4_gram34_run0 0 0 5 11 (-100036868628965) true = box12117_4_gram34_right := by decide +kernel

private def box12117_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram34_left.bind (run row12117Orientation.signs 23 0xb27172412130321074b9b1a821b7a19742a6a2b5b1a491a4a2b8a1977296a9b5a8b5a7b592b582b572b5b8a5b495))).map Grid.toRows)
private def box12117_4_gram35_run0 : Option (Grid 12) := box12117_4_gram35_run0Rows.map Grid.ofRows
private theorem box12117_4_gram35_run0_eq : (box12117_4_gram34_left.bind (run row12117Orientation.signs 23 0xb27172412130321074b9b1a821b7a19742a6a2b5b1a491a4a2b8a1977296a9b5a8b5a7b592b582b572b5b8a5b495)) = box12117_4_gram35_run0 := by decide +kernel

private theorem box12117_4_gram35_run : box12117_4_gram34_left.bind (run row12117Orientation.signs 23 0xb27172412130321074b9b1a821b7a19742a6a2b5b1a491a4a2b8a1977296a9b5a8b5a7b592b582b572b5b8a5b495) = box12117_4_gram35_run0 :=
  box12117_4_gram35_run0_eq

def box12117_4_gram35 : Tree 12 := .close 23 0xb27172412130321074b9b1a821b7a19742a6a2b5b1a491a4a2b8a1977296a9b5a8b5a7b592b582b572b5b8a5b495
private theorem box12117_4_gram35_checked : box12117_4_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram35_run (by decide +kernel)

private def box12117_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram34_right.bind (run row12117Orientation.signs 10 0x519891a7a197519791a4a7b975b9a197a9b5a7b5))).map Grid.toRows)
private def box12117_4_gram36_run0 : Option (Grid 12) := box12117_4_gram36_run0Rows.map Grid.ofRows
private theorem box12117_4_gram36_run0_eq : (box12117_4_gram34_right.bind (run row12117Orientation.signs 10 0x519891a7a197519791a4a7b975b9a197a9b5a7b5)) = box12117_4_gram36_run0 := by decide +kernel

private theorem box12117_4_gram36_run : box12117_4_gram34_right.bind (run row12117Orientation.signs 10 0x519891a7a197519791a4a7b975b9a197a9b5a7b5) = box12117_4_gram36_run0 :=
  box12117_4_gram36_run0_eq

def box12117_4_gram36 : Tree 12 := .close 10 0x519891a7a197519791a4a7b975b9a197a9b5a7b5
private theorem box12117_4_gram36_checked : box12117_4_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box12117_4_gram36_run (by decide +kernel)

def box12117_4_gram34 : Tree 12 := .split 3 0x817387b375b9 5 11 (-100036868628965) box12117_4_gram35 box12117_4_gram36
private theorem box12117_4_gram34_checked : box12117_4_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box12117_4_gram34_run box12117_4_gram34_left_eq box12117_4_gram34_right_eq box12117_4_gram35_checked box12117_4_gram36_checked

private def box12117_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram33_right.bind (run row12117Orientation.signs 32 0x6054506260526542425150415198519742a591a4a9646054403164b9a197a187a7b5a2b58795b495437154ba75b965b974b9a7b8a2b8a9b5a8b582b5b895b495))).map Grid.toRows)
private def box12117_4_gram37_run0 : Option (Grid 12) := box12117_4_gram37_run0Rows.map Grid.ofRows
private theorem box12117_4_gram37_run0_eq : (box12117_4_gram33_right.bind (run row12117Orientation.signs 32 0x6054506260526542425150415198519742a591a4a9646054403164b9a197a187a7b5a2b58795b495437154ba75b965b974b9a7b8a2b8a9b5a8b582b5b895b495)) = box12117_4_gram37_run0 := by decide +kernel

private theorem box12117_4_gram37_run : box12117_4_gram33_right.bind (run row12117Orientation.signs 32 0x6054506260526542425150415198519742a591a4a9646054403164b9a197a187a7b5a2b58795b495437154ba75b965b974b9a7b8a2b8a9b5a8b582b5b895b495) = box12117_4_gram37_run0 :=
  box12117_4_gram37_run0_eq

def box12117_4_gram37 : Tree 12 := .close 32 0x6054506260526542425150415198519742a591a4a9646054403164b9a197a187a7b5a2b58795b495437154ba75b965b974b9a7b8a2b8a9b5a8b582b5b895b495
private theorem box12117_4_gram37_checked : box12117_4_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box12117_4_gram37_run (by decide +kernel)

def box12117_4_gram33 : Tree 12 := .split 2 0x54bab495 5 9 (-76570603285807) box12117_4_gram34 box12117_4_gram37
private theorem box12117_4_gram33_checked : box12117_4_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box12117_4_gram33_run box12117_4_gram33_left_eq box12117_4_gram33_right_eq box12117_4_gram34_checked box12117_4_gram37_checked

private def box12117_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram32_right.bind (run row12117Orientation.signs 9 0xa7b572b542a5926575b965b9a2b8a8b582b5))).map Grid.toRows)
private def box12117_4_gram38_run0 : Option (Grid 12) := box12117_4_gram38_run0Rows.map Grid.ofRows
private theorem box12117_4_gram38_run0_eq : (box12117_4_gram32_right.bind (run row12117Orientation.signs 9 0xa7b572b542a5926575b965b9a2b8a8b582b5)) = box12117_4_gram38_run0 := by decide +kernel

private theorem box12117_4_gram38_run : box12117_4_gram32_right.bind (run row12117Orientation.signs 9 0xa7b572b542a5926575b965b9a2b8a8b582b5) = box12117_4_gram38_run0 :=
  box12117_4_gram38_run0_eq

private def box12117_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram38_run0 0 0 5 9 (-76570603285807) false).map Grid.toRows)
private def box12117_4_gram38_left : Option (Grid 12) := box12117_4_gram38_leftRows.map Grid.ofRows
private theorem box12117_4_gram38_left_eq : splitChild? row12117Orientation.signs box12117_4_gram38_run0 0 0 5 9 (-76570603285807) false = box12117_4_gram38_left := by decide +kernel

private def box12117_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram38_run0 0 0 5 9 (-76570603285807) true).map Grid.toRows)
private def box12117_4_gram38_right : Option (Grid 12) := box12117_4_gram38_rightRows.map Grid.ofRows
private theorem box12117_4_gram38_right_eq : splitChild? row12117Orientation.signs box12117_4_gram38_run0 0 0 5 9 (-76570603285807) true = box12117_4_gram38_right := by decide +kernel

private def box12117_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram38_left.bind (run row12117Orientation.signs 21 0x514242512130321042b9519721979276729591a4517354ba53b8a197a1879276a9b5a8b5b8958795b495))).map Grid.toRows)
private def box12117_4_gram39_run0 : Option (Grid 12) := box12117_4_gram39_run0Rows.map Grid.ofRows
private theorem box12117_4_gram39_run0_eq : (box12117_4_gram38_left.bind (run row12117Orientation.signs 21 0x514242512130321042b9519721979276729591a4517354ba53b8a197a1879276a9b5a8b5b8958795b495)) = box12117_4_gram39_run0 := by decide +kernel

private theorem box12117_4_gram39_run : box12117_4_gram38_left.bind (run row12117Orientation.signs 21 0x514242512130321042b9519721979276729591a4517354ba53b8a197a1879276a9b5a8b5b8958795b495) = box12117_4_gram39_run0 :=
  box12117_4_gram39_run0_eq

def box12117_4_gram39 : Tree 12 := .close 21 0x514242512130321042b9519721979276729591a4517354ba53b8a197a1879276a9b5a8b5b8958795b495
private theorem box12117_4_gram39_checked : box12117_4_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram39_run (by decide +kernel)

private def box12117_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram38_right.bind (run row12117Orientation.signs 21 0x61a4a19461323210a19761972197a187a9769276a7b58795729591759265517375b965b953b8a9b5b895))).map Grid.toRows)
private def box12117_4_gram40_run0 : Option (Grid 12) := box12117_4_gram40_run0Rows.map Grid.ofRows
private theorem box12117_4_gram40_run0_eq : (box12117_4_gram38_right.bind (run row12117Orientation.signs 21 0x61a4a19461323210a19761972197a187a9769276a7b58795729591759265517375b965b953b8a9b5b895)) = box12117_4_gram40_run0 := by decide +kernel

private theorem box12117_4_gram40_run : box12117_4_gram38_right.bind (run row12117Orientation.signs 21 0x61a4a19461323210a19761972197a187a9769276a7b58795729591759265517375b965b953b8a9b5b895) = box12117_4_gram40_run0 :=
  box12117_4_gram40_run0_eq

def box12117_4_gram40 : Tree 12 := .close 21 0x61a4a19461323210a19761972197a187a9769276a7b58795729591759265517375b965b953b8a9b5b895
private theorem box12117_4_gram40_checked : box12117_4_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box12117_4_gram40_run (by decide +kernel)

def box12117_4_gram38 : Tree 12 := .split 9 0xa7b572b542a5926575b965b9a2b8a8b582b5 5 9 (-76570603285807) box12117_4_gram39 box12117_4_gram40
private theorem box12117_4_gram38_checked : box12117_4_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box12117_4_gram38_run box12117_4_gram38_left_eq box12117_4_gram38_right_eq box12117_4_gram39_checked box12117_4_gram40_checked

def box12117_4_gram32 : Tree 12 := .split 1 0x7596 5 11 (-88303735957386) box12117_4_gram33 box12117_4_gram38
private theorem box12117_4_gram32_checked : box12117_4_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box12117_4_gram32_run box12117_4_gram32_left_eq box12117_4_gram32_right_eq box12117_4_gram33_checked box12117_4_gram38_checked

def box12117_4_gram26 : Tree 12 := .split 0 0x0 5 9 (-88303735957386) box12117_4_gram27 box12117_4_gram32
private theorem box12117_4_gram26_checked : box12117_4_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box12117_4_gram26_run box12117_4_gram26_left_eq box12117_4_gram26_right_eq box12117_4_gram27_checked box12117_4_gram32_checked

private def box12117_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram25_right.bind (run row12117Orientation.signs 2 0x65b982b5))).map Grid.toRows)
private def box12117_4_gram41_run0 : Option (Grid 12) := box12117_4_gram41_run0Rows.map Grid.ofRows
private theorem box12117_4_gram41_run0_eq : (box12117_4_gram25_right.bind (run row12117Orientation.signs 2 0x65b982b5)) = box12117_4_gram41_run0 := by decide +kernel

private theorem box12117_4_gram41_run : box12117_4_gram25_right.bind (run row12117Orientation.signs 2 0x65b982b5) = box12117_4_gram41_run0 :=
  box12117_4_gram41_run0_eq

private def box12117_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram41_run0 0 0 5 9 (-88303735957386) false).map Grid.toRows)
private def box12117_4_gram41_left : Option (Grid 12) := box12117_4_gram41_leftRows.map Grid.ofRows
private theorem box12117_4_gram41_left_eq : splitChild? row12117Orientation.signs box12117_4_gram41_run0 0 0 5 9 (-88303735957386) false = box12117_4_gram41_left := by decide +kernel

private def box12117_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram41_run0 0 0 5 9 (-88303735957386) true).map Grid.toRows)
private def box12117_4_gram41_right : Option (Grid 12) := box12117_4_gram41_rightRows.map Grid.ofRows
private theorem box12117_4_gram41_right_eq : splitChild? row12117Orientation.signs box12117_4_gram41_run0 0 0 5 9 (-88303735957386) true = box12117_4_gram41_right := by decide +kernel

private def box12117_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram41_left.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_4_gram42_run0 : Option (Grid 12) := box12117_4_gram42_run0Rows.map Grid.ofRows
private theorem box12117_4_gram42_run0_eq : (box12117_4_gram41_left.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_4_gram42_run0 := by decide +kernel

private theorem box12117_4_gram42_run : box12117_4_gram41_left.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_4_gram42_run0 :=
  box12117_4_gram42_run0_eq

private def box12117_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram42_run0 0 0 5 11 (-41371205271069) false).map Grid.toRows)
private def box12117_4_gram42_left : Option (Grid 12) := box12117_4_gram42_leftRows.map Grid.ofRows
private theorem box12117_4_gram42_left_eq : splitChild? row12117Orientation.signs box12117_4_gram42_run0 0 0 5 11 (-41371205271069) false = box12117_4_gram42_left := by decide +kernel

private def box12117_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram42_run0 0 0 5 11 (-41371205271069) true).map Grid.toRows)
private def box12117_4_gram42_right : Option (Grid 12) := box12117_4_gram42_rightRows.map Grid.ofRows
private theorem box12117_4_gram42_right_eq : splitChild? row12117Orientation.signs box12117_4_gram42_run0 0 0 5 11 (-41371205271069) true = box12117_4_gram42_right := by decide +kernel

private def box12117_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram42_left.bind (run row12117Orientation.signs 31 0x51b2b1525142b13242512130321042b9b1a85497a19751972197927672b542a59285b1a491a451a4517375b953b8a2b8a197a796a9b5a8b5a7b5b895b495))).map Grid.toRows)
private def box12117_4_gram43_run0 : Option (Grid 12) := box12117_4_gram43_run0Rows.map Grid.ofRows
private theorem box12117_4_gram43_run0_eq : (box12117_4_gram42_left.bind (run row12117Orientation.signs 31 0x51b2b1525142b13242512130321042b9b1a85497a19751972197927672b542a59285b1a491a451a4517375b953b8a2b8a197a796a9b5a8b5a7b5b895b495)) = box12117_4_gram43_run0 := by decide +kernel

private theorem box12117_4_gram43_run : box12117_4_gram42_left.bind (run row12117Orientation.signs 31 0x51b2b1525142b13242512130321042b9b1a85497a19751972197927672b542a59285b1a491a451a4517375b953b8a2b8a197a796a9b5a8b5a7b5b895b495) = box12117_4_gram43_run0 :=
  box12117_4_gram43_run0_eq

def box12117_4_gram43 : Tree 12 := .close 31 0x51b2b1525142b13242512130321042b9b1a85497a19751972197927672b542a59285b1a491a451a4517375b953b8a2b8a197a796a9b5a8b5a7b5b895b495
private theorem box12117_4_gram43_checked : box12117_4_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram43_run (by decide +kernel)

private def box12117_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram42_right.bind (run row12117Orientation.signs 21 0x917591a475835183517353b2b382321053b8a1972197b3879276a7b587b57295928575b9a9b582b5b895))).map Grid.toRows)
private def box12117_4_gram44_run0 : Option (Grid 12) := box12117_4_gram44_run0Rows.map Grid.ofRows
private theorem box12117_4_gram44_run0_eq : (box12117_4_gram42_right.bind (run row12117Orientation.signs 21 0x917591a475835183517353b2b382321053b8a1972197b3879276a7b587b57295928575b9a9b582b5b895)) = box12117_4_gram44_run0 := by decide +kernel

private theorem box12117_4_gram44_run : box12117_4_gram42_right.bind (run row12117Orientation.signs 21 0x917591a475835183517353b2b382321053b8a1972197b3879276a7b587b57295928575b9a9b582b5b895) = box12117_4_gram44_run0 :=
  box12117_4_gram44_run0_eq

def box12117_4_gram44 : Tree 12 := .close 21 0x917591a475835183517353b2b382321053b8a1972197b3879276a7b587b57295928575b9a9b582b5b895
private theorem box12117_4_gram44_checked : box12117_4_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box12117_4_gram44_run (by decide +kernel)

def box12117_4_gram42 : Tree 12 := .split 2 0x75b97596 5 11 (-41371205271069) box12117_4_gram43 box12117_4_gram44
private theorem box12117_4_gram42_checked : box12117_4_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box12117_4_gram42_run box12117_4_gram42_left_eq box12117_4_gram42_right_eq box12117_4_gram43_checked box12117_4_gram44_checked

private def box12117_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram41_right.bind (run row12117Orientation.signs 32 0x9562654254719271427174514251753172312130321042b9549751972197927672959175517353b27592213051203210219742969276729575b965b975969285))).map Grid.toRows)
private def box12117_4_gram45_run0 : Option (Grid 12) := box12117_4_gram45_run0Rows.map Grid.ofRows
private theorem box12117_4_gram45_run0_eq : (box12117_4_gram41_right.bind (run row12117Orientation.signs 32 0x9562654254719271427174514251753172312130321042b9549751972197927672959175517353b27592213051203210219742969276729575b965b975969285)) = box12117_4_gram45_run0 := by decide +kernel

private theorem box12117_4_gram45_run : box12117_4_gram41_right.bind (run row12117Orientation.signs 32 0x9562654254719271427174514251753172312130321042b9549751972197927672959175517353b27592213051203210219742969276729575b965b975969285) = box12117_4_gram45_run0 :=
  box12117_4_gram45_run0_eq

def box12117_4_gram45 : Tree 12 := .close 32 0x9562654254719271427174514251753172312130321042b9549751972197927672959175517353b27592213051203210219742969276729575b965b975969285
private theorem box12117_4_gram45_checked : box12117_4_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box12117_4_gram45_run (by decide +kernel)

def box12117_4_gram41 : Tree 12 := .split 2 0x65b982b5 5 9 (-88303735957386) box12117_4_gram42 box12117_4_gram45
private theorem box12117_4_gram41_checked : box12117_4_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box12117_4_gram41_run box12117_4_gram41_left_eq box12117_4_gram41_right_eq box12117_4_gram42_checked box12117_4_gram45_checked

def box12117_4_gram25 : Tree 12 := .split 1 0xb495 5 11 (-64837470614227) box12117_4_gram26 box12117_4_gram41
private theorem box12117_4_gram25_checked : box12117_4_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box12117_4_gram25_run box12117_4_gram25_left_eq box12117_4_gram25_right_eq box12117_4_gram26_checked box12117_4_gram41_checked

private def box12117_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram24_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_4_gram46_run0 : Option (Grid 12) := box12117_4_gram46_run0Rows.map Grid.ofRows
private theorem box12117_4_gram46_run0_eq : (box12117_4_gram24_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_4_gram46_run0 := by decide +kernel

private theorem box12117_4_gram46_run : box12117_4_gram24_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_4_gram46_run0 :=
  box12117_4_gram46_run0_eq

private def box12117_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram46_run0 0 0 5 11 (-64837470614227) false).map Grid.toRows)
private def box12117_4_gram46_left : Option (Grid 12) := box12117_4_gram46_leftRows.map Grid.ofRows
private theorem box12117_4_gram46_left_eq : splitChild? row12117Orientation.signs box12117_4_gram46_run0 0 0 5 11 (-64837470614227) false = box12117_4_gram46_left := by decide +kernel

private def box12117_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram46_run0 0 0 5 11 (-64837470614227) true).map Grid.toRows)
private def box12117_4_gram46_right : Option (Grid 12) := box12117_4_gram46_rightRows.map Grid.ofRows
private theorem box12117_4_gram46_right_eq : splitChild? row12117Orientation.signs box12117_4_gram46_run0 0 0 5 11 (-64837470614227) true = box12117_4_gram46_right := by decide +kernel

private def box12117_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram46_left.bind (run row12117Orientation.signs 2 0x53b8a8b5))).map Grid.toRows)
private def box12117_4_gram47_run0 : Option (Grid 12) := box12117_4_gram47_run0Rows.map Grid.ofRows
private theorem box12117_4_gram47_run0_eq : (box12117_4_gram46_left.bind (run row12117Orientation.signs 2 0x53b8a8b5)) = box12117_4_gram47_run0 := by decide +kernel

private theorem box12117_4_gram47_run : box12117_4_gram46_left.bind (run row12117Orientation.signs 2 0x53b8a8b5) = box12117_4_gram47_run0 :=
  box12117_4_gram47_run0_eq

private def box12117_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram47_run0 0 0 5 9 (-41371205271069) false).map Grid.toRows)
private def box12117_4_gram47_left : Option (Grid 12) := box12117_4_gram47_leftRows.map Grid.ofRows
private theorem box12117_4_gram47_left_eq : splitChild? row12117Orientation.signs box12117_4_gram47_run0 0 0 5 9 (-41371205271069) false = box12117_4_gram47_left := by decide +kernel

private def box12117_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram47_run0 0 0 5 9 (-41371205271069) true).map Grid.toRows)
private def box12117_4_gram47_right : Option (Grid 12) := box12117_4_gram47_rightRows.map Grid.ofRows
private theorem box12117_4_gram47_right_eq : splitChild? row12117Orientation.signs box12117_4_gram47_run0 0 0 5 9 (-41371205271069) true = box12117_4_gram47_right := by decide +kernel

private theorem box12117_4_gram48_run : box12117_4_gram47_left.bind (run row12117Orientation.signs 0 0x0) = box12117_4_gram47_left :=
  run_from_zero row12117Orientation.signs 0 box12117_4_gram47_left

private def box12117_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram47_left 0 0 5 11 (-88303735957386) false).map Grid.toRows)
private def box12117_4_gram48_left : Option (Grid 12) := box12117_4_gram48_leftRows.map Grid.ofRows
private theorem box12117_4_gram48_left_eq : splitChild? row12117Orientation.signs box12117_4_gram47_left 0 0 5 11 (-88303735957386) false = box12117_4_gram48_left := by decide +kernel

private def box12117_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_4_gram47_left 0 0 5 11 (-88303735957386) true).map Grid.toRows)
private def box12117_4_gram48_right : Option (Grid 12) := box12117_4_gram48_rightRows.map Grid.ofRows
private theorem box12117_4_gram48_right_eq : splitChild? row12117Orientation.signs box12117_4_gram47_left 0 0 5 11 (-88303735957386) true = box12117_4_gram48_right := by decide +kernel

private def box12117_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram48_left.bind (run row12117Orientation.signs 24 0x4073743140314310709590854065906460545062605450624031431060544031431040314371749554ba75b965b9b495))).map Grid.toRows)
private def box12117_4_gram49_run0 : Option (Grid 12) := box12117_4_gram49_run0Rows.map Grid.ofRows
private theorem box12117_4_gram49_run0_eq : (box12117_4_gram48_left.bind (run row12117Orientation.signs 24 0x4073743140314310709590854065906460545062605450624031431060544031431040314371749554ba75b965b9b495)) = box12117_4_gram49_run0 := by decide +kernel

private theorem box12117_4_gram49_run : box12117_4_gram48_left.bind (run row12117Orientation.signs 24 0x4073743140314310709590854065906460545062605450624031431060544031431040314371749554ba75b965b9b495) = box12117_4_gram49_run0 :=
  box12117_4_gram49_run0_eq

def box12117_4_gram49 : Tree 12 := .close 24 0x4073743140314310709590854065906460545062605450624031431060544031431040314371749554ba75b965b9b495
private theorem box12117_4_gram49_checked : box12117_4_gram49.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram48_left = true :=
  Tree.checkToFrom_close_eq box12117_4_gram49_run (by decide +kernel)

private def box12117_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram48_right.bind (run row12117Orientation.signs 11 0xa197a9b591a4a194a187a976a7b587959175517375b9))).map Grid.toRows)
private def box12117_4_gram50_run0 : Option (Grid 12) := box12117_4_gram50_run0Rows.map Grid.ofRows
private theorem box12117_4_gram50_run0_eq : (box12117_4_gram48_right.bind (run row12117Orientation.signs 11 0xa197a9b591a4a194a187a976a7b587959175517375b9)) = box12117_4_gram50_run0 := by decide +kernel

private theorem box12117_4_gram50_run : box12117_4_gram48_right.bind (run row12117Orientation.signs 11 0xa197a9b591a4a194a187a976a7b587959175517375b9) = box12117_4_gram50_run0 :=
  box12117_4_gram50_run0_eq

def box12117_4_gram50 : Tree 12 := .close 11 0xa197a9b591a4a194a187a976a7b587959175517375b9
private theorem box12117_4_gram50_checked : box12117_4_gram50.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram48_right = true :=
  Tree.checkToFrom_close_eq box12117_4_gram50_run (by decide +kernel)

def box12117_4_gram48 : Tree 12 := .split 0 0x0 5 11 (-88303735957386) box12117_4_gram49 box12117_4_gram50
private theorem box12117_4_gram48_checked : box12117_4_gram48.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram47_left = true :=
  Tree.checkToFrom_split_eq box12117_4_gram48_run box12117_4_gram48_left_eq box12117_4_gram48_right_eq box12117_4_gram49_checked box12117_4_gram50_checked

private def box12117_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram47_right.bind (run row12117Orientation.signs 14 0x917591a451a4a9715187a1948173a187a7b587959175517375b97598))).map Grid.toRows)
private def box12117_4_gram51_run0 : Option (Grid 12) := box12117_4_gram51_run0Rows.map Grid.ofRows
private theorem box12117_4_gram51_run0_eq : (box12117_4_gram47_right.bind (run row12117Orientation.signs 14 0x917591a451a4a9715187a1948173a187a7b587959175517375b97598)) = box12117_4_gram51_run0 := by decide +kernel

private theorem box12117_4_gram51_run : box12117_4_gram47_right.bind (run row12117Orientation.signs 14 0x917591a451a4a9715187a1948173a187a7b587959175517375b97598) = box12117_4_gram51_run0 :=
  box12117_4_gram51_run0_eq

def box12117_4_gram51 : Tree 12 := .close 14 0x917591a451a4a9715187a1948173a187a7b587959175517375b97598
private theorem box12117_4_gram51_checked : box12117_4_gram51.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box12117_4_gram51_run (by decide +kernel)

def box12117_4_gram47 : Tree 12 := .split 2 0x53b8a8b5 5 9 (-41371205271069) box12117_4_gram48 box12117_4_gram51
private theorem box12117_4_gram47_checked : box12117_4_gram47.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram46_left = true :=
  Tree.checkToFrom_split_eq box12117_4_gram47_run box12117_4_gram47_left_eq box12117_4_gram47_right_eq box12117_4_gram48_checked box12117_4_gram51_checked

private def box12117_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_4_gram46_right.bind (run row12117Orientation.signs 9 0x92717231213032102197729692b5928582b5))).map Grid.toRows)
private def box12117_4_gram52_run0 : Option (Grid 12) := box12117_4_gram52_run0Rows.map Grid.ofRows
private theorem box12117_4_gram52_run0_eq : (box12117_4_gram46_right.bind (run row12117Orientation.signs 9 0x92717231213032102197729692b5928582b5)) = box12117_4_gram52_run0 := by decide +kernel

private theorem box12117_4_gram52_run : box12117_4_gram46_right.bind (run row12117Orientation.signs 9 0x92717231213032102197729692b5928582b5) = box12117_4_gram52_run0 :=
  box12117_4_gram52_run0_eq

def box12117_4_gram52 : Tree 12 := .close 9 0x92717231213032102197729692b5928582b5
private theorem box12117_4_gram52_checked : box12117_4_gram52.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box12117_4_gram52_run (by decide +kernel)

def box12117_4_gram46 : Tree 12 := .split 1 0x7596 5 11 (-64837470614227) box12117_4_gram47 box12117_4_gram52
private theorem box12117_4_gram46_checked : box12117_4_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box12117_4_gram46_run box12117_4_gram46_left_eq box12117_4_gram46_right_eq box12117_4_gram47_checked box12117_4_gram52_checked

def box12117_4_gram24 : Tree 12 := .split 0 0x0 5 9 (-64837470614227) box12117_4_gram25 box12117_4_gram46
private theorem box12117_4_gram24_checked : box12117_4_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box12117_4_gram24_run box12117_4_gram24_left_eq box12117_4_gram24_right_eq box12117_4_gram25_checked box12117_4_gram46_checked

def box12117_4_gram8 : Tree 12 := .split 0 0x0 5 11 (-111770001300544) box12117_4_gram9 box12117_4_gram24
private theorem box12117_4_gram8_checked : box12117_4_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_4_gram8_run box12117_4_gram8_left_eq box12117_4_gram8_right_eq box12117_4_gram9_checked box12117_4_gram24_checked

def box12117_4_gram0 : Tree 12 := .split 11 0x81732130321063b7b38774a67496a96487b321305120 5 9 (-111770001300544) box12117_4_gram1 box12117_4_gram8
private theorem box12117_4_gram0_checked : box12117_4_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_4_start = true :=
  Tree.checkToFrom_split_eq box12117_4_gram0_run box12117_4_gram0_left_eq box12117_4_gram0_right_eq box12117_4_gram1_checked box12117_4_gram8_checked

def box12117_4 : CoherenceTree 12 := .box box12117_4_gram0

theorem box12117_4_checked : box12117_4.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12117_4_gram0)
    box12117_4_start_eq box12117_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
