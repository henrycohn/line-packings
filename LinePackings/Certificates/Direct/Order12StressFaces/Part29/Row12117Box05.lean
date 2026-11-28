module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12117_5_start : Option (Grid 12) := box12117_5_startRows.map Grid.ofRows
private theorem box12117_5_start_eq : (some (angleStart row12117Pattern row12117Cuts (205635062673177, 206004498580110))) = box12117_5_start := by decide +kernel

private def box12117_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_start.bind (run row12117Orientation.signs 16 0x2130321081732130321087b32130321063b7a7b8b3877496a96487b3b0835120))).map Grid.toRows)
private def box12117_5_gram0_run0 : Option (Grid 12) := box12117_5_gram0_run0Rows.map Grid.ofRows
private theorem box12117_5_gram0_run0_eq : (box12117_5_start.bind (run row12117Orientation.signs 16 0x2130321081732130321087b32130321063b7a7b8b3877496a96487b3b0835120)) = box12117_5_gram0_run0 := by decide +kernel

private theorem box12117_5_gram0_run : box12117_5_start.bind (run row12117Orientation.signs 16 0x2130321081732130321087b32130321063b7a7b8b3877496a96487b3b0835120) = box12117_5_gram0_run0 :=
  box12117_5_gram0_run0_eq

private def box12117_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram0_run0 0 0 5 9 (-112494026408898) false).map Grid.toRows)
private def box12117_5_gram0_left : Option (Grid 12) := box12117_5_gram0_leftRows.map Grid.ofRows
private theorem box12117_5_gram0_left_eq : splitChild? row12117Orientation.signs box12117_5_gram0_run0 0 0 5 9 (-112494026408898) false = box12117_5_gram0_left := by decide +kernel

private def box12117_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram0_run0 0 0 5 9 (-112494026408898) true).map Grid.toRows)
private def box12117_5_gram0_right : Option (Grid 12) := box12117_5_gram0_rightRows.map Grid.ofRows
private theorem box12117_5_gram0_right_eq : splitChild? row12117Orientation.signs box12117_5_gram0_run0 0 0 5 9 (-112494026408898) true = box12117_5_gram0_right := by decide +kernel

private def box12117_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram0_left.bind (run row12117Orientation.signs 2 0x74b9b495))).map Grid.toRows)
private def box12117_5_gram1_run0 : Option (Grid 12) := box12117_5_gram1_run0Rows.map Grid.ofRows
private theorem box12117_5_gram1_run0_eq : (box12117_5_gram0_left.bind (run row12117Orientation.signs 2 0x74b9b495)) = box12117_5_gram1_run0 := by decide +kernel

private theorem box12117_5_gram1_run : box12117_5_gram0_left.bind (run row12117Orientation.signs 2 0x74b9b495) = box12117_5_gram1_run0 :=
  box12117_5_gram1_run0_eq

private def box12117_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram1_run0 0 0 5 11 (-81535698209987) false).map Grid.toRows)
private def box12117_5_gram1_left : Option (Grid 12) := box12117_5_gram1_leftRows.map Grid.ofRows
private theorem box12117_5_gram1_left_eq : splitChild? row12117Orientation.signs box12117_5_gram1_run0 0 0 5 11 (-81535698209987) false = box12117_5_gram1_left := by decide +kernel

private def box12117_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram1_run0 0 0 5 11 (-81535698209987) true).map Grid.toRows)
private def box12117_5_gram1_right : Option (Grid 12) := box12117_5_gram1_rightRows.map Grid.ofRows
private theorem box12117_5_gram1_right_eq : splitChild? row12117Orientation.signs box12117_5_gram1_run0 0 0 5 11 (-81535698209987) true = box12117_5_gram1_right := by decide +kernel

private def box12117_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram1_left.bind (run row12117Orientation.signs 8 0x312021977296917474b972b992b5b495))).map Grid.toRows)
private def box12117_5_gram2_run0 : Option (Grid 12) := box12117_5_gram2_run0Rows.map Grid.ofRows
private theorem box12117_5_gram2_run0_eq : (box12117_5_gram1_left.bind (run row12117Orientation.signs 8 0x312021977296917474b972b992b5b495)) = box12117_5_gram2_run0 := by decide +kernel

private theorem box12117_5_gram2_run : box12117_5_gram1_left.bind (run row12117Orientation.signs 8 0x312021977296917474b972b992b5b495) = box12117_5_gram2_run0 :=
  box12117_5_gram2_run0_eq

def box12117_5_gram2 : Tree 12 := .close 8 0x312021977296917474b972b992b5b495
private theorem box12117_5_gram2_checked : box12117_5_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_5_gram2_run (by decide +kernel)

private theorem box12117_5_gram3_run : box12117_5_gram1_right.bind (run row12117Orientation.signs 0 0x0) = box12117_5_gram1_right :=
  run_from_zero row12117Orientation.signs 0 box12117_5_gram1_right

private def box12117_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram1_right 0 0 5 9 (-159249262494504) false).map Grid.toRows)
private def box12117_5_gram3_left : Option (Grid 12) := box12117_5_gram3_leftRows.map Grid.ofRows
private theorem box12117_5_gram3_left_eq : splitChild? row12117Orientation.signs box12117_5_gram1_right 0 0 5 9 (-159249262494504) false = box12117_5_gram3_left := by decide +kernel

private def box12117_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram1_right 0 0 5 9 (-159249262494504) true).map Grid.toRows)
private def box12117_5_gram3_right : Option (Grid 12) := box12117_5_gram3_rightRows.map Grid.ofRows
private theorem box12117_5_gram3_right_eq : splitChild? row12117Orientation.signs box12117_5_gram1_right 0 0 5 9 (-159249262494504) true = box12117_5_gram3_right := by decide +kernel

private def box12117_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram3_left.bind (run row12117Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12117_5_gram4_run0 : Option (Grid 12) := box12117_5_gram4_run0Rows.map Grid.ofRows
private theorem box12117_5_gram4_run0_eq : (box12117_5_gram3_left.bind (run row12117Orientation.signs 1 0xa095)) = box12117_5_gram4_run0 := by decide +kernel

private theorem box12117_5_gram4_run : box12117_5_gram3_left.bind (run row12117Orientation.signs 1 0xa095) = box12117_5_gram4_run0 :=
  box12117_5_gram4_run0_eq

def box12117_5_gram4 : Tree 12 := .close 1 0xa095
private theorem box12117_5_gram4_checked : box12117_5_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box12117_5_gram4_run (by decide +kernel)

private def box12117_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram3_right.bind (run row12117Orientation.signs 1 0x75b9))).map Grid.toRows)
private def box12117_5_gram5_run0 : Option (Grid 12) := box12117_5_gram5_run0Rows.map Grid.ofRows
private theorem box12117_5_gram5_run0_eq : (box12117_5_gram3_right.bind (run row12117Orientation.signs 1 0x75b9)) = box12117_5_gram5_run0 := by decide +kernel

private theorem box12117_5_gram5_run : box12117_5_gram3_right.bind (run row12117Orientation.signs 1 0x75b9) = box12117_5_gram5_run0 :=
  box12117_5_gram5_run0_eq

private def box12117_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram5_run0 0 0 5 11 (-50259626223837) false).map Grid.toRows)
private def box12117_5_gram5_left : Option (Grid 12) := box12117_5_gram5_leftRows.map Grid.ofRows
private theorem box12117_5_gram5_left_eq : splitChild? row12117Orientation.signs box12117_5_gram5_run0 0 0 5 11 (-50259626223837) false = box12117_5_gram5_left := by decide +kernel

private def box12117_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram5_run0 0 0 5 11 (-50259626223837) true).map Grid.toRows)
private def box12117_5_gram5_right : Option (Grid 12) := box12117_5_gram5_rightRows.map Grid.ofRows
private theorem box12117_5_gram5_right_eq : splitChild? row12117Orientation.signs box12117_5_gram5_run0 0 0 5 11 (-50259626223837) true = box12117_5_gram5_right := by decide +kernel

private def box12117_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram5_left.bind (run row12117Orientation.signs 27 0x621021b7729672b5b1a492b1754160315198a197b176b1a461a4619451949174a197619791a4a19754baa7b974b964b9a796a9b5b495))).map Grid.toRows)
private def box12117_5_gram6_run0 : Option (Grid 12) := box12117_5_gram6_run0Rows.map Grid.ofRows
private theorem box12117_5_gram6_run0_eq : (box12117_5_gram5_left.bind (run row12117Orientation.signs 27 0x621021b7729672b5b1a492b1754160315198a197b176b1a461a4619451949174a197619791a4a19754baa7b974b964b9a796a9b5b495)) = box12117_5_gram6_run0 := by decide +kernel

private theorem box12117_5_gram6_run : box12117_5_gram5_left.bind (run row12117Orientation.signs 27 0x621021b7729672b5b1a492b1754160315198a197b176b1a461a4619451949174a197619791a4a19754baa7b974b964b9a796a9b5b495) = box12117_5_gram6_run0 :=
  box12117_5_gram6_run0_eq

def box12117_5_gram6 : Tree 12 := .close 27 0x621021b7729672b5b1a492b1754160315198a197b176b1a461a4619451949174a197619791a4a19754baa7b974b964b9a796a9b5b495
private theorem box12117_5_gram6_checked : box12117_5_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box12117_5_gram6_run (by decide +kernel)

private def box12117_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram5_right.bind (run row12117Orientation.signs 31 0xb15451b2b152b5212130321021b851985197b1769176b1a461a451a4619481b2b1a8a1976197b1a491a45497a19791a475baa7b9a197a796a9b5a8b582b5))).map Grid.toRows)
private def box12117_5_gram7_run0 : Option (Grid 12) := box12117_5_gram7_run0Rows.map Grid.ofRows
private theorem box12117_5_gram7_run0_eq : (box12117_5_gram5_right.bind (run row12117Orientation.signs 31 0xb15451b2b152b5212130321021b851985197b1769176b1a461a451a4619481b2b1a8a1976197b1a491a45497a19791a475baa7b9a197a796a9b5a8b582b5)) = box12117_5_gram7_run0 := by decide +kernel

private theorem box12117_5_gram7_run : box12117_5_gram5_right.bind (run row12117Orientation.signs 31 0xb15451b2b152b5212130321021b851985197b1769176b1a461a451a4619481b2b1a8a1976197b1a491a45497a19791a475baa7b9a197a796a9b5a8b582b5) = box12117_5_gram7_run0 :=
  box12117_5_gram7_run0_eq

def box12117_5_gram7 : Tree 12 := .close 31 0xb15451b2b152b5212130321021b851985197b1769176b1a461a451a4619481b2b1a8a1976197b1a491a45497a19791a475baa7b9a197a796a9b5a8b582b5
private theorem box12117_5_gram7_checked : box12117_5_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box12117_5_gram7_run (by decide +kernel)

def box12117_5_gram5 : Tree 12 := .split 1 0x75b9 5 11 (-50259626223837) box12117_5_gram6 box12117_5_gram7
private theorem box12117_5_gram5_checked : box12117_5_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box12117_5_gram5_run box12117_5_gram5_left_eq box12117_5_gram5_right_eq box12117_5_gram6_checked box12117_5_gram7_checked

def box12117_5_gram3 : Tree 12 := .split 0 0x0 5 9 (-159249262494504) box12117_5_gram4 box12117_5_gram5
private theorem box12117_5_gram3_checked : box12117_5_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box12117_5_gram3_run box12117_5_gram3_left_eq box12117_5_gram3_right_eq box12117_5_gram4_checked box12117_5_gram5_checked

def box12117_5_gram1 : Tree 12 := .split 2 0x74b9b495 5 11 (-81535698209987) box12117_5_gram2 box12117_5_gram3
private theorem box12117_5_gram1_checked : box12117_5_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_5_gram1_run box12117_5_gram1_left_eq box12117_5_gram1_right_eq box12117_5_gram2_checked box12117_5_gram3_checked

private theorem box12117_5_gram8_run : box12117_5_gram0_right.bind (run row12117Orientation.signs 0 0x0) = box12117_5_gram0_right :=
  run_from_zero row12117Orientation.signs 0 box12117_5_gram0_right

private def box12117_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram0_right 0 0 5 11 (-112494026408898) false).map Grid.toRows)
private def box12117_5_gram8_left : Option (Grid 12) := box12117_5_gram8_leftRows.map Grid.ofRows
private theorem box12117_5_gram8_left_eq : splitChild? row12117Orientation.signs box12117_5_gram0_right 0 0 5 11 (-112494026408898) false = box12117_5_gram8_left := by decide +kernel

private def box12117_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram0_right 0 0 5 11 (-112494026408898) true).map Grid.toRows)
private def box12117_5_gram8_right : Option (Grid 12) := box12117_5_gram8_rightRows.map Grid.ofRows
private theorem box12117_5_gram8_right_eq : splitChild? row12117Orientation.signs box12117_5_gram0_right 0 0 5 11 (-112494026408898) true = box12117_5_gram8_right := by decide +kernel

private def box12117_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram8_left.bind (run row12117Orientation.signs 5 0x54bab5a8a8b5b8a5b495))).map Grid.toRows)
private def box12117_5_gram9_run0 : Option (Grid 12) := box12117_5_gram9_run0Rows.map Grid.ofRows
private theorem box12117_5_gram9_run0_eq : (box12117_5_gram8_left.bind (run row12117Orientation.signs 5 0x54bab5a8a8b5b8a5b495)) = box12117_5_gram9_run0 := by decide +kernel

private theorem box12117_5_gram9_run : box12117_5_gram8_left.bind (run row12117Orientation.signs 5 0x54bab5a8a8b5b8a5b495) = box12117_5_gram9_run0 :=
  box12117_5_gram9_run0_eq

private def box12117_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram9_run0 0 0 5 9 (-65738790323292) false).map Grid.toRows)
private def box12117_5_gram9_left : Option (Grid 12) := box12117_5_gram9_leftRows.map Grid.ofRows
private theorem box12117_5_gram9_left_eq : splitChild? row12117Orientation.signs box12117_5_gram9_run0 0 0 5 9 (-65738790323292) false = box12117_5_gram9_left := by decide +kernel

private def box12117_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram9_run0 0 0 5 9 (-65738790323292) true).map Grid.toRows)
private def box12117_5_gram9_right : Option (Grid 12) := box12117_5_gram9_rightRows.map Grid.ofRows
private theorem box12117_5_gram9_right_eq : splitChild? row12117Orientation.signs box12117_5_gram9_run0 0 0 5 9 (-65738790323292) true = box12117_5_gram9_right := by decide +kernel

private def box12117_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram9_left.bind (run row12117Orientation.signs 14 0x32b863b7b37232b8b37232b882b554bab596729665b972b992b5b495))).map Grid.toRows)
private def box12117_5_gram10_run0 : Option (Grid 12) := box12117_5_gram10_run0Rows.map Grid.ofRows
private theorem box12117_5_gram10_run0_eq : (box12117_5_gram9_left.bind (run row12117Orientation.signs 14 0x32b863b7b37232b8b37232b882b554bab596729665b972b992b5b495)) = box12117_5_gram10_run0 := by decide +kernel

private theorem box12117_5_gram10_run : box12117_5_gram9_left.bind (run row12117Orientation.signs 14 0x32b863b7b37232b8b37232b882b554bab596729665b972b992b5b495) = box12117_5_gram10_run0 :=
  box12117_5_gram10_run0_eq

private def box12117_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram10_run0 0 0 5 11 (-136492821266473) false).map Grid.toRows)
private def box12117_5_gram10_left : Option (Grid 12) := box12117_5_gram10_leftRows.map Grid.ofRows
private theorem box12117_5_gram10_left_eq : splitChild? row12117Orientation.signs box12117_5_gram10_run0 0 0 5 11 (-136492821266473) false = box12117_5_gram10_left := by decide +kernel

private def box12117_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram10_run0 0 0 5 11 (-136492821266473) true).map Grid.toRows)
private def box12117_5_gram10_right : Option (Grid 12) := box12117_5_gram10_rightRows.map Grid.ofRows
private theorem box12117_5_gram10_right_eq : splitChild? row12117Orientation.signs box12117_5_gram10_run0 0 0 5 11 (-136492821266473) true = box12117_5_gram10_right := by decide +kernel

private def box12117_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram10_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_5_gram11_run0 : Option (Grid 12) := box12117_5_gram11_run0Rows.map Grid.ofRows
private theorem box12117_5_gram11_run0_eq : (box12117_5_gram10_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_5_gram11_run0 := by decide +kernel

private theorem box12117_5_gram11_run : box12117_5_gram10_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_5_gram11_run0 :=
  box12117_5_gram11_run0_eq

def box12117_5_gram11 : Tree 12 := .close 1 0xb8a5
private theorem box12117_5_gram11_checked : box12117_5_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box12117_5_gram11_run (by decide +kernel)

private def box12117_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram10_right.bind (run row12117Orientation.signs 32 0x1043436240626452654264324271213043104210321074b964b963b721b7b1a46054b37240312130431032b8a197a18743a642b5b4a5a964a954b372403154ba64b9a7b8a3b832b863b743a6b4a587b3b37254ba64b9a3b832b8a8b582b5b4a5b372))).map Grid.toRows)
private def box12117_5_gram12_run0 : Option (Grid 12) := box12117_5_gram12_run0Rows.map Grid.ofRows
private theorem box12117_5_gram12_run0_eq : (box12117_5_gram10_right.bind (run row12117Orientation.signs 32 0x1043436240626452654264324271213043104210321074b964b963b721b7b1a46054b37240312130431032b8a197a18743a642b5b4a5a964a954b372403154ba64b9a7b8a3b832b863b743a6b4a587b3b37254ba64b9a3b832b8a8b582b5b4a5b372)) = box12117_5_gram12_run0 := by decide +kernel

private def box12117_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram12_run0.bind (run row12117Orientation.signs 17 0x1043436240626452654264324271213043104210321074b964b963b721b7b1a46054))).map Grid.toRows)
private def box12117_5_gram12_run32 : Option (Grid 12) := box12117_5_gram12_run32Rows.map Grid.ofRows
private theorem box12117_5_gram12_run32_eq : (box12117_5_gram12_run0.bind (run row12117Orientation.signs 17 0x1043436240626452654264324271213043104210321074b964b963b721b7b1a46054)) = box12117_5_gram12_run32 := by decide +kernel

private theorem box12117_5_gram12_run : box12117_5_gram10_right.bind (run row12117Orientation.signs 49 0x1043436240626452654264324271213043104210321074b964b963b721b7b1a46054b37240312130431032b8a197a18743a642b5b4a5a964a954b372403154ba64b9a7b8a3b832b863b743a6b4a587b3b37254ba64b9a3b832b8a8b582b5b4a5b372) = box12117_5_gram12_run32 :=
  run_from_eq row12117Orientation.signs 32 17 0x1043436240626452654264324271213043104210321074b964b963b721b7b1a46054b37240312130431032b8a197a18743a642b5b4a5a964a954b372403154ba64b9a7b8a3b832b863b743a6b4a587b3b37254ba64b9a3b832b8a8b582b5b4a5b372 box12117_5_gram12_run0_eq (box12117_5_gram12_run32_eq)

def box12117_5_gram12 : Tree 12 := .close 49 0x1043436240626452654264324271213043104210321074b964b963b721b7b1a46054b37240312130431032b8a197a18743a642b5b4a5a964a954b372403154ba64b9a7b8a3b832b863b743a6b4a587b3b37254ba64b9a3b832b8a8b582b5b4a5b372
private theorem box12117_5_gram12_checked : box12117_5_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box12117_5_gram12_run (by decide +kernel)

def box12117_5_gram10 : Tree 12 := .split 14 0x32b863b7b37232b8b37232b882b554bab596729665b972b992b5b495 5 11 (-136492821266473) box12117_5_gram11 box12117_5_gram12
private theorem box12117_5_gram10_checked : box12117_5_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box12117_5_gram10_run box12117_5_gram10_left_eq box12117_5_gram10_right_eq box12117_5_gram11_checked box12117_5_gram12_checked

private def box12117_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram9_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_5_gram13_run0 : Option (Grid 12) := box12117_5_gram13_run0Rows.map Grid.ofRows
private theorem box12117_5_gram13_run0_eq : (box12117_5_gram9_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_5_gram13_run0 := by decide +kernel

private theorem box12117_5_gram13_run : box12117_5_gram9_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_5_gram13_run0 :=
  box12117_5_gram13_run0_eq

private def box12117_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram13_run0 0 0 5 11 (-141246060366978) false).map Grid.toRows)
private def box12117_5_gram13_left : Option (Grid 12) := box12117_5_gram13_leftRows.map Grid.ofRows
private theorem box12117_5_gram13_left_eq : splitChild? row12117Orientation.signs box12117_5_gram13_run0 0 0 5 11 (-141246060366978) false = box12117_5_gram13_left := by decide +kernel

private def box12117_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram13_run0 0 0 5 11 (-141246060366978) true).map Grid.toRows)
private def box12117_5_gram13_right : Option (Grid 12) := box12117_5_gram13_rightRows.map Grid.ofRows
private theorem box12117_5_gram13_right_eq : splitChild? row12117Orientation.signs box12117_5_gram13_run0 0 0 5 11 (-141246060366978) true = box12117_5_gram13_right := by decide +kernel

private def box12117_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram13_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_5_gram14_run0 : Option (Grid 12) := box12117_5_gram14_run0Rows.map Grid.ofRows
private theorem box12117_5_gram14_run0_eq : (box12117_5_gram13_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_5_gram14_run0 := by decide +kernel

private theorem box12117_5_gram14_run : box12117_5_gram13_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_5_gram14_run0 :=
  box12117_5_gram14_run0_eq

def box12117_5_gram14 : Tree 12 := .close 1 0xb8a5
private theorem box12117_5_gram14_checked : box12117_5_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box12117_5_gram14_run (by decide +kernel)

private def box12117_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram13_right.bind (run row12117Orientation.signs 1 0x50b8))).map Grid.toRows)
private def box12117_5_gram15_run0 : Option (Grid 12) := box12117_5_gram15_run0Rows.map Grid.ofRows
private theorem box12117_5_gram15_run0_eq : (box12117_5_gram13_right.bind (run row12117Orientation.signs 1 0x50b8)) = box12117_5_gram15_run0 := by decide +kernel

private theorem box12117_5_gram15_run : box12117_5_gram13_right.bind (run row12117Orientation.signs 1 0x50b8) = box12117_5_gram15_run0 :=
  box12117_5_gram15_run0_eq

private def box12117_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram15_run0 0 0 5 9 (-42361172280489) false).map Grid.toRows)
private def box12117_5_gram15_left : Option (Grid 12) := box12117_5_gram15_leftRows.map Grid.ofRows
private theorem box12117_5_gram15_left_eq : splitChild? row12117Orientation.signs box12117_5_gram15_run0 0 0 5 9 (-42361172280489) false = box12117_5_gram15_left := by decide +kernel

private def box12117_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram15_run0 0 0 5 9 (-42361172280489) true).map Grid.toRows)
private def box12117_5_gram15_right : Option (Grid 12) := box12117_5_gram15_rightRows.map Grid.ofRows
private theorem box12117_5_gram15_right_eq : splitChild? row12117Orientation.signs box12117_5_gram15_run0 0 0 5 9 (-42361172280489) true = box12117_5_gram15_right := by decide +kernel

private def box12117_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram15_left.bind (run row12117Orientation.signs 32 0x6054506240314310605450626054506260545062605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495))).map Grid.toRows)
private def box12117_5_gram16_run0 : Option (Grid 12) := box12117_5_gram16_run0Rows.map Grid.ofRows
private theorem box12117_5_gram16_run0_eq : (box12117_5_gram15_left.bind (run row12117Orientation.signs 32 0x6054506240314310605450626054506260545062605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495)) = box12117_5_gram16_run0 := by decide +kernel

private def box12117_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram16_run0.bind (run row12117Orientation.signs 2 0x60545062))).map Grid.toRows)
private def box12117_5_gram16_run32 : Option (Grid 12) := box12117_5_gram16_run32Rows.map Grid.ofRows
private theorem box12117_5_gram16_run32_eq : (box12117_5_gram16_run0.bind (run row12117Orientation.signs 2 0x60545062)) = box12117_5_gram16_run32 := by decide +kernel

private theorem box12117_5_gram16_run : box12117_5_gram15_left.bind (run row12117Orientation.signs 34 0x6054506240314310605450626054506260545062605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495) = box12117_5_gram16_run32 :=
  run_from_eq row12117Orientation.signs 32 2 0x6054506240314310605450626054506260545062605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495 box12117_5_gram16_run0_eq (box12117_5_gram16_run32_eq)

private def box12117_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram16_run32 0 0 5 11 (-126870043387938) false).map Grid.toRows)
private def box12117_5_gram16_left : Option (Grid 12) := box12117_5_gram16_leftRows.map Grid.ofRows
private theorem box12117_5_gram16_left_eq : splitChild? row12117Orientation.signs box12117_5_gram16_run32 0 0 5 11 (-126870043387938) false = box12117_5_gram16_left := by decide +kernel

private def box12117_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram16_run32 0 0 5 11 (-126870043387938) true).map Grid.toRows)
private def box12117_5_gram16_right : Option (Grid 12) := box12117_5_gram16_rightRows.map Grid.ofRows
private theorem box12117_5_gram16_right_eq : splitChild? row12117Orientation.signs box12117_5_gram16_run32 0 0 5 11 (-126870043387938) true = box12117_5_gram16_right := by decide +kernel

private def box12117_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram16_left.bind (run row12117Orientation.signs 21 0x9085506490546054906254ba64b950b8b5a8b0a8a087b076a8b5a7b592b5b8a5b4a5b495a05460545062))).map Grid.toRows)
private def box12117_5_gram17_run0 : Option (Grid 12) := box12117_5_gram17_run0Rows.map Grid.ofRows
private theorem box12117_5_gram17_run0_eq : (box12117_5_gram16_left.bind (run row12117Orientation.signs 21 0x9085506490546054906254ba64b950b8b5a8b0a8a087b076a8b5a7b592b5b8a5b4a5b495a05460545062)) = box12117_5_gram17_run0 := by decide +kernel

private theorem box12117_5_gram17_run : box12117_5_gram16_left.bind (run row12117Orientation.signs 21 0x9085506490546054906254ba64b950b8b5a8b0a8a087b076a8b5a7b592b5b8a5b4a5b495a05460545062) = box12117_5_gram17_run0 :=
  box12117_5_gram17_run0_eq

def box12117_5_gram17 : Tree 12 := .close 21 0x9085506490546054906254ba64b950b8b5a8b0a8a087b076a8b5a7b592b5b8a5b4a5b495a05460545062
private theorem box12117_5_gram17_checked : box12117_5_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box12117_5_gram17_run (by decide +kernel)

private def box12117_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram16_right.bind (run row12117Orientation.signs 15 0xb0855064b0544031431050b84065b0545062437174b964b9b49560545062))).map Grid.toRows)
private def box12117_5_gram18_run0 : Option (Grid 12) := box12117_5_gram18_run0Rows.map Grid.ofRows
private theorem box12117_5_gram18_run0_eq : (box12117_5_gram16_right.bind (run row12117Orientation.signs 15 0xb0855064b0544031431050b84065b0545062437174b964b9b49560545062)) = box12117_5_gram18_run0 := by decide +kernel

private theorem box12117_5_gram18_run : box12117_5_gram16_right.bind (run row12117Orientation.signs 15 0xb0855064b0544031431050b84065b0545062437174b964b9b49560545062) = box12117_5_gram18_run0 :=
  box12117_5_gram18_run0_eq

def box12117_5_gram18 : Tree 12 := .close 15 0xb0855064b0544031431050b84065b0545062437174b964b9b49560545062
private theorem box12117_5_gram18_checked : box12117_5_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box12117_5_gram18_run (by decide +kernel)

def box12117_5_gram16 : Tree 12 := .split 34 0x6054506240314310605450626054506260545062605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495 5 11 (-126870043387938) box12117_5_gram17 box12117_5_gram18
private theorem box12117_5_gram16_checked : box12117_5_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box12117_5_gram16_run box12117_5_gram16_left_eq box12117_5_gram16_right_eq box12117_5_gram17_checked box12117_5_gram18_checked

private def box12117_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram15_right.bind (run row12117Orientation.signs 24 0x40989085906450646054403184704310509870849064605440314310437140317495437175b965b974b9b49584957495))).map Grid.toRows)
private def box12117_5_gram19_run0 : Option (Grid 12) := box12117_5_gram19_run0Rows.map Grid.ofRows
private theorem box12117_5_gram19_run0_eq : (box12117_5_gram15_right.bind (run row12117Orientation.signs 24 0x40989085906450646054403184704310509870849064605440314310437140317495437175b965b974b9b49584957495)) = box12117_5_gram19_run0 := by decide +kernel

private theorem box12117_5_gram19_run : box12117_5_gram15_right.bind (run row12117Orientation.signs 24 0x40989085906450646054403184704310509870849064605440314310437140317495437175b965b974b9b49584957495) = box12117_5_gram19_run0 :=
  box12117_5_gram19_run0_eq

def box12117_5_gram19 : Tree 12 := .close 24 0x40989085906450646054403184704310509870849064605440314310437140317495437175b965b974b9b49584957495
private theorem box12117_5_gram19_checked : box12117_5_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box12117_5_gram19_run (by decide +kernel)

def box12117_5_gram15 : Tree 12 := .split 1 0x50b8 5 9 (-42361172280489) box12117_5_gram16 box12117_5_gram19
private theorem box12117_5_gram15_checked : box12117_5_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box12117_5_gram15_run box12117_5_gram15_left_eq box12117_5_gram15_right_eq box12117_5_gram16_checked box12117_5_gram19_checked

def box12117_5_gram13 : Tree 12 := .split 1 0x7596 5 11 (-141246060366978) box12117_5_gram14 box12117_5_gram15
private theorem box12117_5_gram13_checked : box12117_5_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box12117_5_gram13_run box12117_5_gram13_left_eq box12117_5_gram13_right_eq box12117_5_gram14_checked box12117_5_gram15_checked

def box12117_5_gram9 : Tree 12 := .split 5 0x54bab5a8a8b5b8a5b495 5 9 (-65738790323292) box12117_5_gram10 box12117_5_gram13
private theorem box12117_5_gram9_checked : box12117_5_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box12117_5_gram9_run box12117_5_gram9_left_eq box12117_5_gram9_right_eq box12117_5_gram10_checked box12117_5_gram13_checked

private theorem box12117_5_gram20_run : box12117_5_gram8_right.bind (run row12117Orientation.signs 0 0x0) = box12117_5_gram8_right :=
  run_from_zero row12117Orientation.signs 0 box12117_5_gram8_right

private def box12117_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram8_right 0 0 5 9 (-65738790323292) false).map Grid.toRows)
private def box12117_5_gram20_left : Option (Grid 12) := box12117_5_gram20_leftRows.map Grid.ofRows
private theorem box12117_5_gram20_left_eq : splitChild? row12117Orientation.signs box12117_5_gram8_right 0 0 5 9 (-65738790323292) false = box12117_5_gram20_left := by decide +kernel

private def box12117_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram8_right 0 0 5 9 (-65738790323292) true).map Grid.toRows)
private def box12117_5_gram20_right : Option (Grid 12) := box12117_5_gram20_rightRows.map Grid.ofRows
private theorem box12117_5_gram20_right_eq : splitChild? row12117Orientation.signs box12117_5_gram8_right 0 0 5 9 (-65738790323292) true = box12117_5_gram20_right := by decide +kernel

private def box12117_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram20_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_5_gram21_run0 : Option (Grid 12) := box12117_5_gram21_run0Rows.map Grid.ofRows
private theorem box12117_5_gram21_run0_eq : (box12117_5_gram20_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_5_gram21_run0 := by decide +kernel

private theorem box12117_5_gram21_run : box12117_5_gram20_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_5_gram21_run0 :=
  box12117_5_gram21_run0_eq

private def box12117_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram21_run0 0 0 5 11 (-65738790323292) false).map Grid.toRows)
private def box12117_5_gram21_left : Option (Grid 12) := box12117_5_gram21_leftRows.map Grid.ofRows
private theorem box12117_5_gram21_left_eq : splitChild? row12117Orientation.signs box12117_5_gram21_run0 0 0 5 11 (-65738790323292) false = box12117_5_gram21_left := by decide +kernel

private def box12117_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram21_run0 0 0 5 11 (-65738790323292) true).map Grid.toRows)
private def box12117_5_gram21_right : Option (Grid 12) := box12117_5_gram21_rightRows.map Grid.ofRows
private theorem box12117_5_gram21_right_eq : splitChild? row12117Orientation.signs box12117_5_gram21_run0 0 0 5 11 (-65738790323292) true = box12117_5_gram21_right := by decide +kernel

private theorem box12117_5_gram22_run : box12117_5_gram21_left.bind (run row12117Orientation.signs 0 0x0) = box12117_5_gram21_left :=
  run_from_zero row12117Orientation.signs 0 box12117_5_gram21_left

private def box12117_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram21_left 0 0 5 9 (-89116408366095) false).map Grid.toRows)
private def box12117_5_gram22_left : Option (Grid 12) := box12117_5_gram22_leftRows.map Grid.ofRows
private theorem box12117_5_gram22_left_eq : splitChild? row12117Orientation.signs box12117_5_gram21_left 0 0 5 9 (-89116408366095) false = box12117_5_gram22_left := by decide +kernel

private def box12117_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram21_left 0 0 5 9 (-89116408366095) true).map Grid.toRows)
private def box12117_5_gram22_right : Option (Grid 12) := box12117_5_gram22_rightRows.map Grid.ofRows
private theorem box12117_5_gram22_right_eq : splitChild? row12117Orientation.signs box12117_5_gram21_left 0 0 5 9 (-89116408366095) true = box12117_5_gram22_right := by decide +kernel

private theorem box12117_5_gram23_run : box12117_5_gram22_left.bind (run row12117Orientation.signs 0 0x0) = box12117_5_gram22_left :=
  run_from_zero row12117Orientation.signs 0 box12117_5_gram22_left

private def box12117_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram22_left 0 0 5 11 (-89116408366095) false).map Grid.toRows)
private def box12117_5_gram23_left : Option (Grid 12) := box12117_5_gram23_leftRows.map Grid.ofRows
private theorem box12117_5_gram23_left_eq : splitChild? row12117Orientation.signs box12117_5_gram22_left 0 0 5 11 (-89116408366095) false = box12117_5_gram23_left := by decide +kernel

private def box12117_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram22_left 0 0 5 11 (-89116408366095) true).map Grid.toRows)
private def box12117_5_gram23_right : Option (Grid 12) := box12117_5_gram23_rightRows.map Grid.ofRows
private theorem box12117_5_gram23_right_eq : splitChild? row12117Orientation.signs box12117_5_gram22_left 0 0 5 11 (-89116408366095) true = box12117_5_gram23_right := by decide +kernel

private def box12117_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram23_left.bind (run row12117Orientation.signs 22 0x21b7b194917491722130321021b7b1a491a4a19772967285a964a7b975b974b964b9a796a9b592b582b5b495))).map Grid.toRows)
private def box12117_5_gram24_run0 : Option (Grid 12) := box12117_5_gram24_run0Rows.map Grid.ofRows
private theorem box12117_5_gram24_run0_eq : (box12117_5_gram23_left.bind (run row12117Orientation.signs 22 0x21b7b194917491722130321021b7b1a491a4a19772967285a964a7b975b974b964b9a796a9b592b582b5b495)) = box12117_5_gram24_run0 := by decide +kernel

private theorem box12117_5_gram24_run : box12117_5_gram23_left.bind (run row12117Orientation.signs 22 0x21b7b194917491722130321021b7b1a491a4a19772967285a964a7b975b974b964b9a796a9b592b582b5b495) = box12117_5_gram24_run0 :=
  box12117_5_gram24_run0_eq

def box12117_5_gram24 : Tree 12 := .close 22 0x21b7b194917491722130321021b7b1a491a4a19772967285a964a7b975b974b964b9a796a9b592b582b5b495
private theorem box12117_5_gram24_checked : box12117_5_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box12117_5_gram24_run (by decide +kernel)

private def box12117_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram23_right.bind (run row12117Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12117_5_gram25_run0 : Option (Grid 12) := box12117_5_gram25_run0Rows.map Grid.ofRows
private theorem box12117_5_gram25_run0_eq : (box12117_5_gram23_right.bind (run row12117Orientation.signs 1 0x82b5)) = box12117_5_gram25_run0 := by decide +kernel

private theorem box12117_5_gram25_run : box12117_5_gram23_right.bind (run row12117Orientation.signs 1 0x82b5) = box12117_5_gram25_run0 :=
  box12117_5_gram25_run0_eq

private def box12117_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram25_run0 0 0 5 9 (-100805217387497) false).map Grid.toRows)
private def box12117_5_gram25_left : Option (Grid 12) := box12117_5_gram25_leftRows.map Grid.ofRows
private theorem box12117_5_gram25_left_eq : splitChild? row12117Orientation.signs box12117_5_gram25_run0 0 0 5 9 (-100805217387497) false = box12117_5_gram25_left := by decide +kernel

private def box12117_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram25_run0 0 0 5 9 (-100805217387497) true).map Grid.toRows)
private def box12117_5_gram25_right : Option (Grid 12) := box12117_5_gram25_rightRows.map Grid.ofRows
private theorem box12117_5_gram25_right_eq : splitChild? row12117Orientation.signs box12117_5_gram25_run0 0 0 5 9 (-100805217387497) true = box12117_5_gram25_right := by decide +kernel

private def box12117_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram25_left.bind (run row12117Orientation.signs 31 0x72b172612130321021b8b17681b5b1a461a4619491745174a1976197519791a451a475b9a197759672b591a454baa7b975b965b974b9a197a796a9b5b495))).map Grid.toRows)
private def box12117_5_gram26_run0 : Option (Grid 12) := box12117_5_gram26_run0Rows.map Grid.ofRows
private theorem box12117_5_gram26_run0_eq : (box12117_5_gram25_left.bind (run row12117Orientation.signs 31 0x72b172612130321021b8b17681b5b1a461a4619491745174a1976197519791a451a475b9a197759672b591a454baa7b975b965b974b9a197a796a9b5b495)) = box12117_5_gram26_run0 := by decide +kernel

private theorem box12117_5_gram26_run : box12117_5_gram25_left.bind (run row12117Orientation.signs 31 0x72b172612130321021b8b17681b5b1a461a4619491745174a1976197519791a451a475b9a197759672b591a454baa7b975b965b974b9a197a796a9b5b495) = box12117_5_gram26_run0 :=
  box12117_5_gram26_run0_eq

def box12117_5_gram26 : Tree 12 := .close 31 0x72b172612130321021b8b17681b5b1a461a4619491745174a1976197519791a451a475b9a197759672b591a454baa7b975b965b974b9a197a796a9b5b495
private theorem box12117_5_gram26_checked : box12117_5_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box12117_5_gram26_run (by decide +kernel)

private def box12117_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram25_right.bind (run row12117Orientation.signs 14 0x61a4619461525198a197519791a451a4a197a7b575b965b97596a9b5))).map Grid.toRows)
private def box12117_5_gram27_run0 : Option (Grid 12) := box12117_5_gram27_run0Rows.map Grid.ofRows
private theorem box12117_5_gram27_run0_eq : (box12117_5_gram25_right.bind (run row12117Orientation.signs 14 0x61a4619461525198a197519791a451a4a197a7b575b965b97596a9b5)) = box12117_5_gram27_run0 := by decide +kernel

private theorem box12117_5_gram27_run : box12117_5_gram25_right.bind (run row12117Orientation.signs 14 0x61a4619461525198a197519791a451a4a197a7b575b965b97596a9b5) = box12117_5_gram27_run0 :=
  box12117_5_gram27_run0_eq

def box12117_5_gram27 : Tree 12 := .close 14 0x61a4619461525198a197519791a451a4a197a7b575b965b97596a9b5
private theorem box12117_5_gram27_checked : box12117_5_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box12117_5_gram27_run (by decide +kernel)

def box12117_5_gram25 : Tree 12 := .split 1 0x82b5 5 9 (-100805217387497) box12117_5_gram26 box12117_5_gram27
private theorem box12117_5_gram25_checked : box12117_5_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box12117_5_gram25_run box12117_5_gram25_left_eq box12117_5_gram25_right_eq box12117_5_gram26_checked box12117_5_gram27_checked

def box12117_5_gram23 : Tree 12 := .split 0 0x0 5 11 (-89116408366095) box12117_5_gram24 box12117_5_gram25
private theorem box12117_5_gram23_checked : box12117_5_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box12117_5_gram23_run box12117_5_gram23_left_eq box12117_5_gram23_right_eq box12117_5_gram24_checked box12117_5_gram25_checked

private def box12117_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram22_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_5_gram28_run0 : Option (Grid 12) := box12117_5_gram28_run0Rows.map Grid.ofRows
private theorem box12117_5_gram28_run0_eq : (box12117_5_gram22_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_5_gram28_run0 := by decide +kernel

private theorem box12117_5_gram28_run : box12117_5_gram22_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_5_gram28_run0 :=
  box12117_5_gram28_run0_eq

private def box12117_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram28_run0 0 0 5 11 (-89116408366095) false).map Grid.toRows)
private def box12117_5_gram28_left : Option (Grid 12) := box12117_5_gram28_leftRows.map Grid.ofRows
private theorem box12117_5_gram28_left_eq : splitChild? row12117Orientation.signs box12117_5_gram28_run0 0 0 5 11 (-89116408366095) false = box12117_5_gram28_left := by decide +kernel

private def box12117_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram28_run0 0 0 5 11 (-89116408366095) true).map Grid.toRows)
private def box12117_5_gram28_right : Option (Grid 12) := box12117_5_gram28_rightRows.map Grid.ofRows
private theorem box12117_5_gram28_right_eq : splitChild? row12117Orientation.signs box12117_5_gram28_run0 0 0 5 11 (-89116408366095) true = box12117_5_gram28_right := by decide +kernel

private theorem box12117_5_gram29_run : box12117_5_gram28_left.bind (run row12117Orientation.signs 0 0x0) = box12117_5_gram28_left :=
  run_from_zero row12117Orientation.signs 0 box12117_5_gram28_left

private def box12117_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram28_left 0 0 5 9 (-77427599344694) false).map Grid.toRows)
private def box12117_5_gram29_left : Option (Grid 12) := box12117_5_gram29_leftRows.map Grid.ofRows
private theorem box12117_5_gram29_left_eq : splitChild? row12117Orientation.signs box12117_5_gram28_left 0 0 5 9 (-77427599344694) false = box12117_5_gram29_left := by decide +kernel

private def box12117_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram28_left 0 0 5 9 (-77427599344694) true).map Grid.toRows)
private def box12117_5_gram29_right : Option (Grid 12) := box12117_5_gram29_rightRows.map Grid.ofRows
private theorem box12117_5_gram29_right_eq : splitChild? row12117Orientation.signs box12117_5_gram28_left 0 0 5 9 (-77427599344694) true = box12117_5_gram29_right := by decide +kernel

private def box12117_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram29_left.bind (run row12117Orientation.signs 2 0x75b992b5))).map Grid.toRows)
private def box12117_5_gram30_run0 : Option (Grid 12) := box12117_5_gram30_run0Rows.map Grid.ofRows
private theorem box12117_5_gram30_run0_eq : (box12117_5_gram29_left.bind (run row12117Orientation.signs 2 0x75b992b5)) = box12117_5_gram30_run0 := by decide +kernel

private theorem box12117_5_gram30_run : box12117_5_gram29_left.bind (run row12117Orientation.signs 2 0x75b992b5) = box12117_5_gram30_run0 :=
  box12117_5_gram30_run0_eq

private def box12117_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram30_run0 0 0 5 11 (-100805217387497) false).map Grid.toRows)
private def box12117_5_gram30_left : Option (Grid 12) := box12117_5_gram30_leftRows.map Grid.ofRows
private theorem box12117_5_gram30_left_eq : splitChild? row12117Orientation.signs box12117_5_gram30_run0 0 0 5 11 (-100805217387497) false = box12117_5_gram30_left := by decide +kernel

private def box12117_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram30_run0 0 0 5 11 (-100805217387497) true).map Grid.toRows)
private def box12117_5_gram30_right : Option (Grid 12) := box12117_5_gram30_rightRows.map Grid.ofRows
private theorem box12117_5_gram30_right_eq : splitChild? row12117Orientation.signs box12117_5_gram30_run0 0 0 5 11 (-100805217387497) true = box12117_5_gram30_right := by decide +kernel

private def box12117_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram30_left.bind (run row12117Orientation.signs 24 0x71427432427172412130321021b742a6a2b542b5b1a454ba74b9a2b8a1977296a9b5a8b5a7b592b582b572b5b8a5b495))).map Grid.toRows)
private def box12117_5_gram31_run0 : Option (Grid 12) := box12117_5_gram31_run0Rows.map Grid.ofRows
private theorem box12117_5_gram31_run0_eq : (box12117_5_gram30_left.bind (run row12117Orientation.signs 24 0x71427432427172412130321021b742a6a2b542b5b1a454ba74b9a2b8a1977296a9b5a8b5a7b592b582b572b5b8a5b495)) = box12117_5_gram31_run0 := by decide +kernel

private theorem box12117_5_gram31_run : box12117_5_gram30_left.bind (run row12117Orientation.signs 24 0x71427432427172412130321021b742a6a2b542b5b1a454ba74b9a2b8a1977296a9b5a8b5a7b592b582b572b5b8a5b495) = box12117_5_gram31_run0 :=
  box12117_5_gram31_run0_eq

def box12117_5_gram31 : Tree 12 := .close 24 0x71427432427172412130321021b742a6a2b542b5b1a454ba74b9a2b8a1977296a9b5a8b5a7b592b582b572b5b8a5b495
private theorem box12117_5_gram31_checked : box12117_5_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box12117_5_gram31_run (by decide +kernel)

private def box12117_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram30_right.bind (run row12117Orientation.signs 9 0x312021977296926591a465b9a197a796a9b5))).map Grid.toRows)
private def box12117_5_gram32_run0 : Option (Grid 12) := box12117_5_gram32_run0Rows.map Grid.ofRows
private theorem box12117_5_gram32_run0_eq : (box12117_5_gram30_right.bind (run row12117Orientation.signs 9 0x312021977296926591a465b9a197a796a9b5)) = box12117_5_gram32_run0 := by decide +kernel

private theorem box12117_5_gram32_run : box12117_5_gram30_right.bind (run row12117Orientation.signs 9 0x312021977296926591a465b9a197a796a9b5) = box12117_5_gram32_run0 :=
  box12117_5_gram32_run0_eq

def box12117_5_gram32 : Tree 12 := .close 9 0x312021977296926591a465b9a197a796a9b5
private theorem box12117_5_gram32_checked : box12117_5_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box12117_5_gram32_run (by decide +kernel)

def box12117_5_gram30 : Tree 12 := .split 2 0x75b992b5 5 11 (-100805217387497) box12117_5_gram31 box12117_5_gram32
private theorem box12117_5_gram30_checked : box12117_5_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box12117_5_gram30_run box12117_5_gram30_left_eq box12117_5_gram30_right_eq box12117_5_gram31_checked box12117_5_gram32_checked

private def box12117_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram29_right.bind (run row12117Orientation.signs 21 0x61a4619461525198a197519791a4a96464b9a197a187a7b58795b49554ba75b965b9a9b5a8b5b895b495))).map Grid.toRows)
private def box12117_5_gram33_run0 : Option (Grid 12) := box12117_5_gram33_run0Rows.map Grid.ofRows
private theorem box12117_5_gram33_run0_eq : (box12117_5_gram29_right.bind (run row12117Orientation.signs 21 0x61a4619461525198a197519791a4a96464b9a197a187a7b58795b49554ba75b965b9a9b5a8b5b895b495)) = box12117_5_gram33_run0 := by decide +kernel

private theorem box12117_5_gram33_run : box12117_5_gram29_right.bind (run row12117Orientation.signs 21 0x61a4619461525198a197519791a4a96464b9a197a187a7b58795b49554ba75b965b9a9b5a8b5b895b495) = box12117_5_gram33_run0 :=
  box12117_5_gram33_run0_eq

def box12117_5_gram33 : Tree 12 := .close 21 0x61a4619461525198a197519791a4a96464b9a197a187a7b58795b49554ba75b965b9a9b5a8b5b895b495
private theorem box12117_5_gram33_checked : box12117_5_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box12117_5_gram33_run (by decide +kernel)

def box12117_5_gram29 : Tree 12 := .split 0 0x0 5 9 (-77427599344694) box12117_5_gram30 box12117_5_gram33
private theorem box12117_5_gram29_checked : box12117_5_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box12117_5_gram29_run box12117_5_gram29_left_eq box12117_5_gram29_right_eq box12117_5_gram30_checked box12117_5_gram33_checked

private def box12117_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram28_right.bind (run row12117Orientation.signs 2 0xa7b575b9))).map Grid.toRows)
private def box12117_5_gram34_run0 : Option (Grid 12) := box12117_5_gram34_run0Rows.map Grid.ofRows
private theorem box12117_5_gram34_run0_eq : (box12117_5_gram28_right.bind (run row12117Orientation.signs 2 0xa7b575b9)) = box12117_5_gram34_run0 := by decide +kernel

private theorem box12117_5_gram34_run : box12117_5_gram28_right.bind (run row12117Orientation.signs 2 0xa7b575b9) = box12117_5_gram34_run0 :=
  box12117_5_gram34_run0_eq

private def box12117_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram34_run0 0 0 5 9 (-77427599344694) false).map Grid.toRows)
private def box12117_5_gram34_left : Option (Grid 12) := box12117_5_gram34_leftRows.map Grid.ofRows
private theorem box12117_5_gram34_left_eq : splitChild? row12117Orientation.signs box12117_5_gram34_run0 0 0 5 9 (-77427599344694) false = box12117_5_gram34_left := by decide +kernel

private def box12117_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram34_run0 0 0 5 9 (-77427599344694) true).map Grid.toRows)
private def box12117_5_gram34_right : Option (Grid 12) := box12117_5_gram34_rightRows.map Grid.ofRows
private theorem box12117_5_gram34_right_eq : splitChild? row12117Orientation.signs box12117_5_gram34_run0 0 0 5 9 (-77427599344694) true = box12117_5_gram34_right := by decide +kernel

private def box12117_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram34_left.bind (run row12117Orientation.signs 25 0x5142547142512130321042b951985197219742a674957295926591a454ba75b965b9a2b8a197a187a9b5a8b582b5b895b495))).map Grid.toRows)
private def box12117_5_gram35_run0 : Option (Grid 12) := box12117_5_gram35_run0Rows.map Grid.ofRows
private theorem box12117_5_gram35_run0_eq : (box12117_5_gram34_left.bind (run row12117Orientation.signs 25 0x5142547142512130321042b951985197219742a674957295926591a454ba75b965b9a2b8a197a187a9b5a8b582b5b895b495)) = box12117_5_gram35_run0 := by decide +kernel

private theorem box12117_5_gram35_run : box12117_5_gram34_left.bind (run row12117Orientation.signs 25 0x5142547142512130321042b951985197219742a674957295926591a454ba75b965b9a2b8a197a187a9b5a8b582b5b895b495) = box12117_5_gram35_run0 :=
  box12117_5_gram35_run0_eq

def box12117_5_gram35 : Tree 12 := .close 25 0x5142547142512130321042b951985197219742a674957295926591a454ba75b965b9a2b8a197a187a9b5a8b582b5b895b495
private theorem box12117_5_gram35_checked : box12117_5_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box12117_5_gram35_run (by decide +kernel)

private def box12117_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram34_right.bind (run row12117Orientation.signs 22 0x219792767295719591a421303210a1972197a187a9769276a7b5729591759265517375b965b953b8a9b5a8b5))).map Grid.toRows)
private def box12117_5_gram36_run0 : Option (Grid 12) := box12117_5_gram36_run0Rows.map Grid.ofRows
private theorem box12117_5_gram36_run0_eq : (box12117_5_gram34_right.bind (run row12117Orientation.signs 22 0x219792767295719591a421303210a1972197a187a9769276a7b5729591759265517375b965b953b8a9b5a8b5)) = box12117_5_gram36_run0 := by decide +kernel

private theorem box12117_5_gram36_run : box12117_5_gram34_right.bind (run row12117Orientation.signs 22 0x219792767295719591a421303210a1972197a187a9769276a7b5729591759265517375b965b953b8a9b5a8b5) = box12117_5_gram36_run0 :=
  box12117_5_gram36_run0_eq

def box12117_5_gram36 : Tree 12 := .close 22 0x219792767295719591a421303210a1972197a187a9769276a7b5729591759265517375b965b953b8a9b5a8b5
private theorem box12117_5_gram36_checked : box12117_5_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box12117_5_gram36_run (by decide +kernel)

def box12117_5_gram34 : Tree 12 := .split 2 0xa7b575b9 5 9 (-77427599344694) box12117_5_gram35 box12117_5_gram36
private theorem box12117_5_gram34_checked : box12117_5_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box12117_5_gram34_run box12117_5_gram34_left_eq box12117_5_gram34_right_eq box12117_5_gram35_checked box12117_5_gram36_checked

def box12117_5_gram28 : Tree 12 := .split 1 0x7596 5 11 (-89116408366095) box12117_5_gram29 box12117_5_gram34
private theorem box12117_5_gram28_checked : box12117_5_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box12117_5_gram28_run box12117_5_gram28_left_eq box12117_5_gram28_right_eq box12117_5_gram29_checked box12117_5_gram34_checked

def box12117_5_gram22 : Tree 12 := .split 0 0x0 5 9 (-89116408366095) box12117_5_gram23 box12117_5_gram28
private theorem box12117_5_gram22_checked : box12117_5_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box12117_5_gram22_run box12117_5_gram22_left_eq box12117_5_gram22_right_eq box12117_5_gram23_checked box12117_5_gram28_checked

private def box12117_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram21_right.bind (run row12117Orientation.signs 2 0x65b982b5))).map Grid.toRows)
private def box12117_5_gram37_run0 : Option (Grid 12) := box12117_5_gram37_run0Rows.map Grid.ofRows
private theorem box12117_5_gram37_run0_eq : (box12117_5_gram21_right.bind (run row12117Orientation.signs 2 0x65b982b5)) = box12117_5_gram37_run0 := by decide +kernel

private theorem box12117_5_gram37_run : box12117_5_gram21_right.bind (run row12117Orientation.signs 2 0x65b982b5) = box12117_5_gram37_run0 :=
  box12117_5_gram37_run0_eq

private def box12117_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram37_run0 0 0 5 9 (-89116408366095) false).map Grid.toRows)
private def box12117_5_gram37_left : Option (Grid 12) := box12117_5_gram37_leftRows.map Grid.ofRows
private theorem box12117_5_gram37_left_eq : splitChild? row12117Orientation.signs box12117_5_gram37_run0 0 0 5 9 (-89116408366095) false = box12117_5_gram37_left := by decide +kernel

private def box12117_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram37_run0 0 0 5 9 (-89116408366095) true).map Grid.toRows)
private def box12117_5_gram37_right : Option (Grid 12) := box12117_5_gram37_rightRows.map Grid.ofRows
private theorem box12117_5_gram37_right_eq : splitChild? row12117Orientation.signs box12117_5_gram37_run0 0 0 5 9 (-89116408366095) true = box12117_5_gram37_right := by decide +kernel

private def box12117_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram37_left.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_5_gram38_run0 : Option (Grid 12) := box12117_5_gram38_run0Rows.map Grid.ofRows
private theorem box12117_5_gram38_run0_eq : (box12117_5_gram37_left.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_5_gram38_run0 := by decide +kernel

private theorem box12117_5_gram38_run : box12117_5_gram37_left.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_5_gram38_run0 :=
  box12117_5_gram38_run0_eq

private def box12117_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram38_run0 0 0 5 11 (-42361172280489) false).map Grid.toRows)
private def box12117_5_gram38_left : Option (Grid 12) := box12117_5_gram38_leftRows.map Grid.ofRows
private theorem box12117_5_gram38_left_eq : splitChild? row12117Orientation.signs box12117_5_gram38_run0 0 0 5 11 (-42361172280489) false = box12117_5_gram38_left := by decide +kernel

private def box12117_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram38_run0 0 0 5 11 (-42361172280489) true).map Grid.toRows)
private def box12117_5_gram38_right : Option (Grid 12) := box12117_5_gram38_rightRows.map Grid.ofRows
private theorem box12117_5_gram38_right_eq : splitChild? row12117Orientation.signs box12117_5_gram38_run0 0 0 5 11 (-42361172280489) true = box12117_5_gram38_right := by decide +kernel

private def box12117_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram38_left.bind (run row12117Orientation.signs 24 0x716561a451746152213032105497a197519721979276a7b572b5928591a451a475b965b9a19774b6a796a9b5a7b5b495))).map Grid.toRows)
private def box12117_5_gram39_run0 : Option (Grid 12) := box12117_5_gram39_run0Rows.map Grid.ofRows
private theorem box12117_5_gram39_run0_eq : (box12117_5_gram38_left.bind (run row12117Orientation.signs 24 0x716561a451746152213032105497a197519721979276a7b572b5928591a451a475b965b9a19774b6a796a9b5a7b5b495)) = box12117_5_gram39_run0 := by decide +kernel

private theorem box12117_5_gram39_run : box12117_5_gram38_left.bind (run row12117Orientation.signs 24 0x716561a451746152213032105497a197519721979276a7b572b5928591a451a475b965b9a19774b6a796a9b5a7b5b495) = box12117_5_gram39_run0 :=
  box12117_5_gram39_run0_eq

def box12117_5_gram39 : Tree 12 := .close 24 0x716561a451746152213032105497a197519721979276a7b572b5928591a451a475b965b9a19774b6a796a9b5a7b5b495
private theorem box12117_5_gram39_checked : box12117_5_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box12117_5_gram39_run (by decide +kernel)

private def box12117_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram38_right.bind (run row12117Orientation.signs 23 0x719591a451838173517353b2b382321053b8a1972197b3879276a7b587b5729592859175517375b9a9b582b5b895))).map Grid.toRows)
private def box12117_5_gram40_run0 : Option (Grid 12) := box12117_5_gram40_run0Rows.map Grid.ofRows
private theorem box12117_5_gram40_run0_eq : (box12117_5_gram38_right.bind (run row12117Orientation.signs 23 0x719591a451838173517353b2b382321053b8a1972197b3879276a7b587b5729592859175517375b9a9b582b5b895)) = box12117_5_gram40_run0 := by decide +kernel

private theorem box12117_5_gram40_run : box12117_5_gram38_right.bind (run row12117Orientation.signs 23 0x719591a451838173517353b2b382321053b8a1972197b3879276a7b587b5729592859175517375b9a9b582b5b895) = box12117_5_gram40_run0 :=
  box12117_5_gram40_run0_eq

def box12117_5_gram40 : Tree 12 := .close 23 0x719591a451838173517353b2b382321053b8a1972197b3879276a7b587b5729592859175517375b9a9b582b5b895
private theorem box12117_5_gram40_checked : box12117_5_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box12117_5_gram40_run (by decide +kernel)

def box12117_5_gram38 : Tree 12 := .split 2 0x75b97596 5 11 (-42361172280489) box12117_5_gram39 box12117_5_gram40
private theorem box12117_5_gram38_checked : box12117_5_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box12117_5_gram38_run box12117_5_gram38_left_eq box12117_5_gram38_right_eq box12117_5_gram39_checked box12117_5_gram40_checked

private def box12117_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram37_right.bind (run row12117Orientation.signs 32 0x41b991b7b1977195b1759175b1a4a164518353b281b251b27592b382b1326132927172312130321061972197927672959175b194517353b2213051203210b1972197927672959175517375b975969285))).map Grid.toRows)
private def box12117_5_gram41_run0 : Option (Grid 12) := box12117_5_gram41_run0Rows.map Grid.ofRows
private theorem box12117_5_gram41_run0_eq : (box12117_5_gram37_right.bind (run row12117Orientation.signs 32 0x41b991b7b1977195b1759175b1a4a164518353b281b251b27592b382b1326132927172312130321061972197927672959175b194517353b2213051203210b1972197927672959175517375b975969285)) = box12117_5_gram41_run0 := by decide +kernel

private def box12117_5_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram41_run0.bind (run row12117Orientation.signs 8 0x41b991b7b1977195b1759175b1a4a164))).map Grid.toRows)
private def box12117_5_gram41_run32 : Option (Grid 12) := box12117_5_gram41_run32Rows.map Grid.ofRows
private theorem box12117_5_gram41_run32_eq : (box12117_5_gram41_run0.bind (run row12117Orientation.signs 8 0x41b991b7b1977195b1759175b1a4a164)) = box12117_5_gram41_run32 := by decide +kernel

private theorem box12117_5_gram41_run : box12117_5_gram37_right.bind (run row12117Orientation.signs 40 0x41b991b7b1977195b1759175b1a4a164518353b281b251b27592b382b1326132927172312130321061972197927672959175b194517353b2213051203210b1972197927672959175517375b975969285) = box12117_5_gram41_run32 :=
  run_from_eq row12117Orientation.signs 32 8 0x41b991b7b1977195b1759175b1a4a164518353b281b251b27592b382b1326132927172312130321061972197927672959175b194517353b2213051203210b1972197927672959175517375b975969285 box12117_5_gram41_run0_eq (box12117_5_gram41_run32_eq)

def box12117_5_gram41 : Tree 12 := .close 40 0x41b991b7b1977195b1759175b1a4a164518353b281b251b27592b382b1326132927172312130321061972197927672959175b194517353b2213051203210b1972197927672959175517375b975969285
private theorem box12117_5_gram41_checked : box12117_5_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box12117_5_gram41_run (by decide +kernel)

def box12117_5_gram37 : Tree 12 := .split 2 0x65b982b5 5 9 (-89116408366095) box12117_5_gram38 box12117_5_gram41
private theorem box12117_5_gram37_checked : box12117_5_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box12117_5_gram37_run box12117_5_gram37_left_eq box12117_5_gram37_right_eq box12117_5_gram38_checked box12117_5_gram41_checked

def box12117_5_gram21 : Tree 12 := .split 1 0xb495 5 11 (-65738790323292) box12117_5_gram22 box12117_5_gram37
private theorem box12117_5_gram21_checked : box12117_5_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box12117_5_gram21_run box12117_5_gram21_left_eq box12117_5_gram21_right_eq box12117_5_gram22_checked box12117_5_gram37_checked

private theorem box12117_5_gram42_run : box12117_5_gram20_right.bind (run row12117Orientation.signs 0 0x0) = box12117_5_gram20_right :=
  run_from_zero row12117Orientation.signs 0 box12117_5_gram20_right

private def box12117_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram20_right 0 0 5 11 (-65738790323292) false).map Grid.toRows)
private def box12117_5_gram42_left : Option (Grid 12) := box12117_5_gram42_leftRows.map Grid.ofRows
private theorem box12117_5_gram42_left_eq : splitChild? row12117Orientation.signs box12117_5_gram20_right 0 0 5 11 (-65738790323292) false = box12117_5_gram42_left := by decide +kernel

private def box12117_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram20_right 0 0 5 11 (-65738790323292) true).map Grid.toRows)
private def box12117_5_gram42_right : Option (Grid 12) := box12117_5_gram42_rightRows.map Grid.ofRows
private theorem box12117_5_gram42_right_eq : splitChild? row12117Orientation.signs box12117_5_gram20_right 0 0 5 11 (-65738790323292) true = box12117_5_gram42_right := by decide +kernel

private def box12117_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram42_left.bind (run row12117Orientation.signs 2 0x53b8a8b5))).map Grid.toRows)
private def box12117_5_gram43_run0 : Option (Grid 12) := box12117_5_gram43_run0Rows.map Grid.ofRows
private theorem box12117_5_gram43_run0_eq : (box12117_5_gram42_left.bind (run row12117Orientation.signs 2 0x53b8a8b5)) = box12117_5_gram43_run0 := by decide +kernel

private theorem box12117_5_gram43_run : box12117_5_gram42_left.bind (run row12117Orientation.signs 2 0x53b8a8b5) = box12117_5_gram43_run0 :=
  box12117_5_gram43_run0_eq

private def box12117_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram43_run0 0 0 5 9 (-42361172280489) false).map Grid.toRows)
private def box12117_5_gram43_left : Option (Grid 12) := box12117_5_gram43_leftRows.map Grid.ofRows
private theorem box12117_5_gram43_left_eq : splitChild? row12117Orientation.signs box12117_5_gram43_run0 0 0 5 9 (-42361172280489) false = box12117_5_gram43_left := by decide +kernel

private def box12117_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram43_run0 0 0 5 9 (-42361172280489) true).map Grid.toRows)
private def box12117_5_gram43_right : Option (Grid 12) := box12117_5_gram43_rightRows.map Grid.ofRows
private theorem box12117_5_gram43_right_eq : splitChild? row12117Orientation.signs box12117_5_gram43_run0 0 0 5 9 (-42361172280489) true = box12117_5_gram43_right := by decide +kernel

private def box12117_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram43_left.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_5_gram44_run0 : Option (Grid 12) := box12117_5_gram44_run0Rows.map Grid.ofRows
private theorem box12117_5_gram44_run0_eq : (box12117_5_gram43_left.bind (run row12117Orientation.signs 1 0x7596)) = box12117_5_gram44_run0 := by decide +kernel

private theorem box12117_5_gram44_run : box12117_5_gram43_left.bind (run row12117Orientation.signs 1 0x7596) = box12117_5_gram44_run0 :=
  box12117_5_gram44_run0_eq

private def box12117_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram44_run0 0 0 5 11 (-89116408366095) false).map Grid.toRows)
private def box12117_5_gram44_left : Option (Grid 12) := box12117_5_gram44_leftRows.map Grid.ofRows
private theorem box12117_5_gram44_left_eq : splitChild? row12117Orientation.signs box12117_5_gram44_run0 0 0 5 11 (-89116408366095) false = box12117_5_gram44_left := by decide +kernel

private def box12117_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_5_gram44_run0 0 0 5 11 (-89116408366095) true).map Grid.toRows)
private def box12117_5_gram44_right : Option (Grid 12) := box12117_5_gram44_rightRows.map Grid.ofRows
private theorem box12117_5_gram44_right_eq : splitChild? row12117Orientation.signs box12117_5_gram44_run0 0 0 5 11 (-89116408366095) true = box12117_5_gram44_right := by decide +kernel

private def box12117_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram44_left.bind (run row12117Orientation.signs 32 0x4073743140314310709540659064605450624031431090854065605450626054506260545062403143106054403143104031431040314371749554ba75b965b9b495))).map Grid.toRows)
private def box12117_5_gram45_run0 : Option (Grid 12) := box12117_5_gram45_run0Rows.map Grid.ofRows
private theorem box12117_5_gram45_run0_eq : (box12117_5_gram44_left.bind (run row12117Orientation.signs 32 0x4073743140314310709540659064605450624031431090854065605450626054506260545062403143106054403143104031431040314371749554ba75b965b9b495)) = box12117_5_gram45_run0 := by decide +kernel

private def box12117_5_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram45_run0.bind (run row12117Orientation.signs 1 0x4073))).map Grid.toRows)
private def box12117_5_gram45_run32 : Option (Grid 12) := box12117_5_gram45_run32Rows.map Grid.ofRows
private theorem box12117_5_gram45_run32_eq : (box12117_5_gram45_run0.bind (run row12117Orientation.signs 1 0x4073)) = box12117_5_gram45_run32 := by decide +kernel

private theorem box12117_5_gram45_run : box12117_5_gram44_left.bind (run row12117Orientation.signs 33 0x4073743140314310709540659064605450624031431090854065605450626054506260545062403143106054403143104031431040314371749554ba75b965b9b495) = box12117_5_gram45_run32 :=
  run_from_eq row12117Orientation.signs 32 1 0x4073743140314310709540659064605450624031431090854065605450626054506260545062403143106054403143104031431040314371749554ba75b965b9b495 box12117_5_gram45_run0_eq (box12117_5_gram45_run32_eq)

def box12117_5_gram45 : Tree 12 := .close 33 0x4073743140314310709540659064605450624031431090854065605450626054506260545062403143106054403143104031431040314371749554ba75b965b9b495
private theorem box12117_5_gram45_checked : box12117_5_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram44_left = true :=
  Tree.checkToFrom_close_eq box12117_5_gram45_run (by decide +kernel)

private def box12117_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram44_right.bind (run row12117Orientation.signs 11 0xa19791a4a194a187a976a7b587959175517375b9a8b5))).map Grid.toRows)
private def box12117_5_gram46_run0 : Option (Grid 12) := box12117_5_gram46_run0Rows.map Grid.ofRows
private theorem box12117_5_gram46_run0_eq : (box12117_5_gram44_right.bind (run row12117Orientation.signs 11 0xa19791a4a194a187a976a7b587959175517375b9a8b5)) = box12117_5_gram46_run0 := by decide +kernel

private theorem box12117_5_gram46_run : box12117_5_gram44_right.bind (run row12117Orientation.signs 11 0xa19791a4a194a187a976a7b587959175517375b9a8b5) = box12117_5_gram46_run0 :=
  box12117_5_gram46_run0_eq

def box12117_5_gram46 : Tree 12 := .close 11 0xa19791a4a194a187a976a7b587959175517375b9a8b5
private theorem box12117_5_gram46_checked : box12117_5_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram44_right = true :=
  Tree.checkToFrom_close_eq box12117_5_gram46_run (by decide +kernel)

def box12117_5_gram44 : Tree 12 := .split 1 0x7596 5 11 (-89116408366095) box12117_5_gram45 box12117_5_gram46
private theorem box12117_5_gram44_checked : box12117_5_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram43_left = true :=
  Tree.checkToFrom_split_eq box12117_5_gram44_run box12117_5_gram44_left_eq box12117_5_gram44_right_eq box12117_5_gram45_checked box12117_5_gram46_checked

private def box12117_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram43_right.bind (run row12117Orientation.signs 19 0x8197719591a4a971917551a4a194a18791875187a9758173a7b587959175517375b975987596))).map Grid.toRows)
private def box12117_5_gram47_run0 : Option (Grid 12) := box12117_5_gram47_run0Rows.map Grid.ofRows
private theorem box12117_5_gram47_run0_eq : (box12117_5_gram43_right.bind (run row12117Orientation.signs 19 0x8197719591a4a971917551a4a194a18791875187a9758173a7b587959175517375b975987596)) = box12117_5_gram47_run0 := by decide +kernel

private theorem box12117_5_gram47_run : box12117_5_gram43_right.bind (run row12117Orientation.signs 19 0x8197719591a4a971917551a4a194a18791875187a9758173a7b587959175517375b975987596) = box12117_5_gram47_run0 :=
  box12117_5_gram47_run0_eq

def box12117_5_gram47 : Tree 12 := .close 19 0x8197719591a4a971917551a4a194a18791875187a9758173a7b587959175517375b975987596
private theorem box12117_5_gram47_checked : box12117_5_gram47.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box12117_5_gram47_run (by decide +kernel)

def box12117_5_gram43 : Tree 12 := .split 2 0x53b8a8b5 5 9 (-42361172280489) box12117_5_gram44 box12117_5_gram47
private theorem box12117_5_gram43_checked : box12117_5_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram42_left = true :=
  Tree.checkToFrom_split_eq box12117_5_gram43_run box12117_5_gram43_left_eq box12117_5_gram43_right_eq box12117_5_gram44_checked box12117_5_gram47_checked

private def box12117_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_5_gram42_right.bind (run row12117Orientation.signs 12 0x975272312130321075b921977596729692b5928565b982b5))).map Grid.toRows)
private def box12117_5_gram48_run0 : Option (Grid 12) := box12117_5_gram48_run0Rows.map Grid.ofRows
private theorem box12117_5_gram48_run0_eq : (box12117_5_gram42_right.bind (run row12117Orientation.signs 12 0x975272312130321075b921977596729692b5928565b982b5)) = box12117_5_gram48_run0 := by decide +kernel

private theorem box12117_5_gram48_run : box12117_5_gram42_right.bind (run row12117Orientation.signs 12 0x975272312130321075b921977596729692b5928565b982b5) = box12117_5_gram48_run0 :=
  box12117_5_gram48_run0_eq

def box12117_5_gram48 : Tree 12 := .close 12 0x975272312130321075b921977596729692b5928565b982b5
private theorem box12117_5_gram48_checked : box12117_5_gram48.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box12117_5_gram48_run (by decide +kernel)

def box12117_5_gram42 : Tree 12 := .split 0 0x0 5 11 (-65738790323292) box12117_5_gram43 box12117_5_gram48
private theorem box12117_5_gram42_checked : box12117_5_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box12117_5_gram42_run box12117_5_gram42_left_eq box12117_5_gram42_right_eq box12117_5_gram43_checked box12117_5_gram48_checked

def box12117_5_gram20 : Tree 12 := .split 0 0x0 5 9 (-65738790323292) box12117_5_gram21 box12117_5_gram42
private theorem box12117_5_gram20_checked : box12117_5_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box12117_5_gram20_run box12117_5_gram20_left_eq box12117_5_gram20_right_eq box12117_5_gram21_checked box12117_5_gram42_checked

def box12117_5_gram8 : Tree 12 := .split 0 0x0 5 11 (-112494026408898) box12117_5_gram9 box12117_5_gram20
private theorem box12117_5_gram8_checked : box12117_5_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_5_gram8_run box12117_5_gram8_left_eq box12117_5_gram8_right_eq box12117_5_gram9_checked box12117_5_gram20_checked

def box12117_5_gram0 : Tree 12 := .split 16 0x2130321081732130321087b32130321063b7a7b8b3877496a96487b3b0835120 5 9 (-112494026408898) box12117_5_gram1 box12117_5_gram8
private theorem box12117_5_gram0_checked : box12117_5_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_5_start = true :=
  Tree.checkToFrom_split_eq box12117_5_gram0_run box12117_5_gram0_left_eq box12117_5_gram0_right_eq box12117_5_gram1_checked box12117_5_gram8_checked

def box12117_5 : CoherenceTree 12 := .box box12117_5_gram0

theorem box12117_5_checked : box12117_5.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12117_5_gram0)
    box12117_5_start_eq box12117_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
