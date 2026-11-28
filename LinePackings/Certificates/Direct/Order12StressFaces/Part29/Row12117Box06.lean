module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12117_6_start : Option (Grid 12) := box12117_6_startRows.map Grid.ofRows
private theorem box12117_6_start_eq : (some (angleStart row12117Pattern row12117Cuts (206004498580110, 206373934487043))) = box12117_6_start := by decide +kernel

private def box12117_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_start.bind (run row12117Orientation.signs 16 0x21303210213032108173213087b3321063b7b38774a67496a96487b3b0835120))).map Grid.toRows)
private def box12117_6_gram0_run0 : Option (Grid 12) := box12117_6_gram0_run0Rows.map Grid.ofRows
private theorem box12117_6_gram0_run0_eq : (box12117_6_start.bind (run row12117Orientation.signs 16 0x21303210213032108173213087b3321063b7b38774a67496a96487b3b0835120)) = box12117_6_gram0_run0 := by decide +kernel

private theorem box12117_6_gram0_run : box12117_6_start.bind (run row12117Orientation.signs 16 0x21303210213032108173213087b3321063b7b38774a67496a96487b3b0835120) = box12117_6_gram0_run0 :=
  box12117_6_gram0_run0_eq

private def box12117_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram0_run0 0 0 5 9 (-113219021286511) false).map Grid.toRows)
private def box12117_6_gram0_left : Option (Grid 12) := box12117_6_gram0_leftRows.map Grid.ofRows
private theorem box12117_6_gram0_left_eq : splitChild? row12117Orientation.signs box12117_6_gram0_run0 0 0 5 9 (-113219021286511) false = box12117_6_gram0_left := by decide +kernel

private def box12117_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram0_run0 0 0 5 9 (-113219021286511) true).map Grid.toRows)
private def box12117_6_gram0_right : Option (Grid 12) := box12117_6_gram0_rightRows.map Grid.ofRows
private theorem box12117_6_gram0_right_eq : splitChild? row12117Orientation.signs box12117_6_gram0_run0 0 0 5 9 (-113219021286511) true = box12117_6_gram0_right := by decide +kernel

private def box12117_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram0_left.bind (run row12117Orientation.signs 2 0x74b9b495))).map Grid.toRows)
private def box12117_6_gram1_run0 : Option (Grid 12) := box12117_6_gram1_run0Rows.map Grid.ofRows
private theorem box12117_6_gram1_run0_eq : (box12117_6_gram0_left.bind (run row12117Orientation.signs 2 0x74b9b495)) = box12117_6_gram1_run0 := by decide +kernel

private theorem box12117_6_gram1_run : box12117_6_gram0_left.bind (run row12117Orientation.signs 2 0x74b9b495) = box12117_6_gram1_run0 :=
  box12117_6_gram1_run0_eq

private def box12117_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram1_run0 0 0 5 11 (-81418061347849) false).map Grid.toRows)
private def box12117_6_gram1_left : Option (Grid 12) := box12117_6_gram1_leftRows.map Grid.ofRows
private theorem box12117_6_gram1_left_eq : splitChild? row12117Orientation.signs box12117_6_gram1_run0 0 0 5 11 (-81418061347849) false = box12117_6_gram1_left := by decide +kernel

private def box12117_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram1_run0 0 0 5 11 (-81418061347849) true).map Grid.toRows)
private def box12117_6_gram1_right : Option (Grid 12) := box12117_6_gram1_rightRows.map Grid.ofRows
private theorem box12117_6_gram1_right_eq : splitChild? row12117Orientation.signs box12117_6_gram1_run0 0 0 5 11 (-81418061347849) true = box12117_6_gram1_right := by decide +kernel

private def box12117_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram1_left.bind (run row12117Orientation.signs 8 0x312021977296917474b972b992b5b495))).map Grid.toRows)
private def box12117_6_gram2_run0 : Option (Grid 12) := box12117_6_gram2_run0Rows.map Grid.ofRows
private theorem box12117_6_gram2_run0_eq : (box12117_6_gram1_left.bind (run row12117Orientation.signs 8 0x312021977296917474b972b992b5b495)) = box12117_6_gram2_run0 := by decide +kernel

private theorem box12117_6_gram2_run : box12117_6_gram1_left.bind (run row12117Orientation.signs 8 0x312021977296917474b972b992b5b495) = box12117_6_gram2_run0 :=
  box12117_6_gram2_run0_eq

def box12117_6_gram2 : Tree 12 := .close 8 0x312021977296917474b972b992b5b495
private theorem box12117_6_gram2_checked : box12117_6_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_6_gram2_run (by decide +kernel)

private theorem box12117_6_gram3_run : box12117_6_gram1_right.bind (run row12117Orientation.signs 0 0x0) = box12117_6_gram1_right :=
  run_from_zero row12117Orientation.signs 0 box12117_6_gram1_right

private def box12117_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram1_right 0 0 5 9 (-159796477886777) false).map Grid.toRows)
private def box12117_6_gram3_left : Option (Grid 12) := box12117_6_gram3_leftRows.map Grid.ofRows
private theorem box12117_6_gram3_left_eq : splitChild? row12117Orientation.signs box12117_6_gram1_right 0 0 5 9 (-159796477886777) false = box12117_6_gram3_left := by decide +kernel

private def box12117_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram1_right 0 0 5 9 (-159796477886777) true).map Grid.toRows)
private def box12117_6_gram3_right : Option (Grid 12) := box12117_6_gram3_rightRows.map Grid.ofRows
private theorem box12117_6_gram3_right_eq : splitChild? row12117Orientation.signs box12117_6_gram1_right 0 0 5 9 (-159796477886777) true = box12117_6_gram3_right := by decide +kernel

private def box12117_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram3_left.bind (run row12117Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12117_6_gram4_run0 : Option (Grid 12) := box12117_6_gram4_run0Rows.map Grid.ofRows
private theorem box12117_6_gram4_run0_eq : (box12117_6_gram3_left.bind (run row12117Orientation.signs 1 0xa095)) = box12117_6_gram4_run0 := by decide +kernel

private theorem box12117_6_gram4_run : box12117_6_gram3_left.bind (run row12117Orientation.signs 1 0xa095) = box12117_6_gram4_run0 :=
  box12117_6_gram4_run0_eq

def box12117_6_gram4 : Tree 12 := .close 1 0xa095
private theorem box12117_6_gram4_checked : box12117_6_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box12117_6_gram4_run (by decide +kernel)

private theorem box12117_6_gram5_run : box12117_6_gram3_right.bind (run row12117Orientation.signs 0 0x0) = box12117_6_gram3_right :=
  run_from_zero row12117Orientation.signs 0 box12117_6_gram3_right

private def box12117_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram3_right 0 0 5 11 (-50741084716914) false).map Grid.toRows)
private def box12117_6_gram5_left : Option (Grid 12) := box12117_6_gram5_leftRows.map Grid.ofRows
private theorem box12117_6_gram5_left_eq : splitChild? row12117Orientation.signs box12117_6_gram3_right 0 0 5 11 (-50741084716914) false = box12117_6_gram5_left := by decide +kernel

private def box12117_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram3_right 0 0 5 11 (-50741084716914) true).map Grid.toRows)
private def box12117_6_gram5_right : Option (Grid 12) := box12117_6_gram5_rightRows.map Grid.ofRows
private theorem box12117_6_gram5_right_eq : splitChild? row12117Orientation.signs box12117_6_gram3_right 0 0 5 11 (-50741084716914) true = box12117_6_gram5_right := by decide +kernel

private def box12117_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram5_left.bind (run row12117Orientation.signs 28 0x621021b561a451746031519851b7b197a197b176b1a461a4619451949174a197619791a4a197759454baa7b975b974b964b9a796a9b5b495))).map Grid.toRows)
private def box12117_6_gram6_run0 : Option (Grid 12) := box12117_6_gram6_run0Rows.map Grid.ofRows
private theorem box12117_6_gram6_run0_eq : (box12117_6_gram5_left.bind (run row12117Orientation.signs 28 0x621021b561a451746031519851b7b197a197b176b1a461a4619451949174a197619791a4a197759454baa7b975b974b964b9a796a9b5b495)) = box12117_6_gram6_run0 := by decide +kernel

private theorem box12117_6_gram6_run : box12117_6_gram5_left.bind (run row12117Orientation.signs 28 0x621021b561a451746031519851b7b197a197b176b1a461a4619451949174a197619791a4a197759454baa7b975b974b964b9a796a9b5b495) = box12117_6_gram6_run0 :=
  box12117_6_gram6_run0_eq

def box12117_6_gram6 : Tree 12 := .close 28 0x621021b561a451746031519851b7b197a197b176b1a461a4619451949174a197619791a4a197759454baa7b975b974b964b9a796a9b5b495
private theorem box12117_6_gram6_checked : box12117_6_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box12117_6_gram6_run (by decide +kernel)

private def box12117_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram5_right.bind (run row12117Orientation.signs 29 0xb1a4a15451b22130321021b85198b197a197b1769176b1a461a46194917481b2b1a8a1976197b1a491a4a19791a4a7b9a197a796a9b5a8b582b5))).map Grid.toRows)
private def box12117_6_gram7_run0 : Option (Grid 12) := box12117_6_gram7_run0Rows.map Grid.ofRows
private theorem box12117_6_gram7_run0_eq : (box12117_6_gram5_right.bind (run row12117Orientation.signs 29 0xb1a4a15451b22130321021b85198b197a197b1769176b1a461a46194917481b2b1a8a1976197b1a491a4a19791a4a7b9a197a796a9b5a8b582b5)) = box12117_6_gram7_run0 := by decide +kernel

private theorem box12117_6_gram7_run : box12117_6_gram5_right.bind (run row12117Orientation.signs 29 0xb1a4a15451b22130321021b85198b197a197b1769176b1a461a46194917481b2b1a8a1976197b1a491a4a19791a4a7b9a197a796a9b5a8b582b5) = box12117_6_gram7_run0 :=
  box12117_6_gram7_run0_eq

def box12117_6_gram7 : Tree 12 := .close 29 0xb1a4a15451b22130321021b85198b197a197b1769176b1a461a46194917481b2b1a8a1976197b1a491a4a19791a4a7b9a197a796a9b5a8b582b5
private theorem box12117_6_gram7_checked : box12117_6_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram7_run (by decide +kernel)

def box12117_6_gram5 : Tree 12 := .split 0 0x0 5 11 (-50741084716914) box12117_6_gram6 box12117_6_gram7
private theorem box12117_6_gram5_checked : box12117_6_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box12117_6_gram5_run box12117_6_gram5_left_eq box12117_6_gram5_right_eq box12117_6_gram6_checked box12117_6_gram7_checked

def box12117_6_gram3 : Tree 12 := .split 0 0x0 5 9 (-159796477886777) box12117_6_gram4 box12117_6_gram5
private theorem box12117_6_gram3_checked : box12117_6_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box12117_6_gram3_run box12117_6_gram3_left_eq box12117_6_gram3_right_eq box12117_6_gram4_checked box12117_6_gram5_checked

def box12117_6_gram1 : Tree 12 := .split 2 0x74b9b495 5 11 (-81418061347849) box12117_6_gram2 box12117_6_gram3
private theorem box12117_6_gram1_checked : box12117_6_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_6_gram1_run box12117_6_gram1_left_eq box12117_6_gram1_right_eq box12117_6_gram2_checked box12117_6_gram3_checked

private theorem box12117_6_gram8_run : box12117_6_gram0_right.bind (run row12117Orientation.signs 0 0x0) = box12117_6_gram0_right :=
  run_from_zero row12117Orientation.signs 0 box12117_6_gram0_right

private def box12117_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram0_right 0 0 5 11 (-113219021286511) false).map Grid.toRows)
private def box12117_6_gram8_left : Option (Grid 12) := box12117_6_gram8_leftRows.map Grid.ofRows
private theorem box12117_6_gram8_left_eq : splitChild? row12117Orientation.signs box12117_6_gram0_right 0 0 5 11 (-113219021286511) false = box12117_6_gram8_left := by decide +kernel

private def box12117_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram0_right 0 0 5 11 (-113219021286511) true).map Grid.toRows)
private def box12117_6_gram8_right : Option (Grid 12) := box12117_6_gram8_rightRows.map Grid.ofRows
private theorem box12117_6_gram8_right_eq : splitChild? row12117Orientation.signs box12117_6_gram0_right 0 0 5 11 (-113219021286511) true = box12117_6_gram8_right := by decide +kernel

private def box12117_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram8_left.bind (run row12117Orientation.signs 6 0x54ba53b8b5a8a8b5b8a5b495))).map Grid.toRows)
private def box12117_6_gram9_run0 : Option (Grid 12) := box12117_6_gram9_run0Rows.map Grid.ofRows
private theorem box12117_6_gram9_run0_eq : (box12117_6_gram8_left.bind (run row12117Orientation.signs 6 0x54ba53b8b5a8a8b5b8a5b495)) = box12117_6_gram9_run0 := by decide +kernel

private theorem box12117_6_gram9_run : box12117_6_gram8_left.bind (run row12117Orientation.signs 6 0x54ba53b8b5a8a8b5b8a5b495) = box12117_6_gram9_run0 :=
  box12117_6_gram9_run0_eq

private def box12117_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram9_run0 0 0 5 9 (-65004270546790) false).map Grid.toRows)
private def box12117_6_gram9_left : Option (Grid 12) := box12117_6_gram9_leftRows.map Grid.ofRows
private theorem box12117_6_gram9_left_eq : splitChild? row12117Orientation.signs box12117_6_gram9_run0 0 0 5 9 (-65004270546790) false = box12117_6_gram9_left := by decide +kernel

private def box12117_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram9_run0 0 0 5 9 (-65004270546790) true).map Grid.toRows)
private def box12117_6_gram9_right : Option (Grid 12) := box12117_6_gram9_rightRows.map Grid.ofRows
private theorem box12117_6_gram9_right_eq : splitChild? row12117Orientation.signs box12117_6_gram9_run0 0 0 5 9 (-65004270546790) true = box12117_6_gram9_right := by decide +kernel

private def box12117_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram9_left.bind (run row12117Orientation.signs 15 0x63b787b3b37232b8b37232b882b5b37254bab596729665b972b992b5b495))).map Grid.toRows)
private def box12117_6_gram10_run0 : Option (Grid 12) := box12117_6_gram10_run0Rows.map Grid.ofRows
private theorem box12117_6_gram10_run0_eq : (box12117_6_gram9_left.bind (run row12117Orientation.signs 15 0x63b787b3b37232b8b37232b882b5b37254bab596729665b972b992b5b495)) = box12117_6_gram10_run0 := by decide +kernel

private theorem box12117_6_gram10_run : box12117_6_gram9_left.bind (run row12117Orientation.signs 15 0x63b787b3b37232b8b37232b882b5b37254bab596729665b972b992b5b495) = box12117_6_gram10_run0 :=
  box12117_6_gram10_run0_eq

private def box12117_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram10_run0 0 0 5 11 (-136057034781496) false).map Grid.toRows)
private def box12117_6_gram10_left : Option (Grid 12) := box12117_6_gram10_leftRows.map Grid.ofRows
private theorem box12117_6_gram10_left_eq : splitChild? row12117Orientation.signs box12117_6_gram10_run0 0 0 5 11 (-136057034781496) false = box12117_6_gram10_left := by decide +kernel

private def box12117_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram10_run0 0 0 5 11 (-136057034781496) true).map Grid.toRows)
private def box12117_6_gram10_right : Option (Grid 12) := box12117_6_gram10_rightRows.map Grid.ofRows
private theorem box12117_6_gram10_right_eq : splitChild? row12117Orientation.signs box12117_6_gram10_run0 0 0 5 11 (-136057034781496) true = box12117_6_gram10_right := by decide +kernel

private def box12117_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram10_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_6_gram11_run0 : Option (Grid 12) := box12117_6_gram11_run0Rows.map Grid.ofRows
private theorem box12117_6_gram11_run0_eq : (box12117_6_gram10_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_6_gram11_run0 := by decide +kernel

private theorem box12117_6_gram11_run : box12117_6_gram10_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_6_gram11_run0 :=
  box12117_6_gram11_run0_eq

def box12117_6_gram11 : Tree 12 := .close 1 0xb8a5
private theorem box12117_6_gram11_checked : box12117_6_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box12117_6_gram11_run (by decide +kernel)

private def box12117_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram10_right.bind (run row12117Orientation.signs 32 0x426343626452654263426432427121304310321063b721b7b1a4b3724031213074b964b932b8a197a18743a642b5b4a542a5a964a954b37254ba64b9a7b8a3b8a2b832b8a8b582b5b4a5))).map Grid.toRows)
private def box12117_6_gram12_run0 : Option (Grid 12) := box12117_6_gram12_run0Rows.map Grid.ofRows
private theorem box12117_6_gram12_run0_eq : (box12117_6_gram10_right.bind (run row12117Orientation.signs 32 0x426343626452654263426432427121304310321063b721b7b1a4b3724031213074b964b932b8a197a18743a642b5b4a542a5a964a954b37254ba64b9a7b8a3b8a2b832b8a8b582b5b4a5)) = box12117_6_gram12_run0 := by decide +kernel

private def box12117_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram12_run0.bind (run row12117Orientation.signs 5 0x42634362645265426342))).map Grid.toRows)
private def box12117_6_gram12_run32 : Option (Grid 12) := box12117_6_gram12_run32Rows.map Grid.ofRows
private theorem box12117_6_gram12_run32_eq : (box12117_6_gram12_run0.bind (run row12117Orientation.signs 5 0x42634362645265426342)) = box12117_6_gram12_run32 := by decide +kernel

private theorem box12117_6_gram12_run : box12117_6_gram10_right.bind (run row12117Orientation.signs 37 0x426343626452654263426432427121304310321063b721b7b1a4b3724031213074b964b932b8a197a18743a642b5b4a542a5a964a954b37254ba64b9a7b8a3b8a2b832b8a8b582b5b4a5) = box12117_6_gram12_run32 :=
  run_from_eq row12117Orientation.signs 32 5 0x426343626452654263426432427121304310321063b721b7b1a4b3724031213074b964b932b8a197a18743a642b5b4a542a5a964a954b37254ba64b9a7b8a3b8a2b832b8a8b582b5b4a5 box12117_6_gram12_run0_eq (box12117_6_gram12_run32_eq)

def box12117_6_gram12 : Tree 12 := .close 37 0x426343626452654263426432427121304310321063b721b7b1a4b3724031213074b964b932b8a197a18743a642b5b4a542a5a964a954b37254ba64b9a7b8a3b8a2b832b8a8b582b5b4a5
private theorem box12117_6_gram12_checked : box12117_6_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram12_run (by decide +kernel)

def box12117_6_gram10 : Tree 12 := .split 15 0x63b787b3b37232b8b37232b882b5b37254bab596729665b972b992b5b495 5 11 (-136057034781496) box12117_6_gram11 box12117_6_gram12
private theorem box12117_6_gram10_checked : box12117_6_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box12117_6_gram10_run box12117_6_gram10_left_eq box12117_6_gram10_right_eq box12117_6_gram11_checked box12117_6_gram12_checked

private theorem box12117_6_gram13_run : box12117_6_gram9_right.bind (run row12117Orientation.signs 0 0x0) = box12117_6_gram9_right :=
  run_from_zero row12117Orientation.signs 0 box12117_6_gram9_right

private def box12117_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram9_right 0 0 5 11 (-140658539175092) false).map Grid.toRows)
private def box12117_6_gram13_left : Option (Grid 12) := box12117_6_gram13_leftRows.map Grid.ofRows
private theorem box12117_6_gram13_left_eq : splitChild? row12117Orientation.signs box12117_6_gram9_right 0 0 5 11 (-140658539175092) false = box12117_6_gram13_left := by decide +kernel

private def box12117_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram9_right 0 0 5 11 (-140658539175092) true).map Grid.toRows)
private def box12117_6_gram13_right : Option (Grid 12) := box12117_6_gram13_rightRows.map Grid.ofRows
private theorem box12117_6_gram13_right_eq : splitChild? row12117Orientation.signs box12117_6_gram9_right 0 0 5 11 (-140658539175092) true = box12117_6_gram13_right := by decide +kernel

private def box12117_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram13_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_6_gram14_run0 : Option (Grid 12) := box12117_6_gram14_run0Rows.map Grid.ofRows
private theorem box12117_6_gram14_run0_eq : (box12117_6_gram13_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_6_gram14_run0 := by decide +kernel

private theorem box12117_6_gram14_run : box12117_6_gram13_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_6_gram14_run0 :=
  box12117_6_gram14_run0_eq

def box12117_6_gram14 : Tree 12 := .close 1 0xb8a5
private theorem box12117_6_gram14_checked : box12117_6_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box12117_6_gram14_run (by decide +kernel)

private def box12117_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram13_right.bind (run row12117Orientation.signs 3 0xa9b850b8a8b5))).map Grid.toRows)
private def box12117_6_gram15_run0 : Option (Grid 12) := box12117_6_gram15_run0Rows.map Grid.ofRows
private theorem box12117_6_gram15_run0_eq : (box12117_6_gram13_right.bind (run row12117Orientation.signs 3 0xa9b850b8a8b5)) = box12117_6_gram15_run0 := by decide +kernel

private theorem box12117_6_gram15_run : box12117_6_gram13_right.bind (run row12117Orientation.signs 3 0xa9b850b8a8b5) = box12117_6_gram15_run0 :=
  box12117_6_gram15_run0_eq

private def box12117_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram15_run0 0 0 5 9 (-42534189316384) false).map Grid.toRows)
private def box12117_6_gram15_left : Option (Grid 12) := box12117_6_gram15_leftRows.map Grid.ofRows
private theorem box12117_6_gram15_left_eq : splitChild? row12117Orientation.signs box12117_6_gram15_run0 0 0 5 9 (-42534189316384) false = box12117_6_gram15_left := by decide +kernel

private def box12117_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram15_run0 0 0 5 9 (-42534189316384) true).map Grid.toRows)
private def box12117_6_gram15_right : Option (Grid 12) := box12117_6_gram15_rightRows.map Grid.ofRows
private theorem box12117_6_gram15_right_eq : splitChild? row12117Orientation.signs box12117_6_gram15_run0 0 0 5 9 (-42534189316384) true = box12117_6_gram15_right := by decide +kernel

private def box12117_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram15_left.bind (run row12117Orientation.signs 32 0x40656054506260545062605450626054506240314310605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495))).map Grid.toRows)
private def box12117_6_gram16_run0 : Option (Grid 12) := box12117_6_gram16_run0Rows.map Grid.ofRows
private theorem box12117_6_gram16_run0_eq : (box12117_6_gram15_left.bind (run row12117Orientation.signs 32 0x40656054506260545062605450626054506240314310605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495)) = box12117_6_gram16_run0 := by decide +kernel

private def box12117_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram16_run0.bind (run row12117Orientation.signs 3 0x406560545062))).map Grid.toRows)
private def box12117_6_gram16_run32 : Option (Grid 12) := box12117_6_gram16_run32Rows.map Grid.ofRows
private theorem box12117_6_gram16_run32_eq : (box12117_6_gram16_run0.bind (run row12117Orientation.signs 3 0x406560545062)) = box12117_6_gram16_run32 := by decide +kernel

private theorem box12117_6_gram16_run : box12117_6_gram15_left.bind (run row12117Orientation.signs 35 0x40656054506260545062605450626054506240314310605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495) = box12117_6_gram16_run32 :=
  run_from_eq row12117Orientation.signs 32 3 0x40656054506260545062605450626054506240314310605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495 box12117_6_gram16_run0_eq (box12117_6_gram16_run32_eq)

private def box12117_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram16_run32 0 0 5 11 (-126938780230802) false).map Grid.toRows)
private def box12117_6_gram16_left : Option (Grid 12) := box12117_6_gram16_leftRows.map Grid.ofRows
private theorem box12117_6_gram16_left_eq : splitChild? row12117Orientation.signs box12117_6_gram16_run32 0 0 5 11 (-126938780230802) false = box12117_6_gram16_left := by decide +kernel

private def box12117_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram16_run32 0 0 5 11 (-126938780230802) true).map Grid.toRows)
private def box12117_6_gram16_right : Option (Grid 12) := box12117_6_gram16_rightRows.map Grid.ofRows
private theorem box12117_6_gram16_right_eq : splitChild? row12117Orientation.signs box12117_6_gram16_run32 0 0 5 11 (-126938780230802) true = box12117_6_gram16_right := by decide +kernel

private def box12117_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram16_left.bind (run row12117Orientation.signs 8 0x40959085906450646054506240314310))).map Grid.toRows)
private def box12117_6_gram17_run0 : Option (Grid 12) := box12117_6_gram17_run0Rows.map Grid.ofRows
private theorem box12117_6_gram17_run0_eq : (box12117_6_gram16_left.bind (run row12117Orientation.signs 8 0x40959085906450646054506240314310)) = box12117_6_gram17_run0 := by decide +kernel

private theorem box12117_6_gram17_run : box12117_6_gram16_left.bind (run row12117Orientation.signs 8 0x40959085906450646054506240314310) = box12117_6_gram17_run0 :=
  box12117_6_gram17_run0_eq

def box12117_6_gram17 : Tree 12 := .close 8 0x40959085906450646054506240314310
private theorem box12117_6_gram17_checked : box12117_6_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box12117_6_gram17_run (by decide +kernel)

private def box12117_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram16_right.bind (run row12117Orientation.signs 8 0x40959085906450646054506240314310))).map Grid.toRows)
private def box12117_6_gram18_run0 : Option (Grid 12) := box12117_6_gram18_run0Rows.map Grid.ofRows
private theorem box12117_6_gram18_run0_eq : (box12117_6_gram16_right.bind (run row12117Orientation.signs 8 0x40959085906450646054506240314310)) = box12117_6_gram18_run0 := by decide +kernel

private theorem box12117_6_gram18_run : box12117_6_gram16_right.bind (run row12117Orientation.signs 8 0x40959085906450646054506240314310) = box12117_6_gram18_run0 :=
  box12117_6_gram18_run0_eq

def box12117_6_gram18 : Tree 12 := .close 8 0x40959085906450646054506240314310
private theorem box12117_6_gram18_checked : box12117_6_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram18_run (by decide +kernel)

def box12117_6_gram16 : Tree 12 := .split 35 0x40656054506260545062605450626054506240314310605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495 5 11 (-126938780230802) box12117_6_gram17 box12117_6_gram18
private theorem box12117_6_gram16_checked : box12117_6_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box12117_6_gram16_run box12117_6_gram16_left_eq box12117_6_gram16_right_eq box12117_6_gram17_checked box12117_6_gram18_checked

private def box12117_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram15_right.bind (run row12117Orientation.signs 23 0x90859054904150415031403143105198519791a443714031a18774954371a7b975b974b9a7967596a9b5b495a985))).map Grid.toRows)
private def box12117_6_gram19_run0 : Option (Grid 12) := box12117_6_gram19_run0Rows.map Grid.ofRows
private theorem box12117_6_gram19_run0_eq : (box12117_6_gram15_right.bind (run row12117Orientation.signs 23 0x90859054904150415031403143105198519791a443714031a18774954371a7b975b974b9a7967596a9b5b495a985)) = box12117_6_gram19_run0 := by decide +kernel

private theorem box12117_6_gram19_run : box12117_6_gram15_right.bind (run row12117Orientation.signs 23 0x90859054904150415031403143105198519791a443714031a18774954371a7b975b974b9a7967596a9b5b495a985) = box12117_6_gram19_run0 :=
  box12117_6_gram19_run0_eq

def box12117_6_gram19 : Tree 12 := .close 23 0x90859054904150415031403143105198519791a443714031a18774954371a7b975b974b9a7967596a9b5b495a985
private theorem box12117_6_gram19_checked : box12117_6_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram19_run (by decide +kernel)

def box12117_6_gram15 : Tree 12 := .split 3 0xa9b850b8a8b5 5 9 (-42534189316384) box12117_6_gram16 box12117_6_gram19
private theorem box12117_6_gram15_checked : box12117_6_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box12117_6_gram15_run box12117_6_gram15_left_eq box12117_6_gram15_right_eq box12117_6_gram16_checked box12117_6_gram19_checked

def box12117_6_gram13 : Tree 12 := .split 0 0x0 5 11 (-140658539175092) box12117_6_gram14 box12117_6_gram15
private theorem box12117_6_gram13_checked : box12117_6_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box12117_6_gram13_run box12117_6_gram13_left_eq box12117_6_gram13_right_eq box12117_6_gram14_checked box12117_6_gram15_checked

def box12117_6_gram9 : Tree 12 := .split 6 0x54ba53b8b5a8a8b5b8a5b495 5 9 (-65004270546790) box12117_6_gram10 box12117_6_gram13
private theorem box12117_6_gram9_checked : box12117_6_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box12117_6_gram9_run box12117_6_gram9_left_eq box12117_6_gram9_right_eq box12117_6_gram10_checked box12117_6_gram13_checked

private theorem box12117_6_gram20_run : box12117_6_gram8_right.bind (run row12117Orientation.signs 0 0x0) = box12117_6_gram8_right :=
  run_from_zero row12117Orientation.signs 0 box12117_6_gram8_right

private def box12117_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram8_right 0 0 5 9 (-66641564686245) false).map Grid.toRows)
private def box12117_6_gram20_left : Option (Grid 12) := box12117_6_gram20_leftRows.map Grid.ofRows
private theorem box12117_6_gram20_left_eq : splitChild? row12117Orientation.signs box12117_6_gram8_right 0 0 5 9 (-66641564686245) false = box12117_6_gram20_left := by decide +kernel

private def box12117_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram8_right 0 0 5 9 (-66641564686245) true).map Grid.toRows)
private def box12117_6_gram20_right : Option (Grid 12) := box12117_6_gram20_rightRows.map Grid.ofRows
private theorem box12117_6_gram20_right_eq : splitChild? row12117Orientation.signs box12117_6_gram8_right 0 0 5 9 (-66641564686245) true = box12117_6_gram20_right := by decide +kernel

private def box12117_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram20_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_6_gram21_run0 : Option (Grid 12) := box12117_6_gram21_run0Rows.map Grid.ofRows
private theorem box12117_6_gram21_run0_eq : (box12117_6_gram20_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_6_gram21_run0 := by decide +kernel

private theorem box12117_6_gram21_run : box12117_6_gram20_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_6_gram21_run0 :=
  box12117_6_gram21_run0_eq

private def box12117_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram21_run0 0 0 5 11 (-66641564686245) false).map Grid.toRows)
private def box12117_6_gram21_left : Option (Grid 12) := box12117_6_gram21_leftRows.map Grid.ofRows
private theorem box12117_6_gram21_left_eq : splitChild? row12117Orientation.signs box12117_6_gram21_run0 0 0 5 11 (-66641564686245) false = box12117_6_gram21_left := by decide +kernel

private def box12117_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram21_run0 0 0 5 11 (-66641564686245) true).map Grid.toRows)
private def box12117_6_gram21_right : Option (Grid 12) := box12117_6_gram21_rightRows.map Grid.ofRows
private theorem box12117_6_gram21_right_eq : splitChild? row12117Orientation.signs box12117_6_gram21_run0 0 0 5 11 (-66641564686245) true = box12117_6_gram21_right := by decide +kernel

private theorem box12117_6_gram22_run : box12117_6_gram21_left.bind (run row12117Orientation.signs 0 0x0) = box12117_6_gram21_left :=
  run_from_zero row12117Orientation.signs 0 box12117_6_gram21_left

private def box12117_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram21_left 0 0 5 9 (-89930292986378) false).map Grid.toRows)
private def box12117_6_gram22_left : Option (Grid 12) := box12117_6_gram22_leftRows.map Grid.ofRows
private theorem box12117_6_gram22_left_eq : splitChild? row12117Orientation.signs box12117_6_gram21_left 0 0 5 9 (-89930292986378) false = box12117_6_gram22_left := by decide +kernel

private def box12117_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram21_left 0 0 5 9 (-89930292986378) true).map Grid.toRows)
private def box12117_6_gram22_right : Option (Grid 12) := box12117_6_gram22_rightRows.map Grid.ofRows
private theorem box12117_6_gram22_right_eq : splitChild? row12117Orientation.signs box12117_6_gram21_left 0 0 5 9 (-89930292986378) true = box12117_6_gram22_right := by decide +kernel

private def box12117_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram22_left.bind (run row12117Orientation.signs 2 0x54bab495))).map Grid.toRows)
private def box12117_6_gram23_run0 : Option (Grid 12) := box12117_6_gram23_run0Rows.map Grid.ofRows
private theorem box12117_6_gram23_run0_eq : (box12117_6_gram22_left.bind (run row12117Orientation.signs 2 0x54bab495)) = box12117_6_gram23_run0 := by decide +kernel

private theorem box12117_6_gram23_run : box12117_6_gram22_left.bind (run row12117Orientation.signs 2 0x54bab495) = box12117_6_gram23_run0 :=
  box12117_6_gram23_run0_eq

private def box12117_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram23_run0 0 0 5 11 (-89930292986378) false).map Grid.toRows)
private def box12117_6_gram23_left : Option (Grid 12) := box12117_6_gram23_leftRows.map Grid.ofRows
private theorem box12117_6_gram23_left_eq : splitChild? row12117Orientation.signs box12117_6_gram23_run0 0 0 5 11 (-89930292986378) false = box12117_6_gram23_left := by decide +kernel

private def box12117_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram23_run0 0 0 5 11 (-89930292986378) true).map Grid.toRows)
private def box12117_6_gram23_right : Option (Grid 12) := box12117_6_gram23_rightRows.map Grid.ofRows
private theorem box12117_6_gram23_right_eq : splitChild? row12117Orientation.signs box12117_6_gram23_run0 0 0 5 11 (-89930292986378) true = box12117_6_gram23_right := by decide +kernel

private def box12117_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram23_left.bind (run row12117Orientation.signs 22 0x312021b7b194917491722130321021b7b1a491a4a19772967285a964a7b975b974b964b9a796a9b592b5b495))).map Grid.toRows)
private def box12117_6_gram24_run0 : Option (Grid 12) := box12117_6_gram24_run0Rows.map Grid.ofRows
private theorem box12117_6_gram24_run0_eq : (box12117_6_gram23_left.bind (run row12117Orientation.signs 22 0x312021b7b194917491722130321021b7b1a491a4a19772967285a964a7b975b974b964b9a796a9b592b5b495)) = box12117_6_gram24_run0 := by decide +kernel

private theorem box12117_6_gram24_run : box12117_6_gram23_left.bind (run row12117Orientation.signs 22 0x312021b7b194917491722130321021b7b1a491a4a19772967285a964a7b975b974b964b9a796a9b592b5b495) = box12117_6_gram24_run0 :=
  box12117_6_gram24_run0_eq

def box12117_6_gram24 : Tree 12 := .close 22 0x312021b7b194917491722130321021b7b1a491a4a19772967285a964a7b975b974b964b9a796a9b592b5b495
private theorem box12117_6_gram24_checked : box12117_6_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box12117_6_gram24_run (by decide +kernel)

private theorem box12117_6_gram25_run : box12117_6_gram23_right.bind (run row12117Orientation.signs 0 0x0) = box12117_6_gram23_right :=
  run_from_zero row12117Orientation.signs 0 box12117_6_gram23_right

private def box12117_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram23_right 0 0 5 9 (-101574657136445) false).map Grid.toRows)
private def box12117_6_gram25_left : Option (Grid 12) := box12117_6_gram25_leftRows.map Grid.ofRows
private theorem box12117_6_gram25_left_eq : splitChild? row12117Orientation.signs box12117_6_gram23_right 0 0 5 9 (-101574657136445) false = box12117_6_gram25_left := by decide +kernel

private def box12117_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram23_right 0 0 5 9 (-101574657136445) true).map Grid.toRows)
private def box12117_6_gram25_right : Option (Grid 12) := box12117_6_gram25_rightRows.map Grid.ofRows
private theorem box12117_6_gram25_right_eq : splitChild? row12117Orientation.signs box12117_6_gram23_right 0 0 5 9 (-101574657136445) true = box12117_6_gram25_right := by decide +kernel

private def box12117_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram25_left.bind (run row12117Orientation.signs 25 0x621021b7729672b5b1a461a492b16031b197a197b176b1a461a461949174a197619791a4a197a7b975b974b9a796a9b5b495))).map Grid.toRows)
private def box12117_6_gram26_run0 : Option (Grid 12) := box12117_6_gram26_run0Rows.map Grid.ofRows
private theorem box12117_6_gram26_run0_eq : (box12117_6_gram25_left.bind (run row12117Orientation.signs 25 0x621021b7729672b5b1a461a492b16031b197a197b176b1a461a461949174a197619791a4a197a7b975b974b9a796a9b5b495)) = box12117_6_gram26_run0 := by decide +kernel

private theorem box12117_6_gram26_run : box12117_6_gram25_left.bind (run row12117Orientation.signs 25 0x621021b7729672b5b1a461a492b16031b197a197b176b1a461a461949174a197619791a4a197a7b975b974b9a796a9b5b495) = box12117_6_gram26_run0 :=
  box12117_6_gram26_run0_eq

def box12117_6_gram26 : Tree 12 := .close 25 0x621021b7729672b5b1a461a492b16031b197a197b176b1a461a461949174a197619791a4a197a7b975b974b9a796a9b5b495
private theorem box12117_6_gram26_checked : box12117_6_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box12117_6_gram26_run (by decide +kernel)

private def box12117_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram25_right.bind (run row12117Orientation.signs 27 0x603163212130321021b8b17681b5b1a461a461949174517461525198a197519791a451a4a197a7b5749575b965b97596a9b582b5b895))).map Grid.toRows)
private def box12117_6_gram27_run0 : Option (Grid 12) := box12117_6_gram27_run0Rows.map Grid.ofRows
private theorem box12117_6_gram27_run0_eq : (box12117_6_gram25_right.bind (run row12117Orientation.signs 27 0x603163212130321021b8b17681b5b1a461a461949174517461525198a197519791a451a4a197a7b5749575b965b97596a9b582b5b895)) = box12117_6_gram27_run0 := by decide +kernel

private theorem box12117_6_gram27_run : box12117_6_gram25_right.bind (run row12117Orientation.signs 27 0x603163212130321021b8b17681b5b1a461a461949174517461525198a197519791a451a4a197a7b5749575b965b97596a9b582b5b895) = box12117_6_gram27_run0 :=
  box12117_6_gram27_run0_eq

def box12117_6_gram27 : Tree 12 := .close 27 0x603163212130321021b8b17681b5b1a461a461949174517461525198a197519791a451a4a197a7b5749575b965b97596a9b582b5b895
private theorem box12117_6_gram27_checked : box12117_6_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram27_run (by decide +kernel)

def box12117_6_gram25 : Tree 12 := .split 0 0x0 5 9 (-101574657136445) box12117_6_gram26 box12117_6_gram27
private theorem box12117_6_gram25_checked : box12117_6_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box12117_6_gram25_run box12117_6_gram25_left_eq box12117_6_gram25_right_eq box12117_6_gram26_checked box12117_6_gram27_checked

def box12117_6_gram23 : Tree 12 := .split 2 0x54bab495 5 11 (-89930292986378) box12117_6_gram24 box12117_6_gram25
private theorem box12117_6_gram23_checked : box12117_6_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box12117_6_gram23_run box12117_6_gram23_left_eq box12117_6_gram23_right_eq box12117_6_gram24_checked box12117_6_gram25_checked

private def box12117_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram22_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_6_gram28_run0 : Option (Grid 12) := box12117_6_gram28_run0Rows.map Grid.ofRows
private theorem box12117_6_gram28_run0_eq : (box12117_6_gram22_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_6_gram28_run0 := by decide +kernel

private theorem box12117_6_gram28_run : box12117_6_gram22_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_6_gram28_run0 :=
  box12117_6_gram28_run0_eq

private def box12117_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram28_run0 0 0 5 11 (-89930292986378) false).map Grid.toRows)
private def box12117_6_gram28_left : Option (Grid 12) := box12117_6_gram28_leftRows.map Grid.ofRows
private theorem box12117_6_gram28_left_eq : splitChild? row12117Orientation.signs box12117_6_gram28_run0 0 0 5 11 (-89930292986378) false = box12117_6_gram28_left := by decide +kernel

private def box12117_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram28_run0 0 0 5 11 (-89930292986378) true).map Grid.toRows)
private def box12117_6_gram28_right : Option (Grid 12) := box12117_6_gram28_rightRows.map Grid.ofRows
private theorem box12117_6_gram28_right_eq : splitChild? row12117Orientation.signs box12117_6_gram28_run0 0 0 5 11 (-89930292986378) true = box12117_6_gram28_right := by decide +kernel

private def box12117_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram28_left.bind (run row12117Orientation.signs 3 0x54ba82b5b495))).map Grid.toRows)
private def box12117_6_gram29_run0 : Option (Grid 12) := box12117_6_gram29_run0Rows.map Grid.ofRows
private theorem box12117_6_gram29_run0_eq : (box12117_6_gram28_left.bind (run row12117Orientation.signs 3 0x54ba82b5b495)) = box12117_6_gram29_run0 := by decide +kernel

private theorem box12117_6_gram29_run : box12117_6_gram28_left.bind (run row12117Orientation.signs 3 0x54ba82b5b495) = box12117_6_gram29_run0 :=
  box12117_6_gram29_run0_eq

private def box12117_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram29_run0 0 0 5 9 (-78285928836312) false).map Grid.toRows)
private def box12117_6_gram29_left : Option (Grid 12) := box12117_6_gram29_leftRows.map Grid.ofRows
private theorem box12117_6_gram29_left_eq : splitChild? row12117Orientation.signs box12117_6_gram29_run0 0 0 5 9 (-78285928836312) false = box12117_6_gram29_left := by decide +kernel

private def box12117_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram29_run0 0 0 5 9 (-78285928836312) true).map Grid.toRows)
private def box12117_6_gram29_right : Option (Grid 12) := box12117_6_gram29_rightRows.map Grid.ofRows
private theorem box12117_6_gram29_right_eq : splitChild? row12117Orientation.signs box12117_6_gram29_run0 0 0 5 9 (-78285928836312) true = box12117_6_gram29_right := by decide +kernel

private def box12117_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram29_left.bind (run row12117Orientation.signs 5 0x728575b9759692b58295))).map Grid.toRows)
private def box12117_6_gram30_run0 : Option (Grid 12) := box12117_6_gram30_run0Rows.map Grid.ofRows
private theorem box12117_6_gram30_run0_eq : (box12117_6_gram29_left.bind (run row12117Orientation.signs 5 0x728575b9759692b58295)) = box12117_6_gram30_run0 := by decide +kernel

private theorem box12117_6_gram30_run : box12117_6_gram29_left.bind (run row12117Orientation.signs 5 0x728575b9759692b58295) = box12117_6_gram30_run0 :=
  box12117_6_gram30_run0_eq

private def box12117_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram30_run0 0 0 5 11 (-101574657136445) false).map Grid.toRows)
private def box12117_6_gram30_left : Option (Grid 12) := box12117_6_gram30_leftRows.map Grid.ofRows
private theorem box12117_6_gram30_left_eq : splitChild? row12117Orientation.signs box12117_6_gram30_run0 0 0 5 11 (-101574657136445) false = box12117_6_gram30_left := by decide +kernel

private def box12117_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram30_run0 0 0 5 11 (-101574657136445) true).map Grid.toRows)
private def box12117_6_gram30_right : Option (Grid 12) := box12117_6_gram30_rightRows.map Grid.ofRows
private theorem box12117_6_gram30_right_eq : splitChild? row12117Orientation.signs box12117_6_gram30_run0 0 0 5 11 (-101574657136445) true = box12117_6_gram30_right := by decide +kernel

private def box12117_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram30_left.bind (run row12117Orientation.signs 30 0x746264526542743272b14271724121303210b1a821b7a19742a6a7b5a2b5b1a491a475b974b9a2b8a197a7967296a9b5a8b5a7b592b542b5b8a5b495))).map Grid.toRows)
private def box12117_6_gram31_run0 : Option (Grid 12) := box12117_6_gram31_run0Rows.map Grid.ofRows
private theorem box12117_6_gram31_run0_eq : (box12117_6_gram30_left.bind (run row12117Orientation.signs 30 0x746264526542743272b14271724121303210b1a821b7a19742a6a7b5a2b5b1a491a475b974b9a2b8a197a7967296a9b5a8b5a7b592b542b5b8a5b495)) = box12117_6_gram31_run0 := by decide +kernel

private theorem box12117_6_gram31_run : box12117_6_gram30_left.bind (run row12117Orientation.signs 30 0x746264526542743272b14271724121303210b1a821b7a19742a6a7b5a2b5b1a491a475b974b9a2b8a197a7967296a9b5a8b5a7b592b542b5b8a5b495) = box12117_6_gram31_run0 :=
  box12117_6_gram31_run0_eq

def box12117_6_gram31 : Tree 12 := .close 30 0x746264526542743272b14271724121303210b1a821b7a19742a6a7b5a2b5b1a491a475b974b9a2b8a197a7967296a9b5a8b5a7b592b542b5b8a5b495
private theorem box12117_6_gram31_checked : box12117_6_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box12117_6_gram31_run (by decide +kernel)

private def box12117_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram30_right.bind (run row12117Orientation.signs 11 0x97212130321021977296926591a465b9a197a796a9b5))).map Grid.toRows)
private def box12117_6_gram32_run0 : Option (Grid 12) := box12117_6_gram32_run0Rows.map Grid.ofRows
private theorem box12117_6_gram32_run0_eq : (box12117_6_gram30_right.bind (run row12117Orientation.signs 11 0x97212130321021977296926591a465b9a197a796a9b5)) = box12117_6_gram32_run0 := by decide +kernel

private theorem box12117_6_gram32_run : box12117_6_gram30_right.bind (run row12117Orientation.signs 11 0x97212130321021977296926591a465b9a197a796a9b5) = box12117_6_gram32_run0 :=
  box12117_6_gram32_run0_eq

def box12117_6_gram32 : Tree 12 := .close 11 0x97212130321021977296926591a465b9a197a796a9b5
private theorem box12117_6_gram32_checked : box12117_6_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram32_run (by decide +kernel)

def box12117_6_gram30 : Tree 12 := .split 5 0x728575b9759692b58295 5 11 (-101574657136445) box12117_6_gram31 box12117_6_gram32
private theorem box12117_6_gram30_checked : box12117_6_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box12117_6_gram30_run box12117_6_gram30_left_eq box12117_6_gram30_right_eq box12117_6_gram31_checked box12117_6_gram32_checked

private def box12117_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram29_right.bind (run row12117Orientation.signs 32 0x71b6b1a461a46194615251b8a1975197b495b1a491a4a96454ba64b9a197b49591a4a96454ba64b9a7b8a187a7b58795b49554ba75b965b9a7b8a9b5a8b5b895b495))).map Grid.toRows)
private def box12117_6_gram33_run0 : Option (Grid 12) := box12117_6_gram33_run0Rows.map Grid.ofRows
private theorem box12117_6_gram33_run0_eq : (box12117_6_gram29_right.bind (run row12117Orientation.signs 32 0x71b6b1a461a46194615251b8a1975197b495b1a491a4a96454ba64b9a197b49591a4a96454ba64b9a7b8a187a7b58795b49554ba75b965b9a7b8a9b5a8b5b895b495)) = box12117_6_gram33_run0 := by decide +kernel

private def box12117_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram33_run0.bind (run row12117Orientation.signs 1 0x71b6))).map Grid.toRows)
private def box12117_6_gram33_run32 : Option (Grid 12) := box12117_6_gram33_run32Rows.map Grid.ofRows
private theorem box12117_6_gram33_run32_eq : (box12117_6_gram33_run0.bind (run row12117Orientation.signs 1 0x71b6)) = box12117_6_gram33_run32 := by decide +kernel

private theorem box12117_6_gram33_run : box12117_6_gram29_right.bind (run row12117Orientation.signs 33 0x71b6b1a461a46194615251b8a1975197b495b1a491a4a96454ba64b9a197b49591a4a96454ba64b9a7b8a187a7b58795b49554ba75b965b9a7b8a9b5a8b5b895b495) = box12117_6_gram33_run32 :=
  run_from_eq row12117Orientation.signs 32 1 0x71b6b1a461a46194615251b8a1975197b495b1a491a4a96454ba64b9a197b49591a4a96454ba64b9a7b8a187a7b58795b49554ba75b965b9a7b8a9b5a8b5b895b495 box12117_6_gram33_run0_eq (box12117_6_gram33_run32_eq)

def box12117_6_gram33 : Tree 12 := .close 33 0x71b6b1a461a46194615251b8a1975197b495b1a491a4a96454ba64b9a197b49591a4a96454ba64b9a7b8a187a7b58795b49554ba75b965b9a7b8a9b5a8b5b895b495
private theorem box12117_6_gram33_checked : box12117_6_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram33_run (by decide +kernel)

def box12117_6_gram29 : Tree 12 := .split 3 0x54ba82b5b495 5 9 (-78285928836312) box12117_6_gram30 box12117_6_gram33
private theorem box12117_6_gram29_checked : box12117_6_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box12117_6_gram29_run box12117_6_gram29_left_eq box12117_6_gram29_right_eq box12117_6_gram30_checked box12117_6_gram33_checked

private def box12117_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram28_right.bind (run row12117Orientation.signs 2 0xa7b575b9))).map Grid.toRows)
private def box12117_6_gram34_run0 : Option (Grid 12) := box12117_6_gram34_run0Rows.map Grid.ofRows
private theorem box12117_6_gram34_run0_eq : (box12117_6_gram28_right.bind (run row12117Orientation.signs 2 0xa7b575b9)) = box12117_6_gram34_run0 := by decide +kernel

private theorem box12117_6_gram34_run : box12117_6_gram28_right.bind (run row12117Orientation.signs 2 0xa7b575b9) = box12117_6_gram34_run0 :=
  box12117_6_gram34_run0_eq

private def box12117_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram34_run0 0 0 5 9 (-78285928836312) false).map Grid.toRows)
private def box12117_6_gram34_left : Option (Grid 12) := box12117_6_gram34_leftRows.map Grid.ofRows
private theorem box12117_6_gram34_left_eq : splitChild? row12117Orientation.signs box12117_6_gram34_run0 0 0 5 9 (-78285928836312) false = box12117_6_gram34_left := by decide +kernel

private def box12117_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram34_run0 0 0 5 9 (-78285928836312) true).map Grid.toRows)
private def box12117_6_gram34_right : Option (Grid 12) := box12117_6_gram34_rightRows.map Grid.ofRows
private theorem box12117_6_gram34_right_eq : splitChild? row12117Orientation.signs box12117_6_gram34_run0 0 0 5 9 (-78285928836312) true = box12117_6_gram34_right := by decide +kernel

private def box12117_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram34_left.bind (run row12117Orientation.signs 26 0xa1646153615251425371425142b9a197519742a6926591a4517354ba75b965b953b8a2b8a197a187a9b5a8b582b5b8958795b495))).map Grid.toRows)
private def box12117_6_gram35_run0 : Option (Grid 12) := box12117_6_gram35_run0Rows.map Grid.ofRows
private theorem box12117_6_gram35_run0_eq : (box12117_6_gram34_left.bind (run row12117Orientation.signs 26 0xa1646153615251425371425142b9a197519742a6926591a4517354ba75b965b953b8a2b8a197a187a9b5a8b582b5b8958795b495)) = box12117_6_gram35_run0 := by decide +kernel

private theorem box12117_6_gram35_run : box12117_6_gram34_left.bind (run row12117Orientation.signs 26 0xa1646153615251425371425142b9a197519742a6926591a4517354ba75b965b953b8a2b8a197a187a9b5a8b582b5b8958795b495) = box12117_6_gram35_run0 :=
  box12117_6_gram35_run0_eq

def box12117_6_gram35 : Tree 12 := .close 26 0xa1646153615251425371425142b9a197519742a6926591a4517354ba75b965b953b8a2b8a197a187a9b5a8b582b5b8958795b495
private theorem box12117_6_gram35_checked : box12117_6_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box12117_6_gram35_run (by decide +kernel)

private def box12117_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram34_right.bind (run row12117Orientation.signs 14 0xa19791a4a194a197a187a976a7b587959175517375b953b8a9b5a8b5))).map Grid.toRows)
private def box12117_6_gram36_run0 : Option (Grid 12) := box12117_6_gram36_run0Rows.map Grid.ofRows
private theorem box12117_6_gram36_run0_eq : (box12117_6_gram34_right.bind (run row12117Orientation.signs 14 0xa19791a4a194a197a187a976a7b587959175517375b953b8a9b5a8b5)) = box12117_6_gram36_run0 := by decide +kernel

private theorem box12117_6_gram36_run : box12117_6_gram34_right.bind (run row12117Orientation.signs 14 0xa19791a4a194a197a187a976a7b587959175517375b953b8a9b5a8b5) = box12117_6_gram36_run0 :=
  box12117_6_gram36_run0_eq

def box12117_6_gram36 : Tree 12 := .close 14 0xa19791a4a194a197a187a976a7b587959175517375b953b8a9b5a8b5
private theorem box12117_6_gram36_checked : box12117_6_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram36_run (by decide +kernel)

def box12117_6_gram34 : Tree 12 := .split 2 0xa7b575b9 5 9 (-78285928836312) box12117_6_gram35 box12117_6_gram36
private theorem box12117_6_gram34_checked : box12117_6_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box12117_6_gram34_run box12117_6_gram34_left_eq box12117_6_gram34_right_eq box12117_6_gram35_checked box12117_6_gram36_checked

def box12117_6_gram28 : Tree 12 := .split 1 0x7596 5 11 (-89930292986378) box12117_6_gram29 box12117_6_gram34
private theorem box12117_6_gram28_checked : box12117_6_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box12117_6_gram28_run box12117_6_gram28_left_eq box12117_6_gram28_right_eq box12117_6_gram29_checked box12117_6_gram34_checked

def box12117_6_gram22 : Tree 12 := .split 0 0x0 5 9 (-89930292986378) box12117_6_gram23 box12117_6_gram28
private theorem box12117_6_gram22_checked : box12117_6_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box12117_6_gram22_run box12117_6_gram22_left_eq box12117_6_gram22_right_eq box12117_6_gram23_checked box12117_6_gram28_checked

private def box12117_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram21_right.bind (run row12117Orientation.signs 2 0x759665b9))).map Grid.toRows)
private def box12117_6_gram37_run0 : Option (Grid 12) := box12117_6_gram37_run0Rows.map Grid.ofRows
private theorem box12117_6_gram37_run0_eq : (box12117_6_gram21_right.bind (run row12117Orientation.signs 2 0x759665b9)) = box12117_6_gram37_run0 := by decide +kernel

private theorem box12117_6_gram37_run : box12117_6_gram21_right.bind (run row12117Orientation.signs 2 0x759665b9) = box12117_6_gram37_run0 :=
  box12117_6_gram37_run0_eq

private def box12117_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram37_run0 0 0 5 11 (-43352836386112) false).map Grid.toRows)
private def box12117_6_gram37_left : Option (Grid 12) := box12117_6_gram37_leftRows.map Grid.ofRows
private theorem box12117_6_gram37_left_eq : splitChild? row12117Orientation.signs box12117_6_gram37_run0 0 0 5 11 (-43352836386112) false = box12117_6_gram37_left := by decide +kernel

private def box12117_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram37_run0 0 0 5 11 (-43352836386112) true).map Grid.toRows)
private def box12117_6_gram37_right : Option (Grid 12) := box12117_6_gram37_rightRows.map Grid.ofRows
private theorem box12117_6_gram37_right_eq : splitChild? row12117Orientation.signs box12117_6_gram37_run0 0 0 5 11 (-43352836386112) true = box12117_6_gram37_right := by decide +kernel

private def box12117_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram37_left.bind (run row12117Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12117_6_gram38_run0 : Option (Grid 12) := box12117_6_gram38_run0Rows.map Grid.ofRows
private theorem box12117_6_gram38_run0_eq : (box12117_6_gram37_left.bind (run row12117Orientation.signs 1 0x82b5)) = box12117_6_gram38_run0 := by decide +kernel

private theorem box12117_6_gram38_run : box12117_6_gram37_left.bind (run row12117Orientation.signs 1 0x82b5) = box12117_6_gram38_run0 :=
  box12117_6_gram38_run0_eq

private def box12117_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram38_run0 0 0 5 9 (-89930292986378) false).map Grid.toRows)
private def box12117_6_gram38_left : Option (Grid 12) := box12117_6_gram38_leftRows.map Grid.ofRows
private theorem box12117_6_gram38_left_eq : splitChild? row12117Orientation.signs box12117_6_gram38_run0 0 0 5 9 (-89930292986378) false = box12117_6_gram38_left := by decide +kernel

private def box12117_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram38_run0 0 0 5 9 (-89930292986378) true).map Grid.toRows)
private def box12117_6_gram38_right : Option (Grid 12) := box12117_6_gram38_rightRows.map Grid.ofRows
private theorem box12117_6_gram38_right_eq : splitChild? row12117Orientation.signs box12117_6_gram38_run0 0 0 5 9 (-89930292986378) true = box12117_6_gram38_right := by decide +kernel

private def box12117_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram38_left.bind (run row12117Orientation.signs 22 0x716561a4517461525198a1975197219792b591a451a45497a1979276a7b572b5928575b965b974b9a9b5b495))).map Grid.toRows)
private def box12117_6_gram39_run0 : Option (Grid 12) := box12117_6_gram39_run0Rows.map Grid.ofRows
private theorem box12117_6_gram39_run0_eq : (box12117_6_gram38_left.bind (run row12117Orientation.signs 22 0x716561a4517461525198a1975197219792b591a451a45497a1979276a7b572b5928575b965b974b9a9b5b495)) = box12117_6_gram39_run0 := by decide +kernel

private theorem box12117_6_gram39_run : box12117_6_gram38_left.bind (run row12117Orientation.signs 22 0x716561a4517461525198a1975197219792b591a451a45497a1979276a7b572b5928575b965b974b9a9b5b495) = box12117_6_gram39_run0 :=
  box12117_6_gram39_run0_eq

def box12117_6_gram39 : Tree 12 := .close 22 0x716561a4517461525198a1975197219792b591a451a45497a1979276a7b572b5928575b965b974b9a9b5b495
private theorem box12117_6_gram39_checked : box12117_6_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box12117_6_gram39_run (by decide +kernel)

private def box12117_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram38_right.bind (run row12117Orientation.signs 26 0x75a175415197a164517353b26132512032105497619721979276a7b572959175517353b221305120321075b92197729692b59285))).map Grid.toRows)
private def box12117_6_gram40_run0 : Option (Grid 12) := box12117_6_gram40_run0Rows.map Grid.ofRows
private theorem box12117_6_gram40_run0_eq : (box12117_6_gram38_right.bind (run row12117Orientation.signs 26 0x75a175415197a164517353b26132512032105497619721979276a7b572959175517353b221305120321075b92197729692b59285)) = box12117_6_gram40_run0 := by decide +kernel

private theorem box12117_6_gram40_run : box12117_6_gram38_right.bind (run row12117Orientation.signs 26 0x75a175415197a164517353b26132512032105497619721979276a7b572959175517353b221305120321075b92197729692b59285) = box12117_6_gram40_run0 :=
  box12117_6_gram40_run0_eq

def box12117_6_gram40 : Tree 12 := .close 26 0x75a175415197a164517353b26132512032105497619721979276a7b572959175517353b221305120321075b92197729692b59285
private theorem box12117_6_gram40_checked : box12117_6_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram40_run (by decide +kernel)

def box12117_6_gram38 : Tree 12 := .split 1 0x82b5 5 9 (-89930292986378) box12117_6_gram39 box12117_6_gram40
private theorem box12117_6_gram38_checked : box12117_6_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box12117_6_gram38_run box12117_6_gram38_left_eq box12117_6_gram38_right_eq box12117_6_gram39_checked box12117_6_gram40_checked

private def box12117_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram37_right.bind (run row12117Orientation.signs 32 0xb073b082b362b251b051705163b75197b175b1a4a164518353b281b251b2b3825062b1326132603221303210b19761979175b194a194517353b291722130512032102197729692b5928575b965b982b5))).map Grid.toRows)
private def box12117_6_gram41_run0 : Option (Grid 12) := box12117_6_gram41_run0Rows.map Grid.ofRows
private theorem box12117_6_gram41_run0_eq : (box12117_6_gram37_right.bind (run row12117Orientation.signs 32 0xb073b082b362b251b051705163b75197b175b1a4a164518353b281b251b2b3825062b1326132603221303210b19761979175b194a194517353b291722130512032102197729692b5928575b965b982b5)) = box12117_6_gram41_run0 := by decide +kernel

private def box12117_6_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram41_run0.bind (run row12117Orientation.signs 8 0xb073b082b362b251b051705163b75197))).map Grid.toRows)
private def box12117_6_gram41_run32 : Option (Grid 12) := box12117_6_gram41_run32Rows.map Grid.ofRows
private theorem box12117_6_gram41_run32_eq : (box12117_6_gram41_run0.bind (run row12117Orientation.signs 8 0xb073b082b362b251b051705163b75197)) = box12117_6_gram41_run32 := by decide +kernel

private theorem box12117_6_gram41_run : box12117_6_gram37_right.bind (run row12117Orientation.signs 40 0xb073b082b362b251b051705163b75197b175b1a4a164518353b281b251b2b3825062b1326132603221303210b19761979175b194a194517353b291722130512032102197729692b5928575b965b982b5) = box12117_6_gram41_run32 :=
  run_from_eq row12117Orientation.signs 32 8 0xb073b082b362b251b051705163b75197b175b1a4a164518353b281b251b2b3825062b1326132603221303210b19761979175b194a194517353b291722130512032102197729692b5928575b965b982b5 box12117_6_gram41_run0_eq (box12117_6_gram41_run32_eq)

def box12117_6_gram41 : Tree 12 := .close 40 0xb073b082b362b251b051705163b75197b175b1a4a164518353b281b251b2b3825062b1326132603221303210b19761979175b194a194517353b291722130512032102197729692b5928575b965b982b5
private theorem box12117_6_gram41_checked : box12117_6_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram41_run (by decide +kernel)

def box12117_6_gram37 : Tree 12 := .split 2 0x759665b9 5 11 (-43352836386112) box12117_6_gram38 box12117_6_gram41
private theorem box12117_6_gram37_checked : box12117_6_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box12117_6_gram37_run box12117_6_gram37_left_eq box12117_6_gram37_right_eq box12117_6_gram38_checked box12117_6_gram41_checked

def box12117_6_gram21 : Tree 12 := .split 1 0xb495 5 11 (-66641564686245) box12117_6_gram22 box12117_6_gram37
private theorem box12117_6_gram21_checked : box12117_6_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box12117_6_gram21_run box12117_6_gram21_left_eq box12117_6_gram21_right_eq box12117_6_gram22_checked box12117_6_gram37_checked

private def box12117_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram20_right.bind (run row12117Orientation.signs 1 0x7598))).map Grid.toRows)
private def box12117_6_gram42_run0 : Option (Grid 12) := box12117_6_gram42_run0Rows.map Grid.ofRows
private theorem box12117_6_gram42_run0_eq : (box12117_6_gram20_right.bind (run row12117Orientation.signs 1 0x7598)) = box12117_6_gram42_run0 := by decide +kernel

private theorem box12117_6_gram42_run : box12117_6_gram20_right.bind (run row12117Orientation.signs 1 0x7598) = box12117_6_gram42_run0 :=
  box12117_6_gram42_run0_eq

private def box12117_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram42_run0 0 0 5 11 (-66641564686245) false).map Grid.toRows)
private def box12117_6_gram42_left : Option (Grid 12) := box12117_6_gram42_leftRows.map Grid.ofRows
private theorem box12117_6_gram42_left_eq : splitChild? row12117Orientation.signs box12117_6_gram42_run0 0 0 5 11 (-66641564686245) false = box12117_6_gram42_left := by decide +kernel

private def box12117_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram42_run0 0 0 5 11 (-66641564686245) true).map Grid.toRows)
private def box12117_6_gram42_right : Option (Grid 12) := box12117_6_gram42_rightRows.map Grid.ofRows
private theorem box12117_6_gram42_right_eq : splitChild? row12117Orientation.signs box12117_6_gram42_run0 0 0 5 11 (-66641564686245) true = box12117_6_gram42_right := by decide +kernel

private def box12117_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram42_left.bind (run row12117Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box12117_6_gram43_run0 : Option (Grid 12) := box12117_6_gram43_run0Rows.map Grid.ofRows
private theorem box12117_6_gram43_run0_eq : (box12117_6_gram42_left.bind (run row12117Orientation.signs 1 0x53b8)) = box12117_6_gram43_run0 := by decide +kernel

private theorem box12117_6_gram43_run : box12117_6_gram42_left.bind (run row12117Orientation.signs 1 0x53b8) = box12117_6_gram43_run0 :=
  box12117_6_gram43_run0_eq

private def box12117_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram43_run0 0 0 5 9 (-43352836386112) false).map Grid.toRows)
private def box12117_6_gram43_left : Option (Grid 12) := box12117_6_gram43_leftRows.map Grid.ofRows
private theorem box12117_6_gram43_left_eq : splitChild? row12117Orientation.signs box12117_6_gram43_run0 0 0 5 9 (-43352836386112) false = box12117_6_gram43_left := by decide +kernel

private def box12117_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram43_run0 0 0 5 9 (-43352836386112) true).map Grid.toRows)
private def box12117_6_gram43_right : Option (Grid 12) := box12117_6_gram43_rightRows.map Grid.ofRows
private theorem box12117_6_gram43_right_eq : splitChild? row12117Orientation.signs box12117_6_gram43_run0 0 0 5 9 (-43352836386112) true = box12117_6_gram43_right := by decide +kernel

private def box12117_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram43_left.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_6_gram44_run0 : Option (Grid 12) := box12117_6_gram44_run0Rows.map Grid.ofRows
private theorem box12117_6_gram44_run0_eq : (box12117_6_gram43_left.bind (run row12117Orientation.signs 1 0x7596)) = box12117_6_gram44_run0 := by decide +kernel

private theorem box12117_6_gram44_run : box12117_6_gram43_left.bind (run row12117Orientation.signs 1 0x7596) = box12117_6_gram44_run0 :=
  box12117_6_gram44_run0_eq

private def box12117_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram44_run0 0 0 5 11 (-89930292986378) false).map Grid.toRows)
private def box12117_6_gram44_left : Option (Grid 12) := box12117_6_gram44_leftRows.map Grid.ofRows
private theorem box12117_6_gram44_left_eq : splitChild? row12117Orientation.signs box12117_6_gram44_run0 0 0 5 11 (-89930292986378) false = box12117_6_gram44_left := by decide +kernel

private def box12117_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram44_run0 0 0 5 11 (-89930292986378) true).map Grid.toRows)
private def box12117_6_gram44_right : Option (Grid 12) := box12117_6_gram44_rightRows.map Grid.ofRows
private theorem box12117_6_gram44_right_eq : splitChild? row12117Orientation.signs box12117_6_gram44_run0 0 0 5 11 (-89930292986378) true = box12117_6_gram44_right := by decide +kernel

private def box12117_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram44_left.bind (run row12117Orientation.signs 10 0x4031431040314371a7b5749554ba75b9a8b5b495))).map Grid.toRows)
private def box12117_6_gram45_run0 : Option (Grid 12) := box12117_6_gram45_run0Rows.map Grid.ofRows
private theorem box12117_6_gram45_run0_eq : (box12117_6_gram44_left.bind (run row12117Orientation.signs 10 0x4031431040314371a7b5749554ba75b9a8b5b495)) = box12117_6_gram45_run0 := by decide +kernel

private theorem box12117_6_gram45_run : box12117_6_gram44_left.bind (run row12117Orientation.signs 10 0x4031431040314371a7b5749554ba75b9a8b5b495) = box12117_6_gram45_run0 :=
  box12117_6_gram45_run0_eq

private def box12117_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram45_run0 0 0 5 9 (-54997200536179) false).map Grid.toRows)
private def box12117_6_gram45_left : Option (Grid 12) := box12117_6_gram45_leftRows.map Grid.ofRows
private theorem box12117_6_gram45_left_eq : splitChild? row12117Orientation.signs box12117_6_gram45_run0 0 0 5 9 (-54997200536179) false = box12117_6_gram45_left := by decide +kernel

private def box12117_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram45_run0 0 0 5 9 (-54997200536179) true).map Grid.toRows)
private def box12117_6_gram45_right : Option (Grid 12) := box12117_6_gram45_rightRows.map Grid.ofRows
private theorem box12117_6_gram45_right_eq : splitChild? row12117Orientation.signs box12117_6_gram45_run0 0 0 5 9 (-54997200536179) true = box12117_6_gram45_right := by decide +kernel

private def box12117_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram45_left.bind (run row12117Orientation.signs 32 0xa194a16461526130a1975197a9b591a451a4605450624031431064b9a187a976a7b58795b49591756054517343714031431054ba75b965b9a7b853b8a8b5b895b495749540314310))).map Grid.toRows)
private def box12117_6_gram46_run0 : Option (Grid 12) := box12117_6_gram46_run0Rows.map Grid.ofRows
private theorem box12117_6_gram46_run0_eq : (box12117_6_gram45_left.bind (run row12117Orientation.signs 32 0xa194a16461526130a1975197a9b591a451a4605450624031431064b9a187a976a7b58795b49591756054517343714031431054ba75b965b9a7b853b8a8b5b895b495749540314310)) = box12117_6_gram46_run0 := by decide +kernel

private def box12117_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram46_run0.bind (run row12117Orientation.signs 4 0xa194a16461526130))).map Grid.toRows)
private def box12117_6_gram46_run32 : Option (Grid 12) := box12117_6_gram46_run32Rows.map Grid.ofRows
private theorem box12117_6_gram46_run32_eq : (box12117_6_gram46_run0.bind (run row12117Orientation.signs 4 0xa194a16461526130)) = box12117_6_gram46_run32 := by decide +kernel

private theorem box12117_6_gram46_run : box12117_6_gram45_left.bind (run row12117Orientation.signs 36 0xa194a16461526130a1975197a9b591a451a4605450624031431064b9a187a976a7b58795b49591756054517343714031431054ba75b965b9a7b853b8a8b5b895b495749540314310) = box12117_6_gram46_run32 :=
  run_from_eq row12117Orientation.signs 32 4 0xa194a16461526130a1975197a9b591a451a4605450624031431064b9a187a976a7b58795b49591756054517343714031431054ba75b965b9a7b853b8a8b5b895b495749540314310 box12117_6_gram46_run0_eq (box12117_6_gram46_run32_eq)

def box12117_6_gram46 : Tree 12 := .close 36 0xa194a16461526130a1975197a9b591a451a4605450624031431064b9a187a976a7b58795b49591756054517343714031431054ba75b965b9a7b853b8a8b5b895b495749540314310
private theorem box12117_6_gram46_checked : box12117_6_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box12117_6_gram46_run (by decide +kernel)

private def box12117_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram45_right.bind (run row12117Orientation.signs 19 0x519891a781a751a7a19751978795917591a4a1945173a7b975b953b8a187a9b5a8b5b895a985))).map Grid.toRows)
private def box12117_6_gram47_run0 : Option (Grid 12) := box12117_6_gram47_run0Rows.map Grid.ofRows
private theorem box12117_6_gram47_run0_eq : (box12117_6_gram45_right.bind (run row12117Orientation.signs 19 0x519891a781a751a7a19751978795917591a4a1945173a7b975b953b8a187a9b5a8b5b895a985)) = box12117_6_gram47_run0 := by decide +kernel

private theorem box12117_6_gram47_run : box12117_6_gram45_right.bind (run row12117Orientation.signs 19 0x519891a781a751a7a19751978795917591a4a1945173a7b975b953b8a187a9b5a8b5b895a985) = box12117_6_gram47_run0 :=
  box12117_6_gram47_run0_eq

def box12117_6_gram47 : Tree 12 := .close 19 0x519891a781a751a7a19751978795917591a4a1945173a7b975b953b8a187a9b5a8b5b895a985
private theorem box12117_6_gram47_checked : box12117_6_gram47.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram47_run (by decide +kernel)

def box12117_6_gram45 : Tree 12 := .split 10 0x4031431040314371a7b5749554ba75b9a8b5b495 5 9 (-54997200536179) box12117_6_gram46 box12117_6_gram47
private theorem box12117_6_gram45_checked : box12117_6_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box12117_6_gram45_run box12117_6_gram45_left_eq box12117_6_gram45_right_eq box12117_6_gram46_checked box12117_6_gram47_checked

private def box12117_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram44_right.bind (run row12117Orientation.signs 12 0xa19791a4a194a187a976a7b587959175517375b9a9b5a8b5))).map Grid.toRows)
private def box12117_6_gram48_run0 : Option (Grid 12) := box12117_6_gram48_run0Rows.map Grid.ofRows
private theorem box12117_6_gram48_run0_eq : (box12117_6_gram44_right.bind (run row12117Orientation.signs 12 0xa19791a4a194a187a976a7b587959175517375b9a9b5a8b5)) = box12117_6_gram48_run0 := by decide +kernel

private theorem box12117_6_gram48_run : box12117_6_gram44_right.bind (run row12117Orientation.signs 12 0xa19791a4a194a187a976a7b587959175517375b9a9b5a8b5) = box12117_6_gram48_run0 :=
  box12117_6_gram48_run0_eq

def box12117_6_gram48 : Tree 12 := .close 12 0xa19791a4a194a187a976a7b587959175517375b9a9b5a8b5
private theorem box12117_6_gram48_checked : box12117_6_gram48.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram48_run (by decide +kernel)

def box12117_6_gram44 : Tree 12 := .split 1 0x7596 5 11 (-89930292986378) box12117_6_gram45 box12117_6_gram48
private theorem box12117_6_gram44_checked : box12117_6_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box12117_6_gram44_run box12117_6_gram44_left_eq box12117_6_gram44_right_eq box12117_6_gram45_checked box12117_6_gram48_checked

private def box12117_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram43_right.bind (run row12117Orientation.signs 9 0xa1949175518751838173879575b975987596))).map Grid.toRows)
private def box12117_6_gram49_run0 : Option (Grid 12) := box12117_6_gram49_run0Rows.map Grid.ofRows
private theorem box12117_6_gram49_run0_eq : (box12117_6_gram43_right.bind (run row12117Orientation.signs 9 0xa1949175518751838173879575b975987596)) = box12117_6_gram49_run0 := by decide +kernel

private theorem box12117_6_gram49_run : box12117_6_gram43_right.bind (run row12117Orientation.signs 9 0xa1949175518751838173879575b975987596) = box12117_6_gram49_run0 :=
  box12117_6_gram49_run0_eq

private def box12117_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram49_run0 0 0 5 11 (-89930292986378) false).map Grid.toRows)
private def box12117_6_gram49_left : Option (Grid 12) := box12117_6_gram49_leftRows.map Grid.ofRows
private theorem box12117_6_gram49_left_eq : splitChild? row12117Orientation.signs box12117_6_gram49_run0 0 0 5 11 (-89930292986378) false = box12117_6_gram49_left := by decide +kernel

private def box12117_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_6_gram49_run0 0 0 5 11 (-89930292986378) true).map Grid.toRows)
private def box12117_6_gram49_right : Option (Grid 12) := box12117_6_gram49_rightRows.map Grid.ofRows
private theorem box12117_6_gram49_right_eq : splitChild? row12117Orientation.signs box12117_6_gram49_run0 0 0 5 11 (-89930292986378) true = box12117_6_gram49_right := by decide +kernel

private def box12117_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram49_left.bind (run row12117Orientation.signs 5 0xa971a941a187a8b5a7b5))).map Grid.toRows)
private def box12117_6_gram50_run0 : Option (Grid 12) := box12117_6_gram50_run0Rows.map Grid.ofRows
private theorem box12117_6_gram50_run0_eq : (box12117_6_gram49_left.bind (run row12117Orientation.signs 5 0xa971a941a187a8b5a7b5)) = box12117_6_gram50_run0 := by decide +kernel

private theorem box12117_6_gram50_run : box12117_6_gram49_left.bind (run row12117Orientation.signs 5 0xa971a941a187a8b5a7b5) = box12117_6_gram50_run0 :=
  box12117_6_gram50_run0_eq

def box12117_6_gram50 : Tree 12 := .close 5 0xa971a941a187a8b5a7b5
private theorem box12117_6_gram50_checked : box12117_6_gram50.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box12117_6_gram50_run (by decide +kernel)

private def box12117_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram49_right.bind (run row12117Orientation.signs 7 0x97a1a791a971a941a187a8b5a7b5))).map Grid.toRows)
private def box12117_6_gram51_run0 : Option (Grid 12) := box12117_6_gram51_run0Rows.map Grid.ofRows
private theorem box12117_6_gram51_run0_eq : (box12117_6_gram49_right.bind (run row12117Orientation.signs 7 0x97a1a791a971a941a187a8b5a7b5)) = box12117_6_gram51_run0 := by decide +kernel

private theorem box12117_6_gram51_run : box12117_6_gram49_right.bind (run row12117Orientation.signs 7 0x97a1a791a971a941a187a8b5a7b5) = box12117_6_gram51_run0 :=
  box12117_6_gram51_run0_eq

def box12117_6_gram51 : Tree 12 := .close 7 0x97a1a791a971a941a187a8b5a7b5
private theorem box12117_6_gram51_checked : box12117_6_gram51.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram51_run (by decide +kernel)

def box12117_6_gram49 : Tree 12 := .split 9 0xa1949175518751838173879575b975987596 5 11 (-89930292986378) box12117_6_gram50 box12117_6_gram51
private theorem box12117_6_gram49_checked : box12117_6_gram49.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box12117_6_gram49_run box12117_6_gram49_left_eq box12117_6_gram49_right_eq box12117_6_gram50_checked box12117_6_gram51_checked

def box12117_6_gram43 : Tree 12 := .split 1 0x53b8 5 9 (-43352836386112) box12117_6_gram44 box12117_6_gram49
private theorem box12117_6_gram43_checked : box12117_6_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box12117_6_gram43_run box12117_6_gram43_left_eq box12117_6_gram43_right_eq box12117_6_gram44_checked box12117_6_gram49_checked

private def box12117_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_6_gram42_right.bind (run row12117Orientation.signs 16 0x5197517353b25120321075b92197958792768795729575b97596928565b982b5))).map Grid.toRows)
private def box12117_6_gram52_run0 : Option (Grid 12) := box12117_6_gram52_run0Rows.map Grid.ofRows
private theorem box12117_6_gram52_run0_eq : (box12117_6_gram42_right.bind (run row12117Orientation.signs 16 0x5197517353b25120321075b92197958792768795729575b97596928565b982b5)) = box12117_6_gram52_run0 := by decide +kernel

private theorem box12117_6_gram52_run : box12117_6_gram42_right.bind (run row12117Orientation.signs 16 0x5197517353b25120321075b92197958792768795729575b97596928565b982b5) = box12117_6_gram52_run0 :=
  box12117_6_gram52_run0_eq

def box12117_6_gram52 : Tree 12 := .close 16 0x5197517353b25120321075b92197958792768795729575b97596928565b982b5
private theorem box12117_6_gram52_checked : box12117_6_gram52.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box12117_6_gram52_run (by decide +kernel)

def box12117_6_gram42 : Tree 12 := .split 1 0x7598 5 11 (-66641564686245) box12117_6_gram43 box12117_6_gram52
private theorem box12117_6_gram42_checked : box12117_6_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box12117_6_gram42_run box12117_6_gram42_left_eq box12117_6_gram42_right_eq box12117_6_gram43_checked box12117_6_gram52_checked

def box12117_6_gram20 : Tree 12 := .split 0 0x0 5 9 (-66641564686245) box12117_6_gram21 box12117_6_gram42
private theorem box12117_6_gram20_checked : box12117_6_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box12117_6_gram20_run box12117_6_gram20_left_eq box12117_6_gram20_right_eq box12117_6_gram21_checked box12117_6_gram42_checked

def box12117_6_gram8 : Tree 12 := .split 0 0x0 5 11 (-113219021286511) box12117_6_gram9 box12117_6_gram20
private theorem box12117_6_gram8_checked : box12117_6_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_6_gram8_run box12117_6_gram8_left_eq box12117_6_gram8_right_eq box12117_6_gram9_checked box12117_6_gram20_checked

def box12117_6_gram0 : Tree 12 := .split 16 0x21303210213032108173213087b3321063b7b38774a67496a96487b3b0835120 5 9 (-113219021286511) box12117_6_gram1 box12117_6_gram8
private theorem box12117_6_gram0_checked : box12117_6_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_6_start = true :=
  Tree.checkToFrom_split_eq box12117_6_gram0_run box12117_6_gram0_left_eq box12117_6_gram0_right_eq box12117_6_gram1_checked box12117_6_gram8_checked

def box12117_6 : CoherenceTree 12 := .box box12117_6_gram0

theorem box12117_6_checked : box12117_6.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12117_6_gram0)
    box12117_6_start_eq box12117_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
