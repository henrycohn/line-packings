module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12076 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12076_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12076Pattern row12076Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box12076_15_start : Option (Grid 12) := box12076_15_startRows.map Grid.ofRows
private theorem box12076_15_start_eq : (some (angleStart row12076Pattern row12076Cuts (209329421742506, 209698857649439))) = box12076_15_start := by decide +kernel

private def box12076_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_start.bind (run row12076Orientation.signs 11 0x2130a3b7603232606130a174a2637263603243713260))).map Grid.toRows)
private def box12076_15_gram0_run0 : Option (Grid 12) := box12076_15_gram0_run0Rows.map Grid.ofRows
private theorem box12076_15_gram0_run0_eq : (box12076_15_start.bind (run row12076Orientation.signs 11 0x2130a3b7603232606130a174a2637263603243713260)) = box12076_15_gram0_run0 := by decide +kernel

private theorem box12076_15_gram0_run : box12076_15_start.bind (run row12076Orientation.signs 11 0x2130a3b7603232606130a174a2637263603243713260) = box12076_15_gram0_run0 :=
  box12076_15_gram0_run0_eq

private def box12076_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram0_run0 0 0 6 10 (-114924899975997) false).map Grid.toRows)
private def box12076_15_gram0_left : Option (Grid 12) := box12076_15_gram0_leftRows.map Grid.ofRows
private theorem box12076_15_gram0_left_eq : splitChild? row12076Orientation.signs box12076_15_gram0_run0 0 0 6 10 (-114924899975997) false = box12076_15_gram0_left := by decide +kernel

private def box12076_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram0_run0 0 0 6 10 (-114924899975997) true).map Grid.toRows)
private def box12076_15_gram0_right : Option (Grid 12) := box12076_15_gram0_rightRows.map Grid.ofRows
private theorem box12076_15_gram0_right_eq : splitChild? row12076Orientation.signs box12076_15_gram0_run0 0 0 6 10 (-114924899975997) true = box12076_15_gram0_right := by decide +kernel

private def box12076_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram0_left.bind (run row12076Orientation.signs 6 0xa7b676baa6b776baa6b776ba))).map Grid.toRows)
private def box12076_15_gram1_run0 : Option (Grid 12) := box12076_15_gram1_run0Rows.map Grid.ofRows
private theorem box12076_15_gram1_run0_eq : (box12076_15_gram0_left.bind (run row12076Orientation.signs 6 0xa7b676baa6b776baa6b776ba)) = box12076_15_gram1_run0 := by decide +kernel

private theorem box12076_15_gram1_run : box12076_15_gram0_left.bind (run row12076Orientation.signs 6 0xa7b676baa6b776baa6b776ba) = box12076_15_gram1_run0 :=
  box12076_15_gram1_run0_eq

def box12076_15_gram1 : Tree 12 := .close 6 0xa7b676baa6b776baa6b776ba
private theorem box12076_15_gram1_checked : box12076_15_gram1.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box12076_15_gram1_run (by decide +kernel)

private theorem box12076_15_gram2_run : box12076_15_gram0_right.bind (run row12076Orientation.signs 0 0x0) = box12076_15_gram0_right :=
  run_from_zero row12076Orientation.signs 0 box12076_15_gram0_right

private def box12076_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram0_right 0 0 8 10 (-101034067914883) false).map Grid.toRows)
private def box12076_15_gram2_left : Option (Grid 12) := box12076_15_gram2_leftRows.map Grid.ofRows
private theorem box12076_15_gram2_left_eq : splitChild? row12076Orientation.signs box12076_15_gram0_right 0 0 8 10 (-101034067914883) false = box12076_15_gram2_left := by decide +kernel

private def box12076_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram0_right 0 0 8 10 (-101034067914883) true).map Grid.toRows)
private def box12076_15_gram2_right : Option (Grid 12) := box12076_15_gram2_rightRows.map Grid.ofRows
private theorem box12076_15_gram2_right_eq : splitChild? row12076Orientation.signs box12076_15_gram0_right 0 0 8 10 (-101034067914883) true = box12076_15_gram2_right := by decide +kernel

private def box12076_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram2_left.bind (run row12076Orientation.signs 2 0xb4a864a8))).map Grid.toRows)
private def box12076_15_gram3_run0 : Option (Grid 12) := box12076_15_gram3_run0Rows.map Grid.ofRows
private theorem box12076_15_gram3_run0_eq : (box12076_15_gram2_left.bind (run row12076Orientation.signs 2 0xb4a864a8)) = box12076_15_gram3_run0 := by decide +kernel

private theorem box12076_15_gram3_run : box12076_15_gram2_left.bind (run row12076Orientation.signs 2 0xb4a864a8) = box12076_15_gram3_run0 :=
  box12076_15_gram3_run0_eq

private def box12076_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram3_run0 0 0 6 10 (-72400635964800) false).map Grid.toRows)
private def box12076_15_gram3_left : Option (Grid 12) := box12076_15_gram3_leftRows.map Grid.ofRows
private theorem box12076_15_gram3_left_eq : splitChild? row12076Orientation.signs box12076_15_gram3_run0 0 0 6 10 (-72400635964800) false = box12076_15_gram3_left := by decide +kernel

private def box12076_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram3_run0 0 0 6 10 (-72400635964800) true).map Grid.toRows)
private def box12076_15_gram3_right : Option (Grid 12) := box12076_15_gram3_rightRows.map Grid.ofRows
private theorem box12076_15_gram3_right_eq : splitChild? row12076Orientation.signs box12076_15_gram3_run0 0 0 6 10 (-72400635964800) true = box12076_15_gram3_right := by decide +kernel

private def box12076_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram3_left.bind (run row12076Orientation.signs 3 0xa67376baa386))).map Grid.toRows)
private def box12076_15_gram4_run0 : Option (Grid 12) := box12076_15_gram4_run0Rows.map Grid.ofRows
private theorem box12076_15_gram4_run0_eq : (box12076_15_gram3_left.bind (run row12076Orientation.signs 3 0xa67376baa386)) = box12076_15_gram4_run0 := by decide +kernel

private theorem box12076_15_gram4_run : box12076_15_gram3_left.bind (run row12076Orientation.signs 3 0xa67376baa386) = box12076_15_gram4_run0 :=
  box12076_15_gram4_run0_eq

def box12076_15_gram4 : Tree 12 := .close 3 0xa67376baa386
private theorem box12076_15_gram4_checked : box12076_15_gram4.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box12076_15_gram4_run (by decide +kernel)

private def box12076_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram3_right.bind (run row12076Orientation.signs 2 0x82a6a896))).map Grid.toRows)
private def box12076_15_gram5_run0 : Option (Grid 12) := box12076_15_gram5_run0Rows.map Grid.ofRows
private theorem box12076_15_gram5_run0_eq : (box12076_15_gram3_right.bind (run row12076Orientation.signs 2 0x82a6a896)) = box12076_15_gram5_run0 := by decide +kernel

private theorem box12076_15_gram5_run : box12076_15_gram3_right.bind (run row12076Orientation.signs 2 0x82a6a896) = box12076_15_gram5_run0 :=
  box12076_15_gram5_run0_eq

private def box12076_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram5_run0 0 0 8 10 (-129780601372898) false).map Grid.toRows)
private def box12076_15_gram5_left : Option (Grid 12) := box12076_15_gram5_leftRows.map Grid.ofRows
private theorem box12076_15_gram5_left_eq : splitChild? row12076Orientation.signs box12076_15_gram5_run0 0 0 8 10 (-129780601372898) false = box12076_15_gram5_left := by decide +kernel

private def box12076_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram5_run0 0 0 8 10 (-129780601372898) true).map Grid.toRows)
private def box12076_15_gram5_right : Option (Grid 12) := box12076_15_gram5_rightRows.map Grid.ofRows
private theorem box12076_15_gram5_right_eq : splitChild? row12076Orientation.signs box12076_15_gram5_run0 0 0 8 10 (-129780601372898) true = box12076_15_gram5_right := by decide +kernel

private def box12076_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram5_left.bind (run row12076Orientation.signs 32 0x4271724142312130321043ba42a8a3b7b3a782a672a642a621a6a38642867295a285619476b361b375a39783a683b173a16391a2213063a853a832a86498a3b7b3a797a693a692866194a17442a391a284ba74bab4a864a863a86498a3b7b3a782a6a986a38684a582a5a28587a4))).map Grid.toRows)
private def box12076_15_gram6_run0 : Option (Grid 12) := box12076_15_gram6_run0Rows.map Grid.ofRows
private theorem box12076_15_gram6_run0_eq : (box12076_15_gram5_left.bind (run row12076Orientation.signs 32 0x4271724142312130321043ba42a8a3b7b3a782a672a642a621a6a38642867295a285619476b361b375a39783a683b173a16391a2213063a853a832a86498a3b7b3a797a693a692866194a17442a391a284ba74bab4a864a863a86498a3b7b3a782a6a986a38684a582a5a28587a4)) = box12076_15_gram6_run0 := by decide +kernel

private def box12076_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram6_run0.bind (run row12076Orientation.signs 23 0x4271724142312130321043ba42a8a3b7b3a782a672a642a621a6a38642867295a285619476b361b375a39783a683))).map Grid.toRows)
private def box12076_15_gram6_run32 : Option (Grid 12) := box12076_15_gram6_run32Rows.map Grid.ofRows
private theorem box12076_15_gram6_run32_eq : (box12076_15_gram6_run0.bind (run row12076Orientation.signs 23 0x4271724142312130321043ba42a8a3b7b3a782a672a642a621a6a38642867295a285619476b361b375a39783a683)) = box12076_15_gram6_run32 := by decide +kernel

private theorem box12076_15_gram6_run : box12076_15_gram5_left.bind (run row12076Orientation.signs 55 0x4271724142312130321043ba42a8a3b7b3a782a672a642a621a6a38642867295a285619476b361b375a39783a683b173a16391a2213063a853a832a86498a3b7b3a797a693a692866194a17442a391a284ba74bab4a864a863a86498a3b7b3a782a6a986a38684a582a5a28587a4) = box12076_15_gram6_run32 :=
  run_from_eq row12076Orientation.signs 32 23 0x4271724142312130321043ba42a8a3b7b3a782a672a642a621a6a38642867295a285619476b361b375a39783a683b173a16391a2213063a853a832a86498a3b7b3a797a693a692866194a17442a391a284ba74bab4a864a863a86498a3b7b3a782a6a986a38684a582a5a28587a4 box12076_15_gram6_run0_eq (box12076_15_gram6_run32_eq)

def box12076_15_gram6 : Tree 12 := .close 55 0x4271724142312130321043ba42a8a3b7b3a782a672a642a621a6a38642867295a285619476b361b375a39783a683b173a16391a2213063a853a832a86498a3b7b3a797a693a692866194a17442a391a284ba74bab4a864a863a86498a3b7b3a782a6a986a38684a582a5a28587a4
private theorem box12076_15_gram6_checked : box12076_15_gram6.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box12076_15_gram6_run (by decide +kernel)

private theorem box12076_15_gram7_run : box12076_15_gram5_right.bind (run row12076Orientation.signs 0 0x0) = box12076_15_gram5_right :=
  run_from_zero row12076Orientation.signs 0 box12076_15_gram5_right

private def box12076_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram5_right 0 0 6 10 (-51138503959201) false).map Grid.toRows)
private def box12076_15_gram7_left : Option (Grid 12) := box12076_15_gram7_leftRows.map Grid.ofRows
private theorem box12076_15_gram7_left_eq : splitChild? row12076Orientation.signs box12076_15_gram5_right 0 0 6 10 (-51138503959201) false = box12076_15_gram7_left := by decide +kernel

private def box12076_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram5_right 0 0 6 10 (-51138503959201) true).map Grid.toRows)
private def box12076_15_gram7_right : Option (Grid 12) := box12076_15_gram7_rightRows.map Grid.ofRows
private theorem box12076_15_gram7_right_eq : splitChild? row12076Orientation.signs box12076_15_gram5_right 0 0 6 10 (-51138503959201) true = box12076_15_gram7_right := by decide +kernel

private def box12076_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram7_left.bind (run row12076Orientation.signs 32 0x819691766194917497839183876381638143617264716431431043ba84b963a86498b3a7a3b6b3a672a6b89684969386a285619487a3b9838263917261724031213043ba32a86498b3a763a797a693a672a68496a376a28597ba76ba64a8b9a682a6a986a386))).map Grid.toRows)
private def box12076_15_gram8_run0 : Option (Grid 12) := box12076_15_gram8_run0Rows.map Grid.ofRows
private theorem box12076_15_gram8_run0_eq : (box12076_15_gram7_left.bind (run row12076Orientation.signs 32 0x819691766194917497839183876381638143617264716431431043ba84b963a86498b3a7a3b6b3a672a6b89684969386a285619487a3b9838263917261724031213043ba32a86498b3a763a797a693a672a68496a376a28597ba76ba64a8b9a682a6a986a386)) = box12076_15_gram8_run0 := by decide +kernel

private def box12076_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram8_run0.bind (run row12076Orientation.signs 19 0x819691766194917497839183876381638143617264716431431043ba84b963a86498b3a7a3b6))).map Grid.toRows)
private def box12076_15_gram8_run32 : Option (Grid 12) := box12076_15_gram8_run32Rows.map Grid.ofRows
private theorem box12076_15_gram8_run32_eq : (box12076_15_gram8_run0.bind (run row12076Orientation.signs 19 0x819691766194917497839183876381638143617264716431431043ba84b963a86498b3a7a3b6)) = box12076_15_gram8_run32 := by decide +kernel

private theorem box12076_15_gram8_run : box12076_15_gram7_left.bind (run row12076Orientation.signs 51 0x819691766194917497839183876381638143617264716431431043ba84b963a86498b3a7a3b6b3a672a6b89684969386a285619487a3b9838263917261724031213043ba32a86498b3a763a797a693a672a68496a376a28597ba76ba64a8b9a682a6a986a386) = box12076_15_gram8_run32 :=
  run_from_eq row12076Orientation.signs 32 19 0x819691766194917497839183876381638143617264716431431043ba84b963a86498b3a7a3b6b3a672a6b89684969386a285619487a3b9838263917261724031213043ba32a86498b3a763a797a693a672a68496a376a28597ba76ba64a8b9a682a6a986a386 box12076_15_gram8_run0_eq (box12076_15_gram8_run32_eq)

def box12076_15_gram8 : Tree 12 := .close 51 0x819691766194917497839183876381638143617264716431431043ba84b963a86498b3a7a3b6b3a672a6b89684969386a285619487a3b9838263917261724031213043ba32a86498b3a763a797a693a672a68496a376a28597ba76ba64a8b9a682a6a986a386
private theorem box12076_15_gram8_checked : box12076_15_gram8.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box12076_15_gram8_run (by decide +kernel)

private def box12076_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram7_right.bind (run row12076Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12076_15_gram9_run0 : Option (Grid 12) := box12076_15_gram9_run0Rows.map Grid.ofRows
private theorem box12076_15_gram9_run0_eq : (box12076_15_gram7_right.bind (run row12076Orientation.signs 1 0xa285)) = box12076_15_gram9_run0 := by decide +kernel

private theorem box12076_15_gram9_run : box12076_15_gram7_right.bind (run row12076Orientation.signs 1 0xa285) = box12076_15_gram9_run0 :=
  box12076_15_gram9_run0_eq

private def box12076_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram9_run0 0 0 8 10 (-115407334643891) false).map Grid.toRows)
private def box12076_15_gram9_left : Option (Grid 12) := box12076_15_gram9_leftRows.map Grid.ofRows
private theorem box12076_15_gram9_left_eq : splitChild? row12076Orientation.signs box12076_15_gram9_run0 0 0 8 10 (-115407334643891) false = box12076_15_gram9_left := by decide +kernel

private def box12076_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram9_run0 0 0 8 10 (-115407334643891) true).map Grid.toRows)
private def box12076_15_gram9_right : Option (Grid 12) := box12076_15_gram9_rightRows.map Grid.ofRows
private theorem box12076_15_gram9_right_eq : splitChild? row12076Orientation.signs box12076_15_gram9_run0 0 0 8 10 (-115407334643891) true = box12076_15_gram9_right := by decide +kernel

private def box12076_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram9_left.bind (run row12076Orientation.signs 23 0x619463a86498a3b7b3a792a6a285817391a2213087ba84ba74bab4a864a832a8a3b7b3a792a682a6a986a386a285))).map Grid.toRows)
private def box12076_15_gram10_run0 : Option (Grid 12) := box12076_15_gram10_run0Rows.map Grid.ofRows
private theorem box12076_15_gram10_run0_eq : (box12076_15_gram9_left.bind (run row12076Orientation.signs 23 0x619463a86498a3b7b3a792a6a285817391a2213087ba84ba74bab4a864a832a8a3b7b3a792a682a6a986a386a285)) = box12076_15_gram10_run0 := by decide +kernel

private theorem box12076_15_gram10_run : box12076_15_gram9_left.bind (run row12076Orientation.signs 23 0x619463a86498a3b7b3a792a6a285817391a2213087ba84ba74bab4a864a832a8a3b7b3a792a682a6a986a386a285) = box12076_15_gram10_run0 :=
  box12076_15_gram10_run0_eq

private def box12076_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram10_run0 0 0 6 10 (-40507437956402) false).map Grid.toRows)
private def box12076_15_gram10_left : Option (Grid 12) := box12076_15_gram10_leftRows.map Grid.ofRows
private theorem box12076_15_gram10_left_eq : splitChild? row12076Orientation.signs box12076_15_gram10_run0 0 0 6 10 (-40507437956402) false = box12076_15_gram10_left := by decide +kernel

private def box12076_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram10_run0 0 0 6 10 (-40507437956402) true).map Grid.toRows)
private def box12076_15_gram10_right : Option (Grid 12) := box12076_15_gram10_rightRows.map Grid.ofRows
private theorem box12076_15_gram10_right_eq : splitChild? row12076Orientation.signs box12076_15_gram10_run0 0 0 6 10 (-40507437956402) true = box12076_15_gram10_right := by decide +kernel

private def box12076_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram10_left.bind (run row12076Orientation.signs 26 0x312032a621a6a376a176a2856194a16391a2213076ba64a863a832a861a86498a3b7b3a784a692a682a6a986a3866194a16391a2))).map Grid.toRows)
private def box12076_15_gram11_run0 : Option (Grid 12) := box12076_15_gram11_run0Rows.map Grid.ofRows
private theorem box12076_15_gram11_run0_eq : (box12076_15_gram10_left.bind (run row12076Orientation.signs 26 0x312032a621a6a376a176a2856194a16391a2213076ba64a863a832a861a86498a3b7b3a784a692a682a6a986a3866194a16391a2)) = box12076_15_gram11_run0 := by decide +kernel

private theorem box12076_15_gram11_run : box12076_15_gram10_left.bind (run row12076Orientation.signs 26 0x312032a621a6a376a176a2856194a16391a2213076ba64a863a832a861a86498a3b7b3a784a692a682a6a986a3866194a16391a2) = box12076_15_gram11_run0 :=
  box12076_15_gram11_run0_eq

def box12076_15_gram11 : Tree 12 := .close 26 0x312032a621a6a376a176a2856194a16391a2213076ba64a863a832a861a86498a3b7b3a784a692a682a6a986a3866194a16391a2
private theorem box12076_15_gram11_checked : box12076_15_gram11.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box12076_15_gram11_run (by decide +kernel)

private def box12076_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram10_right.bind (run row12076Orientation.signs 25 0xa196a1946194917491a261a297412130321021a9a19491a297a6a285a194978391a2213076ba32a893a692a682a6a986a163))).map Grid.toRows)
private def box12076_15_gram12_run0 : Option (Grid 12) := box12076_15_gram12_run0Rows.map Grid.ofRows
private theorem box12076_15_gram12_run0_eq : (box12076_15_gram10_right.bind (run row12076Orientation.signs 25 0xa196a1946194917491a261a297412130321021a9a19491a297a6a285a194978391a2213076ba32a893a692a682a6a986a163)) = box12076_15_gram12_run0 := by decide +kernel

private theorem box12076_15_gram12_run : box12076_15_gram10_right.bind (run row12076Orientation.signs 25 0xa196a1946194917491a261a297412130321021a9a19491a297a6a285a194978391a2213076ba32a893a692a682a6a986a163) = box12076_15_gram12_run0 :=
  box12076_15_gram12_run0_eq

def box12076_15_gram12 : Tree 12 := .close 25 0xa196a1946194917491a261a297412130321021a9a19491a297a6a285a194978391a2213076ba32a893a692a682a6a986a163
private theorem box12076_15_gram12_checked : box12076_15_gram12.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box12076_15_gram12_run (by decide +kernel)

def box12076_15_gram10 : Tree 12 := .split 23 0x619463a86498a3b7b3a792a6a285817391a2213087ba84ba74bab4a864a832a8a3b7b3a792a682a6a986a386a285 6 10 (-40507437956402) box12076_15_gram11 box12076_15_gram12
private theorem box12076_15_gram10_checked : box12076_15_gram10.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box12076_15_gram10_run box12076_15_gram10_left_eq box12076_15_gram10_right_eq box12076_15_gram11_checked box12076_15_gram12_checked

private def box12076_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram9_right.bind (run row12076Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12076_15_gram13_run0 : Option (Grid 12) := box12076_15_gram13_run0Rows.map Grid.ofRows
private theorem box12076_15_gram13_run0_eq : (box12076_15_gram9_right.bind (run row12076Orientation.signs 1 0x87ba)) = box12076_15_gram13_run0 := by decide +kernel

private theorem box12076_15_gram13_run : box12076_15_gram9_right.bind (run row12076Orientation.signs 1 0x87ba) = box12076_15_gram13_run0 :=
  box12076_15_gram13_run0_eq

private def box12076_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram13_run0 0 0 6 10 (-40507437956402) false).map Grid.toRows)
private def box12076_15_gram13_left : Option (Grid 12) := box12076_15_gram13_leftRows.map Grid.ofRows
private theorem box12076_15_gram13_left_eq : splitChild? row12076Orientation.signs box12076_15_gram13_run0 0 0 6 10 (-40507437956402) false = box12076_15_gram13_left := by decide +kernel

private def box12076_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram13_run0 0 0 6 10 (-40507437956402) true).map Grid.toRows)
private def box12076_15_gram13_right : Option (Grid 12) := box12076_15_gram13_rightRows.map Grid.ofRows
private theorem box12076_15_gram13_right_eq : splitChild? row12076Orientation.signs box12076_15_gram13_run0 0 0 6 10 (-40507437956402) true = box12076_15_gram13_right := by decide +kernel

private def box12076_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram13_left.bind (run row12076Orientation.signs 20 0x61949174617497839172617221303210219797a687a672a69286a28597ba76ba64a993a682a6a986))).map Grid.toRows)
private def box12076_15_gram14_run0 : Option (Grid 12) := box12076_15_gram14_run0Rows.map Grid.ofRows
private theorem box12076_15_gram14_run0_eq : (box12076_15_gram13_left.bind (run row12076Orientation.signs 20 0x61949174617497839172617221303210219797a687a672a69286a28597ba76ba64a993a682a6a986)) = box12076_15_gram14_run0 := by decide +kernel

private theorem box12076_15_gram14_run : box12076_15_gram13_left.bind (run row12076Orientation.signs 20 0x61949174617497839172617221303210219797a687a672a69286a28597ba76ba64a993a682a6a986) = box12076_15_gram14_run0 :=
  box12076_15_gram14_run0_eq

def box12076_15_gram14 : Tree 12 := .close 20 0x61949174617497839172617221303210219797a687a672a69286a28597ba76ba64a993a682a6a986
private theorem box12076_15_gram14_checked : box12076_15_gram14.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box12076_15_gram14_run (by decide +kernel)

private def box12076_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram13_right.bind (run row12076Orientation.signs 32 0x617461a264712130321061a921a96194a16491a26172213032a8a3b7b3a682a672a69286a285a1946194917297a682a672a692867295a28597ba76ba64a975a8b9a682a6a986))).map Grid.toRows)
private def box12076_15_gram15_run0 : Option (Grid 12) := box12076_15_gram15_run0Rows.map Grid.ofRows
private theorem box12076_15_gram15_run0_eq : (box12076_15_gram13_right.bind (run row12076Orientation.signs 32 0x617461a264712130321061a921a96194a16491a26172213032a8a3b7b3a682a672a69286a285a1946194917297a682a672a692867295a28597ba76ba64a975a8b9a682a6a986)) = box12076_15_gram15_run0 := by decide +kernel

private def box12076_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram15_run0.bind (run row12076Orientation.signs 3 0x617461a26471))).map Grid.toRows)
private def box12076_15_gram15_run32 : Option (Grid 12) := box12076_15_gram15_run32Rows.map Grid.ofRows
private theorem box12076_15_gram15_run32_eq : (box12076_15_gram15_run0.bind (run row12076Orientation.signs 3 0x617461a26471)) = box12076_15_gram15_run32 := by decide +kernel

private theorem box12076_15_gram15_run : box12076_15_gram13_right.bind (run row12076Orientation.signs 35 0x617461a264712130321061a921a96194a16491a26172213032a8a3b7b3a682a672a69286a285a1946194917297a682a672a692867295a28597ba76ba64a975a8b9a682a6a986) = box12076_15_gram15_run32 :=
  run_from_eq row12076Orientation.signs 32 3 0x617461a264712130321061a921a96194a16491a26172213032a8a3b7b3a682a672a69286a285a1946194917297a682a672a692867295a28597ba76ba64a975a8b9a682a6a986 box12076_15_gram15_run0_eq (box12076_15_gram15_run32_eq)

def box12076_15_gram15 : Tree 12 := .close 35 0x617461a264712130321061a921a96194a16491a26172213032a8a3b7b3a682a672a69286a285a1946194917297a682a672a692867295a28597ba76ba64a975a8b9a682a6a986
private theorem box12076_15_gram15_checked : box12076_15_gram15.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box12076_15_gram15_run (by decide +kernel)

def box12076_15_gram13 : Tree 12 := .split 1 0x87ba 6 10 (-40507437956402) box12076_15_gram14 box12076_15_gram15
private theorem box12076_15_gram13_checked : box12076_15_gram13.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box12076_15_gram13_run box12076_15_gram13_left_eq box12076_15_gram13_right_eq box12076_15_gram14_checked box12076_15_gram15_checked

def box12076_15_gram9 : Tree 12 := .split 1 0xa285 8 10 (-115407334643891) box12076_15_gram10 box12076_15_gram13
private theorem box12076_15_gram9_checked : box12076_15_gram9.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box12076_15_gram9_run box12076_15_gram9_left_eq box12076_15_gram9_right_eq box12076_15_gram10_checked box12076_15_gram13_checked

def box12076_15_gram7 : Tree 12 := .split 0 0x0 6 10 (-51138503959201) box12076_15_gram8 box12076_15_gram9
private theorem box12076_15_gram7_checked : box12076_15_gram7.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box12076_15_gram7_run box12076_15_gram7_left_eq box12076_15_gram7_right_eq box12076_15_gram8_checked box12076_15_gram9_checked

def box12076_15_gram5 : Tree 12 := .split 2 0x82a6a896 8 10 (-129780601372898) box12076_15_gram6 box12076_15_gram7
private theorem box12076_15_gram5_checked : box12076_15_gram5.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box12076_15_gram5_run box12076_15_gram5_left_eq box12076_15_gram5_right_eq box12076_15_gram6_checked box12076_15_gram7_checked

def box12076_15_gram3 : Tree 12 := .split 2 0xb4a864a8 6 10 (-72400635964800) box12076_15_gram4 box12076_15_gram5
private theorem box12076_15_gram3_checked : box12076_15_gram3.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12076_15_gram3_run box12076_15_gram3_left_eq box12076_15_gram3_right_eq box12076_15_gram4_checked box12076_15_gram5_checked

private theorem box12076_15_gram16_run : box12076_15_gram2_right.bind (run row12076Orientation.signs 0 0x0) = box12076_15_gram2_right :=
  run_from_zero row12076Orientation.signs 0 box12076_15_gram2_right

private def box12076_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram2_right 0 0 6 10 (-72400635964800) false).map Grid.toRows)
private def box12076_15_gram16_left : Option (Grid 12) := box12076_15_gram16_leftRows.map Grid.ofRows
private theorem box12076_15_gram16_left_eq : splitChild? row12076Orientation.signs box12076_15_gram2_right 0 0 6 10 (-72400635964800) false = box12076_15_gram16_left := by decide +kernel

private def box12076_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram2_right 0 0 6 10 (-72400635964800) true).map Grid.toRows)
private def box12076_15_gram16_right : Option (Grid 12) := box12076_15_gram16_rightRows.map Grid.ofRows
private theorem box12076_15_gram16_right_eq : splitChild? row12076Orientation.signs box12076_15_gram2_right 0 0 6 10 (-72400635964800) true = box12076_15_gram16_right := by decide +kernel

private def box12076_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram16_left.bind (run row12076Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box12076_15_gram17_run0 : Option (Grid 12) := box12076_15_gram17_run0Rows.map Grid.ofRows
private theorem box12076_15_gram17_run0_eq : (box12076_15_gram16_left.bind (run row12076Orientation.signs 1 0x76ba)) = box12076_15_gram17_run0 := by decide +kernel

private theorem box12076_15_gram17_run : box12076_15_gram16_left.bind (run row12076Orientation.signs 1 0x76ba) = box12076_15_gram17_run0 :=
  box12076_15_gram17_run0_eq

private def box12076_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram17_run0 0 0 8 10 (-65455219934243) false).map Grid.toRows)
private def box12076_15_gram17_left : Option (Grid 12) := box12076_15_gram17_leftRows.map Grid.ofRows
private theorem box12076_15_gram17_left_eq : splitChild? row12076Orientation.signs box12076_15_gram17_run0 0 0 8 10 (-65455219934243) false = box12076_15_gram17_left := by decide +kernel

private def box12076_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram17_run0 0 0 8 10 (-65455219934243) true).map Grid.toRows)
private def box12076_15_gram17_right : Option (Grid 12) := box12076_15_gram17_rightRows.map Grid.ofRows
private theorem box12076_15_gram17_right_eq : splitChild? row12076Orientation.signs box12076_15_gram17_run0 0 0 8 10 (-65455219934243) true = box12076_15_gram17_right := by decide +kernel

private def box12076_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram17_left.bind (run row12076Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12076_15_gram18_run0 : Option (Grid 12) := box12076_15_gram18_run0Rows.map Grid.ofRows
private theorem box12076_15_gram18_run0_eq : (box12076_15_gram17_left.bind (run row12076Orientation.signs 1 0x87ba)) = box12076_15_gram18_run0 := by decide +kernel

private theorem box12076_15_gram18_run : box12076_15_gram17_left.bind (run row12076Orientation.signs 1 0x87ba) = box12076_15_gram18_run0 :=
  box12076_15_gram18_run0_eq

private def box12076_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram18_run0 0 0 6 10 (-93662767970399) false).map Grid.toRows)
private def box12076_15_gram18_left : Option (Grid 12) := box12076_15_gram18_leftRows.map Grid.ofRows
private theorem box12076_15_gram18_left_eq : splitChild? row12076Orientation.signs box12076_15_gram18_run0 0 0 6 10 (-93662767970399) false = box12076_15_gram18_left := by decide +kernel

private def box12076_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram18_run0 0 0 6 10 (-93662767970399) true).map Grid.toRows)
private def box12076_15_gram18_right : Option (Grid 12) := box12076_15_gram18_rightRows.map Grid.ofRows
private theorem box12076_15_gram18_right_eq : splitChild? row12076Orientation.signs box12076_15_gram18_run0 0 0 6 10 (-93662767970399) true = box12076_15_gram18_right := by decide +kernel

private def box12076_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram18_left.bind (run row12076Orientation.signs 6 0x63baa3b7b3a7b3a6a386a376))).map Grid.toRows)
private def box12076_15_gram19_run0 : Option (Grid 12) := box12076_15_gram19_run0Rows.map Grid.ofRows
private theorem box12076_15_gram19_run0_eq : (box12076_15_gram18_left.bind (run row12076Orientation.signs 6 0x63baa3b7b3a7b3a6a386a376)) = box12076_15_gram19_run0 := by decide +kernel

private theorem box12076_15_gram19_run : box12076_15_gram18_left.bind (run row12076Orientation.signs 6 0x63baa3b7b3a7b3a6a386a376) = box12076_15_gram19_run0 :=
  box12076_15_gram19_run0_eq

def box12076_15_gram19 : Tree 12 := .close 6 0x63baa3b7b3a7b3a6a386a376
private theorem box12076_15_gram19_checked : box12076_15_gram19.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box12076_15_gram19_run (by decide +kernel)

private def box12076_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram18_right.bind (run row12076Orientation.signs 32 0x6321213032102176617461726471619761a49172a1322130321064972197974121303210219792868273917297412130321021979286a28597838273917297412130321021979386928687a3978382737263917297412130321063a8219793869286a37697838273917287a39783726363a893a6a37687a3213063a832a897a672a6a376a28576ba97b6b9a682a6a986))).map Grid.toRows)
private def box12076_15_gram20_run0 : Option (Grid 12) := box12076_15_gram20_run0Rows.map Grid.ofRows
private theorem box12076_15_gram20_run0_eq : (box12076_15_gram18_right.bind (run row12076Orientation.signs 32 0x6321213032102176617461726471619761a49172a1322130321064972197974121303210219792868273917297412130321021979286a28597838273917297412130321021979386928687a3978382737263917297412130321063a8219793869286a37697838273917287a39783726363a893a6a37687a3213063a832a897a672a6a376a28576ba97b6b9a682a6a986)) = box12076_15_gram20_run0 := by decide +kernel

private def box12076_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram20_run0.bind (run row12076Orientation.signs 32 0x6321213032102176617461726471619761a49172a1322130321064972197974121303210219792868273917297412130321021979286a28597838273917297412130321021979386928687a397838273))).map Grid.toRows)
private def box12076_15_gram20_run32 : Option (Grid 12) := box12076_15_gram20_run32Rows.map Grid.ofRows
private theorem box12076_15_gram20_run32_eq : (box12076_15_gram20_run0.bind (run row12076Orientation.signs 32 0x6321213032102176617461726471619761a49172a1322130321064972197974121303210219792868273917297412130321021979286a28597838273917297412130321021979386928687a397838273)) = box12076_15_gram20_run32 := by decide +kernel

private def box12076_15_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram20_run32.bind (run row12076Orientation.signs 8 0x63212130321021766174617264716197))).map Grid.toRows)
private def box12076_15_gram20_run64 : Option (Grid 12) := box12076_15_gram20_run64Rows.map Grid.ofRows
private theorem box12076_15_gram20_run64_eq : (box12076_15_gram20_run32.bind (run row12076Orientation.signs 8 0x63212130321021766174617264716197)) = box12076_15_gram20_run64 := by decide +kernel

private theorem box12076_15_gram20_run : box12076_15_gram18_right.bind (run row12076Orientation.signs 72 0x6321213032102176617461726471619761a49172a1322130321064972197974121303210219792868273917297412130321021979286a28597838273917297412130321021979386928687a3978382737263917297412130321063a8219793869286a37697838273917287a39783726363a893a6a37687a3213063a832a897a672a6a376a28576ba97b6b9a682a6a986) = box12076_15_gram20_run64 :=
  run_from_eq row12076Orientation.signs 32 40 0x6321213032102176617461726471619761a49172a1322130321064972197974121303210219792868273917297412130321021979286a28597838273917297412130321021979386928687a3978382737263917297412130321063a8219793869286a37697838273917287a39783726363a893a6a37687a3213063a832a897a672a6a376a28576ba97b6b9a682a6a986 box12076_15_gram20_run0_eq (run_from_eq row12076Orientation.signs 32 8 0x6321213032102176617461726471619761a49172a1322130321064972197974121303210219792868273917297412130321021979286a28597838273917297412130321021979386928687a397838273 box12076_15_gram20_run32_eq (box12076_15_gram20_run64_eq))

def box12076_15_gram20 : Tree 12 := .close 72 0x6321213032102176617461726471619761a49172a1322130321064972197974121303210219792868273917297412130321021979286a28597838273917297412130321021979386928687a3978382737263917297412130321063a8219793869286a37697838273917287a39783726363a893a6a37687a3213063a832a897a672a6a376a28576ba97b6b9a682a6a986
private theorem box12076_15_gram20_checked : box12076_15_gram20.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box12076_15_gram20_run (by decide +kernel)

def box12076_15_gram18 : Tree 12 := .split 1 0x87ba 6 10 (-93662767970399) box12076_15_gram19 box12076_15_gram20
private theorem box12076_15_gram18_checked : box12076_15_gram18.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box12076_15_gram18_run box12076_15_gram18_left_eq box12076_15_gram18_right_eq box12076_15_gram19_checked box12076_15_gram20_checked

private theorem box12076_15_gram21_run : box12076_15_gram17_right.bind (run row12076Orientation.signs 0 0x0) = box12076_15_gram17_right :=
  run_from_zero row12076Orientation.signs 0 box12076_15_gram17_right

private def box12076_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram17_right 0 0 6 10 (-93662767970399) false).map Grid.toRows)
private def box12076_15_gram21_left : Option (Grid 12) := box12076_15_gram21_leftRows.map Grid.ofRows
private theorem box12076_15_gram21_left_eq : splitChild? row12076Orientation.signs box12076_15_gram17_right 0 0 6 10 (-93662767970399) false = box12076_15_gram21_left := by decide +kernel

private def box12076_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram17_right 0 0 6 10 (-93662767970399) true).map Grid.toRows)
private def box12076_15_gram21_right : Option (Grid 12) := box12076_15_gram21_rightRows.map Grid.ofRows
private theorem box12076_15_gram21_right_eq : splitChild? row12076Orientation.signs box12076_15_gram17_right 0 0 6 10 (-93662767970399) true = box12076_15_gram21_right := by decide +kernel

private def box12076_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram21_left.bind (run row12076Orientation.signs 25 0x619861a791a4a19491726172a13297a672a69286a37697838273213087ba76ba32a897b6b9a693a672a6a986a37682a5a263))).map Grid.toRows)
private def box12076_15_gram22_run0 : Option (Grid 12) := box12076_15_gram22_run0Rows.map Grid.ofRows
private theorem box12076_15_gram22_run0_eq : (box12076_15_gram21_left.bind (run row12076Orientation.signs 25 0x619861a791a4a19491726172a13297a672a69286a37697838273213087ba76ba32a897b6b9a693a672a6a986a37682a5a263)) = box12076_15_gram22_run0 := by decide +kernel

private theorem box12076_15_gram22_run : box12076_15_gram21_left.bind (run row12076Orientation.signs 25 0x619861a791a4a19491726172a13297a672a69286a37697838273213087ba76ba32a897b6b9a693a672a6a986a37682a5a263) = box12076_15_gram22_run0 :=
  box12076_15_gram22_run0_eq

def box12076_15_gram22 : Tree 12 := .close 25 0x619861a791a4a19491726172a13297a672a69286a37697838273213087ba76ba32a897b6b9a693a672a6a986a37682a5a263
private theorem box12076_15_gram22_checked : box12076_15_gram22.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box12076_15_gram22_run (by decide +kernel)

private def box12076_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram21_right.bind (run row12076Orientation.signs 12 0x61a761a4a1949172617297a672a676ba64a997b6b9a6a986))).map Grid.toRows)
private def box12076_15_gram23_run0 : Option (Grid 12) := box12076_15_gram23_run0Rows.map Grid.ofRows
private theorem box12076_15_gram23_run0_eq : (box12076_15_gram21_right.bind (run row12076Orientation.signs 12 0x61a761a4a1949172617297a672a676ba64a997b6b9a6a986)) = box12076_15_gram23_run0 := by decide +kernel

private theorem box12076_15_gram23_run : box12076_15_gram21_right.bind (run row12076Orientation.signs 12 0x61a761a4a1949172617297a672a676ba64a997b6b9a6a986) = box12076_15_gram23_run0 :=
  box12076_15_gram23_run0_eq

def box12076_15_gram23 : Tree 12 := .close 12 0x61a761a4a1949172617297a672a676ba64a997b6b9a6a986
private theorem box12076_15_gram23_checked : box12076_15_gram23.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box12076_15_gram23_run (by decide +kernel)

def box12076_15_gram21 : Tree 12 := .split 0 0x0 6 10 (-93662767970399) box12076_15_gram22 box12076_15_gram23
private theorem box12076_15_gram21_checked : box12076_15_gram21.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box12076_15_gram21_run box12076_15_gram21_left_eq box12076_15_gram21_right_eq box12076_15_gram22_checked box12076_15_gram23_checked

def box12076_15_gram17 : Tree 12 := .split 1 0x76ba 8 10 (-65455219934243) box12076_15_gram18 box12076_15_gram21
private theorem box12076_15_gram17_checked : box12076_15_gram17.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box12076_15_gram17_run box12076_15_gram17_left_eq box12076_15_gram17_right_eq box12076_15_gram18_checked box12076_15_gram21_checked

private theorem box12076_15_gram24_run : box12076_15_gram16_right.bind (run row12076Orientation.signs 0 0x0) = box12076_15_gram16_right :=
  run_from_zero row12076Orientation.signs 0 box12076_15_gram16_right

private def box12076_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram16_right 0 0 8 10 (-65455219934243) false).map Grid.toRows)
private def box12076_15_gram24_left : Option (Grid 12) := box12076_15_gram24_leftRows.map Grid.ofRows
private theorem box12076_15_gram24_left_eq : splitChild? row12076Orientation.signs box12076_15_gram16_right 0 0 8 10 (-65455219934243) false = box12076_15_gram24_left := by decide +kernel

private def box12076_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram16_right 0 0 8 10 (-65455219934243) true).map Grid.toRows)
private def box12076_15_gram24_right : Option (Grid 12) := box12076_15_gram24_rightRows.map Grid.ofRows
private theorem box12076_15_gram24_right_eq : splitChild? row12076Orientation.signs box12076_15_gram16_right 0 0 8 10 (-65455219934243) true = box12076_15_gram24_right := by decide +kernel

private def box12076_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram24_left.bind (run row12076Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12076_15_gram25_run0 : Option (Grid 12) := box12076_15_gram25_run0Rows.map Grid.ofRows
private theorem box12076_15_gram25_run0_eq : (box12076_15_gram24_left.bind (run row12076Orientation.signs 1 0x87ba)) = box12076_15_gram25_run0 := by decide +kernel

private theorem box12076_15_gram25_run : box12076_15_gram24_left.bind (run row12076Orientation.signs 1 0x87ba) = box12076_15_gram25_run0 :=
  box12076_15_gram25_run0_eq

private def box12076_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram25_run0 0 0 6 10 (-51138503959201) false).map Grid.toRows)
private def box12076_15_gram25_left : Option (Grid 12) := box12076_15_gram25_leftRows.map Grid.ofRows
private theorem box12076_15_gram25_left_eq : splitChild? row12076Orientation.signs box12076_15_gram25_run0 0 0 6 10 (-51138503959201) false = box12076_15_gram25_left := by decide +kernel

private def box12076_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram25_run0 0 0 6 10 (-51138503959201) true).map Grid.toRows)
private def box12076_15_gram25_right : Option (Grid 12) := box12076_15_gram25_rightRows.map Grid.ofRows
private theorem box12076_15_gram25_right_eq : splitChild? row12076Orientation.signs box12076_15_gram25_run0 0 0 6 10 (-51138503959201) true = box12076_15_gram25_right := by decide +kernel

private def box12076_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram25_left.bind (run row12076Orientation.signs 10 0x9783617287a693a672a6a376437676ba64a9a986))).map Grid.toRows)
private def box12076_15_gram26_run0 : Option (Grid 12) := box12076_15_gram26_run0Rows.map Grid.ofRows
private theorem box12076_15_gram26_run0_eq : (box12076_15_gram25_left.bind (run row12076Orientation.signs 10 0x9783617287a693a672a6a376437676ba64a9a986)) = box12076_15_gram26_run0 := by decide +kernel

private theorem box12076_15_gram26_run : box12076_15_gram25_left.bind (run row12076Orientation.signs 10 0x9783617287a693a672a6a376437676ba64a9a986) = box12076_15_gram26_run0 :=
  box12076_15_gram26_run0_eq

private def box12076_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram26_run0 0 0 8 10 (-83244643924563) false).map Grid.toRows)
private def box12076_15_gram26_left : Option (Grid 12) := box12076_15_gram26_leftRows.map Grid.ofRows
private theorem box12076_15_gram26_left_eq : splitChild? row12076Orientation.signs box12076_15_gram26_run0 0 0 8 10 (-83244643924563) false = box12076_15_gram26_left := by decide +kernel

private def box12076_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram26_run0 0 0 8 10 (-83244643924563) true).map Grid.toRows)
private def box12076_15_gram26_right : Option (Grid 12) := box12076_15_gram26_rightRows.map Grid.ofRows
private theorem box12076_15_gram26_right_eq : splitChild? row12076Orientation.signs box12076_15_gram26_run0 0 0 8 10 (-83244643924563) true = box12076_15_gram26_right := by decide +kernel

private def box12076_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram26_left.bind (run row12076Orientation.signs 22 0x97629732763272919271972121303210219772a6a285917497837263917287ba63a897a687a693a682a6a986))).map Grid.toRows)
private def box12076_15_gram27_run0 : Option (Grid 12) := box12076_15_gram27_run0Rows.map Grid.ofRows
private theorem box12076_15_gram27_run0_eq : (box12076_15_gram26_left.bind (run row12076Orientation.signs 22 0x97629732763272919271972121303210219772a6a285917497837263917287ba63a897a687a693a682a6a986)) = box12076_15_gram27_run0 := by decide +kernel

private theorem box12076_15_gram27_run : box12076_15_gram26_left.bind (run row12076Orientation.signs 22 0x97629732763272919271972121303210219772a6a285917497837263917287ba63a897a687a693a682a6a986) = box12076_15_gram27_run0 :=
  box12076_15_gram27_run0_eq

def box12076_15_gram27 : Tree 12 := .close 22 0x97629732763272919271972121303210219772a6a285917497837263917287ba63a897a687a693a682a6a986
private theorem box12076_15_gram27_checked : box12076_15_gram27.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box12076_15_gram27_run (by decide +kernel)

private def box12076_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram26_right.bind (run row12076Orientation.signs 32 0xa19691a4a1946174a96491726172647172302130321061a9219771a6a17691a461a4a194706491724031431043a6a17661a497834031431087ba64a9b8a697a6a9864031))).map Grid.toRows)
private def box12076_15_gram28_run0 : Option (Grid 12) := box12076_15_gram28_run0Rows.map Grid.ofRows
private theorem box12076_15_gram28_run0_eq : (box12076_15_gram26_right.bind (run row12076Orientation.signs 32 0xa19691a4a1946174a96491726172647172302130321061a9219771a6a17691a461a4a194706491724031431043a6a17661a497834031431087ba64a9b8a697a6a9864031)) = box12076_15_gram28_run0 := by decide +kernel

private def box12076_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram28_run0.bind (run row12076Orientation.signs 2 0xa19691a4))).map Grid.toRows)
private def box12076_15_gram28_run32 : Option (Grid 12) := box12076_15_gram28_run32Rows.map Grid.ofRows
private theorem box12076_15_gram28_run32_eq : (box12076_15_gram28_run0.bind (run row12076Orientation.signs 2 0xa19691a4)) = box12076_15_gram28_run32 := by decide +kernel

private theorem box12076_15_gram28_run : box12076_15_gram26_right.bind (run row12076Orientation.signs 34 0xa19691a4a1946174a96491726172647172302130321061a9219771a6a17691a461a4a194706491724031431043a6a17661a497834031431087ba64a9b8a697a6a9864031) = box12076_15_gram28_run32 :=
  run_from_eq row12076Orientation.signs 32 2 0xa19691a4a1946174a96491726172647172302130321061a9219771a6a17691a461a4a194706491724031431043a6a17661a497834031431087ba64a9b8a697a6a9864031 box12076_15_gram28_run0_eq (box12076_15_gram28_run32_eq)

def box12076_15_gram28 : Tree 12 := .close 34 0xa19691a4a1946174a96491726172647172302130321061a9219771a6a17691a461a4a194706491724031431043a6a17661a497834031431087ba64a9b8a697a6a9864031
private theorem box12076_15_gram28_checked : box12076_15_gram28.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box12076_15_gram28_run (by decide +kernel)

def box12076_15_gram26 : Tree 12 := .split 10 0x9783617287a693a672a6a376437676ba64a9a986 8 10 (-83244643924563) box12076_15_gram27 box12076_15_gram28
private theorem box12076_15_gram26_checked : box12076_15_gram26.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box12076_15_gram26_run box12076_15_gram26_left_eq box12076_15_gram26_right_eq box12076_15_gram27_checked box12076_15_gram28_checked

private theorem box12076_15_gram29_run : box12076_15_gram25_right.bind (run row12076Orientation.signs 0 0x0) = box12076_15_gram25_right :=
  run_from_zero row12076Orientation.signs 0 box12076_15_gram25_right

private def box12076_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram25_right 0 0 8 10 (-83244643924563) false).map Grid.toRows)
private def box12076_15_gram29_left : Option (Grid 12) := box12076_15_gram29_leftRows.map Grid.ofRows
private theorem box12076_15_gram29_left_eq : splitChild? row12076Orientation.signs box12076_15_gram25_right 0 0 8 10 (-83244643924563) false = box12076_15_gram29_left := by decide +kernel

private def box12076_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram25_right 0 0 8 10 (-83244643924563) true).map Grid.toRows)
private def box12076_15_gram29_right : Option (Grid 12) := box12076_15_gram29_rightRows.map Grid.ofRows
private theorem box12076_15_gram29_right_eq : splitChild? row12076Orientation.signs box12076_15_gram25_right 0 0 8 10 (-83244643924563) true = box12076_15_gram29_right := by decide +kernel

private def box12076_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram29_left.bind (run row12076Orientation.signs 3 0x61a464a9a986))).map Grid.toRows)
private def box12076_15_gram30_run0 : Option (Grid 12) := box12076_15_gram30_run0Rows.map Grid.ofRows
private theorem box12076_15_gram30_run0_eq : (box12076_15_gram29_left.bind (run row12076Orientation.signs 3 0x61a464a9a986)) = box12076_15_gram30_run0 := by decide +kernel

private theorem box12076_15_gram30_run : box12076_15_gram29_left.bind (run row12076Orientation.signs 3 0x61a464a9a986) = box12076_15_gram30_run0 :=
  box12076_15_gram30_run0_eq

private def box12076_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram30_run0 0 0 6 10 (-40507437956402) false).map Grid.toRows)
private def box12076_15_gram30_left : Option (Grid 12) := box12076_15_gram30_leftRows.map Grid.ofRows
private theorem box12076_15_gram30_left_eq : splitChild? row12076Orientation.signs box12076_15_gram30_run0 0 0 6 10 (-40507437956402) false = box12076_15_gram30_left := by decide +kernel

private def box12076_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram30_run0 0 0 6 10 (-40507437956402) true).map Grid.toRows)
private def box12076_15_gram30_right : Option (Grid 12) := box12076_15_gram30_rightRows.map Grid.ofRows
private theorem box12076_15_gram30_right_eq : splitChild? row12076Orientation.signs box12076_15_gram30_run0 0 0 6 10 (-40507437956402) true = box12076_15_gram30_right := by decide +kernel

private def box12076_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram30_left.bind (run row12076Orientation.signs 17 0x619491746174617221303210219797a674a672a6a285726397ba76ba64a982a6a986))).map Grid.toRows)
private def box12076_15_gram31_run0 : Option (Grid 12) := box12076_15_gram31_run0Rows.map Grid.ofRows
private theorem box12076_15_gram31_run0_eq : (box12076_15_gram30_left.bind (run row12076Orientation.signs 17 0x619491746174617221303210219797a674a672a6a285726397ba76ba64a982a6a986)) = box12076_15_gram31_run0 := by decide +kernel

private theorem box12076_15_gram31_run : box12076_15_gram30_left.bind (run row12076Orientation.signs 17 0x619491746174617221303210219797a674a672a6a285726397ba76ba64a982a6a986) = box12076_15_gram31_run0 :=
  box12076_15_gram31_run0_eq

def box12076_15_gram31 : Tree 12 := .close 17 0x619491746174617221303210219797a674a672a6a285726397ba76ba64a982a6a986
private theorem box12076_15_gram31_checked : box12076_15_gram31.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box12076_15_gram31_run (by decide +kernel)

private def box12076_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram30_right.bind (run row12076Orientation.signs 12 0xa9646471746161a961a791a661a4a164617376ba64a9a986))).map Grid.toRows)
private def box12076_15_gram32_run0 : Option (Grid 12) := box12076_15_gram32_run0Rows.map Grid.ofRows
private theorem box12076_15_gram32_run0_eq : (box12076_15_gram30_right.bind (run row12076Orientation.signs 12 0xa9646471746161a961a791a661a4a164617376ba64a9a986)) = box12076_15_gram32_run0 := by decide +kernel

private theorem box12076_15_gram32_run : box12076_15_gram30_right.bind (run row12076Orientation.signs 12 0xa9646471746161a961a791a661a4a164617376ba64a9a986) = box12076_15_gram32_run0 :=
  box12076_15_gram32_run0_eq

def box12076_15_gram32 : Tree 12 := .close 12 0xa9646471746161a961a791a661a4a164617376ba64a9a986
private theorem box12076_15_gram32_checked : box12076_15_gram32.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box12076_15_gram32_run (by decide +kernel)

def box12076_15_gram30 : Tree 12 := .split 3 0x61a464a9a986 6 10 (-40507437956402) box12076_15_gram31 box12076_15_gram32
private theorem box12076_15_gram30_checked : box12076_15_gram30.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box12076_15_gram30_run box12076_15_gram30_left_eq box12076_15_gram30_right_eq box12076_15_gram31_checked box12076_15_gram32_checked

private def box12076_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram29_right.bind (run row12076Orientation.signs 3 0x61a464a9a986))).map Grid.toRows)
private def box12076_15_gram33_run0 : Option (Grid 12) := box12076_15_gram33_run0Rows.map Grid.ofRows
private theorem box12076_15_gram33_run0_eq : (box12076_15_gram29_right.bind (run row12076Orientation.signs 3 0x61a464a9a986)) = box12076_15_gram33_run0 := by decide +kernel

private theorem box12076_15_gram33_run : box12076_15_gram29_right.bind (run row12076Orientation.signs 3 0x61a464a9a986) = box12076_15_gram33_run0 :=
  box12076_15_gram33_run0_eq

private def box12076_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram33_run0 0 0 6 10 (-40507437956402) false).map Grid.toRows)
private def box12076_15_gram33_left : Option (Grid 12) := box12076_15_gram33_leftRows.map Grid.ofRows
private theorem box12076_15_gram33_left_eq : splitChild? row12076Orientation.signs box12076_15_gram33_run0 0 0 6 10 (-40507437956402) false = box12076_15_gram33_left := by decide +kernel

private def box12076_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram33_run0 0 0 6 10 (-40507437956402) true).map Grid.toRows)
private def box12076_15_gram33_right : Option (Grid 12) := box12076_15_gram33_rightRows.map Grid.ofRows
private theorem box12076_15_gram33_right_eq : splitChild? row12076Orientation.signs box12076_15_gram33_run0 0 0 6 10 (-40507437956402) true = box12076_15_gram33_right := by decide +kernel

private def box12076_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram33_left.bind (run row12076Orientation.signs 8 0x643161a7437661a4a16476ba64a9a986))).map Grid.toRows)
private def box12076_15_gram34_run0 : Option (Grid 12) := box12076_15_gram34_run0Rows.map Grid.ofRows
private theorem box12076_15_gram34_run0_eq : (box12076_15_gram33_left.bind (run row12076Orientation.signs 8 0x643161a7437661a4a16476ba64a9a986)) = box12076_15_gram34_run0 := by decide +kernel

private theorem box12076_15_gram34_run : box12076_15_gram33_left.bind (run row12076Orientation.signs 8 0x643161a7437661a4a16476ba64a9a986) = box12076_15_gram34_run0 :=
  box12076_15_gram34_run0_eq

def box12076_15_gram34 : Tree 12 := .close 8 0x643161a7437661a4a16476ba64a9a986
private theorem box12076_15_gram34_checked : box12076_15_gram34.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box12076_15_gram34_run (by decide +kernel)

private def box12076_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram33_right.bind (run row12076Orientation.signs 11 0x8743436161a784a661a4a164617387ba76ba64a9a986))).map Grid.toRows)
private def box12076_15_gram35_run0 : Option (Grid 12) := box12076_15_gram35_run0Rows.map Grid.ofRows
private theorem box12076_15_gram35_run0_eq : (box12076_15_gram33_right.bind (run row12076Orientation.signs 11 0x8743436161a784a661a4a164617387ba76ba64a9a986)) = box12076_15_gram35_run0 := by decide +kernel

private theorem box12076_15_gram35_run : box12076_15_gram33_right.bind (run row12076Orientation.signs 11 0x8743436161a784a661a4a164617387ba76ba64a9a986) = box12076_15_gram35_run0 :=
  box12076_15_gram35_run0_eq

def box12076_15_gram35 : Tree 12 := .close 11 0x8743436161a784a661a4a164617387ba76ba64a9a986
private theorem box12076_15_gram35_checked : box12076_15_gram35.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box12076_15_gram35_run (by decide +kernel)

def box12076_15_gram33 : Tree 12 := .split 3 0x61a464a9a986 6 10 (-40507437956402) box12076_15_gram34 box12076_15_gram35
private theorem box12076_15_gram33_checked : box12076_15_gram33.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box12076_15_gram33_run box12076_15_gram33_left_eq box12076_15_gram33_right_eq box12076_15_gram34_checked box12076_15_gram35_checked

def box12076_15_gram29 : Tree 12 := .split 0 0x0 8 10 (-83244643924563) box12076_15_gram30 box12076_15_gram33
private theorem box12076_15_gram29_checked : box12076_15_gram29.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box12076_15_gram29_run box12076_15_gram29_left_eq box12076_15_gram29_right_eq box12076_15_gram30_checked box12076_15_gram33_checked

def box12076_15_gram25 : Tree 12 := .split 1 0x87ba 6 10 (-51138503959201) box12076_15_gram26 box12076_15_gram29
private theorem box12076_15_gram25_checked : box12076_15_gram25.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box12076_15_gram25_run box12076_15_gram25_left_eq box12076_15_gram25_right_eq box12076_15_gram26_checked box12076_15_gram29_checked

private def box12076_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram24_right.bind (run row12076Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12076_15_gram36_run0 : Option (Grid 12) := box12076_15_gram36_run0Rows.map Grid.ofRows
private theorem box12076_15_gram36_run0_eq : (box12076_15_gram24_right.bind (run row12076Orientation.signs 1 0x87ba)) = box12076_15_gram36_run0 := by decide +kernel

private theorem box12076_15_gram36_run : box12076_15_gram24_right.bind (run row12076Orientation.signs 1 0x87ba) = box12076_15_gram36_run0 :=
  box12076_15_gram36_run0_eq

private def box12076_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram36_run0 0 0 6 10 (-51138503959201) false).map Grid.toRows)
private def box12076_15_gram36_left : Option (Grid 12) := box12076_15_gram36_leftRows.map Grid.ofRows
private theorem box12076_15_gram36_left_eq : splitChild? row12076Orientation.signs box12076_15_gram36_run0 0 0 6 10 (-51138503959201) false = box12076_15_gram36_left := by decide +kernel

private def box12076_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram36_run0 0 0 6 10 (-51138503959201) true).map Grid.toRows)
private def box12076_15_gram36_right : Option (Grid 12) := box12076_15_gram36_rightRows.map Grid.ofRows
private theorem box12076_15_gram36_right_eq : splitChild? row12076Orientation.signs box12076_15_gram36_run0 0 0 6 10 (-51138503959201) true = box12076_15_gram36_right := by decide +kernel

private def box12076_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram36_left.bind (run row12076Orientation.signs 24 0x762172302130321061a7219771a691a461a4a194706491726172403197a643a672a6a376a17661a497ba76ba64a9a986))).map Grid.toRows)
private def box12076_15_gram37_run0 : Option (Grid 12) := box12076_15_gram37_run0Rows.map Grid.ofRows
private theorem box12076_15_gram37_run0_eq : (box12076_15_gram36_left.bind (run row12076Orientation.signs 24 0x762172302130321061a7219771a691a461a4a194706491726172403197a643a672a6a376a17661a497ba76ba64a9a986)) = box12076_15_gram37_run0 := by decide +kernel

private theorem box12076_15_gram37_run : box12076_15_gram36_left.bind (run row12076Orientation.signs 24 0x762172302130321061a7219771a691a461a4a194706491726172403197a643a672a6a376a17661a497ba76ba64a9a986) = box12076_15_gram37_run0 :=
  box12076_15_gram37_run0_eq

def box12076_15_gram37 : Tree 12 := .close 24 0x762172302130321061a7219771a691a461a4a194706491726172403197a643a672a6a376a17661a497ba76ba64a9a986
private theorem box12076_15_gram37_checked : box12076_15_gram37.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box12076_15_gram37_run (by decide +kernel)

private def box12076_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram36_right.bind (run row12076Orientation.signs 4 0xb89691a4b9a6a986))).map Grid.toRows)
private def box12076_15_gram38_run0 : Option (Grid 12) := box12076_15_gram38_run0Rows.map Grid.ofRows
private theorem box12076_15_gram38_run0_eq : (box12076_15_gram36_right.bind (run row12076Orientation.signs 4 0xb89691a4b9a6a986)) = box12076_15_gram38_run0 := by decide +kernel

private theorem box12076_15_gram38_run : box12076_15_gram36_right.bind (run row12076Orientation.signs 4 0xb89691a4b9a6a986) = box12076_15_gram38_run0 :=
  box12076_15_gram38_run0_eq

private def box12076_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram38_run0 0 0 8 10 (-47665795943923) false).map Grid.toRows)
private def box12076_15_gram38_left : Option (Grid 12) := box12076_15_gram38_leftRows.map Grid.ofRows
private theorem box12076_15_gram38_left_eq : splitChild? row12076Orientation.signs box12076_15_gram38_run0 0 0 8 10 (-47665795943923) false = box12076_15_gram38_left := by decide +kernel

private def box12076_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_15_gram38_run0 0 0 8 10 (-47665795943923) true).map Grid.toRows)
private def box12076_15_gram38_right : Option (Grid 12) := box12076_15_gram38_rightRows.map Grid.ofRows
private theorem box12076_15_gram38_right_eq : splitChild? row12076Orientation.signs box12076_15_gram38_run0 0 0 8 10 (-47665795943923) true = box12076_15_gram38_right := by decide +kernel

private def box12076_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram38_left.bind (run row12076Orientation.signs 20 0xa68484736471436161a7a194917243a67295726376a875a863a8a38784a661a497ba87ba64a9a986))).map Grid.toRows)
private def box12076_15_gram39_run0 : Option (Grid 12) := box12076_15_gram39_run0Rows.map Grid.ofRows
private theorem box12076_15_gram39_run0_eq : (box12076_15_gram38_left.bind (run row12076Orientation.signs 20 0xa68484736471436161a7a194917243a67295726376a875a863a8a38784a661a497ba87ba64a9a986)) = box12076_15_gram39_run0 := by decide +kernel

private theorem box12076_15_gram39_run : box12076_15_gram38_left.bind (run row12076Orientation.signs 20 0xa68484736471436161a7a194917243a67295726376a875a863a8a38784a661a497ba87ba64a9a986) = box12076_15_gram39_run0 :=
  box12076_15_gram39_run0_eq

def box12076_15_gram39 : Tree 12 := .close 20 0xa68484736471436161a7a194917243a67295726376a875a863a8a38784a661a497ba87ba64a9a986
private theorem box12076_15_gram39_checked : box12076_15_gram39.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box12076_15_gram39_run (by decide +kernel)

private def box12076_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_15_gram38_right.bind (run row12076Orientation.signs 16 0x61a76197a194619491749172213097ba64a976a872a832a8b9a6a986a28682a5))).map Grid.toRows)
private def box12076_15_gram40_run0 : Option (Grid 12) := box12076_15_gram40_run0Rows.map Grid.ofRows
private theorem box12076_15_gram40_run0_eq : (box12076_15_gram38_right.bind (run row12076Orientation.signs 16 0x61a76197a194619491749172213097ba64a976a872a832a8b9a6a986a28682a5)) = box12076_15_gram40_run0 := by decide +kernel

private theorem box12076_15_gram40_run : box12076_15_gram38_right.bind (run row12076Orientation.signs 16 0x61a76197a194619491749172213097ba64a976a872a832a8b9a6a986a28682a5) = box12076_15_gram40_run0 :=
  box12076_15_gram40_run0_eq

def box12076_15_gram40 : Tree 12 := .close 16 0x61a76197a194619491749172213097ba64a976a872a832a8b9a6a986a28682a5
private theorem box12076_15_gram40_checked : box12076_15_gram40.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box12076_15_gram40_run (by decide +kernel)

def box12076_15_gram38 : Tree 12 := .split 4 0xb89691a4b9a6a986 8 10 (-47665795943923) box12076_15_gram39 box12076_15_gram40
private theorem box12076_15_gram38_checked : box12076_15_gram38.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box12076_15_gram38_run box12076_15_gram38_left_eq box12076_15_gram38_right_eq box12076_15_gram39_checked box12076_15_gram40_checked

def box12076_15_gram36 : Tree 12 := .split 1 0x87ba 6 10 (-51138503959201) box12076_15_gram37 box12076_15_gram38
private theorem box12076_15_gram36_checked : box12076_15_gram36.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box12076_15_gram36_run box12076_15_gram36_left_eq box12076_15_gram36_right_eq box12076_15_gram37_checked box12076_15_gram38_checked

def box12076_15_gram24 : Tree 12 := .split 0 0x0 8 10 (-65455219934243) box12076_15_gram25 box12076_15_gram36
private theorem box12076_15_gram24_checked : box12076_15_gram24.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box12076_15_gram24_run box12076_15_gram24_left_eq box12076_15_gram24_right_eq box12076_15_gram25_checked box12076_15_gram36_checked

def box12076_15_gram16 : Tree 12 := .split 0 0x0 6 10 (-72400635964800) box12076_15_gram17 box12076_15_gram24
private theorem box12076_15_gram16_checked : box12076_15_gram16.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12076_15_gram16_run box12076_15_gram16_left_eq box12076_15_gram16_right_eq box12076_15_gram17_checked box12076_15_gram24_checked

def box12076_15_gram2 : Tree 12 := .split 0 0x0 8 10 (-101034067914883) box12076_15_gram3 box12076_15_gram16
private theorem box12076_15_gram2_checked : box12076_15_gram2.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12076_15_gram2_run box12076_15_gram2_left_eq box12076_15_gram2_right_eq box12076_15_gram3_checked box12076_15_gram16_checked

def box12076_15_gram0 : Tree 12 := .split 11 0x2130a3b7603232606130a174a2637263603243713260 6 10 (-114924899975997) box12076_15_gram1 box12076_15_gram2
private theorem box12076_15_gram0_checked : box12076_15_gram0.checkToFrom row12076Orientation.signs (fun _ => false) box12076_15_start = true :=
  Tree.checkToFrom_split_eq box12076_15_gram0_run box12076_15_gram0_left_eq box12076_15_gram0_right_eq box12076_15_gram1_checked box12076_15_gram2_checked

def box12076_15 : CoherenceTree 12 := .box box12076_15_gram0

theorem box12076_15_checked : box12076_15.withAngles row12076Pattern row12076Orientation.signs row12076Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12076Pattern) (s := row12076Orientation.signs) (cuts := row12076Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12076_15_gram0)
    box12076_15_start_eq box12076_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
