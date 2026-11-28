module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30308_5_start : Option (Grid 12) := box30308_5_startRows.map Grid.ofRows
private theorem box30308_5_start_eq : (some (angleStart row30308Pattern row30308Cuts (205635062673177, 206004498580110))) = box30308_5_start := by decide +kernel

private def box30308_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_start.bind (run row30308Orientation.signs 5 0xb194a27691a487536572))).map Grid.toRows)
private def box30308_5_gram0_run0 : Option (Grid 12) := box30308_5_gram0_run0Rows.map Grid.ofRows
private theorem box30308_5_gram0_run0_eq : (box30308_5_start.bind (run row30308Orientation.signs 5 0xb194a27691a487536572)) = box30308_5_gram0_run0 := by decide +kernel

private theorem box30308_5_gram0_run : box30308_5_start.bind (run row30308Orientation.signs 5 0xb194a27691a487536572) = box30308_5_gram0_run0 :=
  box30308_5_gram0_run0_eq

private def box30308_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram0_run0 0 0 7 11 (111810604827335) false).map Grid.toRows)
private def box30308_5_gram0_left : Option (Grid 12) := box30308_5_gram0_leftRows.map Grid.ofRows
private theorem box30308_5_gram0_left_eq : splitChild? row30308Orientation.signs box30308_5_gram0_run0 0 0 7 11 (111810604827335) false = box30308_5_gram0_left := by decide +kernel

private def box30308_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram0_run0 0 0 7 11 (111810604827335) true).map Grid.toRows)
private def box30308_5_gram0_right : Option (Grid 12) := box30308_5_gram0_rightRows.map Grid.ofRows
private theorem box30308_5_gram0_right_eq : splitChild? row30308Orientation.signs box30308_5_gram0_run0 0 0 7 11 (111810604827335) true = box30308_5_gram0_right := by decide +kernel

private def box30308_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram0_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_5_gram1_run0 : Option (Grid 12) := box30308_5_gram1_run0Rows.map Grid.ofRows
private theorem box30308_5_gram1_run0_eq : (box30308_5_gram0_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_5_gram1_run0 := by decide +kernel

private theorem box30308_5_gram1_run : box30308_5_gram0_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_5_gram1_run0 :=
  box30308_5_gram1_run0_eq

private def box30308_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram1_run0 0 0 10 11 (114756288986714) false).map Grid.toRows)
private def box30308_5_gram1_left : Option (Grid 12) := box30308_5_gram1_leftRows.map Grid.ofRows
private theorem box30308_5_gram1_left_eq : splitChild? row30308Orientation.signs box30308_5_gram1_run0 0 0 10 11 (114756288986714) false = box30308_5_gram1_left := by decide +kernel

private def box30308_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram1_run0 0 0 10 11 (114756288986714) true).map Grid.toRows)
private def box30308_5_gram1_right : Option (Grid 12) := box30308_5_gram1_rightRows.map Grid.ofRows
private theorem box30308_5_gram1_right_eq : splitChild? row30308Orientation.signs box30308_5_gram1_run0 0 0 10 11 (114756288986714) true = box30308_5_gram1_right := by decide +kernel

private def box30308_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram1_left.bind (run row30308Orientation.signs 3 0xa3b8b4a8b1a8))).map Grid.toRows)
private def box30308_5_gram2_run0 : Option (Grid 12) := box30308_5_gram2_run0Rows.map Grid.ofRows
private theorem box30308_5_gram2_run0_eq : (box30308_5_gram1_left.bind (run row30308Orientation.signs 3 0xa3b8b4a8b1a8)) = box30308_5_gram2_run0 := by decide +kernel

private theorem box30308_5_gram2_run : box30308_5_gram1_left.bind (run row30308Orientation.signs 3 0xa3b8b4a8b1a8) = box30308_5_gram2_run0 :=
  box30308_5_gram2_run0_eq

private def box30308_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram2_run0 0 0 7 11 (65397079532510) false).map Grid.toRows)
private def box30308_5_gram2_left : Option (Grid 12) := box30308_5_gram2_leftRows.map Grid.ofRows
private theorem box30308_5_gram2_left_eq : splitChild? row30308Orientation.signs box30308_5_gram2_run0 0 0 7 11 (65397079532510) false = box30308_5_gram2_left := by decide +kernel

private def box30308_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram2_run0 0 0 7 11 (65397079532510) true).map Grid.toRows)
private def box30308_5_gram2_right : Option (Grid 12) := box30308_5_gram2_rightRows.map Grid.ofRows
private theorem box30308_5_gram2_right_eq : splitChild? row30308Orientation.signs box30308_5_gram2_run0 0 0 7 11 (65397079532510) true = box30308_5_gram2_right := by decide +kernel

private def box30308_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram2_left.bind (run row30308Orientation.signs 5 0x927696b793b732b7b276))).map Grid.toRows)
private def box30308_5_gram3_run0 : Option (Grid 12) := box30308_5_gram3_run0Rows.map Grid.ofRows
private theorem box30308_5_gram3_run0_eq : (box30308_5_gram2_left.bind (run row30308Orientation.signs 5 0x927696b793b732b7b276)) = box30308_5_gram3_run0 := by decide +kernel

private theorem box30308_5_gram3_run : box30308_5_gram2_left.bind (run row30308Orientation.signs 5 0x927696b793b732b7b276) = box30308_5_gram3_run0 :=
  box30308_5_gram3_run0_eq

private def box30308_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram3_run0 0 0 10 11 (69132184190016) false).map Grid.toRows)
private def box30308_5_gram3_left : Option (Grid 12) := box30308_5_gram3_leftRows.map Grid.ofRows
private theorem box30308_5_gram3_left_eq : splitChild? row30308Orientation.signs box30308_5_gram3_run0 0 0 10 11 (69132184190016) false = box30308_5_gram3_left := by decide +kernel

private def box30308_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram3_run0 0 0 10 11 (69132184190016) true).map Grid.toRows)
private def box30308_5_gram3_right : Option (Grid 12) := box30308_5_gram3_rightRows.map Grid.ofRows
private theorem box30308_5_gram3_right_eq : splitChild? row30308Orientation.signs box30308_5_gram3_run0 0 0 10 11 (69132184190016) true = box30308_5_gram3_right := by decide +kernel

private def box30308_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram3_left.bind (run row30308Orientation.signs 6 0x43baa4b943b9b4a9a3b8b4a8))).map Grid.toRows)
private def box30308_5_gram4_run0 : Option (Grid 12) := box30308_5_gram4_run0Rows.map Grid.ofRows
private theorem box30308_5_gram4_run0_eq : (box30308_5_gram3_left.bind (run row30308Orientation.signs 6 0x43baa4b943b9b4a9a3b8b4a8)) = box30308_5_gram4_run0 := by decide +kernel

private theorem box30308_5_gram4_run : box30308_5_gram3_left.bind (run row30308Orientation.signs 6 0x43baa4b943b9b4a9a3b8b4a8) = box30308_5_gram4_run0 :=
  box30308_5_gram4_run0_eq

def box30308_5_gram4 : Tree 12 := .close 6 0x43baa4b943b9b4a9a3b8b4a8
private theorem box30308_5_gram4_checked : box30308_5_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box30308_5_gram4_run (by decide +kernel)

private def box30308_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram3_right.bind (run row30308Orientation.signs 20 0x72b442b3b4937483427374b293a143a1a34142303120321043ba31ba21ba43b942b9b4a9a3b7a2b7))).map Grid.toRows)
private def box30308_5_gram5_run0 : Option (Grid 12) := box30308_5_gram5_run0Rows.map Grid.ofRows
private theorem box30308_5_gram5_run0_eq : (box30308_5_gram3_right.bind (run row30308Orientation.signs 20 0x72b442b3b4937483427374b293a143a1a34142303120321043ba31ba21ba43b942b9b4a9a3b7a2b7)) = box30308_5_gram5_run0 := by decide +kernel

private theorem box30308_5_gram5_run : box30308_5_gram3_right.bind (run row30308Orientation.signs 20 0x72b442b3b4937483427374b293a143a1a34142303120321043ba31ba21ba43b942b9b4a9a3b7a2b7) = box30308_5_gram5_run0 :=
  box30308_5_gram5_run0_eq

def box30308_5_gram5 : Tree 12 := .close 20 0x72b442b3b4937483427374b293a143a1a34142303120321043ba31ba21ba43b942b9b4a9a3b7a2b7
private theorem box30308_5_gram5_checked : box30308_5_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box30308_5_gram5_run (by decide +kernel)

def box30308_5_gram3 : Tree 12 := .split 5 0x927696b793b732b7b276 10 11 (69132184190016) box30308_5_gram4 box30308_5_gram5
private theorem box30308_5_gram3_checked : box30308_5_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box30308_5_gram3_run box30308_5_gram3_left_eq box30308_5_gram3_right_eq box30308_5_gram4_checked box30308_5_gram5_checked

private def box30308_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram2_right.bind (run row30308Orientation.signs 10 0xb597a397619792767194957374b996b793b7b573))).map Grid.toRows)
private def box30308_5_gram6_run0 : Option (Grid 12) := box30308_5_gram6_run0Rows.map Grid.ofRows
private theorem box30308_5_gram6_run0_eq : (box30308_5_gram2_right.bind (run row30308Orientation.signs 10 0xb597a397619792767194957374b996b793b7b573)) = box30308_5_gram6_run0 := by decide +kernel

private theorem box30308_5_gram6_run : box30308_5_gram2_right.bind (run row30308Orientation.signs 10 0xb597a397619792767194957374b996b793b7b573) = box30308_5_gram6_run0 :=
  box30308_5_gram6_run0_eq

private def box30308_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram6_run0 0 0 10 11 (73928063537997) false).map Grid.toRows)
private def box30308_5_gram6_left : Option (Grid 12) := box30308_5_gram6_leftRows.map Grid.ofRows
private theorem box30308_5_gram6_left_eq : splitChild? row30308Orientation.signs box30308_5_gram6_run0 0 0 10 11 (73928063537997) false = box30308_5_gram6_left := by decide +kernel

private def box30308_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram6_run0 0 0 10 11 (73928063537997) true).map Grid.toRows)
private def box30308_5_gram6_right : Option (Grid 12) := box30308_5_gram6_rightRows.map Grid.ofRows
private theorem box30308_5_gram6_right_eq : splitChild? row30308Orientation.signs box30308_5_gram6_run0 0 0 10 11 (73928063537997) true = box30308_5_gram6_right := by decide +kernel

private def box30308_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram6_left.bind (run row30308Orientation.signs 7 0x43baa4b9a3b943b9b4a9b3a9b4a8))).map Grid.toRows)
private def box30308_5_gram7_run0 : Option (Grid 12) := box30308_5_gram7_run0Rows.map Grid.ofRows
private theorem box30308_5_gram7_run0_eq : (box30308_5_gram6_left.bind (run row30308Orientation.signs 7 0x43baa4b9a3b943b9b4a9b3a9b4a8)) = box30308_5_gram7_run0 := by decide +kernel

private theorem box30308_5_gram7_run : box30308_5_gram6_left.bind (run row30308Orientation.signs 7 0x43baa4b9a3b943b9b4a9b3a9b4a8) = box30308_5_gram7_run0 :=
  box30308_5_gram7_run0_eq

def box30308_5_gram7 : Tree 12 := .close 7 0x43baa4b9a3b943b9b4a9b3a9b4a8
private theorem box30308_5_gram7_checked : box30308_5_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box30308_5_gram7_run (by decide +kernel)

private def box30308_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram6_right.bind (run row30308Orientation.signs 32 0xb3213120321031ba21ba31b7a2b6b1a661a4b274b174617471b3b47264726152425131ba21ba74b9b1a964b854b8b4a6b1a4b4726472425121ba64b854b842b7b194548386ba43ba43b942b9b4a9))).map Grid.toRows)
private def box30308_5_gram8_run0 : Option (Grid 12) := box30308_5_gram8_run0Rows.map Grid.ofRows
private theorem box30308_5_gram8_run0_eq : (box30308_5_gram6_right.bind (run row30308Orientation.signs 32 0xb3213120321031ba21ba31b7a2b6b1a661a4b274b174617471b3b47264726152425131ba21ba74b9b1a964b854b8b4a6b1a4b4726472425121ba64b854b842b7b194548386ba43ba43b942b9b4a9)) = box30308_5_gram8_run0 := by decide +kernel

private def box30308_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram8_run0.bind (run row30308Orientation.signs 7 0xb3213120321031ba21ba31b7a2b6))).map Grid.toRows)
private def box30308_5_gram8_run32 : Option (Grid 12) := box30308_5_gram8_run32Rows.map Grid.ofRows
private theorem box30308_5_gram8_run32_eq : (box30308_5_gram8_run0.bind (run row30308Orientation.signs 7 0xb3213120321031ba21ba31b7a2b6)) = box30308_5_gram8_run32 := by decide +kernel

private theorem box30308_5_gram8_run : box30308_5_gram6_right.bind (run row30308Orientation.signs 39 0xb3213120321031ba21ba31b7a2b6b1a661a4b274b174617471b3b47264726152425131ba21ba74b9b1a964b854b8b4a6b1a4b4726472425121ba64b854b842b7b194548386ba43ba43b942b9b4a9) = box30308_5_gram8_run32 :=
  run_from_eq row30308Orientation.signs 32 7 0xb3213120321031ba21ba31b7a2b6b1a661a4b274b174617471b3b47264726152425131ba21ba74b9b1a964b854b8b4a6b1a4b4726472425121ba64b854b842b7b194548386ba43ba43b942b9b4a9 box30308_5_gram8_run0_eq (box30308_5_gram8_run32_eq)

def box30308_5_gram8 : Tree 12 := .close 39 0xb3213120321031ba21ba31b7a2b6b1a661a4b274b174617471b3b47264726152425131ba21ba74b9b1a964b854b8b4a6b1a4b4726472425121ba64b854b842b7b194548386ba43ba43b942b9b4a9
private theorem box30308_5_gram8_checked : box30308_5_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box30308_5_gram8_run (by decide +kernel)

def box30308_5_gram6 : Tree 12 := .split 10 0xb597a397619792767194957374b996b793b7b573 10 11 (73928063537997) box30308_5_gram7 box30308_5_gram8
private theorem box30308_5_gram6_checked : box30308_5_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30308_5_gram6_run box30308_5_gram6_left_eq box30308_5_gram6_right_eq box30308_5_gram7_checked box30308_5_gram8_checked

def box30308_5_gram2 : Tree 12 := .split 3 0xa3b8b4a8b1a8 7 11 (65397079532510) box30308_5_gram3 box30308_5_gram6
private theorem box30308_5_gram2_checked : box30308_5_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_5_gram2_run box30308_5_gram2_left_eq box30308_5_gram2_right_eq box30308_5_gram3_checked box30308_5_gram6_checked

private def box30308_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6))).map Grid.toRows)
private def box30308_5_gram9_run0 : Option (Grid 12) := box30308_5_gram9_run0Rows.map Grid.ofRows
private theorem box30308_5_gram9_run0_eq : (box30308_5_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6)) = box30308_5_gram9_run0 := by decide +kernel

private theorem box30308_5_gram9_run : box30308_5_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6) = box30308_5_gram9_run0 :=
  box30308_5_gram9_run0_eq

private def box30308_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram9_run0 0 0 7 11 (65397079532510) false).map Grid.toRows)
private def box30308_5_gram9_left : Option (Grid 12) := box30308_5_gram9_leftRows.map Grid.ofRows
private theorem box30308_5_gram9_left_eq : splitChild? row30308Orientation.signs box30308_5_gram9_run0 0 0 7 11 (65397079532510) false = box30308_5_gram9_left := by decide +kernel

private def box30308_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram9_run0 0 0 7 11 (65397079532510) true).map Grid.toRows)
private def box30308_5_gram9_right : Option (Grid 12) := box30308_5_gram9_rightRows.map Grid.ofRows
private theorem box30308_5_gram9_right_eq : splitChild? row30308Orientation.signs box30308_5_gram9_run0 0 0 7 11 (65397079532510) true = box30308_5_gram9_right := by decide +kernel

private def box30308_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram9_left.bind (run row30308Orientation.signs 2 0x3270b276))).map Grid.toRows)
private def box30308_5_gram10_run0 : Option (Grid 12) := box30308_5_gram10_run0Rows.map Grid.ofRows
private theorem box30308_5_gram10_run0_eq : (box30308_5_gram9_left.bind (run row30308Orientation.signs 2 0x3270b276)) = box30308_5_gram10_run0 := by decide +kernel

private theorem box30308_5_gram10_run : box30308_5_gram9_left.bind (run row30308Orientation.signs 2 0x3270b276) = box30308_5_gram10_run0 :=
  box30308_5_gram10_run0_eq

private def box30308_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram10_run0 0 0 10 11 (160380393783412) false).map Grid.toRows)
private def box30308_5_gram10_left : Option (Grid 12) := box30308_5_gram10_leftRows.map Grid.ofRows
private theorem box30308_5_gram10_left_eq : splitChild? row30308Orientation.signs box30308_5_gram10_run0 0 0 10 11 (160380393783412) false = box30308_5_gram10_left := by decide +kernel

private def box30308_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram10_run0 0 0 10 11 (160380393783412) true).map Grid.toRows)
private def box30308_5_gram10_right : Option (Grid 12) := box30308_5_gram10_rightRows.map Grid.ofRows
private theorem box30308_5_gram10_right_eq : splitChild? row30308Orientation.signs box30308_5_gram10_run0 0 0 10 11 (160380393783412) true = box30308_5_gram10_right := by decide +kernel

private def box30308_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram10_left.bind (run row30308Orientation.signs 2 0xb1a5b5a6))).map Grid.toRows)
private def box30308_5_gram11_run0 : Option (Grid 12) := box30308_5_gram11_run0Rows.map Grid.ofRows
private theorem box30308_5_gram11_run0_eq : (box30308_5_gram10_left.bind (run row30308Orientation.signs 2 0xb1a5b5a6)) = box30308_5_gram11_run0 := by decide +kernel

private theorem box30308_5_gram11_run : box30308_5_gram10_left.bind (run row30308Orientation.signs 2 0xb1a5b5a6) = box30308_5_gram11_run0 :=
  box30308_5_gram11_run0_eq

private def box30308_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram11_run0 0 0 7 11 (42190316885098) false).map Grid.toRows)
private def box30308_5_gram11_left : Option (Grid 12) := box30308_5_gram11_leftRows.map Grid.ofRows
private theorem box30308_5_gram11_left_eq : splitChild? row30308Orientation.signs box30308_5_gram11_run0 0 0 7 11 (42190316885098) false = box30308_5_gram11_left := by decide +kernel

private def box30308_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram11_run0 0 0 7 11 (42190316885098) true).map Grid.toRows)
private def box30308_5_gram11_right : Option (Grid 12) := box30308_5_gram11_rightRows.map Grid.ofRows
private theorem box30308_5_gram11_right_eq : splitChild? row30308Orientation.signs box30308_5_gram11_run0 0 0 7 11 (42190316885098) true = box30308_5_gram11_right := by decide +kernel

private def box30308_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram11_left.bind (run row30308Orientation.signs 28 0xb19491b3b493916361726152b13293a132703120b3a821b3a391b120312021b370b3b0636032312021a996b793b763b792b732b7b276b073))).map Grid.toRows)
private def box30308_5_gram12_run0 : Option (Grid 12) := box30308_5_gram12_run0Rows.map Grid.ofRows
private theorem box30308_5_gram12_run0_eq : (box30308_5_gram11_left.bind (run row30308Orientation.signs 28 0xb19491b3b493916361726152b13293a132703120b3a821b3a391b120312021b370b3b0636032312021a996b793b763b792b732b7b276b073)) = box30308_5_gram12_run0 := by decide +kernel

private theorem box30308_5_gram12_run : box30308_5_gram11_left.bind (run row30308Orientation.signs 28 0xb19491b3b493916361726152b13293a132703120b3a821b3a391b120312021b370b3b0636032312021a996b793b763b792b732b7b276b073) = box30308_5_gram12_run0 :=
  box30308_5_gram12_run0_eq

def box30308_5_gram12 : Tree 12 := .close 28 0xb19491b3b493916361726152b13293a132703120b3a821b3a391b120312021b370b3b0636032312021a996b793b763b792b732b7b276b073
private theorem box30308_5_gram12_checked : box30308_5_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box30308_5_gram12_run (by decide +kernel)

private def box30308_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram11_right.bind (run row30308Orientation.signs 24 0x6321213061203120321061a931a921a993b763b792b732b7619792769175957371b2213031a9b3a896b7a3b793b732b7))).map Grid.toRows)
private def box30308_5_gram13_run0 : Option (Grid 12) := box30308_5_gram13_run0Rows.map Grid.ofRows
private theorem box30308_5_gram13_run0_eq : (box30308_5_gram11_right.bind (run row30308Orientation.signs 24 0x6321213061203120321061a931a921a993b763b792b732b7619792769175957371b2213031a9b3a896b7a3b793b732b7)) = box30308_5_gram13_run0 := by decide +kernel

private theorem box30308_5_gram13_run : box30308_5_gram11_right.bind (run row30308Orientation.signs 24 0x6321213061203120321061a931a921a993b763b792b732b7619792769175957371b2213031a9b3a896b7a3b793b732b7) = box30308_5_gram13_run0 :=
  box30308_5_gram13_run0_eq

def box30308_5_gram13 : Tree 12 := .close 24 0x6321213061203120321061a931a921a993b763b792b732b7619792769175957371b2213031a9b3a896b7a3b793b732b7
private theorem box30308_5_gram13_checked : box30308_5_gram13.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box30308_5_gram13_run (by decide +kernel)

def box30308_5_gram11 : Tree 12 := .split 2 0xb1a5b5a6 7 11 (42190316885098) box30308_5_gram12 box30308_5_gram13
private theorem box30308_5_gram11_checked : box30308_5_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box30308_5_gram11_run box30308_5_gram11_left_eq box30308_5_gram11_right_eq box30308_5_gram12_checked box30308_5_gram13_checked

private def box30308_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram10_right.bind (run row30308Orientation.signs 2 0x65a2a2b6))).map Grid.toRows)
private def box30308_5_gram14_run0 : Option (Grid 12) := box30308_5_gram14_run0Rows.map Grid.ofRows
private theorem box30308_5_gram14_run0_eq : (box30308_5_gram10_right.bind (run row30308Orientation.signs 2 0x65a2a2b6)) = box30308_5_gram14_run0 := by decide +kernel

private theorem box30308_5_gram14_run : box30308_5_gram10_right.bind (run row30308Orientation.signs 2 0x65a2a2b6) = box30308_5_gram14_run0 :=
  box30308_5_gram14_run0_eq

private def box30308_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram14_run0 0 0 7 11 (42190316885098) false).map Grid.toRows)
private def box30308_5_gram14_left : Option (Grid 12) := box30308_5_gram14_leftRows.map Grid.ofRows
private theorem box30308_5_gram14_left_eq : splitChild? row30308Orientation.signs box30308_5_gram14_run0 0 0 7 11 (42190316885098) false = box30308_5_gram14_left := by decide +kernel

private def box30308_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_5_gram14_run0 0 0 7 11 (42190316885098) true).map Grid.toRows)
private def box30308_5_gram14_right : Option (Grid 12) := box30308_5_gram14_rightRows.map Grid.ofRows
private theorem box30308_5_gram14_right_eq : splitChild? row30308Orientation.signs box30308_5_gram14_run0 0 0 7 11 (42190316885098) true = box30308_5_gram14_right := by decide +kernel

private def box30308_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram14_left.bind (run row30308Orientation.signs 32 0xb194915395b2b13293a192a1a931b5313270b1203120b07691a421b370b39163b063615260323120b4a9b1a921a9a9b796b793b763b792b732b7b5a7b276b073))).map Grid.toRows)
private def box30308_5_gram15_run0 : Option (Grid 12) := box30308_5_gram15_run0Rows.map Grid.ofRows
private theorem box30308_5_gram15_run0_eq : (box30308_5_gram14_left.bind (run row30308Orientation.signs 32 0xb194915395b2b13293a192a1a931b5313270b1203120b07691a421b370b39163b063615260323120b4a9b1a921a9a9b796b793b763b792b732b7b5a7b276b073)) = box30308_5_gram15_run0 := by decide +kernel

private theorem box30308_5_gram15_run : box30308_5_gram14_left.bind (run row30308Orientation.signs 32 0xb194915395b2b13293a192a1a931b5313270b1203120b07691a421b370b39163b063615260323120b4a9b1a921a9a9b796b793b763b792b732b7b5a7b276b073) = box30308_5_gram15_run0 :=
  box30308_5_gram15_run0_eq

def box30308_5_gram15 : Tree 12 := .close 32 0xb194915395b2b13293a192a1a931b5313270b1203120b07691a421b370b39163b063615260323120b4a9b1a921a9a9b796b793b763b792b732b7b5a7b276b073
private theorem box30308_5_gram15_checked : box30308_5_gram15.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box30308_5_gram15_run (by decide +kernel)

private def box30308_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram14_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_5_gram16_run0 : Option (Grid 12) := box30308_5_gram16_run0Rows.map Grid.ofRows
private theorem box30308_5_gram16_run0_eq : (box30308_5_gram14_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_5_gram16_run0 := by decide +kernel

private theorem box30308_5_gram16_run : box30308_5_gram14_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_5_gram16_run0 :=
  box30308_5_gram16_run0_eq

def box30308_5_gram16 : Tree 12 := .close 1 0xb0a7
private theorem box30308_5_gram16_checked : box30308_5_gram16.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box30308_5_gram16_run (by decide +kernel)

def box30308_5_gram14 : Tree 12 := .split 2 0x65a2a2b6 7 11 (42190316885098) box30308_5_gram15 box30308_5_gram16
private theorem box30308_5_gram14_checked : box30308_5_gram14.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box30308_5_gram14_run box30308_5_gram14_left_eq box30308_5_gram14_right_eq box30308_5_gram15_checked box30308_5_gram16_checked

def box30308_5_gram10 : Tree 12 := .split 2 0x3270b276 10 11 (160380393783412) box30308_5_gram11 box30308_5_gram14
private theorem box30308_5_gram10_checked : box30308_5_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box30308_5_gram10_run box30308_5_gram10_left_eq box30308_5_gram10_right_eq box30308_5_gram11_checked box30308_5_gram14_checked

private def box30308_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram9_right.bind (run row30308Orientation.signs 32 0xb32121303120321031b9b197b1a691a621b361936152312063a921a96197927632b5b1a5719596b395b365b36372b532321021a992b7b59795b392b3321031a921a963a893b753a7b5979276b573957386bab3a896b786b7a3b793b7b2a6ba76))).map Grid.toRows)
private def box30308_5_gram17_run0 : Option (Grid 12) := box30308_5_gram17_run0Rows.map Grid.ofRows
private theorem box30308_5_gram17_run0_eq : (box30308_5_gram9_right.bind (run row30308Orientation.signs 32 0xb32121303120321031b9b197b1a691a621b361936152312063a921a96197927632b5b1a5719596b395b365b36372b532321021a992b7b59795b392b3321031a921a963a893b753a7b5979276b573957386bab3a896b786b7a3b793b7b2a6ba76)) = box30308_5_gram17_run0 := by decide +kernel

private def box30308_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram17_run0.bind (run row30308Orientation.signs 16 0xb32121303120321031b9b197b1a691a621b361936152312063a921a961979276))).map Grid.toRows)
private def box30308_5_gram17_run32 : Option (Grid 12) := box30308_5_gram17_run32Rows.map Grid.ofRows
private theorem box30308_5_gram17_run32_eq : (box30308_5_gram17_run0.bind (run row30308Orientation.signs 16 0xb32121303120321031b9b197b1a691a621b361936152312063a921a961979276)) = box30308_5_gram17_run32 := by decide +kernel

private theorem box30308_5_gram17_run : box30308_5_gram9_right.bind (run row30308Orientation.signs 48 0xb32121303120321031b9b197b1a691a621b361936152312063a921a96197927632b5b1a5719596b395b365b36372b532321021a992b7b59795b392b3321031a921a963a893b753a7b5979276b573957386bab3a896b786b7a3b793b7b2a6ba76) = box30308_5_gram17_run32 :=
  run_from_eq row30308Orientation.signs 32 16 0xb32121303120321031b9b197b1a691a621b361936152312063a921a96197927632b5b1a5719596b395b365b36372b532321021a992b7b59795b392b3321031a921a963a893b753a7b5979276b573957386bab3a896b786b7a3b793b7b2a6ba76 box30308_5_gram17_run0_eq (box30308_5_gram17_run32_eq)

def box30308_5_gram17 : Tree 12 := .close 48 0xb32121303120321031b9b197b1a691a621b361936152312063a921a96197927632b5b1a5719596b395b365b36372b532321021a992b7b59795b392b3321031a921a963a893b753a7b5979276b573957386bab3a896b786b7a3b793b7b2a6ba76
private theorem box30308_5_gram17_checked : box30308_5_gram17.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box30308_5_gram17_run (by decide +kernel)

def box30308_5_gram9 : Tree 12 := .split 1 0xa2b6 7 11 (65397079532510) box30308_5_gram10 box30308_5_gram17
private theorem box30308_5_gram9_checked : box30308_5_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_5_gram9_run box30308_5_gram9_left_eq box30308_5_gram9_right_eq box30308_5_gram10_checked box30308_5_gram17_checked

def box30308_5_gram1 : Tree 12 := .split 1 0xb276 10 11 (114756288986714) box30308_5_gram2 box30308_5_gram9
private theorem box30308_5_gram1_checked : box30308_5_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_5_gram1_run box30308_5_gram1_left_eq box30308_5_gram1_right_eq box30308_5_gram2_checked box30308_5_gram9_checked

private def box30308_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_5_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_5_gram18_run0 : Option (Grid 12) := box30308_5_gram18_run0Rows.map Grid.ofRows
private theorem box30308_5_gram18_run0_eq : (box30308_5_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_5_gram18_run0 := by decide +kernel

private theorem box30308_5_gram18_run : box30308_5_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_5_gram18_run0 :=
  box30308_5_gram18_run0_eq

def box30308_5_gram18 : Tree 12 := .close 1 0xb397
private theorem box30308_5_gram18_checked : box30308_5_gram18.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_5_gram18_run (by decide +kernel)

def box30308_5_gram0 : Tree 12 := .split 5 0xb194a27691a487536572 7 11 (111810604827335) box30308_5_gram1 box30308_5_gram18
private theorem box30308_5_gram0_checked : box30308_5_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_5_start = true :=
  Tree.checkToFrom_split_eq box30308_5_gram0_run box30308_5_gram0_left_eq box30308_5_gram0_right_eq box30308_5_gram1_checked box30308_5_gram18_checked

def box30308_5 : CoherenceTree 12 := .box box30308_5_gram0

theorem box30308_5_checked : box30308_5.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30308_5_gram0)
    box30308_5_start_eq box30308_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
