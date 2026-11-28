module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30308_4_start : Option (Grid 12) := box30308_4_startRows.map Grid.ofRows
private theorem box30308_4_start_eq : (some (angleStart row30308Pattern row30308Cuts (205265626766245, 205635062673177))) = box30308_4_start := by decide +kernel

private def box30308_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_start.bind (run row30308Orientation.signs 4 0xb194a27691a46572))).map Grid.toRows)
private def box30308_4_gram0_run0 : Option (Grid 12) := box30308_4_gram0_run0Rows.map Grid.ofRows
private theorem box30308_4_gram0_run0_eq : (box30308_4_start.bind (run row30308Orientation.signs 4 0xb194a27691a46572)) = box30308_4_gram0_run0 := by decide +kernel

private theorem box30308_4_gram0_run : box30308_4_start.bind (run row30308Orientation.signs 4 0xb194a27691a46572) = box30308_4_gram0_run0 :=
  box30308_4_gram0_run0_eq

private def box30308_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram0_run0 0 0 7 11 (111429302604524) false).map Grid.toRows)
private def box30308_4_gram0_left : Option (Grid 12) := box30308_4_gram0_leftRows.map Grid.ofRows
private theorem box30308_4_gram0_left_eq : splitChild? row30308Orientation.signs box30308_4_gram0_run0 0 0 7 11 (111429302604524) false = box30308_4_gram0_left := by decide +kernel

private def box30308_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram0_run0 0 0 7 11 (111429302604524) true).map Grid.toRows)
private def box30308_4_gram0_right : Option (Grid 12) := box30308_4_gram0_rightRows.map Grid.ofRows
private theorem box30308_4_gram0_right_eq : splitChild? row30308Orientation.signs box30308_4_gram0_run0 0 0 7 11 (111429302604524) true = box30308_4_gram0_right := by decide +kernel

private def box30308_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram0_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_4_gram1_run0 : Option (Grid 12) := box30308_4_gram1_run0Rows.map Grid.ofRows
private theorem box30308_4_gram1_run0_eq : (box30308_4_gram0_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_4_gram1_run0 := by decide +kernel

private theorem box30308_4_gram1_run : box30308_4_gram0_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_4_gram1_run0 :=
  box30308_4_gram1_run0_eq

private def box30308_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram1_run0 0 0 10 11 (114066519206825) false).map Grid.toRows)
private def box30308_4_gram1_left : Option (Grid 12) := box30308_4_gram1_leftRows.map Grid.ofRows
private theorem box30308_4_gram1_left_eq : splitChild? row30308Orientation.signs box30308_4_gram1_run0 0 0 10 11 (114066519206825) false = box30308_4_gram1_left := by decide +kernel

private def box30308_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram1_run0 0 0 10 11 (114066519206825) true).map Grid.toRows)
private def box30308_4_gram1_right : Option (Grid 12) := box30308_4_gram1_rightRows.map Grid.ofRows
private theorem box30308_4_gram1_right_eq : splitChild? row30308Orientation.signs box30308_4_gram1_run0 0 0 10 11 (114066519206825) true = box30308_4_gram1_right := by decide +kernel

private def box30308_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram1_left.bind (run row30308Orientation.signs 3 0x86bab4a8b1a8))).map Grid.toRows)
private def box30308_4_gram2_run0 : Option (Grid 12) := box30308_4_gram2_run0Rows.map Grid.ofRows
private theorem box30308_4_gram2_run0_eq : (box30308_4_gram1_left.bind (run row30308Orientation.signs 3 0x86bab4a8b1a8)) = box30308_4_gram2_run0 := by decide +kernel

private theorem box30308_4_gram2_run : box30308_4_gram1_left.bind (run row30308Orientation.signs 3 0x86bab4a8b1a8) = box30308_4_gram2_run0 :=
  box30308_4_gram2_run0_eq

private def box30308_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram2_run0 0 0 7 11 (64667121266217) false).map Grid.toRows)
private def box30308_4_gram2_left : Option (Grid 12) := box30308_4_gram2_leftRows.map Grid.ofRows
private theorem box30308_4_gram2_left_eq : splitChild? row30308Orientation.signs box30308_4_gram2_run0 0 0 7 11 (64667121266217) false = box30308_4_gram2_left := by decide +kernel

private def box30308_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram2_run0 0 0 7 11 (64667121266217) true).map Grid.toRows)
private def box30308_4_gram2_right : Option (Grid 12) := box30308_4_gram2_rightRows.map Grid.ofRows
private theorem box30308_4_gram2_right_eq : splitChild? row30308Orientation.signs box30308_4_gram2_run0 0 0 7 11 (64667121266217) true = box30308_4_gram2_right := by decide +kernel

private def box30308_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram2_left.bind (run row30308Orientation.signs 3 0x93b732b7b276))).map Grid.toRows)
private def box30308_4_gram3_run0 : Option (Grid 12) := box30308_4_gram3_run0Rows.map Grid.ofRows
private theorem box30308_4_gram3_run0_eq : (box30308_4_gram2_left.bind (run row30308Orientation.signs 3 0x93b732b7b276)) = box30308_4_gram3_run0 := by decide +kernel

private theorem box30308_4_gram3_run : box30308_4_gram2_left.bind (run row30308Orientation.signs 3 0x93b732b7b276) = box30308_4_gram3_run0 :=
  box30308_4_gram3_run0_eq

private def box30308_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram3_run0 0 0 10 11 (68282247473649) false).map Grid.toRows)
private def box30308_4_gram3_left : Option (Grid 12) := box30308_4_gram3_leftRows.map Grid.ofRows
private theorem box30308_4_gram3_left_eq : splitChild? row30308Orientation.signs box30308_4_gram3_run0 0 0 10 11 (68282247473649) false = box30308_4_gram3_left := by decide +kernel

private def box30308_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram3_run0 0 0 10 11 (68282247473649) true).map Grid.toRows)
private def box30308_4_gram3_right : Option (Grid 12) := box30308_4_gram3_rightRows.map Grid.ofRows
private theorem box30308_4_gram3_right_eq : splitChild? row30308Orientation.signs box30308_4_gram3_run0 0 0 10 11 (68282247473649) true = box30308_4_gram3_right := by decide +kernel

private def box30308_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram3_left.bind (run row30308Orientation.signs 2 0xb3a8a3b7))).map Grid.toRows)
private def box30308_4_gram4_run0 : Option (Grid 12) := box30308_4_gram4_run0Rows.map Grid.ofRows
private theorem box30308_4_gram4_run0_eq : (box30308_4_gram3_left.bind (run row30308Orientation.signs 2 0xb3a8a3b7)) = box30308_4_gram4_run0 := by decide +kernel

private theorem box30308_4_gram4_run : box30308_4_gram3_left.bind (run row30308Orientation.signs 2 0xb3a8a3b7) = box30308_4_gram4_run0 :=
  box30308_4_gram4_run0_eq

def box30308_4_gram4 : Tree 12 := .close 2 0xb3a8a3b7
private theorem box30308_4_gram4_checked : box30308_4_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box30308_4_gram4_run (by decide +kernel)

private def box30308_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram3_right.bind (run row30308Orientation.signs 14 0xb74274324231423021303120321043ba31ba21ba43b9b4a9a3b7a2b7))).map Grid.toRows)
private def box30308_4_gram5_run0 : Option (Grid 12) := box30308_4_gram5_run0Rows.map Grid.ofRows
private theorem box30308_4_gram5_run0_eq : (box30308_4_gram3_right.bind (run row30308Orientation.signs 14 0xb74274324231423021303120321043ba31ba21ba43b9b4a9a3b7a2b7)) = box30308_4_gram5_run0 := by decide +kernel

private theorem box30308_4_gram5_run : box30308_4_gram3_right.bind (run row30308Orientation.signs 14 0xb74274324231423021303120321043ba31ba21ba43b9b4a9a3b7a2b7) = box30308_4_gram5_run0 :=
  box30308_4_gram5_run0_eq

def box30308_4_gram5 : Tree 12 := .close 14 0xb74274324231423021303120321043ba31ba21ba43b9b4a9a3b7a2b7
private theorem box30308_4_gram5_checked : box30308_4_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box30308_4_gram5_run (by decide +kernel)

def box30308_4_gram3 : Tree 12 := .split 3 0x93b732b7b276 10 11 (68282247473649) box30308_4_gram4 box30308_4_gram5
private theorem box30308_4_gram3_checked : box30308_4_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box30308_4_gram3_run box30308_4_gram3_left_eq box30308_4_gram3_right_eq box30308_4_gram4_checked box30308_4_gram5_checked

private def box30308_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram2_right.bind (run row30308Orientation.signs 15 0x65b331a963a8b597a397619792767194957374b996b793b763b7b185b573))).map Grid.toRows)
private def box30308_4_gram6_run0 : Option (Grid 12) := box30308_4_gram6_run0Rows.map Grid.ofRows
private theorem box30308_4_gram6_run0_eq : (box30308_4_gram2_right.bind (run row30308Orientation.signs 15 0x65b331a963a8b597a397619792767194957374b996b793b763b7b185b573)) = box30308_4_gram6_run0 := by decide +kernel

private theorem box30308_4_gram6_run : box30308_4_gram2_right.bind (run row30308Orientation.signs 15 0x65b331a963a8b597a397619792767194957374b996b793b763b7b185b573) = box30308_4_gram6_run0 :=
  box30308_4_gram6_run0_eq

private def box30308_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram6_run0 0 0 10 11 (74690782442369) false).map Grid.toRows)
private def box30308_4_gram6_left : Option (Grid 12) := box30308_4_gram6_leftRows.map Grid.ofRows
private theorem box30308_4_gram6_left_eq : splitChild? row30308Orientation.signs box30308_4_gram6_run0 0 0 10 11 (74690782442369) false = box30308_4_gram6_left := by decide +kernel

private def box30308_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram6_run0 0 0 10 11 (74690782442369) true).map Grid.toRows)
private def box30308_4_gram6_right : Option (Grid 12) := box30308_4_gram6_rightRows.map Grid.ofRows
private theorem box30308_4_gram6_right_eq : splitChild? row30308Orientation.signs box30308_4_gram6_run0 0 0 10 11 (74690782442369) true = box30308_4_gram6_right := by decide +kernel

private def box30308_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram6_left.bind (run row30308Orientation.signs 7 0x43baa4b9a3b943b9b4a9b3a9b4a8))).map Grid.toRows)
private def box30308_4_gram7_run0 : Option (Grid 12) := box30308_4_gram7_run0Rows.map Grid.ofRows
private theorem box30308_4_gram7_run0_eq : (box30308_4_gram6_left.bind (run row30308Orientation.signs 7 0x43baa4b9a3b943b9b4a9b3a9b4a8)) = box30308_4_gram7_run0 := by decide +kernel

private theorem box30308_4_gram7_run : box30308_4_gram6_left.bind (run row30308Orientation.signs 7 0x43baa4b9a3b943b9b4a9b3a9b4a8) = box30308_4_gram7_run0 :=
  box30308_4_gram7_run0_eq

def box30308_4_gram7 : Tree 12 := .close 7 0x43baa4b9a3b943b9b4a9b3a9b4a8
private theorem box30308_4_gram7_checked : box30308_4_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box30308_4_gram7_run (by decide +kernel)

private def box30308_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram6_right.bind (run row30308Orientation.signs 23 0xb3213120321031b6b1a6217661a4617471b364726152425121bab1a964b8b1a4b194548386ba43ba42ba42b9b4a9))).map Grid.toRows)
private def box30308_4_gram8_run0 : Option (Grid 12) := box30308_4_gram8_run0Rows.map Grid.ofRows
private theorem box30308_4_gram8_run0_eq : (box30308_4_gram6_right.bind (run row30308Orientation.signs 23 0xb3213120321031b6b1a6217661a4617471b364726152425121bab1a964b8b1a4b194548386ba43ba42ba42b9b4a9)) = box30308_4_gram8_run0 := by decide +kernel

private theorem box30308_4_gram8_run : box30308_4_gram6_right.bind (run row30308Orientation.signs 23 0xb3213120321031b6b1a6217661a4617471b364726152425121bab1a964b8b1a4b194548386ba43ba42ba42b9b4a9) = box30308_4_gram8_run0 :=
  box30308_4_gram8_run0_eq

def box30308_4_gram8 : Tree 12 := .close 23 0xb3213120321031b6b1a6217661a4617471b364726152425121bab1a964b8b1a4b194548386ba43ba42ba42b9b4a9
private theorem box30308_4_gram8_checked : box30308_4_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box30308_4_gram8_run (by decide +kernel)

def box30308_4_gram6 : Tree 12 := .split 15 0x65b331a963a8b597a397619792767194957374b996b793b763b7b185b573 10 11 (74690782442369) box30308_4_gram7 box30308_4_gram8
private theorem box30308_4_gram6_checked : box30308_4_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30308_4_gram6_run box30308_4_gram6_left_eq box30308_4_gram6_right_eq box30308_4_gram7_checked box30308_4_gram8_checked

def box30308_4_gram2 : Tree 12 := .split 3 0x86bab4a8b1a8 7 11 (64667121266217) box30308_4_gram3 box30308_4_gram6
private theorem box30308_4_gram2_checked : box30308_4_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_4_gram2_run box30308_4_gram2_left_eq box30308_4_gram2_right_eq box30308_4_gram3_checked box30308_4_gram6_checked

private def box30308_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6))).map Grid.toRows)
private def box30308_4_gram9_run0 : Option (Grid 12) := box30308_4_gram9_run0Rows.map Grid.ofRows
private theorem box30308_4_gram9_run0_eq : (box30308_4_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6)) = box30308_4_gram9_run0 := by decide +kernel

private theorem box30308_4_gram9_run : box30308_4_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6) = box30308_4_gram9_run0 :=
  box30308_4_gram9_run0_eq

private def box30308_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram9_run0 0 0 7 11 (64667121266217) false).map Grid.toRows)
private def box30308_4_gram9_left : Option (Grid 12) := box30308_4_gram9_leftRows.map Grid.ofRows
private theorem box30308_4_gram9_left_eq : splitChild? row30308Orientation.signs box30308_4_gram9_run0 0 0 7 11 (64667121266217) false = box30308_4_gram9_left := by decide +kernel

private def box30308_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram9_run0 0 0 7 11 (64667121266217) true).map Grid.toRows)
private def box30308_4_gram9_right : Option (Grid 12) := box30308_4_gram9_rightRows.map Grid.ofRows
private theorem box30308_4_gram9_right_eq : splitChild? row30308Orientation.signs box30308_4_gram9_run0 0 0 7 11 (64667121266217) true = box30308_4_gram9_right := by decide +kernel

private def box30308_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram9_left.bind (run row30308Orientation.signs 6 0x32709276215396b732b7b276))).map Grid.toRows)
private def box30308_4_gram10_run0 : Option (Grid 12) := box30308_4_gram10_run0Rows.map Grid.ofRows
private theorem box30308_4_gram10_run0_eq : (box30308_4_gram9_left.bind (run row30308Orientation.signs 6 0x32709276215396b732b7b276)) = box30308_4_gram10_run0 := by decide +kernel

private theorem box30308_4_gram10_run : box30308_4_gram9_left.bind (run row30308Orientation.signs 6 0x32709276215396b732b7b276) = box30308_4_gram10_run0 :=
  box30308_4_gram10_run0_eq

private def box30308_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram10_run0 0 0 10 11 (159850790940001) false).map Grid.toRows)
private def box30308_4_gram10_left : Option (Grid 12) := box30308_4_gram10_leftRows.map Grid.ofRows
private theorem box30308_4_gram10_left_eq : splitChild? row30308Orientation.signs box30308_4_gram10_run0 0 0 10 11 (159850790940001) false = box30308_4_gram10_left := by decide +kernel

private def box30308_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram10_run0 0 0 10 11 (159850790940001) true).map Grid.toRows)
private def box30308_4_gram10_right : Option (Grid 12) := box30308_4_gram10_rightRows.map Grid.ofRows
private theorem box30308_4_gram10_right_eq : splitChild? row30308Orientation.signs box30308_4_gram10_run0 0 0 10 11 (159850790940001) true = box30308_4_gram10_right := by decide +kernel

private def box30308_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram10_left.bind (run row30308Orientation.signs 2 0xb1a5b5a6))).map Grid.toRows)
private def box30308_4_gram11_run0 : Option (Grid 12) := box30308_4_gram11_run0Rows.map Grid.ofRows
private theorem box30308_4_gram11_run0_eq : (box30308_4_gram10_left.bind (run row30308Orientation.signs 2 0xb1a5b5a6)) = box30308_4_gram11_run0 := by decide +kernel

private theorem box30308_4_gram11_run : box30308_4_gram10_left.bind (run row30308Orientation.signs 2 0xb1a5b5a6) = box30308_4_gram11_run0 :=
  box30308_4_gram11_run0_eq

private def box30308_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram11_run0 0 0 7 11 (41286030597063) false).map Grid.toRows)
private def box30308_4_gram11_left : Option (Grid 12) := box30308_4_gram11_leftRows.map Grid.ofRows
private theorem box30308_4_gram11_left_eq : splitChild? row30308Orientation.signs box30308_4_gram11_run0 0 0 7 11 (41286030597063) false = box30308_4_gram11_left := by decide +kernel

private def box30308_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram11_run0 0 0 7 11 (41286030597063) true).map Grid.toRows)
private def box30308_4_gram11_right : Option (Grid 12) := box30308_4_gram11_rightRows.map Grid.ofRows
private theorem box30308_4_gram11_right_eq : splitChild? row30308Orientation.signs box30308_4_gram11_run0 0 0 7 11 (41286030597063) true = box30308_4_gram11_right := by decide +kernel

private def box30308_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram11_left.bind (run row30308Orientation.signs 25 0x321031b9b3a8b19771b321b3b132a3913270b1203120b3a821b370b3b0636032a391312021a993b763b792b732b7b276b073))).map Grid.toRows)
private def box30308_4_gram12_run0 : Option (Grid 12) := box30308_4_gram12_run0Rows.map Grid.ofRows
private theorem box30308_4_gram12_run0_eq : (box30308_4_gram11_left.bind (run row30308Orientation.signs 25 0x321031b9b3a8b19771b321b3b132a3913270b1203120b3a821b370b3b0636032a391312021a993b763b792b732b7b276b073)) = box30308_4_gram12_run0 := by decide +kernel

private theorem box30308_4_gram12_run : box30308_4_gram11_left.bind (run row30308Orientation.signs 25 0x321031b9b3a8b19771b321b3b132a3913270b1203120b3a821b370b3b0636032a391312021a993b763b792b732b7b276b073) = box30308_4_gram12_run0 :=
  box30308_4_gram12_run0_eq

def box30308_4_gram12 : Tree 12 := .close 25 0x321031b9b3a8b19771b321b3b132a3913270b1203120b3a821b370b3b0636032a391312021a993b763b792b732b7b276b073
private theorem box30308_4_gram12_checked : box30308_4_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box30308_4_gram12_run (by decide +kernel)

private def box30308_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram11_right.bind (run row30308Orientation.signs 14 0x21b7b197917571b39573b17371b231b2213031a9b3a8a3b793b732b7))).map Grid.toRows)
private def box30308_4_gram13_run0 : Option (Grid 12) := box30308_4_gram13_run0Rows.map Grid.ofRows
private theorem box30308_4_gram13_run0_eq : (box30308_4_gram11_right.bind (run row30308Orientation.signs 14 0x21b7b197917571b39573b17371b231b2213031a9b3a8a3b793b732b7)) = box30308_4_gram13_run0 := by decide +kernel

private theorem box30308_4_gram13_run : box30308_4_gram11_right.bind (run row30308Orientation.signs 14 0x21b7b197917571b39573b17371b231b2213031a9b3a8a3b793b732b7) = box30308_4_gram13_run0 :=
  box30308_4_gram13_run0_eq

def box30308_4_gram13 : Tree 12 := .close 14 0x21b7b197917571b39573b17371b231b2213031a9b3a8a3b793b732b7
private theorem box30308_4_gram13_checked : box30308_4_gram13.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box30308_4_gram13_run (by decide +kernel)

def box30308_4_gram11 : Tree 12 := .split 2 0xb1a5b5a6 7 11 (41286030597063) box30308_4_gram12 box30308_4_gram13
private theorem box30308_4_gram11_checked : box30308_4_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box30308_4_gram11_run box30308_4_gram11_left_eq box30308_4_gram11_right_eq box30308_4_gram12_checked box30308_4_gram13_checked

private def box30308_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram10_right.bind (run row30308Orientation.signs 11 0x21b3312021b3312021b365a23120b4a9b1a921a9a2b6))).map Grid.toRows)
private def box30308_4_gram14_run0 : Option (Grid 12) := box30308_4_gram14_run0Rows.map Grid.ofRows
private theorem box30308_4_gram14_run0_eq : (box30308_4_gram10_right.bind (run row30308Orientation.signs 11 0x21b3312021b3312021b365a23120b4a9b1a921a9a2b6)) = box30308_4_gram14_run0 := by decide +kernel

private theorem box30308_4_gram14_run : box30308_4_gram10_right.bind (run row30308Orientation.signs 11 0x21b3312021b3312021b365a23120b4a9b1a921a9a2b6) = box30308_4_gram14_run0 :=
  box30308_4_gram14_run0_eq

private def box30308_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram14_run0 0 0 7 11 (41286030597063) false).map Grid.toRows)
private def box30308_4_gram14_left : Option (Grid 12) := box30308_4_gram14_leftRows.map Grid.ofRows
private theorem box30308_4_gram14_left_eq : splitChild? row30308Orientation.signs box30308_4_gram14_run0 0 0 7 11 (41286030597063) false = box30308_4_gram14_left := by decide +kernel

private def box30308_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_4_gram14_run0 0 0 7 11 (41286030597063) true).map Grid.toRows)
private def box30308_4_gram14_right : Option (Grid 12) := box30308_4_gram14_rightRows.map Grid.ofRows
private theorem box30308_4_gram14_right_eq : splitChild? row30308Orientation.signs box30308_4_gram14_run0 0 0 7 11 (41286030597063) true = box30308_4_gram14_right := by decide +kernel

private def box30308_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram14_left.bind (run row30308Orientation.signs 29 0xb3212130b1203120321031a9b07691a4b19421b370b3b1839163b06381536152603293a1a391a931312096b793b763b732b7b27621b3b0733120))).map Grid.toRows)
private def box30308_4_gram15_run0 : Option (Grid 12) := box30308_4_gram15_run0Rows.map Grid.ofRows
private theorem box30308_4_gram15_run0_eq : (box30308_4_gram14_left.bind (run row30308Orientation.signs 29 0xb3212130b1203120321031a9b07691a4b19421b370b3b1839163b06381536152603293a1a391a931312096b793b763b732b7b27621b3b0733120)) = box30308_4_gram15_run0 := by decide +kernel

private theorem box30308_4_gram15_run : box30308_4_gram14_left.bind (run row30308Orientation.signs 29 0xb3212130b1203120321031a9b07691a4b19421b370b3b1839163b06381536152603293a1a391a931312096b793b763b732b7b27621b3b0733120) = box30308_4_gram15_run0 :=
  box30308_4_gram15_run0_eq

def box30308_4_gram15 : Tree 12 := .close 29 0xb3212130b1203120321031a9b07691a4b19421b370b3b1839163b06381536152603293a1a391a931312096b793b763b732b7b27621b3b0733120
private theorem box30308_4_gram15_checked : box30308_4_gram15.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box30308_4_gram15_run (by decide +kernel)

private def box30308_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram14_right.bind (run row30308Orientation.signs 10 0xb32121303120321031a9a9b7a3b793b732b7b1a7))).map Grid.toRows)
private def box30308_4_gram16_run0 : Option (Grid 12) := box30308_4_gram16_run0Rows.map Grid.ofRows
private theorem box30308_4_gram16_run0_eq : (box30308_4_gram14_right.bind (run row30308Orientation.signs 10 0xb32121303120321031a9a9b7a3b793b732b7b1a7)) = box30308_4_gram16_run0 := by decide +kernel

private theorem box30308_4_gram16_run : box30308_4_gram14_right.bind (run row30308Orientation.signs 10 0xb32121303120321031a9a9b7a3b793b732b7b1a7) = box30308_4_gram16_run0 :=
  box30308_4_gram16_run0_eq

def box30308_4_gram16 : Tree 12 := .close 10 0xb32121303120321031a9a9b7a3b793b732b7b1a7
private theorem box30308_4_gram16_checked : box30308_4_gram16.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box30308_4_gram16_run (by decide +kernel)

def box30308_4_gram14 : Tree 12 := .split 11 0x21b3312021b3312021b365a23120b4a9b1a921a9a2b6 7 11 (41286030597063) box30308_4_gram15 box30308_4_gram16
private theorem box30308_4_gram14_checked : box30308_4_gram14.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box30308_4_gram14_run box30308_4_gram14_left_eq box30308_4_gram14_right_eq box30308_4_gram15_checked box30308_4_gram16_checked

def box30308_4_gram10 : Tree 12 := .split 6 0x32709276215396b732b7b276 10 11 (159850790940001) box30308_4_gram11 box30308_4_gram14
private theorem box30308_4_gram10_checked : box30308_4_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box30308_4_gram10_run box30308_4_gram10_left_eq box30308_4_gram10_right_eq box30308_4_gram11_checked box30308_4_gram14_checked

private def box30308_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram9_right.bind (run row30308Orientation.signs 32 0x321031b921a932a7a2b6b1a6b1a56193b25363726152b53221303120321021a992b7b597619732b5719595b365b392b3321031a921a993b763b7b597927695b3b593b5739573b3a896b7a3b793b7b5a7b2a6ba76))).map Grid.toRows)
private def box30308_4_gram17_run0 : Option (Grid 12) := box30308_4_gram17_run0Rows.map Grid.ofRows
private theorem box30308_4_gram17_run0_eq : (box30308_4_gram9_right.bind (run row30308Orientation.signs 32 0x321031b921a932a7a2b6b1a6b1a56193b25363726152b53221303120321021a992b7b597619732b5719595b365b392b3321031a921a993b763b7b597927695b3b593b5739573b3a896b7a3b793b7b5a7b2a6ba76)) = box30308_4_gram17_run0 := by decide +kernel

private def box30308_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram17_run0.bind (run row30308Orientation.signs 10 0x321031b921a932a7a2b6b1a6b1a56193b2536372))).map Grid.toRows)
private def box30308_4_gram17_run32 : Option (Grid 12) := box30308_4_gram17_run32Rows.map Grid.ofRows
private theorem box30308_4_gram17_run32_eq : (box30308_4_gram17_run0.bind (run row30308Orientation.signs 10 0x321031b921a932a7a2b6b1a6b1a56193b2536372)) = box30308_4_gram17_run32 := by decide +kernel

private theorem box30308_4_gram17_run : box30308_4_gram9_right.bind (run row30308Orientation.signs 42 0x321031b921a932a7a2b6b1a6b1a56193b25363726152b53221303120321021a992b7b597619732b5719595b365b392b3321031a921a993b763b7b597927695b3b593b5739573b3a896b7a3b793b7b5a7b2a6ba76) = box30308_4_gram17_run32 :=
  run_from_eq row30308Orientation.signs 32 10 0x321031b921a932a7a2b6b1a6b1a56193b25363726152b53221303120321021a992b7b597619732b5719595b365b392b3321031a921a993b763b7b597927695b3b593b5739573b3a896b7a3b793b7b5a7b2a6ba76 box30308_4_gram17_run0_eq (box30308_4_gram17_run32_eq)

def box30308_4_gram17 : Tree 12 := .close 42 0x321031b921a932a7a2b6b1a6b1a56193b25363726152b53221303120321021a992b7b597619732b5719595b365b392b3321031a921a993b763b7b597927695b3b593b5739573b3a896b7a3b793b7b5a7b2a6ba76
private theorem box30308_4_gram17_checked : box30308_4_gram17.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box30308_4_gram17_run (by decide +kernel)

def box30308_4_gram9 : Tree 12 := .split 1 0xa2b6 7 11 (64667121266217) box30308_4_gram10 box30308_4_gram17
private theorem box30308_4_gram9_checked : box30308_4_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_4_gram9_run box30308_4_gram9_left_eq box30308_4_gram9_right_eq box30308_4_gram10_checked box30308_4_gram17_checked

def box30308_4_gram1 : Tree 12 := .split 1 0xb276 10 11 (114066519206825) box30308_4_gram2 box30308_4_gram9
private theorem box30308_4_gram1_checked : box30308_4_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_4_gram1_run box30308_4_gram1_left_eq box30308_4_gram1_right_eq box30308_4_gram2_checked box30308_4_gram9_checked

private def box30308_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_4_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_4_gram18_run0 : Option (Grid 12) := box30308_4_gram18_run0Rows.map Grid.ofRows
private theorem box30308_4_gram18_run0_eq : (box30308_4_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_4_gram18_run0 := by decide +kernel

private theorem box30308_4_gram18_run : box30308_4_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_4_gram18_run0 :=
  box30308_4_gram18_run0_eq

def box30308_4_gram18 : Tree 12 := .close 1 0xb397
private theorem box30308_4_gram18_checked : box30308_4_gram18.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_4_gram18_run (by decide +kernel)

def box30308_4_gram0 : Tree 12 := .split 4 0xb194a27691a46572 7 11 (111429302604524) box30308_4_gram1 box30308_4_gram18
private theorem box30308_4_gram0_checked : box30308_4_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_4_start = true :=
  Tree.checkToFrom_split_eq box30308_4_gram0_run box30308_4_gram0_left_eq box30308_4_gram0_right_eq box30308_4_gram1_checked box30308_4_gram18_checked

def box30308_4 : CoherenceTree 12 := .box box30308_4_gram0

theorem box30308_4_checked : box30308_4.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30308_4_gram0)
    box30308_4_start_eq box30308_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
