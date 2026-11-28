module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27136_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27136_4_start : Option (Grid 12) := box27136_4_startRows.map Grid.ofRows
private theorem box27136_4_start_eq : (some (angleStart row27136Pattern row27136Cuts (205265626766245, 205635062673177))) = box27136_4_start := by decide +kernel

private def box27136_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_start.bind (run row27136Orientation.signs 10 0x2130321092767692213032109276ba53a0439041))).map Grid.toRows)
private def box27136_4_gram0_run0 : Option (Grid 12) := box27136_4_gram0_run0Rows.map Grid.ofRows
private theorem box27136_4_gram0_run0_eq : (box27136_4_start.bind (run row27136Orientation.signs 10 0x2130321092767692213032109276ba53a0439041)) = box27136_4_gram0_run0 := by decide +kernel

private theorem box27136_4_gram0_run : box27136_4_start.bind (run row27136Orientation.signs 10 0x2130321092767692213032109276ba53a0439041) = box27136_4_gram0_run0 :=
  box27136_4_gram0_run0_eq

private def box27136_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram0_run0 0 0 4 7 (-111429302604525) false).map Grid.toRows)
private def box27136_4_gram0_left : Option (Grid 12) := box27136_4_gram0_leftRows.map Grid.ofRows
private theorem box27136_4_gram0_left_eq : splitChild? row27136Orientation.signs box27136_4_gram0_run0 0 0 4 7 (-111429302604525) false = box27136_4_gram0_left := by decide +kernel

private def box27136_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram0_run0 0 0 4 7 (-111429302604525) true).map Grid.toRows)
private def box27136_4_gram0_right : Option (Grid 12) := box27136_4_gram0_rightRows.map Grid.ofRows
private theorem box27136_4_gram0_right_eq : splitChild? row27136Orientation.signs box27136_4_gram0_run0 0 0 4 7 (-111429302604525) true = box27136_4_gram0_right := by decide +kernel

private def box27136_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram0_left.bind (run row27136Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box27136_4_gram1_run0 : Option (Grid 12) := box27136_4_gram1_run0Rows.map Grid.ofRows
private theorem box27136_4_gram1_run0_eq : (box27136_4_gram0_left.bind (run row27136Orientation.signs 1 0x97a4)) = box27136_4_gram1_run0 := by decide +kernel

private theorem box27136_4_gram1_run : box27136_4_gram0_left.bind (run row27136Orientation.signs 1 0x97a4) = box27136_4_gram1_run0 :=
  box27136_4_gram1_run0_eq

def box27136_4_gram1 : Tree 12 := .close 1 0x97a4
private theorem box27136_4_gram1_checked : box27136_4_gram1.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box27136_4_gram1_run (by decide +kernel)

private theorem box27136_4_gram2_run : box27136_4_gram0_right.bind (run row27136Orientation.signs 0 0x0) = box27136_4_gram0_right :=
  run_from_zero row27136Orientation.signs 0 box27136_4_gram0_right

private def box27136_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram0_right 0 0 3 7 (114066519206825) false).map Grid.toRows)
private def box27136_4_gram2_left : Option (Grid 12) := box27136_4_gram2_leftRows.map Grid.ofRows
private theorem box27136_4_gram2_left_eq : splitChild? row27136Orientation.signs box27136_4_gram0_right 0 0 3 7 (114066519206825) false = box27136_4_gram2_left := by decide +kernel

private def box27136_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram0_right 0 0 3 7 (114066519206825) true).map Grid.toRows)
private def box27136_4_gram2_right : Option (Grid 12) := box27136_4_gram2_rightRows.map Grid.ofRows
private theorem box27136_4_gram2_right_eq : splitChild? row27136Orientation.signs box27136_4_gram0_right 0 0 3 7 (114066519206825) true = box27136_4_gram2_right := by decide +kernel

private def box27136_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram2_left.bind (run row27136Orientation.signs 32 0x543154a753a774a573a5a37575a35341543154a753a773a575a354a353a773a553a773a575a375b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b375bab7a3))).map Grid.toRows)
private def box27136_4_gram3_run0 : Option (Grid 12) := box27136_4_gram3_run0Rows.map Grid.ofRows
private theorem box27136_4_gram3_run0_eq : (box27136_4_gram2_left.bind (run row27136Orientation.signs 32 0x543154a753a774a573a5a37575a35341543154a753a773a575a354a353a773a553a773a575a375b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b375bab7a3)) = box27136_4_gram3_run0 := by decide +kernel

private def box27136_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram3_run0.bind (run row27136Orientation.signs 10 0x543154a753a774a573a5a37575a35341543154a7))).map Grid.toRows)
private def box27136_4_gram3_run32 : Option (Grid 12) := box27136_4_gram3_run32Rows.map Grid.ofRows
private theorem box27136_4_gram3_run32_eq : (box27136_4_gram3_run0.bind (run row27136Orientation.signs 10 0x543154a753a774a573a5a37575a35341543154a7)) = box27136_4_gram3_run32 := by decide +kernel

private theorem box27136_4_gram3_run : box27136_4_gram2_left.bind (run row27136Orientation.signs 42 0x543154a753a774a573a5a37575a35341543154a753a773a575a354a353a773a553a773a575a375b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b375bab7a3) = box27136_4_gram3_run32 :=
  run_from_eq row27136Orientation.signs 32 10 0x543154a753a774a573a5a37575a35341543154a753a773a575a354a353a773a553a773a575a375b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b375bab7a3 box27136_4_gram3_run0_eq (box27136_4_gram3_run32_eq)

def box27136_4_gram3 : Tree 12 := .close 42 0x543154a753a774a573a5a37575a35341543154a753a773a575a354a353a773a553a773a575a375b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b3b7a3b7a8a8b773a575b375bab7a3
private theorem box27136_4_gram3_checked : box27136_4_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27136_4_gram3_run (by decide +kernel)

private theorem box27136_4_gram4_run : box27136_4_gram2_right.bind (run row27136Orientation.signs 0 0x0) = box27136_4_gram2_right :=
  run_from_zero row27136Orientation.signs 0 box27136_4_gram2_right

private def box27136_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram2_right 0 0 4 7 (-64667121266218) false).map Grid.toRows)
private def box27136_4_gram4_left : Option (Grid 12) := box27136_4_gram4_leftRows.map Grid.ofRows
private theorem box27136_4_gram4_left_eq : splitChild? row27136Orientation.signs box27136_4_gram2_right 0 0 4 7 (-64667121266218) false = box27136_4_gram4_left := by decide +kernel

private def box27136_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram2_right 0 0 4 7 (-64667121266218) true).map Grid.toRows)
private def box27136_4_gram4_right : Option (Grid 12) := box27136_4_gram4_rightRows.map Grid.ofRows
private theorem box27136_4_gram4_right_eq : splitChild? row27136Orientation.signs box27136_4_gram2_right 0 0 4 7 (-64667121266218) true = box27136_4_gram4_right := by decide +kernel

private def box27136_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram4_left.bind (run row27136Orientation.signs 2 0x64977194))).map Grid.toRows)
private def box27136_4_gram5_run0 : Option (Grid 12) := box27136_4_gram5_run0Rows.map Grid.ofRows
private theorem box27136_4_gram5_run0_eq : (box27136_4_gram4_left.bind (run row27136Orientation.signs 2 0x64977194)) = box27136_4_gram5_run0 := by decide +kernel

private theorem box27136_4_gram5_run : box27136_4_gram4_left.bind (run row27136Orientation.signs 2 0x64977194) = box27136_4_gram5_run0 :=
  box27136_4_gram5_run0_eq

private def box27136_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram5_run0 0 0 3 7 (151782356168295) false).map Grid.toRows)
private def box27136_4_gram5_left : Option (Grid 12) := box27136_4_gram5_leftRows.map Grid.ofRows
private theorem box27136_4_gram5_left_eq : splitChild? row27136Orientation.signs box27136_4_gram5_run0 0 0 3 7 (151782356168295) false = box27136_4_gram5_left := by decide +kernel

private def box27136_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram5_run0 0 0 3 7 (151782356168295) true).map Grid.toRows)
private def box27136_4_gram5_right : Option (Grid 12) := box27136_4_gram5_rightRows.map Grid.ofRows
private theorem box27136_4_gram5_right_eq : splitChild? row27136Orientation.signs box27136_4_gram5_run0 0 0 3 7 (151782356168295) true = box27136_4_gram5_right := by decide +kernel

private def box27136_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram5_left.bind (run row27136Orientation.signs 1 0x8473))).map Grid.toRows)
private def box27136_4_gram6_run0 : Option (Grid 12) := box27136_4_gram6_run0Rows.map Grid.ofRows
private theorem box27136_4_gram6_run0_eq : (box27136_4_gram5_left.bind (run row27136Orientation.signs 1 0x8473)) = box27136_4_gram6_run0 := by decide +kernel

private theorem box27136_4_gram6_run : box27136_4_gram5_left.bind (run row27136Orientation.signs 1 0x8473) = box27136_4_gram6_run0 :=
  box27136_4_gram6_run0_eq

private def box27136_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram6_run0 0 0 4 7 (-88048211935372) false).map Grid.toRows)
private def box27136_4_gram6_left : Option (Grid 12) := box27136_4_gram6_leftRows.map Grid.ofRows
private theorem box27136_4_gram6_left_eq : splitChild? row27136Orientation.signs box27136_4_gram6_run0 0 0 4 7 (-88048211935372) false = box27136_4_gram6_left := by decide +kernel

private def box27136_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram6_run0 0 0 4 7 (-88048211935372) true).map Grid.toRows)
private def box27136_4_gram6_right : Option (Grid 12) := box27136_4_gram6_rightRows.map Grid.ofRows
private theorem box27136_4_gram6_right_eq : splitChild? row27136Orientation.signs box27136_4_gram6_run0 0 0 4 7 (-88048211935372) true = box27136_4_gram6_right := by decide +kernel

private def box27136_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram6_left.bind (run row27136Orientation.signs 12 0xb296b9a3b2a3927032707340a29797a47094a97490747043))).map Grid.toRows)
private def box27136_4_gram7_run0 : Option (Grid 12) := box27136_4_gram7_run0Rows.map Grid.ofRows
private theorem box27136_4_gram7_run0_eq : (box27136_4_gram6_left.bind (run row27136Orientation.signs 12 0xb296b9a3b2a3927032707340a29797a47094a97490747043)) = box27136_4_gram7_run0 := by decide +kernel

private theorem box27136_4_gram7_run : box27136_4_gram6_left.bind (run row27136Orientation.signs 12 0xb296b9a3b2a3927032707340a29797a47094a97490747043) = box27136_4_gram7_run0 :=
  box27136_4_gram7_run0_eq

def box27136_4_gram7 : Tree 12 := .close 12 0xb296b9a3b2a3927032707340a29797a47094a97490747043
private theorem box27136_4_gram7_checked : box27136_4_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27136_4_gram7_run (by decide +kernel)

private def box27136_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram6_right.bind (run row27136Orientation.signs 11 0x904393bab9a38043a04193bab9a393ba71a4a194a974))).map Grid.toRows)
private def box27136_4_gram8_run0 : Option (Grid 12) := box27136_4_gram8_run0Rows.map Grid.ofRows
private theorem box27136_4_gram8_run0_eq : (box27136_4_gram6_right.bind (run row27136Orientation.signs 11 0x904393bab9a38043a04193bab9a393ba71a4a194a974)) = box27136_4_gram8_run0 := by decide +kernel

private theorem box27136_4_gram8_run : box27136_4_gram6_right.bind (run row27136Orientation.signs 11 0x904393bab9a38043a04193bab9a393ba71a4a194a974) = box27136_4_gram8_run0 :=
  box27136_4_gram8_run0_eq

private def box27136_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram8_run0 0 0 3 7 (132924437687560) false).map Grid.toRows)
private def box27136_4_gram8_left : Option (Grid 12) := box27136_4_gram8_leftRows.map Grid.ofRows
private theorem box27136_4_gram8_left_eq : splitChild? row27136Orientation.signs box27136_4_gram8_run0 0 0 3 7 (132924437687560) false = box27136_4_gram8_left := by decide +kernel

private def box27136_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram8_run0 0 0 3 7 (132924437687560) true).map Grid.toRows)
private def box27136_4_gram8_right : Option (Grid 12) := box27136_4_gram8_rightRows.map Grid.ofRows
private theorem box27136_4_gram8_right_eq : splitChild? row27136Orientation.signs box27136_4_gram8_run0 0 0 3 7 (132924437687560) true = box27136_4_gram8_right := by decide +kernel

private def box27136_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram8_left.bind (run row27136Orientation.signs 32 0xb1a5a174ba32b13271323240213032ba42a7b296a2b3324092a742a7b296a2b392712190324092a742a7b2969276a2b37692927121903210b2969276769292712190218082738073))).map Grid.toRows)
private def box27136_4_gram9_run0 : Option (Grid 12) := box27136_4_gram9_run0Rows.map Grid.ofRows
private theorem box27136_4_gram9_run0_eq : (box27136_4_gram8_left.bind (run row27136Orientation.signs 32 0xb1a5a174ba32b13271323240213032ba42a7b296a2b3324092a742a7b296a2b392712190324092a742a7b2969276a2b37692927121903210b2969276769292712190218082738073)) = box27136_4_gram9_run0 := by decide +kernel

private def box27136_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram9_run0.bind (run row27136Orientation.signs 4 0xb1a5a174ba32b132))).map Grid.toRows)
private def box27136_4_gram9_run32 : Option (Grid 12) := box27136_4_gram9_run32Rows.map Grid.ofRows
private theorem box27136_4_gram9_run32_eq : (box27136_4_gram9_run0.bind (run row27136Orientation.signs 4 0xb1a5a174ba32b132)) = box27136_4_gram9_run32 := by decide +kernel

private theorem box27136_4_gram9_run : box27136_4_gram8_left.bind (run row27136Orientation.signs 36 0xb1a5a174ba32b13271323240213032ba42a7b296a2b3324092a742a7b296a2b392712190324092a742a7b2969276a2b37692927121903210b2969276769292712190218082738073) = box27136_4_gram9_run32 :=
  run_from_eq row27136Orientation.signs 32 4 0xb1a5a174ba32b13271323240213032ba42a7b296a2b3324092a742a7b296a2b392712190324092a742a7b2969276a2b37692927121903210b2969276769292712190218082738073 box27136_4_gram9_run0_eq (box27136_4_gram9_run32_eq)

def box27136_4_gram9 : Tree 12 := .close 36 0xb1a5a174ba32b13271323240213032ba42a7b296a2b3324092a742a7b296a2b392712190324092a742a7b2969276a2b37692927121903210b2969276769292712190218082738073
private theorem box27136_4_gram9_checked : box27136_4_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27136_4_gram9_run (by decide +kernel)

private def box27136_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram8_right.bind (run row27136Orientation.signs 32 0x927676a4a6b37692649292818271423142302130632032ba63a960a9a697a297b2969276a974b9a37692607297819271219032707140639493749174907471437043))).map Grid.toRows)
private def box27136_4_gram10_run0 : Option (Grid 12) := box27136_4_gram10_run0Rows.map Grid.ofRows
private theorem box27136_4_gram10_run0_eq : (box27136_4_gram8_right.bind (run row27136Orientation.signs 32 0x927676a4a6b37692649292818271423142302130632032ba63a960a9a697a297b2969276a974b9a37692607297819271219032707140639493749174907471437043)) = box27136_4_gram10_run0 := by decide +kernel

private def box27136_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram10_run0.bind (run row27136Orientation.signs 1 0x9276))).map Grid.toRows)
private def box27136_4_gram10_run32 : Option (Grid 12) := box27136_4_gram10_run32Rows.map Grid.ofRows
private theorem box27136_4_gram10_run32_eq : (box27136_4_gram10_run0.bind (run row27136Orientation.signs 1 0x9276)) = box27136_4_gram10_run32 := by decide +kernel

private theorem box27136_4_gram10_run : box27136_4_gram8_right.bind (run row27136Orientation.signs 33 0x927676a4a6b37692649292818271423142302130632032ba63a960a9a697a297b2969276a974b9a37692607297819271219032707140639493749174907471437043) = box27136_4_gram10_run32 :=
  run_from_eq row27136Orientation.signs 32 1 0x927676a4a6b37692649292818271423142302130632032ba63a960a9a697a297b2969276a974b9a37692607297819271219032707140639493749174907471437043 box27136_4_gram10_run0_eq (box27136_4_gram10_run32_eq)

def box27136_4_gram10 : Tree 12 := .close 33 0x927676a4a6b37692649292818271423142302130632032ba63a960a9a697a297b2969276a974b9a37692607297819271219032707140639493749174907471437043
private theorem box27136_4_gram10_checked : box27136_4_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27136_4_gram10_run (by decide +kernel)

def box27136_4_gram8 : Tree 12 := .split 11 0x904393bab9a38043a04193bab9a393ba71a4a194a974 3 7 (132924437687560) box27136_4_gram9 box27136_4_gram10
private theorem box27136_4_gram8_checked : box27136_4_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27136_4_gram8_run box27136_4_gram8_left_eq box27136_4_gram8_right_eq box27136_4_gram9_checked box27136_4_gram10_checked

def box27136_4_gram6 : Tree 12 := .split 1 0x8473 4 7 (-88048211935372) box27136_4_gram7 box27136_4_gram8
private theorem box27136_4_gram6_checked : box27136_4_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box27136_4_gram6_run box27136_4_gram6_left_eq box27136_4_gram6_right_eq box27136_4_gram7_checked box27136_4_gram8_checked

private def box27136_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram5_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_4_gram11_run0 : Option (Grid 12) := box27136_4_gram11_run0Rows.map Grid.ofRows
private theorem box27136_4_gram11_run0_eq : (box27136_4_gram5_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_4_gram11_run0 := by decide +kernel

private theorem box27136_4_gram11_run : box27136_4_gram5_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_4_gram11_run0 :=
  box27136_4_gram11_run0_eq

def box27136_4_gram11 : Tree 12 := .close 1 0x7043
private theorem box27136_4_gram11_checked : box27136_4_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box27136_4_gram11_run (by decide +kernel)

def box27136_4_gram5 : Tree 12 := .split 2 0x64977194 3 7 (151782356168295) box27136_4_gram6 box27136_4_gram11
private theorem box27136_4_gram5_checked : box27136_4_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box27136_4_gram5_run box27136_4_gram5_left_eq box27136_4_gram5_right_eq box27136_4_gram6_checked box27136_4_gram11_checked

private def box27136_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram4_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974))).map Grid.toRows)
private def box27136_4_gram12_run0 : Option (Grid 12) := box27136_4_gram12_run0Rows.map Grid.ofRows
private theorem box27136_4_gram12_run0_eq : (box27136_4_gram4_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974)) = box27136_4_gram12_run0 := by decide +kernel

private theorem box27136_4_gram12_run : box27136_4_gram4_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974) = box27136_4_gram12_run0 :=
  box27136_4_gram12_run0_eq

private def box27136_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram12_run0 0 0 3 7 (159850790940001) false).map Grid.toRows)
private def box27136_4_gram12_left : Option (Grid 12) := box27136_4_gram12_leftRows.map Grid.ofRows
private theorem box27136_4_gram12_left_eq : splitChild? row27136Orientation.signs box27136_4_gram12_run0 0 0 3 7 (159850790940001) false = box27136_4_gram12_left := by decide +kernel

private def box27136_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram12_run0 0 0 3 7 (159850790940001) true).map Grid.toRows)
private def box27136_4_gram12_right : Option (Grid 12) := box27136_4_gram12_rightRows.map Grid.ofRows
private theorem box27136_4_gram12_right_eq : splitChild? row27136Orientation.signs box27136_4_gram12_run0 0 0 3 7 (159850790940001) true = box27136_4_gram12_right := by decide +kernel

private theorem box27136_4_gram13_run : box27136_4_gram12_left.bind (run row27136Orientation.signs 0 0x0) = box27136_4_gram12_left :=
  run_from_zero row27136Orientation.signs 0 box27136_4_gram12_left

private def box27136_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram12_left 0 0 4 7 (-41286030597064) false).map Grid.toRows)
private def box27136_4_gram13_left : Option (Grid 12) := box27136_4_gram13_leftRows.map Grid.ofRows
private theorem box27136_4_gram13_left_eq : splitChild? row27136Orientation.signs box27136_4_gram12_left 0 0 4 7 (-41286030597064) false = box27136_4_gram13_left := by decide +kernel

private def box27136_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram12_left 0 0 4 7 (-41286030597064) true).map Grid.toRows)
private def box27136_4_gram13_right : Option (Grid 12) := box27136_4_gram13_rightRows.map Grid.ofRows
private theorem box27136_4_gram13_right_eq : splitChild? row27136Orientation.signs box27136_4_gram12_left 0 0 4 7 (-41286030597064) true = box27136_4_gram13_right := by decide +kernel

private def box27136_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram13_left.bind (run row27136Orientation.signs 6 0xb9a393bab9a3b0a3a094a974))).map Grid.toRows)
private def box27136_4_gram14_run0 : Option (Grid 12) := box27136_4_gram14_run0Rows.map Grid.ofRows
private theorem box27136_4_gram14_run0_eq : (box27136_4_gram13_left.bind (run row27136Orientation.signs 6 0xb9a393bab9a3b0a3a094a974)) = box27136_4_gram14_run0 := by decide +kernel

private theorem box27136_4_gram14_run : box27136_4_gram13_left.bind (run row27136Orientation.signs 6 0xb9a393bab9a3b0a3a094a974) = box27136_4_gram14_run0 :=
  box27136_4_gram14_run0_eq

private def box27136_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram14_run0 0 0 3 7 (136958655073413) false).map Grid.toRows)
private def box27136_4_gram14_left : Option (Grid 12) := box27136_4_gram14_leftRows.map Grid.ofRows
private theorem box27136_4_gram14_left_eq : splitChild? row27136Orientation.signs box27136_4_gram14_run0 0 0 3 7 (136958655073413) false = box27136_4_gram14_left := by decide +kernel

private def box27136_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram14_run0 0 0 3 7 (136958655073413) true).map Grid.toRows)
private def box27136_4_gram14_right : Option (Grid 12) := box27136_4_gram14_rightRows.map Grid.ofRows
private theorem box27136_4_gram14_right_eq : splitChild? row27136Orientation.signs box27136_4_gram14_run0 0 0 3 7 (136958655073413) true = box27136_4_gram14_right := by decide +kernel

private def box27136_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram14_left.bind (run row27136Orientation.signs 1 0x8073))).map Grid.toRows)
private def box27136_4_gram15_run0 : Option (Grid 12) := box27136_4_gram15_run0Rows.map Grid.ofRows
private theorem box27136_4_gram15_run0_eq : (box27136_4_gram14_left.bind (run row27136Orientation.signs 1 0x8073)) = box27136_4_gram15_run0 := by decide +kernel

private theorem box27136_4_gram15_run : box27136_4_gram14_left.bind (run row27136Orientation.signs 1 0x8073) = box27136_4_gram15_run0 :=
  box27136_4_gram15_run0_eq

private def box27136_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram15_run0 0 0 4 7 (-52976575931641) false).map Grid.toRows)
private def box27136_4_gram15_left : Option (Grid 12) := box27136_4_gram15_leftRows.map Grid.ofRows
private theorem box27136_4_gram15_left_eq : splitChild? row27136Orientation.signs box27136_4_gram15_run0 0 0 4 7 (-52976575931641) false = box27136_4_gram15_left := by decide +kernel

private def box27136_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram15_run0 0 0 4 7 (-52976575931641) true).map Grid.toRows)
private def box27136_4_gram15_right : Option (Grid 12) := box27136_4_gram15_rightRows.map Grid.ofRows
private theorem box27136_4_gram15_right_eq : splitChild? row27136Orientation.signs box27136_4_gram15_run0 0 0 4 7 (-52976575931641) true = box27136_4_gram15_right := by decide +kernel

private def box27136_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram15_left.bind (run row27136Orientation.signs 32 0xa9b2b96292bab2a992a7b2969276a274a2b3769292818271423132402130321032ba42a7b2969276a2b376922190321092a7b296a2b392712190321092a7b296a2b3927121903210b29692769043769292712190218093bab9a3827390438043321093ba71a4a1947194a9748473))).map Grid.toRows)
private def box27136_4_gram16_run0 : Option (Grid 12) := box27136_4_gram16_run0Rows.map Grid.ofRows
private theorem box27136_4_gram16_run0_eq : (box27136_4_gram15_left.bind (run row27136Orientation.signs 32 0xa9b2b96292bab2a992a7b2969276a274a2b3769292818271423132402130321032ba42a7b2969276a2b376922190321092a7b296a2b392712190321092a7b296a2b3927121903210b29692769043769292712190218093bab9a3827390438043321093ba71a4a1947194a9748473)) = box27136_4_gram16_run0 := by decide +kernel

private def box27136_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram16_run0.bind (run row27136Orientation.signs 23 0xa9b2b96292bab2a992a7b2969276a274a2b3769292818271423132402130321032ba42a7b2969276a2b376922190))).map Grid.toRows)
private def box27136_4_gram16_run32 : Option (Grid 12) := box27136_4_gram16_run32Rows.map Grid.ofRows
private theorem box27136_4_gram16_run32_eq : (box27136_4_gram16_run0.bind (run row27136Orientation.signs 23 0xa9b2b96292bab2a992a7b2969276a274a2b3769292818271423132402130321032ba42a7b2969276a2b376922190)) = box27136_4_gram16_run32 := by decide +kernel

private theorem box27136_4_gram16_run : box27136_4_gram15_left.bind (run row27136Orientation.signs 55 0xa9b2b96292bab2a992a7b2969276a274a2b3769292818271423132402130321032ba42a7b2969276a2b376922190321092a7b296a2b392712190321092a7b296a2b3927121903210b29692769043769292712190218093bab9a3827390438043321093ba71a4a1947194a9748473) = box27136_4_gram16_run32 :=
  run_from_eq row27136Orientation.signs 32 23 0xa9b2b96292bab2a992a7b2969276a274a2b3769292818271423132402130321032ba42a7b2969276a2b376922190321092a7b296a2b392712190321092a7b296a2b3927121903210b29692769043769292712190218093bab9a3827390438043321093ba71a4a1947194a9748473 box27136_4_gram16_run0_eq (box27136_4_gram16_run32_eq)

def box27136_4_gram16 : Tree 12 := .close 55 0xa9b2b96292bab2a992a7b2969276a274a2b3769292818271423132402130321032ba42a7b2969276a2b376922190321092a7b296a2b392712190321092a7b296a2b3927121903210b29692769043769292712190218093bab9a3827390438043321093ba71a4a1947194a9748473
private theorem box27136_4_gram16_checked : box27136_4_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box27136_4_gram16_run (by decide +kernel)

private def box27136_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram15_right.bind (run row27136Orientation.signs 25 0x70bab7a9b0a970a4a974a0749074a9b3b9a3b783ba539043978170417140713093bab39871a4a194a094a974937490747043))).map Grid.toRows)
private def box27136_4_gram17_run0 : Option (Grid 12) := box27136_4_gram17_run0Rows.map Grid.ofRows
private theorem box27136_4_gram17_run0_eq : (box27136_4_gram15_right.bind (run row27136Orientation.signs 25 0x70bab7a9b0a970a4a974a0749074a9b3b9a3b783ba539043978170417140713093bab39871a4a194a094a974937490747043)) = box27136_4_gram17_run0 := by decide +kernel

private theorem box27136_4_gram17_run : box27136_4_gram15_right.bind (run row27136Orientation.signs 25 0x70bab7a9b0a970a4a974a0749074a9b3b9a3b783ba539043978170417140713093bab39871a4a194a094a974937490747043) = box27136_4_gram17_run0 :=
  box27136_4_gram17_run0_eq

def box27136_4_gram17 : Tree 12 := .close 25 0x70bab7a9b0a970a4a974a0749074a9b3b9a3b783ba539043978170417140713093bab39871a4a194a094a974937490747043
private theorem box27136_4_gram17_checked : box27136_4_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box27136_4_gram17_run (by decide +kernel)

def box27136_4_gram15 : Tree 12 := .split 1 0x8073 4 7 (-52976575931641) box27136_4_gram16 box27136_4_gram17
private theorem box27136_4_gram15_checked : box27136_4_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box27136_4_gram15_run box27136_4_gram15_left_eq box27136_4_gram15_right_eq box27136_4_gram16_checked box27136_4_gram17_checked

private def box27136_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram14_right.bind (run row27136Orientation.signs 20 0x82732180321082732180321082732180321082732180321080436072218071308473827380737043))).map Grid.toRows)
private def box27136_4_gram18_run0 : Option (Grid 12) := box27136_4_gram18_run0Rows.map Grid.ofRows
private theorem box27136_4_gram18_run0_eq : (box27136_4_gram14_right.bind (run row27136Orientation.signs 20 0x82732180321082732180321082732180321082732180321080436072218071308473827380737043)) = box27136_4_gram18_run0 := by decide +kernel

private theorem box27136_4_gram18_run : box27136_4_gram14_right.bind (run row27136Orientation.signs 20 0x82732180321082732180321082732180321082732180321080436072218071308473827380737043) = box27136_4_gram18_run0 :=
  box27136_4_gram18_run0_eq

private def box27136_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram18_run0 0 0 4 7 (-52976575931641) false).map Grid.toRows)
private def box27136_4_gram18_left : Option (Grid 12) := box27136_4_gram18_leftRows.map Grid.ofRows
private theorem box27136_4_gram18_left_eq : splitChild? row27136Orientation.signs box27136_4_gram18_run0 0 0 4 7 (-52976575931641) false = box27136_4_gram18_left := by decide +kernel

private def box27136_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram18_run0 0 0 4 7 (-52976575931641) true).map Grid.toRows)
private def box27136_4_gram18_right : Option (Grid 12) := box27136_4_gram18_rightRows.map Grid.ofRows
private theorem box27136_4_gram18_right_eq : splitChild? row27136Orientation.signs box27136_4_gram18_run0 0 0 4 7 (-52976575931641) true = box27136_4_gram18_right := by decide +kernel

private def box27136_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram18_left.bind (run row27136Orientation.signs 32 0x927676a4a6b364926472423121306320321092ba32ba63a960a992a742a7a697b2966394a974a2b3b9a37692a67297819271a041213032ba6497b296a974a1749174a2b3b9a390437692607297819271218032707140b29671a4a194a97493748273704392813210))).map Grid.toRows)
private def box27136_4_gram19_run0 : Option (Grid 12) := box27136_4_gram19_run0Rows.map Grid.ofRows
private theorem box27136_4_gram19_run0_eq : (box27136_4_gram18_left.bind (run row27136Orientation.signs 32 0x927676a4a6b364926472423121306320321092ba32ba63a960a992a742a7a697b2966394a974a2b3b9a37692a67297819271a041213032ba6497b296a974a1749174a2b3b9a390437692607297819271218032707140b29671a4a194a97493748273704392813210)) = box27136_4_gram19_run0 := by decide +kernel

private def box27136_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram19_run0.bind (run row27136Orientation.signs 20 0x927676a4a6b364926472423121306320321092ba32ba63a960a992a742a7a697b2966394a974a2b3))).map Grid.toRows)
private def box27136_4_gram19_run32 : Option (Grid 12) := box27136_4_gram19_run32Rows.map Grid.ofRows
private theorem box27136_4_gram19_run32_eq : (box27136_4_gram19_run0.bind (run row27136Orientation.signs 20 0x927676a4a6b364926472423121306320321092ba32ba63a960a992a742a7a697b2966394a974a2b3)) = box27136_4_gram19_run32 := by decide +kernel

private theorem box27136_4_gram19_run : box27136_4_gram18_left.bind (run row27136Orientation.signs 52 0x927676a4a6b364926472423121306320321092ba32ba63a960a992a742a7a697b2966394a974a2b3b9a37692a67297819271a041213032ba6497b296a974a1749174a2b3b9a390437692607297819271218032707140b29671a4a194a97493748273704392813210) = box27136_4_gram19_run32 :=
  run_from_eq row27136Orientation.signs 32 20 0x927676a4a6b364926472423121306320321092ba32ba63a960a992a742a7a697b2966394a974a2b3b9a37692a67297819271a041213032ba6497b296a974a1749174a2b3b9a390437692607297819271218032707140b29671a4a194a97493748273704392813210 box27136_4_gram19_run0_eq (box27136_4_gram19_run32_eq)

def box27136_4_gram19 : Tree 12 := .close 52 0x927676a4a6b364926472423121306320321092ba32ba63a960a992a742a7a697b2966394a974a2b3b9a37692a67297819271a041213032ba6497b296a974a1749174a2b3b9a390437692607297819271218032707140b29671a4a194a97493748273704392813210
private theorem box27136_4_gram19_checked : box27136_4_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box27136_4_gram19_run (by decide +kernel)

private def box27136_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram18_right.bind (run row27136Orientation.signs 32 0x32ba42a7a6976497b296927663946094a2b360b27692647290628291928182712130321032ba42a76497b2969276a2b360b276922130321032bab0a992a7b2969276a2b37692a072213032ba92a7b296a2b392a7b296a2b3321092a7b296a2b392a7b296a2b32180321092a7b296a2b3904382712180321092a7b296a2b3b9a3927182712180321093bab296b9a39271827121808271218093ba71a4a194a974827371403210))).map Grid.toRows)
private def box27136_4_gram20_run0 : Option (Grid 12) := box27136_4_gram20_run0Rows.map Grid.ofRows
private theorem box27136_4_gram20_run0_eq : (box27136_4_gram18_right.bind (run row27136Orientation.signs 32 0x32ba42a7a6976497b296927663946094a2b360b27692647290628291928182712130321032ba42a76497b2969276a2b360b276922130321032bab0a992a7b2969276a2b37692a072213032ba92a7b296a2b392a7b296a2b3321092a7b296a2b392a7b296a2b32180321092a7b296a2b3904382712180321092a7b296a2b3b9a3927182712180321093bab296b9a39271827121808271218093ba71a4a194a974827371403210)) = box27136_4_gram20_run0 := by decide +kernel

private def box27136_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram20_run0.bind (run row27136Orientation.signs 32 0x32ba42a7a6976497b296927663946094a2b360b27692647290628291928182712130321032ba42a76497b2969276a2b360b276922130321032bab0a992a7b2969276a2b37692a072213032ba92a7b296a2b392a7b296a2b3321092a7b296a2b392a7b296a2b3))).map Grid.toRows)
private def box27136_4_gram20_run32 : Option (Grid 12) := box27136_4_gram20_run32Rows.map Grid.ofRows
private theorem box27136_4_gram20_run32_eq : (box27136_4_gram20_run0.bind (run row27136Orientation.signs 32 0x32ba42a7a6976497b296927663946094a2b360b27692647290628291928182712130321032ba42a76497b2969276a2b360b276922130321032bab0a992a7b2969276a2b37692a072213032ba92a7b296a2b392a7b296a2b3321092a7b296a2b392a7b296a2b3)) = box27136_4_gram20_run32 := by decide +kernel

private def box27136_4_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram20_run32.bind (run row27136Orientation.signs 19 0x32ba42a7a6976497b296927663946094a2b360b27692647290628291928182712130321032ba))).map Grid.toRows)
private def box27136_4_gram20_run64 : Option (Grid 12) := box27136_4_gram20_run64Rows.map Grid.ofRows
private theorem box27136_4_gram20_run64_eq : (box27136_4_gram20_run32.bind (run row27136Orientation.signs 19 0x32ba42a7a6976497b296927663946094a2b360b27692647290628291928182712130321032ba)) = box27136_4_gram20_run64 := by decide +kernel

private theorem box27136_4_gram20_run : box27136_4_gram18_right.bind (run row27136Orientation.signs 83 0x32ba42a7a6976497b296927663946094a2b360b27692647290628291928182712130321032ba42a76497b2969276a2b360b276922130321032bab0a992a7b2969276a2b37692a072213032ba92a7b296a2b392a7b296a2b3321092a7b296a2b392a7b296a2b32180321092a7b296a2b3904382712180321092a7b296a2b3b9a3927182712180321093bab296b9a39271827121808271218093ba71a4a194a974827371403210) = box27136_4_gram20_run64 :=
  run_from_eq row27136Orientation.signs 32 51 0x32ba42a7a6976497b296927663946094a2b360b27692647290628291928182712130321032ba42a76497b2969276a2b360b276922130321032bab0a992a7b2969276a2b37692a072213032ba92a7b296a2b392a7b296a2b3321092a7b296a2b392a7b296a2b32180321092a7b296a2b3904382712180321092a7b296a2b3b9a3927182712180321093bab296b9a39271827121808271218093ba71a4a194a974827371403210 box27136_4_gram20_run0_eq (run_from_eq row27136Orientation.signs 32 19 0x32ba42a7a6976497b296927663946094a2b360b27692647290628291928182712130321032ba42a76497b2969276a2b360b276922130321032bab0a992a7b2969276a2b37692a072213032ba92a7b296a2b392a7b296a2b3321092a7b296a2b392a7b296a2b3 box27136_4_gram20_run32_eq (box27136_4_gram20_run64_eq))

private def box27136_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram20_run64 0 0 3 7 (148404723006707) false).map Grid.toRows)
private def box27136_4_gram20_left : Option (Grid 12) := box27136_4_gram20_leftRows.map Grid.ofRows
private theorem box27136_4_gram20_left_eq : splitChild? row27136Orientation.signs box27136_4_gram20_run64 0 0 3 7 (148404723006707) false = box27136_4_gram20_left := by decide +kernel

private def box27136_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram20_run64 0 0 3 7 (148404723006707) true).map Grid.toRows)
private def box27136_4_gram20_right : Option (Grid 12) := box27136_4_gram20_rightRows.map Grid.ofRows
private theorem box27136_4_gram20_right_eq : splitChild? row27136Orientation.signs box27136_4_gram20_run64 0 0 3 7 (148404723006707) true = box27136_4_gram20_right := by decide +kernel

private def box27136_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram20_left.bind (run row27136Orientation.signs 32 0x927676a4a6b364727642978192818271423121306320321032ba63a942a7a6976497b2966094a6b3a2b371436472906276428291928182714231213063203210))).map Grid.toRows)
private def box27136_4_gram21_run0 : Option (Grid 12) := box27136_4_gram21_run0Rows.map Grid.ofRows
private theorem box27136_4_gram21_run0_eq : (box27136_4_gram20_left.bind (run row27136Orientation.signs 32 0x927676a4a6b364727642978192818271423121306320321032ba63a942a7a6976497b2966094a6b3a2b371436472906276428291928182714231213063203210)) = box27136_4_gram21_run0 := by decide +kernel

private theorem box27136_4_gram21_run : box27136_4_gram20_left.bind (run row27136Orientation.signs 32 0x927676a4a6b364727642978192818271423121306320321032ba63a942a7a6976497b2966094a6b3a2b371436472906276428291928182714231213063203210) = box27136_4_gram21_run0 :=
  box27136_4_gram21_run0_eq

def box27136_4_gram21 : Tree 12 := .close 32 0x927676a4a6b364727642978192818271423121306320321032ba63a942a7a6976497b2966094a6b3a2b371436472906276428291928182714231213063203210
private theorem box27136_4_gram21_checked : box27136_4_gram21.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box27136_4_gram21_run (by decide +kernel)

private def box27136_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram20_right.bind (run row27136Orientation.signs 32 0xba63ba53a692b382a962829192818271714021306320321063a9a6973287b29692766094a6b3a2b3714370436472906276428291928182714231213063203210))).map Grid.toRows)
private def box27136_4_gram22_run0 : Option (Grid 12) := box27136_4_gram22_run0Rows.map Grid.ofRows
private theorem box27136_4_gram22_run0_eq : (box27136_4_gram20_right.bind (run row27136Orientation.signs 32 0xba63ba53a692b382a962829192818271714021306320321063a9a6973287b29692766094a6b3a2b3714370436472906276428291928182714231213063203210)) = box27136_4_gram22_run0 := by decide +kernel

private theorem box27136_4_gram22_run : box27136_4_gram20_right.bind (run row27136Orientation.signs 32 0xba63ba53a692b382a962829192818271714021306320321063a9a6973287b29692766094a6b3a2b3714370436472906276428291928182714231213063203210) = box27136_4_gram22_run0 :=
  box27136_4_gram22_run0_eq

def box27136_4_gram22 : Tree 12 := .close 32 0xba63ba53a692b382a962829192818271714021306320321063a9a6973287b29692766094a6b3a2b3714370436472906276428291928182714231213063203210
private theorem box27136_4_gram22_checked : box27136_4_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box27136_4_gram22_run (by decide +kernel)

def box27136_4_gram20 : Tree 12 := .split 83 0x32ba42a7a6976497b296927663946094a2b360b27692647290628291928182712130321032ba42a76497b2969276a2b360b276922130321032bab0a992a7b2969276a2b37692a072213032ba92a7b296a2b392a7b296a2b3321092a7b296a2b392a7b296a2b32180321092a7b296a2b3904382712180321092a7b296a2b3b9a3927182712180321093bab296b9a39271827121808271218093ba71a4a194a974827371403210 3 7 (148404723006707) box27136_4_gram21 box27136_4_gram22
private theorem box27136_4_gram20_checked : box27136_4_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box27136_4_gram20_run box27136_4_gram20_left_eq box27136_4_gram20_right_eq box27136_4_gram21_checked box27136_4_gram22_checked

def box27136_4_gram18 : Tree 12 := .split 20 0x82732180321082732180321082732180321082732180321080436072218071308473827380737043 4 7 (-52976575931641) box27136_4_gram19 box27136_4_gram20
private theorem box27136_4_gram18_checked : box27136_4_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27136_4_gram18_run box27136_4_gram18_left_eq box27136_4_gram18_right_eq box27136_4_gram19_checked box27136_4_gram20_checked

def box27136_4_gram14 : Tree 12 := .split 6 0xb9a393bab9a3b0a3a094a974 3 7 (136958655073413) box27136_4_gram15 box27136_4_gram18
private theorem box27136_4_gram14_checked : box27136_4_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box27136_4_gram14_run box27136_4_gram14_left_eq box27136_4_gram14_right_eq box27136_4_gram15_checked box27136_4_gram18_checked

private theorem box27136_4_gram23_run : box27136_4_gram13_right.bind (run row27136Orientation.signs 0 0x0) = box27136_4_gram13_right :=
  run_from_zero row27136Orientation.signs 0 box27136_4_gram13_right

private def box27136_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram13_right 0 0 3 7 (136958655073413) false).map Grid.toRows)
private def box27136_4_gram23_left : Option (Grid 12) := box27136_4_gram23_leftRows.map Grid.ofRows
private theorem box27136_4_gram23_left_eq : splitChild? row27136Orientation.signs box27136_4_gram13_right 0 0 3 7 (136958655073413) false = box27136_4_gram23_left := by decide +kernel

private def box27136_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram13_right 0 0 3 7 (136958655073413) true).map Grid.toRows)
private def box27136_4_gram23_right : Option (Grid 12) := box27136_4_gram23_rightRows.map Grid.ofRows
private theorem box27136_4_gram23_right_eq : splitChild? row27136Orientation.signs box27136_4_gram13_right 0 0 3 7 (136958655073413) true = box27136_4_gram23_right := by decide +kernel

private def box27136_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram23_left.bind (run row27136Orientation.signs 32 0x10b8b0968094b9a3b0a3ba536092a07290629281849093409140213032bab398b29670946074a2b3b9a38273ba53906292813280218093403210b39864976074b9a382737692906282919281932132802180647032106497b296927660748273814380437692928121303210b9a384738273827121808470327093749174907482738073714370437130))).map Grid.toRows)
private def box27136_4_gram24_run0 : Option (Grid 12) := box27136_4_gram24_run0Rows.map Grid.ofRows
private theorem box27136_4_gram24_run0_eq : (box27136_4_gram23_left.bind (run row27136Orientation.signs 32 0x10b8b0968094b9a3b0a3ba536092a07290629281849093409140213032bab398b29670946074a2b3b9a38273ba53906292813280218093403210b39864976074b9a382737692906282919281932132802180647032106497b296927660748273814380437692928121303210b9a384738273827121808470327093749174907482738073714370437130)) = box27136_4_gram24_run0 := by decide +kernel

private def box27136_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram24_run0.bind (run row27136Orientation.signs 32 0x10b8b0968094b9a3b0a3ba536092a07290629281849093409140213032bab398b29670946074a2b3b9a38273ba53906292813280218093403210b39864976074b9a38273769290628291))).map Grid.toRows)
private def box27136_4_gram24_run32 : Option (Grid 12) := box27136_4_gram24_run32Rows.map Grid.ofRows
private theorem box27136_4_gram24_run32_eq : (box27136_4_gram24_run0.bind (run row27136Orientation.signs 32 0x10b8b0968094b9a3b0a3ba536092a07290629281849093409140213032bab398b29670946074a2b3b9a38273ba53906292813280218093403210b39864976074b9a38273769290628291)) = box27136_4_gram24_run32 := by decide +kernel

private def box27136_4_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram24_run32.bind (run row27136Orientation.signs 5 0x10b8b0968094b9a3b0a3))).map Grid.toRows)
private def box27136_4_gram24_run64 : Option (Grid 12) := box27136_4_gram24_run64Rows.map Grid.ofRows
private theorem box27136_4_gram24_run64_eq : (box27136_4_gram24_run32.bind (run row27136Orientation.signs 5 0x10b8b0968094b9a3b0a3)) = box27136_4_gram24_run64 := by decide +kernel

private theorem box27136_4_gram24_run : box27136_4_gram23_left.bind (run row27136Orientation.signs 69 0x10b8b0968094b9a3b0a3ba536092a07290629281849093409140213032bab398b29670946074a2b3b9a38273ba53906292813280218093403210b39864976074b9a382737692906282919281932132802180647032106497b296927660748273814380437692928121303210b9a384738273827121808470327093749174907482738073714370437130) = box27136_4_gram24_run64 :=
  run_from_eq row27136Orientation.signs 32 37 0x10b8b0968094b9a3b0a3ba536092a07290629281849093409140213032bab398b29670946074a2b3b9a38273ba53906292813280218093403210b39864976074b9a382737692906282919281932132802180647032106497b296927660748273814380437692928121303210b9a384738273827121808470327093749174907482738073714370437130 box27136_4_gram24_run0_eq (run_from_eq row27136Orientation.signs 32 5 0x10b8b0968094b9a3b0a3ba536092a07290629281849093409140213032bab398b29670946074a2b3b9a38273ba53906292813280218093403210b39864976074b9a38273769290628291 box27136_4_gram24_run32_eq (box27136_4_gram24_run64_eq))

def box27136_4_gram24 : Tree 12 := .close 69 0x10b8b0968094b9a3b0a3ba536092a07290629281849093409140213032bab398b29670946074a2b3b9a38273ba53906292813280218093403210b39864976074b9a382737692906282919281932132802180647032106497b296927660748273814380437692928121303210b9a384738273827121808470327093749174907482738073714370437130
private theorem box27136_4_gram24_checked : box27136_4_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box27136_4_gram24_run (by decide +kernel)

private def box27136_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram23_right.bind (run row27136Orientation.signs 10 0x2180827332108043218071308473827380737043))).map Grid.toRows)
private def box27136_4_gram25_run0 : Option (Grid 12) := box27136_4_gram25_run0Rows.map Grid.ofRows
private theorem box27136_4_gram25_run0_eq : (box27136_4_gram23_right.bind (run row27136Orientation.signs 10 0x2180827332108043218071308473827380737043)) = box27136_4_gram25_run0 := by decide +kernel

private theorem box27136_4_gram25_run : box27136_4_gram23_right.bind (run row27136Orientation.signs 10 0x2180827332108043218071308473827380737043) = box27136_4_gram25_run0 :=
  box27136_4_gram25_run0_eq

private def box27136_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram25_run0 0 0 4 7 (-29595485262487) false).map Grid.toRows)
private def box27136_4_gram25_left : Option (Grid 12) := box27136_4_gram25_leftRows.map Grid.ofRows
private theorem box27136_4_gram25_left_eq : splitChild? row27136Orientation.signs box27136_4_gram25_run0 0 0 4 7 (-29595485262487) false = box27136_4_gram25_left := by decide +kernel

private def box27136_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram25_run0 0 0 4 7 (-29595485262487) true).map Grid.toRows)
private def box27136_4_gram25_right : Option (Grid 12) := box27136_4_gram25_rightRows.map Grid.ofRows
private theorem box27136_4_gram25_right_eq : splitChild? row27136Orientation.signs box27136_4_gram25_run0 0 0 4 7 (-29595485262487) true = box27136_4_gram25_right := by decide +kernel

private def box27136_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram25_left.bind (run row27136Orientation.signs 7 0x321093ba2180b9a38043a9748473))).map Grid.toRows)
private def box27136_4_gram26_run0 : Option (Grid 12) := box27136_4_gram26_run0Rows.map Grid.ofRows
private theorem box27136_4_gram26_run0_eq : (box27136_4_gram25_left.bind (run row27136Orientation.signs 7 0x321093ba2180b9a38043a9748473)) = box27136_4_gram26_run0 := by decide +kernel

private theorem box27136_4_gram26_run : box27136_4_gram25_left.bind (run row27136Orientation.signs 7 0x321093ba2180b9a38043a9748473) = box27136_4_gram26_run0 :=
  box27136_4_gram26_run0_eq

private def box27136_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram26_run0 0 0 3 7 (148404723006707) false).map Grid.toRows)
private def box27136_4_gram26_left : Option (Grid 12) := box27136_4_gram26_leftRows.map Grid.ofRows
private theorem box27136_4_gram26_left_eq : splitChild? row27136Orientation.signs box27136_4_gram26_run0 0 0 3 7 (148404723006707) false = box27136_4_gram26_left := by decide +kernel

private def box27136_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram26_run0 0 0 3 7 (148404723006707) true).map Grid.toRows)
private def box27136_4_gram26_right : Option (Grid 12) := box27136_4_gram26_rightRows.map Grid.ofRows
private theorem box27136_4_gram26_right_eq : splitChild? row27136Orientation.signs box27136_4_gram26_run0 0 0 3 7 (148404723006707) true = box27136_4_gram26_right := by decide +kernel

private def box27136_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram26_left.bind (run row27136Orientation.signs 20 0x742042baa2b9b4984297b296b9a38473ba539271427121808430b398937491748273807371437043))).map Grid.toRows)
private def box27136_4_gram27_run0 : Option (Grid 12) := box27136_4_gram27_run0Rows.map Grid.ofRows
private theorem box27136_4_gram27_run0_eq : (box27136_4_gram26_left.bind (run row27136Orientation.signs 20 0x742042baa2b9b4984297b296b9a38473ba539271427121808430b398937491748273807371437043)) = box27136_4_gram27_run0 := by decide +kernel

private theorem box27136_4_gram27_run : box27136_4_gram26_left.bind (run row27136Orientation.signs 20 0x742042baa2b9b4984297b296b9a38473ba539271427121808430b398937491748273807371437043) = box27136_4_gram27_run0 :=
  box27136_4_gram27_run0_eq

def box27136_4_gram27 : Tree 12 := .close 20 0x742042baa2b9b4984297b296b9a38473ba539271427121808430b398937491748273807371437043
private theorem box27136_4_gram27_checked : box27136_4_gram27.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box27136_4_gram27_run (by decide +kernel)

private def box27136_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram26_right.bind (run row27136Orientation.signs 32 0x307270323210328770949062829192818271213032103287927660747692829192818271218064979276804376926072829192818271218071409276847382738073714370437692))).map Grid.toRows)
private def box27136_4_gram28_run0 : Option (Grid 12) := box27136_4_gram28_run0Rows.map Grid.ofRows
private theorem box27136_4_gram28_run0_eq : (box27136_4_gram26_right.bind (run row27136Orientation.signs 32 0x307270323210328770949062829192818271213032103287927660747692829192818271218064979276804376926072829192818271218071409276847382738073714370437692)) = box27136_4_gram28_run0 := by decide +kernel

private def box27136_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram28_run0.bind (run row27136Orientation.signs 4 0x3072703232103287))).map Grid.toRows)
private def box27136_4_gram28_run32 : Option (Grid 12) := box27136_4_gram28_run32Rows.map Grid.ofRows
private theorem box27136_4_gram28_run32_eq : (box27136_4_gram28_run0.bind (run row27136Orientation.signs 4 0x3072703232103287)) = box27136_4_gram28_run32 := by decide +kernel

private theorem box27136_4_gram28_run : box27136_4_gram26_right.bind (run row27136Orientation.signs 36 0x307270323210328770949062829192818271213032103287927660747692829192818271218064979276804376926072829192818271218071409276847382738073714370437692) = box27136_4_gram28_run32 :=
  run_from_eq row27136Orientation.signs 32 4 0x307270323210328770949062829192818271213032103287927660747692829192818271218064979276804376926072829192818271218071409276847382738073714370437692 box27136_4_gram28_run0_eq (box27136_4_gram28_run32_eq)

def box27136_4_gram28 : Tree 12 := .close 36 0x307270323210328770949062829192818271213032103287927660747692829192818271218064979276804376926072829192818271218071409276847382738073714370437692
private theorem box27136_4_gram28_checked : box27136_4_gram28.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box27136_4_gram28_run (by decide +kernel)

def box27136_4_gram26 : Tree 12 := .split 7 0x321093ba2180b9a38043a9748473 3 7 (148404723006707) box27136_4_gram27 box27136_4_gram28
private theorem box27136_4_gram26_checked : box27136_4_gram26.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box27136_4_gram26_run box27136_4_gram26_left_eq box27136_4_gram26_right_eq box27136_4_gram27_checked box27136_4_gram28_checked

private def box27136_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram25_right.bind (run row27136Orientation.signs 24 0x312032878291213032103287927681437692829192712130321032878473829184712180917482738073714370433210))).map Grid.toRows)
private def box27136_4_gram29_run0 : Option (Grid 12) := box27136_4_gram29_run0Rows.map Grid.ofRows
private theorem box27136_4_gram29_run0_eq : (box27136_4_gram25_right.bind (run row27136Orientation.signs 24 0x312032878291213032103287927681437692829192712130321032878473829184712180917482738073714370433210)) = box27136_4_gram29_run0 := by decide +kernel

private theorem box27136_4_gram29_run : box27136_4_gram25_right.bind (run row27136Orientation.signs 24 0x312032878291213032103287927681437692829192712130321032878473829184712180917482738073714370433210) = box27136_4_gram29_run0 :=
  box27136_4_gram29_run0_eq

def box27136_4_gram29 : Tree 12 := .close 24 0x312032878291213032103287927681437692829192712130321032878473829184712180917482738073714370433210
private theorem box27136_4_gram29_checked : box27136_4_gram29.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box27136_4_gram29_run (by decide +kernel)

def box27136_4_gram25 : Tree 12 := .split 10 0x2180827332108043218071308473827380737043 4 7 (-29595485262487) box27136_4_gram26 box27136_4_gram29
private theorem box27136_4_gram25_checked : box27136_4_gram25.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box27136_4_gram25_run box27136_4_gram25_left_eq box27136_4_gram25_right_eq box27136_4_gram26_checked box27136_4_gram29_checked

def box27136_4_gram23 : Tree 12 := .split 0 0x0 3 7 (136958655073413) box27136_4_gram24 box27136_4_gram25
private theorem box27136_4_gram23_checked : box27136_4_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box27136_4_gram23_run box27136_4_gram23_left_eq box27136_4_gram23_right_eq box27136_4_gram24_checked box27136_4_gram25_checked

def box27136_4_gram13 : Tree 12 := .split 0 0x0 4 7 (-41286030597064) box27136_4_gram14 box27136_4_gram23
private theorem box27136_4_gram13_checked : box27136_4_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box27136_4_gram13_run box27136_4_gram13_left_eq box27136_4_gram13_right_eq box27136_4_gram14_checked box27136_4_gram23_checked

private def box27136_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram12_right.bind (run row27136Orientation.signs 7 0x8273213032107130213032877043))).map Grid.toRows)
private def box27136_4_gram30_run0 : Option (Grid 12) := box27136_4_gram30_run0Rows.map Grid.ofRows
private theorem box27136_4_gram30_run0_eq : (box27136_4_gram12_right.bind (run row27136Orientation.signs 7 0x8273213032107130213032877043)) = box27136_4_gram30_run0 := by decide +kernel

private theorem box27136_4_gram30_run : box27136_4_gram12_right.bind (run row27136Orientation.signs 7 0x8273213032107130213032877043) = box27136_4_gram30_run0 :=
  box27136_4_gram30_run0_eq

private def box27136_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram30_run0 0 0 4 7 (-41286030597064) false).map Grid.toRows)
private def box27136_4_gram30_left : Option (Grid 12) := box27136_4_gram30_leftRows.map Grid.ofRows
private theorem box27136_4_gram30_left_eq : splitChild? row27136Orientation.signs box27136_4_gram30_run0 0 0 4 7 (-41286030597064) false = box27136_4_gram30_left := by decide +kernel

private def box27136_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram30_run0 0 0 4 7 (-41286030597064) true).map Grid.toRows)
private def box27136_4_gram30_right : Option (Grid 12) := box27136_4_gram30_rightRows.map Grid.ofRows
private theorem box27136_4_gram30_right_eq : splitChild? row27136Orientation.signs box27136_4_gram30_run0 0 0 4 7 (-41286030597064) true = box27136_4_gram30_right := by decide +kernel

private def box27136_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram30_left.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_4_gram31_run0 : Option (Grid 12) := box27136_4_gram31_run0Rows.map Grid.ofRows
private theorem box27136_4_gram31_run0_eq : (box27136_4_gram30_left.bind (run row27136Orientation.signs 1 0x7043)) = box27136_4_gram31_run0 := by decide +kernel

private theorem box27136_4_gram31_run : box27136_4_gram30_left.bind (run row27136Orientation.signs 1 0x7043) = box27136_4_gram31_run0 :=
  box27136_4_gram31_run0_eq

def box27136_4_gram31 : Tree 12 := .close 1 0x7043
private theorem box27136_4_gram31_checked : box27136_4_gram31.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box27136_4_gram31_run (by decide +kernel)

private def box27136_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram30_right.bind (run row27136Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27136_4_gram32_run0 : Option (Grid 12) := box27136_4_gram32_run0Rows.map Grid.ofRows
private theorem box27136_4_gram32_run0_eq : (box27136_4_gram30_right.bind (run row27136Orientation.signs 1 0x7140)) = box27136_4_gram32_run0 := by decide +kernel

private theorem box27136_4_gram32_run : box27136_4_gram30_right.bind (run row27136Orientation.signs 1 0x7140) = box27136_4_gram32_run0 :=
  box27136_4_gram32_run0_eq

private def box27136_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram32_run0 0 0 3 7 (182742926806589) false).map Grid.toRows)
private def box27136_4_gram32_left : Option (Grid 12) := box27136_4_gram32_leftRows.map Grid.ofRows
private theorem box27136_4_gram32_left_eq : splitChild? row27136Orientation.signs box27136_4_gram32_run0 0 0 3 7 (182742926806589) false = box27136_4_gram32_left := by decide +kernel

private def box27136_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_4_gram32_run0 0 0 3 7 (182742926806589) true).map Grid.toRows)
private def box27136_4_gram32_right : Option (Grid 12) := box27136_4_gram32_rightRows.map Grid.ofRows
private theorem box27136_4_gram32_right_eq : splitChild? row27136Orientation.signs box27136_4_gram32_run0 0 0 3 7 (182742926806589) true = box27136_4_gram32_right := by decide +kernel

private def box27136_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram32_left.bind (run row27136Orientation.signs 18 0x312032878291213032103287829121809276804376929281827121808473807371438271))).map Grid.toRows)
private def box27136_4_gram33_run0 : Option (Grid 12) := box27136_4_gram33_run0Rows.map Grid.ofRows
private theorem box27136_4_gram33_run0_eq : (box27136_4_gram32_left.bind (run row27136Orientation.signs 18 0x312032878291213032103287829121809276804376929281827121808473807371438271)) = box27136_4_gram33_run0 := by decide +kernel

private theorem box27136_4_gram33_run : box27136_4_gram32_left.bind (run row27136Orientation.signs 18 0x312032878291213032103287829121809276804376929281827121808473807371438271) = box27136_4_gram33_run0 :=
  box27136_4_gram33_run0_eq

def box27136_4_gram33 : Tree 12 := .close 18 0x312032878291213032103287829121809276804376929281827121808473807371438271
private theorem box27136_4_gram33_checked : box27136_4_gram33.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box27136_4_gram33_run (by decide +kernel)

private def box27136_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_4_gram32_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_4_gram34_run0 : Option (Grid 12) := box27136_4_gram34_run0Rows.map Grid.ofRows
private theorem box27136_4_gram34_run0_eq : (box27136_4_gram32_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_4_gram34_run0 := by decide +kernel

private theorem box27136_4_gram34_run : box27136_4_gram32_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_4_gram34_run0 :=
  box27136_4_gram34_run0_eq

def box27136_4_gram34 : Tree 12 := .close 1 0x7043
private theorem box27136_4_gram34_checked : box27136_4_gram34.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box27136_4_gram34_run (by decide +kernel)

def box27136_4_gram32 : Tree 12 := .split 1 0x7140 3 7 (182742926806589) box27136_4_gram33 box27136_4_gram34
private theorem box27136_4_gram32_checked : box27136_4_gram32.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box27136_4_gram32_run box27136_4_gram32_left_eq box27136_4_gram32_right_eq box27136_4_gram33_checked box27136_4_gram34_checked

def box27136_4_gram30 : Tree 12 := .split 7 0x8273213032107130213032877043 4 7 (-41286030597064) box27136_4_gram31 box27136_4_gram32
private theorem box27136_4_gram30_checked : box27136_4_gram30.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box27136_4_gram30_run box27136_4_gram30_left_eq box27136_4_gram30_right_eq box27136_4_gram31_checked box27136_4_gram32_checked

def box27136_4_gram12 : Tree 12 := .split 4 0xb051b198b9a3a974 3 7 (159850790940001) box27136_4_gram13 box27136_4_gram30
private theorem box27136_4_gram12_checked : box27136_4_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27136_4_gram12_run box27136_4_gram12_left_eq box27136_4_gram12_right_eq box27136_4_gram13_checked box27136_4_gram30_checked

def box27136_4_gram4 : Tree 12 := .split 0 0x0 4 7 (-64667121266218) box27136_4_gram5 box27136_4_gram12
private theorem box27136_4_gram4_checked : box27136_4_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27136_4_gram4_run box27136_4_gram4_left_eq box27136_4_gram4_right_eq box27136_4_gram5_checked box27136_4_gram12_checked

def box27136_4_gram2 : Tree 12 := .split 0 0x0 3 7 (114066519206825) box27136_4_gram3 box27136_4_gram4
private theorem box27136_4_gram2_checked : box27136_4_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_4_gram2_run box27136_4_gram2_left_eq box27136_4_gram2_right_eq box27136_4_gram3_checked box27136_4_gram4_checked

def box27136_4_gram0 : Tree 12 := .split 10 0x2130321092767692213032109276ba53a0439041 4 7 (-111429302604525) box27136_4_gram1 box27136_4_gram2
private theorem box27136_4_gram0_checked : box27136_4_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_4_start = true :=
  Tree.checkToFrom_split_eq box27136_4_gram0_run box27136_4_gram0_left_eq box27136_4_gram0_right_eq box27136_4_gram1_checked box27136_4_gram2_checked

def box27136_4 : CoherenceTree 12 := .box box27136_4_gram0

theorem box27136_4_checked : box27136_4.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27136_4_gram0)
    box27136_4_start_eq box27136_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
