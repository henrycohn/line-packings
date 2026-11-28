module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13228 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13228_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13228Pattern row13228Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box13228_15_start : Option (Grid 12) := box13228_15_startRows.map Grid.ofRows
private theorem box13228_15_start_eq : (some (angleStart row13228Pattern row13228Cuts (209329421742506, 209698857649439))) = box13228_15_start := by decide +kernel

private def box13228_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_start.bind (run row13228Orientation.signs 10 0x213032102130321051b4b1742130b1a797b44371))).map Grid.toRows)
private def box13228_15_gram0_run0 : Option (Grid 12) := box13228_15_gram0_run0Rows.map Grid.ofRows
private theorem box13228_15_gram0_run0_eq : (box13228_15_start.bind (run row13228Orientation.signs 10 0x213032102130321051b4b1742130b1a797b44371)) = box13228_15_gram0_run0 := by decide +kernel

private theorem box13228_15_gram0_run : box13228_15_start.bind (run row13228Orientation.signs 10 0x213032102130321051b4b1742130b1a797b44371) = box13228_15_gram0_run0 :=
  box13228_15_gram0_run0_eq

private def box13228_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram0_run0 0 0 4 8 (115344141586572) false).map Grid.toRows)
private def box13228_15_gram0_left : Option (Grid 12) := box13228_15_gram0_leftRows.map Grid.ofRows
private theorem box13228_15_gram0_left_eq : splitChild? row13228Orientation.signs box13228_15_gram0_run0 0 0 4 8 (115344141586572) false = box13228_15_gram0_left := by decide +kernel

private def box13228_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram0_run0 0 0 4 8 (115344141586572) true).map Grid.toRows)
private def box13228_15_gram0_right : Option (Grid 12) := box13228_15_gram0_rightRows.map Grid.ofRows
private theorem box13228_15_gram0_right_eq : splitChild? row13228Orientation.signs box13228_15_gram0_run0 0 0 4 8 (115344141586572) true = box13228_15_gram0_right := by decide +kernel

private theorem box13228_15_gram1_run : box13228_15_gram0_left.bind (run row13228Orientation.signs 0 0x0) = box13228_15_gram0_left :=
  run_from_zero row13228Orientation.signs 0 box13228_15_gram0_left

private def box13228_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram0_left 0 0 3 4 (97753605639841) false).map Grid.toRows)
private def box13228_15_gram1_left : Option (Grid 12) := box13228_15_gram1_leftRows.map Grid.ofRows
private theorem box13228_15_gram1_left_eq : splitChild? row13228Orientation.signs box13228_15_gram0_left 0 0 3 4 (97753605639841) false = box13228_15_gram1_left := by decide +kernel

private def box13228_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram0_left 0 0 3 4 (97753605639841) true).map Grid.toRows)
private def box13228_15_gram1_right : Option (Grid 12) := box13228_15_gram1_rightRows.map Grid.ofRows
private theorem box13228_15_gram1_right_eq : splitChild? row13228Orientation.signs box13228_15_gram0_left 0 0 3 4 (97753605639841) true = box13228_15_gram1_right := by decide +kernel

private def box13228_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram1_left.bind (run row13228Orientation.signs 2 0xa3b7b341))).map Grid.toRows)
private def box13228_15_gram2_run0 : Option (Grid 12) := box13228_15_gram2_run0Rows.map Grid.ofRows
private theorem box13228_15_gram2_run0_eq : (box13228_15_gram1_left.bind (run row13228Orientation.signs 2 0xa3b7b341)) = box13228_15_gram2_run0 := by decide +kernel

private theorem box13228_15_gram2_run : box13228_15_gram1_left.bind (run row13228Orientation.signs 2 0xa3b7b341) = box13228_15_gram2_run0 :=
  box13228_15_gram2_run0_eq

private def box13228_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram2_run0 0 0 4 8 (72610256770087) false).map Grid.toRows)
private def box13228_15_gram2_left : Option (Grid 12) := box13228_15_gram2_leftRows.map Grid.ofRows
private theorem box13228_15_gram2_left_eq : splitChild? row13228Orientation.signs box13228_15_gram2_run0 0 0 4 8 (72610256770087) false = box13228_15_gram2_left := by decide +kernel

private def box13228_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram2_run0 0 0 4 8 (72610256770087) true).map Grid.toRows)
private def box13228_15_gram2_right : Option (Grid 12) := box13228_15_gram2_rightRows.map Grid.ofRows
private theorem box13228_15_gram2_right_eq : splitChild? row13228Orientation.signs box13228_15_gram2_run0 0 0 4 8 (72610256770087) true = box13228_15_gram2_right := by decide +kernel

private theorem box13228_15_gram3_run : box13228_15_gram2_left.bind (run row13228Orientation.signs 0 0x0) = box13228_15_gram2_left :=
  run_from_zero row13228Orientation.signs 0 box13228_15_gram2_left

private def box13228_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram2_left 0 0 3 4 (63814988796721) false).map Grid.toRows)
private def box13228_15_gram3_left : Option (Grid 12) := box13228_15_gram3_leftRows.map Grid.ofRows
private theorem box13228_15_gram3_left_eq : splitChild? row13228Orientation.signs box13228_15_gram2_left 0 0 3 4 (63814988796721) false = box13228_15_gram3_left := by decide +kernel

private def box13228_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram2_left 0 0 3 4 (63814988796721) true).map Grid.toRows)
private def box13228_15_gram3_right : Option (Grid 12) := box13228_15_gram3_rightRows.map Grid.ofRows
private theorem box13228_15_gram3_right_eq : splitChild? row13228Orientation.signs box13228_15_gram2_left 0 0 3 4 (63814988796721) true = box13228_15_gram3_right := by decide +kernel

private def box13228_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram3_left.bind (run row13228Orientation.signs 8 0xa3b4b3a4a384a874b374a8738743b341))).map Grid.toRows)
private def box13228_15_gram4_run0 : Option (Grid 12) := box13228_15_gram4_run0Rows.map Grid.ofRows
private theorem box13228_15_gram4_run0_eq : (box13228_15_gram3_left.bind (run row13228Orientation.signs 8 0xa3b4b3a4a384a874b374a8738743b341)) = box13228_15_gram4_run0 := by decide +kernel

private theorem box13228_15_gram4_run : box13228_15_gram3_left.bind (run row13228Orientation.signs 8 0xa3b4b3a4a384a874b374a8738743b341) = box13228_15_gram4_run0 :=
  box13228_15_gram4_run0_eq

def box13228_15_gram4 : Tree 12 := .close 8 0xa3b4b3a4a384a874b374a8738743b341
private theorem box13228_15_gram4_checked : box13228_15_gram4.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box13228_15_gram4_run (by decide +kernel)

private def box13228_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram3_right.bind (run row13228Orientation.signs 3 0x807470434031))).map Grid.toRows)
private def box13228_15_gram5_run0 : Option (Grid 12) := box13228_15_gram5_run0Rows.map Grid.ofRows
private theorem box13228_15_gram5_run0_eq : (box13228_15_gram3_right.bind (run row13228Orientation.signs 3 0x807470434031)) = box13228_15_gram5_run0 := by decide +kernel

private theorem box13228_15_gram5_run : box13228_15_gram3_right.bind (run row13228Orientation.signs 3 0x807470434031) = box13228_15_gram5_run0 :=
  box13228_15_gram5_run0_eq

def box13228_15_gram5 : Tree 12 := .close 3 0x807470434031
private theorem box13228_15_gram5_checked : box13228_15_gram5.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box13228_15_gram5_run (by decide +kernel)

def box13228_15_gram3 : Tree 12 := .split 0 0x0 3 4 (63814988796721) box13228_15_gram4 box13228_15_gram5
private theorem box13228_15_gram3_checked : box13228_15_gram3.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box13228_15_gram3_run box13228_15_gram3_left_eq box13228_15_gram3_right_eq box13228_15_gram4_checked box13228_15_gram5_checked

private theorem box13228_15_gram6_run : box13228_15_gram2_right.bind (run row13228Orientation.signs 0 0x0) = box13228_15_gram2_right :=
  run_from_zero row13228Orientation.signs 0 box13228_15_gram2_right

private def box13228_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram2_right 0 0 3 4 (63814988796721) false).map Grid.toRows)
private def box13228_15_gram6_left : Option (Grid 12) := box13228_15_gram6_leftRows.map Grid.ofRows
private theorem box13228_15_gram6_left_eq : splitChild? row13228Orientation.signs box13228_15_gram2_right 0 0 3 4 (63814988796721) false = box13228_15_gram6_left := by decide +kernel

private def box13228_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram2_right 0 0 3 4 (63814988796721) true).map Grid.toRows)
private def box13228_15_gram6_right : Option (Grid 12) := box13228_15_gram6_rightRows.map Grid.ofRows
private theorem box13228_15_gram6_right_eq : splitChild? row13228Orientation.signs box13228_15_gram2_right 0 0 3 4 (63814988796721) true = box13228_15_gram6_right := by decide +kernel

private def box13228_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram6_left.bind (run row13228Orientation.signs 5 0x43baa3b7a3b4b374b341))).map Grid.toRows)
private def box13228_15_gram7_run0 : Option (Grid 12) := box13228_15_gram7_run0Rows.map Grid.ofRows
private theorem box13228_15_gram7_run0_eq : (box13228_15_gram6_left.bind (run row13228Orientation.signs 5 0x43baa3b7a3b4b374b341)) = box13228_15_gram7_run0 := by decide +kernel

private theorem box13228_15_gram7_run : box13228_15_gram6_left.bind (run row13228Orientation.signs 5 0x43baa3b7a3b4b374b341) = box13228_15_gram7_run0 :=
  box13228_15_gram7_run0_eq

def box13228_15_gram7 : Tree 12 := .close 5 0x43baa3b7a3b4b374b341
private theorem box13228_15_gram7_checked : box13228_15_gram7.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box13228_15_gram7_run (by decide +kernel)

private def box13228_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram6_right.bind (run row13228Orientation.signs 10 0xa3b79041b3409184b07481437043b041a0414031))).map Grid.toRows)
private def box13228_15_gram8_run0 : Option (Grid 12) := box13228_15_gram8_run0Rows.map Grid.ofRows
private theorem box13228_15_gram8_run0_eq : (box13228_15_gram6_right.bind (run row13228Orientation.signs 10 0xa3b79041b3409184b07481437043b041a0414031)) = box13228_15_gram8_run0 := by decide +kernel

private theorem box13228_15_gram8_run : box13228_15_gram6_right.bind (run row13228Orientation.signs 10 0xa3b79041b3409184b07481437043b041a0414031) = box13228_15_gram8_run0 :=
  box13228_15_gram8_run0_eq

private def box13228_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram8_run0 0 0 4 8 (93977199178329) false).map Grid.toRows)
private def box13228_15_gram8_left : Option (Grid 12) := box13228_15_gram8_leftRows.map Grid.ofRows
private theorem box13228_15_gram8_left_eq : splitChild? row13228Orientation.signs box13228_15_gram8_run0 0 0 4 8 (93977199178329) false = box13228_15_gram8_left := by decide +kernel

private def box13228_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram8_run0 0 0 4 8 (93977199178329) true).map Grid.toRows)
private def box13228_15_gram8_right : Option (Grid 12) := box13228_15_gram8_rightRows.map Grid.ofRows
private theorem box13228_15_gram8_right_eq : splitChild? row13228Orientation.signs box13228_15_gram8_run0 0 0 4 8 (93977199178329) true = box13228_15_gram8_right := by decide +kernel

private def box13228_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram8_left.bind (run row13228Orientation.signs 32 0xa296a285a984a974a87482a3a8738473a2638743927163a072a032a097809740a230213043ba63b960b9a3b7b3a792a690a6a296b9a4a984a974a374a981927163a072a032a0978060b9a3b790b6a285a3b4a1b49184a874b3748174b074a0749743817097407230713060b9a8b7b387938490847084b87487438043b8408740))).map Grid.toRows)
private def box13228_15_gram9_run0 : Option (Grid 12) := box13228_15_gram9_run0Rows.map Grid.ofRows
private theorem box13228_15_gram9_run0_eq : (box13228_15_gram8_left.bind (run row13228Orientation.signs 32 0xa296a285a984a974a87482a3a8738473a2638743927163a072a032a097809740a230213043ba63b960b9a3b7b3a792a690a6a296b9a4a984a974a374a981927163a072a032a0978060b9a3b790b6a285a3b4a1b49184a874b3748174b074a0749743817097407230713060b9a8b7b387938490847084b87487438043b8408740)) = box13228_15_gram9_run0 := by decide +kernel

private def box13228_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram9_run0.bind (run row13228Orientation.signs 32 0xa296a285a984a974a87482a3a8738473a2638743927163a072a032a097809740a230213043ba63b960b9a3b7b3a792a690a6a296b9a4a984a974a374a9819271))).map Grid.toRows)
private def box13228_15_gram9_run32 : Option (Grid 12) := box13228_15_gram9_run32Rows.map Grid.ofRows
private theorem box13228_15_gram9_run32_eq : (box13228_15_gram9_run0.bind (run row13228Orientation.signs 32 0xa296a285a984a974a87482a3a8738473a2638743927163a072a032a097809740a230213043ba63b960b9a3b7b3a792a690a6a296b9a4a984a974a374a9819271)) = box13228_15_gram9_run32 := by decide +kernel

private theorem box13228_15_gram9_run : box13228_15_gram8_left.bind (run row13228Orientation.signs 64 0xa296a285a984a974a87482a3a8738473a2638743927163a072a032a097809740a230213043ba63b960b9a3b7b3a792a690a6a296b9a4a984a974a374a981927163a072a032a0978060b9a3b790b6a285a3b4a1b49184a874b3748174b074a0749743817097407230713060b9a8b7b387938490847084b87487438043b8408740) = box13228_15_gram9_run32 :=
  run_from_eq row13228Orientation.signs 32 32 0xa296a285a984a974a87482a3a8738473a2638743927163a072a032a097809740a230213043ba63b960b9a3b7b3a792a690a6a296b9a4a984a974a374a981927163a072a032a0978060b9a3b790b6a285a3b4a1b49184a874b3748174b074a0749743817097407230713060b9a8b7b387938490847084b87487438043b8408740 box13228_15_gram9_run0_eq (box13228_15_gram9_run32_eq)

def box13228_15_gram9 : Tree 12 := .close 64 0xa296a285a984a974a87482a3a8738473a2638743927163a072a032a097809740a230213043ba63b960b9a3b7b3a792a690a6a296b9a4a984a974a374a981927163a072a032a0978060b9a3b790b6a285a3b4a1b49184a874b3748174b074a0749743817097407230713060b9a8b7b387938490847084b87487438043b8408740
private theorem box13228_15_gram9_checked : box13228_15_gram9.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box13228_15_gram9_run (by decide +kernel)

private theorem box13228_15_gram10_run : box13228_15_gram8_right.bind (run row13228Orientation.signs 0 0x0) = box13228_15_gram8_right :=
  run_from_zero row13228Orientation.signs 0 box13228_15_gram8_right

private def box13228_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram8_right 0 0 3 4 (80784297218281) false).map Grid.toRows)
private def box13228_15_gram10_left : Option (Grid 12) := box13228_15_gram10_leftRows.map Grid.ofRows
private theorem box13228_15_gram10_left_eq : splitChild? row13228Orientation.signs box13228_15_gram8_right 0 0 3 4 (80784297218281) false = box13228_15_gram10_left := by decide +kernel

private def box13228_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram8_right 0 0 3 4 (80784297218281) true).map Grid.toRows)
private def box13228_15_gram10_right : Option (Grid 12) := box13228_15_gram10_rightRows.map Grid.ofRows
private theorem box13228_15_gram10_right_eq : splitChild? row13228Orientation.signs box13228_15_gram8_right 0 0 3 4 (80784297218281) true = box13228_15_gram10_right := by decide +kernel

private def box13228_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram10_left.bind (run row13228Orientation.signs 5 0x43baa3b7b3a7a3b4b374))).map Grid.toRows)
private def box13228_15_gram11_run0 : Option (Grid 12) := box13228_15_gram11_run0Rows.map Grid.ofRows
private theorem box13228_15_gram11_run0_eq : (box13228_15_gram10_left.bind (run row13228Orientation.signs 5 0x43baa3b7b3a7a3b4b374)) = box13228_15_gram11_run0 := by decide +kernel

private theorem box13228_15_gram11_run : box13228_15_gram10_left.bind (run row13228Orientation.signs 5 0x43baa3b7b3a7a3b4b374) = box13228_15_gram11_run0 :=
  box13228_15_gram11_run0_eq

def box13228_15_gram11 : Tree 12 := .close 5 0x43baa3b7b3a7a3b4b374
private theorem box13228_15_gram11_checked : box13228_15_gram11.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box13228_15_gram11_run (by decide +kernel)

private def box13228_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram10_right.bind (run row13228Orientation.signs 19 0x32a6a37463a032a0a260a23063b960b9a3b7a3b4a0b4639493849084b374b074b04380434031))).map Grid.toRows)
private def box13228_15_gram12_run0 : Option (Grid 12) := box13228_15_gram12_run0Rows.map Grid.ofRows
private theorem box13228_15_gram12_run0_eq : (box13228_15_gram10_right.bind (run row13228Orientation.signs 19 0x32a6a37463a032a0a260a23063b960b9a3b7a3b4a0b4639493849084b374b074b04380434031)) = box13228_15_gram12_run0 := by decide +kernel

private theorem box13228_15_gram12_run : box13228_15_gram10_right.bind (run row13228Orientation.signs 19 0x32a6a37463a032a0a260a23063b960b9a3b7a3b4a0b4639493849084b374b074b04380434031) = box13228_15_gram12_run0 :=
  box13228_15_gram12_run0_eq

def box13228_15_gram12 : Tree 12 := .close 19 0x32a6a37463a032a0a260a23063b960b9a3b7a3b4a0b4639493849084b374b074b04380434031
private theorem box13228_15_gram12_checked : box13228_15_gram12.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box13228_15_gram12_run (by decide +kernel)

def box13228_15_gram10 : Tree 12 := .split 0 0x0 3 4 (80784297218281) box13228_15_gram11 box13228_15_gram12
private theorem box13228_15_gram10_checked : box13228_15_gram10.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box13228_15_gram10_run box13228_15_gram10_left_eq box13228_15_gram10_right_eq box13228_15_gram11_checked box13228_15_gram12_checked

def box13228_15_gram8 : Tree 12 := .split 10 0xa3b79041b3409184b07481437043b041a0414031 4 8 (93977199178329) box13228_15_gram9 box13228_15_gram10
private theorem box13228_15_gram8_checked : box13228_15_gram8.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box13228_15_gram8_run box13228_15_gram8_left_eq box13228_15_gram8_right_eq box13228_15_gram9_checked box13228_15_gram10_checked

def box13228_15_gram6 : Tree 12 := .split 0 0x0 3 4 (63814988796721) box13228_15_gram7 box13228_15_gram8
private theorem box13228_15_gram6_checked : box13228_15_gram6.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box13228_15_gram6_run box13228_15_gram6_left_eq box13228_15_gram6_right_eq box13228_15_gram7_checked box13228_15_gram8_checked

def box13228_15_gram2 : Tree 12 := .split 2 0xa3b7b341 4 8 (72610256770087) box13228_15_gram3 box13228_15_gram6
private theorem box13228_15_gram2_checked : box13228_15_gram2.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box13228_15_gram2_run box13228_15_gram2_left_eq box13228_15_gram2_right_eq box13228_15_gram3_checked box13228_15_gram6_checked

private def box13228_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram1_right.bind (run row13228Orientation.signs 32 0x312021b992a632a6b2859184a374b174a9b38473b26392438143714363a0b84082403240a230431063b9a3b4a0b463949384b374a374b07442b384738073b3414231403164b087403240213043104210b1747143b043704340313240431042104031431042b3b341b0414031))).map Grid.toRows)
private def box13228_15_gram13_run0 : Option (Grid 12) := box13228_15_gram13_run0Rows.map Grid.ofRows
private theorem box13228_15_gram13_run0_eq : (box13228_15_gram1_right.bind (run row13228Orientation.signs 32 0x312021b992a632a6b2859184a374b174a9b38473b26392438143714363a0b84082403240a230431063b9a3b4a0b463949384b374a374b07442b384738073b3414231403164b087403240213043104210b1747143b043704340313240431042104031431042b3b341b0414031)) = box13228_15_gram13_run0 := by decide +kernel

private def box13228_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram13_run0.bind (run row13228Orientation.signs 22 0x312021b992a632a6b2859184a374b174a9b38473b26392438143714363a0b84082403240a230431063b9a3b4))).map Grid.toRows)
private def box13228_15_gram13_run32 : Option (Grid 12) := box13228_15_gram13_run32Rows.map Grid.ofRows
private theorem box13228_15_gram13_run32_eq : (box13228_15_gram13_run0.bind (run row13228Orientation.signs 22 0x312021b992a632a6b2859184a374b174a9b38473b26392438143714363a0b84082403240a230431063b9a3b4)) = box13228_15_gram13_run32 := by decide +kernel

private theorem box13228_15_gram13_run : box13228_15_gram1_right.bind (run row13228Orientation.signs 54 0x312021b992a632a6b2859184a374b174a9b38473b26392438143714363a0b84082403240a230431063b9a3b4a0b463949384b374a374b07442b384738073b3414231403164b087403240213043104210b1747143b043704340313240431042104031431042b3b341b0414031) = box13228_15_gram13_run32 :=
  run_from_eq row13228Orientation.signs 32 22 0x312021b992a632a6b2859184a374b174a9b38473b26392438143714363a0b84082403240a230431063b9a3b4a0b463949384b374a374b07442b384738073b3414231403164b087403240213043104210b1747143b043704340313240431042104031431042b3b341b0414031 box13228_15_gram13_run0_eq (box13228_15_gram13_run32_eq)

def box13228_15_gram13 : Tree 12 := .close 54 0x312021b992a632a6b2859184a374b174a9b38473b26392438143714363a0b84082403240a230431063b9a3b4a0b463949384b374a374b07442b384738073b3414231403164b087403240213043104210b1747143b043704340313240431042104031431042b3b341b0414031
private theorem box13228_15_gram13_checked : box13228_15_gram13.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box13228_15_gram13_run (by decide +kernel)

def box13228_15_gram1 : Tree 12 := .split 0 0x0 3 4 (97753605639841) box13228_15_gram2 box13228_15_gram13
private theorem box13228_15_gram1_checked : box13228_15_gram1.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box13228_15_gram1_run box13228_15_gram1_left_eq box13228_15_gram1_right_eq box13228_15_gram2_checked box13228_15_gram13_checked

private theorem box13228_15_gram14_run : box13228_15_gram0_right.bind (run row13228Orientation.signs 0 0x0) = box13228_15_gram0_right :=
  run_from_zero row13228Orientation.signs 0 box13228_15_gram0_right

private def box13228_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram0_right 0 0 3 4 (97753605639841) false).map Grid.toRows)
private def box13228_15_gram14_left : Option (Grid 12) := box13228_15_gram14_leftRows.map Grid.ofRows
private theorem box13228_15_gram14_left_eq : splitChild? row13228Orientation.signs box13228_15_gram0_right 0 0 3 4 (97753605639841) false = box13228_15_gram14_left := by decide +kernel

private def box13228_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram0_right 0 0 3 4 (97753605639841) true).map Grid.toRows)
private def box13228_15_gram14_right : Option (Grid 12) := box13228_15_gram14_rightRows.map Grid.ofRows
private theorem box13228_15_gram14_right_eq : splitChild? row13228Orientation.signs box13228_15_gram0_right 0 0 3 4 (97753605639841) true = box13228_15_gram14_right := by decide +kernel

private theorem box13228_15_gram15_run : box13228_15_gram14_left.bind (run row13228Orientation.signs 0 0x0) = box13228_15_gram14_left :=
  run_from_zero row13228Orientation.signs 0 box13228_15_gram14_left

private def box13228_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram14_left 0 0 4 8 (158078026403057) false).map Grid.toRows)
private def box13228_15_gram15_left : Option (Grid 12) := box13228_15_gram15_leftRows.map Grid.ofRows
private theorem box13228_15_gram15_left_eq : splitChild? row13228Orientation.signs box13228_15_gram14_left 0 0 4 8 (158078026403057) false = box13228_15_gram15_left := by decide +kernel

private def box13228_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram14_left 0 0 4 8 (158078026403057) true).map Grid.toRows)
private def box13228_15_gram15_right : Option (Grid 12) := box13228_15_gram15_rightRows.map Grid.ofRows
private theorem box13228_15_gram15_right_eq : splitChild? row13228Orientation.signs box13228_15_gram14_left 0 0 4 8 (158078026403057) true = box13228_15_gram15_right := by decide +kernel

private theorem box13228_15_gram16_run : box13228_15_gram15_left.bind (run row13228Orientation.signs 0 0x0) = box13228_15_gram15_left :=
  run_from_zero row13228Orientation.signs 0 box13228_15_gram15_left

private def box13228_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram15_left 0 0 3 4 (63814988796721) false).map Grid.toRows)
private def box13228_15_gram16_left : Option (Grid 12) := box13228_15_gram16_leftRows.map Grid.ofRows
private theorem box13228_15_gram16_left_eq : splitChild? row13228Orientation.signs box13228_15_gram15_left 0 0 3 4 (63814988796721) false = box13228_15_gram16_left := by decide +kernel

private def box13228_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram15_left 0 0 3 4 (63814988796721) true).map Grid.toRows)
private def box13228_15_gram16_right : Option (Grid 12) := box13228_15_gram16_rightRows.map Grid.ofRows
private theorem box13228_15_gram16_right_eq : splitChild? row13228Orientation.signs box13228_15_gram15_left 0 0 3 4 (63814988796721) true = box13228_15_gram16_right := by decide +kernel

private def box13228_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram16_left.bind (run row13228Orientation.signs 5 0x43baa3b7a3b4b374b341))).map Grid.toRows)
private def box13228_15_gram17_run0 : Option (Grid 12) := box13228_15_gram17_run0Rows.map Grid.ofRows
private theorem box13228_15_gram17_run0_eq : (box13228_15_gram16_left.bind (run row13228Orientation.signs 5 0x43baa3b7a3b4b374b341)) = box13228_15_gram17_run0 := by decide +kernel

private theorem box13228_15_gram17_run : box13228_15_gram16_left.bind (run row13228Orientation.signs 5 0x43baa3b7a3b4b374b341) = box13228_15_gram17_run0 :=
  box13228_15_gram17_run0_eq

def box13228_15_gram17 : Tree 12 := .close 5 0x43baa3b7a3b4b374b341
private theorem box13228_15_gram17_checked : box13228_15_gram17.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box13228_15_gram17_run (by decide +kernel)

private def box13228_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram16_right.bind (run row13228Orientation.signs 10 0xa3b78740b340b074a0747043b041a04190414031))).map Grid.toRows)
private def box13228_15_gram18_run0 : Option (Grid 12) := box13228_15_gram18_run0Rows.map Grid.ofRows
private theorem box13228_15_gram18_run0_eq : (box13228_15_gram16_right.bind (run row13228Orientation.signs 10 0xa3b78740b340b074a0747043b041a04190414031)) = box13228_15_gram18_run0 := by decide +kernel

private theorem box13228_15_gram18_run : box13228_15_gram16_right.bind (run row13228Orientation.signs 10 0xa3b78740b340b074a0747043b041a04190414031) = box13228_15_gram18_run0 :=
  box13228_15_gram18_run0_eq

private def box13228_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram18_run0 0 0 4 8 (136711083994814) false).map Grid.toRows)
private def box13228_15_gram18_left : Option (Grid 12) := box13228_15_gram18_leftRows.map Grid.ofRows
private theorem box13228_15_gram18_left_eq : splitChild? row13228Orientation.signs box13228_15_gram18_run0 0 0 4 8 (136711083994814) false = box13228_15_gram18_left := by decide +kernel

private def box13228_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram18_run0 0 0 4 8 (136711083994814) true).map Grid.toRows)
private def box13228_15_gram18_right : Option (Grid 12) := box13228_15_gram18_rightRows.map Grid.ofRows
private theorem box13228_15_gram18_right_eq : splitChild? row13228Orientation.signs box13228_15_gram18_run0 0 0 4 8 (136711083994814) true = box13228_15_gram18_right := by decide +kernel

private def box13228_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram18_left.bind (run row13228Orientation.signs 6 0x63a060b9a394a9b393849084))).map Grid.toRows)
private def box13228_15_gram19_run0 : Option (Grid 12) := box13228_15_gram19_run0Rows.map Grid.ofRows
private theorem box13228_15_gram19_run0_eq : (box13228_15_gram18_left.bind (run row13228Orientation.signs 6 0x63a060b9a394a9b393849084)) = box13228_15_gram19_run0 := by decide +kernel

private theorem box13228_15_gram19_run : box13228_15_gram18_left.bind (run row13228Orientation.signs 6 0x63a060b9a394a9b393849084) = box13228_15_gram19_run0 :=
  box13228_15_gram19_run0_eq

private def box13228_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram19_run0 0 0 3 4 (80784297218281) false).map Grid.toRows)
private def box13228_15_gram19_left : Option (Grid 12) := box13228_15_gram19_leftRows.map Grid.ofRows
private theorem box13228_15_gram19_left_eq : splitChild? row13228Orientation.signs box13228_15_gram19_run0 0 0 3 4 (80784297218281) false = box13228_15_gram19_left := by decide +kernel

private def box13228_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram19_run0 0 0 3 4 (80784297218281) true).map Grid.toRows)
private def box13228_15_gram19_right : Option (Grid 12) := box13228_15_gram19_rightRows.map Grid.ofRows
private theorem box13228_15_gram19_right_eq : splitChild? row13228Orientation.signs box13228_15_gram19_run0 0 0 3 4 (80784297218281) true = box13228_15_gram19_right := by decide +kernel

private def box13228_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram19_left.bind (run row13228Orientation.signs 5 0x43baa3b7b3a7a3b4b374))).map Grid.toRows)
private def box13228_15_gram20_run0 : Option (Grid 12) := box13228_15_gram20_run0Rows.map Grid.ofRows
private theorem box13228_15_gram20_run0_eq : (box13228_15_gram19_left.bind (run row13228Orientation.signs 5 0x43baa3b7b3a7a3b4b374)) = box13228_15_gram20_run0 := by decide +kernel

private theorem box13228_15_gram20_run : box13228_15_gram19_left.bind (run row13228Orientation.signs 5 0x43baa3b7b3a7a3b4b374) = box13228_15_gram20_run0 :=
  box13228_15_gram20_run0_eq

def box13228_15_gram20 : Tree 12 := .close 5 0x43baa3b7b3a7a3b4b374
private theorem box13228_15_gram20_checked : box13228_15_gram20.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box13228_15_gram20_run (by decide +kernel)

private def box13228_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram19_right.bind (run row13228Orientation.signs 17 0xa36263a032a0a260a23063b960b9a3b790a6a3b4a0b493849084b374b04380434031))).map Grid.toRows)
private def box13228_15_gram21_run0 : Option (Grid 12) := box13228_15_gram21_run0Rows.map Grid.ofRows
private theorem box13228_15_gram21_run0_eq : (box13228_15_gram19_right.bind (run row13228Orientation.signs 17 0xa36263a032a0a260a23063b960b9a3b790a6a3b4a0b493849084b374b04380434031)) = box13228_15_gram21_run0 := by decide +kernel

private theorem box13228_15_gram21_run : box13228_15_gram19_right.bind (run row13228Orientation.signs 17 0xa36263a032a0a260a23063b960b9a3b790a6a3b4a0b493849084b374b04380434031) = box13228_15_gram21_run0 :=
  box13228_15_gram21_run0_eq

def box13228_15_gram21 : Tree 12 := .close 17 0xa36263a032a0a260a23063b960b9a3b790a6a3b4a0b493849084b374b04380434031
private theorem box13228_15_gram21_checked : box13228_15_gram21.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box13228_15_gram21_run (by decide +kernel)

def box13228_15_gram19 : Tree 12 := .split 6 0x63a060b9a394a9b393849084 3 4 (80784297218281) box13228_15_gram20 box13228_15_gram21
private theorem box13228_15_gram19_checked : box13228_15_gram19.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box13228_15_gram19_run box13228_15_gram19_left_eq box13228_15_gram19_right_eq box13228_15_gram20_checked box13228_15_gram21_checked

private def box13228_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram18_right.bind (run row13228Orientation.signs 32 0x908480434031849043baa3b7b3a790a6a974a374a031974060b9a3b790a6a3b4a974b374a9b360b9a3b7b3a790a6a1b4a394b174a9b37183974360b99384908487b38143b840))).map Grid.toRows)
private def box13228_15_gram22_run0 : Option (Grid 12) := box13228_15_gram22_run0Rows.map Grid.ofRows
private theorem box13228_15_gram22_run0_eq : (box13228_15_gram18_right.bind (run row13228Orientation.signs 32 0x908480434031849043baa3b7b3a790a6a974a374a031974060b9a3b790a6a3b4a974b374a9b360b9a3b7b3a790a6a1b4a394b174a9b37183974360b99384908487b38143b840)) = box13228_15_gram22_run0 := by decide +kernel

private def box13228_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram22_run0.bind (run row13228Orientation.signs 3 0x908480434031))).map Grid.toRows)
private def box13228_15_gram22_run32 : Option (Grid 12) := box13228_15_gram22_run32Rows.map Grid.ofRows
private theorem box13228_15_gram22_run32_eq : (box13228_15_gram22_run0.bind (run row13228Orientation.signs 3 0x908480434031)) = box13228_15_gram22_run32 := by decide +kernel

private theorem box13228_15_gram22_run : box13228_15_gram18_right.bind (run row13228Orientation.signs 35 0x908480434031849043baa3b7b3a790a6a974a374a031974060b9a3b790a6a3b4a974b374a9b360b9a3b7b3a790a6a1b4a394b174a9b37183974360b99384908487b38143b840) = box13228_15_gram22_run32 :=
  run_from_eq row13228Orientation.signs 32 3 0x908480434031849043baa3b7b3a790a6a974a374a031974060b9a3b790a6a3b4a974b374a9b360b9a3b7b3a790a6a1b4a394b174a9b37183974360b99384908487b38143b840 box13228_15_gram22_run0_eq (box13228_15_gram22_run32_eq)

def box13228_15_gram22 : Tree 12 := .close 35 0x908480434031849043baa3b7b3a790a6a974a374a031974060b9a3b790a6a3b4a974b374a9b360b9a3b7b3a790a6a1b4a394b174a9b37183974360b99384908487b38143b840
private theorem box13228_15_gram22_checked : box13228_15_gram22.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box13228_15_gram22_run (by decide +kernel)

def box13228_15_gram18 : Tree 12 := .split 10 0xa3b78740b340b074a0747043b041a04190414031 4 8 (136711083994814) box13228_15_gram19 box13228_15_gram22
private theorem box13228_15_gram18_checked : box13228_15_gram18.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box13228_15_gram18_run box13228_15_gram18_left_eq box13228_15_gram18_right_eq box13228_15_gram19_checked box13228_15_gram22_checked

def box13228_15_gram16 : Tree 12 := .split 0 0x0 3 4 (63814988796721) box13228_15_gram17 box13228_15_gram18
private theorem box13228_15_gram16_checked : box13228_15_gram16.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box13228_15_gram16_run box13228_15_gram16_left_eq box13228_15_gram16_right_eq box13228_15_gram17_checked box13228_15_gram18_checked

private def box13228_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram15_right.bind (run row13228Orientation.signs 3 0x7584549887b4))).map Grid.toRows)
private def box13228_15_gram23_run0 : Option (Grid 12) := box13228_15_gram23_run0Rows.map Grid.ofRows
private theorem box13228_15_gram23_run0_eq : (box13228_15_gram15_right.bind (run row13228Orientation.signs 3 0x7584549887b4)) = box13228_15_gram23_run0 := by decide +kernel

private theorem box13228_15_gram23_run : box13228_15_gram15_right.bind (run row13228Orientation.signs 3 0x7584549887b4) = box13228_15_gram23_run0 :=
  box13228_15_gram23_run0_eq

private def box13228_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram23_run0 0 0 3 4 (63814988796721) false).map Grid.toRows)
private def box13228_15_gram23_left : Option (Grid 12) := box13228_15_gram23_leftRows.map Grid.ofRows
private theorem box13228_15_gram23_left_eq : splitChild? row13228Orientation.signs box13228_15_gram23_run0 0 0 3 4 (63814988796721) false = box13228_15_gram23_left := by decide +kernel

private def box13228_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_15_gram23_run0 0 0 3 4 (63814988796721) true).map Grid.toRows)
private def box13228_15_gram23_right : Option (Grid 12) := box13228_15_gram23_rightRows.map Grid.ofRows
private theorem box13228_15_gram23_right_eq : splitChild? row13228Orientation.signs box13228_15_gram23_run0 0 0 3 4 (63814988796721) true = box13228_15_gram23_right := by decide +kernel

private def box13228_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram23_left.bind (run row13228Orientation.signs 2 0x41858143))).map Grid.toRows)
private def box13228_15_gram24_run0 : Option (Grid 12) := box13228_15_gram24_run0Rows.map Grid.ofRows
private theorem box13228_15_gram24_run0_eq : (box13228_15_gram23_left.bind (run row13228Orientation.signs 2 0x41858143)) = box13228_15_gram24_run0 := by decide +kernel

private theorem box13228_15_gram24_run : box13228_15_gram23_left.bind (run row13228Orientation.signs 2 0x41858143) = box13228_15_gram24_run0 :=
  box13228_15_gram24_run0_eq

def box13228_15_gram24 : Tree 12 := .close 2 0x41858143
private theorem box13228_15_gram24_checked : box13228_15_gram24.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box13228_15_gram24_run (by decide +kernel)

private def box13228_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram23_right.bind (run row13228Orientation.signs 5 0x43104085507470434031))).map Grid.toRows)
private def box13228_15_gram25_run0 : Option (Grid 12) := box13228_15_gram25_run0Rows.map Grid.ofRows
private theorem box13228_15_gram25_run0_eq : (box13228_15_gram23_right.bind (run row13228Orientation.signs 5 0x43104085507470434031)) = box13228_15_gram25_run0 := by decide +kernel

private theorem box13228_15_gram25_run : box13228_15_gram23_right.bind (run row13228Orientation.signs 5 0x43104085507470434031) = box13228_15_gram25_run0 :=
  box13228_15_gram25_run0_eq

def box13228_15_gram25 : Tree 12 := .close 5 0x43104085507470434031
private theorem box13228_15_gram25_checked : box13228_15_gram25.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box13228_15_gram25_run (by decide +kernel)

def box13228_15_gram23 : Tree 12 := .split 3 0x7584549887b4 3 4 (63814988796721) box13228_15_gram24 box13228_15_gram25
private theorem box13228_15_gram23_checked : box13228_15_gram23.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box13228_15_gram23_run box13228_15_gram23_left_eq box13228_15_gram23_right_eq box13228_15_gram24_checked box13228_15_gram25_checked

def box13228_15_gram15 : Tree 12 := .split 0 0x0 4 8 (158078026403057) box13228_15_gram16 box13228_15_gram23
private theorem box13228_15_gram15_checked : box13228_15_gram15.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box13228_15_gram15_run box13228_15_gram15_left_eq box13228_15_gram15_right_eq box13228_15_gram16_checked box13228_15_gram23_checked

private def box13228_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_15_gram14_right.bind (run row13228Orientation.signs 32 0xa36263a03240a230431063b993b8a3b4a0b463949384b374a374423184b064b021b0b840b3403240b07442b3b0437043b34140314310421040314310b0414031))).map Grid.toRows)
private def box13228_15_gram26_run0 : Option (Grid 12) := box13228_15_gram26_run0Rows.map Grid.ofRows
private theorem box13228_15_gram26_run0_eq : (box13228_15_gram14_right.bind (run row13228Orientation.signs 32 0xa36263a03240a230431063b993b8a3b4a0b463949384b374a374423184b064b021b0b840b3403240b07442b3b0437043b34140314310421040314310b0414031)) = box13228_15_gram26_run0 := by decide +kernel

private theorem box13228_15_gram26_run : box13228_15_gram14_right.bind (run row13228Orientation.signs 32 0xa36263a03240a230431063b993b8a3b4a0b463949384b374a374423184b064b021b0b840b3403240b07442b3b0437043b34140314310421040314310b0414031) = box13228_15_gram26_run0 :=
  box13228_15_gram26_run0_eq

def box13228_15_gram26 : Tree 12 := .close 32 0xa36263a03240a230431063b993b8a3b4a0b463949384b374a374423184b064b021b0b840b3403240b07442b3b0437043b34140314310421040314310b0414031
private theorem box13228_15_gram26_checked : box13228_15_gram26.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box13228_15_gram26_run (by decide +kernel)

def box13228_15_gram14 : Tree 12 := .split 0 0x0 3 4 (97753605639841) box13228_15_gram15 box13228_15_gram26
private theorem box13228_15_gram14_checked : box13228_15_gram14.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box13228_15_gram14_run box13228_15_gram14_left_eq box13228_15_gram14_right_eq box13228_15_gram15_checked box13228_15_gram26_checked

def box13228_15_gram0 : Tree 12 := .split 10 0x213032102130321051b4b1742130b1a797b44371 4 8 (115344141586572) box13228_15_gram1 box13228_15_gram14
private theorem box13228_15_gram0_checked : box13228_15_gram0.checkToFrom row13228Orientation.signs (fun _ => false) box13228_15_start = true :=
  Tree.checkToFrom_split_eq box13228_15_gram0_run box13228_15_gram0_left_eq box13228_15_gram0_right_eq box13228_15_gram1_checked box13228_15_gram14_checked

def box13228_15 : CoherenceTree 12 := .box box13228_15_gram0

theorem box13228_15_checked : box13228_15.withAngles row13228Pattern row13228Orientation.signs row13228Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13228Pattern) (s := row13228Orientation.signs) (cuts := row13228Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box13228_15_gram0)
    box13228_15_start_eq box13228_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
