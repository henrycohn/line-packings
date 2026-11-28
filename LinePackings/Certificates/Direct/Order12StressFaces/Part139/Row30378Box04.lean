module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30378 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30378_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30378Pattern row30378Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30378_4_start : Option (Grid 12) := box30378_4_startRows.map Grid.ofRows
private theorem box30378_4_start_eq : (some (angleStart row30378Pattern row30378Cuts (205265626766245, 205635062673177))) = box30378_4_start := by decide +kernel

private def box30378_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_start.bind (run row30378Orientation.signs 10 0xb7a9a9b73260613075b9b7a9a9b7b796b2866082))).map Grid.toRows)
private def box30378_4_gram0_run0 : Option (Grid 12) := box30378_4_gram0_run0Rows.map Grid.ofRows
private theorem box30378_4_gram0_run0_eq : (box30378_4_start.bind (run row30378Orientation.signs 10 0xb7a9a9b73260613075b9b7a9a9b7b796b2866082)) = box30378_4_gram0_run0 := by decide +kernel

private theorem box30378_4_gram0_run : box30378_4_start.bind (run row30378Orientation.signs 10 0xb7a9a9b73260613075b9b7a9a9b7b796b2866082) = box30378_4_gram0_run0 :=
  box30378_4_gram0_run0_eq

private def box30378_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram0_run0 0 0 7 8 (119373462783463) false).map Grid.toRows)
private def box30378_4_gram0_left : Option (Grid 12) := box30378_4_gram0_leftRows.map Grid.ofRows
private theorem box30378_4_gram0_left_eq : splitChild? row30378Orientation.signs box30378_4_gram0_run0 0 0 7 8 (119373462783463) false = box30378_4_gram0_left := by decide +kernel

private def box30378_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram0_run0 0 0 7 8 (119373462783463) true).map Grid.toRows)
private def box30378_4_gram0_right : Option (Grid 12) := box30378_4_gram0_rightRows.map Grid.ofRows
private theorem box30378_4_gram0_right_eq : splitChild? row30378Orientation.signs box30378_4_gram0_run0 0 0 7 8 (119373462783463) true = box30378_4_gram0_right := by decide +kernel

private def box30378_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram0_left.bind (run row30378Orientation.signs 6 0x7280726087a9708670839873))).map Grid.toRows)
private def box30378_4_gram1_run0 : Option (Grid 12) := box30378_4_gram1_run0Rows.map Grid.ofRows
private theorem box30378_4_gram1_run0_eq : (box30378_4_gram0_left.bind (run row30378Orientation.signs 6 0x7280726087a9708670839873)) = box30378_4_gram1_run0 := by decide +kernel

private theorem box30378_4_gram1_run : box30378_4_gram0_left.bind (run row30378Orientation.signs 6 0x7280726087a9708670839873) = box30378_4_gram1_run0 :=
  box30378_4_gram1_run0_eq

private def box30378_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram1_run0 0 0 7 11 (64834261063085) false).map Grid.toRows)
private def box30378_4_gram1_left : Option (Grid 12) := box30378_4_gram1_leftRows.map Grid.ofRows
private theorem box30378_4_gram1_left_eq : splitChild? row30378Orientation.signs box30378_4_gram1_run0 0 0 7 11 (64834261063085) false = box30378_4_gram1_left := by decide +kernel

private def box30378_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram1_run0 0 0 7 11 (64834261063085) true).map Grid.toRows)
private def box30378_4_gram1_right : Option (Grid 12) := box30378_4_gram1_rightRows.map Grid.ofRows
private theorem box30378_4_gram1_right_eq : splitChild? row30378Orientation.signs box30378_4_gram1_run0 0 0 7 11 (64834261063085) true = box30378_4_gram1_right := by decide +kernel

private def box30378_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram1_left.bind (run row30378Orientation.signs 2 0x908696b7))).map Grid.toRows)
private def box30378_4_gram2_run0 : Option (Grid 12) := box30378_4_gram2_run0Rows.map Grid.ofRows
private theorem box30378_4_gram2_run0_eq : (box30378_4_gram1_left.bind (run row30378Orientation.signs 2 0x908696b7)) = box30378_4_gram2_run0 := by decide +kernel

private theorem box30378_4_gram2_run : box30378_4_gram1_left.bind (run row30378Orientation.signs 2 0x908696b7) = box30378_4_gram2_run0 :=
  box30378_4_gram2_run0_eq

private def box30378_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram2_run0 0 0 7 8 (90128015270581) false).map Grid.toRows)
private def box30378_4_gram2_left : Option (Grid 12) := box30378_4_gram2_leftRows.map Grid.ofRows
private theorem box30378_4_gram2_left_eq : splitChild? row30378Orientation.signs box30378_4_gram2_run0 0 0 7 8 (90128015270581) false = box30378_4_gram2_left := by decide +kernel

private def box30378_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram2_run0 0 0 7 8 (90128015270581) true).map Grid.toRows)
private def box30378_4_gram2_right : Option (Grid 12) := box30378_4_gram2_rightRows.map Grid.ofRows
private theorem box30378_4_gram2_right_eq : splitChild? row30378Orientation.signs box30378_4_gram2_run0 0 0 7 8 (90128015270581) true = box30378_4_gram2_right := by decide +kernel

private def box30378_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram2_left.bind (run row30378Orientation.signs 1 0x8276))).map Grid.toRows)
private def box30378_4_gram3_run0 : Option (Grid 12) := box30378_4_gram3_run0Rows.map Grid.ofRows
private theorem box30378_4_gram3_run0_eq : (box30378_4_gram2_left.bind (run row30378Orientation.signs 1 0x8276)) = box30378_4_gram3_run0 := by decide +kernel

private theorem box30378_4_gram3_run : box30378_4_gram2_left.bind (run row30378Orientation.signs 1 0x8276) = box30378_4_gram3_run0 :=
  box30378_4_gram3_run0_eq

def box30378_4_gram3 : Tree 12 := .close 1 0x8276
private theorem box30378_4_gram3_checked : box30378_4_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box30378_4_gram3_run (by decide +kernel)

private def box30378_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram2_right.bind (run row30378Orientation.signs 7 0x706363a7a680a073b3a7a3877086))).map Grid.toRows)
private def box30378_4_gram4_run0 : Option (Grid 12) := box30378_4_gram4_run0Rows.map Grid.ofRows
private theorem box30378_4_gram4_run0_eq : (box30378_4_gram2_right.bind (run row30378Orientation.signs 7 0x706363a7a680a073b3a7a3877086)) = box30378_4_gram4_run0 := by decide +kernel

private theorem box30378_4_gram4_run : box30378_4_gram2_right.bind (run row30378Orientation.signs 7 0x706363a7a680a073b3a7a3877086) = box30378_4_gram4_run0 :=
  box30378_4_gram4_run0_eq

private def box30378_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram4_run0 0 0 7 11 (41369600495497) false).map Grid.toRows)
private def box30378_4_gram4_left : Option (Grid 12) := box30378_4_gram4_leftRows.map Grid.ofRows
private theorem box30378_4_gram4_left_eq : splitChild? row30378Orientation.signs box30378_4_gram4_run0 0 0 7 11 (41369600495497) false = box30378_4_gram4_left := by decide +kernel

private def box30378_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram4_run0 0 0 7 11 (41369600495497) true).map Grid.toRows)
private def box30378_4_gram4_right : Option (Grid 12) := box30378_4_gram4_rightRows.map Grid.ofRows
private theorem box30378_4_gram4_right_eq : splitChild? row30378Orientation.signs box30378_4_gram4_run0 0 0 7 11 (41369600495497) true = box30378_4_gram4_right := by decide +kernel

private def box30378_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram4_left.bind (run row30378Orientation.signs 18 0x987397529280923095b7928690869276978380737562728075b875986598709898b796b7))).map Grid.toRows)
private def box30378_4_gram5_run0 : Option (Grid 12) := box30378_4_gram5_run0Rows.map Grid.ofRows
private theorem box30378_4_gram5_run0_eq : (box30378_4_gram4_left.bind (run row30378Orientation.signs 18 0x987397529280923095b7928690869276978380737562728075b875986598709898b796b7)) = box30378_4_gram5_run0 := by decide +kernel

private theorem box30378_4_gram5_run : box30378_4_gram4_left.bind (run row30378Orientation.signs 18 0x987397529280923095b7928690869276978380737562728075b875986598709898b796b7) = box30378_4_gram5_run0 :=
  box30378_4_gram5_run0_eq

def box30378_4_gram5 : Tree 12 := .close 18 0x987397529280923095b7928690869276978380737562728075b875986598709898b796b7
private theorem box30378_4_gram5_checked : box30378_4_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box30378_4_gram5_run (by decide +kernel)

private def box30378_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram4_right.bind (run row30378Orientation.signs 22 0x70b670a6a09670969786a08690867086b076b09397836073706396a0986063a8a9b798b7a6b796b7b3a7b387))).map Grid.toRows)
private def box30378_4_gram6_run0 : Option (Grid 12) := box30378_4_gram6_run0Rows.map Grid.ofRows
private theorem box30378_4_gram6_run0_eq : (box30378_4_gram4_right.bind (run row30378Orientation.signs 22 0x70b670a6a09670969786a08690867086b076b09397836073706396a0986063a8a9b798b7a6b796b7b3a7b387)) = box30378_4_gram6_run0 := by decide +kernel

private theorem box30378_4_gram6_run : box30378_4_gram4_right.bind (run row30378Orientation.signs 22 0x70b670a6a09670969786a08690867086b076b09397836073706396a0986063a8a9b798b7a6b796b7b3a7b387) = box30378_4_gram6_run0 :=
  box30378_4_gram6_run0_eq

def box30378_4_gram6 : Tree 12 := .close 22 0x70b670a6a09670969786a08690867086b076b09397836073706396a0986063a8a9b798b7a6b796b7b3a7b387
private theorem box30378_4_gram6_checked : box30378_4_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box30378_4_gram6_run (by decide +kernel)

def box30378_4_gram4 : Tree 12 := .split 7 0x706363a7a680a073b3a7a3877086 7 11 (41369600495497) box30378_4_gram5 box30378_4_gram6
private theorem box30378_4_gram4_checked : box30378_4_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30378_4_gram4_run box30378_4_gram4_left_eq box30378_4_gram4_right_eq box30378_4_gram5_checked box30378_4_gram6_checked

def box30378_4_gram2 : Tree 12 := .split 2 0x908696b7 7 8 (90128015270581) box30378_4_gram3 box30378_4_gram4
private theorem box30378_4_gram2_checked : box30378_4_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30378_4_gram2_run box30378_4_gram2_left_eq box30378_4_gram2_right_eq box30378_4_gram3_checked box30378_4_gram4_checked

private def box30378_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram1_right.bind (run row30378Orientation.signs 3 0x7082706272b6))).map Grid.toRows)
private def box30378_4_gram7_run0 : Option (Grid 12) := box30378_4_gram7_run0Rows.map Grid.ofRows
private theorem box30378_4_gram7_run0_eq : (box30378_4_gram1_right.bind (run row30378Orientation.signs 3 0x7082706272b6)) = box30378_4_gram7_run0 := by decide +kernel

private theorem box30378_4_gram7_run : box30378_4_gram1_right.bind (run row30378Orientation.signs 3 0x7082706272b6) = box30378_4_gram7_run0 :=
  box30378_4_gram7_run0_eq

def box30378_4_gram7 : Tree 12 := .close 3 0x7082706272b6
private theorem box30378_4_gram7_checked : box30378_4_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box30378_4_gram7_run (by decide +kernel)

def box30378_4_gram1 : Tree 12 := .split 6 0x7280726087a9708670839873 7 11 (64834261063085) box30378_4_gram2 box30378_4_gram7
private theorem box30378_4_gram1_checked : box30378_4_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30378_4_gram1_run box30378_4_gram1_left_eq box30378_4_gram1_right_eq box30378_4_gram2_checked box30378_4_gram7_checked

private theorem box30378_4_gram8_run : box30378_4_gram0_right.bind (run row30378Orientation.signs 0 0x0) = box30378_4_gram0_right :=
  run_from_zero row30378Orientation.signs 0 box30378_4_gram0_right

private def box30378_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram0_right 0 0 7 11 (64834261063085) false).map Grid.toRows)
private def box30378_4_gram8_left : Option (Grid 12) := box30378_4_gram8_leftRows.map Grid.ofRows
private theorem box30378_4_gram8_left_eq : splitChild? row30378Orientation.signs box30378_4_gram0_right 0 0 7 11 (64834261063085) false = box30378_4_gram8_left := by decide +kernel

private def box30378_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram0_right 0 0 7 11 (64834261063085) true).map Grid.toRows)
private def box30378_4_gram8_right : Option (Grid 12) := box30378_4_gram8_rightRows.map Grid.ofRows
private theorem box30378_4_gram8_right_eq : splitChild? row30378Orientation.signs box30378_4_gram0_right 0 0 7 11 (64834261063085) true = box30378_4_gram8_right := by decide +kernel

private def box30378_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram8_left.bind (run row30378Orientation.signs 2 0x908696b7))).map Grid.toRows)
private def box30378_4_gram9_run0 : Option (Grid 12) := box30378_4_gram9_run0Rows.map Grid.ofRows
private theorem box30378_4_gram9_run0_eq : (box30378_4_gram8_left.bind (run row30378Orientation.signs 2 0x908696b7)) = box30378_4_gram9_run0 := by decide +kernel

private theorem box30378_4_gram9_run : box30378_4_gram8_left.bind (run row30378Orientation.signs 2 0x908696b7) = box30378_4_gram9_run0 :=
  box30378_4_gram9_run0_eq

private def box30378_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram9_run0 0 0 7 8 (162504262728320) false).map Grid.toRows)
private def box30378_4_gram9_left : Option (Grid 12) := box30378_4_gram9_leftRows.map Grid.ofRows
private theorem box30378_4_gram9_left_eq : splitChild? row30378Orientation.signs box30378_4_gram9_run0 0 0 7 8 (162504262728320) false = box30378_4_gram9_left := by decide +kernel

private def box30378_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram9_run0 0 0 7 8 (162504262728320) true).map Grid.toRows)
private def box30378_4_gram9_right : Option (Grid 12) := box30378_4_gram9_rightRows.map Grid.ofRows
private theorem box30378_4_gram9_right_eq : splitChild? row30378Orientation.signs box30378_4_gram9_run0 0 0 7 8 (162504262728320) true = box30378_4_gram9_right := by decide +kernel

private def box30378_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram9_left.bind (run row30378Orientation.signs 2 0xa3877083))).map Grid.toRows)
private def box30378_4_gram10_run0 : Option (Grid 12) := box30378_4_gram10_run0Rows.map Grid.ofRows
private theorem box30378_4_gram10_run0_eq : (box30378_4_gram9_left.bind (run row30378Orientation.signs 2 0xa3877083)) = box30378_4_gram10_run0 := by decide +kernel

private theorem box30378_4_gram10_run : box30378_4_gram9_left.bind (run row30378Orientation.signs 2 0xa3877083) = box30378_4_gram10_run0 :=
  box30378_4_gram10_run0_eq

private def box30378_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram10_run0 0 0 7 11 (41369600495497) false).map Grid.toRows)
private def box30378_4_gram10_left : Option (Grid 12) := box30378_4_gram10_leftRows.map Grid.ofRows
private theorem box30378_4_gram10_left_eq : splitChild? row30378Orientation.signs box30378_4_gram10_run0 0 0 7 11 (41369600495497) false = box30378_4_gram10_left := by decide +kernel

private def box30378_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram10_run0 0 0 7 11 (41369600495497) true).map Grid.toRows)
private def box30378_4_gram10_right : Option (Grid 12) := box30378_4_gram10_rightRows.map Grid.ofRows
private theorem box30378_4_gram10_right_eq : splitChild? row30378Orientation.signs box30378_4_gram10_run0 0 0 7 11 (41369600495497) true = box30378_4_gram10_right := by decide +kernel

private theorem box30378_4_gram11_run : box30378_4_gram10_left.bind (run row30378Orientation.signs 0 0x0) = box30378_4_gram10_left :=
  run_from_zero row30378Orientation.signs 0 box30378_4_gram10_left

private def box30378_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram10_left 0 0 7 8 (140938862755891) false).map Grid.toRows)
private def box30378_4_gram11_left : Option (Grid 12) := box30378_4_gram11_leftRows.map Grid.ofRows
private theorem box30378_4_gram11_left_eq : splitChild? row30378Orientation.signs box30378_4_gram10_left 0 0 7 8 (140938862755891) false = box30378_4_gram11_left := by decide +kernel

private def box30378_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram10_left 0 0 7 8 (140938862755891) true).map Grid.toRows)
private def box30378_4_gram11_right : Option (Grid 12) := box30378_4_gram11_rightRows.map Grid.ofRows
private theorem box30378_4_gram11_right_eq : splitChild? row30378Orientation.signs box30378_4_gram10_left 0 0 7 8 (140938862755891) true = box30378_4_gram11_right := by decide +kernel

private def box30378_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram11_left.bind (run row30378Orientation.signs 11 0x50937153923053b8b387908675b8759898b7b3a7a387))).map Grid.toRows)
private def box30378_4_gram12_run0 : Option (Grid 12) := box30378_4_gram12_run0Rows.map Grid.ofRows
private theorem box30378_4_gram12_run0_eq : (box30378_4_gram11_left.bind (run row30378Orientation.signs 11 0x50937153923053b8b387908675b8759898b7b3a7a387)) = box30378_4_gram12_run0 := by decide +kernel

private theorem box30378_4_gram12_run : box30378_4_gram11_left.bind (run row30378Orientation.signs 11 0x50937153923053b8b387908675b8759898b7b3a7a387) = box30378_4_gram12_run0 :=
  box30378_4_gram12_run0_eq

private def box30378_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram12_run0 0 0 7 11 (29637270211703) false).map Grid.toRows)
private def box30378_4_gram12_left : Option (Grid 12) := box30378_4_gram12_leftRows.map Grid.ofRows
private theorem box30378_4_gram12_left_eq : splitChild? row30378Orientation.signs box30378_4_gram12_run0 0 0 7 11 (29637270211703) false = box30378_4_gram12_left := by decide +kernel

private def box30378_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram12_run0 0 0 7 11 (29637270211703) true).map Grid.toRows)
private def box30378_4_gram12_right : Option (Grid 12) := box30378_4_gram12_rightRows.map Grid.ofRows
private theorem box30378_4_gram12_right_eq : splitChild? row30378Orientation.signs box30378_4_gram12_run0 0 0 7 11 (29637270211703) true = box30378_4_gram12_right := by decide +kernel

private def box30378_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram12_left.bind (run row30378Orientation.signs 32 0xb076b785706375929752605270b192809860652071ba50b8609898b796b795b765b792b79086b276b0767295b17550939783807397537592605271b0968092809860712070b850b898b796b795b792869086b07672b5b093509397838073706398532153605271ba75b853b8709898b796b795b765b763b7b3a7ba87b387))).map Grid.toRows)
private def box30378_4_gram13_run0 : Option (Grid 12) := box30378_4_gram13_run0Rows.map Grid.ofRows
private theorem box30378_4_gram13_run0_eq : (box30378_4_gram12_left.bind (run row30378Orientation.signs 32 0xb076b785706375929752605270b192809860652071ba50b8609898b796b795b765b792b79086b276b0767295b17550939783807397537592605271b0968092809860712070b850b898b796b795b792869086b07672b5b093509397838073706398532153605271ba75b853b8709898b796b795b765b763b7b3a7ba87b387)) = box30378_4_gram13_run0 := by decide +kernel

private def box30378_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram13_run0.bind (run row30378Orientation.signs 31 0xb076b785706375929752605270b192809860652071ba50b8609898b796b795b765b792b79086b276b0767295b17550939783807397537592605271b09680))).map Grid.toRows)
private def box30378_4_gram13_run32 : Option (Grid 12) := box30378_4_gram13_run32Rows.map Grid.ofRows
private theorem box30378_4_gram13_run32_eq : (box30378_4_gram13_run0.bind (run row30378Orientation.signs 31 0xb076b785706375929752605270b192809860652071ba50b8609898b796b795b765b792b79086b276b0767295b17550939783807397537592605271b09680)) = box30378_4_gram13_run32 := by decide +kernel

private theorem box30378_4_gram13_run : box30378_4_gram12_left.bind (run row30378Orientation.signs 63 0xb076b785706375929752605270b192809860652071ba50b8609898b796b795b765b792b79086b276b0767295b17550939783807397537592605271b0968092809860712070b850b898b796b795b792869086b07672b5b093509397838073706398532153605271ba75b853b8709898b796b795b765b763b7b3a7ba87b387) = box30378_4_gram13_run32 :=
  run_from_eq row30378Orientation.signs 32 31 0xb076b785706375929752605270b192809860652071ba50b8609898b796b795b765b792b79086b276b0767295b17550939783807397537592605271b0968092809860712070b850b898b796b795b792869086b07672b5b093509397838073706398532153605271ba75b853b8709898b796b795b765b763b7b3a7ba87b387 box30378_4_gram13_run0_eq (box30378_4_gram13_run32_eq)

def box30378_4_gram13 : Tree 12 := .close 63 0xb076b785706375929752605270b192809860652071ba50b8609898b796b795b765b792b79086b276b0767295b17550939783807397537592605271b0968092809860712070b850b898b796b795b792869086b07672b5b093509397838073706398532153605271ba75b853b8709898b796b795b765b763b7b3a7ba87b387
private theorem box30378_4_gram13_checked : box30378_4_gram13.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box30378_4_gram13_run (by decide +kernel)

private def box30378_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram12_right.bind (run row30378Orientation.signs 10 0x6520609898b796b7659775b680939783986096b7))).map Grid.toRows)
private def box30378_4_gram14_run0 : Option (Grid 12) := box30378_4_gram14_run0Rows.map Grid.ofRows
private theorem box30378_4_gram14_run0_eq : (box30378_4_gram12_right.bind (run row30378Orientation.signs 10 0x6520609898b796b7659775b680939783986096b7)) = box30378_4_gram14_run0 := by decide +kernel

private theorem box30378_4_gram14_run : box30378_4_gram12_right.bind (run row30378Orientation.signs 10 0x6520609898b796b7659775b680939783986096b7) = box30378_4_gram14_run0 :=
  box30378_4_gram14_run0_eq

def box30378_4_gram14 : Tree 12 := .close 10 0x6520609898b796b7659775b680939783986096b7
private theorem box30378_4_gram14_checked : box30378_4_gram14.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box30378_4_gram14_run (by decide +kernel)

def box30378_4_gram12 : Tree 12 := .split 11 0x50937153923053b8b387908675b8759898b7b3a7a387 7 11 (29637270211703) box30378_4_gram13 box30378_4_gram14
private theorem box30378_4_gram12_checked : box30378_4_gram12.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box30378_4_gram12_run box30378_4_gram12_left_eq box30378_4_gram12_right_eq box30378_4_gram13_checked box30378_4_gram14_checked

private def box30378_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram11_right.bind (run row30378Orientation.signs 5 0x978398a7978398b7a387))).map Grid.toRows)
private def box30378_4_gram15_run0 : Option (Grid 12) := box30378_4_gram15_run0Rows.map Grid.ofRows
private theorem box30378_4_gram15_run0_eq : (box30378_4_gram11_right.bind (run row30378Orientation.signs 5 0x978398a7978398b7a387)) = box30378_4_gram15_run0 := by decide +kernel

private theorem box30378_4_gram15_run : box30378_4_gram11_right.bind (run row30378Orientation.signs 5 0x978398a7978398b7a387) = box30378_4_gram15_run0 :=
  box30378_4_gram15_run0_eq

private def box30378_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram15_run0 0 0 7 11 (29637270211703) false).map Grid.toRows)
private def box30378_4_gram15_left : Option (Grid 12) := box30378_4_gram15_leftRows.map Grid.ofRows
private theorem box30378_4_gram15_left_eq : splitChild? row30378Orientation.signs box30378_4_gram15_run0 0 0 7 11 (29637270211703) false = box30378_4_gram15_left := by decide +kernel

private def box30378_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram15_run0 0 0 7 11 (29637270211703) true).map Grid.toRows)
private def box30378_4_gram15_right : Option (Grid 12) := box30378_4_gram15_rightRows.map Grid.ofRows
private theorem box30378_4_gram15_right_eq : splitChild? row30378Orientation.signs box30378_4_gram15_run0 0 0 7 11 (29637270211703) true = box30378_4_gram15_right := by decide +kernel

private def box30378_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram15_left.bind (run row30378Orientation.signs 32 0xa194a1b0ba80a9b791b7a096b076b17591a48073715375926082a0b17051a1b0ba80a680968092803160613071ba50b895b761b763a792869086b07682b5b1758073a063a0b17051a1b071b0a68071ba75926082a0b1a1b09280a1b7b2979286b276b07682b57295a09450937083a0637063715392807130312021ba95b7b297a2979086b276a295729532958093759260824051928092309086b09380935093326053b8a5b795b763b763a7b38792869086927672b575b87598a9b798b7a6b796b7b3a7a073))).map Grid.toRows)
private def box30378_4_gram16_run0 : Option (Grid 12) := box30378_4_gram16_run0Rows.map Grid.ofRows
private theorem box30378_4_gram16_run0_eq : (box30378_4_gram15_left.bind (run row30378Orientation.signs 32 0xa194a1b0ba80a9b791b7a096b076b17591a48073715375926082a0b17051a1b0ba80a680968092803160613071ba50b895b761b763a792869086b07682b5b1758073a063a0b17051a1b071b0a68071ba75926082a0b1a1b09280a1b7b2979286b276b07682b57295a09450937083a0637063715392807130312021ba95b7b297a2979086b276a295729532958093759260824051928092309086b09380935093326053b8a5b795b763b763a7b38792869086927672b575b87598a9b798b7a6b796b7b3a7a073)) = box30378_4_gram16_run0 := by decide +kernel

private def box30378_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram16_run0.bind (run row30378Orientation.signs 32 0xa194a1b0ba80a9b791b7a096b076b17591a48073715375926082a0b17051a1b0ba80a680968092803160613071ba50b895b761b763a792869086b07682b5b1758073a063a0b17051a1b071b0a68071ba75926082a0b1a1b09280a1b7b2979286b276b07682b57295a09450937083a0637063715392807130312021ba95b7b297a2979086b276))).map Grid.toRows)
private def box30378_4_gram16_run32 : Option (Grid 12) := box30378_4_gram16_run32Rows.map Grid.ofRows
private theorem box30378_4_gram16_run32_eq : (box30378_4_gram16_run0.bind (run row30378Orientation.signs 32 0xa194a1b0ba80a9b791b7a096b076b17591a48073715375926082a0b17051a1b0ba80a680968092803160613071ba50b895b761b763a792869086b07682b5b1758073a063a0b17051a1b071b0a68071ba75926082a0b1a1b09280a1b7b2979286b276b07682b57295a09450937083a0637063715392807130312021ba95b7b297a2979086b276)) = box30378_4_gram16_run32 := by decide +kernel

private def box30378_4_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram16_run32.bind (run row30378Orientation.signs 32 0xa194a1b0ba80a9b791b7a096b076b17591a48073715375926082a0b17051a1b0ba80a680968092803160613071ba50b895b761b763a792869086b07682b5b1758073a063a0b1))).map Grid.toRows)
private def box30378_4_gram16_run64 : Option (Grid 12) := box30378_4_gram16_run64Rows.map Grid.ofRows
private theorem box30378_4_gram16_run64_eq : (box30378_4_gram16_run32.bind (run row30378Orientation.signs 32 0xa194a1b0ba80a9b791b7a096b076b17591a48073715375926082a0b17051a1b0ba80a680968092803160613071ba50b895b761b763a792869086b07682b5b1758073a063a0b1)) = box30378_4_gram16_run64 := by decide +kernel

private def box30378_4_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram16_run64.bind (run row30378Orientation.signs 3 0xa194a1b0ba80))).map Grid.toRows)
private def box30378_4_gram16_run96 : Option (Grid 12) := box30378_4_gram16_run96Rows.map Grid.ofRows
private theorem box30378_4_gram16_run96_eq : (box30378_4_gram16_run64.bind (run row30378Orientation.signs 3 0xa194a1b0ba80)) = box30378_4_gram16_run96 := by decide +kernel

private theorem box30378_4_gram16_run : box30378_4_gram15_left.bind (run row30378Orientation.signs 99 0xa194a1b0ba80a9b791b7a096b076b17591a48073715375926082a0b17051a1b0ba80a680968092803160613071ba50b895b761b763a792869086b07682b5b1758073a063a0b17051a1b071b0a68071ba75926082a0b1a1b09280a1b7b2979286b276b07682b57295a09450937083a0637063715392807130312021ba95b7b297a2979086b276a295729532958093759260824051928092309086b09380935093326053b8a5b795b763b763a7b38792869086927672b575b87598a9b798b7a6b796b7b3a7a073) = box30378_4_gram16_run96 :=
  run_from_eq row30378Orientation.signs 32 67 0xa194a1b0ba80a9b791b7a096b076b17591a48073715375926082a0b17051a1b0ba80a680968092803160613071ba50b895b761b763a792869086b07682b5b1758073a063a0b17051a1b071b0a68071ba75926082a0b1a1b09280a1b7b2979286b276b07682b57295a09450937083a0637063715392807130312021ba95b7b297a2979086b276a295729532958093759260824051928092309086b09380935093326053b8a5b795b763b763a7b38792869086927672b575b87598a9b798b7a6b796b7b3a7a073 box30378_4_gram16_run0_eq (run_from_eq row30378Orientation.signs 32 35 0xa194a1b0ba80a9b791b7a096b076b17591a48073715375926082a0b17051a1b0ba80a680968092803160613071ba50b895b761b763a792869086b07682b5b1758073a063a0b17051a1b071b0a68071ba75926082a0b1a1b09280a1b7b2979286b276b07682b57295a09450937083a0637063715392807130312021ba95b7b297a2979086b276 box30378_4_gram16_run32_eq (run_from_eq row30378Orientation.signs 32 3 0xa194a1b0ba80a9b791b7a096b076b17591a48073715375926082a0b17051a1b0ba80a680968092803160613071ba50b895b761b763a792869086b07682b5b1758073a063a0b1 box30378_4_gram16_run64_eq (box30378_4_gram16_run96_eq)))

def box30378_4_gram16 : Tree 12 := .close 99 0xa194a1b0ba80a9b791b7a096b076b17591a48073715375926082a0b17051a1b0ba80a680968092803160613071ba50b895b761b763a792869086b07682b5b1758073a063a0b17051a1b071b0a68071ba75926082a0b1a1b09280a1b7b2979286b276b07682b57295a09450937083a0637063715392807130312021ba95b7b297a2979086b276a295729532958093759260824051928092309086b09380935093326053b8a5b795b763b763a7b38792869086927672b575b87598a9b798b7a6b796b7b3a7a073
private theorem box30378_4_gram16_checked : box30378_4_gram16.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box30378_4_gram16_run (by decide +kernel)

private def box30378_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram15_right.bind (run row30378Orientation.signs 32 0xba10a1b7b097a18581b071b0a580712070bab09770a6a096b076a0948093708321536082728070a896b7a096a0869086b093809350939783a9b798b7a6b796b7b3a79086a073))).map Grid.toRows)
private def box30378_4_gram17_run0 : Option (Grid 12) := box30378_4_gram17_run0Rows.map Grid.ofRows
private theorem box30378_4_gram17_run0_eq : (box30378_4_gram15_right.bind (run row30378Orientation.signs 32 0xba10a1b7b097a18581b071b0a580712070bab09770a6a096b076a0948093708321536082728070a896b7a096a0869086b093809350939783a9b798b7a6b796b7b3a79086a073)) = box30378_4_gram17_run0 := by decide +kernel

private def box30378_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram17_run0.bind (run row30378Orientation.signs 3 0xba10a1b7b097))).map Grid.toRows)
private def box30378_4_gram17_run32 : Option (Grid 12) := box30378_4_gram17_run32Rows.map Grid.ofRows
private theorem box30378_4_gram17_run32_eq : (box30378_4_gram17_run0.bind (run row30378Orientation.signs 3 0xba10a1b7b097)) = box30378_4_gram17_run32 := by decide +kernel

private theorem box30378_4_gram17_run : box30378_4_gram15_right.bind (run row30378Orientation.signs 35 0xba10a1b7b097a18581b071b0a580712070bab09770a6a096b076a0948093708321536082728070a896b7a096a0869086b093809350939783a9b798b7a6b796b7b3a79086a073) = box30378_4_gram17_run32 :=
  run_from_eq row30378Orientation.signs 32 3 0xba10a1b7b097a18581b071b0a580712070bab09770a6a096b076a0948093708321536082728070a896b7a096a0869086b093809350939783a9b798b7a6b796b7b3a79086a073 box30378_4_gram17_run0_eq (box30378_4_gram17_run32_eq)

def box30378_4_gram17 : Tree 12 := .close 35 0xba10a1b7b097a18581b071b0a580712070bab09770a6a096b076a0948093708321536082728070a896b7a096a0869086b093809350939783a9b798b7a6b796b7b3a79086a073
private theorem box30378_4_gram17_checked : box30378_4_gram17.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box30378_4_gram17_run (by decide +kernel)

def box30378_4_gram15 : Tree 12 := .split 5 0x978398a7978398b7a387 7 11 (29637270211703) box30378_4_gram16 box30378_4_gram17
private theorem box30378_4_gram15_checked : box30378_4_gram15.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box30378_4_gram15_run box30378_4_gram15_left_eq box30378_4_gram15_right_eq box30378_4_gram16_checked box30378_4_gram17_checked

def box30378_4_gram11 : Tree 12 := .split 0 0x0 7 8 (140938862755891) box30378_4_gram12 box30378_4_gram15
private theorem box30378_4_gram11_checked : box30378_4_gram11.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box30378_4_gram11_run box30378_4_gram11_left_eq box30378_4_gram11_right_eq box30378_4_gram12_checked box30378_4_gram15_checked

private def box30378_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram10_right.bind (run row30378Orientation.signs 32 0x70a6a0967096907697837083605296709860652070ba50b896b798a7a6976597b097609775b670a6a096a0869086b076b093809397837083a073706360826380986096ba75a896b798a7a697a5976597b397639775b6908680939783986096ba65b975a896b798a7a697a59775b690869783986075b965b9a9b7a6b796b7))).map Grid.toRows)
private def box30378_4_gram18_run0 : Option (Grid 12) := box30378_4_gram18_run0Rows.map Grid.ofRows
private theorem box30378_4_gram18_run0_eq : (box30378_4_gram10_right.bind (run row30378Orientation.signs 32 0x70a6a0967096907697837083605296709860652070ba50b896b798a7a6976597b097609775b670a6a096a0869086b076b093809397837083a073706360826380986096ba75a896b798a7a697a5976597b397639775b6908680939783986096ba65b975a896b798a7a697a59775b690869783986075b965b9a9b7a6b796b7)) = box30378_4_gram18_run0 := by decide +kernel

private def box30378_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram18_run0.bind (run row30378Orientation.signs 31 0x70a6a0967096907697837083605296709860652070ba50b896b798a7a6976597b097609775b670a6a096a0869086b076b093809397837083a07370636082))).map Grid.toRows)
private def box30378_4_gram18_run32 : Option (Grid 12) := box30378_4_gram18_run32Rows.map Grid.ofRows
private theorem box30378_4_gram18_run32_eq : (box30378_4_gram18_run0.bind (run row30378Orientation.signs 31 0x70a6a0967096907697837083605296709860652070ba50b896b798a7a6976597b097609775b670a6a096a0869086b076b093809397837083a07370636082)) = box30378_4_gram18_run32 := by decide +kernel

private theorem box30378_4_gram18_run : box30378_4_gram10_right.bind (run row30378Orientation.signs 63 0x70a6a0967096907697837083605296709860652070ba50b896b798a7a6976597b097609775b670a6a096a0869086b076b093809397837083a073706360826380986096ba75a896b798a7a697a5976597b397639775b6908680939783986096ba65b975a896b798a7a697a59775b690869783986075b965b9a9b7a6b796b7) = box30378_4_gram18_run32 :=
  run_from_eq row30378Orientation.signs 32 31 0x70a6a0967096907697837083605296709860652070ba50b896b798a7a6976597b097609775b670a6a096a0869086b076b093809397837083a073706360826380986096ba75a896b798a7a697a5976597b397639775b6908680939783986096ba65b975a896b798a7a697a59775b690869783986075b965b9a9b7a6b796b7 box30378_4_gram18_run0_eq (box30378_4_gram18_run32_eq)

def box30378_4_gram18 : Tree 12 := .close 63 0x70a6a0967096907697837083605296709860652070ba50b896b798a7a6976597b097609775b670a6a096a0869086b076b093809397837083a073706360826380986096ba75a896b798a7a697a5976597b397639775b6908680939783986096ba65b975a896b798a7a697a59775b690869783986075b965b9a9b7a6b796b7
private theorem box30378_4_gram18_checked : box30378_4_gram18.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box30378_4_gram18_run (by decide +kernel)

def box30378_4_gram10 : Tree 12 := .split 2 0xa3877083 7 11 (41369600495497) box30378_4_gram11 box30378_4_gram18
private theorem box30378_4_gram10_checked : box30378_4_gram10.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box30378_4_gram10_run box30378_4_gram10_left_eq box30378_4_gram10_right_eq box30378_4_gram11_checked box30378_4_gram18_checked

private def box30378_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram9_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
private def box30378_4_gram19_run0 : Option (Grid 12) := box30378_4_gram19_run0Rows.map Grid.ofRows
private theorem box30378_4_gram19_run0_eq : (box30378_4_gram9_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_4_gram19_run0 := by decide +kernel

private theorem box30378_4_gram19_run : box30378_4_gram9_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_4_gram19_run0 :=
  box30378_4_gram19_run0_eq

private def box30378_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram19_run0 0 0 7 11 (41369600495497) false).map Grid.toRows)
private def box30378_4_gram19_left : Option (Grid 12) := box30378_4_gram19_leftRows.map Grid.ofRows
private theorem box30378_4_gram19_left_eq : splitChild? row30378Orientation.signs box30378_4_gram19_run0 0 0 7 11 (41369600495497) false = box30378_4_gram19_left := by decide +kernel

private def box30378_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram19_run0 0 0 7 11 (41369600495497) true).map Grid.toRows)
private def box30378_4_gram19_right : Option (Grid 12) := box30378_4_gram19_rightRows.map Grid.ofRows
private theorem box30378_4_gram19_right_eq : splitChild? row30378Orientation.signs box30378_4_gram19_run0 0 0 7 11 (41369600495497) true = box30378_4_gram19_right := by decide +kernel

private def box30378_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram19_left.bind (run row30378Orientation.signs 1 0xa9b7))).map Grid.toRows)
private def box30378_4_gram20_run0 : Option (Grid 12) := box30378_4_gram20_run0Rows.map Grid.ofRows
private theorem box30378_4_gram20_run0_eq : (box30378_4_gram19_left.bind (run row30378Orientation.signs 1 0xa9b7)) = box30378_4_gram20_run0 := by decide +kernel

private theorem box30378_4_gram20_run : box30378_4_gram19_left.bind (run row30378Orientation.signs 1 0xa9b7) = box30378_4_gram20_run0 :=
  box30378_4_gram20_run0_eq

private def box30378_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram20_run0 0 0 7 8 (184069662700748) false).map Grid.toRows)
private def box30378_4_gram20_left : Option (Grid 12) := box30378_4_gram20_leftRows.map Grid.ofRows
private theorem box30378_4_gram20_left_eq : splitChild? row30378Orientation.signs box30378_4_gram20_run0 0 0 7 8 (184069662700748) false = box30378_4_gram20_left := by decide +kernel

private def box30378_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram20_run0 0 0 7 8 (184069662700748) true).map Grid.toRows)
private def box30378_4_gram20_right : Option (Grid 12) := box30378_4_gram20_rightRows.map Grid.ofRows
private theorem box30378_4_gram20_right_eq : splitChild? row30378Orientation.signs box30378_4_gram20_run0 0 0 7 8 (184069662700748) true = box30378_4_gram20_right := by decide +kernel

private def box30378_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram20_left.bind (run row30378Orientation.signs 9 0x75a8a5b775a8a597a08375b8b3a8a3879783))).map Grid.toRows)
private def box30378_4_gram21_run0 : Option (Grid 12) := box30378_4_gram21_run0Rows.map Grid.ofRows
private theorem box30378_4_gram21_run0_eq : (box30378_4_gram20_left.bind (run row30378Orientation.signs 9 0x75a8a5b775a8a597a08375b8b3a8a3879783)) = box30378_4_gram21_run0 := by decide +kernel

private theorem box30378_4_gram21_run : box30378_4_gram20_left.bind (run row30378Orientation.signs 9 0x75a8a5b775a8a597a08375b8b3a8a3879783) = box30378_4_gram21_run0 :=
  box30378_4_gram21_run0_eq

private def box30378_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram21_run0 0 0 7 11 (29637270211703) false).map Grid.toRows)
private def box30378_4_gram21_left : Option (Grid 12) := box30378_4_gram21_leftRows.map Grid.ofRows
private theorem box30378_4_gram21_left_eq : splitChild? row30378Orientation.signs box30378_4_gram21_run0 0 0 7 11 (29637270211703) false = box30378_4_gram21_left := by decide +kernel

private def box30378_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram21_run0 0 0 7 11 (29637270211703) true).map Grid.toRows)
private def box30378_4_gram21_right : Option (Grid 12) := box30378_4_gram21_rightRows.map Grid.ofRows
private theorem box30378_4_gram21_right_eq : splitChild? row30378Orientation.signs box30378_4_gram21_run0 0 0 7 11 (29637270211703) true = box30378_4_gram21_right := by decide +kernel

private def box30378_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram21_left.bind (run row30378Orientation.signs 4 0x9086a6b796b7a5b7))).map Grid.toRows)
private def box30378_4_gram22_run0 : Option (Grid 12) := box30378_4_gram22_run0Rows.map Grid.ofRows
private theorem box30378_4_gram22_run0_eq : (box30378_4_gram21_left.bind (run row30378Orientation.signs 4 0x9086a6b796b7a5b7)) = box30378_4_gram22_run0 := by decide +kernel

private theorem box30378_4_gram22_run : box30378_4_gram21_left.bind (run row30378Orientation.signs 4 0x9086a6b796b7a5b7) = box30378_4_gram22_run0 :=
  box30378_4_gram22_run0_eq

private def box30378_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram22_run0 0 0 7 8 (173286962714534) false).map Grid.toRows)
private def box30378_4_gram22_left : Option (Grid 12) := box30378_4_gram22_leftRows.map Grid.ofRows
private theorem box30378_4_gram22_left_eq : splitChild? row30378Orientation.signs box30378_4_gram22_run0 0 0 7 8 (173286962714534) false = box30378_4_gram22_left := by decide +kernel

private def box30378_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram22_run0 0 0 7 8 (173286962714534) true).map Grid.toRows)
private def box30378_4_gram22_right : Option (Grid 12) := box30378_4_gram22_rightRows.map Grid.ofRows
private theorem box30378_4_gram22_right_eq : splitChild? row30378Orientation.signs box30378_4_gram22_run0 0 0 7 8 (173286962714534) true = box30378_4_gram22_right := by decide +kernel

private def box30378_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram22_left.bind (run row30378Orientation.signs 32 0x718661303120928690865093975371532153405132609230312095b7215360823260809350939753608295b763b798a7908680939753608275b853b875a8b3a896b786b795b798a7b3a763a7a3879783))).map Grid.toRows)
private def box30378_4_gram23_run0 : Option (Grid 12) := box30378_4_gram23_run0Rows.map Grid.ofRows
private theorem box30378_4_gram23_run0_eq : (box30378_4_gram22_left.bind (run row30378Orientation.signs 32 0x718661303120928690865093975371532153405132609230312095b7215360823260809350939753608295b763b798a7908680939753608275b853b875a8b3a896b786b795b798a7b3a763a7a3879783)) = box30378_4_gram23_run0 := by decide +kernel

private def box30378_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram23_run0.bind (run row30378Orientation.signs 8 0x71866130312092869086509397537153))).map Grid.toRows)
private def box30378_4_gram23_run32 : Option (Grid 12) := box30378_4_gram23_run32Rows.map Grid.ofRows
private theorem box30378_4_gram23_run32_eq : (box30378_4_gram23_run0.bind (run row30378Orientation.signs 8 0x71866130312092869086509397537153)) = box30378_4_gram23_run32 := by decide +kernel

private theorem box30378_4_gram23_run : box30378_4_gram22_left.bind (run row30378Orientation.signs 40 0x718661303120928690865093975371532153405132609230312095b7215360823260809350939753608295b763b798a7908680939753608275b853b875a8b3a896b786b795b798a7b3a763a7a3879783) = box30378_4_gram23_run32 :=
  run_from_eq row30378Orientation.signs 32 8 0x718661303120928690865093975371532153405132609230312095b7215360823260809350939753608295b763b798a7908680939753608275b853b875a8b3a896b786b795b798a7b3a763a7a3879783 box30378_4_gram23_run0_eq (box30378_4_gram23_run32_eq)

private def box30378_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram23_run32 0 0 7 11 (23771105069806) false).map Grid.toRows)
private def box30378_4_gram23_left : Option (Grid 12) := box30378_4_gram23_leftRows.map Grid.ofRows
private theorem box30378_4_gram23_left_eq : splitChild? row30378Orientation.signs box30378_4_gram23_run32 0 0 7 11 (23771105069806) false = box30378_4_gram23_left := by decide +kernel

private def box30378_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_4_gram23_run32 0 0 7 11 (23771105069806) true).map Grid.toRows)
private def box30378_4_gram23_right : Option (Grid 12) := box30378_4_gram23_rightRows.map Grid.ofRows
private theorem box30378_4_gram23_right_eq : splitChild? row30378Orientation.signs box30378_4_gram23_run32 0 0 7 11 (23771105069806) true = box30378_4_gram23_right := by decide +kernel

private def box30378_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram23_left.bind (run row30378Orientation.signs 32 0x613031ba61a996b791b791a4a194719460a3a0b1a051a1b074a9a9b763b7a1b791b7b076b375a1947194b093a063975361536082a05174a975b853b8a9b786b7a5b795b765b763b7a1b791b7b387b375))).map Grid.toRows)
private def box30378_4_gram24_run0 : Option (Grid 12) := box30378_4_gram24_run0Rows.map Grid.ofRows
private theorem box30378_4_gram24_run0_eq : (box30378_4_gram23_left.bind (run row30378Orientation.signs 32 0x613031ba61a996b791b791a4a194719460a3a0b1a051a1b074a9a9b763b7a1b791b7b076b375a1947194b093a063975361536082a05174a975b853b8a9b786b7a5b795b765b763b7a1b791b7b387b375)) = box30378_4_gram24_run0 := by decide +kernel

private def box30378_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram24_run0.bind (run row30378Orientation.signs 8 0x613031ba61a996b791b791a4a1947194))).map Grid.toRows)
private def box30378_4_gram24_run32 : Option (Grid 12) := box30378_4_gram24_run32Rows.map Grid.ofRows
private theorem box30378_4_gram24_run32_eq : (box30378_4_gram24_run0.bind (run row30378Orientation.signs 8 0x613031ba61a996b791b791a4a1947194)) = box30378_4_gram24_run32 := by decide +kernel

private theorem box30378_4_gram24_run : box30378_4_gram23_left.bind (run row30378Orientation.signs 40 0x613031ba61a996b791b791a4a194719460a3a0b1a051a1b074a9a9b763b7a1b791b7b076b375a1947194b093a063975361536082a05174a975b853b8a9b786b7a5b795b765b763b7a1b791b7b387b375) = box30378_4_gram24_run32 :=
  run_from_eq row30378Orientation.signs 32 8 0x613031ba61a996b791b791a4a194719460a3a0b1a051a1b074a9a9b763b7a1b791b7b076b375a1947194b093a063975361536082a05174a975b853b8a9b786b7a5b795b765b763b7a1b791b7b387b375 box30378_4_gram24_run0_eq (box30378_4_gram24_run32_eq)

def box30378_4_gram24 : Tree 12 := .close 40 0x613031ba61a996b791b791a4a194719460a3a0b1a051a1b074a9a9b763b7a1b791b7b076b375a1947194b093a063975361536082a05174a975b853b8a9b786b7a5b795b765b763b7a1b791b7b387b375
private theorem box30378_4_gram24_checked : box30378_4_gram24.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box30378_4_gram24_run (by decide +kernel)

private def box30378_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram23_right.bind (run row30378Orientation.signs 32 0x7063605250a165716371a05170517531a1b071b031606130312071ba31ba21ba70baa5b763a76597a196a096b286a286b276a276b07672956194b09370935093a063706397536052a0516480613031ba65b984b964b9b4a975b853b8a9b798b7a6b796b786b7a5b795b763b7a1b791b7b497ba87b387))).map Grid.toRows)
private def box30378_4_gram25_run0 : Option (Grid 12) := box30378_4_gram25_run0Rows.map Grid.ofRows
private theorem box30378_4_gram25_run0_eq : (box30378_4_gram23_right.bind (run row30378Orientation.signs 32 0x7063605250a165716371a05170517531a1b071b031606130312071ba31ba21ba70baa5b763a76597a196a096b286a286b276a276b07672956194b09370935093a063706397536052a0516480613031ba65b984b964b9b4a975b853b8a9b798b7a6b796b786b7a5b795b763b7a1b791b7b497ba87b387)) = box30378_4_gram25_run0 := by decide +kernel

private def box30378_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram25_run0.bind (run row30378Orientation.signs 27 0x7063605250a165716371a05170517531a1b071b031606130312071ba31ba21ba70baa5b763a76597a196a096b286a286b276a276b076))).map Grid.toRows)
private def box30378_4_gram25_run32 : Option (Grid 12) := box30378_4_gram25_run32Rows.map Grid.ofRows
private theorem box30378_4_gram25_run32_eq : (box30378_4_gram25_run0.bind (run row30378Orientation.signs 27 0x7063605250a165716371a05170517531a1b071b031606130312071ba31ba21ba70baa5b763a76597a196a096b286a286b276a276b076)) = box30378_4_gram25_run32 := by decide +kernel

private theorem box30378_4_gram25_run : box30378_4_gram23_right.bind (run row30378Orientation.signs 59 0x7063605250a165716371a05170517531a1b071b031606130312071ba31ba21ba70baa5b763a76597a196a096b286a286b276a276b07672956194b09370935093a063706397536052a0516480613031ba65b984b964b9b4a975b853b8a9b798b7a6b796b786b7a5b795b763b7a1b791b7b497ba87b387) = box30378_4_gram25_run32 :=
  run_from_eq row30378Orientation.signs 32 27 0x7063605250a165716371a05170517531a1b071b031606130312071ba31ba21ba70baa5b763a76597a196a096b286a286b276a276b07672956194b09370935093a063706397536052a0516480613031ba65b984b964b9b4a975b853b8a9b798b7a6b796b786b7a5b795b763b7a1b791b7b497ba87b387 box30378_4_gram25_run0_eq (box30378_4_gram25_run32_eq)

def box30378_4_gram25 : Tree 12 := .close 59 0x7063605250a165716371a05170517531a1b071b031606130312071ba31ba21ba70baa5b763a76597a196a096b286a286b276a276b07672956194b09370935093a063706397536052a0516480613031ba65b984b964b9b4a975b853b8a9b798b7a6b796b786b7a5b795b763b7a1b791b7b497ba87b387
private theorem box30378_4_gram25_checked : box30378_4_gram25.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box30378_4_gram25_run (by decide +kernel)

def box30378_4_gram23 : Tree 12 := .split 40 0x718661303120928690865093975371532153405132609230312095b7215360823260809350939753608295b763b798a7908680939753608275b853b875a8b3a896b786b795b798a7b3a763a7a3879783 7 11 (23771105069806) box30378_4_gram24 box30378_4_gram25
private theorem box30378_4_gram23_checked : box30378_4_gram23.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box30378_4_gram23_run box30378_4_gram23_left_eq box30378_4_gram23_right_eq box30378_4_gram24_checked box30378_4_gram25_checked

private def box30378_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram22_right.bind (run row30378Orientation.signs 32 0x60a3608263b1a0b1a051a1b06130312031baa5b763b7a1b763a77186a086b076b093809370935093987397537153215360823260613031ba75b853b875a8b3a8a6b786b763a7ba87b387a3876387))).map Grid.toRows)
private def box30378_4_gram26_run0 : Option (Grid 12) := box30378_4_gram26_run0Rows.map Grid.ofRows
private theorem box30378_4_gram26_run0_eq : (box30378_4_gram22_right.bind (run row30378Orientation.signs 32 0x60a3608263b1a0b1a051a1b06130312031baa5b763b7a1b763a77186a086b076b093809370935093987397537153215360823260613031ba75b853b875a8b3a8a6b786b763a7ba87b387a3876387)) = box30378_4_gram26_run0 := by decide +kernel

private def box30378_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram26_run0.bind (run row30378Orientation.signs 7 0x60a3608263b1a0b1a051a1b06130))).map Grid.toRows)
private def box30378_4_gram26_run32 : Option (Grid 12) := box30378_4_gram26_run32Rows.map Grid.ofRows
private theorem box30378_4_gram26_run32_eq : (box30378_4_gram26_run0.bind (run row30378Orientation.signs 7 0x60a3608263b1a0b1a051a1b06130)) = box30378_4_gram26_run32 := by decide +kernel

private theorem box30378_4_gram26_run : box30378_4_gram22_right.bind (run row30378Orientation.signs 39 0x60a3608263b1a0b1a051a1b06130312031baa5b763b7a1b763a77186a086b076b093809370935093987397537153215360823260613031ba75b853b875a8b3a8a6b786b763a7ba87b387a3876387) = box30378_4_gram26_run32 :=
  run_from_eq row30378Orientation.signs 32 7 0x60a3608263b1a0b1a051a1b06130312031baa5b763b7a1b763a77186a086b076b093809370935093987397537153215360823260613031ba75b853b875a8b3a8a6b786b763a7ba87b387a3876387 box30378_4_gram26_run0_eq (box30378_4_gram26_run32_eq)

def box30378_4_gram26 : Tree 12 := .close 39 0x60a3608263b1a0b1a051a1b06130312031baa5b763b7a1b763a77186a086b076b093809370935093987397537153215360823260613031ba75b853b875a8b3a8a6b786b763a7ba87b387a3876387
private theorem box30378_4_gram26_checked : box30378_4_gram26.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box30378_4_gram26_run (by decide +kernel)

def box30378_4_gram22 : Tree 12 := .split 4 0x9086a6b796b7a5b7 7 8 (173286962714534) box30378_4_gram23 box30378_4_gram26
private theorem box30378_4_gram22_checked : box30378_4_gram22.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box30378_4_gram22_run box30378_4_gram22_left_eq box30378_4_gram22_right_eq box30378_4_gram23_checked box30378_4_gram26_checked

private def box30378_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram21_right.bind (run row30378Orientation.signs 32 0xa61061a960a990b880a6a09691a46153a0b1b0a1a1b06130b09791a6a196a0948093605240516130312070ba6597a0969086b076509397532153326070ba96b795b798a763a7a096a0869086b076b093706397536153608275b865b853b865a8a9b798b7a6b796b786b763b7b387))).map Grid.toRows)
private def box30378_4_gram27_run0 : Option (Grid 12) := box30378_4_gram27_run0Rows.map Grid.ofRows
private theorem box30378_4_gram27_run0_eq : (box30378_4_gram21_right.bind (run row30378Orientation.signs 32 0xa61061a960a990b880a6a09691a46153a0b1b0a1a1b06130b09791a6a196a0948093605240516130312070ba6597a0969086b076509397532153326070ba96b795b798a763a7a096a0869086b076b093706397536153608275b865b853b865a8a9b798b7a6b796b786b763b7b387)) = box30378_4_gram27_run0 := by decide +kernel

private def box30378_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram27_run0.bind (run row30378Orientation.signs 23 0xa61061a960a990b880a6a09691a46153a0b1b0a1a1b06130b09791a6a196a0948093605240516130312070ba6597))).map Grid.toRows)
private def box30378_4_gram27_run32 : Option (Grid 12) := box30378_4_gram27_run32Rows.map Grid.ofRows
private theorem box30378_4_gram27_run32_eq : (box30378_4_gram27_run0.bind (run row30378Orientation.signs 23 0xa61061a960a990b880a6a09691a46153a0b1b0a1a1b06130b09791a6a196a0948093605240516130312070ba6597)) = box30378_4_gram27_run32 := by decide +kernel

private theorem box30378_4_gram27_run : box30378_4_gram21_right.bind (run row30378Orientation.signs 55 0xa61061a960a990b880a6a09691a46153a0b1b0a1a1b06130b09791a6a196a0948093605240516130312070ba6597a0969086b076509397532153326070ba96b795b798a763a7a096a0869086b076b093706397536153608275b865b853b865a8a9b798b7a6b796b786b763b7b387) = box30378_4_gram27_run32 :=
  run_from_eq row30378Orientation.signs 32 23 0xa61061a960a990b880a6a09691a46153a0b1b0a1a1b06130b09791a6a196a0948093605240516130312070ba6597a0969086b076509397532153326070ba96b795b798a763a7a096a0869086b076b093706397536153608275b865b853b865a8a9b798b7a6b796b786b763b7b387 box30378_4_gram27_run0_eq (box30378_4_gram27_run32_eq)

def box30378_4_gram27 : Tree 12 := .close 55 0xa61061a960a990b880a6a09691a46153a0b1b0a1a1b06130b09791a6a196a0948093605240516130312070ba6597a0969086b076509397532153326070ba96b795b798a763a7a096a0869086b076b093706397536153608275b865b853b865a8a9b798b7a6b796b786b763b7b387
private theorem box30378_4_gram27_checked : box30378_4_gram27.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box30378_4_gram27_run (by decide +kernel)

def box30378_4_gram21 : Tree 12 := .split 9 0x75a8a5b775a8a597a08375b8b3a8a3879783 7 11 (29637270211703) box30378_4_gram22 box30378_4_gram27
private theorem box30378_4_gram21_checked : box30378_4_gram21.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box30378_4_gram21_run box30378_4_gram21_left_eq box30378_4_gram21_right_eq box30378_4_gram22_checked box30378_4_gram27_checked

private def box30378_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram20_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_4_gram28_run0 : Option (Grid 12) := box30378_4_gram28_run0Rows.map Grid.ofRows
private theorem box30378_4_gram28_run0_eq : (box30378_4_gram20_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_4_gram28_run0 := by decide +kernel

private theorem box30378_4_gram28_run : box30378_4_gram20_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_4_gram28_run0 :=
  box30378_4_gram28_run0_eq

def box30378_4_gram28 : Tree 12 := .close 1 0x8076
private theorem box30378_4_gram28_checked : box30378_4_gram28.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box30378_4_gram28_run (by decide +kernel)

def box30378_4_gram20 : Tree 12 := .split 1 0xa9b7 7 8 (184069662700748) box30378_4_gram21 box30378_4_gram28
private theorem box30378_4_gram20_checked : box30378_4_gram20.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box30378_4_gram20_run box30378_4_gram20_left_eq box30378_4_gram20_right_eq box30378_4_gram21_checked box30378_4_gram28_checked

private def box30378_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram19_right.bind (run row30378Orientation.signs 1 0xb087))).map Grid.toRows)
private def box30378_4_gram29_run0 : Option (Grid 12) := box30378_4_gram29_run0Rows.map Grid.ofRows
private theorem box30378_4_gram29_run0_eq : (box30378_4_gram19_right.bind (run row30378Orientation.signs 1 0xb087)) = box30378_4_gram29_run0 := by decide +kernel

private theorem box30378_4_gram29_run : box30378_4_gram19_right.bind (run row30378Orientation.signs 1 0xb087) = box30378_4_gram29_run0 :=
  box30378_4_gram29_run0_eq

def box30378_4_gram29 : Tree 12 := .close 1 0xb087
private theorem box30378_4_gram29_checked : box30378_4_gram29.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box30378_4_gram29_run (by decide +kernel)

def box30378_4_gram19 : Tree 12 := .split 1 0x98b7 7 11 (41369600495497) box30378_4_gram20 box30378_4_gram29
private theorem box30378_4_gram19_checked : box30378_4_gram19.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box30378_4_gram19_run box30378_4_gram19_left_eq box30378_4_gram19_right_eq box30378_4_gram20_checked box30378_4_gram29_checked

def box30378_4_gram9 : Tree 12 := .split 2 0x908696b7 7 8 (162504262728320) box30378_4_gram10 box30378_4_gram19
private theorem box30378_4_gram9_checked : box30378_4_gram9.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box30378_4_gram9_run box30378_4_gram9_left_eq box30378_4_gram9_right_eq box30378_4_gram10_checked box30378_4_gram19_checked

private def box30378_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram8_right.bind (run row30378Orientation.signs 32 0xba10a0b990b8a9b798a7b097a1b690a670a6a096a086b076619480939783b0837083a073a05187ba96ba64baa5b8a3b850b8a6b796b798a7ba97a697a597b497b39775b69086b076509397839073706297ba87ba74ba91ba75b9b7a965a9b4a9a5b8a9b798b7a6b796b7ba9772b6))).map Grid.toRows)
private def box30378_4_gram30_run0 : Option (Grid 12) := box30378_4_gram30_run0Rows.map Grid.ofRows
private theorem box30378_4_gram30_run0_eq : (box30378_4_gram8_right.bind (run row30378Orientation.signs 32 0xba10a0b990b8a9b798a7b097a1b690a670a6a096a086b076619480939783b0837083a073a05187ba96ba64baa5b8a3b850b8a6b796b798a7ba97a697a597b497b39775b69086b076509397839073706297ba87ba74ba91ba75b9b7a965a9b4a9a5b8a9b798b7a6b796b7ba9772b6)) = box30378_4_gram30_run0 := by decide +kernel

private def box30378_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_4_gram30_run0.bind (run row30378Orientation.signs 23 0xba10a0b990b8a9b798a7b097a1b690a670a6a096a086b076619480939783b0837083a073a05187ba96ba64baa5b8))).map Grid.toRows)
private def box30378_4_gram30_run32 : Option (Grid 12) := box30378_4_gram30_run32Rows.map Grid.ofRows
private theorem box30378_4_gram30_run32_eq : (box30378_4_gram30_run0.bind (run row30378Orientation.signs 23 0xba10a0b990b8a9b798a7b097a1b690a670a6a096a086b076619480939783b0837083a073a05187ba96ba64baa5b8)) = box30378_4_gram30_run32 := by decide +kernel

private theorem box30378_4_gram30_run : box30378_4_gram8_right.bind (run row30378Orientation.signs 55 0xba10a0b990b8a9b798a7b097a1b690a670a6a096a086b076619480939783b0837083a073a05187ba96ba64baa5b8a3b850b8a6b796b798a7ba97a697a597b497b39775b69086b076509397839073706297ba87ba74ba91ba75b9b7a965a9b4a9a5b8a9b798b7a6b796b7ba9772b6) = box30378_4_gram30_run32 :=
  run_from_eq row30378Orientation.signs 32 23 0xba10a0b990b8a9b798a7b097a1b690a670a6a096a086b076619480939783b0837083a073a05187ba96ba64baa5b8a3b850b8a6b796b798a7ba97a697a597b497b39775b69086b076509397839073706297ba87ba74ba91ba75b9b7a965a9b4a9a5b8a9b798b7a6b796b7ba9772b6 box30378_4_gram30_run0_eq (box30378_4_gram30_run32_eq)

def box30378_4_gram30 : Tree 12 := .close 55 0xba10a0b990b8a9b798a7b097a1b690a670a6a096a086b076619480939783b0837083a073a05187ba96ba64baa5b8a3b850b8a6b796b798a7ba97a697a597b497b39775b69086b076509397839073706297ba87ba74ba91ba75b9b7a965a9b4a9a5b8a9b798b7a6b796b7ba9772b6
private theorem box30378_4_gram30_checked : box30378_4_gram30.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box30378_4_gram30_run (by decide +kernel)

def box30378_4_gram8 : Tree 12 := .split 0 0x0 7 11 (64834261063085) box30378_4_gram9 box30378_4_gram30
private theorem box30378_4_gram8_checked : box30378_4_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_4_gram8_run box30378_4_gram8_left_eq box30378_4_gram8_right_eq box30378_4_gram9_checked box30378_4_gram30_checked

def box30378_4_gram0 : Tree 12 := .split 10 0xb7a9a9b73260613075b9b7a9a9b7b796b2866082 7 8 (119373462783463) box30378_4_gram1 box30378_4_gram8
private theorem box30378_4_gram0_checked : box30378_4_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_4_start = true :=
  Tree.checkToFrom_split_eq box30378_4_gram0_run box30378_4_gram0_left_eq box30378_4_gram0_right_eq box30378_4_gram1_checked box30378_4_gram8_checked

def box30378_4 : CoherenceTree 12 := .box box30378_4_gram0

theorem box30378_4_checked : box30378_4.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30378_4_gram0)
    box30378_4_start_eq box30378_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
