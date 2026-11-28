module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_8_gram84_run : box30328_8_gram83_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram83_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram83_left

private def box30328_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram83_left 0 0 5 7 (-160537160604604) false).map Grid.toRows)
private def box30328_8_gram84_left : Option (Grid 12) := box30328_8_gram84_leftRows.map Grid.ofRows
private theorem box30328_8_gram84_left_eq : splitChild? row30328Orientation.signs box30328_8_gram83_left 0 0 5 7 (-160537160604604) false = box30328_8_gram84_left := by decide +kernel

private def box30328_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram83_left 0 0 5 7 (-160537160604604) true).map Grid.toRows)
private def box30328_8_gram84_right : Option (Grid 12) := box30328_8_gram84_rightRows.map Grid.ofRows
private theorem box30328_8_gram84_right_eq : splitChild? row30328Orientation.signs box30328_8_gram83_left 0 0 5 7 (-160537160604604) true = box30328_8_gram84_right := by decide +kernel

private def box30328_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram84_left.bind (run row30328Orientation.signs 32 0x7196917671a597a29172617276b071b072a0a270b170217075ba21ba927671a597a2b0a270b1b271b071a051a1b071b075a072a0ba70a27092a672b571a5b0a570a2a672a0726072b052b271a051a1b072a0ba70a670712072b571a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a051ba70a120a072b052a05172a072b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_8_gram85_run0 : Option (Grid 12) := box30328_8_gram85_run0Rows.map Grid.ofRows
private theorem box30328_8_gram85_run0_eq : (box30328_8_gram84_left.bind (run row30328Orientation.signs 32 0x7196917671a597a29172617276b071b072a0a270b170217075ba21ba927671a597a2b0a270b1b271b071a051a1b071b075a072a0ba70a27092a672b571a5b0a570a2a672a0726072b052b271a051a1b072a0ba70a670712072b571a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a051ba70a120a072b052a05172a072b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75)) = box30328_8_gram85_run0 := by decide +kernel

private def box30328_8_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram85_run0.bind (run row30328Orientation.signs 32 0x7196917671a597a29172617276b071b072a0a270b170217075ba21ba927671a597a2b0a270b1b271b071a051a1b071b075a072a0ba70a27092a672b571a5b0a570a2a672a0726072b052b271a051a1b072a0ba70a670712072b571a5a0726072))).map Grid.toRows)
private def box30328_8_gram85_run32 : Option (Grid 12) := box30328_8_gram85_run32Rows.map Grid.ofRows
private theorem box30328_8_gram85_run32_eq : (box30328_8_gram85_run0.bind (run row30328Orientation.signs 32 0x7196917671a597a29172617276b071b072a0a270b170217075ba21ba927671a597a2b0a270b1b271b071a051a1b071b075a072a0ba70a27092a672b571a5b0a570a2a672a0726072b052b271a051a1b072a0ba70a670712072b571a5a0726072)) = box30328_8_gram85_run32 := by decide +kernel

private def box30328_8_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram85_run32.bind (run row30328Orientation.signs 16 0x7196917671a597a29172617276b071b072a0a270b170217075ba21ba927671a5))).map Grid.toRows)
private def box30328_8_gram85_run64 : Option (Grid 12) := box30328_8_gram85_run64Rows.map Grid.ofRows
private theorem box30328_8_gram85_run64_eq : (box30328_8_gram85_run32.bind (run row30328Orientation.signs 16 0x7196917671a597a29172617276b071b072a0a270b170217075ba21ba927671a5)) = box30328_8_gram85_run64 := by decide +kernel

private theorem box30328_8_gram85_run : box30328_8_gram84_left.bind (run row30328Orientation.signs 80 0x7196917671a597a29172617276b071b072a0a270b170217075ba21ba927671a597a2b0a270b1b271b071a051a1b071b075a072a0ba70a27092a672b571a5b0a570a2a672a0726072b052b271a051a1b072a0ba70a670712072b571a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a051ba70a120a072b052a05172a072b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75) = box30328_8_gram85_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x7196917671a597a29172617276b071b072a0a270b170217075ba21ba927671a597a2b0a270b1b271b071a051a1b071b075a072a0ba70a27092a672b571a5b0a570a2a672a0726072b052b271a051a1b072a0ba70a670712072b571a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a051ba70a120a072b052a05172a072b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75 box30328_8_gram85_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x7196917671a597a29172617276b071b072a0a270b170217075ba21ba927671a597a2b0a270b1b271b071a051a1b071b075a072a0ba70a27092a672b571a5b0a570a2a672a0726072b052b271a051a1b072a0ba70a670712072b571a5a0726072 box30328_8_gram85_run32_eq (box30328_8_gram85_run64_eq))

def box30328_8_gram85 : Tree 12 := .close 80 0x7196917671a597a29172617276b071b072a0a270b170217075ba21ba927671a597a2b0a270b1b271b071a051a1b071b075a072a0ba70a27092a672b571a5b0a570a2a672a0726072b052b271a051a1b072a0ba70a670712072b571a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a051ba70a120a072b052a05172a072b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75
private theorem box30328_8_gram85_checked : box30328_8_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram84_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram85_run (by decide +kernel)

private def box30328_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram84_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_8_gram86_run0 : Option (Grid 12) := box30328_8_gram86_run0Rows.map Grid.ofRows
private theorem box30328_8_gram86_run0_eq : (box30328_8_gram84_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_8_gram86_run0 := by decide +kernel

private theorem box30328_8_gram86_run : box30328_8_gram84_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_8_gram86_run0 :=
  box30328_8_gram86_run0_eq

private def box30328_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram86_run0 0 0 0 5 (135120817922785) false).map Grid.toRows)
private def box30328_8_gram86_left : Option (Grid 12) := box30328_8_gram86_leftRows.map Grid.ofRows
private theorem box30328_8_gram86_left_eq : splitChild? row30328Orientation.signs box30328_8_gram86_run0 0 0 0 5 (135120817922785) false = box30328_8_gram86_left := by decide +kernel

private def box30328_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram86_run0 0 0 0 5 (135120817922785) true).map Grid.toRows)
private def box30328_8_gram86_right : Option (Grid 12) := box30328_8_gram86_rightRows.map Grid.ofRows
private theorem box30328_8_gram86_right_eq : splitChild? row30328Orientation.signs box30328_8_gram86_run0 0 0 0 5 (135120817922785) true = box30328_8_gram86_right := by decide +kernel

private def box30328_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram86_left.bind (run row30328Orientation.signs 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_8_gram87_run0 : Option (Grid 12) := box30328_8_gram87_run0Rows.map Grid.ofRows
private theorem box30328_8_gram87_run0_eq : (box30328_8_gram86_left.bind (run row30328Orientation.signs 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150)) = box30328_8_gram87_run0 := by decide +kernel

private theorem box30328_8_gram87_run : box30328_8_gram86_left.bind (run row30328Orientation.signs 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150) = box30328_8_gram87_run0 :=
  box30328_8_gram87_run0_eq

def box30328_8_gram87 : Tree 12 := .close 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150
private theorem box30328_8_gram87_checked : box30328_8_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram86_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram87_run (by decide +kernel)

private def box30328_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram86_right.bind (run row30328Orientation.signs 9 0x72a0a051712072b571a5a1526052b2512150))).map Grid.toRows)
private def box30328_8_gram88_run0 : Option (Grid 12) := box30328_8_gram88_run0Rows.map Grid.ofRows
private theorem box30328_8_gram88_run0_eq : (box30328_8_gram86_right.bind (run row30328Orientation.signs 9 0x72a0a051712072b571a5a1526052b2512150)) = box30328_8_gram88_run0 := by decide +kernel

private theorem box30328_8_gram88_run : box30328_8_gram86_right.bind (run row30328Orientation.signs 9 0x72a0a051712072b571a5a1526052b2512150) = box30328_8_gram88_run0 :=
  box30328_8_gram88_run0_eq

private def box30328_8_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram88_run0 0 0 0 7 (41348115526885) false).map Grid.toRows)
private def box30328_8_gram88_left : Option (Grid 12) := box30328_8_gram88_leftRows.map Grid.ofRows
private theorem box30328_8_gram88_left_eq : splitChild? row30328Orientation.signs box30328_8_gram88_run0 0 0 0 7 (41348115526885) false = box30328_8_gram88_left := by decide +kernel

private def box30328_8_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram88_run0 0 0 0 7 (41348115526885) true).map Grid.toRows)
private def box30328_8_gram88_right : Option (Grid 12) := box30328_8_gram88_rightRows.map Grid.ofRows
private theorem box30328_8_gram88_right_eq : splitChild? row30328Orientation.signs box30328_8_gram88_run0 0 0 0 7 (41348115526885) true = box30328_8_gram88_right := by decide +kernel

private def box30328_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram88_left.bind (run row30328Orientation.signs 9 0x107671a5a172765261526052657071207210))).map Grid.toRows)
private def box30328_8_gram89_run0 : Option (Grid 12) := box30328_8_gram89_run0Rows.map Grid.ofRows
private theorem box30328_8_gram89_run0_eq : (box30328_8_gram88_left.bind (run row30328Orientation.signs 9 0x107671a5a172765261526052657071207210)) = box30328_8_gram89_run0 := by decide +kernel

private theorem box30328_8_gram89_run : box30328_8_gram88_left.bind (run row30328Orientation.signs 9 0x107671a5a172765261526052657071207210) = box30328_8_gram89_run0 :=
  box30328_8_gram89_run0_eq

def box30328_8_gram89 : Tree 12 := .close 9 0x107671a5a172765261526052657071207210
private theorem box30328_8_gram89_checked : box30328_8_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram88_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram89_run (by decide +kernel)

private theorem box30328_8_gram90_run : box30328_8_gram88_right.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram88_right :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram88_right

private def box30328_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram88_right 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram90_left : Option (Grid 12) := box30328_8_gram90_leftRows.map Grid.ofRows
private theorem box30328_8_gram90_left_eq : splitChild? row30328Orientation.signs box30328_8_gram88_right 0 0 5 7 (-138080568547050) false = box30328_8_gram90_left := by decide +kernel

private def box30328_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram88_right 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram90_right : Option (Grid 12) := box30328_8_gram90_rightRows.map Grid.ofRows
private theorem box30328_8_gram90_right_eq : splitChild? row30328Orientation.signs box30328_8_gram88_right 0 0 5 7 (-138080568547050) true = box30328_8_gram90_right := by decide +kernel

private def box30328_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram90_left.bind (run row30328Orientation.signs 13 0xa072a271a0512170725071507120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_8_gram91_run0 : Option (Grid 12) := box30328_8_gram91_run0Rows.map Grid.ofRows
private theorem box30328_8_gram91_run0_eq : (box30328_8_gram90_left.bind (run row30328Orientation.signs 13 0xa072a271a0512170725071507120721072b5a1b5b2a571a5ba75)) = box30328_8_gram91_run0 := by decide +kernel

private theorem box30328_8_gram91_run : box30328_8_gram90_left.bind (run row30328Orientation.signs 13 0xa072a271a0512170725071507120721072b5a1b5b2a571a5ba75) = box30328_8_gram91_run0 :=
  box30328_8_gram91_run0_eq

def box30328_8_gram91 : Tree 12 := .close 13 0xa072a271a0512170725071507120721072b5a1b5b2a571a5ba75
private theorem box30328_8_gram91_checked : box30328_8_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram90_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram91_run (by decide +kernel)

private def box30328_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram90_right.bind (run row30328Orientation.signs 7 0xa210a1b7a076a6b5ba7560526570))).map Grid.toRows)
private def box30328_8_gram92_run0 : Option (Grid 12) := box30328_8_gram92_run0Rows.map Grid.ofRows
private theorem box30328_8_gram92_run0_eq : (box30328_8_gram90_right.bind (run row30328Orientation.signs 7 0xa210a1b7a076a6b5ba7560526570)) = box30328_8_gram92_run0 := by decide +kernel

private theorem box30328_8_gram92_run : box30328_8_gram90_right.bind (run row30328Orientation.signs 7 0xa210a1b7a076a6b5ba7560526570) = box30328_8_gram92_run0 :=
  box30328_8_gram92_run0_eq

def box30328_8_gram92 : Tree 12 := .close 7 0xa210a1b7a076a6b5ba7560526570
private theorem box30328_8_gram92_checked : box30328_8_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram90_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram92_run (by decide +kernel)

def box30328_8_gram90 : Tree 12 := .split 0 0x0 5 7 (-138080568547050) box30328_8_gram91 box30328_8_gram92
private theorem box30328_8_gram90_checked : box30328_8_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram88_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram90_run box30328_8_gram90_left_eq box30328_8_gram90_right_eq box30328_8_gram91_checked box30328_8_gram92_checked

def box30328_8_gram88 : Tree 12 := .split 9 0x72a0a051712072b571a5a1526052b2512150 0 7 (41348115526885) box30328_8_gram89 box30328_8_gram90
private theorem box30328_8_gram88_checked : box30328_8_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram86_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram88_run box30328_8_gram88_left_eq box30328_8_gram88_right_eq box30328_8_gram89_checked box30328_8_gram90_checked

def box30328_8_gram86 : Tree 12 := .split 1 0xba75 0 5 (135120817922785) box30328_8_gram87 box30328_8_gram88
private theorem box30328_8_gram86_checked : box30328_8_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram84_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram86_run box30328_8_gram86_left_eq box30328_8_gram86_right_eq box30328_8_gram87_checked box30328_8_gram88_checked

def box30328_8_gram84 : Tree 12 := .split 0 0x0 5 7 (-160537160604604) box30328_8_gram85 box30328_8_gram86
theorem box30328_8_gram84_checked : box30328_8_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram83_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram84_run box30328_8_gram84_left_eq box30328_8_gram84_right_eq box30328_8_gram85_checked box30328_8_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
