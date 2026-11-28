module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.Bounds

/-! # Gram checks for row 30312 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30312_12_gram4_run : box30312_12_gram3_left.bind (run row30312Orientation.signs 0 0x0) = box30312_12_gram3_left :=
  run_from_zero row30312Orientation.signs 0 box30312_12_gram3_left

private def box30312_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram3_left 0 0 5 11 (-70224855844274) false).map Grid.toRows)
private def box30312_12_gram4_left : Option (Grid 12) := box30312_12_gram4_leftRows.map Grid.ofRows
private theorem box30312_12_gram4_left_eq : splitChild? row30312Orientation.signs box30312_12_gram3_left 0 0 5 11 (-70224855844274) false = box30312_12_gram4_left := by decide +kernel

private def box30312_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram3_left 0 0 5 11 (-70224855844274) true).map Grid.toRows)
private def box30312_12_gram4_right : Option (Grid 12) := box30312_12_gram4_rightRows.map Grid.ofRows
private theorem box30312_12_gram4_right_eq : splitChild? row30312Orientation.signs box30312_12_gram3_left 0 0 5 11 (-70224855844274) true = box30312_12_gram4_right := by decide +kernel

private def box30312_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram4_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_12_gram5_run0 : Option (Grid 12) := box30312_12_gram5_run0Rows.map Grid.ofRows
private theorem box30312_12_gram5_run0_eq : (box30312_12_gram4_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_12_gram5_run0 := by decide +kernel

private theorem box30312_12_gram5_run : box30312_12_gram4_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_12_gram5_run0 :=
  box30312_12_gram5_run0_eq

private def box30312_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram5_run0 0 0 5 6 (61973465010858) false).map Grid.toRows)
private def box30312_12_gram5_left : Option (Grid 12) := box30312_12_gram5_leftRows.map Grid.ofRows
private theorem box30312_12_gram5_left_eq : splitChild? row30312Orientation.signs box30312_12_gram5_run0 0 0 5 6 (61973465010858) false = box30312_12_gram5_left := by decide +kernel

private def box30312_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram5_run0 0 0 5 6 (61973465010858) true).map Grid.toRows)
private def box30312_12_gram5_right : Option (Grid 12) := box30312_12_gram5_rightRows.map Grid.ofRows
private theorem box30312_12_gram5_right_eq : splitChild? row30312Orientation.signs box30312_12_gram5_run0 0 0 5 6 (61973465010858) true = box30312_12_gram5_right := by decide +kernel

private def box30312_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram5_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_12_gram6_run0 : Option (Grid 12) := box30312_12_gram6_run0Rows.map Grid.ofRows
private theorem box30312_12_gram6_run0_eq : (box30312_12_gram5_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_12_gram6_run0 := by decide +kernel

private theorem box30312_12_gram6_run : box30312_12_gram5_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_12_gram6_run0 :=
  box30312_12_gram6_run0_eq

def box30312_12_gram6 : Tree 12 := .close 1 0xa652
private theorem box30312_12_gram6_checked : box30312_12_gram6.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram6_run (by decide +kernel)

private def box30312_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram5_right.bind (run row30312Orientation.signs 32 0x43a8a475a384a39293724372743242713210a4b974b954b9b4a943a8a498b4a631769864a39293726372a491549196716471ba61321074b9b4a6317672a5b195a975a17591752175a765a1657165216586946372657164719761b561321096ba74b9a49893b731b7b4a672a5a9759175a765a2657165216598a4b372a4916491967165716471ba61976196ba64a9b2a9b1a9a4987495a9759175a765a265b165716598a4549196716571ba619751765191756175b16571656571))).map Grid.toRows)
private def box30312_12_gram7_run0 : Option (Grid 12) := box30312_12_gram7_run0Rows.map Grid.ofRows
private theorem box30312_12_gram7_run0_eq : (box30312_12_gram5_right.bind (run row30312Orientation.signs 32 0x43a8a475a384a39293724372743242713210a4b974b954b9b4a943a8a498b4a631769864a39293726372a491549196716471ba61321074b9b4a6317672a5b195a975a17591752175a765a1657165216586946372657164719761b561321096ba74b9a49893b731b7b4a672a5a9759175a765a2657165216598a4b372a4916491967165716471ba61976196ba64a9b2a9b1a9a4987495a9759175a765a265b165716598a4549196716571ba619751765191756175b16571656571)) = box30312_12_gram7_run0 := by decide +kernel

private def box30312_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram7_run0.bind (run row30312Orientation.signs 32 0x43a8a475a384a39293724372743242713210a4b974b954b9b4a943a8a498b4a631769864a39293726372a491549196716471ba61321074b9b4a6317672a5b195a975a17591752175a765a1657165216586946372657164719761b561321096ba74b9a49893b731b7b4a672a5a9759175a765a2657165216598a4))).map Grid.toRows)
private def box30312_12_gram7_run32 : Option (Grid 12) := box30312_12_gram7_run32Rows.map Grid.ofRows
private theorem box30312_12_gram7_run32_eq : (box30312_12_gram7_run0.bind (run row30312Orientation.signs 32 0x43a8a475a384a39293724372743242713210a4b974b954b9b4a943a8a498b4a631769864a39293726372a491549196716471ba61321074b9b4a6317672a5b195a975a17591752175a765a1657165216586946372657164719761b561321096ba74b9a49893b731b7b4a672a5a9759175a765a2657165216598a4)) = box30312_12_gram7_run32 := by decide +kernel

private def box30312_12_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram7_run32.bind (run row30312Orientation.signs 29 0x43a8a475a384a39293724372743242713210a4b974b954b9b4a943a8a498b4a631769864a39293726372a491549196716471ba61321074b9b4a6))).map Grid.toRows)
private def box30312_12_gram7_run64 : Option (Grid 12) := box30312_12_gram7_run64Rows.map Grid.ofRows
private theorem box30312_12_gram7_run64_eq : (box30312_12_gram7_run32.bind (run row30312Orientation.signs 29 0x43a8a475a384a39293724372743242713210a4b974b954b9b4a943a8a498b4a631769864a39293726372a491549196716471ba61321074b9b4a6)) = box30312_12_gram7_run64 := by decide +kernel

private theorem box30312_12_gram7_run : box30312_12_gram5_right.bind (run row30312Orientation.signs 93 0x43a8a475a384a39293724372743242713210a4b974b954b9b4a943a8a498b4a631769864a39293726372a491549196716471ba61321074b9b4a6317672a5b195a975a17591752175a765a1657165216586946372657164719761b561321096ba74b9a49893b731b7b4a672a5a9759175a765a2657165216598a4b372a4916491967165716471ba61976196ba64a9b2a9b1a9a4987495a9759175a765a265b165716598a4549196716571ba619751765191756175b16571656571) = box30312_12_gram7_run64 :=
  run_from_eq row30312Orientation.signs 32 61 0x43a8a475a384a39293724372743242713210a4b974b954b9b4a943a8a498b4a631769864a39293726372a491549196716471ba61321074b9b4a6317672a5b195a975a17591752175a765a1657165216586946372657164719761b561321096ba74b9a49893b731b7b4a672a5a9759175a765a2657165216598a4b372a4916491967165716471ba61976196ba64a9b2a9b1a9a4987495a9759175a765a265b165716598a4549196716571ba619751765191756175b16571656571 box30312_12_gram7_run0_eq (run_from_eq row30312Orientation.signs 32 29 0x43a8a475a384a39293724372743242713210a4b974b954b9b4a943a8a498b4a631769864a39293726372a491549196716471ba61321074b9b4a6317672a5b195a975a17591752175a765a1657165216586946372657164719761b561321096ba74b9a49893b731b7b4a672a5a9759175a765a2657165216598a4 box30312_12_gram7_run32_eq (box30312_12_gram7_run64_eq))

def box30312_12_gram7 : Tree 12 := .close 93 0x43a8a475a384a39293724372743242713210a4b974b954b9b4a943a8a498b4a631769864a39293726372a491549196716471ba61321074b9b4a6317672a5b195a975a17591752175a765a1657165216586946372657164719761b561321096ba74b9a49893b731b7b4a672a5a9759175a765a2657165216598a4b372a4916491967165716471ba61976196ba64a9b2a9b1a9a4987495a9759175a765a265b165716598a4549196716571ba619751765191756175b16571656571
private theorem box30312_12_gram7_checked : box30312_12_gram7.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box30312_12_gram7_run (by decide +kernel)

def box30312_12_gram5 : Tree 12 := .split 1 0xb195 5 6 (61973465010858) box30312_12_gram6 box30312_12_gram7
private theorem box30312_12_gram5_checked : box30312_12_gram5.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box30312_12_gram5_run box30312_12_gram5_left_eq box30312_12_gram5_right_eq box30312_12_gram6_checked box30312_12_gram7_checked

private def box30312_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram4_right.bind (run row30312Orientation.signs 3 0x97b5b59797b5))).map Grid.toRows)
private def box30312_12_gram8_run0 : Option (Grid 12) := box30312_12_gram8_run0Rows.map Grid.ofRows
private theorem box30312_12_gram8_run0_eq : (box30312_12_gram4_right.bind (run row30312Orientation.signs 3 0x97b5b59797b5)) = box30312_12_gram8_run0 := by decide +kernel

private theorem box30312_12_gram8_run : box30312_12_gram4_right.bind (run row30312Orientation.signs 3 0x97b5b59797b5) = box30312_12_gram8_run0 :=
  box30312_12_gram8_run0_eq

def box30312_12_gram8 : Tree 12 := .close 3 0x97b5b59797b5
private theorem box30312_12_gram8_checked : box30312_12_gram8.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box30312_12_gram8_run (by decide +kernel)

def box30312_12_gram4 : Tree 12 := .split 0 0x0 5 11 (-70224855844274) box30312_12_gram5 box30312_12_gram8
theorem box30312_12_gram4_checked : box30312_12_gram4.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box30312_12_gram4_run box30312_12_gram4_left_eq box30312_12_gram4_right_eq box30312_12_gram5_checked box30312_12_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
