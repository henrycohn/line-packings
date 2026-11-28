module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram507_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_30_gram508_run0 : Option (Grid 12) := box30328_30_gram508_run0Rows.map Grid.ofRows
private theorem box30328_30_gram508_run0_eq : (box30328_30_gram507_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_30_gram508_run0 := by decide +kernel

private theorem box30328_30_gram508_run : box30328_30_gram507_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_30_gram508_run0 :=
  box30328_30_gram508_run0_eq

private def box30328_30_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram508_run0 0 0 0 5 (175832058244277) false).map Grid.toRows)
private def box30328_30_gram508_left : Option (Grid 12) := box30328_30_gram508_leftRows.map Grid.ofRows
private theorem box30328_30_gram508_left_eq : splitChild? row30328Orientation.signs box30328_30_gram508_run0 0 0 0 5 (175832058244277) false = box30328_30_gram508_left := by decide +kernel

private def box30328_30_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram508_run0 0 0 0 5 (175832058244277) true).map Grid.toRows)
private def box30328_30_gram508_right : Option (Grid 12) := box30328_30_gram508_rightRows.map Grid.ofRows
private theorem box30328_30_gram508_right_eq : splitChild? row30328Orientation.signs box30328_30_gram508_run0 0 0 0 5 (175832058244277) true = box30328_30_gram508_right := by decide +kernel

private def box30328_30_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram508_left.bind (run row30328Orientation.signs 16 0xb052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_30_gram509_run0 : Option (Grid 12) := box30328_30_gram509_run0Rows.map Grid.ofRows
private theorem box30328_30_gram509_run0_eq : (box30328_30_gram508_left.bind (run row30328Orientation.signs 16 0xb052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_30_gram509_run0 := by decide +kernel

private theorem box30328_30_gram509_run : box30328_30_gram508_left.bind (run row30328Orientation.signs 16 0xb052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_30_gram509_run0 :=
  box30328_30_gram509_run0_eq

private def box30328_30_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram509_run0 0 0 0 7 (63558453405296) false).map Grid.toRows)
private def box30328_30_gram509_left : Option (Grid 12) := box30328_30_gram509_leftRows.map Grid.ofRows
private theorem box30328_30_gram509_left_eq : splitChild? row30328Orientation.signs box30328_30_gram509_run0 0 0 0 7 (63558453405296) false = box30328_30_gram509_left := by decide +kernel

private def box30328_30_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram509_run0 0 0 0 7 (63558453405296) true).map Grid.toRows)
private def box30328_30_gram509_right : Option (Grid 12) := box30328_30_gram509_rightRows.map Grid.ofRows
private theorem box30328_30_gram509_right_eq : splitChild? row30328Orientation.signs box30328_30_gram509_run0 0 0 0 7 (63558453405296) true = box30328_30_gram509_right := by decide +kernel

private def box30328_30_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram509_left.bind (run row30328Orientation.signs 3 0x6370607272a0))).map Grid.toRows)
private def box30328_30_gram510_run0 : Option (Grid 12) := box30328_30_gram510_run0Rows.map Grid.ofRows
private theorem box30328_30_gram510_run0_eq : (box30328_30_gram509_left.bind (run row30328Orientation.signs 3 0x6370607272a0)) = box30328_30_gram510_run0 := by decide +kernel

private theorem box30328_30_gram510_run : box30328_30_gram509_left.bind (run row30328Orientation.signs 3 0x6370607272a0) = box30328_30_gram510_run0 :=
  box30328_30_gram510_run0_eq

private def box30328_30_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram510_run0 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram510_left : Option (Grid 12) := box30328_30_gram510_leftRows.map Grid.ofRows
private theorem box30328_30_gram510_left_eq : splitChild? row30328Orientation.signs box30328_30_gram510_run0 0 0 5 7 (-199598293162056) false = box30328_30_gram510_left := by decide +kernel

private def box30328_30_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram510_run0 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram510_right : Option (Grid 12) := box30328_30_gram510_rightRows.map Grid.ofRows
private theorem box30328_30_gram510_right_eq : splitChild? row30328Orientation.signs box30328_30_gram510_run0 0 0 5 7 (-199598293162056) true = box30328_30_gram510_right := by decide +kernel

private def box30328_30_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram510_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram511_run0 : Option (Grid 12) := box30328_30_gram511_run0Rows.map Grid.ofRows
private theorem box30328_30_gram511_run0_eq : (box30328_30_gram510_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram511_run0 := by decide +kernel

private theorem box30328_30_gram511_run : box30328_30_gram510_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram511_run0 :=
  box30328_30_gram511_run0_eq

def box30328_30_gram511 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram511_checked : box30328_30_gram511.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram510_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram511_run (by decide +kernel)

private def box30328_30_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram510_right.bind (run row30328Orientation.signs 32 0x619491849872917261728732643197a072a031708130321064a961a963b843b882b680b692a68653825390a2a67291726172a0726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b31063b831b7b3a782b697a692a6b0a5865365b2b1a2a6726372a0726072b052a051a6b0a1b071b0b2a072a0b370a370a270327072b5a0b571a5b0a5ba7587535370))).map Grid.toRows)
private def box30328_30_gram512_run0 : Option (Grid 12) := box30328_30_gram512_run0Rows.map Grid.ofRows
private theorem box30328_30_gram512_run0_eq : (box30328_30_gram510_right.bind (run row30328Orientation.signs 32 0x619491849872917261728732643197a072a031708130321064a961a963b843b882b680b692a68653825390a2a67291726172a0726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b31063b831b7b3a782b697a692a6b0a5865365b2b1a2a6726372a0726072b052a051a6b0a1b071b0b2a072a0b370a370a270327072b5a0b571a5b0a5ba7587535370)) = box30328_30_gram512_run0 := by decide +kernel

private def box30328_30_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram512_run0.bind (run row30328Orientation.signs 32 0x619491849872917261728732643197a072a031708130321064a961a963b843b882b680b692a68653825390a2a67291726172a0726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b310))).map Grid.toRows)
private def box30328_30_gram512_run32 : Option (Grid 12) := box30328_30_gram512_run32Rows.map Grid.ofRows
private theorem box30328_30_gram512_run32_eq : (box30328_30_gram512_run0.bind (run row30328Orientation.signs 32 0x619491849872917261728732643197a072a031708130321064a961a963b843b882b680b692a68653825390a2a67291726172a0726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b310)) = box30328_30_gram512_run32 := by decide +kernel

private def box30328_30_gram512_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram512_run32.bind (run row30328Orientation.signs 11 0x619491849872917261728732643197a072a031708130))).map Grid.toRows)
private def box30328_30_gram512_run64 : Option (Grid 12) := box30328_30_gram512_run64Rows.map Grid.ofRows
private theorem box30328_30_gram512_run64_eq : (box30328_30_gram512_run32.bind (run row30328Orientation.signs 11 0x619491849872917261728732643197a072a031708130)) = box30328_30_gram512_run64 := by decide +kernel

private theorem box30328_30_gram512_run : box30328_30_gram510_right.bind (run row30328Orientation.signs 75 0x619491849872917261728732643197a072a031708130321064a961a963b843b882b680b692a68653825390a2a67291726172a0726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b31063b831b7b3a782b697a692a6b0a5865365b2b1a2a6726372a0726072b052a051a6b0a1b071b0b2a072a0b370a370a270327072b5a0b571a5b0a5ba7587535370) = box30328_30_gram512_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x619491849872917261728732643197a072a031708130321064a961a963b843b882b680b692a68653825390a2a67291726172a0726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b31063b831b7b3a782b697a692a6b0a5865365b2b1a2a6726372a0726072b052a051a6b0a1b071b0b2a072a0b370a370a270327072b5a0b571a5b0a5ba7587535370 box30328_30_gram512_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x619491849872917261728732643197a072a031708130321064a961a963b843b882b680b692a68653825390a2a67291726172a0726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b310 box30328_30_gram512_run32_eq (box30328_30_gram512_run64_eq))

def box30328_30_gram512 : Tree 12 := .close 75 0x619491849872917261728732643197a072a031708130321064a961a963b843b882b680b692a68653825390a2a67291726172a0726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b31063b831b7b3a782b697a692a6b0a5865365b2b1a2a6726372a0726072b052a051a6b0a1b071b0b2a072a0b370a370a270327072b5a0b571a5b0a5ba7587535370
private theorem box30328_30_gram512_checked : box30328_30_gram512.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram510_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram512_run (by decide +kernel)

def box30328_30_gram510 : Tree 12 := .split 3 0x6370607272a0 5 7 (-199598293162056) box30328_30_gram511 box30328_30_gram512
private theorem box30328_30_gram510_checked : box30328_30_gram510.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram509_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram510_run box30328_30_gram510_left_eq box30328_30_gram510_right_eq box30328_30_gram511_checked box30328_30_gram512_checked

private def box30328_30_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram509_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram513_run0 : Option (Grid 12) := box30328_30_gram513_run0Rows.map Grid.ofRows
private theorem box30328_30_gram513_run0_eq : (box30328_30_gram509_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram513_run0 := by decide +kernel

private theorem box30328_30_gram513_run : box30328_30_gram509_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram513_run0 :=
  box30328_30_gram513_run0_eq

def box30328_30_gram513 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram513_checked : box30328_30_gram513.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram509_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram513_run (by decide +kernel)

def box30328_30_gram509 : Tree 12 := .split 16 0xb052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (63558453405296) box30328_30_gram510 box30328_30_gram513
private theorem box30328_30_gram509_checked : box30328_30_gram509.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram508_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram509_run box30328_30_gram509_left_eq box30328_30_gram509_right_eq box30328_30_gram510_checked box30328_30_gram513_checked

private def box30328_30_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram508_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram514_run0 : Option (Grid 12) := box30328_30_gram514_run0Rows.map Grid.ofRows
private theorem box30328_30_gram514_run0_eq : (box30328_30_gram508_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram514_run0 := by decide +kernel

private theorem box30328_30_gram514_run : box30328_30_gram508_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram514_run0 :=
  box30328_30_gram514_run0_eq

def box30328_30_gram514 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram514_checked : box30328_30_gram514.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram508_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram514_run (by decide +kernel)

def box30328_30_gram508 : Tree 12 := .split 2 0xb2a5ba75 0 5 (175832058244277) box30328_30_gram509 box30328_30_gram514
theorem box30328_30_gram508_checked : box30328_30_gram508.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram507_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram508_run box30328_30_gram508_left_eq box30328_30_gram508_right_eq box30328_30_gram509_checked box30328_30_gram514_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
