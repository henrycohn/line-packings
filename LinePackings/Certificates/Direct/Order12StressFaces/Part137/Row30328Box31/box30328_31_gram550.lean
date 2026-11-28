module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram549_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_31_gram550_run0 : Option (Grid 12) := box30328_31_gram550_run0Rows.map Grid.ofRows
private theorem box30328_31_gram550_run0_eq : (box30328_31_gram549_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_31_gram550_run0 := by decide +kernel

private theorem box30328_31_gram550_run : box30328_31_gram549_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_31_gram550_run0 :=
  box30328_31_gram550_run0_eq

private def box30328_31_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram550_run0 0 0 0 5 (176085216364166) false).map Grid.toRows)
private def box30328_31_gram550_left : Option (Grid 12) := box30328_31_gram550_leftRows.map Grid.ofRows
private theorem box30328_31_gram550_left_eq : splitChild? row30328Orientation.signs box30328_31_gram550_run0 0 0 0 5 (176085216364166) false = box30328_31_gram550_left := by decide +kernel

private def box30328_31_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram550_run0 0 0 0 5 (176085216364166) true).map Grid.toRows)
private def box30328_31_gram550_right : Option (Grid 12) := box30328_31_gram550_rightRows.map Grid.ofRows
private theorem box30328_31_gram550_right_eq : splitChild? row30328Orientation.signs box30328_31_gram550_run0 0 0 0 5 (176085216364166) true = box30328_31_gram550_right := by decide +kernel

private def box30328_31_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram550_left.bind (run row30328Orientation.signs 16 0xb052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_31_gram551_run0 : Option (Grid 12) := box30328_31_gram551_run0Rows.map Grid.ofRows
private theorem box30328_31_gram551_run0_eq : (box30328_31_gram550_left.bind (run row30328Orientation.signs 16 0xb052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_31_gram551_run0 := by decide +kernel

private theorem box30328_31_gram551_run : box30328_31_gram550_left.bind (run row30328Orientation.signs 16 0xb052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_31_gram551_run0 :=
  box30328_31_gram551_run0_eq

private def box30328_31_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram551_run0 0 0 0 7 (64039745413261) false).map Grid.toRows)
private def box30328_31_gram551_left : Option (Grid 12) := box30328_31_gram551_leftRows.map Grid.ofRows
private theorem box30328_31_gram551_left_eq : splitChild? row30328Orientation.signs box30328_31_gram551_run0 0 0 0 7 (64039745413261) false = box30328_31_gram551_left := by decide +kernel

private def box30328_31_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram551_run0 0 0 0 7 (64039745413261) true).map Grid.toRows)
private def box30328_31_gram551_right : Option (Grid 12) := box30328_31_gram551_rightRows.map Grid.ofRows
private theorem box30328_31_gram551_right_eq : splitChild? row30328Orientation.signs box30328_31_gram551_run0 0 0 0 7 (64039745413261) true = box30328_31_gram551_right := by decide +kernel

private def box30328_31_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram551_left.bind (run row30328Orientation.signs 3 0x6370607272a0))).map Grid.toRows)
private def box30328_31_gram552_run0 : Option (Grid 12) := box30328_31_gram552_run0Rows.map Grid.ofRows
private theorem box30328_31_gram552_run0_eq : (box30328_31_gram551_left.bind (run row30328Orientation.signs 3 0x6370607272a0)) = box30328_31_gram552_run0 := by decide +kernel

private theorem box30328_31_gram552_run : box30328_31_gram551_left.bind (run row30328Orientation.signs 3 0x6370607272a0) = box30328_31_gram552_run0 :=
  box30328_31_gram552_run0_eq

private def box30328_31_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram552_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram552_left : Option (Grid 12) := box30328_31_gram552_leftRows.map Grid.ofRows
private theorem box30328_31_gram552_left_eq : splitChild? row30328Orientation.signs box30328_31_gram552_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram552_left := by decide +kernel

private def box30328_31_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram552_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram552_right : Option (Grid 12) := box30328_31_gram552_rightRows.map Grid.ofRows
private theorem box30328_31_gram552_right_eq : splitChild? row30328Orientation.signs box30328_31_gram552_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram552_right := by decide +kernel

private def box30328_31_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram552_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram553_run0 : Option (Grid 12) := box30328_31_gram553_run0Rows.map Grid.ofRows
private theorem box30328_31_gram553_run0_eq : (box30328_31_gram552_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram553_run0 := by decide +kernel

private theorem box30328_31_gram553_run : box30328_31_gram552_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram553_run0 :=
  box30328_31_gram553_run0_eq

def box30328_31_gram553 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram553_checked : box30328_31_gram553.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram552_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram553_run (by decide +kernel)

private def box30328_31_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram552_right.bind (run row30328Orientation.signs 32 0x617474a27482a4618730741064a961a982b642b6a4967496b486807387538653825397a2a67265729172617280526532a2b1a451405164314231a6b076b0a1b072a0637031705310321064a961a963b843b853b782b692a686538253b1a2a672917261726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b310421063b831b7b3a782b697a692a6a0b5b0a5865365b2b1a2a67263726072b052a2b1a051a6b076b0a1b071b0b2a072a0b370a370a2703270b17072b5a0b571a5b0a5ba755370))).map Grid.toRows)
private def box30328_31_gram554_run0 : Option (Grid 12) := box30328_31_gram554_run0Rows.map Grid.ofRows
private theorem box30328_31_gram554_run0_eq : (box30328_31_gram552_right.bind (run row30328Orientation.signs 32 0x617474a27482a4618730741064a961a982b642b6a4967496b486807387538653825397a2a67265729172617280526532a2b1a451405164314231a6b076b0a1b072a0637031705310321064a961a963b843b853b782b692a686538253b1a2a672917261726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b310421063b831b7b3a782b697a692a6a0b5b0a5865365b2b1a2a67263726072b052a2b1a051a6b076b0a1b071b0b2a072a0b370a370a2703270b17072b5a0b571a5b0a5ba755370)) = box30328_31_gram554_run0 := by decide +kernel

private def box30328_31_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram554_run0.bind (run row30328Orientation.signs 32 0x617474a27482a4618730741064a961a982b642b6a4967496b486807387538653825397a2a67265729172617280526532a2b1a451405164314231a6b076b0a1b072a0637031705310321064a961a963b843b853b782b692a686538253b1a2a672917261726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b310421063b831b7))).map Grid.toRows)
private def box30328_31_gram554_run32 : Option (Grid 12) := box30328_31_gram554_run32Rows.map Grid.ofRows
private theorem box30328_31_gram554_run32_eq : (box30328_31_gram554_run0.bind (run row30328Orientation.signs 32 0x617474a27482a4618730741064a961a982b642b6a4967496b486807387538653825397a2a67265729172617280526532a2b1a451405164314231a6b076b0a1b072a0637031705310321064a961a963b843b853b782b692a686538253b1a2a672917261726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b310421063b831b7)) = box30328_31_gram554_run32 := by decide +kernel

private def box30328_31_gram554_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram554_run32.bind (run row30328Orientation.signs 32 0x617474a27482a4618730741064a961a982b642b6a4967496b486807387538653825397a2a67265729172617280526532a2b1a451405164314231a6b076b0a1b072a0637031705310321064a9))).map Grid.toRows)
private def box30328_31_gram554_run64 : Option (Grid 12) := box30328_31_gram554_run64Rows.map Grid.ofRows
private theorem box30328_31_gram554_run64_eq : (box30328_31_gram554_run32.bind (run row30328Orientation.signs 32 0x617474a27482a4618730741064a961a982b642b6a4967496b486807387538653825397a2a67265729172617280526532a2b1a451405164314231a6b076b0a1b072a0637031705310321064a9)) = box30328_31_gram554_run64 := by decide +kernel

private def box30328_31_gram554_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram554_run64.bind (run row30328Orientation.signs 6 0x617474a27482a46187307410))).map Grid.toRows)
private def box30328_31_gram554_run96 : Option (Grid 12) := box30328_31_gram554_run96Rows.map Grid.ofRows
private theorem box30328_31_gram554_run96_eq : (box30328_31_gram554_run64.bind (run row30328Orientation.signs 6 0x617474a27482a46187307410)) = box30328_31_gram554_run96 := by decide +kernel

private theorem box30328_31_gram554_run : box30328_31_gram552_right.bind (run row30328Orientation.signs 102 0x617474a27482a4618730741064a961a982b642b6a4967496b486807387538653825397a2a67265729172617280526532a2b1a451405164314231a6b076b0a1b072a0637031705310321064a961a963b843b853b782b692a686538253b1a2a672917261726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b310421063b831b7b3a782b697a692a6a0b5b0a5865365b2b1a2a67263726072b052a2b1a051a6b076b0a1b071b0b2a072a0b370a370a2703270b17072b5a0b571a5b0a5ba755370) = box30328_31_gram554_run96 :=
  run_from_eq row30328Orientation.signs 32 70 0x617474a27482a4618730741064a961a982b642b6a4967496b486807387538653825397a2a67265729172617280526532a2b1a451405164314231a6b076b0a1b072a0637031705310321064a961a963b843b853b782b692a686538253b1a2a672917261726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b310421063b831b7b3a782b697a692a6a0b5b0a5865365b2b1a2a67263726072b052a2b1a051a6b076b0a1b071b0b2a072a0b370a370a2703270b17072b5a0b571a5b0a5ba755370 box30328_31_gram554_run0_eq (run_from_eq row30328Orientation.signs 32 38 0x617474a27482a4618730741064a961a982b642b6a4967496b486807387538653825397a2a67265729172617280526532a2b1a451405164314231a6b076b0a1b072a0637031705310321064a961a963b843b853b782b692a686538253b1a2a672917261726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b310421063b831b7 box30328_31_gram554_run32_eq (run_from_eq row30328Orientation.signs 32 6 0x617474a27482a4618730741064a961a982b642b6a4967496b486807387538653825397a2a67265729172617280526532a2b1a451405164314231a6b076b0a1b072a0637031705310321064a9 box30328_31_gram554_run64_eq (box30328_31_gram554_run96_eq)))

def box30328_31_gram554 : Tree 12 := .close 102 0x617474a27482a4618730741064a961a982b642b6a4967496b486807387538653825397a2a67265729172617280526532a2b1a451405164314231a6b076b0a1b072a0637031705310321064a961a963b843b853b782b692a686538253b1a2a672917261726072b052a2b1a451a051a6b076b065b0a1b071b0b2a072a0b370637032703170b310421063b831b7b3a782b697a692a6a0b5b0a5865365b2b1a2a67263726072b052a2b1a051a6b076b0a1b071b0b2a072a0b370a370a2703270b17072b5a0b571a5b0a5ba755370
private theorem box30328_31_gram554_checked : box30328_31_gram554.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram552_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram554_run (by decide +kernel)

def box30328_31_gram552 : Tree 12 := .split 3 0x6370607272a0 5 7 (-199853574764677) box30328_31_gram553 box30328_31_gram554
private theorem box30328_31_gram552_checked : box30328_31_gram552.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram551_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram552_run box30328_31_gram552_left_eq box30328_31_gram552_right_eq box30328_31_gram553_checked box30328_31_gram554_checked

private def box30328_31_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram551_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram555_run0 : Option (Grid 12) := box30328_31_gram555_run0Rows.map Grid.ofRows
private theorem box30328_31_gram555_run0_eq : (box30328_31_gram551_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram555_run0 := by decide +kernel

private theorem box30328_31_gram555_run : box30328_31_gram551_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram555_run0 :=
  box30328_31_gram555_run0_eq

def box30328_31_gram555 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram555_checked : box30328_31_gram555.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram551_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram555_run (by decide +kernel)

def box30328_31_gram551 : Tree 12 := .split 16 0xb052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (64039745413261) box30328_31_gram552 box30328_31_gram555
private theorem box30328_31_gram551_checked : box30328_31_gram551.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram550_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram551_run box30328_31_gram551_left_eq box30328_31_gram551_right_eq box30328_31_gram552_checked box30328_31_gram555_checked

private def box30328_31_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram550_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram556_run0 : Option (Grid 12) := box30328_31_gram556_run0Rows.map Grid.ofRows
private theorem box30328_31_gram556_run0_eq : (box30328_31_gram550_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram556_run0 := by decide +kernel

private theorem box30328_31_gram556_run : box30328_31_gram550_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram556_run0 :=
  box30328_31_gram556_run0_eq

def box30328_31_gram556 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram556_checked : box30328_31_gram556.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram550_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram556_run (by decide +kernel)

def box30328_31_gram550 : Tree 12 := .split 2 0xb2a5ba75 0 5 (176085216364166) box30328_31_gram551 box30328_31_gram556
theorem box30328_31_gram550_checked : box30328_31_gram550.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram549_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram550_run box30328_31_gram550_left_eq box30328_31_gram550_right_eq box30328_31_gram551_checked box30328_31_gram556_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
