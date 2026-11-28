module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram613_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_28_gram614_run0 : Option (Grid 12) := box30328_28_gram614_run0Rows.map Grid.ofRows
private theorem box30328_28_gram614_run0_eq : (box30328_28_gram613_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_28_gram614_run0 := by decide +kernel

private theorem box30328_28_gram614_run : box30328_28_gram613_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_28_gram614_run0 :=
  box30328_28_gram614_run0_eq

private def box30328_28_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram614_run0 0 0 0 7 (73869947641292) false).map Grid.toRows)
private def box30328_28_gram614_left : Option (Grid 12) := box30328_28_gram614_leftRows.map Grid.ofRows
private theorem box30328_28_gram614_left_eq : splitChild? row30328Orientation.signs box30328_28_gram614_run0 0 0 0 7 (73869947641292) false = box30328_28_gram614_left := by decide +kernel

private def box30328_28_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram614_run0 0 0 0 7 (73869947641292) true).map Grid.toRows)
private def box30328_28_gram614_right : Option (Grid 12) := box30328_28_gram614_rightRows.map Grid.ofRows
private theorem box30328_28_gram614_right_eq : splitChild? row30328Orientation.signs box30328_28_gram614_run0 0 0 0 7 (73869947641292) true = box30328_28_gram614_right := by decide +kernel

private def box30328_28_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram614_left.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_28_gram615_run0 : Option (Grid 12) := box30328_28_gram615_run0Rows.map Grid.ofRows
private theorem box30328_28_gram615_run0_eq : (box30328_28_gram614_left.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_28_gram615_run0 := by decide +kernel

private theorem box30328_28_gram615_run : box30328_28_gram614_left.bind (run row30328Orientation.signs 2 0x60756570) = box30328_28_gram615_run0 :=
  box30328_28_gram615_run0_eq

def box30328_28_gram615 : Tree 12 := .close 2 0x60756570
private theorem box30328_28_gram615_checked : box30328_28_gram615.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram614_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram615_run (by decide +kernel)

private def box30328_28_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram614_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_28_gram616_run0 : Option (Grid 12) := box30328_28_gram616_run0Rows.map Grid.ofRows
private theorem box30328_28_gram616_run0_eq : (box30328_28_gram614_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_28_gram616_run0 := by decide +kernel

private theorem box30328_28_gram616_run : box30328_28_gram614_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_28_gram616_run0 :=
  box30328_28_gram616_run0_eq

private def box30328_28_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram616_run0 0 0 5 7 (-91432236094843) false).map Grid.toRows)
private def box30328_28_gram616_left : Option (Grid 12) := box30328_28_gram616_leftRows.map Grid.ofRows
private theorem box30328_28_gram616_left_eq : splitChild? row30328Orientation.signs box30328_28_gram616_run0 0 0 5 7 (-91432236094843) false = box30328_28_gram616_left := by decide +kernel

private def box30328_28_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram616_run0 0 0 5 7 (-91432236094843) true).map Grid.toRows)
private def box30328_28_gram616_right : Option (Grid 12) := box30328_28_gram616_rightRows.map Grid.ofRows
private theorem box30328_28_gram616_right_eq : splitChild? row30328Orientation.signs box30328_28_gram616_run0 0 0 5 7 (-91432236094843) true = box30328_28_gram616_right := by decide +kernel

private def box30328_28_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram616_left.bind (run row30328Orientation.signs 8 0xa07272b5b2a672a68765a6b765b7ba75))).map Grid.toRows)
private def box30328_28_gram617_run0 : Option (Grid 12) := box30328_28_gram617_run0Rows.map Grid.ofRows
private theorem box30328_28_gram617_run0_eq : (box30328_28_gram616_left.bind (run row30328Orientation.signs 8 0xa07272b5b2a672a68765a6b765b7ba75)) = box30328_28_gram617_run0 := by decide +kernel

private theorem box30328_28_gram617_run : box30328_28_gram616_left.bind (run row30328Orientation.signs 8 0xa07272b5b2a672a68765a6b765b7ba75) = box30328_28_gram617_run0 :=
  box30328_28_gram617_run0_eq

private def box30328_28_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram617_run0 0 0 0 5 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram617_left : Option (Grid 12) := box30328_28_gram617_leftRows.map Grid.ofRows
private theorem box30328_28_gram617_left_eq : splitChild? row30328Orientation.signs box30328_28_gram617_run0 0 0 0 5 (141507325715165) false = box30328_28_gram617_left := by decide +kernel

private def box30328_28_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram617_run0 0 0 0 5 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram617_right : Option (Grid 12) := box30328_28_gram617_rightRows.map Grid.ofRows
private theorem box30328_28_gram617_right_eq : splitChild? row30328Orientation.signs box30328_28_gram617_run0 0 0 0 5 (141507325715165) true = box30328_28_gram617_right := by decide +kernel

private def box30328_28_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram617_left.bind (run row30328Orientation.signs 21 0x65a06570a0b7b0a56075657260727251a6b071b072a0a0b7b0a771a5b0a5a051a1207120a0b7b0522150))).map Grid.toRows)
private def box30328_28_gram618_run0 : Option (Grid 12) := box30328_28_gram618_run0Rows.map Grid.ofRows
private theorem box30328_28_gram618_run0_eq : (box30328_28_gram617_left.bind (run row30328Orientation.signs 21 0x65a06570a0b7b0a56075657260727251a6b071b072a0a0b7b0a771a5b0a5a051a1207120a0b7b0522150)) = box30328_28_gram618_run0 := by decide +kernel

private theorem box30328_28_gram618_run : box30328_28_gram617_left.bind (run row30328Orientation.signs 21 0x65a06570a0b7b0a56075657260727251a6b071b072a0a0b7b0a771a5b0a5a051a1207120a0b7b0522150) = box30328_28_gram618_run0 :=
  box30328_28_gram618_run0_eq

def box30328_28_gram618 : Tree 12 := .close 21 0x65a06570a0b7b0a56075657260727251a6b071b072a0a0b7b0a771a5b0a5a051a1207120a0b7b0522150
private theorem box30328_28_gram618_checked : box30328_28_gram618.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram617_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram618_run (by decide +kernel)

private def box30328_28_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram617_right.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_28_gram619_run0 : Option (Grid 12) := box30328_28_gram619_run0Rows.map Grid.ofRows
private theorem box30328_28_gram619_run0_eq : (box30328_28_gram617_right.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_28_gram619_run0 := by decide +kernel

private theorem box30328_28_gram619_run : box30328_28_gram617_right.bind (run row30328Orientation.signs 2 0x60522150) = box30328_28_gram619_run0 :=
  box30328_28_gram619_run0_eq

private def box30328_28_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram619_run0 0 0 0 7 (96415740332583) false).map Grid.toRows)
private def box30328_28_gram619_left : Option (Grid 12) := box30328_28_gram619_leftRows.map Grid.ofRows
private theorem box30328_28_gram619_left_eq : splitChild? row30328Orientation.signs box30328_28_gram619_run0 0 0 0 7 (96415740332583) false = box30328_28_gram619_left := by decide +kernel

private def box30328_28_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram619_run0 0 0 0 7 (96415740332583) true).map Grid.toRows)
private def box30328_28_gram619_right : Option (Grid 12) := box30328_28_gram619_rightRows.map Grid.ofRows
private theorem box30328_28_gram619_right_eq : splitChild? row30328Orientation.signs box30328_28_gram619_run0 0 0 0 7 (96415740332583) true = box30328_28_gram619_right := by decide +kernel

private def box30328_28_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram619_left.bind (run row30328Orientation.signs 10 0x5170715075207120721071a57265a16561526570))).map Grid.toRows)
private def box30328_28_gram620_run0 : Option (Grid 12) := box30328_28_gram620_run0Rows.map Grid.ofRows
private theorem box30328_28_gram620_run0_eq : (box30328_28_gram619_left.bind (run row30328Orientation.signs 10 0x5170715075207120721071a57265a16561526570)) = box30328_28_gram620_run0 := by decide +kernel

private theorem box30328_28_gram620_run : box30328_28_gram619_left.bind (run row30328Orientation.signs 10 0x5170715075207120721071a57265a16561526570) = box30328_28_gram620_run0 :=
  box30328_28_gram620_run0_eq

def box30328_28_gram620 : Tree 12 := .close 10 0x5170715075207120721071a57265a16561526570
private theorem box30328_28_gram620_checked : box30328_28_gram620.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram619_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram620_run (by decide +kernel)

private def box30328_28_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram619_right.bind (run row30328Orientation.signs 6 0xb2a6a6b0a0b7b052a0738073))).map Grid.toRows)
private def box30328_28_gram621_run0 : Option (Grid 12) := box30328_28_gram621_run0Rows.map Grid.ofRows
private theorem box30328_28_gram621_run0_eq : (box30328_28_gram619_right.bind (run row30328Orientation.signs 6 0xb2a6a6b0a0b7b052a0738073)) = box30328_28_gram621_run0 := by decide +kernel

private theorem box30328_28_gram621_run : box30328_28_gram619_right.bind (run row30328Orientation.signs 6 0xb2a6a6b0a0b7b052a0738073) = box30328_28_gram621_run0 :=
  box30328_28_gram621_run0_eq

private def box30328_28_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram621_run0 0 0 5 7 (-110072460114927) false).map Grid.toRows)
private def box30328_28_gram621_left : Option (Grid 12) := box30328_28_gram621_leftRows.map Grid.ofRows
private theorem box30328_28_gram621_left_eq : splitChild? row30328Orientation.signs box30328_28_gram621_run0 0 0 5 7 (-110072460114927) false = box30328_28_gram621_left := by decide +kernel

private def box30328_28_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram621_run0 0 0 5 7 (-110072460114927) true).map Grid.toRows)
private def box30328_28_gram621_right : Option (Grid 12) := box30328_28_gram621_rightRows.map Grid.ofRows
private theorem box30328_28_gram621_right_eq : splitChild? row30328Orientation.signs box30328_28_gram621_run0 0 0 5 7 (-110072460114927) true = box30328_28_gram621_right := by decide +kernel

private def box30328_28_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram621_left.bind (run row30328Orientation.signs 32 0x60757083607380526052653232a063b853a76587b38782b68675827587656572a37272a032a0a37087305320a0b780736372b0528052a05182a0a120a8b765b7a0b7b3a782b6b2a6a2b572b5ba7586758765b0523270))).map Grid.toRows)
private def box30328_28_gram622_run0 : Option (Grid 12) := box30328_28_gram622_run0Rows.map Grid.ofRows
private theorem box30328_28_gram622_run0_eq : (box30328_28_gram621_left.bind (run row30328Orientation.signs 32 0x60757083607380526052653232a063b853a76587b38782b68675827587656572a37272a032a0a37087305320a0b780736372b0528052a05182a0a120a8b765b7a0b7b3a782b6b2a6a2b572b5ba7586758765b0523270)) = box30328_28_gram622_run0 := by decide +kernel

private def box30328_28_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram622_run0.bind (run row30328Orientation.signs 11 0x60757083607380526052653232a063b853a76587b387))).map Grid.toRows)
private def box30328_28_gram622_run32 : Option (Grid 12) := box30328_28_gram622_run32Rows.map Grid.ofRows
private theorem box30328_28_gram622_run32_eq : (box30328_28_gram622_run0.bind (run row30328Orientation.signs 11 0x60757083607380526052653232a063b853a76587b387)) = box30328_28_gram622_run32 := by decide +kernel

private theorem box30328_28_gram622_run : box30328_28_gram621_left.bind (run row30328Orientation.signs 43 0x60757083607380526052653232a063b853a76587b38782b68675827587656572a37272a032a0a37087305320a0b780736372b0528052a05182a0a120a8b765b7a0b7b3a782b6b2a6a2b572b5ba7586758765b0523270) = box30328_28_gram622_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x60757083607380526052653232a063b853a76587b38782b68675827587656572a37272a032a0a37087305320a0b780736372b0528052a05182a0a120a8b765b7a0b7b3a782b6b2a6a2b572b5ba7586758765b0523270 box30328_28_gram622_run0_eq (box30328_28_gram622_run32_eq)

def box30328_28_gram622 : Tree 12 := .close 43 0x60757083607380526052653232a063b853a76587b38782b68675827587656572a37272a032a0a37087305320a0b780736372b0528052a05182a0a120a8b765b7a0b7b3a782b6b2a6a2b572b5ba7586758765b0523270
private theorem box30328_28_gram622_checked : box30328_28_gram622.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram621_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram622_run (by decide +kernel)

private def box30328_28_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram621_right.bind (run row30328Orientation.signs 7 0xb6526570765065b765a7b2a6ba75))).map Grid.toRows)
private def box30328_28_gram623_run0 : Option (Grid 12) := box30328_28_gram623_run0Rows.map Grid.ofRows
private theorem box30328_28_gram623_run0_eq : (box30328_28_gram621_right.bind (run row30328Orientation.signs 7 0xb6526570765065b765a7b2a6ba75)) = box30328_28_gram623_run0 := by decide +kernel

private theorem box30328_28_gram623_run : box30328_28_gram621_right.bind (run row30328Orientation.signs 7 0xb6526570765065b765a7b2a6ba75) = box30328_28_gram623_run0 :=
  box30328_28_gram623_run0_eq

def box30328_28_gram623 : Tree 12 := .close 7 0xb6526570765065b765a7b2a6ba75
private theorem box30328_28_gram623_checked : box30328_28_gram623.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram621_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram623_run (by decide +kernel)

def box30328_28_gram621 : Tree 12 := .split 6 0xb2a6a6b0a0b7b052a0738073 5 7 (-110072460114927) box30328_28_gram622 box30328_28_gram623
private theorem box30328_28_gram621_checked : box30328_28_gram621.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram619_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram621_run box30328_28_gram621_left_eq box30328_28_gram621_right_eq box30328_28_gram622_checked box30328_28_gram623_checked

def box30328_28_gram619 : Tree 12 := .split 2 0x60522150 0 7 (96415740332583) box30328_28_gram620 box30328_28_gram621
private theorem box30328_28_gram619_checked : box30328_28_gram619.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram617_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram619_run box30328_28_gram619_left_eq box30328_28_gram619_right_eq box30328_28_gram620_checked box30328_28_gram621_checked

def box30328_28_gram617 : Tree 12 := .split 8 0xa07272b5b2a672a68765a6b765b7ba75 0 5 (141507325715165) box30328_28_gram618 box30328_28_gram619
private theorem box30328_28_gram617_checked : box30328_28_gram617.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram616_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram617_run box30328_28_gram617_left_eq box30328_28_gram617_right_eq box30328_28_gram618_checked box30328_28_gram619_checked

private def box30328_28_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram616_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_28_gram624_run0 : Option (Grid 12) := box30328_28_gram624_run0Rows.map Grid.ofRows
private theorem box30328_28_gram624_run0_eq : (box30328_28_gram616_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_28_gram624_run0 := by decide +kernel

private theorem box30328_28_gram624_run : box30328_28_gram616_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_28_gram624_run0 :=
  box30328_28_gram624_run0_eq

def box30328_28_gram624 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_28_gram624_checked : box30328_28_gram624.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram616_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram624_run (by decide +kernel)

def box30328_28_gram616 : Tree 12 := .split 1 0xa073 5 7 (-91432236094843) box30328_28_gram617 box30328_28_gram624
private theorem box30328_28_gram616_checked : box30328_28_gram616.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram614_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram616_run box30328_28_gram616_left_eq box30328_28_gram616_right_eq box30328_28_gram617_checked box30328_28_gram624_checked

def box30328_28_gram614 : Tree 12 := .split 1 0x6052 0 7 (73869947641292) box30328_28_gram615 box30328_28_gram616
theorem box30328_28_gram614_checked : box30328_28_gram614.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram613_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram614_run box30328_28_gram614_left_eq box30328_28_gram614_right_eq box30328_28_gram615_checked box30328_28_gram616_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
