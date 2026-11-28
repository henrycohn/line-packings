module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box07.Bounds

/-! # Gram checks for row 27689 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_7_gram68_run : box27689_7_gram4_right.bind (run row27689Orientation.signs 0 0x0) = box27689_7_gram4_right :=
  run_from_zero row27689Orientation.signs 0 box27689_7_gram4_right

private def box27689_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram4_right 0 0 1 7 (-67545793703079) false).map Grid.toRows)
private def box27689_7_gram68_left : Option (Grid 12) := box27689_7_gram68_leftRows.map Grid.ofRows
private theorem box27689_7_gram68_left_eq : splitChild? row27689Orientation.signs box27689_7_gram4_right 0 0 1 7 (-67545793703079) false = box27689_7_gram68_left := by decide +kernel

private def box27689_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram4_right 0 0 1 7 (-67545793703079) true).map Grid.toRows)
private def box27689_7_gram68_right : Option (Grid 12) := box27689_7_gram68_rightRows.map Grid.ofRows
private theorem box27689_7_gram68_right_eq : splitChild? row27689Orientation.signs box27689_7_gram4_right 0 0 1 7 (-67545793703079) true = box27689_7_gram68_right := by decide +kernel

private def box27689_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram68_left.bind (run row27689Orientation.signs 11 0x207575a3732153212130321052a32173738132717531))).map Grid.toRows)
private def box27689_7_gram69_run0 : Option (Grid 12) := box27689_7_gram69_run0Rows.map Grid.ofRows
private theorem box27689_7_gram69_run0_eq : (box27689_7_gram68_left.bind (run row27689Orientation.signs 11 0x207575a3732153212130321052a32173738132717531)) = box27689_7_gram69_run0 := by decide +kernel

private theorem box27689_7_gram69_run : box27689_7_gram68_left.bind (run row27689Orientation.signs 11 0x207575a3732153212130321052a32173738132717531) = box27689_7_gram69_run0 :=
  box27689_7_gram69_run0_eq

def box27689_7_gram69 : Tree 12 := .close 11 0x207575a3732153212130321052a32173738132717531
private theorem box27689_7_gram69_checked : box27689_7_gram69.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram69_run (by decide +kernel)

private theorem box27689_7_gram70_run : box27689_7_gram68_right.bind (run row27689Orientation.signs 0 0x0) = box27689_7_gram68_right :=
  run_from_zero row27689Orientation.signs 0 box27689_7_gram68_right

private def box27689_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram68_right 0 0 3 7 (161441581636485) false).map Grid.toRows)
private def box27689_7_gram70_left : Option (Grid 12) := box27689_7_gram70_leftRows.map Grid.ofRows
private theorem box27689_7_gram70_left_eq : splitChild? row27689Orientation.signs box27689_7_gram68_right 0 0 3 7 (161441581636485) false = box27689_7_gram70_left := by decide +kernel

private def box27689_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram68_right 0 0 3 7 (161441581636485) true).map Grid.toRows)
private def box27689_7_gram70_right : Option (Grid 12) := box27689_7_gram70_rightRows.map Grid.ofRows
private theorem box27689_7_gram70_right_eq : splitChild? row27689Orientation.signs box27689_7_gram68_right 0 0 3 7 (161441581636485) true = box27689_7_gram70_right := by decide +kernel

private def box27689_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram70_left.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_7_gram71_run0 : Option (Grid 12) := box27689_7_gram71_run0Rows.map Grid.ofRows
private theorem box27689_7_gram71_run0_eq : (box27689_7_gram70_left.bind (run row27689Orientation.signs 1 0xa387)) = box27689_7_gram71_run0 := by decide +kernel

private theorem box27689_7_gram71_run : box27689_7_gram70_left.bind (run row27689Orientation.signs 1 0xa387) = box27689_7_gram71_run0 :=
  box27689_7_gram71_run0_eq

private def box27689_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram71_run0 0 0 1 7 (-44346197587930) false).map Grid.toRows)
private def box27689_7_gram71_left : Option (Grid 12) := box27689_7_gram71_leftRows.map Grid.ofRows
private theorem box27689_7_gram71_left_eq : splitChild? row27689Orientation.signs box27689_7_gram71_run0 0 0 1 7 (-44346197587930) false = box27689_7_gram71_left := by decide +kernel

private def box27689_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram71_run0 0 0 1 7 (-44346197587930) true).map Grid.toRows)
private def box27689_7_gram71_right : Option (Grid 12) := box27689_7_gram71_rightRows.map Grid.ofRows
private theorem box27689_7_gram71_right_eq : splitChild? row27689Orientation.signs box27689_7_gram71_run0 0 0 1 7 (-44346197587930) true = box27689_7_gram71_right := by decide +kernel

private def box27689_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram71_left.bind (run row27689Orientation.signs 10 0x758385a775a37521213052a33210213032717531))).map Grid.toRows)
private def box27689_7_gram72_run0 : Option (Grid 12) := box27689_7_gram72_run0Rows.map Grid.ofRows
private theorem box27689_7_gram72_run0_eq : (box27689_7_gram71_left.bind (run row27689Orientation.signs 10 0x758385a775a37521213052a33210213032717531)) = box27689_7_gram72_run0 := by decide +kernel

private theorem box27689_7_gram72_run : box27689_7_gram71_left.bind (run row27689Orientation.signs 10 0x758385a775a37521213052a33210213032717531) = box27689_7_gram72_run0 :=
  box27689_7_gram72_run0_eq

def box27689_7_gram72 : Tree 12 := .close 10 0x758385a775a37521213052a33210213032717531
private theorem box27689_7_gram72_checked : box27689_7_gram72.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram71_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram72_run (by decide +kernel)

private def box27689_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram71_right.bind (run row27689Orientation.signs 7 0x827375a375a1a187a97443719731))).map Grid.toRows)
private def box27689_7_gram73_run0 : Option (Grid 12) := box27689_7_gram73_run0Rows.map Grid.ofRows
private theorem box27689_7_gram73_run0_eq : (box27689_7_gram71_right.bind (run row27689Orientation.signs 7 0x827375a375a1a187a97443719731)) = box27689_7_gram73_run0 := by decide +kernel

private theorem box27689_7_gram73_run : box27689_7_gram71_right.bind (run row27689Orientation.signs 7 0x827375a375a1a187a97443719731) = box27689_7_gram73_run0 :=
  box27689_7_gram73_run0_eq

private def box27689_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram73_run0 0 0 3 7 (138790687257739) false).map Grid.toRows)
private def box27689_7_gram73_left : Option (Grid 12) := box27689_7_gram73_leftRows.map Grid.ofRows
private theorem box27689_7_gram73_left_eq : splitChild? row27689Orientation.signs box27689_7_gram73_run0 0 0 3 7 (138790687257739) false = box27689_7_gram73_left := by decide +kernel

private def box27689_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram73_run0 0 0 3 7 (138790687257739) true).map Grid.toRows)
private def box27689_7_gram73_right : Option (Grid 12) := box27689_7_gram73_rightRows.map Grid.ofRows
private theorem box27689_7_gram73_right_eq : splitChild? row27689Orientation.signs box27689_7_gram73_run0 0 0 3 7 (138790687257739) true = box27689_7_gram73_right := by decide +kernel

private def box27689_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram73_left.bind (run row27689Orientation.signs 32 0xb187b1766175b765b59381939853b781b3717621b321218095b7b576b1766175827176212180617576b2615252b6b27182712180b597b197b17597a395a382712180a9409840b59797a395a352a3807395718271a05170515031403132a02180a94085a775a380739143a04380434351a05170519541534175a354a3504354a1a471a387a187a087a1759873817380737031))).map Grid.toRows)
private def box27689_7_gram74_run0 : Option (Grid 12) := box27689_7_gram74_run0Rows.map Grid.ofRows
private theorem box27689_7_gram74_run0_eq : (box27689_7_gram73_left.bind (run row27689Orientation.signs 32 0xb187b1766175b765b59381939853b781b3717621b321218095b7b576b1766175827176212180617576b2615252b6b27182712180b597b197b17597a395a382712180a9409840b59797a395a352a3807395718271a05170515031403132a02180a94085a775a380739143a04380434351a05170519541534175a354a3504354a1a471a387a187a087a1759873817380737031)) = box27689_7_gram74_run0 := by decide +kernel

private def box27689_7_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram74_run0.bind (run row27689Orientation.signs 32 0xb187b1766175b765b59381939853b781b3717621b321218095b7b576b1766175827176212180617576b2615252b6b27182712180b597b197b17597a395a382712180a9409840b59797a395a352a380739571))).map Grid.toRows)
private def box27689_7_gram74_run32 : Option (Grid 12) := box27689_7_gram74_run32Rows.map Grid.ofRows
private theorem box27689_7_gram74_run32_eq : (box27689_7_gram74_run0.bind (run row27689Orientation.signs 32 0xb187b1766175b765b59381939853b781b3717621b321218095b7b576b1766175827176212180617576b2615252b6b27182712180b597b197b17597a395a382712180a9409840b59797a395a352a380739571)) = box27689_7_gram74_run32 := by decide +kernel

private def box27689_7_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram74_run32.bind (run row27689Orientation.signs 9 0xb187b1766175b765b59381939853b781b371))).map Grid.toRows)
private def box27689_7_gram74_run64 : Option (Grid 12) := box27689_7_gram74_run64Rows.map Grid.ofRows
private theorem box27689_7_gram74_run64_eq : (box27689_7_gram74_run32.bind (run row27689Orientation.signs 9 0xb187b1766175b765b59381939853b781b371)) = box27689_7_gram74_run64 := by decide +kernel

private theorem box27689_7_gram74_run : box27689_7_gram73_left.bind (run row27689Orientation.signs 73 0xb187b1766175b765b59381939853b781b3717621b321218095b7b576b1766175827176212180617576b2615252b6b27182712180b597b197b17597a395a382712180a9409840b59797a395a352a3807395718271a05170515031403132a02180a94085a775a380739143a04380434351a05170519541534175a354a3504354a1a471a387a187a087a1759873817380737031) = box27689_7_gram74_run64 :=
  run_from_eq row27689Orientation.signs 32 41 0xb187b1766175b765b59381939853b781b3717621b321218095b7b576b1766175827176212180617576b2615252b6b27182712180b597b197b17597a395a382712180a9409840b59797a395a352a3807395718271a05170515031403132a02180a94085a775a380739143a04380434351a05170519541534175a354a3504354a1a471a387a187a087a1759873817380737031 box27689_7_gram74_run0_eq (run_from_eq row27689Orientation.signs 32 9 0xb187b1766175b765b59381939853b781b3717621b321218095b7b576b1766175827176212180617576b2615252b6b27182712180b597b197b17597a395a382712180a9409840b59797a395a352a380739571 box27689_7_gram74_run32_eq (box27689_7_gram74_run64_eq))

def box27689_7_gram74 : Tree 12 := .close 73 0xb187b1766175b765b59381939853b781b3717621b321218095b7b576b1766175827176212180617576b2615252b6b27182712180b597b197b17597a395a382712180a9409840b59797a395a352a3807395718271a05170515031403132a02180a94085a775a380739143a04380434351a05170519541534175a354a3504354a1a471a387a187a087a1759873817380737031
private theorem box27689_7_gram74_checked : box27689_7_gram74.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram73_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram74_run (by decide +kernel)

private def box27689_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram73_right.bind (run row27689Orientation.signs 7 0x7583537175a885a775a385737531))).map Grid.toRows)
private def box27689_7_gram75_run0 : Option (Grid 12) := box27689_7_gram75_run0Rows.map Grid.ofRows
private theorem box27689_7_gram75_run0_eq : (box27689_7_gram73_right.bind (run row27689Orientation.signs 7 0x7583537175a885a775a385737531)) = box27689_7_gram75_run0 := by decide +kernel

private theorem box27689_7_gram75_run : box27689_7_gram73_right.bind (run row27689Orientation.signs 7 0x7583537175a885a775a385737531) = box27689_7_gram75_run0 :=
  box27689_7_gram75_run0_eq

def box27689_7_gram75 : Tree 12 := .close 7 0x7583537175a885a775a385737531
private theorem box27689_7_gram75_checked : box27689_7_gram75.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram73_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram75_run (by decide +kernel)

def box27689_7_gram73 : Tree 12 := .split 7 0x827375a375a1a187a97443719731 3 7 (138790687257739) box27689_7_gram74 box27689_7_gram75
private theorem box27689_7_gram73_checked : box27689_7_gram73.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram71_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram73_run box27689_7_gram73_left_eq box27689_7_gram73_right_eq box27689_7_gram74_checked box27689_7_gram75_checked

def box27689_7_gram71 : Tree 12 := .split 1 0xa387 1 7 (-44346197587930) box27689_7_gram72 box27689_7_gram73
private theorem box27689_7_gram71_checked : box27689_7_gram71.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram70_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram71_run box27689_7_gram71_left_eq box27689_7_gram71_right_eq box27689_7_gram72_checked box27689_7_gram73_checked

private def box27689_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram70_right.bind (run row27689Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27689_7_gram76_run0 : Option (Grid 12) := box27689_7_gram76_run0Rows.map Grid.ofRows
private theorem box27689_7_gram76_run0_eq : (box27689_7_gram70_right.bind (run row27689Orientation.signs 1 0x7043)) = box27689_7_gram76_run0 := by decide +kernel

private theorem box27689_7_gram76_run : box27689_7_gram70_right.bind (run row27689Orientation.signs 1 0x7043) = box27689_7_gram76_run0 :=
  box27689_7_gram76_run0_eq

def box27689_7_gram76 : Tree 12 := .close 1 0x7043
private theorem box27689_7_gram76_checked : box27689_7_gram76.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram70_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram76_run (by decide +kernel)

def box27689_7_gram70 : Tree 12 := .split 0 0x0 3 7 (161441581636485) box27689_7_gram71 box27689_7_gram76
private theorem box27689_7_gram70_checked : box27689_7_gram70.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram68_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram70_run box27689_7_gram70_left_eq box27689_7_gram70_right_eq box27689_7_gram71_checked box27689_7_gram76_checked

def box27689_7_gram68 : Tree 12 := .split 0 0x0 1 7 (-67545793703079) box27689_7_gram69 box27689_7_gram70
theorem box27689_7_gram68_checked : box27689_7_gram68.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram68_run box27689_7_gram68_left_eq box27689_7_gram68_right_eq box27689_7_gram69_checked box27689_7_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
