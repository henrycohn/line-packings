module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11985_0_start : Option (Grid 12) := box11985_0_startRows.map Grid.ofRows
private theorem box11985_0_start_eq : (some (angleStart row11985Pattern row11985Cuts (203787883138514, 204157319045446))) = box11985_0_start := by decide +kernel

private def box11985_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_start.bind (run row11985Orientation.signs 9 0xb1979172213092b6b4a6b276b37293723270))).map Grid.toRows)
private def box11985_0_gram0_run0 : Option (Grid 12) := box11985_0_gram0_run0Rows.map Grid.ofRows
private theorem box11985_0_gram0_run0_eq : (box11985_0_start.bind (run row11985Orientation.signs 9 0xb1979172213092b6b4a6b276b37293723270)) = box11985_0_gram0_run0 := by decide +kernel

private theorem box11985_0_gram0_run : box11985_0_start.bind (run row11985Orientation.signs 9 0xb1979172213092b6b4a6b276b37293723270) = box11985_0_gram0_run0 :=
  box11985_0_gram0_run0_eq

private def box11985_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram0_run0 0 0 5 11 (-108883598559678) false).map Grid.toRows)
private def box11985_0_gram0_left : Option (Grid 12) := box11985_0_gram0_leftRows.map Grid.ofRows
private theorem box11985_0_gram0_left_eq : splitChild? row11985Orientation.signs box11985_0_gram0_run0 0 0 5 11 (-108883598559678) false = box11985_0_gram0_left := by decide +kernel

private def box11985_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram0_run0 0 0 5 11 (-108883598559678) true).map Grid.toRows)
private def box11985_0_gram0_right : Option (Grid 12) := box11985_0_gram0_rightRows.map Grid.ofRows
private theorem box11985_0_gram0_right_eq : splitChild? row11985Orientation.signs box11985_0_gram0_run0 0 0 5 11 (-108883598559678) true = box11985_0_gram0_right := by decide +kernel

private def box11985_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram0_left.bind (run row11985Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box11985_0_gram1_run0 : Option (Grid 12) := box11985_0_gram1_run0Rows.map Grid.ofRows
private theorem box11985_0_gram1_run0_eq : (box11985_0_gram0_left.bind (run row11985Orientation.signs 1 0x53b8)) = box11985_0_gram1_run0 := by decide +kernel

private theorem box11985_0_gram1_run : box11985_0_gram0_left.bind (run row11985Orientation.signs 1 0x53b8) = box11985_0_gram1_run0 :=
  box11985_0_gram1_run0_eq

private def box11985_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram1_run0 0 0 5 9 (-77580387341304) false).map Grid.toRows)
private def box11985_0_gram1_left : Option (Grid 12) := box11985_0_gram1_leftRows.map Grid.ofRows
private theorem box11985_0_gram1_left_eq : splitChild? row11985Orientation.signs box11985_0_gram1_run0 0 0 5 9 (-77580387341304) false = box11985_0_gram1_left := by decide +kernel

private def box11985_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram1_run0 0 0 5 9 (-77580387341304) true).map Grid.toRows)
private def box11985_0_gram1_right : Option (Grid 12) := box11985_0_gram1_rightRows.map Grid.ofRows
private theorem box11985_0_gram1_right_eq : splitChild? row11985Orientation.signs box11985_0_gram1_run0 0 0 5 9 (-77580387341304) true = box11985_0_gram1_right := by decide +kernel

private def box11985_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram1_left.bind (run row11985Orientation.signs 16 0xb194915495b251b2b1729172514254ba42b9b597219792b642b6b29692b5b495))).map Grid.toRows)
private def box11985_0_gram2_run0 : Option (Grid 12) := box11985_0_gram2_run0Rows.map Grid.ofRows
private theorem box11985_0_gram2_run0_eq : (box11985_0_gram1_left.bind (run row11985Orientation.signs 16 0xb194915495b251b2b1729172514254ba42b9b597219792b642b6b29692b5b495)) = box11985_0_gram2_run0 := by decide +kernel

private theorem box11985_0_gram2_run : box11985_0_gram1_left.bind (run row11985Orientation.signs 16 0xb194915495b251b2b1729172514254ba42b9b597219792b642b6b29692b5b495) = box11985_0_gram2_run0 :=
  box11985_0_gram2_run0_eq

def box11985_0_gram2 : Tree 12 := .close 16 0xb194915495b251b2b1729172514254ba42b9b597219792b642b6b29692b5b495
private theorem box11985_0_gram2_checked : box11985_0_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box11985_0_gram2_run (by decide +kernel)

private theorem box11985_0_gram3_run : box11985_0_gram1_right.bind (run row11985Orientation.signs 0 0x0) = box11985_0_gram1_right :=
  run_from_zero row11985Orientation.signs 0 box11985_0_gram1_right

private def box11985_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram1_right 0 0 5 11 (-156520458802562) false).map Grid.toRows)
private def box11985_0_gram3_left : Option (Grid 12) := box11985_0_gram3_leftRows.map Grid.ofRows
private theorem box11985_0_gram3_left_eq : splitChild? row11985Orientation.signs box11985_0_gram1_right 0 0 5 11 (-156520458802562) false = box11985_0_gram3_left := by decide +kernel

private def box11985_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram1_right 0 0 5 11 (-156520458802562) true).map Grid.toRows)
private def box11985_0_gram3_right : Option (Grid 12) := box11985_0_gram3_rightRows.map Grid.ofRows
private theorem box11985_0_gram3_right_eq : splitChild? row11985Orientation.signs box11985_0_gram1_right 0 0 5 11 (-156520458802562) true = box11985_0_gram3_right := by decide +kernel

private def box11985_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram3_left.bind (run row11985Orientation.signs 14 0x54324321213054ba42b9329853b792b642b6b29692b582b5b495b375))).map Grid.toRows)
private def box11985_0_gram4_run0 : Option (Grid 12) := box11985_0_gram4_run0Rows.map Grid.ofRows
private theorem box11985_0_gram4_run0_eq : (box11985_0_gram3_left.bind (run row11985Orientation.signs 14 0x54324321213054ba42b9329853b792b642b6b29692b582b5b495b375)) = box11985_0_gram4_run0 := by decide +kernel

private theorem box11985_0_gram4_run : box11985_0_gram3_left.bind (run row11985Orientation.signs 14 0x54324321213054ba42b9329853b792b642b6b29692b582b5b495b375) = box11985_0_gram4_run0 :=
  box11985_0_gram4_run0_eq

def box11985_0_gram4 : Tree 12 := .close 14 0x54324321213054ba42b9329853b792b642b6b29692b582b5b495b375
private theorem box11985_0_gram4_checked : box11985_0_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box11985_0_gram4_run (by decide +kernel)

private def box11985_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram3_right.bind (run row11985Orientation.signs 2 0x53b7a7b5))).map Grid.toRows)
private def box11985_0_gram5_run0 : Option (Grid 12) := box11985_0_gram5_run0Rows.map Grid.ofRows
private theorem box11985_0_gram5_run0_eq : (box11985_0_gram3_right.bind (run row11985Orientation.signs 2 0x53b7a7b5)) = box11985_0_gram5_run0 := by decide +kernel

private theorem box11985_0_gram5_run : box11985_0_gram3_right.bind (run row11985Orientation.signs 2 0x53b7a7b5) = box11985_0_gram5_run0 :=
  box11985_0_gram5_run0_eq

private def box11985_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram5_run0 0 0 5 9 (-45595132707607) false).map Grid.toRows)
private def box11985_0_gram5_left : Option (Grid 12) := box11985_0_gram5_leftRows.map Grid.ofRows
private theorem box11985_0_gram5_left_eq : splitChild? row11985Orientation.signs box11985_0_gram5_run0 0 0 5 9 (-45595132707607) false = box11985_0_gram5_left := by decide +kernel

private def box11985_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram5_run0 0 0 5 9 (-45595132707607) true).map Grid.toRows)
private def box11985_0_gram5_right : Option (Grid 12) := box11985_0_gram5_rightRows.map Grid.ofRows
private theorem box11985_0_gram5_right_eq : splitChild? row11985Orientation.signs box11985_0_gram5_run0 0 0 5 9 (-45595132707607) true = box11985_0_gram5_right := by decide +kernel

private def box11985_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram5_left.bind (run row11985Orientation.signs 24 0x51b7b19471945194518381b2b172b4525142427142b992b6b296429674958295b194917274ba54ba92b6b29692b5b495))).map Grid.toRows)
private def box11985_0_gram6_run0 : Option (Grid 12) := box11985_0_gram6_run0Rows.map Grid.ofRows
private theorem box11985_0_gram6_run0_eq : (box11985_0_gram5_left.bind (run row11985Orientation.signs 24 0x51b7b19471945194518381b2b172b4525142427142b992b6b296429674958295b194917274ba54ba92b6b29692b5b495)) = box11985_0_gram6_run0 := by decide +kernel

private theorem box11985_0_gram6_run : box11985_0_gram5_left.bind (run row11985Orientation.signs 24 0x51b7b19471945194518381b2b172b4525142427142b992b6b296429674958295b194917274ba54ba92b6b29692b5b495) = box11985_0_gram6_run0 :=
  box11985_0_gram6_run0_eq

def box11985_0_gram6 : Tree 12 := .close 24 0x51b7b19471945194518381b2b172b4525142427142b992b6b296429674958295b194917274ba54ba92b6b29692b5b495
private theorem box11985_0_gram6_checked : box11985_0_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box11985_0_gram6_run (by decide +kernel)

private def box11985_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram5_right.bind (run row11985Orientation.signs 2 0xa194a975))).map Grid.toRows)
private def box11985_0_gram7_run0 : Option (Grid 12) := box11985_0_gram7_run0Rows.map Grid.ofRows
private theorem box11985_0_gram7_run0_eq : (box11985_0_gram5_right.bind (run row11985Orientation.signs 2 0xa194a975)) = box11985_0_gram7_run0 := by decide +kernel

private theorem box11985_0_gram7_run : box11985_0_gram5_right.bind (run row11985Orientation.signs 2 0xa194a975) = box11985_0_gram7_run0 :=
  box11985_0_gram7_run0_eq

private def box11985_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram7_run0 0 0 5 11 (-132702028681120) false).map Grid.toRows)
private def box11985_0_gram7_left : Option (Grid 12) := box11985_0_gram7_leftRows.map Grid.ofRows
private theorem box11985_0_gram7_left_eq : splitChild? row11985Orientation.signs box11985_0_gram7_run0 0 0 5 11 (-132702028681120) false = box11985_0_gram7_left := by decide +kernel

private def box11985_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram7_run0 0 0 5 11 (-132702028681120) true).map Grid.toRows)
private def box11985_0_gram7_right : Option (Grid 12) := box11985_0_gram7_rightRows.map Grid.ofRows
private theorem box11985_0_gram7_right_eq : splitChild? row11985Orientation.signs box11985_0_gram7_run0 0 0 5 11 (-132702028681120) true = box11985_0_gram7_right := by decide +kernel

private def box11985_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram7_left.bind (run row11985Orientation.signs 17 0xa197a97591a4a194a1729172a952a2712130a2b8329892b6b296a7b5a2b592b582b5))).map Grid.toRows)
private def box11985_0_gram8_run0 : Option (Grid 12) := box11985_0_gram8_run0Rows.map Grid.ofRows
private theorem box11985_0_gram8_run0_eq : (box11985_0_gram7_left.bind (run row11985Orientation.signs 17 0xa197a97591a4a194a1729172a952a2712130a2b8329892b6b296a7b5a2b592b582b5)) = box11985_0_gram8_run0 := by decide +kernel

private theorem box11985_0_gram8_run : box11985_0_gram7_left.bind (run row11985Orientation.signs 17 0xa197a97591a4a194a1729172a952a2712130a2b8329892b6b296a7b5a2b592b582b5) = box11985_0_gram8_run0 :=
  box11985_0_gram8_run0_eq

def box11985_0_gram8 : Tree 12 := .close 17 0xa197a97591a4a194a1729172a952a2712130a2b8329892b6b296a7b5a2b592b582b5
private theorem box11985_0_gram8_checked : box11985_0_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box11985_0_gram8_run (by decide +kernel)

private def box11985_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram7_right.bind (run row11985Orientation.signs 12 0xa731a721a3212130321021a7a194a9b5a975a375a275a7b5))).map Grid.toRows)
private def box11985_0_gram9_run0 : Option (Grid 12) := box11985_0_gram9_run0Rows.map Grid.ofRows
private theorem box11985_0_gram9_run0_eq : (box11985_0_gram7_right.bind (run row11985Orientation.signs 12 0xa731a721a3212130321021a7a194a9b5a975a375a275a7b5)) = box11985_0_gram9_run0 := by decide +kernel

private theorem box11985_0_gram9_run : box11985_0_gram7_right.bind (run row11985Orientation.signs 12 0xa731a721a3212130321021a7a194a9b5a975a375a275a7b5) = box11985_0_gram9_run0 :=
  box11985_0_gram9_run0_eq

def box11985_0_gram9 : Tree 12 := .close 12 0xa731a721a3212130321021a7a194a9b5a975a375a275a7b5
private theorem box11985_0_gram9_checked : box11985_0_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box11985_0_gram9_run (by decide +kernel)

def box11985_0_gram7 : Tree 12 := .split 2 0xa194a975 5 11 (-132702028681120) box11985_0_gram8 box11985_0_gram9
private theorem box11985_0_gram7_checked : box11985_0_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box11985_0_gram7_run box11985_0_gram7_left_eq box11985_0_gram7_right_eq box11985_0_gram8_checked box11985_0_gram9_checked

def box11985_0_gram5 : Tree 12 := .split 2 0x53b7a7b5 5 9 (-45595132707607) box11985_0_gram6 box11985_0_gram7
private theorem box11985_0_gram5_checked : box11985_0_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box11985_0_gram5_run box11985_0_gram5_left_eq box11985_0_gram5_right_eq box11985_0_gram6_checked box11985_0_gram7_checked

def box11985_0_gram3 : Tree 12 := .split 0 0x0 5 11 (-156520458802562) box11985_0_gram4 box11985_0_gram5
private theorem box11985_0_gram3_checked : box11985_0_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11985_0_gram3_run box11985_0_gram3_left_eq box11985_0_gram3_right_eq box11985_0_gram4_checked box11985_0_gram5_checked

def box11985_0_gram1 : Tree 12 := .split 1 0x53b8 5 9 (-77580387341304) box11985_0_gram2 box11985_0_gram3
private theorem box11985_0_gram1_checked : box11985_0_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11985_0_gram1_run box11985_0_gram1_left_eq box11985_0_gram1_right_eq box11985_0_gram2_checked box11985_0_gram3_checked

private theorem box11985_0_gram10_run : box11985_0_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_0_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_0_gram0_right

private def box11985_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram0_right 0 0 5 9 (-103351711889692) false).map Grid.toRows)
private def box11985_0_gram10_left : Option (Grid 12) := box11985_0_gram10_leftRows.map Grid.ofRows
private theorem box11985_0_gram10_left_eq : splitChild? row11985Orientation.signs box11985_0_gram0_right 0 0 5 9 (-103351711889692) false = box11985_0_gram10_left := by decide +kernel

private def box11985_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram0_right 0 0 5 9 (-103351711889692) true).map Grid.toRows)
private def box11985_0_gram10_right : Option (Grid 12) := box11985_0_gram10_rightRows.map Grid.ofRows
private theorem box11985_0_gram10_right_eq : splitChild? row11985Orientation.signs box11985_0_gram0_right 0 0 5 9 (-103351711889692) true = box11985_0_gram10_right := by decide +kernel

private def box11985_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram10_left.bind (run row11985Orientation.signs 1 0xb495))).map Grid.toRows)
private def box11985_0_gram11_run0 : Option (Grid 12) := box11985_0_gram11_run0Rows.map Grid.ofRows
private theorem box11985_0_gram11_run0_eq : (box11985_0_gram10_left.bind (run row11985Orientation.signs 1 0xb495)) = box11985_0_gram11_run0 := by decide +kernel

private theorem box11985_0_gram11_run : box11985_0_gram10_left.bind (run row11985Orientation.signs 1 0xb495) = box11985_0_gram11_run0 :=
  box11985_0_gram11_run0_eq

private def box11985_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram11_run0 0 0 5 11 (-61246738316794) false).map Grid.toRows)
private def box11985_0_gram11_left : Option (Grid 12) := box11985_0_gram11_leftRows.map Grid.ofRows
private theorem box11985_0_gram11_left_eq : splitChild? row11985Orientation.signs box11985_0_gram11_run0 0 0 5 11 (-61246738316794) false = box11985_0_gram11_left := by decide +kernel

private def box11985_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram11_run0 0 0 5 11 (-61246738316794) true).map Grid.toRows)
private def box11985_0_gram11_right : Option (Grid 12) := box11985_0_gram11_rightRows.map Grid.ofRows
private theorem box11985_0_gram11_right_eq : splitChild? row11985Orientation.signs box11985_0_gram11_run0 0 0 5 11 (-61246738316794) true = box11985_0_gram11_right := by decide +kernel

private def box11985_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram11_left.bind (run row11985Orientation.signs 11 0x97417495719495b2917274ba92b6b296a7b592b5b495))).map Grid.toRows)
private def box11985_0_gram12_run0 : Option (Grid 12) := box11985_0_gram12_run0Rows.map Grid.ofRows
private theorem box11985_0_gram12_run0_eq : (box11985_0_gram11_left.bind (run row11985Orientation.signs 11 0x97417495719495b2917274ba92b6b296a7b592b5b495)) = box11985_0_gram12_run0 := by decide +kernel

private theorem box11985_0_gram12_run : box11985_0_gram11_left.bind (run row11985Orientation.signs 11 0x97417495719495b2917274ba92b6b296a7b592b5b495) = box11985_0_gram12_run0 :=
  box11985_0_gram12_run0_eq

def box11985_0_gram12 : Tree 12 := .close 11 0x97417495719495b2917274ba92b6b296a7b592b5b495
private theorem box11985_0_gram12_checked : box11985_0_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box11985_0_gram12_run (by decide +kernel)

private def box11985_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram11_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5))).map Grid.toRows)
private def box11985_0_gram13_run0 : Option (Grid 12) := box11985_0_gram13_run0Rows.map Grid.ofRows
private theorem box11985_0_gram13_run0_eq : (box11985_0_gram11_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5)) = box11985_0_gram13_run0 := by decide +kernel

private theorem box11985_0_gram13_run : box11985_0_gram11_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5) = box11985_0_gram13_run0 :=
  box11985_0_gram13_run0_eq

def box11985_0_gram13 : Tree 12 := .close 5 0x31202197917474baa7b5
private theorem box11985_0_gram13_checked : box11985_0_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box11985_0_gram13_run (by decide +kernel)

def box11985_0_gram11 : Tree 12 := .split 1 0xb495 5 11 (-61246738316794) box11985_0_gram12 box11985_0_gram13
private theorem box11985_0_gram11_checked : box11985_0_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box11985_0_gram11_run box11985_0_gram11_left_eq box11985_0_gram11_right_eq box11985_0_gram12_checked box11985_0_gram13_checked

private theorem box11985_0_gram14_run : box11985_0_gram10_right.bind (run row11985Orientation.signs 0 0x0) = box11985_0_gram10_right :=
  run_from_zero row11985Orientation.signs 0 box11985_0_gram10_right

private def box11985_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram10_right 0 0 5 11 (-61246738316794) false).map Grid.toRows)
private def box11985_0_gram14_left : Option (Grid 12) := box11985_0_gram14_leftRows.map Grid.ofRows
private theorem box11985_0_gram14_left_eq : splitChild? row11985Orientation.signs box11985_0_gram10_right 0 0 5 11 (-61246738316794) false = box11985_0_gram14_left := by decide +kernel

private def box11985_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram10_right 0 0 5 11 (-61246738316794) true).map Grid.toRows)
private def box11985_0_gram14_right : Option (Grid 12) := box11985_0_gram14_rightRows.map Grid.ofRows
private theorem box11985_0_gram14_right_eq : splitChild? row11985Orientation.signs box11985_0_gram10_right 0 0 5 11 (-61246738316794) true = box11985_0_gram14_right := by decide +kernel

private def box11985_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram14_left.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_0_gram15_run0 : Option (Grid 12) := box11985_0_gram15_run0Rows.map Grid.ofRows
private theorem box11985_0_gram15_run0_eq : (box11985_0_gram14_left.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_0_gram15_run0 := by decide +kernel

private theorem box11985_0_gram15_run : box11985_0_gram14_left.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_0_gram15_run0 :=
  box11985_0_gram15_run0_eq

private def box11985_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram15_run0 0 0 5 9 (-58480794981801) false).map Grid.toRows)
private def box11985_0_gram15_left : Option (Grid 12) := box11985_0_gram15_leftRows.map Grid.ofRows
private theorem box11985_0_gram15_left_eq : splitChild? row11985Orientation.signs box11985_0_gram15_run0 0 0 5 9 (-58480794981801) false = box11985_0_gram15_left := by decide +kernel

private def box11985_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram15_run0 0 0 5 9 (-58480794981801) true).map Grid.toRows)
private def box11985_0_gram15_right : Option (Grid 12) := box11985_0_gram15_rightRows.map Grid.ofRows
private theorem box11985_0_gram15_right_eq : splitChild? row11985Orientation.signs box11985_0_gram15_run0 0 0 5 9 (-58480794981801) true = box11985_0_gram15_right := by decide +kernel

private def box11985_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram15_left.bind (run row11985Orientation.signs 1 0xb495))).map Grid.toRows)
private def box11985_0_gram16_run0 : Option (Grid 12) := box11985_0_gram16_run0Rows.map Grid.ofRows
private theorem box11985_0_gram16_run0_eq : (box11985_0_gram15_left.bind (run row11985Orientation.signs 1 0xb495)) = box11985_0_gram16_run0 := by decide +kernel

private theorem box11985_0_gram16_run : box11985_0_gram15_left.bind (run row11985Orientation.signs 1 0xb495) = box11985_0_gram16_run0 :=
  box11985_0_gram16_run0_eq

private def box11985_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram16_run0 0 0 5 11 (-85065168438236) false).map Grid.toRows)
private def box11985_0_gram16_left : Option (Grid 12) := box11985_0_gram16_leftRows.map Grid.ofRows
private theorem box11985_0_gram16_left_eq : splitChild? row11985Orientation.signs box11985_0_gram16_run0 0 0 5 11 (-85065168438236) false = box11985_0_gram16_left := by decide +kernel

private def box11985_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram16_run0 0 0 5 11 (-85065168438236) true).map Grid.toRows)
private def box11985_0_gram16_right : Option (Grid 12) := box11985_0_gram16_rightRows.map Grid.ofRows
private theorem box11985_0_gram16_right_eq : splitChild? row11985Orientation.signs box11985_0_gram16_run0 0 0 5 11 (-85065168438236) true = box11985_0_gram16_right := by decide +kernel

private def box11985_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram16_left.bind (run row11985Orientation.signs 9 0x42968295b19474ba54ba53b853b7a7b5b495))).map Grid.toRows)
private def box11985_0_gram17_run0 : Option (Grid 12) := box11985_0_gram17_run0Rows.map Grid.ofRows
private theorem box11985_0_gram17_run0_eq : (box11985_0_gram16_left.bind (run row11985Orientation.signs 9 0x42968295b19474ba54ba53b853b7a7b5b495)) = box11985_0_gram17_run0 := by decide +kernel

private theorem box11985_0_gram17_run : box11985_0_gram16_left.bind (run row11985Orientation.signs 9 0x42968295b19474ba54ba53b853b7a7b5b495) = box11985_0_gram17_run0 :=
  box11985_0_gram17_run0_eq

private def box11985_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram17_run0 0 0 5 9 (-80916253435747) false).map Grid.toRows)
private def box11985_0_gram17_left : Option (Grid 12) := box11985_0_gram17_leftRows.map Grid.ofRows
private theorem box11985_0_gram17_left_eq : splitChild? row11985Orientation.signs box11985_0_gram17_run0 0 0 5 9 (-80916253435747) false = box11985_0_gram17_left := by decide +kernel

private def box11985_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram17_run0 0 0 5 9 (-80916253435747) true).map Grid.toRows)
private def box11985_0_gram17_right : Option (Grid 12) := box11985_0_gram17_rightRows.map Grid.ofRows
private theorem box11985_0_gram17_right_eq : splitChild? row11985Orientation.signs box11985_0_gram17_run0 0 0 5 9 (-80916253435747) true = box11985_0_gram17_right := by decide +kernel

private def box11985_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram17_left.bind (run row11985Orientation.signs 24 0xb175b194719451949174518381b2b1729172b452514242712130321074ba54ba4297219792b6b29692b5b49574958295))).map Grid.toRows)
private def box11985_0_gram18_run0 : Option (Grid 12) := box11985_0_gram18_run0Rows.map Grid.ofRows
private theorem box11985_0_gram18_run0_eq : (box11985_0_gram17_left.bind (run row11985Orientation.signs 24 0xb175b194719451949174518381b2b1729172b452514242712130321074ba54ba4297219792b6b29692b5b49574958295)) = box11985_0_gram18_run0 := by decide +kernel

private theorem box11985_0_gram18_run : box11985_0_gram17_left.bind (run row11985Orientation.signs 24 0xb175b194719451949174518381b2b1729172b452514242712130321074ba54ba4297219792b6b29692b5b49574958295) = box11985_0_gram18_run0 :=
  box11985_0_gram18_run0_eq

def box11985_0_gram18 : Tree 12 := .close 24 0xb175b194719451949174518381b2b1729172b452514242712130321074ba54ba4297219792b6b29692b5b49574958295
private theorem box11985_0_gram18_checked : box11985_0_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box11985_0_gram18_run (by decide +kernel)

private def box11985_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram17_right.bind (run row11985Orientation.signs 17 0x4197749591a49174a971974191a7a1947194917274ba92b6a9b5b4957495b285a975))).map Grid.toRows)
private def box11985_0_gram19_run0 : Option (Grid 12) := box11985_0_gram19_run0Rows.map Grid.ofRows
private theorem box11985_0_gram19_run0_eq : (box11985_0_gram17_right.bind (run row11985Orientation.signs 17 0x4197749591a49174a971974191a7a1947194917274ba92b6a9b5b4957495b285a975)) = box11985_0_gram19_run0 := by decide +kernel

private theorem box11985_0_gram19_run : box11985_0_gram17_right.bind (run row11985Orientation.signs 17 0x4197749591a49174a971974191a7a1947194917274ba92b6a9b5b4957495b285a975) = box11985_0_gram19_run0 :=
  box11985_0_gram19_run0_eq

def box11985_0_gram19 : Tree 12 := .close 17 0x4197749591a49174a971974191a7a1947194917274ba92b6a9b5b4957495b285a975
private theorem box11985_0_gram19_checked : box11985_0_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box11985_0_gram19_run (by decide +kernel)

def box11985_0_gram17 : Tree 12 := .split 9 0x42968295b19474ba54ba53b853b7a7b5b495 5 9 (-80916253435747) box11985_0_gram18 box11985_0_gram19
private theorem box11985_0_gram17_checked : box11985_0_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box11985_0_gram17_run box11985_0_gram17_left_eq box11985_0_gram17_right_eq box11985_0_gram18_checked box11985_0_gram19_checked

private def box11985_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram16_right.bind (run row11985Orientation.signs 2 0x74baa7b5))).map Grid.toRows)
private def box11985_0_gram20_run0 : Option (Grid 12) := box11985_0_gram20_run0Rows.map Grid.ofRows
private theorem box11985_0_gram20_run0_eq : (box11985_0_gram16_right.bind (run row11985Orientation.signs 2 0x74baa7b5)) = box11985_0_gram20_run0 := by decide +kernel

private theorem box11985_0_gram20_run : box11985_0_gram16_right.bind (run row11985Orientation.signs 2 0x74baa7b5) = box11985_0_gram20_run0 :=
  box11985_0_gram20_run0_eq

private def box11985_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram20_run0 0 0 5 9 (-80916253435747) false).map Grid.toRows)
private def box11985_0_gram20_left : Option (Grid 12) := box11985_0_gram20_leftRows.map Grid.ofRows
private theorem box11985_0_gram20_left_eq : splitChild? row11985Orientation.signs box11985_0_gram20_run0 0 0 5 9 (-80916253435747) false = box11985_0_gram20_left := by decide +kernel

private def box11985_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram20_run0 0 0 5 9 (-80916253435747) true).map Grid.toRows)
private def box11985_0_gram20_right : Option (Grid 12) := box11985_0_gram20_rightRows.map Grid.ofRows
private theorem box11985_0_gram20_right_eq : splitChild? row11985Orientation.signs box11985_0_gram20_run0 0 0 5 9 (-80916253435747) true = box11985_0_gram20_right := by decide +kernel

private def box11985_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram20_left.bind (run row11985Orientation.signs 8 0x7194917292b6b28597b5b49574958295))).map Grid.toRows)
private def box11985_0_gram21_run0 : Option (Grid 12) := box11985_0_gram21_run0Rows.map Grid.ofRows
private theorem box11985_0_gram21_run0_eq : (box11985_0_gram20_left.bind (run row11985Orientation.signs 8 0x7194917292b6b28597b5b49574958295)) = box11985_0_gram21_run0 := by decide +kernel

private theorem box11985_0_gram21_run : box11985_0_gram20_left.bind (run row11985Orientation.signs 8 0x7194917292b6b28597b5b49574958295) = box11985_0_gram21_run0 :=
  box11985_0_gram21_run0_eq

private def box11985_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram21_run0 0 0 5 11 (-73155953377515) false).map Grid.toRows)
private def box11985_0_gram21_left : Option (Grid 12) := box11985_0_gram21_leftRows.map Grid.ofRows
private theorem box11985_0_gram21_left_eq : splitChild? row11985Orientation.signs box11985_0_gram21_run0 0 0 5 11 (-73155953377515) false = box11985_0_gram21_left := by decide +kernel

private def box11985_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram21_run0 0 0 5 11 (-73155953377515) true).map Grid.toRows)
private def box11985_0_gram21_right : Option (Grid 12) := box11985_0_gram21_rightRows.map Grid.ofRows
private theorem box11985_0_gram21_right_eq : splitChild? row11985Orientation.signs box11985_0_gram21_run0 0 0 5 11 (-73155953377515) true = box11985_0_gram21_right := by decide +kernel

private def box11985_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram21_left.bind (run row11985Orientation.signs 5 0x974174baa7b597b5b495))).map Grid.toRows)
private def box11985_0_gram22_run0 : Option (Grid 12) := box11985_0_gram22_run0Rows.map Grid.ofRows
private theorem box11985_0_gram22_run0_eq : (box11985_0_gram21_left.bind (run row11985Orientation.signs 5 0x974174baa7b597b5b495)) = box11985_0_gram22_run0 := by decide +kernel

private theorem box11985_0_gram22_run : box11985_0_gram21_left.bind (run row11985Orientation.signs 5 0x974174baa7b597b5b495) = box11985_0_gram22_run0 :=
  box11985_0_gram22_run0_eq

def box11985_0_gram22 : Tree 12 := .close 5 0x974174baa7b597b5b495
private theorem box11985_0_gram22_checked : box11985_0_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box11985_0_gram22_run (by decide +kernel)

private def box11985_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram21_right.bind (run row11985Orientation.signs 4 0x974174baa7b597b5))).map Grid.toRows)
private def box11985_0_gram23_run0 : Option (Grid 12) := box11985_0_gram23_run0Rows.map Grid.ofRows
private theorem box11985_0_gram23_run0_eq : (box11985_0_gram21_right.bind (run row11985Orientation.signs 4 0x974174baa7b597b5)) = box11985_0_gram23_run0 := by decide +kernel

private theorem box11985_0_gram23_run : box11985_0_gram21_right.bind (run row11985Orientation.signs 4 0x974174baa7b597b5) = box11985_0_gram23_run0 :=
  box11985_0_gram23_run0_eq

def box11985_0_gram23 : Tree 12 := .close 4 0x974174baa7b597b5
private theorem box11985_0_gram23_checked : box11985_0_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box11985_0_gram23_run (by decide +kernel)

def box11985_0_gram21 : Tree 12 := .split 8 0x7194917292b6b28597b5b49574958295 5 11 (-73155953377515) box11985_0_gram22 box11985_0_gram23
private theorem box11985_0_gram21_checked : box11985_0_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box11985_0_gram21_run box11985_0_gram21_left_eq box11985_0_gram21_right_eq box11985_0_gram22_checked box11985_0_gram23_checked

private def box11985_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram20_right.bind (run row11985Orientation.signs 24 0xa1b7b1a7b172b2a5b1a4a194719474a1a971a271b19791a4a194917292b6b2a5a271a1949172926565b9a9b597b5a975))).map Grid.toRows)
private def box11985_0_gram24_run0 : Option (Grid 12) := box11985_0_gram24_run0Rows.map Grid.ofRows
private theorem box11985_0_gram24_run0_eq : (box11985_0_gram20_right.bind (run row11985Orientation.signs 24 0xa1b7b1a7b172b2a5b1a4a194719474a1a971a271b19791a4a194917292b6b2a5a271a1949172926565b9a9b597b5a975)) = box11985_0_gram24_run0 := by decide +kernel

private theorem box11985_0_gram24_run : box11985_0_gram20_right.bind (run row11985Orientation.signs 24 0xa1b7b1a7b172b2a5b1a4a194719474a1a971a271b19791a4a194917292b6b2a5a271a1949172926565b9a9b597b5a975) = box11985_0_gram24_run0 :=
  box11985_0_gram24_run0_eq

def box11985_0_gram24 : Tree 12 := .close 24 0xa1b7b1a7b172b2a5b1a4a194719474a1a971a271b19791a4a194917292b6b2a5a271a1949172926565b9a9b597b5a975
private theorem box11985_0_gram24_checked : box11985_0_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box11985_0_gram24_run (by decide +kernel)

def box11985_0_gram20 : Tree 12 := .split 2 0x74baa7b5 5 9 (-80916253435747) box11985_0_gram21 box11985_0_gram24
private theorem box11985_0_gram20_checked : box11985_0_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box11985_0_gram20_run box11985_0_gram20_left_eq box11985_0_gram20_right_eq box11985_0_gram21_checked box11985_0_gram24_checked

def box11985_0_gram16 : Tree 12 := .split 1 0xb495 5 11 (-85065168438236) box11985_0_gram17 box11985_0_gram20
private theorem box11985_0_gram16_checked : box11985_0_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box11985_0_gram16_run box11985_0_gram16_left_eq box11985_0_gram16_right_eq box11985_0_gram17_checked box11985_0_gram20_checked

private def box11985_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram15_right.bind (run row11985Orientation.signs 2 0xa194a975))).map Grid.toRows)
private def box11985_0_gram25_run0 : Option (Grid 12) := box11985_0_gram25_run0Rows.map Grid.ofRows
private theorem box11985_0_gram25_run0_eq : (box11985_0_gram15_right.bind (run row11985Orientation.signs 2 0xa194a975)) = box11985_0_gram25_run0 := by decide +kernel

private theorem box11985_0_gram25_run : box11985_0_gram15_right.bind (run row11985Orientation.signs 2 0xa194a975) = box11985_0_gram25_run0 :=
  box11985_0_gram25_run0_eq

private def box11985_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram25_run0 0 0 5 11 (-85065168438236) false).map Grid.toRows)
private def box11985_0_gram25_left : Option (Grid 12) := box11985_0_gram25_leftRows.map Grid.ofRows
private theorem box11985_0_gram25_left_eq : splitChild? row11985Orientation.signs box11985_0_gram25_run0 0 0 5 11 (-85065168438236) false = box11985_0_gram25_left := by decide +kernel

private def box11985_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram25_run0 0 0 5 11 (-85065168438236) true).map Grid.toRows)
private def box11985_0_gram25_right : Option (Grid 12) := box11985_0_gram25_rightRows.map Grid.ofRows
private theorem box11985_0_gram25_right_eq : splitChild? row11985Orientation.signs box11985_0_gram25_run0 0 0 5 11 (-85065168438236) true = box11985_0_gram25_right := by decide +kernel

private def box11985_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram25_left.bind (run row11985Orientation.signs 15 0xa1b7b1a4a194b172917221303210219792b6b2a572a591a4a271a9b5a7b5))).map Grid.toRows)
private def box11985_0_gram26_run0 : Option (Grid 12) := box11985_0_gram26_run0Rows.map Grid.ofRows
private theorem box11985_0_gram26_run0_eq : (box11985_0_gram25_left.bind (run row11985Orientation.signs 15 0xa1b7b1a4a194b172917221303210219792b6b2a572a591a4a271a9b5a7b5)) = box11985_0_gram26_run0 := by decide +kernel

private theorem box11985_0_gram26_run : box11985_0_gram25_left.bind (run row11985Orientation.signs 15 0xa1b7b1a4a194b172917221303210219792b6b2a572a591a4a271a9b5a7b5) = box11985_0_gram26_run0 :=
  box11985_0_gram26_run0_eq

def box11985_0_gram26 : Tree 12 := .close 15 0xa1b7b1a4a194b172917221303210219792b6b2a572a591a4a271a9b5a7b5
private theorem box11985_0_gram26_checked : box11985_0_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box11985_0_gram26_run (by decide +kernel)

private def box11985_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram25_right.bind (run row11985Orientation.signs 23 0xa1b7b1a7b1a4b17221303210b197219792b6b296a1949172927121303210219792b6b276769591a465b9a9b5a7b5))).map Grid.toRows)
private def box11985_0_gram27_run0 : Option (Grid 12) := box11985_0_gram27_run0Rows.map Grid.ofRows
private theorem box11985_0_gram27_run0_eq : (box11985_0_gram25_right.bind (run row11985Orientation.signs 23 0xa1b7b1a7b1a4b17221303210b197219792b6b296a1949172927121303210219792b6b276769591a465b9a9b5a7b5)) = box11985_0_gram27_run0 := by decide +kernel

private theorem box11985_0_gram27_run : box11985_0_gram25_right.bind (run row11985Orientation.signs 23 0xa1b7b1a7b1a4b17221303210b197219792b6b296a1949172927121303210219792b6b276769591a465b9a9b5a7b5) = box11985_0_gram27_run0 :=
  box11985_0_gram27_run0_eq

def box11985_0_gram27 : Tree 12 := .close 23 0xa1b7b1a7b1a4b17221303210b197219792b6b296a1949172927121303210219792b6b276769591a465b9a9b5a7b5
private theorem box11985_0_gram27_checked : box11985_0_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box11985_0_gram27_run (by decide +kernel)

def box11985_0_gram25 : Tree 12 := .split 2 0xa194a975 5 11 (-85065168438236) box11985_0_gram26 box11985_0_gram27
private theorem box11985_0_gram25_checked : box11985_0_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box11985_0_gram25_run box11985_0_gram25_left_eq box11985_0_gram25_right_eq box11985_0_gram26_checked box11985_0_gram27_checked

def box11985_0_gram15 : Tree 12 := .split 1 0xa7b5 5 9 (-58480794981801) box11985_0_gram16 box11985_0_gram25
private theorem box11985_0_gram15_checked : box11985_0_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box11985_0_gram15_run box11985_0_gram15_left_eq box11985_0_gram15_right_eq box11985_0_gram16_checked box11985_0_gram25_checked

private def box11985_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram14_right.bind (run row11985Orientation.signs 13 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b565b9b5a7a7b5))).map Grid.toRows)
private def box11985_0_gram28_run0 : Option (Grid 12) := box11985_0_gram28_run0Rows.map Grid.ofRows
private theorem box11985_0_gram28_run0_eq : (box11985_0_gram14_right.bind (run row11985Orientation.signs 13 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b565b9b5a7a7b5)) = box11985_0_gram28_run0 := by decide +kernel

private theorem box11985_0_gram28_run : box11985_0_gram14_right.bind (run row11985Orientation.signs 13 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b565b9b5a7a7b5) = box11985_0_gram28_run0 :=
  box11985_0_gram28_run0_eq

private def box11985_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram28_run0 0 0 5 9 (-58480794981801) false).map Grid.toRows)
private def box11985_0_gram28_left : Option (Grid 12) := box11985_0_gram28_leftRows.map Grid.ofRows
private theorem box11985_0_gram28_left_eq : splitChild? row11985Orientation.signs box11985_0_gram28_run0 0 0 5 9 (-58480794981801) false = box11985_0_gram28_left := by decide +kernel

private def box11985_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_0_gram28_run0 0 0 5 9 (-58480794981801) true).map Grid.toRows)
private def box11985_0_gram28_right : Option (Grid 12) := box11985_0_gram28_rightRows.map Grid.ofRows
private theorem box11985_0_gram28_right_eq : splitChild? row11985Orientation.signs box11985_0_gram28_run0 0 0 5 9 (-58480794981801) true = box11985_0_gram28_right := by decide +kernel

private def box11985_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram28_left.bind (run row11985Orientation.signs 6 0x31202197917474ba97b5b495))).map Grid.toRows)
private def box11985_0_gram29_run0 : Option (Grid 12) := box11985_0_gram29_run0Rows.map Grid.ofRows
private theorem box11985_0_gram29_run0_eq : (box11985_0_gram28_left.bind (run row11985Orientation.signs 6 0x31202197917474ba97b5b495)) = box11985_0_gram29_run0 := by decide +kernel

private theorem box11985_0_gram29_run : box11985_0_gram28_left.bind (run row11985Orientation.signs 6 0x31202197917474ba97b5b495) = box11985_0_gram29_run0 :=
  box11985_0_gram29_run0_eq

def box11985_0_gram29 : Tree 12 := .close 6 0x31202197917474ba97b5b495
private theorem box11985_0_gram29_checked : box11985_0_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box11985_0_gram29_run (by decide +kernel)

private def box11985_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_0_gram28_right.bind (run row11985Orientation.signs 15 0x71b991b7b1a7a7b5b1a4a1947194917274bab4a992b6b276a9b576b5a975))).map Grid.toRows)
private def box11985_0_gram30_run0 : Option (Grid 12) := box11985_0_gram30_run0Rows.map Grid.ofRows
private theorem box11985_0_gram30_run0_eq : (box11985_0_gram28_right.bind (run row11985Orientation.signs 15 0x71b991b7b1a7a7b5b1a4a1947194917274bab4a992b6b276a9b576b5a975)) = box11985_0_gram30_run0 := by decide +kernel

private theorem box11985_0_gram30_run : box11985_0_gram28_right.bind (run row11985Orientation.signs 15 0x71b991b7b1a7a7b5b1a4a1947194917274bab4a992b6b276a9b576b5a975) = box11985_0_gram30_run0 :=
  box11985_0_gram30_run0_eq

def box11985_0_gram30 : Tree 12 := .close 15 0x71b991b7b1a7a7b5b1a4a1947194917274bab4a992b6b276a9b576b5a975
private theorem box11985_0_gram30_checked : box11985_0_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box11985_0_gram30_run (by decide +kernel)

def box11985_0_gram28 : Tree 12 := .split 13 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b565b9b5a7a7b5 5 9 (-58480794981801) box11985_0_gram29 box11985_0_gram30
private theorem box11985_0_gram28_checked : box11985_0_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box11985_0_gram28_run box11985_0_gram28_left_eq box11985_0_gram28_right_eq box11985_0_gram29_checked box11985_0_gram30_checked

def box11985_0_gram14 : Tree 12 := .split 0 0x0 5 11 (-61246738316794) box11985_0_gram15 box11985_0_gram28
private theorem box11985_0_gram14_checked : box11985_0_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box11985_0_gram14_run box11985_0_gram14_left_eq box11985_0_gram14_right_eq box11985_0_gram15_checked box11985_0_gram28_checked

def box11985_0_gram10 : Tree 12 := .split 0 0x0 5 9 (-103351711889692) box11985_0_gram11 box11985_0_gram14
private theorem box11985_0_gram10_checked : box11985_0_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_0_gram10_run box11985_0_gram10_left_eq box11985_0_gram10_right_eq box11985_0_gram11_checked box11985_0_gram14_checked

def box11985_0_gram0 : Tree 12 := .split 9 0xb1979172213092b6b4a6b276b37293723270 5 11 (-108883598559678) box11985_0_gram1 box11985_0_gram10
private theorem box11985_0_gram0_checked : box11985_0_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_0_start = true :=
  Tree.checkToFrom_split_eq box11985_0_gram0_run box11985_0_gram0_left_eq box11985_0_gram0_right_eq box11985_0_gram1_checked box11985_0_gram10_checked

def box11985_0 : CoherenceTree 12 := .box box11985_0_gram0

theorem box11985_0_checked : box11985_0.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11985_0_gram0)
    box11985_0_start_eq box11985_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
