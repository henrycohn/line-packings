module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27087_9_start : Option (Grid 12) := box27087_9_startRows.map Grid.ofRows
private theorem box27087_9_start_eq : (some (angleStart row27087Pattern row27087Cuts (207112806300908, 207482242207841))) = box27087_9_start := by decide +kernel

private def box27087_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_start.bind (run row27087Orientation.signs 7 0xa2533210a0436152827190412150))).map Grid.toRows)
private def box27087_9_gram0_run0 : Option (Grid 12) := box27087_9_gram0_run0Rows.map Grid.ofRows
private theorem box27087_9_gram0_run0_eq : (box27087_9_start.bind (run row27087Orientation.signs 7 0xa2533210a0436152827190412150)) = box27087_9_gram0_run0 := by decide +kernel

private theorem box27087_9_gram0_run : box27087_9_start.bind (run row27087Orientation.signs 7 0xa2533210a0436152827190412150) = box27087_9_gram0_run0 :=
  box27087_9_gram0_run0_eq

private def box27087_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram0_run0 0 0 3 7 (114872357371953) false).map Grid.toRows)
private def box27087_9_gram0_left : Option (Grid 12) := box27087_9_gram0_leftRows.map Grid.ofRows
private theorem box27087_9_gram0_left_eq : splitChild? row27087Orientation.signs box27087_9_gram0_run0 0 0 3 7 (114872357371953) false = box27087_9_gram0_left := by decide +kernel

private def box27087_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram0_run0 0 0 3 7 (114872357371953) true).map Grid.toRows)
private def box27087_9_gram0_right : Option (Grid 12) := box27087_9_gram0_rightRows.map Grid.ofRows
private theorem box27087_9_gram0_right_eq : splitChild? row27087Orientation.signs box27087_9_gram0_run0 0 0 3 7 (114872357371953) true = box27087_9_gram0_right := by decide +kernel

private theorem box27087_9_gram1_run : box27087_9_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_9_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_9_gram0_left

private def box27087_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram0_left 0 0 0 7 (109812481492140) false).map Grid.toRows)
private def box27087_9_gram1_left : Option (Grid 12) := box27087_9_gram1_leftRows.map Grid.ofRows
private theorem box27087_9_gram1_left_eq : splitChild? row27087Orientation.signs box27087_9_gram0_left 0 0 0 7 (109812481492140) false = box27087_9_gram1_left := by decide +kernel

private def box27087_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram0_left 0 0 0 7 (109812481492140) true).map Grid.toRows)
private def box27087_9_gram1_right : Option (Grid 12) := box27087_9_gram1_rightRows.map Grid.ofRows
private theorem box27087_9_gram1_right_eq : splitChild? row27087Orientation.signs box27087_9_gram0_left 0 0 0 7 (109812481492140) true = box27087_9_gram1_right := by decide +kernel

private theorem box27087_9_gram2_run : box27087_9_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_9_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_9_gram1_left

private def box27087_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram1_left 0 0 3 7 (69094882116933) false).map Grid.toRows)
private def box27087_9_gram2_left : Option (Grid 12) := box27087_9_gram2_leftRows.map Grid.ofRows
private theorem box27087_9_gram2_left_eq : splitChild? row27087Orientation.signs box27087_9_gram1_left 0 0 3 7 (69094882116933) false = box27087_9_gram2_left := by decide +kernel

private def box27087_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram1_left 0 0 3 7 (69094882116933) true).map Grid.toRows)
private def box27087_9_gram2_right : Option (Grid 12) := box27087_9_gram2_rightRows.map Grid.ofRows
private theorem box27087_9_gram2_right_eq : splitChild? row27087Orientation.signs box27087_9_gram1_left 0 0 3 7 (69094882116933) true = box27087_9_gram2_right := by decide +kernel

private def box27087_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram2_left.bind (run row27087Orientation.signs 15 0xa543a372a5325421532142302130321032a7a25342314230213032a7a573))).map Grid.toRows)
private def box27087_9_gram3_run0 : Option (Grid 12) := box27087_9_gram3_run0Rows.map Grid.ofRows
private theorem box27087_9_gram3_run0_eq : (box27087_9_gram2_left.bind (run row27087Orientation.signs 15 0xa543a372a5325421532142302130321032a7a25342314230213032a7a573)) = box27087_9_gram3_run0 := by decide +kernel

private theorem box27087_9_gram3_run : box27087_9_gram2_left.bind (run row27087Orientation.signs 15 0xa543a372a5325421532142302130321032a7a25342314230213032a7a573) = box27087_9_gram3_run0 :=
  box27087_9_gram3_run0_eq

def box27087_9_gram3 : Tree 12 := .close 15 0xa543a372a5325421532142302130321032a7a25342314230213032a7a573
private theorem box27087_9_gram3_checked : box27087_9_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_9_gram3_run (by decide +kernel)

private def box27087_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram2_right.bind (run row27087Orientation.signs 3 0x321021303270))).map Grid.toRows)
private def box27087_9_gram4_run0 : Option (Grid 12) := box27087_9_gram4_run0Rows.map Grid.ofRows
private theorem box27087_9_gram4_run0_eq : (box27087_9_gram2_right.bind (run row27087Orientation.signs 3 0x321021303270)) = box27087_9_gram4_run0 := by decide +kernel

private theorem box27087_9_gram4_run : box27087_9_gram2_right.bind (run row27087Orientation.signs 3 0x321021303270) = box27087_9_gram4_run0 :=
  box27087_9_gram4_run0_eq

private def box27087_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram4_run0 0 0 0 7 (66564944177027) false).map Grid.toRows)
private def box27087_9_gram4_left : Option (Grid 12) := box27087_9_gram4_leftRows.map Grid.ofRows
private theorem box27087_9_gram4_left_eq : splitChild? row27087Orientation.signs box27087_9_gram4_run0 0 0 0 7 (66564944177027) false = box27087_9_gram4_left := by decide +kernel

private def box27087_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram4_run0 0 0 0 7 (66564944177027) true).map Grid.toRows)
private def box27087_9_gram4_right : Option (Grid 12) := box27087_9_gram4_rightRows.map Grid.ofRows
private theorem box27087_9_gram4_right_eq : splitChild? row27087Orientation.signs box27087_9_gram4_run0 0 0 0 7 (66564944177027) true = box27087_9_gram4_right := by decide +kernel

private def box27087_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270))).map Grid.toRows)
private def box27087_9_gram5_run0 : Option (Grid 12) := box27087_9_gram5_run0Rows.map Grid.ofRows
private theorem box27087_9_gram5_run0_eq : (box27087_9_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270)) = box27087_9_gram5_run0 := by decide +kernel

private theorem box27087_9_gram5_run : box27087_9_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270) = box27087_9_gram5_run0 :=
  box27087_9_gram5_run0_eq

def box27087_9_gram5 : Tree 12 := .close 10 0xa073a043a372a072703273203210a25321303270
private theorem box27087_9_gram5_checked : box27087_9_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_9_gram5_run (by decide +kernel)

private def box27087_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram4_right.bind (run row27087Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27087_9_gram6_run0 : Option (Grid 12) := box27087_9_gram6_run0Rows.map Grid.ofRows
private theorem box27087_9_gram6_run0_eq : (box27087_9_gram4_right.bind (run row27087Orientation.signs 1 0xa072)) = box27087_9_gram6_run0 := by decide +kernel

private theorem box27087_9_gram6_run : box27087_9_gram4_right.bind (run row27087Orientation.signs 1 0xa072) = box27087_9_gram6_run0 :=
  box27087_9_gram6_run0_eq

private def box27087_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram6_run0 0 0 3 7 (91983619744443) false).map Grid.toRows)
private def box27087_9_gram6_left : Option (Grid 12) := box27087_9_gram6_leftRows.map Grid.ofRows
private theorem box27087_9_gram6_left_eq : splitChild? row27087Orientation.signs box27087_9_gram6_run0 0 0 3 7 (91983619744443) false = box27087_9_gram6_left := by decide +kernel

private def box27087_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram6_run0 0 0 3 7 (91983619744443) true).map Grid.toRows)
private def box27087_9_gram6_right : Option (Grid 12) := box27087_9_gram6_rightRows.map Grid.ofRows
private theorem box27087_9_gram6_right_eq : splitChild? row27087Orientation.signs box27087_9_gram6_run0 0 0 3 7 (91983619744443) true = box27087_9_gram6_right := by decide +kernel

private def box27087_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram6_left.bind (run row27087Orientation.signs 3 0x70a4a0737430))).map Grid.toRows)
private def box27087_9_gram7_run0 : Option (Grid 12) := box27087_9_gram7_run0Rows.map Grid.ofRows
private theorem box27087_9_gram7_run0_eq : (box27087_9_gram6_left.bind (run row27087Orientation.signs 3 0x70a4a0737430)) = box27087_9_gram7_run0 := by decide +kernel

private theorem box27087_9_gram7_run : box27087_9_gram6_left.bind (run row27087Orientation.signs 3 0x70a4a0737430) = box27087_9_gram7_run0 :=
  box27087_9_gram7_run0_eq

def box27087_9_gram7 : Tree 12 := .close 3 0x70a4a0737430
private theorem box27087_9_gram7_checked : box27087_9_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27087_9_gram7_run (by decide +kernel)

private def box27087_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram6_right.bind (run row27087Orientation.signs 6 0x4231321042302130a2533270))).map Grid.toRows)
private def box27087_9_gram8_run0 : Option (Grid 12) := box27087_9_gram8_run0Rows.map Grid.ofRows
private theorem box27087_9_gram8_run0_eq : (box27087_9_gram6_right.bind (run row27087Orientation.signs 6 0x4231321042302130a2533270)) = box27087_9_gram8_run0 := by decide +kernel

private theorem box27087_9_gram8_run : box27087_9_gram6_right.bind (run row27087Orientation.signs 6 0x4231321042302130a2533270) = box27087_9_gram8_run0 :=
  box27087_9_gram8_run0_eq

private def box27087_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram8_run0 0 0 0 7 (88188712834583) false).map Grid.toRows)
private def box27087_9_gram8_left : Option (Grid 12) := box27087_9_gram8_leftRows.map Grid.ofRows
private theorem box27087_9_gram8_left_eq : splitChild? row27087Orientation.signs box27087_9_gram8_run0 0 0 0 7 (88188712834583) false = box27087_9_gram8_left := by decide +kernel

private def box27087_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram8_run0 0 0 0 7 (88188712834583) true).map Grid.toRows)
private def box27087_9_gram8_right : Option (Grid 12) := box27087_9_gram8_rightRows.map Grid.ofRows
private theorem box27087_9_gram8_right_eq : splitChild? row27087Orientation.signs box27087_9_gram8_run0 0 0 0 7 (88188712834583) true = box27087_9_gram8_right := by decide +kernel

private def box27087_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram8_left.bind (run row27087Orientation.signs 9 0x3240321042a774a02130a073a07232707430))).map Grid.toRows)
private def box27087_9_gram9_run0 : Option (Grid 12) := box27087_9_gram9_run0Rows.map Grid.ofRows
private theorem box27087_9_gram9_run0_eq : (box27087_9_gram8_left.bind (run row27087Orientation.signs 9 0x3240321042a774a02130a073a07232707430)) = box27087_9_gram9_run0 := by decide +kernel

private theorem box27087_9_gram9_run : box27087_9_gram8_left.bind (run row27087Orientation.signs 9 0x3240321042a774a02130a073a07232707430) = box27087_9_gram9_run0 :=
  box27087_9_gram9_run0_eq

def box27087_9_gram9 : Tree 12 := .close 9 0x3240321042a774a02130a073a07232707430
private theorem box27087_9_gram9_checked : box27087_9_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27087_9_gram9_run (by decide +kernel)

private def box27087_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram8_right.bind (run row27087Orientation.signs 4 0x742042a774a07430))).map Grid.toRows)
private def box27087_9_gram10_run0 : Option (Grid 12) := box27087_9_gram10_run0Rows.map Grid.ofRows
private theorem box27087_9_gram10_run0_eq : (box27087_9_gram8_right.bind (run row27087Orientation.signs 4 0x742042a774a07430)) = box27087_9_gram10_run0 := by decide +kernel

private theorem box27087_9_gram10_run : box27087_9_gram8_right.bind (run row27087Orientation.signs 4 0x742042a774a07430) = box27087_9_gram10_run0 :=
  box27087_9_gram10_run0_eq

def box27087_9_gram10 : Tree 12 := .close 4 0x742042a774a07430
private theorem box27087_9_gram10_checked : box27087_9_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box27087_9_gram10_run (by decide +kernel)

def box27087_9_gram8 : Tree 12 := .split 6 0x4231321042302130a2533270 0 7 (88188712834583) box27087_9_gram9 box27087_9_gram10
private theorem box27087_9_gram8_checked : box27087_9_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27087_9_gram8_run box27087_9_gram8_left_eq box27087_9_gram8_right_eq box27087_9_gram9_checked box27087_9_gram10_checked

def box27087_9_gram6 : Tree 12 := .split 1 0xa072 3 7 (91983619744443) box27087_9_gram7 box27087_9_gram8
private theorem box27087_9_gram6_checked : box27087_9_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27087_9_gram6_run box27087_9_gram6_left_eq box27087_9_gram6_right_eq box27087_9_gram7_checked box27087_9_gram8_checked

def box27087_9_gram4 : Tree 12 := .split 3 0x321021303270 0 7 (66564944177027) box27087_9_gram5 box27087_9_gram6
private theorem box27087_9_gram4_checked : box27087_9_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_9_gram4_run box27087_9_gram4_left_eq box27087_9_gram4_right_eq box27087_9_gram5_checked box27087_9_gram6_checked

def box27087_9_gram2 : Tree 12 := .split 0 0x0 3 7 (69094882116933) box27087_9_gram3 box27087_9_gram4
private theorem box27087_9_gram2_checked : box27087_9_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_9_gram2_run box27087_9_gram2_left_eq box27087_9_gram2_right_eq box27087_9_gram3_checked box27087_9_gram4_checked

private def box27087_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram1_right.bind (run row27087Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27087_9_gram11_run0 : Option (Grid 12) := box27087_9_gram11_run0Rows.map Grid.ofRows
private theorem box27087_9_gram11_run0_eq : (box27087_9_gram1_right.bind (run row27087Orientation.signs 1 0x9740)) = box27087_9_gram11_run0 := by decide +kernel

private theorem box27087_9_gram11_run : box27087_9_gram1_right.bind (run row27087Orientation.signs 1 0x9740) = box27087_9_gram11_run0 :=
  box27087_9_gram11_run0_eq

private def box27087_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram11_run0 0 0 3 7 (69094882116933) false).map Grid.toRows)
private def box27087_9_gram11_left : Option (Grid 12) := box27087_9_gram11_leftRows.map Grid.ofRows
private theorem box27087_9_gram11_left_eq : splitChild? row27087Orientation.signs box27087_9_gram11_run0 0 0 3 7 (69094882116933) false = box27087_9_gram11_left := by decide +kernel

private def box27087_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram11_run0 0 0 3 7 (69094882116933) true).map Grid.toRows)
private def box27087_9_gram11_right : Option (Grid 12) := box27087_9_gram11_rightRows.map Grid.ofRows
private theorem box27087_9_gram11_right_eq : splitChild? row27087Orientation.signs box27087_9_gram11_run0 0 0 3 7 (69094882116933) true = box27087_9_gram11_right := by decide +kernel

private def box27087_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7))).map Grid.toRows)
private def box27087_9_gram12_run0 : Option (Grid 12) := box27087_9_gram12_run0Rows.map Grid.ofRows
private theorem box27087_9_gram12_run0_eq : (box27087_9_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7)) = box27087_9_gram12_run0 := by decide +kernel

private theorem box27087_9_gram12_run : box27087_9_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7) = box27087_9_gram12_run0 :=
  box27087_9_gram12_run0_eq

def box27087_9_gram12 : Tree 12 := .close 2 0x732032a7
private theorem box27087_9_gram12_checked : box27087_9_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box27087_9_gram12_run (by decide +kernel)

private def box27087_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram11_right.bind (run row27087Orientation.signs 5 0xa2533270a57370917130))).map Grid.toRows)
private def box27087_9_gram13_run0 : Option (Grid 12) := box27087_9_gram13_run0Rows.map Grid.ofRows
private theorem box27087_9_gram13_run0_eq : (box27087_9_gram11_right.bind (run row27087Orientation.signs 5 0xa2533270a57370917130)) = box27087_9_gram13_run0 := by decide +kernel

private theorem box27087_9_gram13_run : box27087_9_gram11_right.bind (run row27087Orientation.signs 5 0xa2533270a57370917130) = box27087_9_gram13_run0 :=
  box27087_9_gram13_run0_eq

private def box27087_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram13_run0 0 0 0 7 (150652851965946) false).map Grid.toRows)
private def box27087_9_gram13_left : Option (Grid 12) := box27087_9_gram13_leftRows.map Grid.ofRows
private theorem box27087_9_gram13_left_eq : splitChild? row27087Orientation.signs box27087_9_gram13_run0 0 0 0 7 (150652851965946) false = box27087_9_gram13_left := by decide +kernel

private def box27087_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram13_run0 0 0 0 7 (150652851965946) true).map Grid.toRows)
private def box27087_9_gram13_right : Option (Grid 12) := box27087_9_gram13_rightRows.map Grid.ofRows
private theorem box27087_9_gram13_right_eq : splitChild? row27087Orientation.signs box27087_9_gram13_run0 0 0 0 7 (150652851965946) true = box27087_9_gram13_right := by decide +kernel

private def box27087_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram13_left.bind (run row27087Orientation.signs 7 0x71a4741071a4a140a130a0727430))).map Grid.toRows)
private def box27087_9_gram14_run0 : Option (Grid 12) := box27087_9_gram14_run0Rows.map Grid.ofRows
private theorem box27087_9_gram14_run0_eq : (box27087_9_gram13_left.bind (run row27087Orientation.signs 7 0x71a4741071a4a140a130a0727430)) = box27087_9_gram14_run0 := by decide +kernel

private theorem box27087_9_gram14_run : box27087_9_gram13_left.bind (run row27087Orientation.signs 7 0x71a4741071a4a140a130a0727430) = box27087_9_gram14_run0 :=
  box27087_9_gram14_run0_eq

def box27087_9_gram14 : Tree 12 := .close 7 0x71a4741071a4a140a130a0727430
private theorem box27087_9_gram14_checked : box27087_9_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box27087_9_gram14_run (by decide +kernel)

private def box27087_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram13_right.bind (run row27087Orientation.signs 32 0x50424231542154904280218082708240324084305420541042a75087a253804385329071423184a0749071902180827032507410508785a380a342738073a053a0725072709197819071327071307410))).map Grid.toRows)
private def box27087_9_gram15_run0 : Option (Grid 12) := box27087_9_gram15_run0Rows.map Grid.ofRows
private theorem box27087_9_gram15_run0_eq : (box27087_9_gram13_right.bind (run row27087Orientation.signs 32 0x50424231542154904280218082708240324084305420541042a75087a253804385329071423184a0749071902180827032507410508785a380a342738073a053a0725072709197819071327071307410)) = box27087_9_gram15_run0 := by decide +kernel

private def box27087_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram15_run0.bind (run row27087Orientation.signs 8 0x50424231542154904280218082708240))).map Grid.toRows)
private def box27087_9_gram15_run32 : Option (Grid 12) := box27087_9_gram15_run32Rows.map Grid.ofRows
private theorem box27087_9_gram15_run32_eq : (box27087_9_gram15_run0.bind (run row27087Orientation.signs 8 0x50424231542154904280218082708240)) = box27087_9_gram15_run32 := by decide +kernel

private theorem box27087_9_gram15_run : box27087_9_gram13_right.bind (run row27087Orientation.signs 40 0x50424231542154904280218082708240324084305420541042a75087a253804385329071423184a0749071902180827032507410508785a380a342738073a053a0725072709197819071327071307410) = box27087_9_gram15_run32 :=
  run_from_eq row27087Orientation.signs 32 8 0x50424231542154904280218082708240324084305420541042a75087a253804385329071423184a0749071902180827032507410508785a380a342738073a053a0725072709197819071327071307410 box27087_9_gram15_run0_eq (box27087_9_gram15_run32_eq)

def box27087_9_gram15 : Tree 12 := .close 40 0x50424231542154904280218082708240324084305420541042a75087a253804385329071423184a0749071902180827032507410508785a380a342738073a053a0725072709197819071327071307410
private theorem box27087_9_gram15_checked : box27087_9_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27087_9_gram15_run (by decide +kernel)

def box27087_9_gram13 : Tree 12 := .split 5 0xa2533270a57370917130 0 7 (150652851965946) box27087_9_gram14 box27087_9_gram15
private theorem box27087_9_gram13_checked : box27087_9_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27087_9_gram13_run box27087_9_gram13_left_eq box27087_9_gram13_right_eq box27087_9_gram14_checked box27087_9_gram15_checked

def box27087_9_gram11 : Tree 12 := .split 1 0x9740 3 7 (69094882116933) box27087_9_gram12 box27087_9_gram13
private theorem box27087_9_gram11_checked : box27087_9_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27087_9_gram11_run box27087_9_gram11_left_eq box27087_9_gram11_right_eq box27087_9_gram12_checked box27087_9_gram13_checked

def box27087_9_gram1 : Tree 12 := .split 0 0x0 0 7 (109812481492140) box27087_9_gram2 box27087_9_gram11
private theorem box27087_9_gram1_checked : box27087_9_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_9_gram1_run box27087_9_gram1_left_eq box27087_9_gram1_right_eq box27087_9_gram2_checked box27087_9_gram11_checked

private def box27087_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram0_right.bind (run row27087Orientation.signs 7 0x924142314210a25321303275a573))).map Grid.toRows)
private def box27087_9_gram16_run0 : Option (Grid 12) := box27087_9_gram16_run0Rows.map Grid.ofRows
private theorem box27087_9_gram16_run0_eq : (box27087_9_gram0_right.bind (run row27087Orientation.signs 7 0x924142314210a25321303275a573)) = box27087_9_gram16_run0 := by decide +kernel

private theorem box27087_9_gram16_run : box27087_9_gram0_right.bind (run row27087Orientation.signs 7 0x924142314210a25321303275a573) = box27087_9_gram16_run0 :=
  box27087_9_gram16_run0_eq

private def box27087_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram16_run0 0 0 0 7 (120883384907811) false).map Grid.toRows)
private def box27087_9_gram16_left : Option (Grid 12) := box27087_9_gram16_leftRows.map Grid.ofRows
private theorem box27087_9_gram16_left_eq : splitChild? row27087Orientation.signs box27087_9_gram16_run0 0 0 0 7 (120883384907811) false = box27087_9_gram16_left := by decide +kernel

private def box27087_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram16_run0 0 0 0 7 (120883384907811) true).map Grid.toRows)
private def box27087_9_gram16_right : Option (Grid 12) := box27087_9_gram16_rightRows.map Grid.ofRows
private theorem box27087_9_gram16_right_eq : splitChild? row27087Orientation.signs box27087_9_gram16_run0 0 0 0 7 (120883384907811) true = box27087_9_gram16_right := by decide +kernel

private def box27087_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram16_left.bind (run row27087Orientation.signs 5 0x21303210327021303210))).map Grid.toRows)
private def box27087_9_gram17_run0 : Option (Grid 12) := box27087_9_gram17_run0Rows.map Grid.ofRows
private theorem box27087_9_gram17_run0_eq : (box27087_9_gram16_left.bind (run row27087Orientation.signs 5 0x21303210327021303210)) = box27087_9_gram17_run0 := by decide +kernel

private theorem box27087_9_gram17_run : box27087_9_gram16_left.bind (run row27087Orientation.signs 5 0x21303210327021303210) = box27087_9_gram17_run0 :=
  box27087_9_gram17_run0_eq

private def box27087_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram17_run0 0 0 0 7 (84788432268857) false).map Grid.toRows)
private def box27087_9_gram17_left : Option (Grid 12) := box27087_9_gram17_leftRows.map Grid.ofRows
private theorem box27087_9_gram17_left_eq : splitChild? row27087Orientation.signs box27087_9_gram17_run0 0 0 0 7 (84788432268857) false = box27087_9_gram17_left := by decide +kernel

private def box27087_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram17_run0 0 0 0 7 (84788432268857) true).map Grid.toRows)
private def box27087_9_gram17_right : Option (Grid 12) := box27087_9_gram17_rightRows.map Grid.ofRows
private theorem box27087_9_gram17_right_eq : splitChild? row27087Orientation.signs box27087_9_gram17_run0 0 0 0 7 (84788432268857) true = box27087_9_gram17_right := by decide +kernel

private def box27087_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram17_left.bind (run row27087Orientation.signs 5 0x31203270703232703210))).map Grid.toRows)
private def box27087_9_gram18_run0 : Option (Grid 12) := box27087_9_gram18_run0Rows.map Grid.ofRows
private theorem box27087_9_gram18_run0_eq : (box27087_9_gram17_left.bind (run row27087Orientation.signs 5 0x31203270703232703210)) = box27087_9_gram18_run0 := by decide +kernel

private theorem box27087_9_gram18_run : box27087_9_gram17_left.bind (run row27087Orientation.signs 5 0x31203270703232703210) = box27087_9_gram18_run0 :=
  box27087_9_gram18_run0_eq

def box27087_9_gram18 : Tree 12 := .close 5 0x31203270703232703210
private theorem box27087_9_gram18_checked : box27087_9_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27087_9_gram18_run (by decide +kernel)

private def box27087_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram17_right.bind (run row27087Orientation.signs 13 0x32102130632032106052a130213050a3a0723270974073407430))).map Grid.toRows)
private def box27087_9_gram19_run0 : Option (Grid 12) := box27087_9_gram19_run0Rows.map Grid.ofRows
private theorem box27087_9_gram19_run0_eq : (box27087_9_gram17_right.bind (run row27087Orientation.signs 13 0x32102130632032106052a130213050a3a0723270974073407430)) = box27087_9_gram19_run0 := by decide +kernel

private theorem box27087_9_gram19_run : box27087_9_gram17_right.bind (run row27087Orientation.signs 13 0x32102130632032106052a130213050a3a0723270974073407430) = box27087_9_gram19_run0 :=
  box27087_9_gram19_run0_eq

private def box27087_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram19_run0 0 0 3 7 (137737471139021) false).map Grid.toRows)
private def box27087_9_gram19_left : Option (Grid 12) := box27087_9_gram19_leftRows.map Grid.ofRows
private theorem box27087_9_gram19_left_eq : splitChild? row27087Orientation.signs box27087_9_gram19_run0 0 0 3 7 (137737471139021) false = box27087_9_gram19_left := by decide +kernel

private def box27087_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram19_run0 0 0 3 7 (137737471139021) true).map Grid.toRows)
private def box27087_9_gram19_right : Option (Grid 12) := box27087_9_gram19_rightRows.map Grid.ofRows
private theorem box27087_9_gram19_right_eq : splitChild? row27087Orientation.signs box27087_9_gram19_run0 0 0 3 7 (137737471139021) true = box27087_9_gram19_right := by decide +kernel

private def box27087_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram19_left.bind (run row27087Orientation.signs 7 0xa0418620a17482738073a1407130))).map Grid.toRows)
private def box27087_9_gram20_run0 : Option (Grid 12) := box27087_9_gram20_run0Rows.map Grid.ofRows
private theorem box27087_9_gram20_run0_eq : (box27087_9_gram19_left.bind (run row27087Orientation.signs 7 0xa0418620a17482738073a1407130)) = box27087_9_gram20_run0 := by decide +kernel

private theorem box27087_9_gram20_run : box27087_9_gram19_left.bind (run row27087Orientation.signs 7 0xa0418620a17482738073a1407130) = box27087_9_gram20_run0 :=
  box27087_9_gram20_run0_eq

private def box27087_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram20_run0 0 0 0 7 (102835908588334) false).map Grid.toRows)
private def box27087_9_gram20_left : Option (Grid 12) := box27087_9_gram20_leftRows.map Grid.ofRows
private theorem box27087_9_gram20_left_eq : splitChild? row27087Orientation.signs box27087_9_gram20_run0 0 0 0 7 (102835908588334) false = box27087_9_gram20_left := by decide +kernel

private def box27087_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram20_run0 0 0 0 7 (102835908588334) true).map Grid.toRows)
private def box27087_9_gram20_right : Option (Grid 12) := box27087_9_gram20_rightRows.map Grid.ofRows
private theorem box27087_9_gram20_right_eq : splitChild? row27087Orientation.signs box27087_9_gram20_run0 0 0 0 7 (102835908588334) true = box27087_9_gram20_right := by decide +kernel

private def box27087_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram20_left.bind (run row27087Orientation.signs 27 0x81628691962186212130321061a8814392819671862176218470a1408430213061a88273807376538143a07297818470327074307130))).map Grid.toRows)
private def box27087_9_gram21_run0 : Option (Grid 12) := box27087_9_gram21_run0Rows.map Grid.ofRows
private theorem box27087_9_gram21_run0_eq : (box27087_9_gram20_left.bind (run row27087Orientation.signs 27 0x81628691962186212130321061a8814392819671862176218470a1408430213061a88273807376538143a07297818470327074307130)) = box27087_9_gram21_run0 := by decide +kernel

private theorem box27087_9_gram21_run : box27087_9_gram20_left.bind (run row27087Orientation.signs 27 0x81628691962186212130321061a8814392819671862176218470a1408430213061a88273807376538143a07297818470327074307130) = box27087_9_gram21_run0 :=
  box27087_9_gram21_run0_eq

def box27087_9_gram21 : Tree 12 := .close 27 0x81628691962186212130321061a8814392819671862176218470a1408430213061a88273807376538143a07297818470327074307130
private theorem box27087_9_gram21_checked : box27087_9_gram21.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box27087_9_gram21_run (by decide +kernel)

private def box27087_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram20_right.bind (run row27087Orientation.signs 24 0x60a4647260727691978164a861a88143a041862184a0a1402130862061a842a7a174a072607274a08470427032707130))).map Grid.toRows)
private def box27087_9_gram22_run0 : Option (Grid 12) := box27087_9_gram22_run0Rows.map Grid.ofRows
private theorem box27087_9_gram22_run0_eq : (box27087_9_gram20_right.bind (run row27087Orientation.signs 24 0x60a4647260727691978164a861a88143a041862184a0a1402130862061a842a7a174a072607274a08470427032707130)) = box27087_9_gram22_run0 := by decide +kernel

private theorem box27087_9_gram22_run : box27087_9_gram20_right.bind (run row27087Orientation.signs 24 0x60a4647260727691978164a861a88143a041862184a0a1402130862061a842a7a174a072607274a08470427032707130) = box27087_9_gram22_run0 :=
  box27087_9_gram22_run0_eq

def box27087_9_gram22 : Tree 12 := .close 24 0x60a4647260727691978164a861a88143a041862184a0a1402130862061a842a7a174a072607274a08470427032707130
private theorem box27087_9_gram22_checked : box27087_9_gram22.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box27087_9_gram22_run (by decide +kernel)

def box27087_9_gram20 : Tree 12 := .split 7 0xa0418620a17482738073a1407130 0 7 (102835908588334) box27087_9_gram21 box27087_9_gram22
private theorem box27087_9_gram20_checked : box27087_9_gram20.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box27087_9_gram20_run box27087_9_gram20_left_eq box27087_9_gram20_right_eq box27087_9_gram21_checked box27087_9_gram22_checked

private def box27087_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram19_right.bind (run row27087Orientation.signs 24 0x9162615292819671927176217130213061a73275917465a3a57382735273765370435372635297813270a14074307130))).map Grid.toRows)
private def box27087_9_gram23_run0 : Option (Grid 12) := box27087_9_gram23_run0Rows.map Grid.ofRows
private theorem box27087_9_gram23_run0_eq : (box27087_9_gram19_right.bind (run row27087Orientation.signs 24 0x9162615292819671927176217130213061a73275917465a3a57382735273765370435372635297813270a14074307130)) = box27087_9_gram23_run0 := by decide +kernel

private theorem box27087_9_gram23_run : box27087_9_gram19_right.bind (run row27087Orientation.signs 24 0x9162615292819671927176217130213061a73275917465a3a57382735273765370435372635297813270a14074307130) = box27087_9_gram23_run0 :=
  box27087_9_gram23_run0_eq

def box27087_9_gram23 : Tree 12 := .close 24 0x9162615292819671927176217130213061a73275917465a3a57382735273765370435372635297813270a14074307130
private theorem box27087_9_gram23_checked : box27087_9_gram23.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box27087_9_gram23_run (by decide +kernel)

def box27087_9_gram19 : Tree 12 := .split 13 0x32102130632032106052a130213050a3a0723270974073407430 3 7 (137737471139021) box27087_9_gram20 box27087_9_gram23
private theorem box27087_9_gram19_checked : box27087_9_gram19.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box27087_9_gram19_run box27087_9_gram19_left_eq box27087_9_gram19_right_eq box27087_9_gram20_checked box27087_9_gram23_checked

def box27087_9_gram17 : Tree 12 := .split 5 0x21303210327021303210 0 7 (84788432268857) box27087_9_gram18 box27087_9_gram19
private theorem box27087_9_gram17_checked : box27087_9_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box27087_9_gram17_run box27087_9_gram17_left_eq box27087_9_gram17_right_eq box27087_9_gram18_checked box27087_9_gram19_checked

private def box27087_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram16_right.bind (run row27087Orientation.signs 2 0x60727091))).map Grid.toRows)
private def box27087_9_gram24_run0 : Option (Grid 12) := box27087_9_gram24_run0Rows.map Grid.ofRows
private theorem box27087_9_gram24_run0_eq : (box27087_9_gram16_right.bind (run row27087Orientation.signs 2 0x60727091)) = box27087_9_gram24_run0 := by decide +kernel

private theorem box27087_9_gram24_run : box27087_9_gram16_right.bind (run row27087Orientation.signs 2 0x60727091) = box27087_9_gram24_run0 :=
  box27087_9_gram24_run0_eq

private def box27087_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram24_run0 0 0 0 7 (155042110639708) false).map Grid.toRows)
private def box27087_9_gram24_left : Option (Grid 12) := box27087_9_gram24_leftRows.map Grid.ofRows
private theorem box27087_9_gram24_left_eq : splitChild? row27087Orientation.signs box27087_9_gram24_run0 0 0 0 7 (155042110639708) false = box27087_9_gram24_left := by decide +kernel

private def box27087_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram24_run0 0 0 0 7 (155042110639708) true).map Grid.toRows)
private def box27087_9_gram24_right : Option (Grid 12) := box27087_9_gram24_rightRows.map Grid.ofRows
private theorem box27087_9_gram24_right_eq : splitChild? row27087Orientation.signs box27087_9_gram24_run0 0 0 0 7 (155042110639708) true = box27087_9_gram24_right := by decide +kernel

private def box27087_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram24_left.bind (run row27087Orientation.signs 22 0xa25380436052a571a04184a03210a174804384a074a054a1a041a140a1305087a17480a350a3a07274307130))).map Grid.toRows)
private def box27087_9_gram25_run0 : Option (Grid 12) := box27087_9_gram25_run0Rows.map Grid.ofRows
private theorem box27087_9_gram25_run0_eq : (box27087_9_gram24_left.bind (run row27087Orientation.signs 22 0xa25380436052a571a04184a03210a174804384a074a054a1a041a140a1305087a17480a350a3a07274307130)) = box27087_9_gram25_run0 := by decide +kernel

private theorem box27087_9_gram25_run : box27087_9_gram24_left.bind (run row27087Orientation.signs 22 0xa25380436052a571a04184a03210a174804384a074a054a1a041a140a1305087a17480a350a3a07274307130) = box27087_9_gram25_run0 :=
  box27087_9_gram25_run0_eq

private def box27087_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram25_run0 0 0 3 7 (141129476424577) false).map Grid.toRows)
private def box27087_9_gram25_left : Option (Grid 12) := box27087_9_gram25_leftRows.map Grid.ofRows
private theorem box27087_9_gram25_left_eq : splitChild? row27087Orientation.signs box27087_9_gram25_run0 0 0 3 7 (141129476424577) false = box27087_9_gram25_left := by decide +kernel

private def box27087_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_9_gram25_run0 0 0 3 7 (141129476424577) true).map Grid.toRows)
private def box27087_9_gram25_right : Option (Grid 12) := box27087_9_gram25_rightRows.map Grid.ofRows
private theorem box27087_9_gram25_right_eq : splitChild? row27087Orientation.signs box27087_9_gram25_run0 0 0 3 7 (141129476424577) true = box27087_9_gram25_right := by decide +kernel

private def box27087_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram25_left.bind (run row27087Orientation.signs 32 0x60a46472607276919781647176212180827061a842a781438043862184a074a0218082704270862061a7827376538143804360525341a041504184a054a06350a1408430632054105087a17465a380738043a0726052a571504184a074a054a03270a1406320))).map Grid.toRows)
private def box27087_9_gram26_run0 : Option (Grid 12) := box27087_9_gram26_run0Rows.map Grid.ofRows
private theorem box27087_9_gram26_run0_eq : (box27087_9_gram25_left.bind (run row27087Orientation.signs 32 0x60a46472607276919781647176212180827061a842a781438043862184a074a0218082704270862061a7827376538143804360525341a041504184a054a06350a1408430632054105087a17465a380738043a0726052a571504184a074a054a03270a1406320)) = box27087_9_gram26_run0 := by decide +kernel

private def box27087_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram26_run0.bind (run row27087Orientation.signs 19 0x60a46472607276919781647176212180827061a842a781438043862184a074a0218082704270))).map Grid.toRows)
private def box27087_9_gram26_run32 : Option (Grid 12) := box27087_9_gram26_run32Rows.map Grid.ofRows
private theorem box27087_9_gram26_run32_eq : (box27087_9_gram26_run0.bind (run row27087Orientation.signs 19 0x60a46472607276919781647176212180827061a842a781438043862184a074a0218082704270)) = box27087_9_gram26_run32 := by decide +kernel

private theorem box27087_9_gram26_run : box27087_9_gram25_left.bind (run row27087Orientation.signs 51 0x60a46472607276919781647176212180827061a842a781438043862184a074a0218082704270862061a7827376538143804360525341a041504184a054a06350a1408430632054105087a17465a380738043a0726052a571504184a074a054a03270a1406320) = box27087_9_gram26_run32 :=
  run_from_eq row27087Orientation.signs 32 19 0x60a46472607276919781647176212180827061a842a781438043862184a074a0218082704270862061a7827376538143804360525341a041504184a054a06350a1408430632054105087a17465a380738043a0726052a571504184a074a054a03270a1406320 box27087_9_gram26_run0_eq (box27087_9_gram26_run32_eq)

def box27087_9_gram26 : Tree 12 := .close 51 0x60a46472607276919781647176212180827061a842a781438043862184a074a0218082704270862061a7827376538143804360525341a041504184a054a06350a1408430632054105087a17465a380738043a0726052a571504184a074a054a03270a1406320
private theorem box27087_9_gram26_checked : box27087_9_gram26.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27087_9_gram26_run (by decide +kernel)

private def box27087_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram25_right.bind (run row27087Orientation.signs 2 0xa065a573))).map Grid.toRows)
private def box27087_9_gram27_run0 : Option (Grid 12) := box27087_9_gram27_run0Rows.map Grid.ofRows
private theorem box27087_9_gram27_run0_eq : (box27087_9_gram25_right.bind (run row27087Orientation.signs 2 0xa065a573)) = box27087_9_gram27_run0 := by decide +kernel

private theorem box27087_9_gram27_run : box27087_9_gram25_right.bind (run row27087Orientation.signs 2 0xa065a573) = box27087_9_gram27_run0 :=
  box27087_9_gram27_run0_eq

def box27087_9_gram27 : Tree 12 := .close 2 0xa065a573
private theorem box27087_9_gram27_checked : box27087_9_gram27.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box27087_9_gram27_run (by decide +kernel)

def box27087_9_gram25 : Tree 12 := .split 22 0xa25380436052a571a04184a03210a174804384a074a054a1a041a140a1305087a17480a350a3a07274307130 3 7 (141129476424577) box27087_9_gram26 box27087_9_gram27
private theorem box27087_9_gram25_checked : box27087_9_gram25.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box27087_9_gram25_run box27087_9_gram25_left_eq box27087_9_gram25_right_eq box27087_9_gram26_checked box27087_9_gram27_checked

private def box27087_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_9_gram24_right.bind (run row27087Orientation.signs 7 0x421042a721a7a174743171307410))).map Grid.toRows)
private def box27087_9_gram28_run0 : Option (Grid 12) := box27087_9_gram28_run0Rows.map Grid.ofRows
private theorem box27087_9_gram28_run0_eq : (box27087_9_gram24_right.bind (run row27087Orientation.signs 7 0x421042a721a7a174743171307410)) = box27087_9_gram28_run0 := by decide +kernel

private theorem box27087_9_gram28_run : box27087_9_gram24_right.bind (run row27087Orientation.signs 7 0x421042a721a7a174743171307410) = box27087_9_gram28_run0 :=
  box27087_9_gram28_run0_eq

def box27087_9_gram28 : Tree 12 := .close 7 0x421042a721a7a174743171307410
private theorem box27087_9_gram28_checked : box27087_9_gram28.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box27087_9_gram28_run (by decide +kernel)

def box27087_9_gram24 : Tree 12 := .split 2 0x60727091 0 7 (155042110639708) box27087_9_gram25 box27087_9_gram28
private theorem box27087_9_gram24_checked : box27087_9_gram24.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box27087_9_gram24_run box27087_9_gram24_left_eq box27087_9_gram24_right_eq box27087_9_gram25_checked box27087_9_gram28_checked

def box27087_9_gram16 : Tree 12 := .split 7 0x924142314210a25321303275a573 0 7 (120883384907811) box27087_9_gram17 box27087_9_gram24
private theorem box27087_9_gram16_checked : box27087_9_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_9_gram16_run box27087_9_gram16_left_eq box27087_9_gram16_right_eq box27087_9_gram17_checked box27087_9_gram24_checked

def box27087_9_gram0 : Tree 12 := .split 7 0xa2533210a0436152827190412150 3 7 (114872357371953) box27087_9_gram1 box27087_9_gram16
private theorem box27087_9_gram0_checked : box27087_9_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_9_start = true :=
  Tree.checkToFrom_split_eq box27087_9_gram0_run box27087_9_gram0_left_eq box27087_9_gram0_right_eq box27087_9_gram1_checked box27087_9_gram16_checked

def box27087_9 : CoherenceTree 12 := .box box27087_9_gram0

theorem box27087_9_checked : box27087_9.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27087_9_gram0)
    box27087_9_start_eq box27087_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
