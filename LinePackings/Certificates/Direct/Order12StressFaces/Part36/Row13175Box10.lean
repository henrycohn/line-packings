module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box13175_10_start : Option (Grid 12) := box13175_10_startRows.map Grid.ofRows
private theorem box13175_10_start_eq : (some (angleStart row13175Pattern row13175Cuts (207482242207841, 207851678114774))) = box13175_10_start := by decide +kernel

private def box13175_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_start.bind (run row13175Orientation.signs 6 0x9083213043b993b853b83270))).map Grid.toRows)
private def box13175_10_gram0_run0 : Option (Grid 12) := box13175_10_gram0_run0Rows.map Grid.ofRows
private theorem box13175_10_gram0_run0_eq : (box13175_10_start.bind (run row13175Orientation.signs 6 0x9083213043b993b853b83270)) = box13175_10_gram0_run0 := by decide +kernel

private theorem box13175_10_gram0_run : box13175_10_start.bind (run row13175Orientation.signs 6 0x9083213043b993b853b83270) = box13175_10_gram0_run0 :=
  box13175_10_gram0_run0_eq

private def box13175_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram0_run0 0 0 4 7 (-118752267276336) false).map Grid.toRows)
private def box13175_10_gram0_left : Option (Grid 12) := box13175_10_gram0_leftRows.map Grid.ofRows
private theorem box13175_10_gram0_left_eq : splitChild? row13175Orientation.signs box13175_10_gram0_run0 0 0 4 7 (-118752267276336) false = box13175_10_gram0_left := by decide +kernel

private def box13175_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram0_run0 0 0 4 7 (-118752267276336) true).map Grid.toRows)
private def box13175_10_gram0_right : Option (Grid 12) := box13175_10_gram0_rightRows.map Grid.ofRows
private theorem box13175_10_gram0_right_eq : splitChild? row13175Orientation.signs box13175_10_gram0_run0 0 0 4 7 (-118752267276336) true = box13175_10_gram0_right := by decide +kernel

private def box13175_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7))).map Grid.toRows)
private def box13175_10_gram1_run0 : Option (Grid 12) := box13175_10_gram1_run0Rows.map Grid.ofRows
private theorem box13175_10_gram1_run0_eq : (box13175_10_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7)) = box13175_10_gram1_run0 := by decide +kernel

private theorem box13175_10_gram1_run : box13175_10_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7) = box13175_10_gram1_run0 :=
  box13175_10_gram1_run0_eq

def box13175_10_gram1 : Tree 12 := .close 5 0x75b474b554b774b554b7
private theorem box13175_10_gram1_checked : box13175_10_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_10_gram1_run (by decide +kernel)

private def box13175_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram0_right.bind (run row13175Orientation.signs 8 0x74a554b774a5ba7454b774a554b774a5))).map Grid.toRows)
private def box13175_10_gram2_run0 : Option (Grid 12) := box13175_10_gram2_run0Rows.map Grid.ofRows
private theorem box13175_10_gram2_run0_eq : (box13175_10_gram0_right.bind (run row13175Orientation.signs 8 0x74a554b774a5ba7454b774a554b774a5)) = box13175_10_gram2_run0 := by decide +kernel

private theorem box13175_10_gram2_run : box13175_10_gram0_right.bind (run row13175Orientation.signs 8 0x74a554b774a5ba7454b774a554b774a5) = box13175_10_gram2_run0 :=
  box13175_10_gram2_run0_eq

private def box13175_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram2_run0 0 0 3 4 (92444143229296) false).map Grid.toRows)
private def box13175_10_gram2_left : Option (Grid 12) := box13175_10_gram2_leftRows.map Grid.ofRows
private theorem box13175_10_gram2_left_eq : splitChild? row13175Orientation.signs box13175_10_gram2_run0 0 0 3 4 (92444143229296) false = box13175_10_gram2_left := by decide +kernel

private def box13175_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram2_run0 0 0 3 4 (92444143229296) true).map Grid.toRows)
private def box13175_10_gram2_right : Option (Grid 12) := box13175_10_gram2_rightRows.map Grid.ofRows
private theorem box13175_10_gram2_right_eq : splitChild? row13175Orientation.signs box13175_10_gram2_run0 0 0 3 4 (92444143229296) true = box13175_10_gram2_right := by decide +kernel

private def box13175_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram2_left.bind (run row13175Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13175_10_gram3_run0 : Option (Grid 12) := box13175_10_gram3_run0Rows.map Grid.ofRows
private theorem box13175_10_gram3_run0_eq : (box13175_10_gram2_left.bind (run row13175Orientation.signs 1 0x4031)) = box13175_10_gram3_run0 := by decide +kernel

private theorem box13175_10_gram3_run : box13175_10_gram2_left.bind (run row13175Orientation.signs 1 0x4031) = box13175_10_gram3_run0 :=
  box13175_10_gram3_run0_eq

private def box13175_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram3_run0 0 0 4 7 (-81296055780580) false).map Grid.toRows)
private def box13175_10_gram3_left : Option (Grid 12) := box13175_10_gram3_leftRows.map Grid.ofRows
private theorem box13175_10_gram3_left_eq : splitChild? row13175Orientation.signs box13175_10_gram3_run0 0 0 4 7 (-81296055780580) false = box13175_10_gram3_left := by decide +kernel

private def box13175_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram3_run0 0 0 4 7 (-81296055780580) true).map Grid.toRows)
private def box13175_10_gram3_right : Option (Grid 12) := box13175_10_gram3_rightRows.map Grid.ofRows
private theorem box13175_10_gram3_right_eq : splitChild? row13175Orientation.signs box13175_10_gram3_run0 0 0 4 7 (-81296055780580) true = box13175_10_gram3_right := by decide +kernel

private def box13175_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram3_left.bind (run row13175Orientation.signs 2 0xb05454b7))).map Grid.toRows)
private def box13175_10_gram4_run0 : Option (Grid 12) := box13175_10_gram4_run0Rows.map Grid.ofRows
private theorem box13175_10_gram4_run0_eq : (box13175_10_gram3_left.bind (run row13175Orientation.signs 2 0xb05454b7)) = box13175_10_gram4_run0 := by decide +kernel

private theorem box13175_10_gram4_run : box13175_10_gram3_left.bind (run row13175Orientation.signs 2 0xb05454b7) = box13175_10_gram4_run0 :=
  box13175_10_gram4_run0_eq

private def box13175_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram4_run0 0 0 3 4 (58424931046773) false).map Grid.toRows)
private def box13175_10_gram4_left : Option (Grid 12) := box13175_10_gram4_leftRows.map Grid.ofRows
private theorem box13175_10_gram4_left_eq : splitChild? row13175Orientation.signs box13175_10_gram4_run0 0 0 3 4 (58424931046773) false = box13175_10_gram4_left := by decide +kernel

private def box13175_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram4_run0 0 0 3 4 (58424931046773) true).map Grid.toRows)
private def box13175_10_gram4_right : Option (Grid 12) := box13175_10_gram4_rightRows.map Grid.ofRows
private theorem box13175_10_gram4_right_eq : splitChild? row13175Orientation.signs box13175_10_gram4_run0 0 0 3 4 (58424931046773) true = box13175_10_gram4_right := by decide +kernel

private def box13175_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram4_left.bind (run row13175Orientation.signs 4 0xb183814384b34031))).map Grid.toRows)
private def box13175_10_gram5_run0 : Option (Grid 12) := box13175_10_gram5_run0Rows.map Grid.ofRows
private theorem box13175_10_gram5_run0_eq : (box13175_10_gram4_left.bind (run row13175Orientation.signs 4 0xb183814384b34031)) = box13175_10_gram5_run0 := by decide +kernel

private theorem box13175_10_gram5_run : box13175_10_gram4_left.bind (run row13175Orientation.signs 4 0xb183814384b34031) = box13175_10_gram5_run0 :=
  box13175_10_gram5_run0_eq

private def box13175_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram5_run0 0 0 4 7 (-100024161528458) false).map Grid.toRows)
private def box13175_10_gram5_left : Option (Grid 12) := box13175_10_gram5_leftRows.map Grid.ofRows
private theorem box13175_10_gram5_left_eq : splitChild? row13175Orientation.signs box13175_10_gram5_run0 0 0 4 7 (-100024161528458) false = box13175_10_gram5_left := by decide +kernel

private def box13175_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram5_run0 0 0 4 7 (-100024161528458) true).map Grid.toRows)
private def box13175_10_gram5_right : Option (Grid 12) := box13175_10_gram5_rightRows.map Grid.ofRows
private theorem box13175_10_gram5_right_eq : splitChild? row13175Orientation.signs box13175_10_gram5_run0 0 0 4 7 (-100024161528458) true = box13175_10_gram5_right := by decide +kernel

private def box13175_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram5_left.bind (run row13175Orientation.signs 32 0x934242512130321042b954b7b2973297219792a674b5b9a4ba74a9745174974392439143a25142513270217093b8a5b754b774b5a1b4b9a4ba74a974b1745174a9b3b9439743704393b854b7b3a774b5a3b4ba7454b7b3a774b597a4a3547054a9b3b943504393b8a5b754b7b3a7a3b451b4ba745374))).map Grid.toRows)
private def box13175_10_gram6_run0 : Option (Grid 12) := box13175_10_gram6_run0Rows.map Grid.ofRows
private theorem box13175_10_gram6_run0_eq : (box13175_10_gram5_left.bind (run row13175Orientation.signs 32 0x934242512130321042b954b7b2973297219792a674b5b9a4ba74a9745174974392439143a25142513270217093b8a5b754b774b5a1b4b9a4ba74a974b1745174a9b3b9439743704393b854b7b3a774b5a3b4ba7454b7b3a774b597a4a3547054a9b3b943504393b8a5b754b7b3a7a3b451b4ba745374)) = box13175_10_gram6_run0 := by decide +kernel

private def box13175_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram6_run0.bind (run row13175Orientation.signs 27 0x934242512130321042b954b7b2973297219792a674b5b9a4ba74a9745174974392439143a25142513270217093b8a5b754b774b5a1b4))).map Grid.toRows)
private def box13175_10_gram6_run32 : Option (Grid 12) := box13175_10_gram6_run32Rows.map Grid.ofRows
private theorem box13175_10_gram6_run32_eq : (box13175_10_gram6_run0.bind (run row13175Orientation.signs 27 0x934242512130321042b954b7b2973297219792a674b5b9a4ba74a9745174974392439143a25142513270217093b8a5b754b774b5a1b4)) = box13175_10_gram6_run32 := by decide +kernel

private theorem box13175_10_gram6_run : box13175_10_gram5_left.bind (run row13175Orientation.signs 59 0x934242512130321042b954b7b2973297219792a674b5b9a4ba74a9745174974392439143a25142513270217093b8a5b754b774b5a1b4b9a4ba74a974b1745174a9b3b9439743704393b854b7b3a774b5a3b4ba7454b7b3a774b597a4a3547054a9b3b943504393b8a5b754b7b3a7a3b451b4ba745374) = box13175_10_gram6_run32 :=
  run_from_eq row13175Orientation.signs 32 27 0x934242512130321042b954b7b2973297219792a674b5b9a4ba74a9745174974392439143a25142513270217093b8a5b754b774b5a1b4b9a4ba74a974b1745174a9b3b9439743704393b854b7b3a774b5a3b4ba7454b7b3a774b597a4a3547054a9b3b943504393b8a5b754b7b3a7a3b451b4ba745374 box13175_10_gram6_run0_eq (box13175_10_gram6_run32_eq)

def box13175_10_gram6 : Tree 12 := .close 59 0x934242512130321042b954b7b2973297219792a674b5b9a4ba74a9745174974392439143a25142513270217093b8a5b754b774b5a1b4b9a4ba74a974b1745174a9b3b9439743704393b854b7b3a774b5a3b4ba7454b7b3a774b597a4a3547054a9b3b943504393b8a5b754b7b3a7a3b451b4ba745374
private theorem box13175_10_gram6_checked : box13175_10_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box13175_10_gram6_run (by decide +kernel)

private def box13175_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram5_right.bind (run row13175Orientation.signs 11 0x42a55174a5b754b797b4a1b451b4ba745374b1747054))).map Grid.toRows)
private def box13175_10_gram7_run0 : Option (Grid 12) := box13175_10_gram7_run0Rows.map Grid.ofRows
private theorem box13175_10_gram7_run0_eq : (box13175_10_gram5_right.bind (run row13175Orientation.signs 11 0x42a55174a5b754b797b4a1b451b4ba745374b1747054)) = box13175_10_gram7_run0 := by decide +kernel

private theorem box13175_10_gram7_run : box13175_10_gram5_right.bind (run row13175Orientation.signs 11 0x42a55174a5b754b797b4a1b451b4ba745374b1747054) = box13175_10_gram7_run0 :=
  box13175_10_gram7_run0_eq

private def box13175_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram7_run0 0 0 3 4 (41415324955511) false).map Grid.toRows)
private def box13175_10_gram7_left : Option (Grid 12) := box13175_10_gram7_leftRows.map Grid.ofRows
private theorem box13175_10_gram7_left_eq : splitChild? row13175Orientation.signs box13175_10_gram7_run0 0 0 3 4 (41415324955511) false = box13175_10_gram7_left := by decide +kernel

private def box13175_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram7_run0 0 0 3 4 (41415324955511) true).map Grid.toRows)
private def box13175_10_gram7_right : Option (Grid 12) := box13175_10_gram7_rightRows.map Grid.ofRows
private theorem box13175_10_gram7_right_eq : splitChild? row13175Orientation.signs box13175_10_gram7_run0 0 0 3 4 (41415324955511) true = box13175_10_gram7_right := by decide +kernel

private def box13175_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram7_left.bind (run row13175Orientation.signs 29 0x321032b993b8b3a7219792a6a9859785b875a875a354b254a8738753b943974395439143a2514251217093b85374a354a154b943514370434031))).map Grid.toRows)
private def box13175_10_gram8_run0 : Option (Grid 12) := box13175_10_gram8_run0Rows.map Grid.ofRows
private theorem box13175_10_gram8_run0_eq : (box13175_10_gram7_left.bind (run row13175Orientation.signs 29 0x321032b993b8b3a7219792a6a9859785b875a875a354b254a8738753b943974395439143a2514251217093b85374a354a154b943514370434031)) = box13175_10_gram8_run0 := by decide +kernel

private theorem box13175_10_gram8_run : box13175_10_gram7_left.bind (run row13175Orientation.signs 29 0x321032b993b8b3a7219792a6a9859785b875a875a354b254a8738753b943974395439143a2514251217093b85374a354a154b943514370434031) = box13175_10_gram8_run0 :=
  box13175_10_gram8_run0_eq

def box13175_10_gram8 : Tree 12 := .close 29 0x321032b993b8b3a7219792a6a9859785b875a875a354b254a8738753b943974395439143a2514251217093b85374a354a154b943514370434031
private theorem box13175_10_gram8_checked : box13175_10_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box13175_10_gram8_run (by decide +kernel)

private def box13175_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram7_right.bind (run row13175Orientation.signs 25 0x321032b993b8219792a6b875b2548753b94397439143a25142702170a940b3a7a354a05471435143904370435043a0414031))).map Grid.toRows)
private def box13175_10_gram9_run0 : Option (Grid 12) := box13175_10_gram9_run0Rows.map Grid.ofRows
private theorem box13175_10_gram9_run0_eq : (box13175_10_gram7_right.bind (run row13175Orientation.signs 25 0x321032b993b8219792a6b875b2548753b94397439143a25142702170a940b3a7a354a05471435143904370435043a0414031)) = box13175_10_gram9_run0 := by decide +kernel

private theorem box13175_10_gram9_run : box13175_10_gram7_right.bind (run row13175Orientation.signs 25 0x321032b993b8219792a6b875b2548753b94397439143a25142702170a940b3a7a354a05471435143904370435043a0414031) = box13175_10_gram9_run0 :=
  box13175_10_gram9_run0_eq

def box13175_10_gram9 : Tree 12 := .close 25 0x321032b993b8219792a6b875b2548753b94397439143a25142702170a940b3a7a354a05471435143904370435043a0414031
private theorem box13175_10_gram9_checked : box13175_10_gram9.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box13175_10_gram9_run (by decide +kernel)

def box13175_10_gram7 : Tree 12 := .split 11 0x42a55174a5b754b797b4a1b451b4ba745374b1747054 3 4 (41415324955511) box13175_10_gram8 box13175_10_gram9
private theorem box13175_10_gram7_checked : box13175_10_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box13175_10_gram7_run box13175_10_gram7_left_eq box13175_10_gram7_right_eq box13175_10_gram8_checked box13175_10_gram9_checked

def box13175_10_gram5 : Tree 12 := .split 4 0xb183814384b34031 4 7 (-100024161528458) box13175_10_gram6 box13175_10_gram7
private theorem box13175_10_gram5_checked : box13175_10_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box13175_10_gram5_run box13175_10_gram5_left_eq box13175_10_gram5_right_eq box13175_10_gram6_checked box13175_10_gram7_checked

private def box13175_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram4_right.bind (run row13175Orientation.signs 10 0xa94051404210a0547054914390435043a0414031))).map Grid.toRows)
private def box13175_10_gram10_run0 : Option (Grid 12) := box13175_10_gram10_run0Rows.map Grid.ofRows
private theorem box13175_10_gram10_run0_eq : (box13175_10_gram4_right.bind (run row13175Orientation.signs 10 0xa94051404210a0547054914390435043a0414031)) = box13175_10_gram10_run0 := by decide +kernel

private theorem box13175_10_gram10_run : box13175_10_gram4_right.bind (run row13175Orientation.signs 10 0xa94051404210a0547054914390435043a0414031) = box13175_10_gram10_run0 :=
  box13175_10_gram10_run0_eq

private def box13175_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram10_run0 0 0 4 7 (-100024161528458) false).map Grid.toRows)
private def box13175_10_gram10_left : Option (Grid 12) := box13175_10_gram10_leftRows.map Grid.ofRows
private theorem box13175_10_gram10_left_eq : splitChild? row13175Orientation.signs box13175_10_gram10_run0 0 0 4 7 (-100024161528458) false = box13175_10_gram10_left := by decide +kernel

private def box13175_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram10_run0 0 0 4 7 (-100024161528458) true).map Grid.toRows)
private def box13175_10_gram10_right : Option (Grid 12) := box13175_10_gram10_rightRows.map Grid.ofRows
private theorem box13175_10_gram10_right_eq : splitChild? row13175Orientation.signs box13175_10_gram10_run0 0 0 4 7 (-100024161528458) true = box13175_10_gram10_right := by decide +kernel

private def box13175_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram10_left.bind (run row13175Orientation.signs 32 0xa542423121303210a5b754b742a7219792a6a29697a4ba74a974974391439271213093b8b3a792a674b5b9a497a4a394a9743240a9b754b797a4ba7442739743))).map Grid.toRows)
private def box13175_10_gram11_run0 : Option (Grid 12) := box13175_10_gram11_run0Rows.map Grid.ofRows
private theorem box13175_10_gram11_run0_eq : (box13175_10_gram10_left.bind (run row13175Orientation.signs 32 0xa542423121303210a5b754b742a7219792a6a29697a4ba74a974974391439271213093b8b3a792a674b5b9a497a4a394a9743240a9b754b797a4ba7442739743)) = box13175_10_gram11_run0 := by decide +kernel

private theorem box13175_10_gram11_run : box13175_10_gram10_left.bind (run row13175Orientation.signs 32 0xa542423121303210a5b754b742a7219792a6a29697a4ba74a974974391439271213093b8b3a792a674b5b9a497a4a394a9743240a9b754b797a4ba7442739743) = box13175_10_gram11_run0 :=
  box13175_10_gram11_run0_eq

def box13175_10_gram11 : Tree 12 := .close 32 0xa542423121303210a5b754b742a7219792a6a29697a4ba74a974974391439271213093b8b3a792a674b5b9a497a4a394a9743240a9b754b797a4ba7442739743
private theorem box13175_10_gram11_checked : box13175_10_gram11.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box13175_10_gram11_run (by decide +kernel)

private def box13175_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram10_right.bind (run row13175Orientation.signs 12 0x97a4a154a94021305174a05450433270a5b754b7ba747043))).map Grid.toRows)
private def box13175_10_gram12_run0 : Option (Grid 12) := box13175_10_gram12_run0Rows.map Grid.ofRows
private theorem box13175_10_gram12_run0_eq : (box13175_10_gram10_right.bind (run row13175Orientation.signs 12 0x97a4a154a94021305174a05450433270a5b754b7ba747043)) = box13175_10_gram12_run0 := by decide +kernel

private theorem box13175_10_gram12_run : box13175_10_gram10_right.bind (run row13175Orientation.signs 12 0x97a4a154a94021305174a05450433270a5b754b7ba747043) = box13175_10_gram12_run0 :=
  box13175_10_gram12_run0_eq

private def box13175_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram12_run0 0 0 3 4 (75434537138034) false).map Grid.toRows)
private def box13175_10_gram12_left : Option (Grid 12) := box13175_10_gram12_leftRows.map Grid.ofRows
private theorem box13175_10_gram12_left_eq : splitChild? row13175Orientation.signs box13175_10_gram12_run0 0 0 3 4 (75434537138034) false = box13175_10_gram12_left := by decide +kernel

private def box13175_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram12_run0 0 0 3 4 (75434537138034) true).map Grid.toRows)
private def box13175_10_gram12_right : Option (Grid 12) := box13175_10_gram12_rightRows.map Grid.ofRows
private theorem box13175_10_gram12_right_eq : splitChild? row13175Orientation.signs box13175_10_gram12_run0 0 0 3 4 (75434537138034) true = box13175_10_gram12_right := by decide +kernel

private def box13175_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram12_left.bind (run row13175Orientation.signs 22 0xa0525042a251a5212130321042a7219792a6a2965043a97192714271a2512170537451749743914371437043))).map Grid.toRows)
private def box13175_10_gram13_run0 : Option (Grid 12) := box13175_10_gram13_run0Rows.map Grid.ofRows
private theorem box13175_10_gram13_run0_eq : (box13175_10_gram12_left.bind (run row13175Orientation.signs 22 0xa0525042a251a5212130321042a7219792a6a2965043a97192714271a2512170537451749743914371437043)) = box13175_10_gram13_run0 := by decide +kernel

private theorem box13175_10_gram13_run : box13175_10_gram12_left.bind (run row13175Orientation.signs 22 0xa0525042a251a5212130321042a7219792a6a2965043a97192714271a2512170537451749743914371437043) = box13175_10_gram13_run0 :=
  box13175_10_gram13_run0_eq

def box13175_10_gram13 : Tree 12 := .close 22 0xa0525042a251a5212130321042a7219792a6a2965043a97192714271a2512170537451749743914371437043
private theorem box13175_10_gram13_checked : box13175_10_gram13.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box13175_10_gram13_run (by decide +kernel)

private def box13175_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram12_right.bind (run row13175Orientation.signs 32 0x93424231324021304320321093b8b3a742a7219792a6a296b9a497a4a394a9749743914392714231a9403240421093b8a0b4b3744273974391437143b04390434031))).map Grid.toRows)
private def box13175_10_gram14_run0 : Option (Grid 12) := box13175_10_gram14_run0Rows.map Grid.ofRows
private theorem box13175_10_gram14_run0_eq : (box13175_10_gram12_right.bind (run row13175Orientation.signs 32 0x93424231324021304320321093b8b3a742a7219792a6a296b9a497a4a394a9749743914392714231a9403240421093b8a0b4b3744273974391437143b04390434031)) = box13175_10_gram14_run0 := by decide +kernel

private def box13175_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram14_run0.bind (run row13175Orientation.signs 1 0x9342))).map Grid.toRows)
private def box13175_10_gram14_run32 : Option (Grid 12) := box13175_10_gram14_run32Rows.map Grid.ofRows
private theorem box13175_10_gram14_run32_eq : (box13175_10_gram14_run0.bind (run row13175Orientation.signs 1 0x9342)) = box13175_10_gram14_run32 := by decide +kernel

private theorem box13175_10_gram14_run : box13175_10_gram12_right.bind (run row13175Orientation.signs 33 0x93424231324021304320321093b8b3a742a7219792a6a296b9a497a4a394a9749743914392714231a9403240421093b8a0b4b3744273974391437143b04390434031) = box13175_10_gram14_run32 :=
  run_from_eq row13175Orientation.signs 32 1 0x93424231324021304320321093b8b3a742a7219792a6a296b9a497a4a394a9749743914392714231a9403240421093b8a0b4b3744273974391437143b04390434031 box13175_10_gram14_run0_eq (box13175_10_gram14_run32_eq)

def box13175_10_gram14 : Tree 12 := .close 33 0x93424231324021304320321093b8b3a742a7219792a6a296b9a497a4a394a9749743914392714231a9403240421093b8a0b4b3744273974391437143b04390434031
private theorem box13175_10_gram14_checked : box13175_10_gram14.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box13175_10_gram14_run (by decide +kernel)

def box13175_10_gram12 : Tree 12 := .split 12 0x97a4a154a94021305174a05450433270a5b754b7ba747043 3 4 (75434537138034) box13175_10_gram13 box13175_10_gram14
private theorem box13175_10_gram12_checked : box13175_10_gram12.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box13175_10_gram12_run box13175_10_gram12_left_eq box13175_10_gram12_right_eq box13175_10_gram13_checked box13175_10_gram14_checked

def box13175_10_gram10 : Tree 12 := .split 10 0xa94051404210a0547054914390435043a0414031 4 7 (-100024161528458) box13175_10_gram11 box13175_10_gram12
private theorem box13175_10_gram10_checked : box13175_10_gram10.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box13175_10_gram10_run box13175_10_gram10_left_eq box13175_10_gram10_right_eq box13175_10_gram11_checked box13175_10_gram12_checked

def box13175_10_gram4 : Tree 12 := .split 2 0xb05454b7 3 4 (58424931046773) box13175_10_gram5 box13175_10_gram10
private theorem box13175_10_gram4_checked : box13175_10_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_10_gram4_run box13175_10_gram4_left_eq box13175_10_gram4_right_eq box13175_10_gram5_checked box13175_10_gram10_checked

private def box13175_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram3_right.bind (run row13175Orientation.signs 14 0xa15470544251a5b7ba74517451a774a551b4a5b754a7b1a797b4ba74))).map Grid.toRows)
private def box13175_10_gram15_run0 : Option (Grid 12) := box13175_10_gram15_run0Rows.map Grid.ofRows
private theorem box13175_10_gram15_run0_eq : (box13175_10_gram3_right.bind (run row13175Orientation.signs 14 0xa15470544251a5b7ba74517451a774a551b4a5b754a7b1a797b4ba74)) = box13175_10_gram15_run0 := by decide +kernel

private theorem box13175_10_gram15_run : box13175_10_gram3_right.bind (run row13175Orientation.signs 14 0xa15470544251a5b7ba74517451a774a551b4a5b754a7b1a797b4ba74) = box13175_10_gram15_run0 :=
  box13175_10_gram15_run0_eq

private def box13175_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram15_run0 0 0 3 4 (58424931046773) false).map Grid.toRows)
private def box13175_10_gram15_left : Option (Grid 12) := box13175_10_gram15_leftRows.map Grid.ofRows
private theorem box13175_10_gram15_left_eq : splitChild? row13175Orientation.signs box13175_10_gram15_run0 0 0 3 4 (58424931046773) false = box13175_10_gram15_left := by decide +kernel

private def box13175_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram15_run0 0 0 3 4 (58424931046773) true).map Grid.toRows)
private def box13175_10_gram15_right : Option (Grid 12) := box13175_10_gram15_rightRows.map Grid.ofRows
private theorem box13175_10_gram15_right_eq : splitChild? row13175Orientation.signs box13175_10_gram15_run0 0 0 3 4 (58424931046773) true = box13175_10_gram15_right := by decide +kernel

private def box13175_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram15_left.bind (run row13175Orientation.signs 25 0x321032b993b8219792a6a9859785b875a875b254a8738753b9439743954391434271a251217093b8b385a375537470434031))).map Grid.toRows)
private def box13175_10_gram16_run0 : Option (Grid 12) := box13175_10_gram16_run0Rows.map Grid.ofRows
private theorem box13175_10_gram16_run0_eq : (box13175_10_gram15_left.bind (run row13175Orientation.signs 25 0x321032b993b8219792a6a9859785b875a875b254a8738753b9439743954391434271a251217093b8b385a375537470434031)) = box13175_10_gram16_run0 := by decide +kernel

private theorem box13175_10_gram16_run : box13175_10_gram15_left.bind (run row13175Orientation.signs 25 0x321032b993b8219792a6a9859785b875a875b254a8738753b9439743954391434271a251217093b8b385a375537470434031) = box13175_10_gram16_run0 :=
  box13175_10_gram16_run0_eq

def box13175_10_gram16 : Tree 12 := .close 25 0x321032b993b8219792a6a9859785b875a875b254a8738753b9439743954391434271a251217093b8b385a375537470434031
private theorem box13175_10_gram16_checked : box13175_10_gram16.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box13175_10_gram16_run (by decide +kernel)

private def box13175_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram15_right.bind (run row13175Orientation.signs 15 0xa94093b853b8b3a7b875a354a05487535043537490435341b041a0414031))).map Grid.toRows)
private def box13175_10_gram17_run0 : Option (Grid 12) := box13175_10_gram17_run0Rows.map Grid.ofRows
private theorem box13175_10_gram17_run0_eq : (box13175_10_gram15_right.bind (run row13175Orientation.signs 15 0xa94093b853b8b3a7b875a354a05487535043537490435341b041a0414031)) = box13175_10_gram17_run0 := by decide +kernel

private theorem box13175_10_gram17_run : box13175_10_gram15_right.bind (run row13175Orientation.signs 15 0xa94093b853b8b3a7b875a354a05487535043537490435341b041a0414031) = box13175_10_gram17_run0 :=
  box13175_10_gram17_run0_eq

private def box13175_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram17_run0 0 0 3 4 (75434537138034) false).map Grid.toRows)
private def box13175_10_gram17_left : Option (Grid 12) := box13175_10_gram17_leftRows.map Grid.ofRows
private theorem box13175_10_gram17_left_eq : splitChild? row13175Orientation.signs box13175_10_gram17_run0 0 0 3 4 (75434537138034) false = box13175_10_gram17_left := by decide +kernel

private def box13175_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_10_gram17_run0 0 0 3 4 (75434537138034) true).map Grid.toRows)
private def box13175_10_gram17_right : Option (Grid 12) := box13175_10_gram17_rightRows.map Grid.ofRows
private theorem box13175_10_gram17_right_eq : splitChild? row13175Orientation.signs box13175_10_gram17_run0 0 0 3 4 (75434537138034) true = box13175_10_gram17_right := by decide +kernel

private def box13175_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram17_left.bind (run row13175Orientation.signs 14 0x92a69271a2512170a940a05497439143714351439043704350434031))).map Grid.toRows)
private def box13175_10_gram18_run0 : Option (Grid 12) := box13175_10_gram18_run0Rows.map Grid.ofRows
private theorem box13175_10_gram18_run0_eq : (box13175_10_gram17_left.bind (run row13175Orientation.signs 14 0x92a69271a2512170a940a05497439143714351439043704350434031)) = box13175_10_gram18_run0 := by decide +kernel

private theorem box13175_10_gram18_run : box13175_10_gram17_left.bind (run row13175Orientation.signs 14 0x92a69271a2512170a940a05497439143714351439043704350434031) = box13175_10_gram18_run0 :=
  box13175_10_gram18_run0_eq

def box13175_10_gram18 : Tree 12 := .close 14 0x92a69271a2512170a940a05497439143714351439043704350434031
private theorem box13175_10_gram18_checked : box13175_10_gram18.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box13175_10_gram18_run (by decide +kernel)

private def box13175_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram17_right.bind (run row13175Orientation.signs 32 0x953292719721932132402130321042a7219792a6a29695a4974391439271a25142702170a94093b8b3a753a7a0b4a3945374b0749743914371435143b043904370434031))).map Grid.toRows)
private def box13175_10_gram19_run0 : Option (Grid 12) := box13175_10_gram19_run0Rows.map Grid.ofRows
private theorem box13175_10_gram19_run0_eq : (box13175_10_gram17_right.bind (run row13175Orientation.signs 32 0x953292719721932132402130321042a7219792a6a29695a4974391439271a25142702170a94093b8b3a753a7a0b4a3945374b0749743914371435143b043904370434031)) = box13175_10_gram19_run0 := by decide +kernel

private def box13175_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram19_run0.bind (run row13175Orientation.signs 2 0x95329271))).map Grid.toRows)
private def box13175_10_gram19_run32 : Option (Grid 12) := box13175_10_gram19_run32Rows.map Grid.ofRows
private theorem box13175_10_gram19_run32_eq : (box13175_10_gram19_run0.bind (run row13175Orientation.signs 2 0x95329271)) = box13175_10_gram19_run32 := by decide +kernel

private theorem box13175_10_gram19_run : box13175_10_gram17_right.bind (run row13175Orientation.signs 34 0x953292719721932132402130321042a7219792a6a29695a4974391439271a25142702170a94093b8b3a753a7a0b4a3945374b0749743914371435143b043904370434031) = box13175_10_gram19_run32 :=
  run_from_eq row13175Orientation.signs 32 2 0x953292719721932132402130321042a7219792a6a29695a4974391439271a25142702170a94093b8b3a753a7a0b4a3945374b0749743914371435143b043904370434031 box13175_10_gram19_run0_eq (box13175_10_gram19_run32_eq)

def box13175_10_gram19 : Tree 12 := .close 34 0x953292719721932132402130321042a7219792a6a29695a4974391439271a25142702170a94093b8b3a753a7a0b4a3945374b0749743914371435143b043904370434031
private theorem box13175_10_gram19_checked : box13175_10_gram19.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box13175_10_gram19_run (by decide +kernel)

def box13175_10_gram17 : Tree 12 := .split 15 0xa94093b853b8b3a7b875a354a05487535043537490435341b041a0414031 3 4 (75434537138034) box13175_10_gram18 box13175_10_gram19
private theorem box13175_10_gram17_checked : box13175_10_gram17.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box13175_10_gram17_run box13175_10_gram17_left_eq box13175_10_gram17_right_eq box13175_10_gram18_checked box13175_10_gram19_checked

def box13175_10_gram15 : Tree 12 := .split 14 0xa15470544251a5b7ba74517451a774a551b4a5b754a7b1a797b4ba74 3 4 (58424931046773) box13175_10_gram16 box13175_10_gram17
private theorem box13175_10_gram15_checked : box13175_10_gram15.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box13175_10_gram15_run box13175_10_gram15_left_eq box13175_10_gram15_right_eq box13175_10_gram16_checked box13175_10_gram17_checked

def box13175_10_gram3 : Tree 12 := .split 1 0x4031 4 7 (-81296055780580) box13175_10_gram4 box13175_10_gram15
private theorem box13175_10_gram3_checked : box13175_10_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_10_gram3_run box13175_10_gram3_left_eq box13175_10_gram3_right_eq box13175_10_gram4_checked box13175_10_gram15_checked

private def box13175_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram2_right.bind (run row13175Orientation.signs 32 0x432032b993b8b3a742a792a6a29672b5b9a4ba43b243a96292314231a9403240a2302130a3204310b2a742a792a6a296a0b4a3949143b0439043923142314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031))).map Grid.toRows)
private def box13175_10_gram20_run0 : Option (Grid 12) := box13175_10_gram20_run0Rows.map Grid.ofRows
private theorem box13175_10_gram20_run0_eq : (box13175_10_gram2_right.bind (run row13175Orientation.signs 32 0x432032b993b8b3a742a792a6a29672b5b9a4ba43b243a96292314231a9403240a2302130a3204310b2a742a792a6a296a0b4a3949143b0439043923142314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031)) = box13175_10_gram20_run0 := by decide +kernel

private def box13175_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_10_gram20_run0.bind (run row13175Orientation.signs 19 0x432032b993b8b3a742a792a6a29672b5b9a4ba43b243a96292314231a9403240a2302130a320))).map Grid.toRows)
private def box13175_10_gram20_run32 : Option (Grid 12) := box13175_10_gram20_run32Rows.map Grid.ofRows
private theorem box13175_10_gram20_run32_eq : (box13175_10_gram20_run0.bind (run row13175Orientation.signs 19 0x432032b993b8b3a742a792a6a29672b5b9a4ba43b243a96292314231a9403240a2302130a320)) = box13175_10_gram20_run32 := by decide +kernel

private theorem box13175_10_gram20_run : box13175_10_gram2_right.bind (run row13175Orientation.signs 51 0x432032b993b8b3a742a792a6a29672b5b9a4ba43b243a96292314231a9403240a2302130a3204310b2a742a792a6a296a0b4a3949143b0439043923142314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031) = box13175_10_gram20_run32 :=
  run_from_eq row13175Orientation.signs 32 19 0x432032b993b8b3a742a792a6a29672b5b9a4ba43b243a96292314231a9403240a2302130a3204310b2a742a792a6a296a0b4a3949143b0439043923142314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031 box13175_10_gram20_run0_eq (box13175_10_gram20_run32_eq)

def box13175_10_gram20 : Tree 12 := .close 51 0x432032b993b8b3a742a792a6a29672b5b9a4ba43b243a96292314231a9403240a2302130a3204310b2a742a792a6a296a0b4a3949143b0439043923142314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031
private theorem box13175_10_gram20_checked : box13175_10_gram20.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_10_gram20_run (by decide +kernel)

def box13175_10_gram2 : Tree 12 := .split 8 0x74a554b774a5ba7454b774a554b774a5 3 4 (92444143229296) box13175_10_gram3 box13175_10_gram20
private theorem box13175_10_gram2_checked : box13175_10_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_10_gram2_run box13175_10_gram2_left_eq box13175_10_gram2_right_eq box13175_10_gram3_checked box13175_10_gram20_checked

def box13175_10_gram0 : Tree 12 := .split 6 0x9083213043b993b853b83270 4 7 (-118752267276336) box13175_10_gram1 box13175_10_gram2
private theorem box13175_10_gram0_checked : box13175_10_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_10_start = true :=
  Tree.checkToFrom_split_eq box13175_10_gram0_run box13175_10_gram0_left_eq box13175_10_gram0_right_eq box13175_10_gram1_checked box13175_10_gram2_checked

def box13175_10 : CoherenceTree 12 := .box box13175_10_gram0

theorem box13175_10_checked : box13175_10.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box13175_10_gram0)
    box13175_10_start_eq box13175_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
