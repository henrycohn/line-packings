module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22008 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22008_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22008Pattern row22008Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box22008_4_start : Option (Grid 12) := box22008_4_startRows.map Grid.ofRows
private theorem box22008_4_start_eq : (some (angleStart row22008Pattern row22008Cuts (206004498580110, 206373934487043))) = box22008_4_start := by decide +kernel

private def box22008_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_start.bind (run row22008Orientation.signs 25 0x21532130321021532130321071852153805150212130712032107064a57321532130321095b7738521537490946021303210))).map Grid.toRows)
private def box22008_4_gram0_run0 : Option (Grid 12) := box22008_4_gram0_run0Rows.map Grid.ofRows
private theorem box22008_4_gram0_run0_eq : (box22008_4_start.bind (run row22008Orientation.signs 25 0x21532130321021532130321071852153805150212130712032107064a57321532130321095b7738521537490946021303210)) = box22008_4_gram0_run0 := by decide +kernel

private theorem box22008_4_gram0_run : box22008_4_start.bind (run row22008Orientation.signs 25 0x21532130321021532130321071852153805150212130712032107064a57321532130321095b7738521537490946021303210) = box22008_4_gram0_run0 :=
  box22008_4_gram0_run0_eq

private def box22008_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram0_run0 0 0 1 11 (111031838992790) false).map Grid.toRows)
private def box22008_4_gram0_left : Option (Grid 12) := box22008_4_gram0_leftRows.map Grid.ofRows
private theorem box22008_4_gram0_left_eq : splitChild? row22008Orientation.signs box22008_4_gram0_run0 0 0 1 11 (111031838992790) false = box22008_4_gram0_left := by decide +kernel

private def box22008_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram0_run0 0 0 1 11 (111031838992790) true).map Grid.toRows)
private def box22008_4_gram0_right : Option (Grid 12) := box22008_4_gram0_rightRows.map Grid.ofRows
private theorem box22008_4_gram0_right_eq : splitChild? row22008Orientation.signs box22008_4_gram0_run0 0 0 1 11 (111031838992790) true = box22008_4_gram0_right := by decide +kernel

private def box22008_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram0_left.bind (run row22008Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22008_4_gram1_run0 : Option (Grid 12) := box22008_4_gram1_run0Rows.map Grid.ofRows
private theorem box22008_4_gram1_run0_eq : (box22008_4_gram0_left.bind (run row22008Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210)) = box22008_4_gram1_run0 := by decide +kernel

private theorem box22008_4_gram1_run : box22008_4_gram0_left.bind (run row22008Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210) = box22008_4_gram1_run0 :=
  box22008_4_gram1_run0_eq

private def box22008_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram1_run0 0 0 3 11 (-139738750882395) false).map Grid.toRows)
private def box22008_4_gram1_left : Option (Grid 12) := box22008_4_gram1_leftRows.map Grid.ofRows
private theorem box22008_4_gram1_left_eq : splitChild? row22008Orientation.signs box22008_4_gram1_run0 0 0 3 11 (-139738750882395) false = box22008_4_gram1_left := by decide +kernel

private def box22008_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram1_run0 0 0 3 11 (-139738750882395) true).map Grid.toRows)
private def box22008_4_gram1_right : Option (Grid 12) := box22008_4_gram1_rightRows.map Grid.ofRows
private theorem box22008_4_gram1_right_eq : splitChild? row22008Orientation.signs box22008_4_gram1_run0 0 0 3 11 (-139738750882395) true = box22008_4_gram1_right := by decide +kernel

private def box22008_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram1_left.bind (run row22008Orientation.signs 2 0x73b9b183))).map Grid.toRows)
private def box22008_4_gram2_run0 : Option (Grid 12) := box22008_4_gram2_run0Rows.map Grid.ofRows
private theorem box22008_4_gram2_run0_eq : (box22008_4_gram1_left.bind (run row22008Orientation.signs 2 0x73b9b183)) = box22008_4_gram2_run0 := by decide +kernel

private theorem box22008_4_gram2_run : box22008_4_gram1_left.bind (run row22008Orientation.signs 2 0x73b9b183) = box22008_4_gram2_run0 :=
  box22008_4_gram2_run0_eq

private def box22008_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram2_run0 0 0 1 11 (62060425056823) false).map Grid.toRows)
private def box22008_4_gram2_left : Option (Grid 12) := box22008_4_gram2_leftRows.map Grid.ofRows
private theorem box22008_4_gram2_left_eq : splitChild? row22008Orientation.signs box22008_4_gram2_run0 0 0 1 11 (62060425056823) false = box22008_4_gram2_left := by decide +kernel

private def box22008_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram2_run0 0 0 1 11 (62060425056823) true).map Grid.toRows)
private def box22008_4_gram2_right : Option (Grid 12) := box22008_4_gram2_rightRows.map Grid.ofRows
private theorem box22008_4_gram2_right_eq : splitChild? row22008Orientation.signs box22008_4_gram2_run0 0 0 1 11 (62060425056823) true = box22008_4_gram2_right := by decide +kernel

private def box22008_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram2_left.bind (run row22008Orientation.signs 4 0xa5b1a1b8a2b5b251))).map Grid.toRows)
private def box22008_4_gram3_run0 : Option (Grid 12) := box22008_4_gram3_run0Rows.map Grid.ofRows
private theorem box22008_4_gram3_run0_eq : (box22008_4_gram2_left.bind (run row22008Orientation.signs 4 0xa5b1a1b8a2b5b251)) = box22008_4_gram3_run0 := by decide +kernel

private theorem box22008_4_gram3_run : box22008_4_gram2_left.bind (run row22008Orientation.signs 4 0xa5b1a1b8a2b5b251) = box22008_4_gram3_run0 :=
  box22008_4_gram3_run0_eq

private def box22008_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram3_run0 0 0 3 11 (-173056342684719) false).map Grid.toRows)
private def box22008_4_gram3_left : Option (Grid 12) := box22008_4_gram3_leftRows.map Grid.ofRows
private theorem box22008_4_gram3_left_eq : splitChild? row22008Orientation.signs box22008_4_gram3_run0 0 0 3 11 (-173056342684719) false = box22008_4_gram3_left := by decide +kernel

private def box22008_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram3_run0 0 0 3 11 (-173056342684719) true).map Grid.toRows)
private def box22008_4_gram3_right : Option (Grid 12) := box22008_4_gram3_rightRows.map Grid.ofRows
private theorem box22008_4_gram3_right_eq : splitChild? row22008Orientation.signs box22008_4_gram3_run0 0 0 3 11 (-173056342684719) true = box22008_4_gram3_right := by decide +kernel

private def box22008_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram3_left.bind (run row22008Orientation.signs 4 0xb397738553b1b183))).map Grid.toRows)
private def box22008_4_gram4_run0 : Option (Grid 12) := box22008_4_gram4_run0Rows.map Grid.ofRows
private theorem box22008_4_gram4_run0_eq : (box22008_4_gram3_left.bind (run row22008Orientation.signs 4 0xb397738553b1b183)) = box22008_4_gram4_run0 := by decide +kernel

private theorem box22008_4_gram4_run : box22008_4_gram3_left.bind (run row22008Orientation.signs 4 0xb397738553b1b183) = box22008_4_gram4_run0 :=
  box22008_4_gram4_run0_eq

def box22008_4_gram4 : Tree 12 := .close 4 0xb397738553b1b183
private theorem box22008_4_gram4_checked : box22008_4_gram4.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box22008_4_gram4_run (by decide +kernel)

private def box22008_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram3_right.bind (run row22008Orientation.signs 5 0xa273a753a25373b9a3b8))).map Grid.toRows)
private def box22008_4_gram5_run0 : Option (Grid 12) := box22008_4_gram5_run0Rows.map Grid.ofRows
private theorem box22008_4_gram5_run0_eq : (box22008_4_gram3_right.bind (run row22008Orientation.signs 5 0xa273a753a25373b9a3b8)) = box22008_4_gram5_run0 := by decide +kernel

private theorem box22008_4_gram5_run : box22008_4_gram3_right.bind (run row22008Orientation.signs 5 0xa273a753a25373b9a3b8) = box22008_4_gram5_run0 :=
  box22008_4_gram5_run0_eq

private def box22008_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram5_run0 0 0 1 11 (41062266571400) false).map Grid.toRows)
private def box22008_4_gram5_left : Option (Grid 12) := box22008_4_gram5_leftRows.map Grid.ofRows
private theorem box22008_4_gram5_left_eq : splitChild? row22008Orientation.signs box22008_4_gram5_run0 0 0 1 11 (41062266571400) false = box22008_4_gram5_left := by decide +kernel

private def box22008_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram5_run0 0 0 1 11 (41062266571400) true).map Grid.toRows)
private def box22008_4_gram5_right : Option (Grid 12) := box22008_4_gram5_rightRows.map Grid.ofRows
private theorem box22008_4_gram5_right_eq : splitChild? row22008Orientation.signs box22008_4_gram5_run0 0 0 1 11 (41062266571400) true = box22008_4_gram5_right := by decide +kernel

private def box22008_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram5_left.bind (run row22008Orientation.signs 22 0x906494a390a3a04343a2a042a05194314031a253a24343a2a5b1432150212130321043b891b721a4a1b881b5))).map Grid.toRows)
private def box22008_4_gram6_run0 : Option (Grid 12) := box22008_4_gram6_run0Rows.map Grid.ofRows
private theorem box22008_4_gram6_run0_eq : (box22008_4_gram5_left.bind (run row22008Orientation.signs 22 0x906494a390a3a04343a2a042a05194314031a253a24343a2a5b1432150212130321043b891b721a4a1b881b5)) = box22008_4_gram6_run0 := by decide +kernel

private theorem box22008_4_gram6_run : box22008_4_gram5_left.bind (run row22008Orientation.signs 22 0x906494a390a3a04343a2a042a05194314031a253a24343a2a5b1432150212130321043b891b721a4a1b881b5) = box22008_4_gram6_run0 :=
  box22008_4_gram6_run0_eq

def box22008_4_gram6 : Tree 12 := .close 22 0x906494a390a3a04343a2a042a05194314031a253a24343a2a5b1432150212130321043b891b721a4a1b881b5
private theorem box22008_4_gram6_checked : box22008_4_gram6.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box22008_4_gram6_run (by decide +kernel)

private def box22008_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram5_right.bind (run row22008Orientation.signs 32 0x10a4a194a094a06494a3a693a9439143a04394a243a2637240314321946063402130321091b721a4a253a24343a2403143212130321043b821a484a392a3a273a25343a22130321021a4a1b8))).map Grid.toRows)
private def box22008_4_gram7_run0 : Option (Grid 12) := box22008_4_gram7_run0Rows.map Grid.ofRows
private theorem box22008_4_gram7_run0_eq : (box22008_4_gram5_right.bind (run row22008Orientation.signs 32 0x10a4a194a094a06494a3a693a9439143a04394a243a2637240314321946063402130321091b721a4a253a24343a2403143212130321043b821a484a392a3a273a25343a22130321021a4a1b8)) = box22008_4_gram7_run0 := by decide +kernel

private def box22008_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram7_run0.bind (run row22008Orientation.signs 6 0x10a4a194a094a06494a3a693))).map Grid.toRows)
private def box22008_4_gram7_run32 : Option (Grid 12) := box22008_4_gram7_run32Rows.map Grid.ofRows
private theorem box22008_4_gram7_run32_eq : (box22008_4_gram7_run0.bind (run row22008Orientation.signs 6 0x10a4a194a094a06494a3a693)) = box22008_4_gram7_run32 := by decide +kernel

private theorem box22008_4_gram7_run : box22008_4_gram5_right.bind (run row22008Orientation.signs 38 0x10a4a194a094a06494a3a693a9439143a04394a243a2637240314321946063402130321091b721a4a253a24343a2403143212130321043b821a484a392a3a273a25343a22130321021a4a1b8) = box22008_4_gram7_run32 :=
  run_from_eq row22008Orientation.signs 32 6 0x10a4a194a094a06494a3a693a9439143a04394a243a2637240314321946063402130321091b721a4a253a24343a2403143212130321043b821a484a392a3a273a25343a22130321021a4a1b8 box22008_4_gram7_run0_eq (box22008_4_gram7_run32_eq)

def box22008_4_gram7 : Tree 12 := .close 38 0x10a4a194a094a06494a3a693a9439143a04394a243a2637240314321946063402130321091b721a4a253a24343a2403143212130321043b821a484a392a3a273a25343a22130321021a4a1b8
private theorem box22008_4_gram7_checked : box22008_4_gram7.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box22008_4_gram7_run (by decide +kernel)

def box22008_4_gram5 : Tree 12 := .split 5 0xa273a753a25373b9a3b8 1 11 (41062266571400) box22008_4_gram6 box22008_4_gram7
private theorem box22008_4_gram5_checked : box22008_4_gram5.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box22008_4_gram5_run box22008_4_gram5_left_eq box22008_4_gram5_right_eq box22008_4_gram6_checked box22008_4_gram7_checked

def box22008_4_gram3 : Tree 12 := .split 4 0xa5b1a1b8a2b5b251 3 11 (-173056342684719) box22008_4_gram4 box22008_4_gram5
private theorem box22008_4_gram3_checked : box22008_4_gram3.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box22008_4_gram3_run box22008_4_gram3_left_eq box22008_4_gram3_right_eq box22008_4_gram4_checked box22008_4_gram5_checked

private def box22008_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram2_right.bind (run row22008Orientation.signs 32 0x719591a4a164a9b391b371b3a693b783978363726172753275b1b371b731946073b9a9b8a3b873b8a1b8b17598b371b390839873b17380919871b371b73173b973b8b175917598b391b371b3b371b73173b971b571b3b381))).map Grid.toRows)
private def box22008_4_gram8_run0 : Option (Grid 12) := box22008_4_gram8_run0Rows.map Grid.ofRows
private theorem box22008_4_gram8_run0_eq : (box22008_4_gram2_right.bind (run row22008Orientation.signs 32 0x719591a4a164a9b391b371b3a693b783978363726172753275b1b371b731946073b9a9b8a3b873b8a1b8b17598b371b390839873b17380919871b371b73173b973b8b175917598b391b371b3b371b73173b971b571b3b381)) = box22008_4_gram8_run0 := by decide +kernel

private def box22008_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram8_run0.bind (run row22008Orientation.signs 12 0x719591a4a164a9b391b371b3a693b7839783637261727532))).map Grid.toRows)
private def box22008_4_gram8_run32 : Option (Grid 12) := box22008_4_gram8_run32Rows.map Grid.ofRows
private theorem box22008_4_gram8_run32_eq : (box22008_4_gram8_run0.bind (run row22008Orientation.signs 12 0x719591a4a164a9b391b371b3a693b7839783637261727532)) = box22008_4_gram8_run32 := by decide +kernel

private theorem box22008_4_gram8_run : box22008_4_gram2_right.bind (run row22008Orientation.signs 44 0x719591a4a164a9b391b371b3a693b783978363726172753275b1b371b731946073b9a9b8a3b873b8a1b8b17598b371b390839873b17380919871b371b73173b973b8b175917598b391b371b3b371b73173b971b571b3b381) = box22008_4_gram8_run32 :=
  run_from_eq row22008Orientation.signs 32 12 0x719591a4a164a9b391b371b3a693b783978363726172753275b1b371b731946073b9a9b8a3b873b8a1b8b17598b371b390839873b17380919871b371b73173b973b8b175917598b391b371b3b371b73173b971b571b3b381 box22008_4_gram8_run0_eq (box22008_4_gram8_run32_eq)

def box22008_4_gram8 : Tree 12 := .close 44 0x719591a4a164a9b391b371b3a693b783978363726172753275b1b371b731946073b9a9b8a3b873b8a1b8b17598b371b390839873b17380919871b371b73173b973b8b175917598b391b371b3b371b73173b971b571b3b381
private theorem box22008_4_gram8_checked : box22008_4_gram8.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box22008_4_gram8_run (by decide +kernel)

def box22008_4_gram2 : Tree 12 := .split 2 0x73b9b183 1 11 (62060425056823) box22008_4_gram3 box22008_4_gram8
private theorem box22008_4_gram2_checked : box22008_4_gram2.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box22008_4_gram2_run box22008_4_gram2_left_eq box22008_4_gram2_right_eq box22008_4_gram3_checked box22008_4_gram8_checked

private def box22008_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram1_right.bind (run row22008Orientation.signs 3 0xb375637273b8))).map Grid.toRows)
private def box22008_4_gram9_run0 : Option (Grid 12) := box22008_4_gram9_run0Rows.map Grid.ofRows
private theorem box22008_4_gram9_run0_eq : (box22008_4_gram1_right.bind (run row22008Orientation.signs 3 0xb375637273b8)) = box22008_4_gram9_run0 := by decide +kernel

private theorem box22008_4_gram9_run : box22008_4_gram1_right.bind (run row22008Orientation.signs 3 0xb375637273b8) = box22008_4_gram9_run0 :=
  box22008_4_gram9_run0_eq

private def box22008_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram9_run0 0 0 1 11 (65547973539384) false).map Grid.toRows)
private def box22008_4_gram9_left : Option (Grid 12) := box22008_4_gram9_leftRows.map Grid.ofRows
private theorem box22008_4_gram9_left_eq : splitChild? row22008Orientation.signs box22008_4_gram9_run0 0 0 1 11 (65547973539384) false = box22008_4_gram9_left := by decide +kernel

private def box22008_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram9_run0 0 0 1 11 (65547973539384) true).map Grid.toRows)
private def box22008_4_gram9_right : Option (Grid 12) := box22008_4_gram9_rightRows.map Grid.ofRows
private theorem box22008_4_gram9_right_eq : splitChild? row22008Orientation.signs box22008_4_gram9_run0 0 0 1 11 (65547973539384) true = box22008_4_gram9_right := by decide +kernel

private def box22008_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram9_left.bind (run row22008Orientation.signs 1 0xa1b8))).map Grid.toRows)
private def box22008_4_gram10_run0 : Option (Grid 12) := box22008_4_gram10_run0Rows.map Grid.ofRows
private theorem box22008_4_gram10_run0_eq : (box22008_4_gram9_left.bind (run row22008Orientation.signs 1 0xa1b8)) = box22008_4_gram10_run0 := by decide +kernel

private theorem box22008_4_gram10_run : box22008_4_gram9_left.bind (run row22008Orientation.signs 1 0xa1b8) = box22008_4_gram10_run0 :=
  box22008_4_gram10_run0_eq

private def box22008_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram10_run0 0 0 3 11 (-108307046276821) false).map Grid.toRows)
private def box22008_4_gram10_left : Option (Grid 12) := box22008_4_gram10_leftRows.map Grid.ofRows
private theorem box22008_4_gram10_left_eq : splitChild? row22008Orientation.signs box22008_4_gram10_run0 0 0 3 11 (-108307046276821) false = box22008_4_gram10_left := by decide +kernel

private def box22008_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram10_run0 0 0 3 11 (-108307046276821) true).map Grid.toRows)
private def box22008_4_gram10_right : Option (Grid 12) := box22008_4_gram10_rightRows.map Grid.ofRows
private theorem box22008_4_gram10_right_eq : splitChild? row22008Orientation.signs box22008_4_gram10_run0 0 0 3 11 (-108307046276821) true = box22008_4_gram10_right := by decide +kernel

private def box22008_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram10_left.bind (run row22008Orientation.signs 10 0xa273a2539153946095a39083a3b8a58798b3a7b3))).map Grid.toRows)
private def box22008_4_gram11_run0 : Option (Grid 12) := box22008_4_gram11_run0Rows.map Grid.ofRows
private theorem box22008_4_gram11_run0_eq : (box22008_4_gram10_left.bind (run row22008Orientation.signs 10 0xa273a2539153946095a39083a3b8a58798b3a7b3)) = box22008_4_gram11_run0 := by decide +kernel

private theorem box22008_4_gram11_run : box22008_4_gram10_left.bind (run row22008Orientation.signs 10 0xa273a2539153946095a39083a3b8a58798b3a7b3) = box22008_4_gram11_run0 :=
  box22008_4_gram11_run0_eq

private def box22008_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram11_run0 0 0 1 11 (42806040812681) false).map Grid.toRows)
private def box22008_4_gram11_left : Option (Grid 12) := box22008_4_gram11_leftRows.map Grid.ofRows
private theorem box22008_4_gram11_left_eq : splitChild? row22008Orientation.signs box22008_4_gram11_run0 0 0 1 11 (42806040812681) false = box22008_4_gram11_left := by decide +kernel

private def box22008_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram11_run0 0 0 1 11 (42806040812681) true).map Grid.toRows)
private def box22008_4_gram11_right : Option (Grid 12) := box22008_4_gram11_rightRows.map Grid.ofRows
private theorem box22008_4_gram11_right_eq : splitChild? row22008Orientation.signs box22008_4_gram11_run0 0 0 1 11 (42806040812681) true = box22008_4_gram11_right := by decide +kernel

private def box22008_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram11_left.bind (run row22008Orientation.signs 28 0x914343a243b1b4a1a2414231432121303210a2b5a1b421a491b3a19343a2a5b1b4a1b25121303210a1b891b7a1b571b521a4a1b371b3a253))).map Grid.toRows)
private def box22008_4_gram12_run0 : Option (Grid 12) := box22008_4_gram12_run0Rows.map Grid.ofRows
private theorem box22008_4_gram12_run0_eq : (box22008_4_gram11_left.bind (run row22008Orientation.signs 28 0x914343a243b1b4a1a2414231432121303210a2b5a1b421a491b3a19343a2a5b1b4a1b25121303210a1b891b7a1b571b521a4a1b371b3a253)) = box22008_4_gram12_run0 := by decide +kernel

private theorem box22008_4_gram12_run : box22008_4_gram11_left.bind (run row22008Orientation.signs 28 0x914343a243b1b4a1a2414231432121303210a2b5a1b421a491b3a19343a2a5b1b4a1b25121303210a1b891b7a1b571b521a4a1b371b3a253) = box22008_4_gram12_run0 :=
  box22008_4_gram12_run0_eq

def box22008_4_gram12 : Tree 12 := .close 28 0x914343a243b1b4a1a2414231432121303210a2b5a1b421a491b3a19343a2a5b1b4a1b25121303210a1b891b7a1b571b521a4a1b371b3a253
private theorem box22008_4_gram12_checked : box22008_4_gram12.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box22008_4_gram12_run (by decide +kernel)

private def box22008_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram11_right.bind (run row22008Orientation.signs 29 0xa294926494a392a342a3a943a24343212130321021a4a25343a242312130321021a4a273a25343a2321021a4a273a2532130321021a4a1b8a253))).map Grid.toRows)
private def box22008_4_gram13_run0 : Option (Grid 12) := box22008_4_gram13_run0Rows.map Grid.ofRows
private theorem box22008_4_gram13_run0_eq : (box22008_4_gram11_right.bind (run row22008Orientation.signs 29 0xa294926494a392a342a3a943a24343212130321021a4a25343a242312130321021a4a273a25343a2321021a4a273a2532130321021a4a1b8a253)) = box22008_4_gram13_run0 := by decide +kernel

private theorem box22008_4_gram13_run : box22008_4_gram11_right.bind (run row22008Orientation.signs 29 0xa294926494a392a342a3a943a24343212130321021a4a25343a242312130321021a4a273a25343a2321021a4a273a2532130321021a4a1b8a253) = box22008_4_gram13_run0 :=
  box22008_4_gram13_run0_eq

def box22008_4_gram13 : Tree 12 := .close 29 0xa294926494a392a342a3a943a24343212130321021a4a25343a242312130321021a4a273a25343a2321021a4a273a2532130321021a4a1b8a253
private theorem box22008_4_gram13_checked : box22008_4_gram13.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box22008_4_gram13_run (by decide +kernel)

def box22008_4_gram11 : Tree 12 := .split 10 0xa273a2539153946095a39083a3b8a58798b3a7b3 1 11 (42806040812681) box22008_4_gram12 box22008_4_gram13
private theorem box22008_4_gram11_checked : box22008_4_gram11.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box22008_4_gram11_run box22008_4_gram11_left_eq box22008_4_gram11_right_eq box22008_4_gram12_checked box22008_4_gram13_checked

private def box22008_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram10_right.bind (run row22008Orientation.signs 5 0x32b5b27575b3b753b231))).map Grid.toRows)
private def box22008_4_gram14_run0 : Option (Grid 12) := box22008_4_gram14_run0Rows.map Grid.ofRows
private theorem box22008_4_gram14_run0_eq : (box22008_4_gram10_right.bind (run row22008Orientation.signs 5 0x32b5b27575b3b753b231)) = box22008_4_gram14_run0 := by decide +kernel

private theorem box22008_4_gram14_run : box22008_4_gram10_right.bind (run row22008Orientation.signs 5 0x32b5b27575b3b753b231) = box22008_4_gram14_run0 :=
  box22008_4_gram14_run0_eq

def box22008_4_gram14 : Tree 12 := .close 5 0x32b5b27575b3b753b231
private theorem box22008_4_gram14_checked : box22008_4_gram14.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box22008_4_gram14_run (by decide +kernel)

def box22008_4_gram10 : Tree 12 := .split 1 0xa1b8 3 11 (-108307046276821) box22008_4_gram11 box22008_4_gram14
private theorem box22008_4_gram10_checked : box22008_4_gram10.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box22008_4_gram10_run box22008_4_gram10_left_eq box22008_4_gram10_right_eq box22008_4_gram11_checked box22008_4_gram14_checked

private def box22008_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram9_right.bind (run row22008Orientation.signs 7 0xa273a7b8a7b3b78171b871b5b051))).map Grid.toRows)
private def box22008_4_gram15_run0 : Option (Grid 12) := box22008_4_gram15_run0Rows.map Grid.ofRows
private theorem box22008_4_gram15_run0_eq : (box22008_4_gram9_right.bind (run row22008Orientation.signs 7 0xa273a7b8a7b3b78171b871b5b051)) = box22008_4_gram15_run0 := by decide +kernel

private theorem box22008_4_gram15_run : box22008_4_gram9_right.bind (run row22008Orientation.signs 7 0xa273a7b8a7b3b78171b871b5b051) = box22008_4_gram15_run0 :=
  box22008_4_gram15_run0_eq

private def box22008_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram15_run0 0 0 3 11 (-108699512144034) false).map Grid.toRows)
private def box22008_4_gram15_left : Option (Grid 12) := box22008_4_gram15_leftRows.map Grid.ofRows
private theorem box22008_4_gram15_left_eq : splitChild? row22008Orientation.signs box22008_4_gram15_run0 0 0 3 11 (-108699512144034) false = box22008_4_gram15_left := by decide +kernel

private def box22008_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram15_run0 0 0 3 11 (-108699512144034) true).map Grid.toRows)
private def box22008_4_gram15_right : Option (Grid 12) := box22008_4_gram15_rightRows.map Grid.ofRows
private theorem box22008_4_gram15_right_eq : splitChild? row22008Orientation.signs box22008_4_gram15_run0 0 0 3 11 (-108699512144034) true = box22008_4_gram15_right := by decide +kernel

private def box22008_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram15_left.bind (run row22008Orientation.signs 24 0x84bab4a884bab4a884bab4a884bab4a88276867584a343a26592b490946095a392a39083a273a253a3b8869798b3b083))).map Grid.toRows)
private def box22008_4_gram16_run0 : Option (Grid 12) := box22008_4_gram16_run0Rows.map Grid.ofRows
private theorem box22008_4_gram16_run0_eq : (box22008_4_gram15_left.bind (run row22008Orientation.signs 24 0x84bab4a884bab4a884bab4a884bab4a88276867584a343a26592b490946095a392a39083a273a253a3b8869798b3b083)) = box22008_4_gram16_run0 := by decide +kernel

private theorem box22008_4_gram16_run : box22008_4_gram15_left.bind (run row22008Orientation.signs 24 0x84bab4a884bab4a884bab4a884bab4a88276867584a343a26592b490946095a392a39083a273a253a3b8869798b3b083) = box22008_4_gram16_run0 :=
  box22008_4_gram16_run0_eq

private def box22008_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram16_run0 0 0 1 11 (88289906266087) false).map Grid.toRows)
private def box22008_4_gram16_left : Option (Grid 12) := box22008_4_gram16_leftRows.map Grid.ofRows
private theorem box22008_4_gram16_left_eq : splitChild? row22008Orientation.signs box22008_4_gram16_run0 0 0 1 11 (88289906266087) false = box22008_4_gram16_left := by decide +kernel

private def box22008_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_4_gram16_run0 0 0 1 11 (88289906266087) true).map Grid.toRows)
private def box22008_4_gram16_right : Option (Grid 12) := box22008_4_gram16_rightRows.map Grid.ofRows
private theorem box22008_4_gram16_right_eq : splitChild? row22008Orientation.signs box22008_4_gram16_run0 0 0 1 11 (88289906266087) true = box22008_4_gram16_right := by decide +kernel

private def box22008_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram16_left.bind (run row22008Orientation.signs 32 0x31606130631063b96184b671867171b66184b6718671b69084bab4a861b771b66184b490946084bab4a861a4a6b39083b690b490946084bab4a880649083b490946084bab4a88064b083908384bab4a8806484bab4a884bab4a8b490a1b8b051))).map Grid.toRows)
private def box22008_4_gram17_run0 : Option (Grid 12) := box22008_4_gram17_run0Rows.map Grid.ofRows
private theorem box22008_4_gram17_run0_eq : (box22008_4_gram16_left.bind (run row22008Orientation.signs 32 0x31606130631063b96184b671867171b66184b6718671b69084bab4a861b771b66184b490946084bab4a861a4a6b39083b690b490946084bab4a880649083b490946084bab4a88064b083908384bab4a8806484bab4a884bab4a8b490a1b8b051)) = box22008_4_gram17_run0 := by decide +kernel

private def box22008_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram17_run0.bind (run row22008Orientation.signs 16 0x31606130631063b96184b671867171b66184b6718671b69084bab4a861b771b6))).map Grid.toRows)
private def box22008_4_gram17_run32 : Option (Grid 12) := box22008_4_gram17_run32Rows.map Grid.ofRows
private theorem box22008_4_gram17_run32_eq : (box22008_4_gram17_run0.bind (run row22008Orientation.signs 16 0x31606130631063b96184b671867171b66184b6718671b69084bab4a861b771b6)) = box22008_4_gram17_run32 := by decide +kernel

private theorem box22008_4_gram17_run : box22008_4_gram16_left.bind (run row22008Orientation.signs 48 0x31606130631063b96184b671867171b66184b6718671b69084bab4a861b771b66184b490946084bab4a861a4a6b39083b690b490946084bab4a880649083b490946084bab4a88064b083908384bab4a8806484bab4a884bab4a8b490a1b8b051) = box22008_4_gram17_run32 :=
  run_from_eq row22008Orientation.signs 32 16 0x31606130631063b96184b671867171b66184b6718671b69084bab4a861b771b66184b490946084bab4a861a4a6b39083b690b490946084bab4a880649083b490946084bab4a88064b083908384bab4a8806484bab4a884bab4a8b490a1b8b051 box22008_4_gram17_run0_eq (box22008_4_gram17_run32_eq)

def box22008_4_gram17 : Tree 12 := .close 48 0x31606130631063b96184b671867171b66184b6718671b69084bab4a861b771b66184b490946084bab4a861a4a6b39083b690b490946084bab4a880649083b490946084bab4a88064b083908384bab4a8806484bab4a884bab4a8b490a1b8b051
private theorem box22008_4_gram17_checked : box22008_4_gram17.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box22008_4_gram17_run (by decide +kernel)

private def box22008_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram16_right.bind (run row22008Orientation.signs 26 0x82718241823184bab4a881b771b521b521a4b273a2537532a5b173b1b78153718421b49084baa1b871b8b4a881b771b5b781b051))).map Grid.toRows)
private def box22008_4_gram18_run0 : Option (Grid 12) := box22008_4_gram18_run0Rows.map Grid.ofRows
private theorem box22008_4_gram18_run0_eq : (box22008_4_gram16_right.bind (run row22008Orientation.signs 26 0x82718241823184bab4a881b771b521b521a4b273a2537532a5b173b1b78153718421b49084baa1b871b8b4a881b771b5b781b051)) = box22008_4_gram18_run0 := by decide +kernel

private theorem box22008_4_gram18_run : box22008_4_gram16_right.bind (run row22008Orientation.signs 26 0x82718241823184bab4a881b771b521b521a4b273a2537532a5b173b1b78153718421b49084baa1b871b8b4a881b771b5b781b051) = box22008_4_gram18_run0 :=
  box22008_4_gram18_run0_eq

def box22008_4_gram18 : Tree 12 := .close 26 0x82718241823184bab4a881b771b521b521a4b273a2537532a5b173b1b78153718421b49084baa1b871b8b4a881b771b5b781b051
private theorem box22008_4_gram18_checked : box22008_4_gram18.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box22008_4_gram18_run (by decide +kernel)

def box22008_4_gram16 : Tree 12 := .split 24 0x84bab4a884bab4a884bab4a884bab4a88276867584a343a26592b490946095a392a39083a273a253a3b8869798b3b083 1 11 (88289906266087) box22008_4_gram17 box22008_4_gram18
private theorem box22008_4_gram16_checked : box22008_4_gram16.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box22008_4_gram16_run box22008_4_gram16_left_eq box22008_4_gram16_right_eq box22008_4_gram17_checked box22008_4_gram18_checked

private def box22008_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram15_right.bind (run row22008Orientation.signs 1 0x73b5))).map Grid.toRows)
private def box22008_4_gram19_run0 : Option (Grid 12) := box22008_4_gram19_run0Rows.map Grid.ofRows
private theorem box22008_4_gram19_run0_eq : (box22008_4_gram15_right.bind (run row22008Orientation.signs 1 0x73b5)) = box22008_4_gram19_run0 := by decide +kernel

private theorem box22008_4_gram19_run : box22008_4_gram15_right.bind (run row22008Orientation.signs 1 0x73b5) = box22008_4_gram19_run0 :=
  box22008_4_gram19_run0_eq

def box22008_4_gram19 : Tree 12 := .close 1 0x73b5
private theorem box22008_4_gram19_checked : box22008_4_gram19.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box22008_4_gram19_run (by decide +kernel)

def box22008_4_gram15 : Tree 12 := .split 7 0xa273a7b8a7b3b78171b871b5b051 3 11 (-108699512144034) box22008_4_gram16 box22008_4_gram19
private theorem box22008_4_gram15_checked : box22008_4_gram15.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box22008_4_gram15_run box22008_4_gram15_left_eq box22008_4_gram15_right_eq box22008_4_gram16_checked box22008_4_gram19_checked

def box22008_4_gram9 : Tree 12 := .split 3 0xb375637273b8 1 11 (65547973539384) box22008_4_gram10 box22008_4_gram15
private theorem box22008_4_gram9_checked : box22008_4_gram9.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box22008_4_gram9_run box22008_4_gram9_left_eq box22008_4_gram9_right_eq box22008_4_gram10_checked box22008_4_gram15_checked

def box22008_4_gram1 : Tree 12 := .split 14 0x21303210215321303210215321303210215321303210215321303210 3 11 (-139738750882395) box22008_4_gram2 box22008_4_gram9
private theorem box22008_4_gram1_checked : box22008_4_gram1.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box22008_4_gram1_run box22008_4_gram1_left_eq box22008_4_gram1_right_eq box22008_4_gram2_checked box22008_4_gram9_checked

private def box22008_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_4_gram0_right.bind (run row22008Orientation.signs 2 0xb18771b5))).map Grid.toRows)
private def box22008_4_gram20_run0 : Option (Grid 12) := box22008_4_gram20_run0Rows.map Grid.ofRows
private theorem box22008_4_gram20_run0_eq : (box22008_4_gram0_right.bind (run row22008Orientation.signs 2 0xb18771b5)) = box22008_4_gram20_run0 := by decide +kernel

private theorem box22008_4_gram20_run : box22008_4_gram0_right.bind (run row22008Orientation.signs 2 0xb18771b5) = box22008_4_gram20_run0 :=
  box22008_4_gram20_run0_eq

def box22008_4_gram20 : Tree 12 := .close 2 0xb18771b5
private theorem box22008_4_gram20_checked : box22008_4_gram20.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box22008_4_gram20_run (by decide +kernel)

def box22008_4_gram0 : Tree 12 := .split 25 0x21532130321021532130321071852153805150212130712032107064a57321532130321095b7738521537490946021303210 1 11 (111031838992790) box22008_4_gram1 box22008_4_gram20
private theorem box22008_4_gram0_checked : box22008_4_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_4_start = true :=
  Tree.checkToFrom_split_eq box22008_4_gram0_run box22008_4_gram0_left_eq box22008_4_gram0_right_eq box22008_4_gram1_checked box22008_4_gram20_checked

def box22008_4 : CoherenceTree 12 := .box box22008_4_gram0

theorem box22008_4_checked : box22008_4.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box22008_4_gram0)
    box22008_4_start_eq box22008_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
