module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_11_gram2_run : box30328_11_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram1_left

private def box30328_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram1_left 0 0 5 7 (-117402820266668) false).map Grid.toRows)
private def box30328_11_gram2_left : Option (Grid 12) := box30328_11_gram2_leftRows.map Grid.ofRows
private theorem box30328_11_gram2_left_eq : splitChild? row30328Orientation.signs box30328_11_gram1_left 0 0 5 7 (-117402820266668) false = box30328_11_gram2_left := by decide +kernel

private def box30328_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram1_left 0 0 5 7 (-117402820266668) true).map Grid.toRows)
private def box30328_11_gram2_right : Option (Grid 12) := box30328_11_gram2_rightRows.map Grid.ofRows
private theorem box30328_11_gram2_right_eq : splitChild? row30328Orientation.signs box30328_11_gram1_left 0 0 5 7 (-117402820266668) true = box30328_11_gram2_right := by decide +kernel

private theorem box30328_11_gram3_run : box30328_11_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram2_left

private def box30328_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram2_left 0 0 0 5 (66143816184664) false).map Grid.toRows)
private def box30328_11_gram3_left : Option (Grid 12) := box30328_11_gram3_leftRows.map Grid.ofRows
private theorem box30328_11_gram3_left_eq : splitChild? row30328Orientation.signs box30328_11_gram2_left 0 0 0 5 (66143816184664) false = box30328_11_gram3_left := by decide +kernel

private def box30328_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram2_left 0 0 0 5 (66143816184664) true).map Grid.toRows)
private def box30328_11_gram3_right : Option (Grid 12) := box30328_11_gram3_rightRows.map Grid.ofRows
private theorem box30328_11_gram3_right_eq : splitChild? row30328Orientation.signs box30328_11_gram2_left 0 0 0 5 (66143816184664) true = box30328_11_gram3_right := by decide +kernel

private def box30328_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram3_left.bind (run row30328Orientation.signs 9 0x502121505021215050212150b05150212150))).map Grid.toRows)
private def box30328_11_gram4_run0 : Option (Grid 12) := box30328_11_gram4_run0Rows.map Grid.ofRows
private theorem box30328_11_gram4_run0_eq : (box30328_11_gram3_left.bind (run row30328Orientation.signs 9 0x502121505021215050212150b05150212150)) = box30328_11_gram4_run0 := by decide +kernel

private theorem box30328_11_gram4_run : box30328_11_gram3_left.bind (run row30328Orientation.signs 9 0x502121505021215050212150b05150212150) = box30328_11_gram4_run0 :=
  box30328_11_gram4_run0_eq

private def box30328_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram4_run0 0 0 0 7 (66143816184664) false).map Grid.toRows)
private def box30328_11_gram4_left : Option (Grid 12) := box30328_11_gram4_leftRows.map Grid.ofRows
private theorem box30328_11_gram4_left_eq : splitChild? row30328Orientation.signs box30328_11_gram4_run0 0 0 0 7 (66143816184664) false = box30328_11_gram4_left := by decide +kernel

private def box30328_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram4_run0 0 0 0 7 (66143816184664) true).map Grid.toRows)
private def box30328_11_gram4_right : Option (Grid 12) := box30328_11_gram4_rightRows.map Grid.ofRows
private theorem box30328_11_gram4_right_eq : splitChild? row30328Orientation.signs box30328_11_gram4_run0 0 0 0 7 (66143816184664) true = box30328_11_gram4_right := by decide +kernel

private def box30328_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram4_left.bind (run row30328Orientation.signs 11 0xa075a07275b07230b0a770b572a0b0a7a05250212150))).map Grid.toRows)
private def box30328_11_gram5_run0 : Option (Grid 12) := box30328_11_gram5_run0Rows.map Grid.ofRows
private theorem box30328_11_gram5_run0_eq : (box30328_11_gram4_left.bind (run row30328Orientation.signs 11 0xa075a07275b07230b0a770b572a0b0a7a05250212150)) = box30328_11_gram5_run0 := by decide +kernel

private theorem box30328_11_gram5_run : box30328_11_gram4_left.bind (run row30328Orientation.signs 11 0xa075a07275b07230b0a770b572a0b0a7a05250212150) = box30328_11_gram5_run0 :=
  box30328_11_gram5_run0_eq

def box30328_11_gram5 : Tree 12 := .close 11 0xa075a07275b07230b0a770b572a0b0a7a05250212150
private theorem box30328_11_gram5_checked : box30328_11_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram5_run (by decide +kernel)

private def box30328_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram4_right.bind (run row30328Orientation.signs 3 0xa05250212150))).map Grid.toRows)
private def box30328_11_gram6_run0 : Option (Grid 12) := box30328_11_gram6_run0Rows.map Grid.ofRows
private theorem box30328_11_gram6_run0_eq : (box30328_11_gram4_right.bind (run row30328Orientation.signs 3 0xa05250212150)) = box30328_11_gram6_run0 := by decide +kernel

private theorem box30328_11_gram6_run : box30328_11_gram4_right.bind (run row30328Orientation.signs 3 0xa05250212150) = box30328_11_gram6_run0 :=
  box30328_11_gram6_run0_eq

private def box30328_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram6_run0 0 0 5 7 (-161703659423389) false).map Grid.toRows)
private def box30328_11_gram6_left : Option (Grid 12) := box30328_11_gram6_leftRows.map Grid.ofRows
private theorem box30328_11_gram6_left_eq : splitChild? row30328Orientation.signs box30328_11_gram6_run0 0 0 5 7 (-161703659423389) false = box30328_11_gram6_left := by decide +kernel

private def box30328_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram6_run0 0 0 5 7 (-161703659423389) true).map Grid.toRows)
private def box30328_11_gram6_right : Option (Grid 12) := box30328_11_gram6_rightRows.map Grid.ofRows
private theorem box30328_11_gram6_right_eq : splitChild? row30328Orientation.signs box30328_11_gram6_run0 0 0 5 7 (-161703659423389) true = box30328_11_gram6_right := by decide +kernel

private def box30328_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram6_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram7_run0 : Option (Grid 12) := box30328_11_gram7_run0Rows.map Grid.ofRows
private theorem box30328_11_gram7_run0_eq : (box30328_11_gram6_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75)) = box30328_11_gram7_run0 := by decide +kernel

private theorem box30328_11_gram7_run : box30328_11_gram6_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75) = box30328_11_gram7_run0 :=
  box30328_11_gram7_run0_eq

private def box30328_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram7_run0 0 0 0 7 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram7_left : Option (Grid 12) := box30328_11_gram7_leftRows.map Grid.ofRows
private theorem box30328_11_gram7_left_eq : splitChild? row30328Orientation.signs box30328_11_gram7_run0 0 0 0 7 (89453929917238) false = box30328_11_gram7_left := by decide +kernel

private def box30328_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram7_run0 0 0 0 7 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram7_right : Option (Grid 12) := box30328_11_gram7_rightRows.map Grid.ofRows
private theorem box30328_11_gram7_right_eq : splitChild? row30328Orientation.signs box30328_11_gram7_run0 0 0 0 7 (89453929917238) true = box30328_11_gram7_right := by decide +kernel

private def box30328_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram7_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250))).map Grid.toRows)
private def box30328_11_gram8_run0 : Option (Grid 12) := box30328_11_gram8_run0Rows.map Grid.ofRows
private theorem box30328_11_gram8_run0_eq : (box30328_11_gram7_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250)) = box30328_11_gram8_run0 := by decide +kernel

private theorem box30328_11_gram8_run : box30328_11_gram7_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250) = box30328_11_gram8_run0 :=
  box30328_11_gram8_run0_eq

def box30328_11_gram8 : Tree 12 := .close 4 0x70a5a075a0727250
private theorem box30328_11_gram8_checked : box30328_11_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram8_run (by decide +kernel)

private def box30328_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram7_right.bind (run row30328Orientation.signs 31 0x70b5b075b07375a0b3a070a5ba75b073a372a07275a072a03270723070a5b385a07272a07230532053a770a5a07272a0a3703270a07272a0a07272507230))).map Grid.toRows)
private def box30328_11_gram9_run0 : Option (Grid 12) := box30328_11_gram9_run0Rows.map Grid.ofRows
private theorem box30328_11_gram9_run0_eq : (box30328_11_gram7_right.bind (run row30328Orientation.signs 31 0x70b5b075b07375a0b3a070a5ba75b073a372a07275a072a03270723070a5b385a07272a07230532053a770a5a07272a0a3703270a07272a0a07272507230)) = box30328_11_gram9_run0 := by decide +kernel

private theorem box30328_11_gram9_run : box30328_11_gram7_right.bind (run row30328Orientation.signs 31 0x70b5b075b07375a0b3a070a5ba75b073a372a07275a072a03270723070a5b385a07272a07230532053a770a5a07272a0a3703270a07272a0a07272507230) = box30328_11_gram9_run0 :=
  box30328_11_gram9_run0_eq

def box30328_11_gram9 : Tree 12 := .close 31 0x70b5b075b07375a0b3a070a5ba75b073a372a07275a072a03270723070a5b385a07272a07230532053a770a5a07272a0a3703270a07272a0a07272507230
private theorem box30328_11_gram9_checked : box30328_11_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram9_run (by decide +kernel)

def box30328_11_gram7 : Tree 12 := .split 3 0x72b5b2a5ba75 0 7 (89453929917238) box30328_11_gram8 box30328_11_gram9
private theorem box30328_11_gram7_checked : box30328_11_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram7_run box30328_11_gram7_left_eq box30328_11_gram7_right_eq box30328_11_gram8_checked box30328_11_gram9_checked

private def box30328_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075))).map Grid.toRows)
private def box30328_11_gram10_run0 : Option (Grid 12) := box30328_11_gram10_run0Rows.map Grid.ofRows
private theorem box30328_11_gram10_run0_eq : (box30328_11_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075)) = box30328_11_gram10_run0 := by decide +kernel

private theorem box30328_11_gram10_run : box30328_11_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075) = box30328_11_gram10_run0 :=
  box30328_11_gram10_run0_eq

def box30328_11_gram10 : Tree 12 := .close 4 0xb0a7a0b5ba75b075
private theorem box30328_11_gram10_checked : box30328_11_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram10_run (by decide +kernel)

def box30328_11_gram6 : Tree 12 := .split 3 0xa05250212150 5 7 (-161703659423389) box30328_11_gram7 box30328_11_gram10
private theorem box30328_11_gram6_checked : box30328_11_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram6_run box30328_11_gram6_left_eq box30328_11_gram6_right_eq box30328_11_gram7_checked box30328_11_gram10_checked

def box30328_11_gram4 : Tree 12 := .split 9 0x502121505021215050212150b05150212150 0 7 (66143816184664) box30328_11_gram5 box30328_11_gram6
private theorem box30328_11_gram4_checked : box30328_11_gram4.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram4_run box30328_11_gram4_left_eq box30328_11_gram4_right_eq box30328_11_gram5_checked box30328_11_gram6_checked

private def box30328_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram3_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_11_gram11_run0 : Option (Grid 12) := box30328_11_gram11_run0Rows.map Grid.ofRows
private theorem box30328_11_gram11_run0_eq : (box30328_11_gram3_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_11_gram11_run0 := by decide +kernel

private theorem box30328_11_gram11_run : box30328_11_gram3_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_11_gram11_run0 :=
  box30328_11_gram11_run0_eq

private def box30328_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram11_run0 0 0 0 7 (66143816184664) false).map Grid.toRows)
private def box30328_11_gram11_left : Option (Grid 12) := box30328_11_gram11_leftRows.map Grid.ofRows
private theorem box30328_11_gram11_left_eq : splitChild? row30328Orientation.signs box30328_11_gram11_run0 0 0 0 7 (66143816184664) false = box30328_11_gram11_left := by decide +kernel

private def box30328_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram11_run0 0 0 0 7 (66143816184664) true).map Grid.toRows)
private def box30328_11_gram11_right : Option (Grid 12) := box30328_11_gram11_rightRows.map Grid.ofRows
private theorem box30328_11_gram11_right_eq : splitChild? row30328Orientation.signs box30328_11_gram11_run0 0 0 0 7 (66143816184664) true = box30328_11_gram11_right := by decide +kernel

private def box30328_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram11_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_11_gram12_run0 : Option (Grid 12) := box30328_11_gram12_run0Rows.map Grid.ofRows
private theorem box30328_11_gram12_run0_eq : (box30328_11_gram11_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_11_gram12_run0 := by decide +kernel

private theorem box30328_11_gram12_run : box30328_11_gram11_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_11_gram12_run0 :=
  box30328_11_gram12_run0_eq

private def box30328_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram12_run0 0 0 5 7 (-161703659423389) false).map Grid.toRows)
private def box30328_11_gram12_left : Option (Grid 12) := box30328_11_gram12_leftRows.map Grid.ofRows
private theorem box30328_11_gram12_left_eq : splitChild? row30328Orientation.signs box30328_11_gram12_run0 0 0 5 7 (-161703659423389) false = box30328_11_gram12_left := by decide +kernel

private def box30328_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram12_run0 0 0 5 7 (-161703659423389) true).map Grid.toRows)
private def box30328_11_gram12_right : Option (Grid 12) := box30328_11_gram12_rightRows.map Grid.ofRows
private theorem box30328_11_gram12_right_eq : splitChild? row30328Orientation.signs box30328_11_gram12_run0 0 0 5 7 (-161703659423389) true = box30328_11_gram12_right := by decide +kernel

private def box30328_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram12_left.bind (run row30328Orientation.signs 25 0x70a5a075a072a05175a0a120721050a772b5b2a571a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_11_gram13_run0 : Option (Grid 12) := box30328_11_gram13_run0Rows.map Grid.ofRows
private theorem box30328_11_gram13_run0_eq : (box30328_11_gram12_left.bind (run row30328Orientation.signs 25 0x70a5a075a072a05175a0a120721050a772b5b2a571a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75)) = box30328_11_gram13_run0 := by decide +kernel

private theorem box30328_11_gram13_run : box30328_11_gram12_left.bind (run row30328Orientation.signs 25 0x70a5a075a072a05175a0a120721050a772b5b2a571a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75) = box30328_11_gram13_run0 :=
  box30328_11_gram13_run0_eq

def box30328_11_gram13 : Tree 12 := .close 25 0x70a5a075a072a05175a0a120721050a772b5b2a571a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75
private theorem box30328_11_gram13_checked : box30328_11_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram13_run (by decide +kernel)

private def box30328_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram12_right.bind (run row30328Orientation.signs 12 0x75b0b0a7a0b5a072b05272a0b210b0a772b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram14_run0 : Option (Grid 12) := box30328_11_gram14_run0Rows.map Grid.ofRows
private theorem box30328_11_gram14_run0_eq : (box30328_11_gram12_right.bind (run row30328Orientation.signs 12 0x75b0b0a7a0b5a072b05272a0b210b0a772b5a0b5b2a5ba75)) = box30328_11_gram14_run0 := by decide +kernel

private theorem box30328_11_gram14_run : box30328_11_gram12_right.bind (run row30328Orientation.signs 12 0x75b0b0a7a0b5a072b05272a0b210b0a772b5a0b5b2a5ba75) = box30328_11_gram14_run0 :=
  box30328_11_gram14_run0_eq

def box30328_11_gram14 : Tree 12 := .close 12 0x75b0b0a7a0b5a072b05272a0b210b0a772b5a0b5b2a5ba75
private theorem box30328_11_gram14_checked : box30328_11_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram14_run (by decide +kernel)

def box30328_11_gram12 : Tree 12 := .split 1 0xb073 5 7 (-161703659423389) box30328_11_gram13 box30328_11_gram14
private theorem box30328_11_gram12_checked : box30328_11_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram12_run box30328_11_gram12_left_eq box30328_11_gram12_right_eq box30328_11_gram13_checked box30328_11_gram14_checked

private def box30328_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram11_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_11_gram15_run0 : Option (Grid 12) := box30328_11_gram15_run0Rows.map Grid.ofRows
private theorem box30328_11_gram15_run0_eq : (box30328_11_gram11_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_11_gram15_run0 := by decide +kernel

private theorem box30328_11_gram15_run : box30328_11_gram11_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_11_gram15_run0 :=
  box30328_11_gram15_run0_eq

private def box30328_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram15_run0 0 0 5 7 (-161703659423389) false).map Grid.toRows)
private def box30328_11_gram15_left : Option (Grid 12) := box30328_11_gram15_leftRows.map Grid.ofRows
private theorem box30328_11_gram15_left_eq : splitChild? row30328Orientation.signs box30328_11_gram15_run0 0 0 5 7 (-161703659423389) false = box30328_11_gram15_left := by decide +kernel

private def box30328_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram15_run0 0 0 5 7 (-161703659423389) true).map Grid.toRows)
private def box30328_11_gram15_right : Option (Grid 12) := box30328_11_gram15_rightRows.map Grid.ofRows
private theorem box30328_11_gram15_right_eq : splitChild? row30328Orientation.signs box30328_11_gram15_run0 0 0 5 7 (-161703659423389) true = box30328_11_gram15_right := by decide +kernel

private def box30328_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram15_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram16_run0 : Option (Grid 12) := box30328_11_gram16_run0Rows.map Grid.ofRows
private theorem box30328_11_gram16_run0_eq : (box30328_11_gram15_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_11_gram16_run0 := by decide +kernel

private theorem box30328_11_gram16_run : box30328_11_gram15_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_11_gram16_run0 :=
  box30328_11_gram16_run0_eq

private def box30328_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram16_run0 0 0 0 5 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram16_left : Option (Grid 12) := box30328_11_gram16_leftRows.map Grid.ofRows
private theorem box30328_11_gram16_left_eq : splitChild? row30328Orientation.signs box30328_11_gram16_run0 0 0 0 5 (89453929917238) false = box30328_11_gram16_left := by decide +kernel

private def box30328_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram16_run0 0 0 0 5 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram16_right : Option (Grid 12) := box30328_11_gram16_rightRows.map Grid.ofRows
private theorem box30328_11_gram16_right_eq : splitChild? row30328Orientation.signs box30328_11_gram16_run0 0 0 0 5 (89453929917238) true = box30328_11_gram16_right := by decide +kernel

private def box30328_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram16_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_11_gram17_run0 : Option (Grid 12) := box30328_11_gram17_run0Rows.map Grid.ofRows
private theorem box30328_11_gram17_run0_eq : (box30328_11_gram16_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_11_gram17_run0 := by decide +kernel

private theorem box30328_11_gram17_run : box30328_11_gram16_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_11_gram17_run0 :=
  box30328_11_gram17_run0_eq

private def box30328_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram17_run0 0 0 0 7 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram17_left : Option (Grid 12) := box30328_11_gram17_leftRows.map Grid.ofRows
private theorem box30328_11_gram17_left_eq : splitChild? row30328Orientation.signs box30328_11_gram17_run0 0 0 0 7 (89453929917238) false = box30328_11_gram17_left := by decide +kernel

private def box30328_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram17_run0 0 0 0 7 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram17_right : Option (Grid 12) := box30328_11_gram17_rightRows.map Grid.ofRows
private theorem box30328_11_gram17_right_eq : splitChild? row30328Orientation.signs box30328_11_gram17_run0 0 0 0 7 (89453929917238) true = box30328_11_gram17_right := by decide +kernel

private theorem box30328_11_gram18_run : box30328_11_gram17_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram17_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram17_left

private def box30328_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram17_left 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram18_left : Option (Grid 12) := box30328_11_gram18_leftRows.map Grid.ofRows
private theorem box30328_11_gram18_left_eq : splitChild? row30328Orientation.signs box30328_11_gram17_left 0 0 5 7 (-183854079001750) false = box30328_11_gram18_left := by decide +kernel

private def box30328_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram17_left 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram18_right : Option (Grid 12) := box30328_11_gram18_rightRows.map Grid.ofRows
private theorem box30328_11_gram18_right_eq : splitChild? row30328Orientation.signs box30328_11_gram17_left 0 0 5 7 (-183854079001750) true = box30328_11_gram18_right := by decide +kernel

private def box30328_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram18_left.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_11_gram19_run0 : Option (Grid 12) := box30328_11_gram19_run0Rows.map Grid.ofRows
private theorem box30328_11_gram19_run0_eq : (box30328_11_gram18_left.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75)) = box30328_11_gram19_run0 := by decide +kernel

private theorem box30328_11_gram19_run : box30328_11_gram18_left.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75) = box30328_11_gram19_run0 :=
  box30328_11_gram19_run0_eq

def box30328_11_gram19 : Tree 12 := .close 9 0xa075a072a051721072b5a1b5b2a571a5ba75
private theorem box30328_11_gram19_checked : box30328_11_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram19_run (by decide +kernel)

private def box30328_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram18_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_11_gram20_run0 : Option (Grid 12) := box30328_11_gram20_run0Rows.map Grid.ofRows
private theorem box30328_11_gram20_run0_eq : (box30328_11_gram18_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075)) = box30328_11_gram20_run0 := by decide +kernel

private theorem box30328_11_gram20_run : box30328_11_gram18_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075) = box30328_11_gram20_run0 :=
  box30328_11_gram20_run0_eq

def box30328_11_gram20 : Tree 12 := .close 5 0x70b5b0a5ba75b075a075
private theorem box30328_11_gram20_checked : box30328_11_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram20_run (by decide +kernel)

def box30328_11_gram18 : Tree 12 := .split 0 0x0 5 7 (-183854079001750) box30328_11_gram19 box30328_11_gram20
private theorem box30328_11_gram18_checked : box30328_11_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram18_run box30328_11_gram18_left_eq box30328_11_gram18_right_eq box30328_11_gram19_checked box30328_11_gram20_checked

private def box30328_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram17_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_11_gram21_run0 : Option (Grid 12) := box30328_11_gram21_run0Rows.map Grid.ofRows
private theorem box30328_11_gram21_run0_eq : (box30328_11_gram17_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_11_gram21_run0 := by decide +kernel

private theorem box30328_11_gram21_run : box30328_11_gram17_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_11_gram21_run0 :=
  box30328_11_gram21_run0_eq

private def box30328_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram21_run0 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram21_left : Option (Grid 12) := box30328_11_gram21_leftRows.map Grid.ofRows
private theorem box30328_11_gram21_left_eq : splitChild? row30328Orientation.signs box30328_11_gram21_run0 0 0 5 7 (-183854079001750) false = box30328_11_gram21_left := by decide +kernel

private def box30328_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram21_run0 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram21_right : Option (Grid 12) := box30328_11_gram21_rightRows.map Grid.ofRows
private theorem box30328_11_gram21_right_eq : splitChild? row30328Orientation.signs box30328_11_gram21_run0 0 0 5 7 (-183854079001750) true = box30328_11_gram21_right := by decide +kernel

private def box30328_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram21_left.bind (run row30328Orientation.signs 32 0x53b731b771a5a1b071303120b310321031b771a5b073a072a1b0b3a07120721071a5b073a372a051a1b0b3a0321031b7b073a372a072b3a07210321031b7b073a372a072b3a032707120312072b5a372a072b0523270b21072b5b073b3a0b210b073b052b3a0b210b073a372a072b3a032707210b073b3a2a372a07232707120721071a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram22_run0 : Option (Grid 12) := box30328_11_gram22_run0Rows.map Grid.ofRows
private theorem box30328_11_gram22_run0_eq : (box30328_11_gram21_left.bind (run row30328Orientation.signs 32 0x53b731b771a5a1b071303120b310321031b771a5b073a072a1b0b3a07120721071a5b073a372a051a1b0b3a0321031b7b073a372a072b3a07210321031b7b073a372a072b3a032707120312072b5a372a072b0523270b21072b5b073b3a0b210b073b052b3a0b210b073a372a072b3a032707210b073b3a2a372a07232707120721071a5b052a051712072b5a1b5b2a5ba75)) = box30328_11_gram22_run0 := by decide +kernel

private def box30328_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram22_run0.bind (run row30328Orientation.signs 32 0x53b731b771a5a1b071303120b310321031b771a5b073a072a1b0b3a07120721071a5b073a372a051a1b0b3a0321031b7b073a372a072b3a07210321031b7b073a372a072b3a032707120312072b5a372a072))).map Grid.toRows)
private def box30328_11_gram22_run32 : Option (Grid 12) := box30328_11_gram22_run32Rows.map Grid.ofRows
private theorem box30328_11_gram22_run32_eq : (box30328_11_gram22_run0.bind (run row30328Orientation.signs 32 0x53b731b771a5a1b071303120b310321031b771a5b073a072a1b0b3a07120721071a5b073a372a051a1b0b3a0321031b7b073a372a072b3a07210321031b7b073a372a072b3a032707120312072b5a372a072)) = box30328_11_gram22_run32 := by decide +kernel

private def box30328_11_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram22_run32.bind (run row30328Orientation.signs 9 0x53b731b771a5a1b071303120b310321031b7))).map Grid.toRows)
private def box30328_11_gram22_run64 : Option (Grid 12) := box30328_11_gram22_run64Rows.map Grid.ofRows
private theorem box30328_11_gram22_run64_eq : (box30328_11_gram22_run32.bind (run row30328Orientation.signs 9 0x53b731b771a5a1b071303120b310321031b7)) = box30328_11_gram22_run64 := by decide +kernel

private theorem box30328_11_gram22_run : box30328_11_gram21_left.bind (run row30328Orientation.signs 73 0x53b731b771a5a1b071303120b310321031b771a5b073a072a1b0b3a07120721071a5b073a372a051a1b0b3a0321031b7b073a372a072b3a07210321031b7b073a372a072b3a032707120312072b5a372a072b0523270b21072b5b073b3a0b210b073b052b3a0b210b073a372a072b3a032707210b073b3a2a372a07232707120721071a5b052a051712072b5a1b5b2a5ba75) = box30328_11_gram22_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x53b731b771a5a1b071303120b310321031b771a5b073a072a1b0b3a07120721071a5b073a372a051a1b0b3a0321031b7b073a372a072b3a07210321031b7b073a372a072b3a032707120312072b5a372a072b0523270b21072b5b073b3a0b210b073b052b3a0b210b073a372a072b3a032707210b073b3a2a372a07232707120721071a5b052a051712072b5a1b5b2a5ba75 box30328_11_gram22_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x53b731b771a5a1b071303120b310321031b771a5b073a072a1b0b3a07120721071a5b073a372a051a1b0b3a0321031b7b073a372a072b3a07210321031b7b073a372a072b3a032707120312072b5a372a072 box30328_11_gram22_run32_eq (box30328_11_gram22_run64_eq))

private def box30328_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram22_run64 0 0 0 7 (101108986783525) false).map Grid.toRows)
private def box30328_11_gram22_left : Option (Grid 12) := box30328_11_gram22_leftRows.map Grid.ofRows
private theorem box30328_11_gram22_left_eq : splitChild? row30328Orientation.signs box30328_11_gram22_run64 0 0 0 7 (101108986783525) false = box30328_11_gram22_left := by decide +kernel

private def box30328_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram22_run64 0 0 0 7 (101108986783525) true).map Grid.toRows)
private def box30328_11_gram22_right : Option (Grid 12) := box30328_11_gram22_rightRows.map Grid.ofRows
private theorem box30328_11_gram22_right_eq : splitChild? row30328Orientation.signs box30328_11_gram22_run64 0 0 0 7 (101108986783525) true = box30328_11_gram22_right := by decide +kernel

private def box30328_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram22_left.bind (run row30328Orientation.signs 5 0x50b770b5b075b073b310))).map Grid.toRows)
private def box30328_11_gram23_run0 : Option (Grid 12) := box30328_11_gram23_run0Rows.map Grid.ofRows
private theorem box30328_11_gram23_run0_eq : (box30328_11_gram22_left.bind (run row30328Orientation.signs 5 0x50b770b5b075b073b310)) = box30328_11_gram23_run0 := by decide +kernel

private theorem box30328_11_gram23_run : box30328_11_gram22_left.bind (run row30328Orientation.signs 5 0x50b770b5b075b073b310) = box30328_11_gram23_run0 :=
  box30328_11_gram23_run0_eq

def box30328_11_gram23 : Tree 12 := .close 5 0x50b770b5b075b073b310
private theorem box30328_11_gram23_checked : box30328_11_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram23_run (by decide +kernel)

private def box30328_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram22_right.bind (run row30328Orientation.signs 32 0x532032105086327676b563856085658380536372607286b065b086503150532031207210321053b771a531a5b0738053a372a1726072b3707230713053203120b31072103210))).map Grid.toRows)
private def box30328_11_gram24_run0 : Option (Grid 12) := box30328_11_gram24_run0Rows.map Grid.ofRows
private theorem box30328_11_gram24_run0_eq : (box30328_11_gram22_right.bind (run row30328Orientation.signs 32 0x532032105086327676b563856085658380536372607286b065b086503150532031207210321053b771a531a5b0738053a372a1726072b3707230713053203120b31072103210)) = box30328_11_gram24_run0 := by decide +kernel

private def box30328_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram24_run0.bind (run row30328Orientation.signs 3 0x532032105086))).map Grid.toRows)
private def box30328_11_gram24_run32 : Option (Grid 12) := box30328_11_gram24_run32Rows.map Grid.ofRows
private theorem box30328_11_gram24_run32_eq : (box30328_11_gram24_run0.bind (run row30328Orientation.signs 3 0x532032105086)) = box30328_11_gram24_run32 := by decide +kernel

private theorem box30328_11_gram24_run : box30328_11_gram22_right.bind (run row30328Orientation.signs 35 0x532032105086327676b563856085658380536372607286b065b086503150532031207210321053b771a531a5b0738053a372a1726072b3707230713053203120b31072103210) = box30328_11_gram24_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x532032105086327676b563856085658380536372607286b065b086503150532031207210321053b771a531a5b0738053a372a1726072b3707230713053203120b31072103210 box30328_11_gram24_run0_eq (box30328_11_gram24_run32_eq)

def box30328_11_gram24 : Tree 12 := .close 35 0x532032105086327676b563856085658380536372607286b065b086503150532031207210321053b771a531a5b0738053a372a1726072b3707230713053203120b31072103210
private theorem box30328_11_gram24_checked : box30328_11_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram24_run (by decide +kernel)

def box30328_11_gram22 : Tree 12 := .split 73 0x53b731b771a5a1b071303120b310321031b771a5b073a072a1b0b3a07120721071a5b073a372a051a1b0b3a0321031b7b073a372a072b3a07210321031b7b073a372a072b3a032707120312072b5a372a072b0523270b21072b5b073b3a0b210b073b052b3a0b210b073a372a072b3a032707210b073b3a2a372a07232707120721071a5b052a051712072b5a1b5b2a5ba75 0 7 (101108986783525) box30328_11_gram23 box30328_11_gram24
private theorem box30328_11_gram22_checked : box30328_11_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram22_run box30328_11_gram22_left_eq box30328_11_gram22_right_eq box30328_11_gram23_checked box30328_11_gram24_checked

private def box30328_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram21_right.bind (run row30328Orientation.signs 20 0xa075a053a372a072a051532053b772b5b3a2a372b27132707120721071a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram25_run0 : Option (Grid 12) := box30328_11_gram25_run0Rows.map Grid.ofRows
private theorem box30328_11_gram25_run0_eq : (box30328_11_gram21_right.bind (run row30328Orientation.signs 20 0xa075a053a372a072a051532053b772b5b3a2a372b27132707120721071a5712072b5a1b5b2a5ba75)) = box30328_11_gram25_run0 := by decide +kernel

private theorem box30328_11_gram25_run : box30328_11_gram21_right.bind (run row30328Orientation.signs 20 0xa075a053a372a072a051532053b772b5b3a2a372b27132707120721071a5712072b5a1b5b2a5ba75) = box30328_11_gram25_run0 :=
  box30328_11_gram25_run0_eq

def box30328_11_gram25 : Tree 12 := .close 20 0xa075a053a372a072a051532053b772b5b3a2a372b27132707120721071a5712072b5a1b5b2a5ba75
private theorem box30328_11_gram25_checked : box30328_11_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram25_run (by decide +kernel)

def box30328_11_gram21 : Tree 12 := .split 2 0x80737230 5 7 (-183854079001750) box30328_11_gram22 box30328_11_gram25
private theorem box30328_11_gram21_checked : box30328_11_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram21_run box30328_11_gram21_left_eq box30328_11_gram21_right_eq box30328_11_gram22_checked box30328_11_gram25_checked

def box30328_11_gram17 : Tree 12 := .split 3 0xb052a0512150 0 7 (89453929917238) box30328_11_gram18 box30328_11_gram21
private theorem box30328_11_gram17_checked : box30328_11_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram17_run box30328_11_gram17_left_eq box30328_11_gram17_right_eq box30328_11_gram18_checked box30328_11_gram21_checked

private def box30328_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram16_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_11_gram26_run0 : Option (Grid 12) := box30328_11_gram26_run0Rows.map Grid.ofRows
private theorem box30328_11_gram26_run0_eq : (box30328_11_gram16_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_11_gram26_run0 := by decide +kernel

private theorem box30328_11_gram26_run : box30328_11_gram16_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_11_gram26_run0 :=
  box30328_11_gram26_run0_eq

private def box30328_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram26_run0 0 0 0 7 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram26_left : Option (Grid 12) := box30328_11_gram26_leftRows.map Grid.ofRows
private theorem box30328_11_gram26_left_eq : splitChild? row30328Orientation.signs box30328_11_gram26_run0 0 0 0 7 (89453929917238) false = box30328_11_gram26_left := by decide +kernel

private def box30328_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram26_run0 0 0 0 7 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram26_right : Option (Grid 12) := box30328_11_gram26_rightRows.map Grid.ofRows
private theorem box30328_11_gram26_right_eq : splitChild? row30328Orientation.signs box30328_11_gram26_run0 0 0 0 7 (89453929917238) true = box30328_11_gram26_right := by decide +kernel

private theorem box30328_11_gram27_run : box30328_11_gram26_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram26_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram26_left

private def box30328_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram26_left 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram27_left : Option (Grid 12) := box30328_11_gram27_leftRows.map Grid.ofRows
private theorem box30328_11_gram27_left_eq : splitChild? row30328Orientation.signs box30328_11_gram26_left 0 0 5 7 (-183854079001750) false = box30328_11_gram27_left := by decide +kernel

private def box30328_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram26_left 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram27_right : Option (Grid 12) := box30328_11_gram27_rightRows.map Grid.ofRows
private theorem box30328_11_gram27_right_eq : splitChild? row30328Orientation.signs box30328_11_gram26_left 0 0 5 7 (-183854079001750) true = box30328_11_gram27_right := by decide +kernel

private def box30328_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram27_left.bind (run row30328Orientation.signs 32 0x91849163816393a29872a372917281729362635261528732653297a093a082b692a66385876565838653a25390a2a672a3726372a07265b05320b2107210321053b792a66072b071a6b0ba70317021707120b310721031b772b571a56072b052b271b071a051b3a0a120721071a5b073b3a2a672a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_11_gram28_run0 : Option (Grid 12) := box30328_11_gram28_run0Rows.map Grid.ofRows
private theorem box30328_11_gram28_run0_eq : (box30328_11_gram27_left.bind (run row30328Orientation.signs 32 0x91849163816393a29872a372917281729362635261528732653297a093a082b692a66385876565838653a25390a2a672a3726372a07265b05320b2107210321053b792a66072b071a6b0ba70317021707120b310721031b772b571a56072b052b271b071a051b3a0a120721071a5b073b3a2a672a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75)) = box30328_11_gram28_run0 := by decide +kernel

private def box30328_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram28_run0.bind (run row30328Orientation.signs 32 0x91849163816393a29872a372917281729362635261528732653297a093a082b692a66385876565838653a25390a2a672a3726372a07265b05320b2107210321053b792a66072b071a6b0ba703170))).map Grid.toRows)
private def box30328_11_gram28_run32 : Option (Grid 12) := box30328_11_gram28_run32Rows.map Grid.ofRows
private theorem box30328_11_gram28_run32_eq : (box30328_11_gram28_run0.bind (run row30328Orientation.signs 32 0x91849163816393a29872a372917281729362635261528732653297a093a082b692a66385876565838653a25390a2a672a3726372a07265b05320b2107210321053b792a66072b071a6b0ba703170)) = box30328_11_gram28_run32 := by decide +kernel

private def box30328_11_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram28_run32.bind (run row30328Orientation.signs 7 0x91849163816393a29872a3729172))).map Grid.toRows)
private def box30328_11_gram28_run64 : Option (Grid 12) := box30328_11_gram28_run64Rows.map Grid.ofRows
private theorem box30328_11_gram28_run64_eq : (box30328_11_gram28_run32.bind (run row30328Orientation.signs 7 0x91849163816393a29872a3729172)) = box30328_11_gram28_run64 := by decide +kernel

private theorem box30328_11_gram28_run : box30328_11_gram27_left.bind (run row30328Orientation.signs 71 0x91849163816393a29872a372917281729362635261528732653297a093a082b692a66385876565838653a25390a2a672a3726372a07265b05320b2107210321053b792a66072b071a6b0ba70317021707120b310721031b772b571a56072b052b271b071a051b3a0a120721071a5b073b3a2a672a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75) = box30328_11_gram28_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x91849163816393a29872a372917281729362635261528732653297a093a082b692a66385876565838653a25390a2a672a3726372a07265b05320b2107210321053b792a66072b071a6b0ba70317021707120b310721031b772b571a56072b052b271b071a051b3a0a120721071a5b073b3a2a672a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75 box30328_11_gram28_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x91849163816393a29872a372917281729362635261528732653297a093a082b692a66385876565838653a25390a2a672a3726372a07265b05320b2107210321053b792a66072b071a6b0ba703170 box30328_11_gram28_run32_eq (box30328_11_gram28_run64_eq))

def box30328_11_gram28 : Tree 12 := .close 71 0x91849163816393a29872a372917281729362635261528732653297a093a082b692a66385876565838653a25390a2a672a3726372a07265b05320b2107210321053b792a66072b071a6b0ba70317021707120b310721031b772b571a56072b052b271b071a051b3a0a120721071a5b073b3a2a672a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75
private theorem box30328_11_gram28_checked : box30328_11_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram28_run (by decide +kernel)

private def box30328_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram27_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_11_gram29_run0 : Option (Grid 12) := box30328_11_gram29_run0Rows.map Grid.ofRows
private theorem box30328_11_gram29_run0_eq : (box30328_11_gram27_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75)) = box30328_11_gram29_run0 := by decide +kernel

private theorem box30328_11_gram29_run : box30328_11_gram27_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75) = box30328_11_gram29_run0 :=
  box30328_11_gram29_run0_eq

def box30328_11_gram29 : Tree 12 := .close 7 0x50717150712072b5b2a571a5ba75
private theorem box30328_11_gram29_checked : box30328_11_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram29_run (by decide +kernel)

def box30328_11_gram27 : Tree 12 := .split 0 0x0 5 7 (-183854079001750) box30328_11_gram28 box30328_11_gram29
private theorem box30328_11_gram27_checked : box30328_11_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram27_run box30328_11_gram27_left_eq box30328_11_gram27_right_eq box30328_11_gram28_checked box30328_11_gram29_checked

private def box30328_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram26_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_11_gram30_run0 : Option (Grid 12) := box30328_11_gram30_run0Rows.map Grid.ofRows
private theorem box30328_11_gram30_run0_eq : (box30328_11_gram26_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_11_gram30_run0 := by decide +kernel

private theorem box30328_11_gram30_run : box30328_11_gram26_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_11_gram30_run0 :=
  box30328_11_gram30_run0_eq

private def box30328_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram30_run0 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram30_left : Option (Grid 12) := box30328_11_gram30_leftRows.map Grid.ofRows
private theorem box30328_11_gram30_left_eq : splitChild? row30328Orientation.signs box30328_11_gram30_run0 0 0 5 7 (-183854079001750) false = box30328_11_gram30_left := by decide +kernel

private def box30328_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram30_run0 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram30_right : Option (Grid 12) := box30328_11_gram30_rightRows.map Grid.ofRows
private theorem box30328_11_gram30_right_eq : splitChild? row30328Orientation.signs box30328_11_gram30_run0 0 0 5 7 (-183854079001750) true = box30328_11_gram30_right := by decide +kernel

private def box30328_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram30_left.bind (run row30328Orientation.signs 10 0xb073a072b3a7a372327071a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram31_run0 : Option (Grid 12) := box30328_11_gram31_run0Rows.map Grid.ofRows
private theorem box30328_11_gram31_run0_eq : (box30328_11_gram30_left.bind (run row30328Orientation.signs 10 0xb073a072b3a7a372327071a572b5a1b5b2a5ba75)) = box30328_11_gram31_run0 := by decide +kernel

private theorem box30328_11_gram31_run : box30328_11_gram30_left.bind (run row30328Orientation.signs 10 0xb073a072b3a7a372327071a572b5a1b5b2a5ba75) = box30328_11_gram31_run0 :=
  box30328_11_gram31_run0_eq

private def box30328_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram31_run0 0 0 0 5 (101108986783525) false).map Grid.toRows)
private def box30328_11_gram31_left : Option (Grid 12) := box30328_11_gram31_leftRows.map Grid.ofRows
private theorem box30328_11_gram31_left_eq : splitChild? row30328Orientation.signs box30328_11_gram31_run0 0 0 0 5 (101108986783525) false = box30328_11_gram31_left := by decide +kernel

private def box30328_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram31_run0 0 0 0 5 (101108986783525) true).map Grid.toRows)
private def box30328_11_gram31_right : Option (Grid 12) := box30328_11_gram31_rightRows.map Grid.ofRows
private theorem box30328_11_gram31_right_eq : splitChild? row30328Orientation.signs box30328_11_gram31_run0 0 0 0 5 (101108986783525) true = box30328_11_gram31_right := by decide +kernel

private def box30328_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram31_left.bind (run row30328Orientation.signs 32 0x856285323210827665838753865382536372635287b065b08650315082305320321053b772b5b073805365b2b250315053203120b310321053b731b7b073b3a0b073a372a0726072a051b3a0a1207210321031b772b571a5a072b052a051b3a0a1203120b2107210b073a372a072b3a0a370327071207210b052a0512150))).map Grid.toRows)
private def box30328_11_gram32_run0 : Option (Grid 12) := box30328_11_gram32_run0Rows.map Grid.ofRows
private theorem box30328_11_gram32_run0_eq : (box30328_11_gram31_left.bind (run row30328Orientation.signs 32 0x856285323210827665838753865382536372635287b065b08650315082305320321053b772b5b073805365b2b250315053203120b310321053b731b7b073b3a0b073a372a0726072a051b3a0a1207210321031b772b571a5a072b052a051b3a0a1203120b2107210b073a372a072b3a0a370327071207210b052a0512150)) = box30328_11_gram32_run0 := by decide +kernel

private def box30328_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram32_run0.bind (run row30328Orientation.signs 31 0x856285323210827665838753865382536372635287b065b08650315082305320321053b772b5b073805365b2b250315053203120b310321053b731b7b073))).map Grid.toRows)
private def box30328_11_gram32_run32 : Option (Grid 12) := box30328_11_gram32_run32Rows.map Grid.ofRows
private theorem box30328_11_gram32_run32_eq : (box30328_11_gram32_run0.bind (run row30328Orientation.signs 31 0x856285323210827665838753865382536372635287b065b08650315082305320321053b772b5b073805365b2b250315053203120b310321053b731b7b073)) = box30328_11_gram32_run32 := by decide +kernel

private theorem box30328_11_gram32_run : box30328_11_gram31_left.bind (run row30328Orientation.signs 63 0x856285323210827665838753865382536372635287b065b08650315082305320321053b772b5b073805365b2b250315053203120b310321053b731b7b073b3a0b073a372a0726072a051b3a0a1207210321031b772b571a5a072b052a051b3a0a1203120b2107210b073a372a072b3a0a370327071207210b052a0512150) = box30328_11_gram32_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x856285323210827665838753865382536372635287b065b08650315082305320321053b772b5b073805365b2b250315053203120b310321053b731b7b073b3a0b073a372a0726072a051b3a0a1207210321031b772b571a5a072b052a051b3a0a1203120b2107210b073a372a072b3a0a370327071207210b052a0512150 box30328_11_gram32_run0_eq (box30328_11_gram32_run32_eq)

def box30328_11_gram32 : Tree 12 := .close 63 0x856285323210827665838753865382536372635287b065b08650315082305320321053b772b5b073805365b2b250315053203120b310321053b731b7b073b3a0b073a372a0726072a051b3a0a1207210321031b772b571a5a072b052a051b3a0a1203120b2107210b073a372a072b3a0a370327071207210b052a0512150
private theorem box30328_11_gram32_checked : box30328_11_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram32_run (by decide +kernel)

private def box30328_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram31_right.bind (run row30328Orientation.signs 32 0x8073806363826372876286528052605276328250852063b882b680b6608565838073876286b065b08650805380526532603265b0825363725320321072b5315082305320b210321053b731b7b07365b2b250b31031b7b073b31031b771a5b073a172607271b0b3a072b5b073a372a072b3a03270b25072b5b073b052b3a0b210b073b3a0a3703120b0a5b052a0512150))).map Grid.toRows)
private def box30328_11_gram33_run0 : Option (Grid 12) := box30328_11_gram33_run0Rows.map Grid.ofRows
private theorem box30328_11_gram33_run0_eq : (box30328_11_gram31_right.bind (run row30328Orientation.signs 32 0x8073806363826372876286528052605276328250852063b882b680b6608565838073876286b065b08650805380526532603265b0825363725320321072b5315082305320b210321053b731b7b07365b2b250b31031b7b073b31031b771a5b073a172607271b0b3a072b5b073a372a072b3a03270b25072b5b073b052b3a0b210b073b3a0a3703120b0a5b052a0512150)) = box30328_11_gram33_run0 := by decide +kernel

private def box30328_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram33_run0.bind (run row30328Orientation.signs 32 0x8073806363826372876286528052605276328250852063b882b680b6608565838073876286b065b08650805380526532603265b0825363725320321072b5315082305320b210321053b731b7b07365b2))).map Grid.toRows)
private def box30328_11_gram33_run32 : Option (Grid 12) := box30328_11_gram33_run32Rows.map Grid.ofRows
private theorem box30328_11_gram33_run32_eq : (box30328_11_gram33_run0.bind (run row30328Orientation.signs 32 0x8073806363826372876286528052605276328250852063b882b680b6608565838073876286b065b08650805380526532603265b0825363725320321072b5315082305320b210321053b731b7b07365b2)) = box30328_11_gram33_run32 := by decide +kernel

private def box30328_11_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram33_run32.bind (run row30328Orientation.signs 8 0x80738063638263728762865280526052))).map Grid.toRows)
private def box30328_11_gram33_run64 : Option (Grid 12) := box30328_11_gram33_run64Rows.map Grid.ofRows
private theorem box30328_11_gram33_run64_eq : (box30328_11_gram33_run32.bind (run row30328Orientation.signs 8 0x80738063638263728762865280526052)) = box30328_11_gram33_run64 := by decide +kernel

private theorem box30328_11_gram33_run : box30328_11_gram31_right.bind (run row30328Orientation.signs 72 0x8073806363826372876286528052605276328250852063b882b680b6608565838073876286b065b08650805380526532603265b0825363725320321072b5315082305320b210321053b731b7b07365b2b250b31031b7b073b31031b771a5b073a172607271b0b3a072b5b073a372a072b3a03270b25072b5b073b052b3a0b210b073b3a0a3703120b0a5b052a0512150) = box30328_11_gram33_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x8073806363826372876286528052605276328250852063b882b680b6608565838073876286b065b08650805380526532603265b0825363725320321072b5315082305320b210321053b731b7b07365b2b250b31031b7b073b31031b771a5b073a172607271b0b3a072b5b073a372a072b3a03270b25072b5b073b052b3a0b210b073b3a0a3703120b0a5b052a0512150 box30328_11_gram33_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x8073806363826372876286528052605276328250852063b882b680b6608565838073876286b065b08650805380526532603265b0825363725320321072b5315082305320b210321053b731b7b07365b2 box30328_11_gram33_run32_eq (box30328_11_gram33_run64_eq))

def box30328_11_gram33 : Tree 12 := .close 72 0x8073806363826372876286528052605276328250852063b882b680b6608565838073876286b065b08650805380526532603265b0825363725320321072b5315082305320b210321053b731b7b07365b2b250b31031b7b073b31031b771a5b073a172607271b0b3a072b5b073a372a072b3a03270b25072b5b073b052b3a0b210b073b3a0a3703120b0a5b052a0512150
private theorem box30328_11_gram33_checked : box30328_11_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram33_run (by decide +kernel)

def box30328_11_gram31 : Tree 12 := .split 10 0xb073a072b3a7a372327071a572b5a1b5b2a5ba75 0 5 (101108986783525) box30328_11_gram32 box30328_11_gram33
private theorem box30328_11_gram31_checked : box30328_11_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram31_run box30328_11_gram31_left_eq box30328_11_gram31_right_eq box30328_11_gram32_checked box30328_11_gram33_checked

private def box30328_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram30_right.bind (run row30328Orientation.signs 32 0x8762873282b6867587a3a8538253a37265b082305320321053b7b073607231702170b310721031b772b571a5b073a172b052b3a07120b21072b5b073b052b3a0b210b073b3a2a372a072b052a0513270721071a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram34_run0 : Option (Grid 12) := box30328_11_gram34_run0Rows.map Grid.ofRows
private theorem box30328_11_gram34_run0_eq : (box30328_11_gram30_right.bind (run row30328Orientation.signs 32 0x8762873282b6867587a3a8538253a37265b082305320321053b7b073607231702170b310721031b772b571a5b073a172b052b3a07120b21072b5b073b052b3a0b210b073b3a2a372a072b052a0513270721071a5a8b572b5a1b5b2a5ba75)) = box30328_11_gram34_run0 := by decide +kernel

private def box30328_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram34_run0.bind (run row30328Orientation.signs 15 0x8762873282b6867587a3a8538253a37265b082305320321053b7b0736072))).map Grid.toRows)
private def box30328_11_gram34_run32 : Option (Grid 12) := box30328_11_gram34_run32Rows.map Grid.ofRows
private theorem box30328_11_gram34_run32_eq : (box30328_11_gram34_run0.bind (run row30328Orientation.signs 15 0x8762873282b6867587a3a8538253a37265b082305320321053b7b0736072)) = box30328_11_gram34_run32 := by decide +kernel

private theorem box30328_11_gram34_run : box30328_11_gram30_right.bind (run row30328Orientation.signs 47 0x8762873282b6867587a3a8538253a37265b082305320321053b7b073607231702170b310721031b772b571a5b073a172b052b3a07120b21072b5b073b052b3a0b210b073b3a2a372a072b052a0513270721071a5a8b572b5a1b5b2a5ba75) = box30328_11_gram34_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x8762873282b6867587a3a8538253a37265b082305320321053b7b073607231702170b310721031b772b571a5b073a172b052b3a07120b21072b5b073b052b3a0b210b073b3a2a372a072b052a0513270721071a5a8b572b5a1b5b2a5ba75 box30328_11_gram34_run0_eq (box30328_11_gram34_run32_eq)

def box30328_11_gram34 : Tree 12 := .close 47 0x8762873282b6867587a3a8538253a37265b082305320321053b7b073607231702170b310721031b772b571a5b073a172b052b3a07120b21072b5b073b052b3a0b210b073b3a2a372a072b052a0513270721071a5a8b572b5a1b5b2a5ba75
private theorem box30328_11_gram34_checked : box30328_11_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram34_run (by decide +kernel)

def box30328_11_gram30 : Tree 12 := .split 2 0x80737230 5 7 (-183854079001750) box30328_11_gram31 box30328_11_gram34
private theorem box30328_11_gram30_checked : box30328_11_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram30_run box30328_11_gram30_left_eq box30328_11_gram30_right_eq box30328_11_gram31_checked box30328_11_gram34_checked

def box30328_11_gram26 : Tree 12 := .split 2 0x31202150 0 7 (89453929917238) box30328_11_gram27 box30328_11_gram30
private theorem box30328_11_gram26_checked : box30328_11_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram26_run box30328_11_gram26_left_eq box30328_11_gram26_right_eq box30328_11_gram27_checked box30328_11_gram30_checked

def box30328_11_gram16 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (89453929917238) box30328_11_gram17 box30328_11_gram26
private theorem box30328_11_gram16_checked : box30328_11_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram16_run box30328_11_gram16_left_eq box30328_11_gram16_right_eq box30328_11_gram17_checked box30328_11_gram26_checked

private def box30328_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_11_gram35_run0 : Option (Grid 12) := box30328_11_gram35_run0Rows.map Grid.ofRows
private theorem box30328_11_gram35_run0_eq : (box30328_11_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_11_gram35_run0 := by decide +kernel

private theorem box30328_11_gram35_run : box30328_11_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_11_gram35_run0 :=
  box30328_11_gram35_run0_eq

private def box30328_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram35_run0 0 0 0 5 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram35_left : Option (Grid 12) := box30328_11_gram35_leftRows.map Grid.ofRows
private theorem box30328_11_gram35_left_eq : splitChild? row30328Orientation.signs box30328_11_gram35_run0 0 0 0 5 (89453929917238) false = box30328_11_gram35_left := by decide +kernel

private def box30328_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram35_run0 0 0 0 5 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram35_right : Option (Grid 12) := box30328_11_gram35_rightRows.map Grid.ofRows
private theorem box30328_11_gram35_right_eq : splitChild? row30328Orientation.signs box30328_11_gram35_run0 0 0 0 5 (89453929917238) true = box30328_11_gram35_right := by decide +kernel

private def box30328_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram35_left.bind (run row30328Orientation.signs 4 0xb0a7a052b0512150))).map Grid.toRows)
private def box30328_11_gram36_run0 : Option (Grid 12) := box30328_11_gram36_run0Rows.map Grid.ofRows
private theorem box30328_11_gram36_run0_eq : (box30328_11_gram35_left.bind (run row30328Orientation.signs 4 0xb0a7a052b0512150)) = box30328_11_gram36_run0 := by decide +kernel

private theorem box30328_11_gram36_run : box30328_11_gram35_left.bind (run row30328Orientation.signs 4 0xb0a7a052b0512150) = box30328_11_gram36_run0 :=
  box30328_11_gram36_run0_eq

private def box30328_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram36_run0 0 0 0 7 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram36_left : Option (Grid 12) := box30328_11_gram36_leftRows.map Grid.ofRows
private theorem box30328_11_gram36_left_eq : splitChild? row30328Orientation.signs box30328_11_gram36_run0 0 0 0 7 (89453929917238) false = box30328_11_gram36_left := by decide +kernel

private def box30328_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram36_run0 0 0 0 7 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram36_right : Option (Grid 12) := box30328_11_gram36_rightRows.map Grid.ofRows
private theorem box30328_11_gram36_right_eq : splitChild? row30328Orientation.signs box30328_11_gram36_run0 0 0 0 7 (89453929917238) true = box30328_11_gram36_right := by decide +kernel

private def box30328_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram36_left.bind (run row30328Orientation.signs 5 0xb07575b0b0a7a07272a0))).map Grid.toRows)
private def box30328_11_gram37_run0 : Option (Grid 12) := box30328_11_gram37_run0Rows.map Grid.ofRows
private theorem box30328_11_gram37_run0_eq : (box30328_11_gram36_left.bind (run row30328Orientation.signs 5 0xb07575b0b0a7a07272a0)) = box30328_11_gram37_run0 := by decide +kernel

private theorem box30328_11_gram37_run : box30328_11_gram36_left.bind (run row30328Orientation.signs 5 0xb07575b0b0a7a07272a0) = box30328_11_gram37_run0 :=
  box30328_11_gram37_run0_eq

def box30328_11_gram37 : Tree 12 := .close 5 0xb07575b0b0a7a07272a0
private theorem box30328_11_gram37_checked : box30328_11_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram37_run (by decide +kernel)

private def box30328_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram36_right.bind (run row30328Orientation.signs 26 0x10733172715272513270725071203120721071a5a1b771a532707120a1b771a572a07120a1b7a0b7a07272a07120a07272507230))).map Grid.toRows)
private def box30328_11_gram38_run0 : Option (Grid 12) := box30328_11_gram38_run0Rows.map Grid.ofRows
private theorem box30328_11_gram38_run0_eq : (box30328_11_gram36_right.bind (run row30328Orientation.signs 26 0x10733172715272513270725071203120721071a5a1b771a532707120a1b771a572a07120a1b7a0b7a07272a07120a07272507230)) = box30328_11_gram38_run0 := by decide +kernel

private theorem box30328_11_gram38_run : box30328_11_gram36_right.bind (run row30328Orientation.signs 26 0x10733172715272513270725071203120721071a5a1b771a532707120a1b771a572a07120a1b7a0b7a07272a07120a07272507230) = box30328_11_gram38_run0 :=
  box30328_11_gram38_run0_eq

def box30328_11_gram38 : Tree 12 := .close 26 0x10733172715272513270725071203120721071a5a1b771a532707120a1b771a572a07120a1b7a0b7a07272a07120a07272507230
private theorem box30328_11_gram38_checked : box30328_11_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram38_run (by decide +kernel)

def box30328_11_gram36 : Tree 12 := .split 4 0xb0a7a052b0512150 0 7 (89453929917238) box30328_11_gram37 box30328_11_gram38
private theorem box30328_11_gram36_checked : box30328_11_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram36_run box30328_11_gram36_left_eq box30328_11_gram36_right_eq box30328_11_gram37_checked box30328_11_gram38_checked

private def box30328_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram35_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_11_gram39_run0 : Option (Grid 12) := box30328_11_gram39_run0Rows.map Grid.ofRows
private theorem box30328_11_gram39_run0_eq : (box30328_11_gram35_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_11_gram39_run0 := by decide +kernel

private theorem box30328_11_gram39_run : box30328_11_gram35_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_11_gram39_run0 :=
  box30328_11_gram39_run0_eq

private def box30328_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram39_run0 0 0 0 7 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram39_left : Option (Grid 12) := box30328_11_gram39_leftRows.map Grid.ofRows
private theorem box30328_11_gram39_left_eq : splitChild? row30328Orientation.signs box30328_11_gram39_run0 0 0 0 7 (89453929917238) false = box30328_11_gram39_left := by decide +kernel

private def box30328_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram39_run0 0 0 0 7 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram39_right : Option (Grid 12) := box30328_11_gram39_rightRows.map Grid.ofRows
private theorem box30328_11_gram39_right_eq : splitChild? row30328Orientation.signs box30328_11_gram39_run0 0 0 0 7 (89453929917238) true = box30328_11_gram39_right := by decide +kernel

private def box30328_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram39_left.bind (run row30328Orientation.signs 26 0xa075a0727251a05172a07150a1207120a0b772b5a072b052b210b0a772b5a051b210a1b7b0a771a5a051a1b771a5a1b771207250))).map Grid.toRows)
private def box30328_11_gram40_run0 : Option (Grid 12) := box30328_11_gram40_run0Rows.map Grid.ofRows
private theorem box30328_11_gram40_run0_eq : (box30328_11_gram39_left.bind (run row30328Orientation.signs 26 0xa075a0727251a05172a07150a1207120a0b772b5a072b052b210b0a772b5a051b210a1b7b0a771a5a051a1b771a5a1b771207250)) = box30328_11_gram40_run0 := by decide +kernel

private theorem box30328_11_gram40_run : box30328_11_gram39_left.bind (run row30328Orientation.signs 26 0xa075a0727251a05172a07150a1207120a0b772b5a072b052b210b0a772b5a051b210a1b7b0a771a5a051a1b771a5a1b771207250) = box30328_11_gram40_run0 :=
  box30328_11_gram40_run0_eq

def box30328_11_gram40 : Tree 12 := .close 26 0xa075a0727251a05172a07150a1207120a0b772b5a072b052b210b0a772b5a051b210a1b7b0a771a5a051a1b771a5a1b771207250
private theorem box30328_11_gram40_checked : box30328_11_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram40_run (by decide +kernel)

private def box30328_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram39_right.bind (run row30328Orientation.signs 32 0x7051752121707250715075207120721072b571a575b0a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051b210a1b7b0a7a072b052a0517120b210a1b7b0a771a5a05172a0a1b771a5a051a1b77120a07272507230))).map Grid.toRows)
private def box30328_11_gram41_run0 : Option (Grid 12) := box30328_11_gram41_run0Rows.map Grid.ofRows
private theorem box30328_11_gram41_run0_eq : (box30328_11_gram39_right.bind (run row30328Orientation.signs 32 0x7051752121707250715075207120721072b571a575b0a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051b210a1b7b0a7a072b052a0517120b210a1b7b0a771a5a05172a0a1b771a5a051a1b77120a07272507230)) = box30328_11_gram41_run0 := by decide +kernel

private def box30328_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram41_run0.bind (run row30328Orientation.signs 12 0x7051752121707250715075207120721072b571a575b0a120))).map Grid.toRows)
private def box30328_11_gram41_run32 : Option (Grid 12) := box30328_11_gram41_run32Rows.map Grid.ofRows
private theorem box30328_11_gram41_run32_eq : (box30328_11_gram41_run0.bind (run row30328Orientation.signs 12 0x7051752121707250715075207120721072b571a575b0a120)) = box30328_11_gram41_run32 := by decide +kernel

private theorem box30328_11_gram41_run : box30328_11_gram39_right.bind (run row30328Orientation.signs 44 0x7051752121707250715075207120721072b571a575b0a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051b210a1b7b0a7a072b052a0517120b210a1b7b0a771a5a05172a0a1b771a5a051a1b77120a07272507230) = box30328_11_gram41_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x7051752121707250715075207120721072b571a575b0a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051b210a1b7b0a7a072b052a0517120b210a1b7b0a771a5a05172a0a1b771a5a051a1b77120a07272507230 box30328_11_gram41_run0_eq (box30328_11_gram41_run32_eq)

def box30328_11_gram41 : Tree 12 := .close 44 0x7051752121707250715075207120721072b571a575b0a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051b210a1b7b0a7a072b052a0517120b210a1b7b0a771a5a05172a0a1b771a5a051a1b77120a07272507230
private theorem box30328_11_gram41_checked : box30328_11_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram41_run (by decide +kernel)

def box30328_11_gram39 : Tree 12 := .split 1 0x2150 0 7 (89453929917238) box30328_11_gram40 box30328_11_gram41
private theorem box30328_11_gram39_checked : box30328_11_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram39_run box30328_11_gram39_left_eq box30328_11_gram39_right_eq box30328_11_gram40_checked box30328_11_gram41_checked

def box30328_11_gram35 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (89453929917238) box30328_11_gram36 box30328_11_gram39
private theorem box30328_11_gram35_checked : box30328_11_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram35_run box30328_11_gram35_left_eq box30328_11_gram35_right_eq box30328_11_gram36_checked box30328_11_gram39_checked

def box30328_11_gram15 : Tree 12 := .split 1 0x7230 5 7 (-161703659423389) box30328_11_gram16 box30328_11_gram35
private theorem box30328_11_gram15_checked : box30328_11_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram15_run box30328_11_gram15_left_eq box30328_11_gram15_right_eq box30328_11_gram16_checked box30328_11_gram35_checked

def box30328_11_gram11 : Tree 12 := .split 1 0x2150 0 7 (66143816184664) box30328_11_gram12 box30328_11_gram15
private theorem box30328_11_gram11_checked : box30328_11_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram11_run box30328_11_gram11_left_eq box30328_11_gram11_right_eq box30328_11_gram12_checked box30328_11_gram15_checked

def box30328_11_gram3 : Tree 12 := .split 0 0x0 0 5 (66143816184664) box30328_11_gram4 box30328_11_gram11
private theorem box30328_11_gram3_checked : box30328_11_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram3_run box30328_11_gram3_left_eq box30328_11_gram3_right_eq box30328_11_gram4_checked box30328_11_gram11_checked

private def box30328_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram2_right.bind (run row30328Orientation.signs 8 0x607272a66075a6b765b765a772a5ba75))).map Grid.toRows)
private def box30328_11_gram42_run0 : Option (Grid 12) := box30328_11_gram42_run0Rows.map Grid.ofRows
private theorem box30328_11_gram42_run0_eq : (box30328_11_gram2_right.bind (run row30328Orientation.signs 8 0x607272a66075a6b765b765a772a5ba75)) = box30328_11_gram42_run0 := by decide +kernel

private theorem box30328_11_gram42_run : box30328_11_gram2_right.bind (run row30328Orientation.signs 8 0x607272a66075a6b765b765a772a5ba75) = box30328_11_gram42_run0 :=
  box30328_11_gram42_run0_eq

private def box30328_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram42_run0 0 0 0 5 (66143816184664) false).map Grid.toRows)
private def box30328_11_gram42_left : Option (Grid 12) := box30328_11_gram42_leftRows.map Grid.ofRows
private theorem box30328_11_gram42_left_eq : splitChild? row30328Orientation.signs box30328_11_gram42_run0 0 0 0 5 (66143816184664) false = box30328_11_gram42_left := by decide +kernel

private def box30328_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram42_run0 0 0 0 5 (66143816184664) true).map Grid.toRows)
private def box30328_11_gram42_right : Option (Grid 12) := box30328_11_gram42_rightRows.map Grid.ofRows
private theorem box30328_11_gram42_right_eq : splitChild? row30328Orientation.signs box30328_11_gram42_run0 0 0 0 5 (66143816184664) true = box30328_11_gram42_right := by decide +kernel

private def box30328_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram42_left.bind (run row30328Orientation.signs 5 0x60756052502165702150))).map Grid.toRows)
private def box30328_11_gram43_run0 : Option (Grid 12) := box30328_11_gram43_run0Rows.map Grid.ofRows
private theorem box30328_11_gram43_run0_eq : (box30328_11_gram42_left.bind (run row30328Orientation.signs 5 0x60756052502165702150)) = box30328_11_gram43_run0 := by decide +kernel

private theorem box30328_11_gram43_run : box30328_11_gram42_left.bind (run row30328Orientation.signs 5 0x60756052502165702150) = box30328_11_gram43_run0 :=
  box30328_11_gram43_run0_eq

def box30328_11_gram43 : Tree 12 := .close 5 0x60756052502165702150
private theorem box30328_11_gram43_checked : box30328_11_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram43_run (by decide +kernel)

private def box30328_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram42_right.bind (run row30328Orientation.signs 7 0x6570756076506520607560526520))).map Grid.toRows)
private def box30328_11_gram44_run0 : Option (Grid 12) := box30328_11_gram44_run0Rows.map Grid.ofRows
private theorem box30328_11_gram44_run0_eq : (box30328_11_gram42_right.bind (run row30328Orientation.signs 7 0x6570756076506520607560526520)) = box30328_11_gram44_run0 := by decide +kernel

private theorem box30328_11_gram44_run : box30328_11_gram42_right.bind (run row30328Orientation.signs 7 0x6570756076506520607560526520) = box30328_11_gram44_run0 :=
  box30328_11_gram44_run0_eq

def box30328_11_gram44 : Tree 12 := .close 7 0x6570756076506520607560526520
private theorem box30328_11_gram44_checked : box30328_11_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram44_run (by decide +kernel)

def box30328_11_gram42 : Tree 12 := .split 8 0x607272a66075a6b765b765a772a5ba75 0 5 (66143816184664) box30328_11_gram43 box30328_11_gram44
private theorem box30328_11_gram42_checked : box30328_11_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram42_run box30328_11_gram42_left_eq box30328_11_gram42_right_eq box30328_11_gram43_checked box30328_11_gram44_checked

def box30328_11_gram2 : Tree 12 := .split 0 0x0 5 7 (-117402820266668) box30328_11_gram3 box30328_11_gram42
theorem box30328_11_gram2_checked : box30328_11_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram2_run box30328_11_gram2_left_eq box30328_11_gram2_right_eq box30328_11_gram3_checked box30328_11_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
