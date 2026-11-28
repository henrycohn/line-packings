module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11986 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11986_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11986Pattern row11986Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11986_5_start : Option (Grid 12) := box11986_5_startRows.map Grid.ofRows
private theorem box11986_5_start_eq : (some (angleStart row11986Pattern row11986Cuts (205635062673177, 206004498580110))) = box11986_5_start := by decide +kernel

private def box11986_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_start.bind (run row11986Orientation.signs 8 0x2130a053b5a8a3855173b07240313270))).map Grid.toRows)
private def box11986_5_gram0_run0 : Option (Grid 12) := box11986_5_gram0_run0Rows.map Grid.ofRows
private theorem box11986_5_gram0_run0_eq : (box11986_5_start.bind (run row11986Orientation.signs 8 0x2130a053b5a8a3855173b07240313270)) = box11986_5_gram0_run0 := by decide +kernel

private theorem box11986_5_gram0_run : box11986_5_start.bind (run row11986Orientation.signs 8 0x2130a053b5a8a3855173b07240313270) = box11986_5_gram0_run0 :=
  box11986_5_gram0_run0_eq

private def box11986_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram0_run0 0 0 0 10 (57166213392188) false).map Grid.toRows)
private def box11986_5_gram0_left : Option (Grid 12) := box11986_5_gram0_leftRows.map Grid.ofRows
private theorem box11986_5_gram0_left_eq : splitChild? row11986Orientation.signs box11986_5_gram0_run0 0 0 0 10 (57166213392188) false = box11986_5_gram0_left := by decide +kernel

private def box11986_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram0_run0 0 0 0 10 (57166213392188) true).map Grid.toRows)
private def box11986_5_gram0_right : Option (Grid 12) := box11986_5_gram0_rightRows.map Grid.ofRows
private theorem box11986_5_gram0_right_eq : splitChild? row11986Orientation.signs box11986_5_gram0_run0 0 0 0 10 (57166213392188) true = box11986_5_gram0_right := by decide +kernel

private theorem box11986_5_gram1_run : box11986_5_gram0_left.bind (run row11986Orientation.signs 0 0x0) = box11986_5_gram0_left :=
  run_from_zero row11986Orientation.signs 0 box11986_5_gram0_left

private def box11986_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram0_left 0 0 0 10 (-17252929201773) false).map Grid.toRows)
private def box11986_5_gram1_left : Option (Grid 12) := box11986_5_gram1_leftRows.map Grid.ofRows
private theorem box11986_5_gram1_left_eq : splitChild? row11986Orientation.signs box11986_5_gram0_left 0 0 0 10 (-17252929201773) false = box11986_5_gram1_left := by decide +kernel

private def box11986_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram0_left 0 0 0 10 (-17252929201773) true).map Grid.toRows)
private def box11986_5_gram1_right : Option (Grid 12) := box11986_5_gram1_rightRows.map Grid.ofRows
private theorem box11986_5_gram1_right_eq : splitChild? row11986Orientation.signs box11986_5_gram0_left 0 0 0 10 (-17252929201773) true = box11986_5_gram1_right := by decide +kernel

private def box11986_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320))).map Grid.toRows)
private def box11986_5_gram2_run0 : Option (Grid 12) := box11986_5_gram2_run0Rows.map Grid.ofRows
private theorem box11986_5_gram2_run0_eq : (box11986_5_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320)) = box11986_5_gram2_run0 := by decide +kernel

private theorem box11986_5_gram2_run : box11986_5_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320) = box11986_5_gram2_run0 :=
  box11986_5_gram2_run0_eq

def box11986_5_gram2 : Tree 12 := .close 5 0xa320321021a0a130a320
private theorem box11986_5_gram2_checked : box11986_5_gram2.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box11986_5_gram2_run (by decide +kernel)

private theorem box11986_5_gram3_run : box11986_5_gram1_right.bind (run row11986Orientation.signs 0 0x0) = box11986_5_gram1_right :=
  run_from_zero row11986Orientation.signs 0 box11986_5_gram1_right

private def box11986_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram1_right 0 0 0 5 (83905253936859) false).map Grid.toRows)
private def box11986_5_gram3_left : Option (Grid 12) := box11986_5_gram3_leftRows.map Grid.ofRows
private theorem box11986_5_gram3_left_eq : splitChild? row11986Orientation.signs box11986_5_gram1_right 0 0 0 5 (83905253936859) false = box11986_5_gram3_left := by decide +kernel

private def box11986_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram1_right 0 0 0 5 (83905253936859) true).map Grid.toRows)
private def box11986_5_gram3_right : Option (Grid 12) := box11986_5_gram3_rightRows.map Grid.ofRows
private theorem box11986_5_gram3_right_eq : splitChild? row11986Orientation.signs box11986_5_gram1_right 0 0 0 5 (83905253936859) true = box11986_5_gram3_right := by decide +kernel

private def box11986_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram3_left.bind (run row11986Orientation.signs 11 0x10535172723021303210705321303210708521505130))).map Grid.toRows)
private def box11986_5_gram4_run0 : Option (Grid 12) := box11986_5_gram4_run0Rows.map Grid.ofRows
private theorem box11986_5_gram4_run0_eq : (box11986_5_gram3_left.bind (run row11986Orientation.signs 11 0x10535172723021303210705321303210708521505130)) = box11986_5_gram4_run0 := by decide +kernel

private theorem box11986_5_gram4_run : box11986_5_gram3_left.bind (run row11986Orientation.signs 11 0x10535172723021303210705321303210708521505130) = box11986_5_gram4_run0 :=
  box11986_5_gram4_run0_eq

def box11986_5_gram4 : Tree 12 := .close 11 0x10535172723021303210705321303210708521505130
private theorem box11986_5_gram4_checked : box11986_5_gram4.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box11986_5_gram4_run (by decide +kernel)

private def box11986_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram3_right.bind (run row11986Orientation.signs 4 0x50a3a35050a3a350))).map Grid.toRows)
private def box11986_5_gram5_run0 : Option (Grid 12) := box11986_5_gram5_run0Rows.map Grid.ofRows
private theorem box11986_5_gram5_run0_eq : (box11986_5_gram3_right.bind (run row11986Orientation.signs 4 0x50a3a35050a3a350)) = box11986_5_gram5_run0 := by decide +kernel

private theorem box11986_5_gram5_run : box11986_5_gram3_right.bind (run row11986Orientation.signs 4 0x50a3a35050a3a350) = box11986_5_gram5_run0 :=
  box11986_5_gram5_run0_eq

private def box11986_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram5_run0 0 0 0 10 (22121920262547) false).map Grid.toRows)
private def box11986_5_gram5_left : Option (Grid 12) := box11986_5_gram5_leftRows.map Grid.ofRows
private theorem box11986_5_gram5_left_eq : splitChild? row11986Orientation.signs box11986_5_gram5_run0 0 0 0 10 (22121920262547) false = box11986_5_gram5_left := by decide +kernel

private def box11986_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram5_run0 0 0 0 10 (22121920262547) true).map Grid.toRows)
private def box11986_5_gram5_right : Option (Grid 12) := box11986_5_gram5_rightRows.map Grid.ofRows
private theorem box11986_5_gram5_right_eq : splitChild? row11986Orientation.signs box11986_5_gram5_run0 0 0 0 10 (22121920262547) true = box11986_5_gram5_right := by decide +kernel

private def box11986_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram5_left.bind (run row11986Orientation.signs 14 0x304143a0a041403143a0a130a320a25340a1a04132a0a250a130a320))).map Grid.toRows)
private def box11986_5_gram6_run0 : Option (Grid 12) := box11986_5_gram6_run0Rows.map Grid.ofRows
private theorem box11986_5_gram6_run0_eq : (box11986_5_gram5_left.bind (run row11986Orientation.signs 14 0x304143a0a041403143a0a130a320a25340a1a04132a0a250a130a320)) = box11986_5_gram6_run0 := by decide +kernel

private theorem box11986_5_gram6_run : box11986_5_gram5_left.bind (run row11986Orientation.signs 14 0x304143a0a041403143a0a130a320a25340a1a04132a0a250a130a320) = box11986_5_gram6_run0 :=
  box11986_5_gram6_run0_eq

def box11986_5_gram6 : Tree 12 := .close 14 0x304143a0a041403143a0a130a320a25340a1a04132a0a250a130a320
private theorem box11986_5_gram6_checked : box11986_5_gram6.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box11986_5_gram6_run (by decide +kernel)

private def box11986_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram5_right.bind (run row11986Orientation.signs 13 0x7285825332a091a4a25332a0a25340a182a032a051a0a250a130))).map Grid.toRows)
private def box11986_5_gram7_run0 : Option (Grid 12) := box11986_5_gram7_run0Rows.map Grid.ofRows
private theorem box11986_5_gram7_run0_eq : (box11986_5_gram5_right.bind (run row11986Orientation.signs 13 0x7285825332a091a4a25332a0a25340a182a032a051a0a250a130)) = box11986_5_gram7_run0 := by decide +kernel

private theorem box11986_5_gram7_run : box11986_5_gram5_right.bind (run row11986Orientation.signs 13 0x7285825332a091a4a25332a0a25340a182a032a051a0a250a130) = box11986_5_gram7_run0 :=
  box11986_5_gram7_run0_eq

private def box11986_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram7_run0 0 0 0 5 (114460630280848) false).map Grid.toRows)
private def box11986_5_gram7_left : Option (Grid 12) := box11986_5_gram7_leftRows.map Grid.ofRows
private theorem box11986_5_gram7_left_eq : splitChild? row11986Orientation.signs box11986_5_gram7_run0 0 0 0 5 (114460630280848) false = box11986_5_gram7_left := by decide +kernel

private def box11986_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram7_run0 0 0 0 5 (114460630280848) true).map Grid.toRows)
private def box11986_5_gram7_right : Option (Grid 12) := box11986_5_gram7_rightRows.map Grid.ofRows
private theorem box11986_5_gram7_right_eq : splitChild? row11986Orientation.signs box11986_5_gram7_run0 0 0 0 5 (114460630280848) true = box11986_5_gram7_right := by decide +kernel

private def box11986_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram7_left.bind (run row11986Orientation.signs 32 0x819491838453937284a032a0a340431081948453a25391729271a341403184a043a0a1407130213043107285825381538053705370a2405154a032a0a350a2505130))).map Grid.toRows)
private def box11986_5_gram8_run0 : Option (Grid 12) := box11986_5_gram8_run0Rows.map Grid.ofRows
private theorem box11986_5_gram8_run0_eq : (box11986_5_gram7_left.bind (run row11986Orientation.signs 32 0x819491838453937284a032a0a340431081948453a25391729271a341403184a043a0a1407130213043107285825381538053705370a2405154a032a0a350a2505130)) = box11986_5_gram8_run0 := by decide +kernel

private def box11986_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram8_run0.bind (run row11986Orientation.signs 1 0x8194))).map Grid.toRows)
private def box11986_5_gram8_run32 : Option (Grid 12) := box11986_5_gram8_run32Rows.map Grid.ofRows
private theorem box11986_5_gram8_run32_eq : (box11986_5_gram8_run0.bind (run row11986Orientation.signs 1 0x8194)) = box11986_5_gram8_run32 := by decide +kernel

private theorem box11986_5_gram8_run : box11986_5_gram7_left.bind (run row11986Orientation.signs 33 0x819491838453937284a032a0a340431081948453a25391729271a341403184a043a0a1407130213043107285825381538053705370a2405154a032a0a350a2505130) = box11986_5_gram8_run32 :=
  run_from_eq row11986Orientation.signs 32 1 0x819491838453937284a032a0a340431081948453a25391729271a341403184a043a0a1407130213043107285825381538053705370a2405154a032a0a350a2505130 box11986_5_gram8_run0_eq (box11986_5_gram8_run32_eq)

def box11986_5_gram8 : Tree 12 := .close 33 0x819491838453937284a032a0a340431081948453a25391729271a341403184a043a0a1407130213043107285825381538053705370a2405154a032a0a350a2505130
private theorem box11986_5_gram8_checked : box11986_5_gram8.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box11986_5_gram8_run (by decide +kernel)

private def box11986_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram7_right.bind (run row11986Orientation.signs 18 0x72102197728591a4a194a983a85382537053937291727132927132a0a350a25021505130))).map Grid.toRows)
private def box11986_5_gram9_run0 : Option (Grid 12) := box11986_5_gram9_run0Rows.map Grid.ofRows
private theorem box11986_5_gram9_run0_eq : (box11986_5_gram7_right.bind (run row11986Orientation.signs 18 0x72102197728591a4a194a983a85382537053937291727132927132a0a350a25021505130)) = box11986_5_gram9_run0 := by decide +kernel

private theorem box11986_5_gram9_run : box11986_5_gram7_right.bind (run row11986Orientation.signs 18 0x72102197728591a4a194a983a85382537053937291727132927132a0a350a25021505130) = box11986_5_gram9_run0 :=
  box11986_5_gram9_run0_eq

def box11986_5_gram9 : Tree 12 := .close 18 0x72102197728591a4a194a983a85382537053937291727132927132a0a350a25021505130
private theorem box11986_5_gram9_checked : box11986_5_gram9.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box11986_5_gram9_run (by decide +kernel)

def box11986_5_gram7 : Tree 12 := .split 13 0x7285825332a091a4a25332a0a25340a182a032a051a0a250a130 0 5 (114460630280848) box11986_5_gram8 box11986_5_gram9
private theorem box11986_5_gram7_checked : box11986_5_gram7.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box11986_5_gram7_run box11986_5_gram7_left_eq box11986_5_gram7_right_eq box11986_5_gram8_checked box11986_5_gram9_checked

def box11986_5_gram5 : Tree 12 := .split 4 0x50a3a35050a3a350 0 10 (22121920262547) box11986_5_gram6 box11986_5_gram7
private theorem box11986_5_gram5_checked : box11986_5_gram5.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box11986_5_gram5_run box11986_5_gram5_left_eq box11986_5_gram5_right_eq box11986_5_gram6_checked box11986_5_gram7_checked

def box11986_5_gram3 : Tree 12 := .split 0 0x0 0 5 (83905253936859) box11986_5_gram4 box11986_5_gram5
private theorem box11986_5_gram3_checked : box11986_5_gram3.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11986_5_gram3_run box11986_5_gram3_left_eq box11986_5_gram3_right_eq box11986_5_gram4_checked box11986_5_gram5_checked

def box11986_5_gram1 : Tree 12 := .split 0 0x0 0 10 (-17252929201773) box11986_5_gram2 box11986_5_gram3
private theorem box11986_5_gram1_checked : box11986_5_gram1.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11986_5_gram1_run box11986_5_gram1_left_eq box11986_5_gram1_right_eq box11986_5_gram2_checked box11986_5_gram3_checked

private theorem box11986_5_gram10_run : box11986_5_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_5_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_5_gram0_right

private def box11986_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram0_right 0 0 0 5 (104337243669973) false).map Grid.toRows)
private def box11986_5_gram10_left : Option (Grid 12) := box11986_5_gram10_leftRows.map Grid.ofRows
private theorem box11986_5_gram10_left_eq : splitChild? row11986Orientation.signs box11986_5_gram0_right 0 0 0 5 (104337243669973) false = box11986_5_gram10_left := by decide +kernel

private def box11986_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram0_right 0 0 0 5 (104337243669973) true).map Grid.toRows)
private def box11986_5_gram10_right : Option (Grid 12) := box11986_5_gram10_rightRows.map Grid.ofRows
private theorem box11986_5_gram10_right_eq : splitChild? row11986Orientation.signs box11986_5_gram0_right 0 0 0 5 (104337243669973) true = box11986_5_gram10_right := by decide +kernel

private theorem box11986_5_gram11_run : box11986_5_gram10_left.bind (run row11986Orientation.signs 0 0x0) = box11986_5_gram10_left :=
  run_from_zero row11986Orientation.signs 0 box11986_5_gram10_left

private def box11986_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram10_left 0 0 0 10 (131585355986149) false).map Grid.toRows)
private def box11986_5_gram11_left : Option (Grid 12) := box11986_5_gram11_leftRows.map Grid.ofRows
private theorem box11986_5_gram11_left_eq : splitChild? row11986Orientation.signs box11986_5_gram10_left 0 0 0 10 (131585355986149) false = box11986_5_gram11_left := by decide +kernel

private def box11986_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram10_left 0 0 0 10 (131585355986149) true).map Grid.toRows)
private def box11986_5_gram11_right : Option (Grid 12) := box11986_5_gram11_rightRows.map Grid.ofRows
private theorem box11986_5_gram11_right_eq : splitChild? row11986Orientation.signs box11986_5_gram10_left 0 0 0 10 (131585355986149) true = box11986_5_gram11_right := by decide +kernel

private theorem box11986_5_gram12_run : box11986_5_gram11_left.bind (run row11986Orientation.signs 0 0x0) = box11986_5_gram11_left :=
  run_from_zero row11986Orientation.signs 0 box11986_5_gram11_left

private def box11986_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram11_left 0 0 0 5 (61660398953829) false).map Grid.toRows)
private def box11986_5_gram12_left : Option (Grid 12) := box11986_5_gram12_leftRows.map Grid.ofRows
private theorem box11986_5_gram12_left_eq : splitChild? row11986Orientation.signs box11986_5_gram11_left 0 0 0 5 (61660398953829) false = box11986_5_gram12_left := by decide +kernel

private def box11986_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram11_left 0 0 0 5 (61660398953829) true).map Grid.toRows)
private def box11986_5_gram12_right : Option (Grid 12) := box11986_5_gram12_rightRows.map Grid.ofRows
private theorem box11986_5_gram12_right_eq : splitChild? row11986Orientation.signs box11986_5_gram11_left 0 0 0 5 (61660398953829) true = box11986_5_gram12_right := by decide +kernel

private def box11986_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram12_left.bind (run row11986Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11986_5_gram13_run0 : Option (Grid 12) := box11986_5_gram13_run0Rows.map Grid.ofRows
private theorem box11986_5_gram13_run0_eq : (box11986_5_gram12_left.bind (run row11986Orientation.signs 3 0x312021505130)) = box11986_5_gram13_run0 := by decide +kernel

private theorem box11986_5_gram13_run : box11986_5_gram12_left.bind (run row11986Orientation.signs 3 0x312021505130) = box11986_5_gram13_run0 :=
  box11986_5_gram13_run0_eq

def box11986_5_gram13 : Tree 12 := .close 3 0x312021505130
private theorem box11986_5_gram13_checked : box11986_5_gram13.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box11986_5_gram13_run (by decide +kernel)

private def box11986_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram12_right.bind (run row11986Orientation.signs 32 0xa05454a35043a3414031a35043505430431054a350a3a053a34140314350431054a3a3414031a3504350431054a3a053a3414031a35043504310a053a341403154a043504310403154a04350431040314350431054a0405154a0a350a1505130))).map Grid.toRows)
private def box11986_5_gram14_run0 : Option (Grid 12) := box11986_5_gram14_run0Rows.map Grid.ofRows
private theorem box11986_5_gram14_run0_eq : (box11986_5_gram12_right.bind (run row11986Orientation.signs 32 0xa05454a35043a3414031a35043505430431054a350a3a053a34140314350431054a3a3414031a3504350431054a3a053a3414031a35043504310a053a341403154a043504310403154a04350431040314350431054a0405154a0a350a1505130)) = box11986_5_gram14_run0 := by decide +kernel

private def box11986_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram14_run0.bind (run row11986Orientation.signs 16 0xa05454a35043a3414031a35043505430431054a350a3a053a341403143504310))).map Grid.toRows)
private def box11986_5_gram14_run32 : Option (Grid 12) := box11986_5_gram14_run32Rows.map Grid.ofRows
private theorem box11986_5_gram14_run32_eq : (box11986_5_gram14_run0.bind (run row11986Orientation.signs 16 0xa05454a35043a3414031a35043505430431054a350a3a053a341403143504310)) = box11986_5_gram14_run32 := by decide +kernel

private theorem box11986_5_gram14_run : box11986_5_gram12_right.bind (run row11986Orientation.signs 48 0xa05454a35043a3414031a35043505430431054a350a3a053a34140314350431054a3a3414031a3504350431054a3a053a3414031a35043504310a053a341403154a043504310403154a04350431040314350431054a0405154a0a350a1505130) = box11986_5_gram14_run32 :=
  run_from_eq row11986Orientation.signs 32 16 0xa05454a35043a3414031a35043505430431054a350a3a053a34140314350431054a3a3414031a3504350431054a3a053a3414031a35043504310a053a341403154a043504310403154a04350431040314350431054a0405154a0a350a1505130 box11986_5_gram14_run0_eq (box11986_5_gram14_run32_eq)

def box11986_5_gram14 : Tree 12 := .close 48 0xa05454a35043a3414031a35043505430431054a350a3a053a34140314350431054a3a3414031a3504350431054a3a053a3414031a35043504310a053a341403154a043504310403154a04350431040314350431054a0405154a0a350a1505130
private theorem box11986_5_gram14_checked : box11986_5_gram14.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box11986_5_gram14_run (by decide +kernel)

def box11986_5_gram12 : Tree 12 := .split 0 0x0 0 5 (61660398953829) box11986_5_gram13 box11986_5_gram14
private theorem box11986_5_gram12_checked : box11986_5_gram12.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box11986_5_gram12_run box11986_5_gram12_left_eq box11986_5_gram12_right_eq box11986_5_gram13_checked box11986_5_gram14_checked

private theorem box11986_5_gram15_run : box11986_5_gram11_right.bind (run row11986Orientation.signs 0 0x0) = box11986_5_gram11_right :=
  run_from_zero row11986Orientation.signs 0 box11986_5_gram11_right

private def box11986_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram11_right 0 0 0 5 (61660398953829) false).map Grid.toRows)
private def box11986_5_gram15_left : Option (Grid 12) := box11986_5_gram15_leftRows.map Grid.ofRows
private theorem box11986_5_gram15_left_eq : splitChild? row11986Orientation.signs box11986_5_gram11_right 0 0 0 5 (61660398953829) false = box11986_5_gram15_left := by decide +kernel

private def box11986_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram11_right 0 0 0 5 (61660398953829) true).map Grid.toRows)
private def box11986_5_gram15_right : Option (Grid 12) := box11986_5_gram15_rightRows.map Grid.ofRows
private theorem box11986_5_gram15_right_eq : splitChild? row11986Orientation.signs box11986_5_gram11_right 0 0 0 5 (61660398953829) true = box11986_5_gram15_right := by decide +kernel

private def box11986_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130))).map Grid.toRows)
private def box11986_5_gram16_run0 : Option (Grid 12) := box11986_5_gram16_run0Rows.map Grid.ofRows
private theorem box11986_5_gram16_run0_eq : (box11986_5_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130)) = box11986_5_gram16_run0 := by decide +kernel

private theorem box11986_5_gram16_run : box11986_5_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130) = box11986_5_gram16_run0 :=
  box11986_5_gram16_run0_eq

def box11986_5_gram16 : Tree 12 := .close 2 0xa0515130
private theorem box11986_5_gram16_checked : box11986_5_gram16.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box11986_5_gram16_run (by decide +kernel)

private def box11986_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram15_right.bind (run row11986Orientation.signs 6 0xa150513050a1a051a1505130))).map Grid.toRows)
private def box11986_5_gram17_run0 : Option (Grid 12) := box11986_5_gram17_run0Rows.map Grid.ofRows
private theorem box11986_5_gram17_run0_eq : (box11986_5_gram15_right.bind (run row11986Orientation.signs 6 0xa150513050a1a051a1505130)) = box11986_5_gram17_run0 := by decide +kernel

private theorem box11986_5_gram17_run : box11986_5_gram15_right.bind (run row11986Orientation.signs 6 0xa150513050a1a051a1505130) = box11986_5_gram17_run0 :=
  box11986_5_gram17_run0_eq

def box11986_5_gram17 : Tree 12 := .close 6 0xa150513050a1a051a1505130
private theorem box11986_5_gram17_checked : box11986_5_gram17.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box11986_5_gram17_run (by decide +kernel)

def box11986_5_gram15 : Tree 12 := .split 0 0x0 0 5 (61660398953829) box11986_5_gram16 box11986_5_gram17
private theorem box11986_5_gram15_checked : box11986_5_gram15.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box11986_5_gram15_run box11986_5_gram15_left_eq box11986_5_gram15_right_eq box11986_5_gram16_checked box11986_5_gram17_checked

def box11986_5_gram11 : Tree 12 := .split 0 0x0 0 10 (131585355986149) box11986_5_gram12 box11986_5_gram15
private theorem box11986_5_gram11_checked : box11986_5_gram11.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box11986_5_gram11_run box11986_5_gram11_left_eq box11986_5_gram11_right_eq box11986_5_gram12_checked box11986_5_gram15_checked

private def box11986_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram10_right.bind (run row11986Orientation.signs 4 0x9172927121707053))).map Grid.toRows)
private def box11986_5_gram18_run0 : Option (Grid 12) := box11986_5_gram18_run0Rows.map Grid.ofRows
private theorem box11986_5_gram18_run0_eq : (box11986_5_gram10_right.bind (run row11986Orientation.signs 4 0x9172927121707053)) = box11986_5_gram18_run0 := by decide +kernel

private theorem box11986_5_gram18_run : box11986_5_gram10_right.bind (run row11986Orientation.signs 4 0x9172927121707053) = box11986_5_gram18_run0 :=
  box11986_5_gram18_run0_eq

private def box11986_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram18_run0 0 0 0 10 (131585355986149) false).map Grid.toRows)
private def box11986_5_gram18_left : Option (Grid 12) := box11986_5_gram18_leftRows.map Grid.ofRows
private theorem box11986_5_gram18_left_eq : splitChild? row11986Orientation.signs box11986_5_gram18_run0 0 0 0 10 (131585355986149) false = box11986_5_gram18_left := by decide +kernel

private def box11986_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram18_run0 0 0 0 10 (131585355986149) true).map Grid.toRows)
private def box11986_5_gram18_right : Option (Grid 12) := box11986_5_gram18_rightRows.map Grid.ofRows
private theorem box11986_5_gram18_right_eq : splitChild? row11986Orientation.signs box11986_5_gram18_run0 0 0 0 10 (131585355986149) true = box11986_5_gram18_right := by decide +kernel

private def box11986_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram18_left.bind (run row11986Orientation.signs 2 0xa375a780))).map Grid.toRows)
private def box11986_5_gram19_run0 : Option (Grid 12) := box11986_5_gram19_run0Rows.map Grid.ofRows
private theorem box11986_5_gram19_run0_eq : (box11986_5_gram18_left.bind (run row11986Orientation.signs 2 0xa375a780)) = box11986_5_gram19_run0 := by decide +kernel

private theorem box11986_5_gram19_run : box11986_5_gram18_left.bind (run row11986Orientation.signs 2 0xa375a780) = box11986_5_gram19_run0 :=
  box11986_5_gram19_run0_eq

private def box11986_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram19_run0 0 0 0 5 (142869078792493) false).map Grid.toRows)
private def box11986_5_gram19_left : Option (Grid 12) := box11986_5_gram19_leftRows.map Grid.ofRows
private theorem box11986_5_gram19_left_eq : splitChild? row11986Orientation.signs box11986_5_gram19_run0 0 0 0 5 (142869078792493) false = box11986_5_gram19_left := by decide +kernel

private def box11986_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram19_run0 0 0 0 5 (142869078792493) true).map Grid.toRows)
private def box11986_5_gram19_right : Option (Grid 12) := box11986_5_gram19_rightRows.map Grid.ofRows
private theorem box11986_5_gram19_right_eq : splitChild? row11986Orientation.signs box11986_5_gram19_run0 0 0 0 5 (142869078792493) true = box11986_5_gram19_right := by decide +kernel

private theorem box11986_5_gram20_run : box11986_5_gram19_left.bind (run row11986Orientation.signs 0 0x0) = box11986_5_gram19_left :=
  run_from_zero row11986Orientation.signs 0 box11986_5_gram19_left

private def box11986_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram19_left 0 0 0 10 (94375784689168) false).map Grid.toRows)
private def box11986_5_gram20_left : Option (Grid 12) := box11986_5_gram20_leftRows.map Grid.ofRows
private theorem box11986_5_gram20_left_eq : splitChild? row11986Orientation.signs box11986_5_gram19_left 0 0 0 10 (94375784689168) false = box11986_5_gram20_left := by decide +kernel

private def box11986_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram19_left 0 0 0 10 (94375784689168) true).map Grid.toRows)
private def box11986_5_gram20_right : Option (Grid 12) := box11986_5_gram20_rightRows.map Grid.ofRows
private theorem box11986_5_gram20_right_eq : splitChild? row11986Orientation.signs box11986_5_gram19_left 0 0 0 10 (94375784689168) true = box11986_5_gram20_right := by decide +kernel

private def box11986_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram20_left.bind (run row11986Orientation.signs 32 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072927190714031b980b480b270431074bab2968194718381539172b072907251329271907132a08490b980b480b296728581947183a25382539172b072907292719071403184a032a08490b9804310b296819471838453a2539172907292719071403184a043a0b980431091a4819491729072905292719071a941403184a043a0958021704310728591a4825381539172513292719071a9419041403143a032a021704310b0a870a57285a87591a4a753a253825340a182a032a0a350a250a130))).map Grid.toRows)
private def box11986_5_gram21_run0 : Option (Grid 12) := box11986_5_gram21_run0Rows.map Grid.ofRows
private theorem box11986_5_gram21_run0_eq : (box11986_5_gram20_left.bind (run row11986Orientation.signs 32 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072927190714031b980b480b270431074bab2968194718381539172b072907251329271907132a08490b980b480b296728581947183a25382539172b072907292719071403184a032a08490b9804310b296819471838453a2539172907292719071403184a043a0b980431091a4819491729072905292719071a941403184a043a0958021704310728591a4825381539172513292719071a9419041403143a032a021704310b0a870a57285a87591a4a753a253825340a182a032a0a350a250a130)) = box11986_5_gram21_run0 := by decide +kernel

private def box11986_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram21_run0.bind (run row11986Orientation.signs 32 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072927190714031b980b480b270431074bab2968194718381539172b072907251329271907132a08490b980b480b296728581947183a25382539172b072907292719071403184a032a08490b9804310b296819471838453a2539172907292719071403184a043a0b980431091a4819491729072905292719071a941403184a043a0))).map Grid.toRows)
private def box11986_5_gram21_run32 : Option (Grid 12) := box11986_5_gram21_run32Rows.map Grid.ofRows
private theorem box11986_5_gram21_run32_eq : (box11986_5_gram21_run0.bind (run row11986Orientation.signs 32 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072927190714031b980b480b270431074bab2968194718381539172b072907251329271907132a08490b980b480b296728581947183a25382539172b072907292719071403184a032a08490b9804310b296819471838453a2539172907292719071403184a043a0b980431091a4819491729072905292719071a941403184a043a0)) = box11986_5_gram21_run32 := by decide +kernel

private def box11986_5_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram21_run32.bind (run row11986Orientation.signs 32 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072927190714031b980b480b270431074bab2968194718381539172b072907251329271907132a08490b980b480b296728581947183a25382539172b07290729271))).map Grid.toRows)
private def box11986_5_gram21_run64 : Option (Grid 12) := box11986_5_gram21_run64Rows.map Grid.ofRows
private theorem box11986_5_gram21_run64_eq : (box11986_5_gram21_run32.bind (run row11986Orientation.signs 32 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072927190714031b980b480b270431074bab2968194718381539172b072907251329271907132a08490b980b480b296728581947183a25382539172b07290729271)) = box11986_5_gram21_run64 := by decide +kernel

private def box11986_5_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram21_run64.bind (run row11986Orientation.signs 32 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072))).map Grid.toRows)
private def box11986_5_gram21_run96 : Option (Grid 12) := box11986_5_gram21_run96Rows.map Grid.ofRows
private theorem box11986_5_gram21_run96_eq : (box11986_5_gram21_run64.bind (run row11986Orientation.signs 32 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072)) = box11986_5_gram21_run96 := by decide +kernel

private def box11986_5_gram21_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram21_run96.bind (run row11986Orientation.signs 32 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b7))).map Grid.toRows)
private def box11986_5_gram21_run128 : Option (Grid 12) := box11986_5_gram21_run128Rows.map Grid.ofRows
private theorem box11986_5_gram21_run128_eq : (box11986_5_gram21_run96.bind (run row11986Orientation.signs 32 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b7)) = box11986_5_gram21_run128 := by decide +kernel

private def box11986_5_gram21_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram21_run128.bind (run row11986Orientation.signs 13 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b6))).map Grid.toRows)
private def box11986_5_gram21_run160 : Option (Grid 12) := box11986_5_gram21_run160Rows.map Grid.ofRows
private theorem box11986_5_gram21_run160_eq : (box11986_5_gram21_run128.bind (run row11986Orientation.signs 13 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b6)) = box11986_5_gram21_run160 := by decide +kernel

private theorem box11986_5_gram21_run : box11986_5_gram20_left.bind (run row11986Orientation.signs 173 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072927190714031b980b480b270431074bab2968194718381539172b072907251329271907132a08490b980b480b296728581947183a25382539172b072907292719071403184a032a08490b9804310b296819471838453a2539172907292719071403184a043a0b980431091a4819491729072905292719071a941403184a043a0958021704310728591a4825381539172513292719071a9419041403143a032a021704310b0a870a57285a87591a4a753a253825340a182a032a0a350a250a130) = box11986_5_gram21_run160 :=
  run_from_eq row11986Orientation.signs 32 141 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072927190714031b980b480b270431074bab2968194718381539172b072907251329271907132a08490b980b480b296728581947183a25382539172b072907292719071403184a032a08490b9804310b296819471838453a2539172907292719071403184a043a0b980431091a4819491729072905292719071a941403184a043a0958021704310728591a4825381539172513292719071a9419041403143a032a021704310b0a870a57285a87591a4a753a253825340a182a032a0a350a250a130 box11986_5_gram21_run0_eq (run_from_eq row11986Orientation.signs 32 109 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072927190714031b980b480b270431074bab2968194718381539172b072907251329271907132a08490b980b480b296728581947183a25382539172b072907292719071403184a032a08490b9804310b296819471838453a2539172907292719071403184a043a0b980431091a4819491729072905292719071a941403184a043a0 box11986_5_gram21_run32_eq (run_from_eq row11986Orientation.signs 32 77 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072927190714031b980b480b270431074bab2968194718381539172b072907251329271907132a08490b980b480b296728581947183a25382539172b07290729271 box11986_5_gram21_run64_eq (run_from_eq row11986Orientation.signs 32 45 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072 box11986_5_gram21_run96_eq (run_from_eq row11986Orientation.signs 32 13 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b7 box11986_5_gram21_run128_eq (box11986_5_gram21_run160_eq)))))

def box11986_5_gram21 : Tree 12 := .close 173 0x40524031432154a043a02170a3b8a0b8b0a840984297219792b67285a875917471838073a75374538253815374b2a3b243b270b2b972b472b3729172b07290725132927142714071432154a032a07490b270217084ba74baa2b74297219792b6b296819491747183815370b29172b0729072b9625132927140717490b980b480b270217084ba74ba4298b29681949174718370b29172b0729072927190714031b980b480b270431074bab2968194718381539172b072907251329271907132a08490b980b480b296728581947183a25382539172b072907292719071403184a032a08490b9804310b296819471838453a2539172907292719071403184a043a0b980431091a4819491729072905292719071a941403184a043a0958021704310728591a4825381539172513292719071a9419041403143a032a021704310b0a870a57285a87591a4a753a253825340a182a032a0a350a250a130
private theorem box11986_5_gram21_checked : box11986_5_gram21.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box11986_5_gram21_run (by decide +kernel)

private def box11986_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram20_right.bind (run row11986Orientation.signs 9 0xb0a8a875a75390719041a31091a440a1a130))).map Grid.toRows)
private def box11986_5_gram22_run0 : Option (Grid 12) := box11986_5_gram22_run0Rows.map Grid.ofRows
private theorem box11986_5_gram22_run0_eq : (box11986_5_gram20_right.bind (run row11986Orientation.signs 9 0xb0a8a875a75390719041a31091a440a1a130)) = box11986_5_gram22_run0 := by decide +kernel

private theorem box11986_5_gram22_run : box11986_5_gram20_right.bind (run row11986Orientation.signs 9 0xb0a8a875a75390719041a31091a440a1a130) = box11986_5_gram22_run0 :=
  box11986_5_gram22_run0_eq

private def box11986_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram22_run0 0 0 0 5 (123603161231233) false).map Grid.toRows)
private def box11986_5_gram22_left : Option (Grid 12) := box11986_5_gram22_leftRows.map Grid.ofRows
private theorem box11986_5_gram22_left_eq : splitChild? row11986Orientation.signs box11986_5_gram22_run0 0 0 0 5 (123603161231233) false = box11986_5_gram22_left := by decide +kernel

private def box11986_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram22_run0 0 0 0 5 (123603161231233) true).map Grid.toRows)
private def box11986_5_gram22_right : Option (Grid 12) := box11986_5_gram22_rightRows.map Grid.ofRows
private theorem box11986_5_gram22_right_eq : splitChild? row11986Orientation.signs box11986_5_gram22_run0 0 0 0 5 (123603161231233) true = box11986_5_gram22_right := by decide +kernel

private def box11986_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram22_left.bind (run row11986Orientation.signs 32 0x421040982197917490729271427190712170713084ba74ba728582537053b48084503250b0a882a57085a87591a4a753805342514051a94154a032a051a0a350a250a1505130))).map Grid.toRows)
private def box11986_5_gram23_run0 : Option (Grid 12) := box11986_5_gram23_run0Rows.map Grid.ofRows
private theorem box11986_5_gram23_run0_eq : (box11986_5_gram22_left.bind (run row11986Orientation.signs 32 0x421040982197917490729271427190712170713084ba74ba728582537053b48084503250b0a882a57085a87591a4a753805342514051a94154a032a051a0a350a250a1505130)) = box11986_5_gram23_run0 := by decide +kernel

private def box11986_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram23_run0.bind (run row11986Orientation.signs 3 0x421040982197))).map Grid.toRows)
private def box11986_5_gram23_run32 : Option (Grid 12) := box11986_5_gram23_run32Rows.map Grid.ofRows
private theorem box11986_5_gram23_run32_eq : (box11986_5_gram23_run0.bind (run row11986Orientation.signs 3 0x421040982197)) = box11986_5_gram23_run32 := by decide +kernel

private theorem box11986_5_gram23_run : box11986_5_gram22_left.bind (run row11986Orientation.signs 35 0x421040982197917490729271427190712170713084ba74ba728582537053b48084503250b0a882a57085a87591a4a753805342514051a94154a032a051a0a350a250a1505130) = box11986_5_gram23_run32 :=
  run_from_eq row11986Orientation.signs 32 3 0x421040982197917490729271427190712170713084ba74ba728582537053b48084503250b0a882a57085a87591a4a753805342514051a94154a032a051a0a350a250a1505130 box11986_5_gram23_run0_eq (box11986_5_gram23_run32_eq)

def box11986_5_gram23 : Tree 12 := .close 35 0x421040982197917490729271427190712170713084ba74ba728582537053b48084503250b0a882a57085a87591a4a753805342514051a94154a032a051a0a350a250a1505130
private theorem box11986_5_gram23_checked : box11986_5_gram23.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box11986_5_gram23_run (by decide +kernel)

private def box11986_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram22_right.bind (run row11986Orientation.signs 32 0xa194a980a13080a5a875a375a7b2a2b7b296b970b270b072b296b970b0729072b29692719071b9807285825391729072905292719071217082a532a570539580a250))).map Grid.toRows)
private def box11986_5_gram24_run0 : Option (Grid 12) := box11986_5_gram24_run0Rows.map Grid.ofRows
private theorem box11986_5_gram24_run0_eq : (box11986_5_gram22_right.bind (run row11986Orientation.signs 32 0xa194a980a13080a5a875a375a7b2a2b7b296b970b270b072b296b970b0729072b29692719071b9807285825391729072905292719071217082a532a570539580a250)) = box11986_5_gram24_run0 := by decide +kernel

private def box11986_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram24_run0.bind (run row11986Orientation.signs 1 0xa194))).map Grid.toRows)
private def box11986_5_gram24_run32 : Option (Grid 12) := box11986_5_gram24_run32Rows.map Grid.ofRows
private theorem box11986_5_gram24_run32_eq : (box11986_5_gram24_run0.bind (run row11986Orientation.signs 1 0xa194)) = box11986_5_gram24_run32 := by decide +kernel

private theorem box11986_5_gram24_run : box11986_5_gram22_right.bind (run row11986Orientation.signs 33 0xa194a980a13080a5a875a375a7b2a2b7b296b970b270b072b296b970b0729072b29692719071b9807285825391729072905292719071217082a532a570539580a250) = box11986_5_gram24_run32 :=
  run_from_eq row11986Orientation.signs 32 1 0xa194a980a13080a5a875a375a7b2a2b7b296b970b270b072b296b970b0729072b29692719071b9807285825391729072905292719071217082a532a570539580a250 box11986_5_gram24_run0_eq (box11986_5_gram24_run32_eq)

def box11986_5_gram24 : Tree 12 := .close 33 0xa194a980a13080a5a875a375a7b2a2b7b296b970b270b072b296b970b0729072b29692719071b9807285825391729072905292719071217082a532a570539580a250
private theorem box11986_5_gram24_checked : box11986_5_gram24.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box11986_5_gram24_run (by decide +kernel)

def box11986_5_gram22 : Tree 12 := .split 9 0xb0a8a875a75390719041a31091a440a1a130 0 5 (123603161231233) box11986_5_gram23 box11986_5_gram24
private theorem box11986_5_gram22_checked : box11986_5_gram22.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box11986_5_gram22_run box11986_5_gram22_left_eq box11986_5_gram22_right_eq box11986_5_gram23_checked box11986_5_gram24_checked

def box11986_5_gram20 : Tree 12 := .split 0 0x0 0 10 (94375784689168) box11986_5_gram21 box11986_5_gram22
private theorem box11986_5_gram20_checked : box11986_5_gram20.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box11986_5_gram20_run box11986_5_gram20_left_eq box11986_5_gram20_right_eq box11986_5_gram21_checked box11986_5_gram22_checked

private def box11986_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram19_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_5_gram25_run0 : Option (Grid 12) := box11986_5_gram25_run0Rows.map Grid.ofRows
private theorem box11986_5_gram25_run0_eq : (box11986_5_gram19_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_5_gram25_run0 := by decide +kernel

private theorem box11986_5_gram25_run : box11986_5_gram19_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_5_gram25_run0 :=
  box11986_5_gram25_run0_eq

def box11986_5_gram25 : Tree 12 := .close 1 0x5130
private theorem box11986_5_gram25_checked : box11986_5_gram25.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box11986_5_gram25_run (by decide +kernel)

def box11986_5_gram19 : Tree 12 := .split 2 0xa375a780 0 5 (142869078792493) box11986_5_gram20 box11986_5_gram25
private theorem box11986_5_gram19_checked : box11986_5_gram19.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box11986_5_gram19_run box11986_5_gram19_left_eq box11986_5_gram19_right_eq box11986_5_gram20_checked box11986_5_gram25_checked

private theorem box11986_5_gram26_run : box11986_5_gram18_right.bind (run row11986Orientation.signs 0 0x0) = box11986_5_gram18_right :=
  run_from_zero row11986Orientation.signs 0 box11986_5_gram18_right

private def box11986_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram18_right 0 0 0 5 (142869078792493) false).map Grid.toRows)
private def box11986_5_gram26_left : Option (Grid 12) := box11986_5_gram26_leftRows.map Grid.ofRows
private theorem box11986_5_gram26_left_eq : splitChild? row11986Orientation.signs box11986_5_gram18_right 0 0 0 5 (142869078792493) false = box11986_5_gram26_left := by decide +kernel

private def box11986_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram18_right 0 0 0 5 (142869078792493) true).map Grid.toRows)
private def box11986_5_gram26_right : Option (Grid 12) := box11986_5_gram26_rightRows.map Grid.ofRows
private theorem box11986_5_gram26_right_eq : splitChild? row11986Orientation.signs box11986_5_gram18_right 0 0 0 5 (142869078792493) true = box11986_5_gram26_right := by decide +kernel

private theorem box11986_5_gram27_run : box11986_5_gram26_left.bind (run row11986Orientation.signs 0 0x0) = box11986_5_gram26_left :=
  run_from_zero row11986Orientation.signs 0 box11986_5_gram26_left

private def box11986_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram26_left 0 0 0 10 (168794927283129) false).map Grid.toRows)
private def box11986_5_gram27_left : Option (Grid 12) := box11986_5_gram27_leftRows.map Grid.ofRows
private theorem box11986_5_gram27_left_eq : splitChild? row11986Orientation.signs box11986_5_gram26_left 0 0 0 10 (168794927283129) false = box11986_5_gram27_left := by decide +kernel

private def box11986_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram26_left 0 0 0 10 (168794927283129) true).map Grid.toRows)
private def box11986_5_gram27_right : Option (Grid 12) := box11986_5_gram27_rightRows.map Grid.ofRows
private theorem box11986_5_gram27_right_eq : splitChild? row11986Orientation.signs box11986_5_gram26_left 0 0 0 10 (168794927283129) true = box11986_5_gram27_right := by decide +kernel

private def box11986_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram27_left.bind (run row11986Orientation.signs 4 0x4031431040a554a0))).map Grid.toRows)
private def box11986_5_gram28_run0 : Option (Grid 12) := box11986_5_gram28_run0Rows.map Grid.ofRows
private theorem box11986_5_gram28_run0_eq : (box11986_5_gram27_left.bind (run row11986Orientation.signs 4 0x4031431040a554a0)) = box11986_5_gram28_run0 := by decide +kernel

private theorem box11986_5_gram28_run : box11986_5_gram27_left.bind (run row11986Orientation.signs 4 0x4031431040a554a0) = box11986_5_gram28_run0 :=
  box11986_5_gram28_run0_eq

private def box11986_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram28_run0 0 0 0 5 (123603161231233) false).map Grid.toRows)
private def box11986_5_gram28_left : Option (Grid 12) := box11986_5_gram28_leftRows.map Grid.ofRows
private theorem box11986_5_gram28_left_eq : splitChild? row11986Orientation.signs box11986_5_gram28_run0 0 0 0 5 (123603161231233) false = box11986_5_gram28_left := by decide +kernel

private def box11986_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram28_run0 0 0 0 5 (123603161231233) true).map Grid.toRows)
private def box11986_5_gram28_right : Option (Grid 12) := box11986_5_gram28_rightRows.map Grid.ofRows
private theorem box11986_5_gram28_right_eq : splitChild? row11986Orientation.signs box11986_5_gram28_run0 0 0 0 5 (123603161231233) true = box11986_5_gram28_right := by decide +kernel

private def box11986_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram28_left.bind (run row11986Orientation.signs 5 0x541040a554a1a1505130))).map Grid.toRows)
private def box11986_5_gram29_run0 : Option (Grid 12) := box11986_5_gram29_run0Rows.map Grid.ofRows
private theorem box11986_5_gram29_run0_eq : (box11986_5_gram28_left.bind (run row11986Orientation.signs 5 0x541040a554a1a1505130)) = box11986_5_gram29_run0 := by decide +kernel

private theorem box11986_5_gram29_run : box11986_5_gram28_left.bind (run row11986Orientation.signs 5 0x541040a554a1a1505130) = box11986_5_gram29_run0 :=
  box11986_5_gram29_run0_eq

def box11986_5_gram29 : Tree 12 := .close 5 0x541040a554a1a1505130
private theorem box11986_5_gram29_checked : box11986_5_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box11986_5_gram29_run (by decide +kernel)

private def box11986_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram28_right.bind (run row11986Orientation.signs 27 0x4031431040a540314310403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a57053403154a0a15051204310))).map Grid.toRows)
private def box11986_5_gram30_run0 : Option (Grid 12) := box11986_5_gram30_run0Rows.map Grid.ofRows
private theorem box11986_5_gram30_run0_eq : (box11986_5_gram28_right.bind (run row11986Orientation.signs 27 0x4031431040a540314310403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a57053403154a0a15051204310)) = box11986_5_gram30_run0 := by decide +kernel

private theorem box11986_5_gram30_run : box11986_5_gram28_right.bind (run row11986Orientation.signs 27 0x4031431040a540314310403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a57053403154a0a15051204310) = box11986_5_gram30_run0 :=
  box11986_5_gram30_run0_eq

private def box11986_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram30_run0 0 0 0 10 (150190141634639) false).map Grid.toRows)
private def box11986_5_gram30_left : Option (Grid 12) := box11986_5_gram30_leftRows.map Grid.ofRows
private theorem box11986_5_gram30_left_eq : splitChild? row11986Orientation.signs box11986_5_gram30_run0 0 0 0 10 (150190141634639) false = box11986_5_gram30_left := by decide +kernel

private def box11986_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram30_run0 0 0 0 10 (150190141634639) true).map Grid.toRows)
private def box11986_5_gram30_right : Option (Grid 12) := box11986_5_gram30_rightRows.map Grid.ofRows
private theorem box11986_5_gram30_right_eq : splitChild? row11986Orientation.signs box11986_5_gram30_run0 0 0 0 10 (150190141634639) true = box11986_5_gram30_right := by decide +kernel

private def box11986_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram30_left.bind (run row11986Orientation.signs 32 0x5042407142b7b2967285718374538253815354a042a0b970b47032404310429740a543758194517490747453907292719071407154a0431084ba74ba40a5917454a34071b480431074ba40a554a374838453917292714071b480431084ba74ba40a554a3845340714351b48074ba91a454a37483a75384534351403184a0b480b0a882a542a540a5a875a37554a3a75384534351403184a054a051a021a0a780a250a130a3104310))).map Grid.toRows)
private def box11986_5_gram31_run0 : Option (Grid 12) := box11986_5_gram31_run0Rows.map Grid.ofRows
private theorem box11986_5_gram31_run0_eq : (box11986_5_gram30_left.bind (run row11986Orientation.signs 32 0x5042407142b7b2967285718374538253815354a042a0b970b47032404310429740a543758194517490747453907292719071407154a0431084ba74ba40a5917454a34071b480431074ba40a554a374838453917292714071b480431084ba74ba40a554a3845340714351b48074ba91a454a37483a75384534351403184a0b480b0a882a542a540a5a875a37554a3a75384534351403184a054a051a021a0a780a250a130a3104310)) = box11986_5_gram31_run0 := by decide +kernel

private def box11986_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram31_run0.bind (run row11986Orientation.signs 32 0x5042407142b7b2967285718374538253815354a042a0b970b47032404310429740a543758194517490747453907292719071407154a0431084ba74ba40a5917454a34071b480431074ba40a554a374838453917292714071b480431084ba74ba40a554a384534071))).map Grid.toRows)
private def box11986_5_gram31_run32 : Option (Grid 12) := box11986_5_gram31_run32Rows.map Grid.ofRows
private theorem box11986_5_gram31_run32_eq : (box11986_5_gram31_run0.bind (run row11986Orientation.signs 32 0x5042407142b7b2967285718374538253815354a042a0b970b47032404310429740a543758194517490747453907292719071407154a0431084ba74ba40a5917454a34071b480431074ba40a554a374838453917292714071b480431084ba74ba40a554a384534071)) = box11986_5_gram31_run32 := by decide +kernel

private def box11986_5_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram31_run32.bind (run row11986Orientation.signs 20 0x5042407142b7b2967285718374538253815354a042a0b970b47032404310429740a5437581945174))).map Grid.toRows)
private def box11986_5_gram31_run64 : Option (Grid 12) := box11986_5_gram31_run64Rows.map Grid.ofRows
private theorem box11986_5_gram31_run64_eq : (box11986_5_gram31_run32.bind (run row11986Orientation.signs 20 0x5042407142b7b2967285718374538253815354a042a0b970b47032404310429740a5437581945174)) = box11986_5_gram31_run64 := by decide +kernel

private theorem box11986_5_gram31_run : box11986_5_gram30_left.bind (run row11986Orientation.signs 84 0x5042407142b7b2967285718374538253815354a042a0b970b47032404310429740a543758194517490747453907292719071407154a0431084ba74ba40a5917454a34071b480431074ba40a554a374838453917292714071b480431084ba74ba40a554a3845340714351b48074ba91a454a37483a75384534351403184a0b480b0a882a542a540a5a875a37554a3a75384534351403184a054a051a021a0a780a250a130a3104310) = box11986_5_gram31_run64 :=
  run_from_eq row11986Orientation.signs 32 52 0x5042407142b7b2967285718374538253815354a042a0b970b47032404310429740a543758194517490747453907292719071407154a0431084ba74ba40a5917454a34071b480431074ba40a554a374838453917292714071b480431084ba74ba40a554a3845340714351b48074ba91a454a37483a75384534351403184a0b480b0a882a542a540a5a875a37554a3a75384534351403184a054a051a021a0a780a250a130a3104310 box11986_5_gram31_run0_eq (run_from_eq row11986Orientation.signs 32 20 0x5042407142b7b2967285718374538253815354a042a0b970b47032404310429740a543758194517490747453907292719071407154a0431084ba74ba40a5917454a34071b480431074ba40a554a374838453917292714071b480431084ba74ba40a554a384534071 box11986_5_gram31_run32_eq (box11986_5_gram31_run64_eq))

def box11986_5_gram31 : Tree 12 := .close 84 0x5042407142b7b2967285718374538253815354a042a0b970b47032404310429740a543758194517490747453907292719071407154a0431084ba74ba40a5917454a34071b480431074ba40a554a374838453917292714071b480431084ba74ba40a554a3845340714351b48074ba91a454a37483a75384534351403184a0b480b0a882a542a540a5a875a37554a3a75384534351403184a054a051a021a0a780a250a130a3104310
private theorem box11986_5_gram31_checked : box11986_5_gram31.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box11986_5_gram31_run (by decide +kernel)

private def box11986_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram30_right.bind (run row11986Orientation.signs 32 0x542042b74297b29640a592745473745342714071704154a0b970b4704310421074bab0a8a7539072927190714071904121a0b470a31074ba40a5a87591a4a15454a3a75391729271403151a021a0b480a1207410a3104310b0a840a5a15454a3a78374838453435154a051a0a250a310))).map Grid.toRows)
private def box11986_5_gram32_run0 : Option (Grid 12) := box11986_5_gram32_run0Rows.map Grid.ofRows
private theorem box11986_5_gram32_run0_eq : (box11986_5_gram30_right.bind (run row11986Orientation.signs 32 0x542042b74297b29640a592745473745342714071704154a0b970b4704310421074bab0a8a7539072927190714071904121a0b470a31074ba40a5a87591a4a15454a3a75391729271403151a021a0b480a1207410a3104310b0a840a5a15454a3a78374838453435154a051a0a250a310)) = box11986_5_gram32_run0 := by decide +kernel

private def box11986_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram32_run0.bind (run row11986Orientation.signs 24 0x542042b74297b29640a592745473745342714071704154a0b970b4704310421074bab0a8a75390729271907140719041))).map Grid.toRows)
private def box11986_5_gram32_run32 : Option (Grid 12) := box11986_5_gram32_run32Rows.map Grid.ofRows
private theorem box11986_5_gram32_run32_eq : (box11986_5_gram32_run0.bind (run row11986Orientation.signs 24 0x542042b74297b29640a592745473745342714071704154a0b970b4704310421074bab0a8a75390729271907140719041)) = box11986_5_gram32_run32 := by decide +kernel

private theorem box11986_5_gram32_run : box11986_5_gram30_right.bind (run row11986Orientation.signs 56 0x542042b74297b29640a592745473745342714071704154a0b970b4704310421074bab0a8a7539072927190714071904121a0b470a31074ba40a5a87591a4a15454a3a75391729271403151a021a0b480a1207410a3104310b0a840a5a15454a3a78374838453435154a051a0a250a310) = box11986_5_gram32_run32 :=
  run_from_eq row11986Orientation.signs 32 24 0x542042b74297b29640a592745473745342714071704154a0b970b4704310421074bab0a8a7539072927190714071904121a0b470a31074ba40a5a87591a4a15454a3a75391729271403151a021a0b480a1207410a3104310b0a840a5a15454a3a78374838453435154a051a0a250a310 box11986_5_gram32_run0_eq (box11986_5_gram32_run32_eq)

def box11986_5_gram32 : Tree 12 := .close 56 0x542042b74297b29640a592745473745342714071704154a0b970b4704310421074bab0a8a7539072927190714071904121a0b470a31074ba40a5a87591a4a15454a3a75391729271403151a021a0b480a1207410a3104310b0a840a5a15454a3a78374838453435154a051a0a250a310
private theorem box11986_5_gram32_checked : box11986_5_gram32.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box11986_5_gram32_run (by decide +kernel)

def box11986_5_gram30 : Tree 12 := .split 27 0x4031431040a540314310403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a57053403154a0a15051204310 0 10 (150190141634639) box11986_5_gram31 box11986_5_gram32
private theorem box11986_5_gram30_checked : box11986_5_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box11986_5_gram30_run box11986_5_gram30_left_eq box11986_5_gram30_right_eq box11986_5_gram31_checked box11986_5_gram32_checked

def box11986_5_gram28 : Tree 12 := .split 4 0x4031431040a554a0 0 5 (123603161231233) box11986_5_gram29 box11986_5_gram30
private theorem box11986_5_gram28_checked : box11986_5_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box11986_5_gram28_run box11986_5_gram28_left_eq box11986_5_gram28_right_eq box11986_5_gram29_checked box11986_5_gram30_checked

private def box11986_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram27_right.bind (run row11986Orientation.signs 32 0xb0a840a550a4b084748354837083845380434031b480431040a5548384534031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba84534031b480431084ba40a584534031431054ba40a54031b480431084ba54ba84534031b480431084534031431040314310b0a840a5))).map Grid.toRows)
private def box11986_5_gram33_run0 : Option (Grid 12) := box11986_5_gram33_run0Rows.map Grid.ofRows
private theorem box11986_5_gram33_run0_eq : (box11986_5_gram27_right.bind (run row11986Orientation.signs 32 0xb0a840a550a4b084748354837083845380434031b480431040a5548384534031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba84534031b480431084ba40a584534031431054ba40a54031b480431084ba54ba84534031b480431084534031431040314310b0a840a5)) = box11986_5_gram33_run0 := by decide +kernel

private def box11986_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram33_run0.bind (run row11986Orientation.signs 32 0xb0a840a550a4b084748354837083845380434031b480431040a5548384534031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a55483))).map Grid.toRows)
private def box11986_5_gram33_run32 : Option (Grid 12) := box11986_5_gram33_run32Rows.map Grid.ofRows
private theorem box11986_5_gram33_run32_eq : (box11986_5_gram33_run0.bind (run row11986Orientation.signs 32 0xb0a840a550a4b084748354837083845380434031b480431040a5548384534031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a55483)) = box11986_5_gram33_run32 := by decide +kernel

private def box11986_5_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram33_run32.bind (run row11986Orientation.signs 1 0xb0a8))).map Grid.toRows)
private def box11986_5_gram33_run64 : Option (Grid 12) := box11986_5_gram33_run64Rows.map Grid.ofRows
private theorem box11986_5_gram33_run64_eq : (box11986_5_gram33_run32.bind (run row11986Orientation.signs 1 0xb0a8)) = box11986_5_gram33_run64 := by decide +kernel

private theorem box11986_5_gram33_run : box11986_5_gram27_right.bind (run row11986Orientation.signs 65 0xb0a840a550a4b084748354837083845380434031b480431040a5548384534031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba84534031b480431084ba40a584534031431054ba40a54031b480431084ba54ba84534031b480431084534031431040314310b0a840a5) = box11986_5_gram33_run64 :=
  run_from_eq row11986Orientation.signs 32 33 0xb0a840a550a4b084748354837083845380434031b480431040a5548384534031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba84534031b480431084ba40a584534031431054ba40a54031b480431084ba54ba84534031b480431084534031431040314310b0a840a5 box11986_5_gram33_run0_eq (run_from_eq row11986Orientation.signs 32 1 0xb0a840a550a4b084748354837083845380434031b480431040a5548384534031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a55483 box11986_5_gram33_run32_eq (box11986_5_gram33_run64_eq))

private def box11986_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram33_run64 0 0 0 10 (187399712931619) false).map Grid.toRows)
private def box11986_5_gram33_left : Option (Grid 12) := box11986_5_gram33_leftRows.map Grid.ofRows
private theorem box11986_5_gram33_left_eq : splitChild? row11986Orientation.signs box11986_5_gram33_run64 0 0 0 10 (187399712931619) false = box11986_5_gram33_left := by decide +kernel

private def box11986_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_5_gram33_run64 0 0 0 10 (187399712931619) true).map Grid.toRows)
private def box11986_5_gram33_right : Option (Grid 12) := box11986_5_gram33_rightRows.map Grid.ofRows
private theorem box11986_5_gram33_right_eq : splitChild? row11986Orientation.signs box11986_5_gram33_run64 0 0 0 10 (187399712931619) true = box11986_5_gram33_right := by decide +kernel

private def box11986_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram33_left.bind (run row11986Orientation.signs 2 0x704174b0))).map Grid.toRows)
private def box11986_5_gram34_run0 : Option (Grid 12) := box11986_5_gram34_run0Rows.map Grid.ofRows
private theorem box11986_5_gram34_run0_eq : (box11986_5_gram33_left.bind (run row11986Orientation.signs 2 0x704174b0)) = box11986_5_gram34_run0 := by decide +kernel

private theorem box11986_5_gram34_run : box11986_5_gram33_left.bind (run row11986Orientation.signs 2 0x704174b0) = box11986_5_gram34_run0 :=
  box11986_5_gram34_run0_eq

def box11986_5_gram34 : Tree 12 := .close 2 0x704174b0
private theorem box11986_5_gram34_checked : box11986_5_gram34.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box11986_5_gram34_run (by decide +kernel)

private def box11986_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram33_right.bind (run row11986Orientation.signs 2 0x704174b0))).map Grid.toRows)
private def box11986_5_gram35_run0 : Option (Grid 12) := box11986_5_gram35_run0Rows.map Grid.ofRows
private theorem box11986_5_gram35_run0_eq : (box11986_5_gram33_right.bind (run row11986Orientation.signs 2 0x704174b0)) = box11986_5_gram35_run0 := by decide +kernel

private theorem box11986_5_gram35_run : box11986_5_gram33_right.bind (run row11986Orientation.signs 2 0x704174b0) = box11986_5_gram35_run0 :=
  box11986_5_gram35_run0_eq

def box11986_5_gram35 : Tree 12 := .close 2 0x704174b0
private theorem box11986_5_gram35_checked : box11986_5_gram35.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box11986_5_gram35_run (by decide +kernel)

def box11986_5_gram33 : Tree 12 := .split 65 0xb0a840a550a4b084748354837083845380434031b480431040a5548384534031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba84534031b480431084ba40a584534031431054ba40a54031b480431084ba54ba84534031b480431084534031431040314310b0a840a5 0 10 (187399712931619) box11986_5_gram34 box11986_5_gram35
private theorem box11986_5_gram33_checked : box11986_5_gram33.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box11986_5_gram33_run box11986_5_gram33_left_eq box11986_5_gram33_right_eq box11986_5_gram34_checked box11986_5_gram35_checked

def box11986_5_gram27 : Tree 12 := .split 0 0x0 0 10 (168794927283129) box11986_5_gram28 box11986_5_gram33
private theorem box11986_5_gram27_checked : box11986_5_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box11986_5_gram27_run box11986_5_gram27_left_eq box11986_5_gram27_right_eq box11986_5_gram28_checked box11986_5_gram33_checked

private def box11986_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_5_gram26_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_5_gram36_run0 : Option (Grid 12) := box11986_5_gram36_run0Rows.map Grid.ofRows
private theorem box11986_5_gram36_run0_eq : (box11986_5_gram26_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_5_gram36_run0 := by decide +kernel

private theorem box11986_5_gram36_run : box11986_5_gram26_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_5_gram36_run0 :=
  box11986_5_gram36_run0_eq

def box11986_5_gram36 : Tree 12 := .close 1 0x5130
private theorem box11986_5_gram36_checked : box11986_5_gram36.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box11986_5_gram36_run (by decide +kernel)

def box11986_5_gram26 : Tree 12 := .split 0 0x0 0 5 (142869078792493) box11986_5_gram27 box11986_5_gram36
private theorem box11986_5_gram26_checked : box11986_5_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box11986_5_gram26_run box11986_5_gram26_left_eq box11986_5_gram26_right_eq box11986_5_gram27_checked box11986_5_gram36_checked

def box11986_5_gram18 : Tree 12 := .split 4 0x9172927121707053 0 10 (131585355986149) box11986_5_gram19 box11986_5_gram26
private theorem box11986_5_gram18_checked : box11986_5_gram18.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box11986_5_gram18_run box11986_5_gram18_left_eq box11986_5_gram18_right_eq box11986_5_gram19_checked box11986_5_gram26_checked

def box11986_5_gram10 : Tree 12 := .split 0 0x0 0 5 (104337243669973) box11986_5_gram11 box11986_5_gram18
private theorem box11986_5_gram10_checked : box11986_5_gram10.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_5_gram10_run box11986_5_gram10_left_eq box11986_5_gram10_right_eq box11986_5_gram11_checked box11986_5_gram18_checked

def box11986_5_gram0 : Tree 12 := .split 8 0x2130a053b5a8a3855173b07240313270 0 10 (57166213392188) box11986_5_gram1 box11986_5_gram10
private theorem box11986_5_gram0_checked : box11986_5_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_5_start = true :=
  Tree.checkToFrom_split_eq box11986_5_gram0_run box11986_5_gram0_left_eq box11986_5_gram0_right_eq box11986_5_gram1_checked box11986_5_gram10_checked

def box11986_5 : CoherenceTree 12 := .box box11986_5_gram0

theorem box11986_5_checked : box11986_5.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11986_5_gram0)
    box11986_5_start_eq box11986_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
