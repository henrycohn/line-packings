module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11986 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11986_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11986Pattern row11986Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11986_3_start : Option (Grid 12) := box11986_3_startRows.map Grid.ofRows
private theorem box11986_3_start_eq : (some (angleStart row11986Pattern row11986Cuts (204896190859312, 205265626766245))) = box11986_3_start := by decide +kernel

private def box11986_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_start.bind (run row11986Orientation.signs 7 0x2130b5a8a3855173b07240313270))).map Grid.toRows)
private def box11986_3_gram0_run0 : Option (Grid 12) := box11986_3_gram0_run0Rows.map Grid.ofRows
private theorem box11986_3_gram0_run0_eq : (box11986_3_start.bind (run row11986Orientation.signs 7 0x2130b5a8a3855173b07240313270)) = box11986_3_gram0_run0 := by decide +kernel

private theorem box11986_3_gram0_run : box11986_3_start.bind (run row11986Orientation.signs 7 0x2130b5a8a3855173b07240313270) = box11986_3_gram0_run0 :=
  box11986_3_gram0_run0_eq

private def box11986_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram0_run0 0 0 0 10 (55047404217022) false).map Grid.toRows)
private def box11986_3_gram0_left : Option (Grid 12) := box11986_3_gram0_leftRows.map Grid.ofRows
private theorem box11986_3_gram0_left_eq : splitChild? row11986Orientation.signs box11986_3_gram0_run0 0 0 0 10 (55047404217022) false = box11986_3_gram0_left := by decide +kernel

private def box11986_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram0_run0 0 0 0 10 (55047404217022) true).map Grid.toRows)
private def box11986_3_gram0_right : Option (Grid 12) := box11986_3_gram0_rightRows.map Grid.ofRows
private theorem box11986_3_gram0_right_eq : splitChild? row11986Orientation.signs box11986_3_gram0_run0 0 0 0 10 (55047404217022) true = box11986_3_gram0_right := by decide +kernel

private def box11986_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram0_left.bind (run row11986Orientation.signs 4 0xa053a375a783a320))).map Grid.toRows)
private def box11986_3_gram1_run0 : Option (Grid 12) := box11986_3_gram1_run0Rows.map Grid.ofRows
private theorem box11986_3_gram1_run0_eq : (box11986_3_gram0_left.bind (run row11986Orientation.signs 4 0xa053a375a783a320)) = box11986_3_gram1_run0 := by decide +kernel

private theorem box11986_3_gram1_run : box11986_3_gram0_left.bind (run row11986Orientation.signs 4 0xa053a375a783a320) = box11986_3_gram1_run0 :=
  box11986_3_gram1_run0_eq

private def box11986_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram1_run0 0 0 0 10 (-19754730047440) false).map Grid.toRows)
private def box11986_3_gram1_left : Option (Grid 12) := box11986_3_gram1_leftRows.map Grid.ofRows
private theorem box11986_3_gram1_left_eq : splitChild? row11986Orientation.signs box11986_3_gram1_run0 0 0 0 10 (-19754730047440) false = box11986_3_gram1_left := by decide +kernel

private def box11986_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram1_run0 0 0 0 10 (-19754730047440) true).map Grid.toRows)
private def box11986_3_gram1_right : Option (Grid 12) := box11986_3_gram1_rightRows.map Grid.ofRows
private theorem box11986_3_gram1_right_eq : splitChild? row11986Orientation.signs box11986_3_gram1_run0 0 0 0 10 (-19754730047440) true = box11986_3_gram1_right := by decide +kernel

private def box11986_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320))).map Grid.toRows)
private def box11986_3_gram2_run0 : Option (Grid 12) := box11986_3_gram2_run0Rows.map Grid.ofRows
private theorem box11986_3_gram2_run0_eq : (box11986_3_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320)) = box11986_3_gram2_run0 := by decide +kernel

private theorem box11986_3_gram2_run : box11986_3_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320) = box11986_3_gram2_run0 :=
  box11986_3_gram2_run0_eq

def box11986_3_gram2 : Tree 12 := .close 5 0xa320321021a0a130a320
private theorem box11986_3_gram2_checked : box11986_3_gram2.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box11986_3_gram2_run (by decide +kernel)

private theorem box11986_3_gram3_run : box11986_3_gram1_right.bind (run row11986Orientation.signs 0 0x0) = box11986_3_gram1_right :=
  run_from_zero row11986Orientation.signs 0 box11986_3_gram1_right

private def box11986_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram1_right 0 0 0 5 (82056188583742) false).map Grid.toRows)
private def box11986_3_gram3_left : Option (Grid 12) := box11986_3_gram3_leftRows.map Grid.ofRows
private theorem box11986_3_gram3_left_eq : splitChild? row11986Orientation.signs box11986_3_gram1_right 0 0 0 5 (82056188583742) false = box11986_3_gram3_left := by decide +kernel

private def box11986_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram1_right 0 0 0 5 (82056188583742) true).map Grid.toRows)
private def box11986_3_gram3_right : Option (Grid 12) := box11986_3_gram3_rightRows.map Grid.ofRows
private theorem box11986_3_gram3_right_eq : splitChild? row11986Orientation.signs box11986_3_gram1_right 0 0 0 5 (82056188583742) true = box11986_3_gram3_right := by decide +kernel

private def box11986_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram3_left.bind (run row11986Orientation.signs 14 0x71522150723051302130321050737053703221303210708521505130))).map Grid.toRows)
private def box11986_3_gram4_run0 : Option (Grid 12) := box11986_3_gram4_run0Rows.map Grid.ofRows
private theorem box11986_3_gram4_run0_eq : (box11986_3_gram3_left.bind (run row11986Orientation.signs 14 0x71522150723051302130321050737053703221303210708521505130)) = box11986_3_gram4_run0 := by decide +kernel

private theorem box11986_3_gram4_run : box11986_3_gram3_left.bind (run row11986Orientation.signs 14 0x71522150723051302130321050737053703221303210708521505130) = box11986_3_gram4_run0 :=
  box11986_3_gram4_run0_eq

def box11986_3_gram4 : Tree 12 := .close 14 0x71522150723051302130321050737053703221303210708521505130
private theorem box11986_3_gram4_checked : box11986_3_gram4.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box11986_3_gram4_run (by decide +kernel)

private def box11986_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram3_right.bind (run row11986Orientation.signs 7 0x50a332a0a350a25050a3a0537053))).map Grid.toRows)
private def box11986_3_gram5_run0 : Option (Grid 12) := box11986_3_gram5_run0Rows.map Grid.ofRows
private theorem box11986_3_gram5_run0_eq : (box11986_3_gram3_right.bind (run row11986Orientation.signs 7 0x50a332a0a350a25050a3a0537053)) = box11986_3_gram5_run0 := by decide +kernel

private theorem box11986_3_gram5_run : box11986_3_gram3_right.bind (run row11986Orientation.signs 7 0x50a332a0a350a25050a3a0537053) = box11986_3_gram5_run0 :=
  box11986_3_gram5_run0_eq

private def box11986_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram5_run0 0 0 0 10 (18563998155483) false).map Grid.toRows)
private def box11986_3_gram5_left : Option (Grid 12) := box11986_3_gram5_leftRows.map Grid.ofRows
private theorem box11986_3_gram5_left_eq : splitChild? row11986Orientation.signs box11986_3_gram5_run0 0 0 0 10 (18563998155483) false = box11986_3_gram5_left := by decide +kernel

private def box11986_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram5_run0 0 0 0 10 (18563998155483) true).map Grid.toRows)
private def box11986_3_gram5_right : Option (Grid 12) := box11986_3_gram5_rightRows.map Grid.ofRows
private theorem box11986_3_gram5_right_eq : splitChild? row11986Orientation.signs box11986_3_gram5_run0 0 0 0 10 (18563998155483) true = box11986_3_gram5_right := by decide +kernel

private def box11986_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram5_left.bind (run row11986Orientation.signs 30 0xa194a983937291727132927132a021a0a250a13071302130a32032107285708591a480a350a3a2538253a04182a032a021a0a980a850a250a130a320))).map Grid.toRows)
private def box11986_3_gram6_run0 : Option (Grid 12) := box11986_3_gram6_run0Rows.map Grid.ofRows
private theorem box11986_3_gram6_run0_eq : (box11986_3_gram5_left.bind (run row11986Orientation.signs 30 0xa194a983937291727132927132a021a0a250a13071302130a32032107285708591a480a350a3a2538253a04182a032a021a0a980a850a250a130a320)) = box11986_3_gram6_run0 := by decide +kernel

private theorem box11986_3_gram6_run : box11986_3_gram5_left.bind (run row11986Orientation.signs 30 0xa194a983937291727132927132a021a0a250a13071302130a32032107285708591a480a350a3a2538253a04182a032a021a0a980a850a250a130a320) = box11986_3_gram6_run0 :=
  box11986_3_gram6_run0_eq

def box11986_3_gram6 : Tree 12 := .close 30 0xa194a983937291727132927132a021a0a250a13071302130a32032107285708591a480a350a3a2538253a04182a032a021a0a980a850a250a130a320
private theorem box11986_3_gram6_checked : box11986_3_gram6.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box11986_3_gram6_run (by decide +kernel)

private def box11986_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram5_right.bind (run row11986Orientation.signs 32 0x304143988453934184a043a0431080a3917271329271403143a032a021a02130a32043107285403132a04398a25382539372927184a032a02130a320728591a480a3a2538253a94132a0a320a253917232a02130a3204310728591a4a253825340a182a032a0a250a130))).map Grid.toRows)
private def box11986_3_gram7_run0 : Option (Grid 12) := box11986_3_gram7_run0Rows.map Grid.ofRows
private theorem box11986_3_gram7_run0_eq : (box11986_3_gram5_right.bind (run row11986Orientation.signs 32 0x304143988453934184a043a0431080a3917271329271403143a032a021a02130a32043107285403132a04398a25382539372927184a032a02130a320728591a480a3a2538253a94132a0a320a253917232a02130a3204310728591a4a253825340a182a032a0a250a130)) = box11986_3_gram7_run0 := by decide +kernel

private def box11986_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram7_run0.bind (run row11986Orientation.signs 21 0x304143988453934184a043a0431080a3917271329271403143a032a021a02130a32043107285403132a0))).map Grid.toRows)
private def box11986_3_gram7_run32 : Option (Grid 12) := box11986_3_gram7_run32Rows.map Grid.ofRows
private theorem box11986_3_gram7_run32_eq : (box11986_3_gram7_run0.bind (run row11986Orientation.signs 21 0x304143988453934184a043a0431080a3917271329271403143a032a021a02130a32043107285403132a0)) = box11986_3_gram7_run32 := by decide +kernel

private theorem box11986_3_gram7_run : box11986_3_gram5_right.bind (run row11986Orientation.signs 53 0x304143988453934184a043a0431080a3917271329271403143a032a021a02130a32043107285403132a04398a25382539372927184a032a02130a320728591a480a3a2538253a94132a0a320a253917232a02130a3204310728591a4a253825340a182a032a0a250a130) = box11986_3_gram7_run32 :=
  run_from_eq row11986Orientation.signs 32 21 0x304143988453934184a043a0431080a3917271329271403143a032a021a02130a32043107285403132a04398a25382539372927184a032a02130a320728591a480a3a2538253a94132a0a320a253917232a02130a3204310728591a4a253825340a182a032a0a250a130 box11986_3_gram7_run0_eq (box11986_3_gram7_run32_eq)

def box11986_3_gram7 : Tree 12 := .close 53 0x304143988453934184a043a0431080a3917271329271403143a032a021a02130a32043107285403132a04398a25382539372927184a032a02130a320728591a480a3a2538253a94132a0a320a253917232a02130a3204310728591a4a253825340a182a032a0a250a130
private theorem box11986_3_gram7_checked : box11986_3_gram7.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box11986_3_gram7_run (by decide +kernel)

def box11986_3_gram5 : Tree 12 := .split 7 0x50a332a0a350a25050a3a0537053 0 10 (18563998155483) box11986_3_gram6 box11986_3_gram7
private theorem box11986_3_gram5_checked : box11986_3_gram5.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box11986_3_gram5_run box11986_3_gram5_left_eq box11986_3_gram5_right_eq box11986_3_gram6_checked box11986_3_gram7_checked

def box11986_3_gram3 : Tree 12 := .split 0 0x0 0 5 (82056188583742) box11986_3_gram4 box11986_3_gram5
private theorem box11986_3_gram3_checked : box11986_3_gram3.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11986_3_gram3_run box11986_3_gram3_left_eq box11986_3_gram3_right_eq box11986_3_gram4_checked box11986_3_gram5_checked

def box11986_3_gram1 : Tree 12 := .split 4 0xa053a375a783a320 0 10 (-19754730047440) box11986_3_gram2 box11986_3_gram3
private theorem box11986_3_gram1_checked : box11986_3_gram1.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11986_3_gram1_run box11986_3_gram1_left_eq box11986_3_gram1_right_eq box11986_3_gram2_checked box11986_3_gram3_checked

private theorem box11986_3_gram8_run : box11986_3_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_3_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_3_gram0_right

private def box11986_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram0_right 0 0 0 5 (104679413060277) false).map Grid.toRows)
private def box11986_3_gram8_left : Option (Grid 12) := box11986_3_gram8_leftRows.map Grid.ofRows
private theorem box11986_3_gram8_left_eq : splitChild? row11986Orientation.signs box11986_3_gram0_right 0 0 0 5 (104679413060277) false = box11986_3_gram8_left := by decide +kernel

private def box11986_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram0_right 0 0 0 5 (104679413060277) true).map Grid.toRows)
private def box11986_3_gram8_right : Option (Grid 12) := box11986_3_gram8_rightRows.map Grid.ofRows
private theorem box11986_3_gram8_right_eq : splitChild? row11986Orientation.signs box11986_3_gram0_right 0 0 0 5 (104679413060277) true = box11986_3_gram8_right := by decide +kernel

private theorem box11986_3_gram9_run : box11986_3_gram8_left.bind (run row11986Orientation.signs 0 0x0) = box11986_3_gram8_left :=
  run_from_zero row11986Orientation.signs 0 box11986_3_gram8_left

private def box11986_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram8_left 0 0 0 10 (130156515491633) false).map Grid.toRows)
private def box11986_3_gram9_left : Option (Grid 12) := box11986_3_gram9_leftRows.map Grid.ofRows
private theorem box11986_3_gram9_left_eq : splitChild? row11986Orientation.signs box11986_3_gram8_left 0 0 0 10 (130156515491633) false = box11986_3_gram9_left := by decide +kernel

private def box11986_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram8_left 0 0 0 10 (130156515491633) true).map Grid.toRows)
private def box11986_3_gram9_right : Option (Grid 12) := box11986_3_gram9_rightRows.map Grid.ofRows
private theorem box11986_3_gram9_right_eq : splitChild? row11986Orientation.signs box11986_3_gram8_left 0 0 0 10 (130156515491633) true = box11986_3_gram9_right := by decide +kernel

private def box11986_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram9_left.bind (run row11986Orientation.signs 3 0xa310a130a310))).map Grid.toRows)
private def box11986_3_gram10_run0 : Option (Grid 12) := box11986_3_gram10_run0Rows.map Grid.ofRows
private theorem box11986_3_gram10_run0_eq : (box11986_3_gram9_left.bind (run row11986Orientation.signs 3 0xa310a130a310)) = box11986_3_gram10_run0 := by decide +kernel

private theorem box11986_3_gram10_run : box11986_3_gram9_left.bind (run row11986Orientation.signs 3 0xa310a130a310) = box11986_3_gram10_run0 :=
  box11986_3_gram10_run0_eq

private def box11986_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram10_run0 0 0 0 5 (60753839108459) false).map Grid.toRows)
private def box11986_3_gram10_left : Option (Grid 12) := box11986_3_gram10_leftRows.map Grid.ofRows
private theorem box11986_3_gram10_left_eq : splitChild? row11986Orientation.signs box11986_3_gram10_run0 0 0 0 5 (60753839108459) false = box11986_3_gram10_left := by decide +kernel

private def box11986_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram10_run0 0 0 0 5 (60753839108459) true).map Grid.toRows)
private def box11986_3_gram10_right : Option (Grid 12) := box11986_3_gram10_rightRows.map Grid.ofRows
private theorem box11986_3_gram10_right_eq : splitChild? row11986Orientation.signs box11986_3_gram10_run0 0 0 0 5 (60753839108459) true = box11986_3_gram10_right := by decide +kernel

private def box11986_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram10_left.bind (run row11986Orientation.signs 6 0xa310a031a350a15051305120))).map Grid.toRows)
private def box11986_3_gram11_run0 : Option (Grid 12) := box11986_3_gram11_run0Rows.map Grid.ofRows
private theorem box11986_3_gram11_run0_eq : (box11986_3_gram10_left.bind (run row11986Orientation.signs 6 0xa310a031a350a15051305120)) = box11986_3_gram11_run0 := by decide +kernel

private theorem box11986_3_gram11_run : box11986_3_gram10_left.bind (run row11986Orientation.signs 6 0xa310a031a350a15051305120) = box11986_3_gram11_run0 :=
  box11986_3_gram11_run0_eq

def box11986_3_gram11 : Tree 12 := .close 6 0xa310a031a350a15051305120
private theorem box11986_3_gram11_checked : box11986_3_gram11.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box11986_3_gram11_run (by decide +kernel)

private def box11986_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram10_right.bind (run row11986Orientation.signs 32 0x905454a350a39583a0534053954390a293819271a341934154a0a3504350a9405430431081949184908454a350a38453a253a0539172906292719071a341403184a032a0a35043502130431032107285a87591a4819454a38073a753a2538253a05391726072a941a341403184a0a180a350435071304310a05370324031a721a32154a0a18043507130213043103210a253a053917290414031a321435021303210728591a48073a25382537053827154a0a1803250213043103210708581538053405154a0a35021505130))).map Grid.toRows)
private def box11986_3_gram12_run0 : Option (Grid 12) := box11986_3_gram12_run0Rows.map Grid.ofRows
private theorem box11986_3_gram12_run0_eq : (box11986_3_gram10_right.bind (run row11986Orientation.signs 32 0x905454a350a39583a0534053954390a293819271a341934154a0a3504350a9405430431081949184908454a350a38453a253a0539172906292719071a341403184a032a0a35043502130431032107285a87591a4819454a38073a753a2538253a05391726072a941a341403184a0a180a350435071304310a05370324031a721a32154a0a18043507130213043103210a253a053917290414031a321435021303210728591a48073a25382537053827154a0a1803250213043103210708581538053405154a0a35021505130)) = box11986_3_gram12_run0 := by decide +kernel

private def box11986_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram12_run0.bind (run row11986Orientation.signs 32 0x905454a350a39583a0534053954390a293819271a341934154a0a3504350a9405430431081949184908454a350a38453a253a0539172906292719071a341403184a032a0a35043502130431032107285a87591a4819454a38073a753a2538253a05391726072a941a341403184a0a180a350435071304310a05370324031a721a32154a0a180435071302130))).map Grid.toRows)
private def box11986_3_gram12_run32 : Option (Grid 12) := box11986_3_gram12_run32Rows.map Grid.ofRows
private theorem box11986_3_gram12_run32_eq : (box11986_3_gram12_run0.bind (run row11986Orientation.signs 32 0x905454a350a39583a0534053954390a293819271a341934154a0a3504350a9405430431081949184908454a350a38453a253a0539172906292719071a341403184a032a0a35043502130431032107285a87591a4819454a38073a753a2538253a05391726072a941a341403184a0a180a350435071304310a05370324031a721a32154a0a180435071302130)) = box11986_3_gram12_run32 := by decide +kernel

private def box11986_3_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram12_run32.bind (run row11986Orientation.signs 32 0x905454a350a39583a0534053954390a293819271a341934154a0a3504350a9405430431081949184908454a350a38453a253a0539172906292719071a341403184a032a0a350435021304310))).map Grid.toRows)
private def box11986_3_gram12_run64 : Option (Grid 12) := box11986_3_gram12_run64Rows.map Grid.ofRows
private theorem box11986_3_gram12_run64_eq : (box11986_3_gram12_run32.bind (run row11986Orientation.signs 32 0x905454a350a39583a0534053954390a293819271a341934154a0a3504350a9405430431081949184908454a350a38453a253a0539172906292719071a341403184a032a0a350435021304310)) = box11986_3_gram12_run64 := by decide +kernel

private def box11986_3_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram12_run64.bind (run row11986Orientation.signs 6 0x905454a350a39583a0534053))).map Grid.toRows)
private def box11986_3_gram12_run96 : Option (Grid 12) := box11986_3_gram12_run96Rows.map Grid.ofRows
private theorem box11986_3_gram12_run96_eq : (box11986_3_gram12_run64.bind (run row11986Orientation.signs 6 0x905454a350a39583a0534053)) = box11986_3_gram12_run96 := by decide +kernel

private theorem box11986_3_gram12_run : box11986_3_gram10_right.bind (run row11986Orientation.signs 102 0x905454a350a39583a0534053954390a293819271a341934154a0a3504350a9405430431081949184908454a350a38453a253a0539172906292719071a341403184a032a0a35043502130431032107285a87591a4819454a38073a753a2538253a05391726072a941a341403184a0a180a350435071304310a05370324031a721a32154a0a18043507130213043103210a253a053917290414031a321435021303210728591a48073a25382537053827154a0a1803250213043103210708581538053405154a0a35021505130) = box11986_3_gram12_run96 :=
  run_from_eq row11986Orientation.signs 32 70 0x905454a350a39583a0534053954390a293819271a341934154a0a3504350a9405430431081949184908454a350a38453a253a0539172906292719071a341403184a032a0a35043502130431032107285a87591a4819454a38073a753a2538253a05391726072a941a341403184a0a180a350435071304310a05370324031a721a32154a0a18043507130213043103210a253a053917290414031a321435021303210728591a48073a25382537053827154a0a1803250213043103210708581538053405154a0a35021505130 box11986_3_gram12_run0_eq (run_from_eq row11986Orientation.signs 32 38 0x905454a350a39583a0534053954390a293819271a341934154a0a3504350a9405430431081949184908454a350a38453a253a0539172906292719071a341403184a032a0a35043502130431032107285a87591a4819454a38073a753a2538253a05391726072a941a341403184a0a180a350435071304310a05370324031a721a32154a0a180435071302130 box11986_3_gram12_run32_eq (run_from_eq row11986Orientation.signs 32 6 0x905454a350a39583a0534053954390a293819271a341934154a0a3504350a9405430431081949184908454a350a38453a253a0539172906292719071a341403184a032a0a350435021304310 box11986_3_gram12_run64_eq (box11986_3_gram12_run96_eq)))

def box11986_3_gram12 : Tree 12 := .close 102 0x905454a350a39583a0534053954390a293819271a341934154a0a3504350a9405430431081949184908454a350a38453a253a0539172906292719071a341403184a032a0a35043502130431032107285a87591a4819454a38073a753a2538253a05391726072a941a341403184a0a180a350435071304310a05370324031a721a32154a0a18043507130213043103210a253a053917290414031a321435021303210728591a48073a25382537053827154a0a1803250213043103210708581538053405154a0a35021505130
private theorem box11986_3_gram12_checked : box11986_3_gram12.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box11986_3_gram12_run (by decide +kernel)

def box11986_3_gram10 : Tree 12 := .split 3 0xa310a130a310 0 5 (60753839108459) box11986_3_gram11 box11986_3_gram12
private theorem box11986_3_gram10_checked : box11986_3_gram10.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box11986_3_gram10_run box11986_3_gram10_left_eq box11986_3_gram10_right_eq box11986_3_gram11_checked box11986_3_gram12_checked

private theorem box11986_3_gram13_run : box11986_3_gram9_right.bind (run row11986Orientation.signs 0 0x0) = box11986_3_gram9_right :=
  run_from_zero row11986Orientation.signs 0 box11986_3_gram9_right

private def box11986_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram9_right 0 0 0 5 (60753839108459) false).map Grid.toRows)
private def box11986_3_gram13_left : Option (Grid 12) := box11986_3_gram13_leftRows.map Grid.ofRows
private theorem box11986_3_gram13_left_eq : splitChild? row11986Orientation.signs box11986_3_gram9_right 0 0 0 5 (60753839108459) false = box11986_3_gram13_left := by decide +kernel

private def box11986_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram9_right 0 0 0 5 (60753839108459) true).map Grid.toRows)
private def box11986_3_gram13_right : Option (Grid 12) := box11986_3_gram13_rightRows.map Grid.ofRows
private theorem box11986_3_gram13_right_eq : splitChild? row11986Orientation.signs box11986_3_gram9_right 0 0 0 5 (60753839108459) true = box11986_3_gram13_right := by decide +kernel

private def box11986_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130))).map Grid.toRows)
private def box11986_3_gram14_run0 : Option (Grid 12) := box11986_3_gram14_run0Rows.map Grid.ofRows
private theorem box11986_3_gram14_run0_eq : (box11986_3_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130)) = box11986_3_gram14_run0 := by decide +kernel

private theorem box11986_3_gram14_run : box11986_3_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130) = box11986_3_gram14_run0 :=
  box11986_3_gram14_run0_eq

def box11986_3_gram14 : Tree 12 := .close 2 0xa0515130
private theorem box11986_3_gram14_checked : box11986_3_gram14.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box11986_3_gram14_run (by decide +kernel)

private def box11986_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram13_right.bind (run row11986Orientation.signs 4 0x50a1a051a1505130))).map Grid.toRows)
private def box11986_3_gram15_run0 : Option (Grid 12) := box11986_3_gram15_run0Rows.map Grid.ofRows
private theorem box11986_3_gram15_run0_eq : (box11986_3_gram13_right.bind (run row11986Orientation.signs 4 0x50a1a051a1505130)) = box11986_3_gram15_run0 := by decide +kernel

private theorem box11986_3_gram15_run : box11986_3_gram13_right.bind (run row11986Orientation.signs 4 0x50a1a051a1505130) = box11986_3_gram15_run0 :=
  box11986_3_gram15_run0_eq

def box11986_3_gram15 : Tree 12 := .close 4 0x50a1a051a1505130
private theorem box11986_3_gram15_checked : box11986_3_gram15.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box11986_3_gram15_run (by decide +kernel)

def box11986_3_gram13 : Tree 12 := .split 0 0x0 0 5 (60753839108459) box11986_3_gram14 box11986_3_gram15
private theorem box11986_3_gram13_checked : box11986_3_gram13.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box11986_3_gram13_run box11986_3_gram13_left_eq box11986_3_gram13_right_eq box11986_3_gram14_checked box11986_3_gram15_checked

def box11986_3_gram9 : Tree 12 := .split 0 0x0 0 10 (130156515491633) box11986_3_gram10 box11986_3_gram13
private theorem box11986_3_gram9_checked : box11986_3_gram9.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box11986_3_gram9_run box11986_3_gram9_left_eq box11986_3_gram9_right_eq box11986_3_gram10_checked box11986_3_gram13_checked

private def box11986_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram8_right.bind (run row11986Orientation.signs 2 0x21707053))).map Grid.toRows)
private def box11986_3_gram16_run0 : Option (Grid 12) := box11986_3_gram16_run0Rows.map Grid.ofRows
private theorem box11986_3_gram16_run0_eq : (box11986_3_gram8_right.bind (run row11986Orientation.signs 2 0x21707053)) = box11986_3_gram16_run0 := by decide +kernel

private theorem box11986_3_gram16_run : box11986_3_gram8_right.bind (run row11986Orientation.signs 2 0x21707053) = box11986_3_gram16_run0 :=
  box11986_3_gram16_run0_eq

private def box11986_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram16_run0 0 0 0 10 (130156515491633) false).map Grid.toRows)
private def box11986_3_gram16_left : Option (Grid 12) := box11986_3_gram16_leftRows.map Grid.ofRows
private theorem box11986_3_gram16_left_eq : splitChild? row11986Orientation.signs box11986_3_gram16_run0 0 0 0 10 (130156515491633) false = box11986_3_gram16_left := by decide +kernel

private def box11986_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram16_run0 0 0 0 10 (130156515491633) true).map Grid.toRows)
private def box11986_3_gram16_right : Option (Grid 12) := box11986_3_gram16_rightRows.map Grid.ofRows
private theorem box11986_3_gram16_right_eq : splitChild? row11986Orientation.signs box11986_3_gram16_run0 0 0 0 10 (130156515491633) true = box11986_3_gram16_right := by decide +kernel

private def box11986_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram16_left.bind (run row11986Orientation.signs 3 0x9172a375a780))).map Grid.toRows)
private def box11986_3_gram17_run0 : Option (Grid 12) := box11986_3_gram17_run0Rows.map Grid.ofRows
private theorem box11986_3_gram17_run0_eq : (box11986_3_gram16_left.bind (run row11986Orientation.signs 3 0x9172a375a780)) = box11986_3_gram17_run0 := by decide +kernel

private theorem box11986_3_gram17_run : box11986_3_gram16_left.bind (run row11986Orientation.signs 3 0x9172a375a780) = box11986_3_gram17_run0 :=
  box11986_3_gram17_run0_eq

private def box11986_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram17_run0 0 0 0 5 (144773067751734) false).map Grid.toRows)
private def box11986_3_gram17_left : Option (Grid 12) := box11986_3_gram17_leftRows.map Grid.ofRows
private theorem box11986_3_gram17_left_eq : splitChild? row11986Orientation.signs box11986_3_gram17_run0 0 0 0 5 (144773067751734) false = box11986_3_gram17_left := by decide +kernel

private def box11986_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram17_run0 0 0 0 5 (144773067751734) true).map Grid.toRows)
private def box11986_3_gram17_right : Option (Grid 12) := box11986_3_gram17_rightRows.map Grid.ofRows
private theorem box11986_3_gram17_right_eq : splitChild? row11986Orientation.signs box11986_3_gram17_run0 0 0 0 5 (144773067751734) true = box11986_3_gram17_right := by decide +kernel

private theorem box11986_3_gram18_run : box11986_3_gram17_left.bind (run row11986Orientation.signs 0 0x0) = box11986_3_gram17_left :=
  run_from_zero row11986Orientation.signs 0 box11986_3_gram17_left

private def box11986_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram17_left 0 0 0 10 (92601959854327) false).map Grid.toRows)
private def box11986_3_gram18_left : Option (Grid 12) := box11986_3_gram18_leftRows.map Grid.ofRows
private theorem box11986_3_gram18_left_eq : splitChild? row11986Orientation.signs box11986_3_gram17_left 0 0 0 10 (92601959854327) false = box11986_3_gram18_left := by decide +kernel

private def box11986_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram17_left 0 0 0 10 (92601959854327) true).map Grid.toRows)
private def box11986_3_gram18_right : Option (Grid 12) := box11986_3_gram18_rightRows.map Grid.ofRows
private theorem box11986_3_gram18_right_eq : splitChild? row11986Orientation.signs box11986_3_gram17_left 0 0 0 10 (92601959854327) true = box11986_3_gram18_right := by decide +kernel

private def box11986_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram18_left.bind (run row11986Orientation.signs 32 0xa051a031a3215021a1205120a2103210219791a4a1947183518391729271a98021708194718381539172907251329271907184a0728591a4819480a382539172a941403184a043a032a02170431070a57285a87591a480a3a753a253825340a1a94182a032a0a250a130a310))).map Grid.toRows)
private def box11986_3_gram19_run0 : Option (Grid 12) := box11986_3_gram19_run0Rows.map Grid.ofRows
private theorem box11986_3_gram19_run0_eq : (box11986_3_gram18_left.bind (run row11986Orientation.signs 32 0xa051a031a3215021a1205120a2103210219791a4a1947183518391729271a98021708194718381539172907251329271907184a0728591a4819480a382539172a941403184a043a032a02170431070a57285a87591a480a3a753a253825340a1a94182a032a0a250a130a310)) = box11986_3_gram19_run0 := by decide +kernel

private def box11986_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram19_run0.bind (run row11986Orientation.signs 22 0xa051a031a3215021a1205120a2103210219791a4a1947183518391729271a980217081947183815391729072))).map Grid.toRows)
private def box11986_3_gram19_run32 : Option (Grid 12) := box11986_3_gram19_run32Rows.map Grid.ofRows
private theorem box11986_3_gram19_run32_eq : (box11986_3_gram19_run0.bind (run row11986Orientation.signs 22 0xa051a031a3215021a1205120a2103210219791a4a1947183518391729271a980217081947183815391729072)) = box11986_3_gram19_run32 := by decide +kernel

private theorem box11986_3_gram19_run : box11986_3_gram18_left.bind (run row11986Orientation.signs 54 0xa051a031a3215021a1205120a2103210219791a4a1947183518391729271a98021708194718381539172907251329271907184a0728591a4819480a382539172a941403184a043a032a02170431070a57285a87591a480a3a753a253825340a1a94182a032a0a250a130a310) = box11986_3_gram19_run32 :=
  run_from_eq row11986Orientation.signs 32 22 0xa051a031a3215021a1205120a2103210219791a4a1947183518391729271a98021708194718381539172907251329271907184a0728591a4819480a382539172a941403184a043a032a02170431070a57285a87591a480a3a753a253825340a1a94182a032a0a250a130a310 box11986_3_gram19_run0_eq (box11986_3_gram19_run32_eq)

def box11986_3_gram19 : Tree 12 := .close 54 0xa051a031a3215021a1205120a2103210219791a4a1947183518391729271a98021708194718381539172907251329271907184a0728591a4819480a382539172a941403184a043a032a02170431070a57285a87591a480a3a753a253825340a1a94182a032a0a250a130a310
private theorem box11986_3_gram19_checked : box11986_3_gram19.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box11986_3_gram19_run (by decide +kernel)

private def box11986_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram18_right.bind (run row11986Orientation.signs 7 0xa310b0a891a4825332a0a250a130))).map Grid.toRows)
private def box11986_3_gram20_run0 : Option (Grid 12) := box11986_3_gram20_run0Rows.map Grid.ofRows
private theorem box11986_3_gram20_run0_eq : (box11986_3_gram18_right.bind (run row11986Orientation.signs 7 0xa310b0a891a4825332a0a250a130)) = box11986_3_gram20_run0 := by decide +kernel

private theorem box11986_3_gram20_run : box11986_3_gram18_right.bind (run row11986Orientation.signs 7 0xa310b0a891a4825332a0a250a130) = box11986_3_gram20_run0 :=
  box11986_3_gram20_run0_eq

private def box11986_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram20_run0 0 0 0 5 (124726240406005) false).map Grid.toRows)
private def box11986_3_gram20_left : Option (Grid 12) := box11986_3_gram20_leftRows.map Grid.ofRows
private theorem box11986_3_gram20_left_eq : splitChild? row11986Orientation.signs box11986_3_gram20_run0 0 0 0 5 (124726240406005) false = box11986_3_gram20_left := by decide +kernel

private def box11986_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram20_run0 0 0 0 5 (124726240406005) true).map Grid.toRows)
private def box11986_3_gram20_right : Option (Grid 12) := box11986_3_gram20_rightRows.map Grid.ofRows
private theorem box11986_3_gram20_right_eq : splitChild? row11986Orientation.signs box11986_3_gram20_run0 0 0 0 5 (124726240406005) true = box11986_3_gram20_right := by decide +kernel

private def box11986_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram20_left.bind (run row11986Orientation.signs 27 0x5410409890729271907184a054a072857085a87591a4a75382537153a05380534051a94154a082a032a051a0a350a250a15021505130))).map Grid.toRows)
private def box11986_3_gram21_run0 : Option (Grid 12) := box11986_3_gram21_run0Rows.map Grid.ofRows
private theorem box11986_3_gram21_run0_eq : (box11986_3_gram20_left.bind (run row11986Orientation.signs 27 0x5410409890729271907184a054a072857085a87591a4a75382537153a05380534051a94154a082a032a051a0a350a250a15021505130)) = box11986_3_gram21_run0 := by decide +kernel

private theorem box11986_3_gram21_run : box11986_3_gram20_left.bind (run row11986Orientation.signs 27 0x5410409890729271907184a054a072857085a87591a4a75382537153a05380534051a94154a082a032a051a0a350a250a15021505130) = box11986_3_gram21_run0 :=
  box11986_3_gram21_run0_eq

def box11986_3_gram21 : Tree 12 := .close 27 0x5410409890729271907184a054a072857085a87591a4a75382537153a05380534051a94154a082a032a051a0a350a250a15021505130
private theorem box11986_3_gram21_checked : box11986_3_gram21.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box11986_3_gram21_run (by decide +kernel)

private def box11986_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram20_right.bind (run row11986Orientation.signs 32 0xa2b7b29672858253a7b2b962927182b032a0b970b270a2b7b296a753b072b980a310b296a19491729072b98021707285907292719071217082a570a5705391729052927121a0a250))).map Grid.toRows)
private def box11986_3_gram22_run0 : Option (Grid 12) := box11986_3_gram22_run0Rows.map Grid.ofRows
private theorem box11986_3_gram22_run0_eq : (box11986_3_gram20_right.bind (run row11986Orientation.signs 32 0xa2b7b29672858253a7b2b962927182b032a0b970b270a2b7b296a753b072b980a310b296a19491729072b98021707285907292719071217082a570a5705391729052927121a0a250)) = box11986_3_gram22_run0 := by decide +kernel

private def box11986_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram22_run0.bind (run row11986Orientation.signs 4 0xa2b7b29672858253))).map Grid.toRows)
private def box11986_3_gram22_run32 : Option (Grid 12) := box11986_3_gram22_run32Rows.map Grid.ofRows
private theorem box11986_3_gram22_run32_eq : (box11986_3_gram22_run0.bind (run row11986Orientation.signs 4 0xa2b7b29672858253)) = box11986_3_gram22_run32 := by decide +kernel

private theorem box11986_3_gram22_run : box11986_3_gram20_right.bind (run row11986Orientation.signs 36 0xa2b7b29672858253a7b2b962927182b032a0b970b270a2b7b296a753b072b980a310b296a19491729072b98021707285907292719071217082a570a5705391729052927121a0a250) = box11986_3_gram22_run32 :=
  run_from_eq row11986Orientation.signs 32 4 0xa2b7b29672858253a7b2b962927182b032a0b970b270a2b7b296a753b072b980a310b296a19491729072b98021707285907292719071217082a570a5705391729052927121a0a250 box11986_3_gram22_run0_eq (box11986_3_gram22_run32_eq)

def box11986_3_gram22 : Tree 12 := .close 36 0xa2b7b29672858253a7b2b962927182b032a0b970b270a2b7b296a753b072b980a310b296a19491729072b98021707285907292719071217082a570a5705391729052927121a0a250
private theorem box11986_3_gram22_checked : box11986_3_gram22.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box11986_3_gram22_run (by decide +kernel)

def box11986_3_gram20 : Tree 12 := .split 7 0xa310b0a891a4825332a0a250a130 0 5 (124726240406005) box11986_3_gram21 box11986_3_gram22
private theorem box11986_3_gram20_checked : box11986_3_gram20.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box11986_3_gram20_run box11986_3_gram20_left_eq box11986_3_gram20_right_eq box11986_3_gram21_checked box11986_3_gram22_checked

def box11986_3_gram18 : Tree 12 := .split 0 0x0 0 10 (92601959854327) box11986_3_gram19 box11986_3_gram20
private theorem box11986_3_gram18_checked : box11986_3_gram18.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box11986_3_gram18_run box11986_3_gram18_left_eq box11986_3_gram18_right_eq box11986_3_gram19_checked box11986_3_gram20_checked

private def box11986_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram17_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_3_gram23_run0 : Option (Grid 12) := box11986_3_gram23_run0Rows.map Grid.ofRows
private theorem box11986_3_gram23_run0_eq : (box11986_3_gram17_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_3_gram23_run0 := by decide +kernel

private theorem box11986_3_gram23_run : box11986_3_gram17_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_3_gram23_run0 :=
  box11986_3_gram23_run0_eq

def box11986_3_gram23 : Tree 12 := .close 1 0x5130
private theorem box11986_3_gram23_checked : box11986_3_gram23.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box11986_3_gram23_run (by decide +kernel)

def box11986_3_gram17 : Tree 12 := .split 3 0x9172a375a780 0 5 (144773067751734) box11986_3_gram18 box11986_3_gram23
private theorem box11986_3_gram17_checked : box11986_3_gram17.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box11986_3_gram17_run box11986_3_gram17_left_eq box11986_3_gram17_right_eq box11986_3_gram18_checked box11986_3_gram23_checked

private theorem box11986_3_gram24_run : box11986_3_gram16_right.bind (run row11986Orientation.signs 0 0x0) = box11986_3_gram16_right :=
  run_from_zero row11986Orientation.signs 0 box11986_3_gram16_right

private def box11986_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram16_right 0 0 0 5 (144773067751734) false).map Grid.toRows)
private def box11986_3_gram24_left : Option (Grid 12) := box11986_3_gram24_leftRows.map Grid.ofRows
private theorem box11986_3_gram24_left_eq : splitChild? row11986Orientation.signs box11986_3_gram16_right 0 0 0 5 (144773067751734) false = box11986_3_gram24_left := by decide +kernel

private def box11986_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram16_right 0 0 0 5 (144773067751734) true).map Grid.toRows)
private def box11986_3_gram24_right : Option (Grid 12) := box11986_3_gram24_rightRows.map Grid.ofRows
private theorem box11986_3_gram24_right_eq : splitChild? row11986Orientation.signs box11986_3_gram16_right 0 0 0 5 (144773067751734) true = box11986_3_gram24_right := by decide +kernel

private theorem box11986_3_gram25_run : box11986_3_gram24_left.bind (run row11986Orientation.signs 0 0x0) = box11986_3_gram24_left :=
  run_from_zero row11986Orientation.signs 0 box11986_3_gram24_left

private def box11986_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram24_left 0 0 0 10 (167711071128939) false).map Grid.toRows)
private def box11986_3_gram25_left : Option (Grid 12) := box11986_3_gram25_leftRows.map Grid.ofRows
private theorem box11986_3_gram25_left_eq : splitChild? row11986Orientation.signs box11986_3_gram24_left 0 0 0 10 (167711071128939) false = box11986_3_gram25_left := by decide +kernel

private def box11986_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram24_left 0 0 0 10 (167711071128939) true).map Grid.toRows)
private def box11986_3_gram25_right : Option (Grid 12) := box11986_3_gram25_rightRows.map Grid.ofRows
private theorem box11986_3_gram25_right_eq : splitChild? row11986Orientation.signs box11986_3_gram24_left 0 0 0 10 (167711071128939) true = box11986_3_gram25_right := by decide +kernel

private def box11986_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram25_left.bind (run row11986Orientation.signs 8 0x4031431090414031431040a554a0a310))).map Grid.toRows)
private def box11986_3_gram26_run0 : Option (Grid 12) := box11986_3_gram26_run0Rows.map Grid.ofRows
private theorem box11986_3_gram26_run0_eq : (box11986_3_gram25_left.bind (run row11986Orientation.signs 8 0x4031431090414031431040a554a0a310)) = box11986_3_gram26_run0 := by decide +kernel

private theorem box11986_3_gram26_run : box11986_3_gram25_left.bind (run row11986Orientation.signs 8 0x4031431090414031431040a554a0a310) = box11986_3_gram26_run0 :=
  box11986_3_gram26_run0_eq

private def box11986_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram26_run0 0 0 0 5 (124726240406005) false).map Grid.toRows)
private def box11986_3_gram26_left : Option (Grid 12) := box11986_3_gram26_leftRows.map Grid.ofRows
private theorem box11986_3_gram26_left_eq : splitChild? row11986Orientation.signs box11986_3_gram26_run0 0 0 0 5 (124726240406005) false = box11986_3_gram26_left := by decide +kernel

private def box11986_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram26_run0 0 0 0 5 (124726240406005) true).map Grid.toRows)
private def box11986_3_gram26_right : Option (Grid 12) := box11986_3_gram26_rightRows.map Grid.ofRows
private theorem box11986_3_gram26_right_eq : splitChild? row11986Orientation.signs box11986_3_gram26_run0 0 0 0 5 (124726240406005) true = box11986_3_gram26_right := by decide +kernel

private def box11986_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram26_left.bind (run row11986Orientation.signs 4 0xa05151a0a1505130))).map Grid.toRows)
private def box11986_3_gram27_run0 : Option (Grid 12) := box11986_3_gram27_run0Rows.map Grid.ofRows
private theorem box11986_3_gram27_run0_eq : (box11986_3_gram26_left.bind (run row11986Orientation.signs 4 0xa05151a0a1505130)) = box11986_3_gram27_run0 := by decide +kernel

private theorem box11986_3_gram27_run : box11986_3_gram26_left.bind (run row11986Orientation.signs 4 0xa05151a0a1505130) = box11986_3_gram27_run0 :=
  box11986_3_gram27_run0_eq

def box11986_3_gram27 : Tree 12 := .close 4 0xa05151a0a1505130
private theorem box11986_3_gram27_checked : box11986_3_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box11986_3_gram27_run (by decide +kernel)

private def box11986_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram26_right.bind (run row11986Orientation.signs 32 0x40a554a34031431040a554a34031431040a554a3431040314310403143104031431040a5907154a040a591729271403154a0431040a55183403154a081702170431040a57053403154a0a2504310))).map Grid.toRows)
private def box11986_3_gram28_run0 : Option (Grid 12) := box11986_3_gram28_run0Rows.map Grid.ofRows
private theorem box11986_3_gram28_run0_eq : (box11986_3_gram26_right.bind (run row11986Orientation.signs 32 0x40a554a34031431040a554a34031431040a554a3431040314310403143104031431040a5907154a040a591729271403154a0431040a55183403154a081702170431040a57053403154a0a2504310)) = box11986_3_gram28_run0 := by decide +kernel

private def box11986_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram28_run0.bind (run row11986Orientation.signs 7 0x40a554a34031431040a554a34031))).map Grid.toRows)
private def box11986_3_gram28_run32 : Option (Grid 12) := box11986_3_gram28_run32Rows.map Grid.ofRows
private theorem box11986_3_gram28_run32_eq : (box11986_3_gram28_run0.bind (run row11986Orientation.signs 7 0x40a554a34031431040a554a34031)) = box11986_3_gram28_run32 := by decide +kernel

private theorem box11986_3_gram28_run : box11986_3_gram26_right.bind (run row11986Orientation.signs 39 0x40a554a34031431040a554a34031431040a554a3431040314310403143104031431040a5907154a040a591729271403154a0431040a55183403154a081702170431040a57053403154a0a2504310) = box11986_3_gram28_run32 :=
  run_from_eq row11986Orientation.signs 32 7 0x40a554a34031431040a554a34031431040a554a3431040314310403143104031431040a5907154a040a591729271403154a0431040a55183403154a081702170431040a57053403154a0a2504310 box11986_3_gram28_run0_eq (box11986_3_gram28_run32_eq)

private def box11986_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram28_run32 0 0 0 10 (148933793310286) false).map Grid.toRows)
private def box11986_3_gram28_left : Option (Grid 12) := box11986_3_gram28_leftRows.map Grid.ofRows
private theorem box11986_3_gram28_left_eq : splitChild? row11986Orientation.signs box11986_3_gram28_run32 0 0 0 10 (148933793310286) false = box11986_3_gram28_left := by decide +kernel

private def box11986_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_3_gram28_run32 0 0 0 10 (148933793310286) true).map Grid.toRows)
private def box11986_3_gram28_right : Option (Grid 12) := box11986_3_gram28_rightRows.map Grid.ofRows
private theorem box11986_3_gram28_right_eq : splitChild? row11986Orientation.signs box11986_3_gram28_run32 0 0 0 10 (148933793310286) true = box11986_3_gram28_right := by decide +kernel

private def box11986_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram28_left.bind (run row11986Orientation.signs 32 0x849084bab8a780a5a875a753a7b2b47290729271407121a0a31074baa2b7b296b475a19454a3a7537453917274919271435142a051a021a0b480b970b520a31074bab0a8b5a7b296a87591a4a19454a37483a753845391729072927190714351403151a021a0b480b970a130a310b0a840a5a875a37591a4a19454a3a75384539172907292714351403184a054a051a021a0a780a250a130a3104310))).map Grid.toRows)
private def box11986_3_gram29_run0 : Option (Grid 12) := box11986_3_gram29_run0Rows.map Grid.ofRows
private theorem box11986_3_gram29_run0_eq : (box11986_3_gram28_left.bind (run row11986Orientation.signs 32 0x849084bab8a780a5a875a753a7b2b47290729271407121a0a31074baa2b7b296b475a19454a3a7537453917274919271435142a051a021a0b480b970b520a31074bab0a8b5a7b296a87591a4a19454a37483a753845391729072927190714351403151a021a0b480b970a130a310b0a840a5a875a37591a4a19454a3a75384539172907292714351403184a054a051a021a0a780a250a130a3104310)) = box11986_3_gram29_run0 := by decide +kernel

private def box11986_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram29_run0.bind (run row11986Orientation.signs 32 0x849084bab8a780a5a875a753a7b2b47290729271407121a0a31074baa2b7b296b475a19454a3a7537453917274919271435142a051a021a0b480b970b520a31074bab0a8b5a7b296a87591a4a19454a37483a7538453917290729271))).map Grid.toRows)
private def box11986_3_gram29_run32 : Option (Grid 12) := box11986_3_gram29_run32Rows.map Grid.ofRows
private theorem box11986_3_gram29_run32_eq : (box11986_3_gram29_run0.bind (run row11986Orientation.signs 32 0x849084bab8a780a5a875a753a7b2b47290729271407121a0a31074baa2b7b296b475a19454a3a7537453917274919271435142a051a021a0b480b970b520a31074bab0a8b5a7b296a87591a4a19454a37483a7538453917290729271)) = box11986_3_gram29_run32 := by decide +kernel

private def box11986_3_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram29_run32.bind (run row11986Orientation.signs 14 0x849084bab8a780a5a875a753a7b2b47290729271407121a0a31074ba))).map Grid.toRows)
private def box11986_3_gram29_run64 : Option (Grid 12) := box11986_3_gram29_run64Rows.map Grid.ofRows
private theorem box11986_3_gram29_run64_eq : (box11986_3_gram29_run32.bind (run row11986Orientation.signs 14 0x849084bab8a780a5a875a753a7b2b47290729271407121a0a31074ba)) = box11986_3_gram29_run64 := by decide +kernel

private theorem box11986_3_gram29_run : box11986_3_gram28_left.bind (run row11986Orientation.signs 78 0x849084bab8a780a5a875a753a7b2b47290729271407121a0a31074baa2b7b296b475a19454a3a7537453917274919271435142a051a021a0b480b970b520a31074bab0a8b5a7b296a87591a4a19454a37483a753845391729072927190714351403151a021a0b480b970a130a310b0a840a5a875a37591a4a19454a3a75384539172907292714351403184a054a051a021a0a780a250a130a3104310) = box11986_3_gram29_run64 :=
  run_from_eq row11986Orientation.signs 32 46 0x849084bab8a780a5a875a753a7b2b47290729271407121a0a31074baa2b7b296b475a19454a3a7537453917274919271435142a051a021a0b480b970b520a31074bab0a8b5a7b296a87591a4a19454a37483a753845391729072927190714351403151a021a0b480b970a130a310b0a840a5a875a37591a4a19454a3a75384539172907292714351403184a054a051a021a0a780a250a130a3104310 box11986_3_gram29_run0_eq (run_from_eq row11986Orientation.signs 32 14 0x849084bab8a780a5a875a753a7b2b47290729271407121a0a31074baa2b7b296b475a19454a3a7537453917274919271435142a051a021a0b480b970b520a31074bab0a8b5a7b296a87591a4a19454a37483a7538453917290729271 box11986_3_gram29_run32_eq (box11986_3_gram29_run64_eq))

def box11986_3_gram29 : Tree 12 := .close 78 0x849084bab8a780a5a875a753a7b2b47290729271407121a0a31074baa2b7b296b475a19454a3a7537453917274919271435142a051a021a0b480b970b520a31074bab0a8b5a7b296a87591a4a19454a37483a753845391729072927190714351403151a021a0b480b970a130a310b0a840a5a875a37591a4a19454a3a75384539172907292714351403184a054a051a021a0a780a250a130a3104310
private theorem box11986_3_gram29_checked : box11986_3_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box11986_3_gram29_run (by decide +kernel)

private def box11986_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram28_right.bind (run row11986Orientation.signs 32 0xb0747453b07240717041431074bab29640a554a3a7539271407121a0b970b470a310431074bab0a840a5a87591a4a15454a3a7537453907292719071b480b870a1207410a3104310b0a840a591a454a3748384539172435151a021a0a780a250a120a310))).map Grid.toRows)
private def box11986_3_gram30_run0 : Option (Grid 12) := box11986_3_gram30_run0Rows.map Grid.ofRows
private theorem box11986_3_gram30_run0_eq : (box11986_3_gram28_right.bind (run row11986Orientation.signs 32 0xb0747453b07240717041431074bab29640a554a3a7539271407121a0b970b470a310431074bab0a840a5a87591a4a15454a3a7537453907292719071b480b870a1207410a3104310b0a840a591a454a3748384539172435151a021a0a780a250a120a310)) = box11986_3_gram30_run0 := by decide +kernel

private def box11986_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram30_run0.bind (run row11986Orientation.signs 18 0xb0747453b07240717041431074bab29640a554a3a7539271407121a0b970b470a3104310))).map Grid.toRows)
private def box11986_3_gram30_run32 : Option (Grid 12) := box11986_3_gram30_run32Rows.map Grid.ofRows
private theorem box11986_3_gram30_run32_eq : (box11986_3_gram30_run0.bind (run row11986Orientation.signs 18 0xb0747453b07240717041431074bab29640a554a3a7539271407121a0b970b470a3104310)) = box11986_3_gram30_run32 := by decide +kernel

private theorem box11986_3_gram30_run : box11986_3_gram28_right.bind (run row11986Orientation.signs 50 0xb0747453b07240717041431074bab29640a554a3a7539271407121a0b970b470a310431074bab0a840a5a87591a4a15454a3a7537453907292719071b480b870a1207410a3104310b0a840a591a454a3748384539172435151a021a0a780a250a120a310) = box11986_3_gram30_run32 :=
  run_from_eq row11986Orientation.signs 32 18 0xb0747453b07240717041431074bab29640a554a3a7539271407121a0b970b470a310431074bab0a840a5a87591a4a15454a3a7537453907292719071b480b870a1207410a3104310b0a840a591a454a3748384539172435151a021a0a780a250a120a310 box11986_3_gram30_run0_eq (box11986_3_gram30_run32_eq)

def box11986_3_gram30 : Tree 12 := .close 50 0xb0747453b07240717041431074bab29640a554a3a7539271407121a0b970b470a310431074bab0a840a5a87591a4a15454a3a7537453907292719071b480b870a1207410a3104310b0a840a591a454a3748384539172435151a021a0a780a250a120a310
private theorem box11986_3_gram30_checked : box11986_3_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box11986_3_gram30_run (by decide +kernel)

def box11986_3_gram28 : Tree 12 := .split 39 0x40a554a34031431040a554a34031431040a554a3431040314310403143104031431040a5907154a040a591729271403154a0431040a55183403154a081702170431040a57053403154a0a2504310 0 10 (148933793310286) box11986_3_gram29 box11986_3_gram30
private theorem box11986_3_gram28_checked : box11986_3_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box11986_3_gram28_run box11986_3_gram28_left_eq box11986_3_gram28_right_eq box11986_3_gram29_checked box11986_3_gram30_checked

def box11986_3_gram26 : Tree 12 := .split 8 0x4031431090414031431040a554a0a310 0 5 (124726240406005) box11986_3_gram27 box11986_3_gram28
private theorem box11986_3_gram26_checked : box11986_3_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box11986_3_gram26_run box11986_3_gram26_left_eq box11986_3_gram26_right_eq box11986_3_gram27_checked box11986_3_gram28_checked

private def box11986_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram25_right.bind (run row11986Orientation.signs 32 0x704174b0b470b0a840a550a4b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba40a554a3548384534031b480431040a5548384534031431084ba40a54031b480431084ba54ba84534031b48043108453403143104031a3104310b0a840a5a150))).map Grid.toRows)
private def box11986_3_gram31_run0 : Option (Grid 12) := box11986_3_gram31_run0Rows.map Grid.ofRows
private theorem box11986_3_gram31_run0_eq : (box11986_3_gram25_right.bind (run row11986Orientation.signs 32 0x704174b0b470b0a840a550a4b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba40a554a3548384534031b480431040a5548384534031431084ba40a54031b480431084ba54ba84534031b48043108453403143104031a3104310b0a840a5a150)) = box11986_3_gram31_run0 := by decide +kernel

private def box11986_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram31_run0.bind (run row11986Orientation.signs 27 0x704174b0b470b0a840a550a4b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba))).map Grid.toRows)
private def box11986_3_gram31_run32 : Option (Grid 12) := box11986_3_gram31_run32Rows.map Grid.ofRows
private theorem box11986_3_gram31_run32_eq : (box11986_3_gram31_run0.bind (run row11986Orientation.signs 27 0x704174b0b470b0a840a550a4b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba)) = box11986_3_gram31_run32 := by decide +kernel

private theorem box11986_3_gram31_run : box11986_3_gram25_right.bind (run row11986Orientation.signs 59 0x704174b0b470b0a840a550a4b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba40a554a3548384534031b480431040a5548384534031431084ba40a54031b480431084ba54ba84534031b48043108453403143104031a3104310b0a840a5a150) = box11986_3_gram31_run32 :=
  run_from_eq row11986Orientation.signs 32 27 0x704174b0b470b0a840a550a4b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba40a554a3548384534031b480431040a5548384534031431084ba40a54031b480431084ba54ba84534031b48043108453403143104031a3104310b0a840a5a150 box11986_3_gram31_run0_eq (box11986_3_gram31_run32_eq)

def box11986_3_gram31 : Tree 12 := .close 59 0x704174b0b470b0a840a550a4b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba40a554a3548384534031b480431040a5548384534031431084ba40a54031b480431084ba54ba84534031b48043108453403143104031a3104310b0a840a5a150
private theorem box11986_3_gram31_checked : box11986_3_gram31.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box11986_3_gram31_run (by decide +kernel)

def box11986_3_gram25 : Tree 12 := .split 0 0x0 0 10 (167711071128939) box11986_3_gram26 box11986_3_gram31
private theorem box11986_3_gram25_checked : box11986_3_gram25.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box11986_3_gram25_run box11986_3_gram25_left_eq box11986_3_gram25_right_eq box11986_3_gram26_checked box11986_3_gram31_checked

private def box11986_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_3_gram24_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_3_gram32_run0 : Option (Grid 12) := box11986_3_gram32_run0Rows.map Grid.ofRows
private theorem box11986_3_gram32_run0_eq : (box11986_3_gram24_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_3_gram32_run0 := by decide +kernel

private theorem box11986_3_gram32_run : box11986_3_gram24_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_3_gram32_run0 :=
  box11986_3_gram32_run0_eq

def box11986_3_gram32 : Tree 12 := .close 1 0x5130
private theorem box11986_3_gram32_checked : box11986_3_gram32.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box11986_3_gram32_run (by decide +kernel)

def box11986_3_gram24 : Tree 12 := .split 0 0x0 0 5 (144773067751734) box11986_3_gram25 box11986_3_gram32
private theorem box11986_3_gram24_checked : box11986_3_gram24.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box11986_3_gram24_run box11986_3_gram24_left_eq box11986_3_gram24_right_eq box11986_3_gram25_checked box11986_3_gram32_checked

def box11986_3_gram16 : Tree 12 := .split 2 0x21707053 0 10 (130156515491633) box11986_3_gram17 box11986_3_gram24
private theorem box11986_3_gram16_checked : box11986_3_gram16.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box11986_3_gram16_run box11986_3_gram16_left_eq box11986_3_gram16_right_eq box11986_3_gram17_checked box11986_3_gram24_checked

def box11986_3_gram8 : Tree 12 := .split 0 0x0 0 5 (104679413060277) box11986_3_gram9 box11986_3_gram16
private theorem box11986_3_gram8_checked : box11986_3_gram8.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_3_gram8_run box11986_3_gram8_left_eq box11986_3_gram8_right_eq box11986_3_gram9_checked box11986_3_gram16_checked

def box11986_3_gram0 : Tree 12 := .split 7 0x2130b5a8a3855173b07240313270 0 10 (55047404217022) box11986_3_gram1 box11986_3_gram8
private theorem box11986_3_gram0_checked : box11986_3_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_3_start = true :=
  Tree.checkToFrom_split_eq box11986_3_gram0_run box11986_3_gram0_left_eq box11986_3_gram0_right_eq box11986_3_gram1_checked box11986_3_gram8_checked

def box11986_3 : CoherenceTree 12 := .box box11986_3_gram0

theorem box11986_3_checked : box11986_3.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11986_3_gram0)
    box11986_3_start_eq box11986_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
