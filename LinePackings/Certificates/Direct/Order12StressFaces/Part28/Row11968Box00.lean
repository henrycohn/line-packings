module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11968_0_start : Option (Grid 12) := box11968_0_startRows.map Grid.ofRows
private theorem box11968_0_start_eq : (some (angleStart row11968Pattern row11968Cuts (203787883138514, 204157319045446))) = box11968_0_start := by decide +kernel

private def box11968_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_start.bind (run row11968Orientation.signs 3 0x6592b3729762))).map Grid.toRows)
private def box11968_0_gram0_run0 : Option (Grid 12) := box11968_0_gram0_run0Rows.map Grid.ofRows
private theorem box11968_0_gram0_run0_eq : (box11968_0_start.bind (run row11968Orientation.signs 3 0x6592b3729762)) = box11968_0_gram0_run0 := by decide +kernel

private theorem box11968_0_gram0_run : box11968_0_start.bind (run row11968Orientation.signs 3 0x6592b3729762) = box11968_0_gram0_run0 :=
  box11968_0_gram0_run0_eq

private def box11968_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram0_run0 0 0 5 11 (-108883598559678) false).map Grid.toRows)
private def box11968_0_gram0_left : Option (Grid 12) := box11968_0_gram0_leftRows.map Grid.ofRows
private theorem box11968_0_gram0_left_eq : splitChild? row11968Orientation.signs box11968_0_gram0_run0 0 0 5 11 (-108883598559678) false = box11968_0_gram0_left := by decide +kernel

private def box11968_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram0_run0 0 0 5 11 (-108883598559678) true).map Grid.toRows)
private def box11968_0_gram0_right : Option (Grid 12) := box11968_0_gram0_rightRows.map Grid.ofRows
private theorem box11968_0_gram0_right_eq : splitChild? row11968Orientation.signs box11968_0_gram0_run0 0 0 5 11 (-108883598559678) true = box11968_0_gram0_right := by decide +kernel

private def box11968_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram0_left.bind (run row11968Orientation.signs 1 0x65b8))).map Grid.toRows)
private def box11968_0_gram1_run0 : Option (Grid 12) := box11968_0_gram1_run0Rows.map Grid.ofRows
private theorem box11968_0_gram1_run0_eq : (box11968_0_gram0_left.bind (run row11968Orientation.signs 1 0x65b8)) = box11968_0_gram1_run0 := by decide +kernel

private theorem box11968_0_gram1_run : box11968_0_gram0_left.bind (run row11968Orientation.signs 1 0x65b8) = box11968_0_gram1_run0 :=
  box11968_0_gram1_run0_eq

private def box11968_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram1_run0 0 0 5 6 (92995690281303) false).map Grid.toRows)
private def box11968_0_gram1_left : Option (Grid 12) := box11968_0_gram1_leftRows.map Grid.ofRows
private theorem box11968_0_gram1_left_eq : splitChild? row11968Orientation.signs box11968_0_gram1_run0 0 0 5 6 (92995690281303) false = box11968_0_gram1_left := by decide +kernel

private def box11968_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram1_run0 0 0 5 6 (92995690281303) true).map Grid.toRows)
private def box11968_0_gram1_right : Option (Grid 12) := box11968_0_gram1_rightRows.map Grid.ofRows
private theorem box11968_0_gram1_right_eq : splitChild? row11968Orientation.signs box11968_0_gram1_run0 0 0 5 6 (92995690281303) true = box11968_0_gram1_right := by decide +kernel

private def box11968_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram1_left.bind (run row11968Orientation.signs 10 0xb596a19491729732213053863286936582655362))).map Grid.toRows)
private def box11968_0_gram2_run0 : Option (Grid 12) := box11968_0_gram2_run0Rows.map Grid.ofRows
private theorem box11968_0_gram2_run0_eq : (box11968_0_gram1_left.bind (run row11968Orientation.signs 10 0xb596a19491729732213053863286936582655362)) = box11968_0_gram2_run0 := by decide +kernel

private theorem box11968_0_gram2_run : box11968_0_gram1_left.bind (run row11968Orientation.signs 10 0xb596a19491729732213053863286936582655362) = box11968_0_gram2_run0 :=
  box11968_0_gram2_run0_eq

private def box11968_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram2_run0 0 0 5 11 (-146688145739477) false).map Grid.toRows)
private def box11968_0_gram2_left : Option (Grid 12) := box11968_0_gram2_leftRows.map Grid.ofRows
private theorem box11968_0_gram2_left_eq : splitChild? row11968Orientation.signs box11968_0_gram2_run0 0 0 5 11 (-146688145739477) false = box11968_0_gram2_left := by decide +kernel

private def box11968_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram2_run0 0 0 5 11 (-146688145739477) true).map Grid.toRows)
private def box11968_0_gram2_right : Option (Grid 12) := box11968_0_gram2_rightRows.map Grid.ofRows
private theorem box11968_0_gram2_right_eq : splitChild? row11968Orientation.signs box11968_0_gram2_run0 0 0 5 11 (-146688145739477) true = box11968_0_gram2_right := by decide +kernel

private def box11968_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram2_left.bind (run row11968Orientation.signs 11 0xa194a172a952a2712130a2b892863286a7b582b5b285))).map Grid.toRows)
private def box11968_0_gram3_run0 : Option (Grid 12) := box11968_0_gram3_run0Rows.map Grid.ofRows
private theorem box11968_0_gram3_run0_eq : (box11968_0_gram2_left.bind (run row11968Orientation.signs 11 0xa194a172a952a2712130a2b892863286a7b582b5b285)) = box11968_0_gram3_run0 := by decide +kernel

private theorem box11968_0_gram3_run : box11968_0_gram2_left.bind (run row11968Orientation.signs 11 0xa194a172a952a2712130a2b892863286a7b582b5b285) = box11968_0_gram3_run0 :=
  box11968_0_gram3_run0_eq

def box11968_0_gram3 : Tree 12 := .close 11 0xa194a172a952a2712130a2b892863286a7b582b5b285
private theorem box11968_0_gram3_checked : box11968_0_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box11968_0_gram3_run (by decide +kernel)

private def box11968_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram2_right.bind (run row11968Orientation.signs 2 0xa275a7b5))).map Grid.toRows)
private def box11968_0_gram4_run0 : Option (Grid 12) := box11968_0_gram4_run0Rows.map Grid.ofRows
private theorem box11968_0_gram4_run0_eq : (box11968_0_gram2_right.bind (run row11968Orientation.signs 2 0xa275a7b5)) = box11968_0_gram4_run0 := by decide +kernel

private theorem box11968_0_gram4_run : box11968_0_gram2_right.bind (run row11968Orientation.signs 2 0xa275a7b5) = box11968_0_gram4_run0 :=
  box11968_0_gram4_run0_eq

private def box11968_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram4_run0 0 0 5 6 (69728752362382) false).map Grid.toRows)
private def box11968_0_gram4_left : Option (Grid 12) := box11968_0_gram4_leftRows.map Grid.ofRows
private theorem box11968_0_gram4_left_eq : splitChild? row11968Orientation.signs box11968_0_gram4_run0 0 0 5 6 (69728752362382) false = box11968_0_gram4_left := by decide +kernel

private def box11968_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram4_run0 0 0 5 6 (69728752362382) true).map Grid.toRows)
private def box11968_0_gram4_right : Option (Grid 12) := box11968_0_gram4_rightRows.map Grid.ofRows
private theorem box11968_0_gram4_right_eq : splitChild? row11968Orientation.signs box11968_0_gram4_run0 0 0 5 6 (69728752362382) true = box11968_0_gram4_right := by decide +kernel

private def box11968_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram4_left.bind (run row11968Orientation.signs 2 0x81208265))).map Grid.toRows)
private def box11968_0_gram5_run0 : Option (Grid 12) := box11968_0_gram5_run0Rows.map Grid.ofRows
private theorem box11968_0_gram5_run0_eq : (box11968_0_gram4_left.bind (run row11968Orientation.signs 2 0x81208265)) = box11968_0_gram5_run0 := by decide +kernel

private theorem box11968_0_gram5_run : box11968_0_gram4_left.bind (run row11968Orientation.signs 2 0x81208265) = box11968_0_gram5_run0 :=
  box11968_0_gram5_run0_eq

def box11968_0_gram5 : Tree 12 := .close 2 0x81208265
private theorem box11968_0_gram5_checked : box11968_0_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box11968_0_gram5_run (by decide +kernel)

private def box11968_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram4_right.bind (run row11968Orientation.signs 22 0x923193212130321021a791a4a194a1729172213032102197a975978397328732213095869286328593658265))).map Grid.toRows)
private def box11968_0_gram6_run0 : Option (Grid 12) := box11968_0_gram6_run0Rows.map Grid.ofRows
private theorem box11968_0_gram6_run0_eq : (box11968_0_gram4_right.bind (run row11968Orientation.signs 22 0x923193212130321021a791a4a194a1729172213032102197a975978397328732213095869286328593658265)) = box11968_0_gram6_run0 := by decide +kernel

private theorem box11968_0_gram6_run : box11968_0_gram4_right.bind (run row11968Orientation.signs 22 0x923193212130321021a791a4a194a1729172213032102197a975978397328732213095869286328593658265) = box11968_0_gram6_run0 :=
  box11968_0_gram6_run0_eq

def box11968_0_gram6 : Tree 12 := .close 22 0x923193212130321021a791a4a194a1729172213032102197a975978397328732213095869286328593658265
private theorem box11968_0_gram6_checked : box11968_0_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box11968_0_gram6_run (by decide +kernel)

def box11968_0_gram4 : Tree 12 := .split 2 0xa275a7b5 5 6 (69728752362382) box11968_0_gram5 box11968_0_gram6
private theorem box11968_0_gram4_checked : box11968_0_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11968_0_gram4_run box11968_0_gram4_left_eq box11968_0_gram4_right_eq box11968_0_gram5_checked box11968_0_gram6_checked

def box11968_0_gram2 : Tree 12 := .split 10 0xb596a19491729732213053863286936582655362 5 11 (-146688145739477) box11968_0_gram3 box11968_0_gram4
private theorem box11968_0_gram2_checked : box11968_0_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11968_0_gram2_run box11968_0_gram2_left_eq box11968_0_gram2_right_eq box11968_0_gram3_checked box11968_0_gram4_checked

private def box11968_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram1_right.bind (run row11968Orientation.signs 2 0x53b7b596))).map Grid.toRows)
private def box11968_0_gram7_run0 : Option (Grid 12) := box11968_0_gram7_run0Rows.map Grid.ofRows
private theorem box11968_0_gram7_run0_eq : (box11968_0_gram1_right.bind (run row11968Orientation.signs 2 0x53b7b596)) = box11968_0_gram7_run0 := by decide +kernel

private theorem box11968_0_gram7_run : box11968_0_gram1_right.bind (run row11968Orientation.signs 2 0x53b7b596) = box11968_0_gram7_run0 :=
  box11968_0_gram7_run0_eq

private def box11968_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram7_run0 0 0 5 6 (117273293445000) false).map Grid.toRows)
private def box11968_0_gram7_left : Option (Grid 12) := box11968_0_gram7_leftRows.map Grid.ofRows
private theorem box11968_0_gram7_left_eq : splitChild? row11968Orientation.signs box11968_0_gram7_run0 0 0 5 6 (117273293445000) false = box11968_0_gram7_left := by decide +kernel

private def box11968_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram7_run0 0 0 5 6 (117273293445000) true).map Grid.toRows)
private def box11968_0_gram7_right : Option (Grid 12) := box11968_0_gram7_rightRows.map Grid.ofRows
private theorem box11968_0_gram7_right_eq : splitChild? row11968Orientation.signs box11968_0_gram7_run0 0 0 5 6 (117273293445000) true = box11968_0_gram7_right := by decide +kernel

private def box11968_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram7_left.bind (run row11968Orientation.signs 24 0x9231932121303210219791a497b2a952a271a7b5b295b965a1949172a95297322130a2b83298958692869365b2658265))).map Grid.toRows)
private def box11968_0_gram8_run0 : Option (Grid 12) := box11968_0_gram8_run0Rows.map Grid.ofRows
private theorem box11968_0_gram8_run0_eq : (box11968_0_gram7_left.bind (run row11968Orientation.signs 24 0x9231932121303210219791a497b2a952a271a7b5b295b965a1949172a95297322130a2b83298958692869365b2658265)) = box11968_0_gram8_run0 := by decide +kernel

private theorem box11968_0_gram8_run : box11968_0_gram7_left.bind (run row11968Orientation.signs 24 0x9231932121303210219791a497b2a952a271a7b5b295b965a1949172a95297322130a2b83298958692869365b2658265) = box11968_0_gram8_run0 :=
  box11968_0_gram8_run0_eq

def box11968_0_gram8 : Tree 12 := .close 24 0x9231932121303210219791a497b2a952a271a7b5b295b965a1949172a95297322130a2b83298958692869365b2658265
private theorem box11968_0_gram8_checked : box11968_0_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box11968_0_gram8_run (by decide +kernel)

private def box11968_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram7_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_0_gram9_run0 : Option (Grid 12) := box11968_0_gram9_run0Rows.map Grid.ofRows
private theorem box11968_0_gram9_run0_eq : (box11968_0_gram7_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_0_gram9_run0 := by decide +kernel

private theorem box11968_0_gram9_run : box11968_0_gram7_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_0_gram9_run0 :=
  box11968_0_gram9_run0_eq

def box11968_0_gram9 : Tree 12 := .close 1 0xb065
private theorem box11968_0_gram9_checked : box11968_0_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box11968_0_gram9_run (by decide +kernel)

def box11968_0_gram7 : Tree 12 := .split 2 0x53b7b596 5 6 (117273293445000) box11968_0_gram8 box11968_0_gram9
private theorem box11968_0_gram7_checked : box11968_0_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11968_0_gram7_run box11968_0_gram7_left_eq box11968_0_gram7_right_eq box11968_0_gram8_checked box11968_0_gram9_checked

def box11968_0_gram1 : Tree 12 := .split 1 0x65b8 5 6 (92995690281303) box11968_0_gram2 box11968_0_gram7
private theorem box11968_0_gram1_checked : box11968_0_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11968_0_gram1_run box11968_0_gram1_left_eq box11968_0_gram1_right_eq box11968_0_gram2_checked box11968_0_gram7_checked

private theorem box11968_0_gram10_run : box11968_0_gram0_right.bind (run row11968Orientation.signs 0 0x0) = box11968_0_gram0_right :=
  run_from_zero row11968Orientation.signs 0 box11968_0_gram0_right

private def box11968_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram0_right 0 0 5 6 (124298901499677) false).map Grid.toRows)
private def box11968_0_gram10_left : Option (Grid 12) := box11968_0_gram10_leftRows.map Grid.ofRows
private theorem box11968_0_gram10_left_eq : splitChild? row11968Orientation.signs box11968_0_gram0_right 0 0 5 6 (124298901499677) false = box11968_0_gram10_left := by decide +kernel

private def box11968_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram0_right 0 0 5 6 (124298901499677) true).map Grid.toRows)
private def box11968_0_gram10_right : Option (Grid 12) := box11968_0_gram10_rightRows.map Grid.ofRows
private theorem box11968_0_gram10_right_eq : splitChild? row11968Orientation.signs box11968_0_gram0_right 0 0 5 6 (124298901499677) true = box11968_0_gram10_right := by decide +kernel

private def box11968_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram10_left.bind (run row11968Orientation.signs 3 0x538682655362))).map Grid.toRows)
private def box11968_0_gram11_run0 : Option (Grid 12) := box11968_0_gram11_run0Rows.map Grid.ofRows
private theorem box11968_0_gram11_run0_eq : (box11968_0_gram10_left.bind (run row11968Orientation.signs 3 0x538682655362)) = box11968_0_gram11_run0 := by decide +kernel

private theorem box11968_0_gram11_run : box11968_0_gram10_left.bind (run row11968Orientation.signs 3 0x538682655362) = box11968_0_gram11_run0 :=
  box11968_0_gram11_run0_eq

private def box11968_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram11_run0 0 0 5 11 (-61246738316794) false).map Grid.toRows)
private def box11968_0_gram11_left : Option (Grid 12) := box11968_0_gram11_leftRows.map Grid.ofRows
private theorem box11968_0_gram11_left_eq : splitChild? row11968Orientation.signs box11968_0_gram11_run0 0 0 5 11 (-61246738316794) false = box11968_0_gram11_left := by decide +kernel

private def box11968_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram11_run0 0 0 5 11 (-61246738316794) true).map Grid.toRows)
private def box11968_0_gram11_right : Option (Grid 12) := box11968_0_gram11_rightRows.map Grid.ofRows
private theorem box11968_0_gram11_right_eq : splitChild? row11968Orientation.signs box11968_0_gram11_run0 0 0 5 11 (-61246738316794) true = box11968_0_gram11_right := by decide +kernel

private theorem box11968_0_gram12_run : box11968_0_gram11_left.bind (run row11968Orientation.signs 0 0x0) = box11968_0_gram11_left :=
  run_from_zero row11968Orientation.signs 0 box11968_0_gram11_left

private def box11968_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram11_left 0 0 5 6 (84369692726793) false).map Grid.toRows)
private def box11968_0_gram12_left : Option (Grid 12) := box11968_0_gram12_leftRows.map Grid.ofRows
private theorem box11968_0_gram12_left_eq : splitChild? row11968Orientation.signs box11968_0_gram11_left 0 0 5 6 (84369692726793) false = box11968_0_gram12_left := by decide +kernel

private def box11968_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram11_left 0 0 5 6 (84369692726793) true).map Grid.toRows)
private def box11968_0_gram12_right : Option (Grid 12) := box11968_0_gram12_rightRows.map Grid.ofRows
private theorem box11968_0_gram12_right_eq : splitChild? row11968Orientation.signs box11968_0_gram11_left 0 0 5 6 (84369692726793) true = box11968_0_gram12_right := by decide +kernel

private def box11968_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram12_left.bind (run row11968Orientation.signs 31 0x6321213061203210639860986197219776957295917261729732763290319721932121303210219795869783917297328732213092863286936582655362))).map Grid.toRows)
private def box11968_0_gram13_run0 : Option (Grid 12) := box11968_0_gram13_run0Rows.map Grid.ofRows
private theorem box11968_0_gram13_run0_eq : (box11968_0_gram12_left.bind (run row11968Orientation.signs 31 0x6321213061203210639860986197219776957295917261729732763290319721932121303210219795869783917297328732213092863286936582655362)) = box11968_0_gram13_run0 := by decide +kernel

private theorem box11968_0_gram13_run : box11968_0_gram12_left.bind (run row11968Orientation.signs 31 0x6321213061203210639860986197219776957295917261729732763290319721932121303210219795869783917297328732213092863286936582655362) = box11968_0_gram13_run0 :=
  box11968_0_gram13_run0_eq

def box11968_0_gram13 : Tree 12 := .close 31 0x6321213061203210639860986197219776957295917261729732763290319721932121303210219795869783917297328732213092863286936582655362
private theorem box11968_0_gram13_checked : box11968_0_gram13.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box11968_0_gram13_run (by decide +kernel)

private def box11968_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram12_right.bind (run row11968Orientation.signs 4 0x9586928693658265))).map Grid.toRows)
private def box11968_0_gram14_run0 : Option (Grid 12) := box11968_0_gram14_run0Rows.map Grid.ofRows
private theorem box11968_0_gram14_run0_eq : (box11968_0_gram12_right.bind (run row11968Orientation.signs 4 0x9586928693658265)) = box11968_0_gram14_run0 := by decide +kernel

private theorem box11968_0_gram14_run : box11968_0_gram12_right.bind (run row11968Orientation.signs 4 0x9586928693658265) = box11968_0_gram14_run0 :=
  box11968_0_gram14_run0_eq

private def box11968_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram14_run0 0 0 5 11 (-85065168438236) false).map Grid.toRows)
private def box11968_0_gram14_left : Option (Grid 12) := box11968_0_gram14_leftRows.map Grid.ofRows
private theorem box11968_0_gram14_left_eq : splitChild? row11968Orientation.signs box11968_0_gram14_run0 0 0 5 11 (-85065168438236) false = box11968_0_gram14_left := by decide +kernel

private def box11968_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram14_run0 0 0 5 11 (-85065168438236) true).map Grid.toRows)
private def box11968_0_gram14_right : Option (Grid 12) := box11968_0_gram14_rightRows.map Grid.ofRows
private theorem box11968_0_gram14_right_eq : splitChild? row11968Orientation.signs box11968_0_gram14_run0 0 0 5 11 (-85065168438236) true = box11968_0_gram14_right := by decide +kernel

private def box11968_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram14_left.bind (run row11968Orientation.signs 32 0x91a4a16391726172a95276a163a1a671a371a271619861a7a37672a591a4a194a952a652a2716130a194917260322130327676857285a975978387b5a37587baa7b5a2b5))).map Grid.toRows)
private def box11968_0_gram15_run0 : Option (Grid 12) := box11968_0_gram15_run0Rows.map Grid.ofRows
private theorem box11968_0_gram15_run0_eq : (box11968_0_gram14_left.bind (run row11968Orientation.signs 32 0x91a4a16391726172a95276a163a1a671a371a271619861a7a37672a591a4a194a952a652a2716130a194917260322130327676857285a975978387b5a37587baa7b5a2b5)) = box11968_0_gram15_run0 := by decide +kernel

private def box11968_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram15_run0.bind (run row11968Orientation.signs 2 0x91a4a163))).map Grid.toRows)
private def box11968_0_gram15_run32 : Option (Grid 12) := box11968_0_gram15_run32Rows.map Grid.ofRows
private theorem box11968_0_gram15_run32_eq : (box11968_0_gram15_run0.bind (run row11968Orientation.signs 2 0x91a4a163)) = box11968_0_gram15_run32 := by decide +kernel

private theorem box11968_0_gram15_run : box11968_0_gram14_left.bind (run row11968Orientation.signs 34 0x91a4a16391726172a95276a163a1a671a371a271619861a7a37672a591a4a194a952a652a2716130a194917260322130327676857285a975978387b5a37587baa7b5a2b5) = box11968_0_gram15_run32 :=
  run_from_eq row11968Orientation.signs 32 2 0x91a4a16391726172a95276a163a1a671a371a271619861a7a37672a591a4a194a952a652a2716130a194917260322130327676857285a975978387b5a37587baa7b5a2b5 box11968_0_gram15_run0_eq (box11968_0_gram15_run32_eq)

def box11968_0_gram15 : Tree 12 := .close 34 0x91a4a16391726172a95276a163a1a671a371a271619861a7a37672a591a4a194a952a652a2716130a194917260322130327676857285a975978387b5a37587baa7b5a2b5
private theorem box11968_0_gram15_checked : box11968_0_gram15.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box11968_0_gram15_run (by decide +kernel)

private def box11968_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram14_right.bind (run row11968Orientation.signs 12 0xa194a97591722130327697857685728587b5978387baa7b5))).map Grid.toRows)
private def box11968_0_gram16_run0 : Option (Grid 12) := box11968_0_gram16_run0Rows.map Grid.ofRows
private theorem box11968_0_gram16_run0_eq : (box11968_0_gram14_right.bind (run row11968Orientation.signs 12 0xa194a97591722130327697857685728587b5978387baa7b5)) = box11968_0_gram16_run0 := by decide +kernel

private theorem box11968_0_gram16_run : box11968_0_gram14_right.bind (run row11968Orientation.signs 12 0xa194a97591722130327697857685728587b5978387baa7b5) = box11968_0_gram16_run0 :=
  box11968_0_gram16_run0_eq

private def box11968_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram16_run0 0 0 5 6 (104334297113235) false).map Grid.toRows)
private def box11968_0_gram16_left : Option (Grid 12) := box11968_0_gram16_leftRows.map Grid.ofRows
private theorem box11968_0_gram16_left_eq : splitChild? row11968Orientation.signs box11968_0_gram16_run0 0 0 5 6 (104334297113235) false = box11968_0_gram16_left := by decide +kernel

private def box11968_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram16_run0 0 0 5 6 (104334297113235) true).map Grid.toRows)
private def box11968_0_gram16_right : Option (Grid 12) := box11968_0_gram16_rightRows.map Grid.ofRows
private theorem box11968_0_gram16_right_eq : splitChild? row11968Orientation.signs box11968_0_gram16_run0 0 0 5 6 (104334297113235) true = box11968_0_gram16_right := by decide +kernel

private def box11968_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram16_left.bind (run row11968Orientation.signs 10 0x3120219797b5b9659783958687b5b86593655362))).map Grid.toRows)
private def box11968_0_gram17_run0 : Option (Grid 12) := box11968_0_gram17_run0Rows.map Grid.ofRows
private theorem box11968_0_gram17_run0_eq : (box11968_0_gram16_left.bind (run row11968Orientation.signs 10 0x3120219797b5b9659783958687b5b86593655362)) = box11968_0_gram17_run0 := by decide +kernel

private theorem box11968_0_gram17_run : box11968_0_gram16_left.bind (run row11968Orientation.signs 10 0x3120219797b5b9659783958687b5b86593655362) = box11968_0_gram17_run0 :=
  box11968_0_gram17_run0_eq

def box11968_0_gram17 : Tree 12 := .close 10 0x3120219797b5b9659783958687b5b86593655362
private theorem box11968_0_gram17_checked : box11968_0_gram17.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box11968_0_gram17_run (by decide +kernel)

private def box11968_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram16_right.bind (run row11968Orientation.signs 16 0x91a4a1729172a952a2712130321021979286a2b5b285a2857285976587658265))).map Grid.toRows)
private def box11968_0_gram18_run0 : Option (Grid 12) := box11968_0_gram18_run0Rows.map Grid.ofRows
private theorem box11968_0_gram18_run0_eq : (box11968_0_gram16_right.bind (run row11968Orientation.signs 16 0x91a4a1729172a952a2712130321021979286a2b5b285a2857285976587658265)) = box11968_0_gram18_run0 := by decide +kernel

private theorem box11968_0_gram18_run : box11968_0_gram16_right.bind (run row11968Orientation.signs 16 0x91a4a1729172a952a2712130321021979286a2b5b285a2857285976587658265) = box11968_0_gram18_run0 :=
  box11968_0_gram18_run0_eq

def box11968_0_gram18 : Tree 12 := .close 16 0x91a4a1729172a952a2712130321021979286a2b5b285a2857285976587658265
private theorem box11968_0_gram18_checked : box11968_0_gram18.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box11968_0_gram18_run (by decide +kernel)

def box11968_0_gram16 : Tree 12 := .split 12 0xa194a97591722130327697857685728587b5978387baa7b5 5 6 (104334297113235) box11968_0_gram17 box11968_0_gram18
private theorem box11968_0_gram16_checked : box11968_0_gram16.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box11968_0_gram16_run box11968_0_gram16_left_eq box11968_0_gram16_right_eq box11968_0_gram17_checked box11968_0_gram18_checked

def box11968_0_gram14 : Tree 12 := .split 4 0x9586928693658265 5 11 (-85065168438236) box11968_0_gram15 box11968_0_gram16
private theorem box11968_0_gram14_checked : box11968_0_gram14.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box11968_0_gram14_run box11968_0_gram14_left_eq box11968_0_gram14_right_eq box11968_0_gram15_checked box11968_0_gram16_checked

def box11968_0_gram12 : Tree 12 := .split 0 0x0 5 6 (84369692726793) box11968_0_gram13 box11968_0_gram14
private theorem box11968_0_gram12_checked : box11968_0_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box11968_0_gram12_run box11968_0_gram12_left_eq box11968_0_gram12_right_eq box11968_0_gram13_checked box11968_0_gram14_checked

private def box11968_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram11_right.bind (run row11968Orientation.signs 29 0x91a4a972a17291729721213032102197a2b57285978391722130327687b57285936597837683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285))).map Grid.toRows)
private def box11968_0_gram19_run0 : Option (Grid 12) := box11968_0_gram19_run0Rows.map Grid.ofRows
private theorem box11968_0_gram19_run0_eq : (box11968_0_gram11_right.bind (run row11968Orientation.signs 29 0x91a4a972a17291729721213032102197a2b57285978391722130327687b57285936597837683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285)) = box11968_0_gram19_run0 := by decide +kernel

private theorem box11968_0_gram19_run : box11968_0_gram11_right.bind (run row11968Orientation.signs 29 0x91a4a972a17291729721213032102197a2b57285978391722130327687b57285936597837683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285) = box11968_0_gram19_run0 :=
  box11968_0_gram19_run0_eq

def box11968_0_gram19 : Tree 12 := .close 29 0x91a4a972a17291729721213032102197a2b57285978391722130327687b57285936597837683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285
private theorem box11968_0_gram19_checked : box11968_0_gram19.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box11968_0_gram19_run (by decide +kernel)

def box11968_0_gram11 : Tree 12 := .split 3 0x538682655362 5 11 (-61246738316794) box11968_0_gram12 box11968_0_gram19
private theorem box11968_0_gram11_checked : box11968_0_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box11968_0_gram11_run box11968_0_gram11_left_eq box11968_0_gram11_right_eq box11968_0_gram12_checked box11968_0_gram19_checked

private def box11968_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram10_right.bind (run row11968Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box11968_0_gram20_run0 : Option (Grid 12) := box11968_0_gram20_run0Rows.map Grid.ofRows
private theorem box11968_0_gram20_run0_eq : (box11968_0_gram10_right.bind (run row11968Orientation.signs 2 0x61306032)) = box11968_0_gram20_run0 := by decide +kernel

private theorem box11968_0_gram20_run : box11968_0_gram10_right.bind (run row11968Orientation.signs 2 0x61306032) = box11968_0_gram20_run0 :=
  box11968_0_gram20_run0_eq

private def box11968_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram20_run0 0 0 5 11 (-61246738316794) false).map Grid.toRows)
private def box11968_0_gram20_left : Option (Grid 12) := box11968_0_gram20_leftRows.map Grid.ofRows
private theorem box11968_0_gram20_left_eq : splitChild? row11968Orientation.signs box11968_0_gram20_run0 0 0 5 11 (-61246738316794) false = box11968_0_gram20_left := by decide +kernel

private def box11968_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram20_run0 0 0 5 11 (-61246738316794) true).map Grid.toRows)
private def box11968_0_gram20_right : Option (Grid 12) := box11968_0_gram20_rightRows.map Grid.ofRows
private theorem box11968_0_gram20_right_eq : splitChild? row11968Orientation.signs box11968_0_gram20_run0 0 0 5 11 (-61246738316794) true = box11968_0_gram20_right := by decide +kernel

private theorem box11968_0_gram21_run : box11968_0_gram20_left.bind (run row11968Orientation.signs 0 0x0) = box11968_0_gram20_left :=
  run_from_zero row11968Orientation.signs 0 box11968_0_gram20_left

private def box11968_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram20_left 0 0 5 6 (152518418152092) false).map Grid.toRows)
private def box11968_0_gram21_left : Option (Grid 12) := box11968_0_gram21_leftRows.map Grid.ofRows
private theorem box11968_0_gram21_left_eq : splitChild? row11968Orientation.signs box11968_0_gram20_left 0 0 5 6 (152518418152092) false = box11968_0_gram21_left := by decide +kernel

private def box11968_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram20_left 0 0 5 6 (152518418152092) true).map Grid.toRows)
private def box11968_0_gram21_right : Option (Grid 12) := box11968_0_gram21_rightRows.map Grid.ofRows
private theorem box11968_0_gram21_right_eq : splitChild? row11968Orientation.signs box11968_0_gram20_left 0 0 5 6 (152518418152092) true = box11968_0_gram21_right := by decide +kernel

private def box11968_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram21_left.bind (run row11968Orientation.signs 5 0x9586b2869286a2858265))).map Grid.toRows)
private def box11968_0_gram22_run0 : Option (Grid 12) := box11968_0_gram22_run0Rows.map Grid.ofRows
private theorem box11968_0_gram22_run0_eq : (box11968_0_gram21_left.bind (run row11968Orientation.signs 5 0x9586b2869286a2858265)) = box11968_0_gram22_run0 := by decide +kernel

private theorem box11968_0_gram22_run : box11968_0_gram21_left.bind (run row11968Orientation.signs 5 0x9586b2869286a2858265) = box11968_0_gram22_run0 :=
  box11968_0_gram22_run0_eq

private def box11968_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram22_run0 0 0 5 11 (-85065168438236) false).map Grid.toRows)
private def box11968_0_gram22_left : Option (Grid 12) := box11968_0_gram22_leftRows.map Grid.ofRows
private theorem box11968_0_gram22_left_eq : splitChild? row11968Orientation.signs box11968_0_gram22_run0 0 0 5 11 (-85065168438236) false = box11968_0_gram22_left := by decide +kernel

private def box11968_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_0_gram22_run0 0 0 5 11 (-85065168438236) true).map Grid.toRows)
private def box11968_0_gram22_right : Option (Grid 12) := box11968_0_gram22_rightRows.map Grid.ofRows
private theorem box11968_0_gram22_right_eq : splitChild? row11968Orientation.signs box11968_0_gram22_run0 0 0 5 11 (-85065168438236) true = box11968_0_gram22_right := by decide +kernel

private def box11968_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram22_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_0_gram23_run0 : Option (Grid 12) := box11968_0_gram23_run0Rows.map Grid.ofRows
private theorem box11968_0_gram23_run0_eq : (box11968_0_gram22_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_0_gram23_run0 := by decide +kernel

private theorem box11968_0_gram23_run : box11968_0_gram22_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_0_gram23_run0 :=
  box11968_0_gram23_run0_eq

def box11968_0_gram23 : Tree 12 := .close 1 0xb065
private theorem box11968_0_gram23_checked : box11968_0_gram23.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box11968_0_gram23_run (by decide +kernel)

private def box11968_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram22_right.bind (run row11968Orientation.signs 25 0xa3212130321021a72197a3769785768591a4a194a952a652a27187b5a1949172a952213087baa3b797b63276a7b576b5a2b5))).map Grid.toRows)
private def box11968_0_gram24_run0 : Option (Grid 12) := box11968_0_gram24_run0Rows.map Grid.ofRows
private theorem box11968_0_gram24_run0_eq : (box11968_0_gram22_right.bind (run row11968Orientation.signs 25 0xa3212130321021a72197a3769785768591a4a194a952a652a27187b5a1949172a952213087baa3b797b63276a7b576b5a2b5)) = box11968_0_gram24_run0 := by decide +kernel

private theorem box11968_0_gram24_run : box11968_0_gram22_right.bind (run row11968Orientation.signs 25 0xa3212130321021a72197a3769785768591a4a194a952a652a27187b5a1949172a952213087baa3b797b63276a7b576b5a2b5) = box11968_0_gram24_run0 :=
  box11968_0_gram24_run0_eq

def box11968_0_gram24 : Tree 12 := .close 25 0xa3212130321021a72197a3769785768591a4a194a952a652a27187b5a1949172a952213087baa3b797b63276a7b576b5a2b5
private theorem box11968_0_gram24_checked : box11968_0_gram24.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box11968_0_gram24_run (by decide +kernel)

def box11968_0_gram22 : Tree 12 := .split 5 0x9586b2869286a2858265 5 11 (-85065168438236) box11968_0_gram23 box11968_0_gram24
private theorem box11968_0_gram22_checked : box11968_0_gram22.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box11968_0_gram22_run box11968_0_gram22_left_eq box11968_0_gram22_right_eq box11968_0_gram23_checked box11968_0_gram24_checked

private def box11968_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram21_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_0_gram25_run0 : Option (Grid 12) := box11968_0_gram25_run0Rows.map Grid.ofRows
private theorem box11968_0_gram25_run0_eq : (box11968_0_gram21_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_0_gram25_run0 := by decide +kernel

private theorem box11968_0_gram25_run : box11968_0_gram21_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_0_gram25_run0 :=
  box11968_0_gram25_run0_eq

def box11968_0_gram25 : Tree 12 := .close 1 0xb065
private theorem box11968_0_gram25_checked : box11968_0_gram25.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box11968_0_gram25_run (by decide +kernel)

def box11968_0_gram21 : Tree 12 := .split 0 0x0 5 6 (152518418152092) box11968_0_gram22 box11968_0_gram25
private theorem box11968_0_gram21_checked : box11968_0_gram21.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box11968_0_gram21_run box11968_0_gram21_left_eq box11968_0_gram21_right_eq box11968_0_gram22_checked box11968_0_gram25_checked

private def box11968_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_0_gram20_right.bind (run row11968Orientation.signs 26 0xa194a183816361a7a986a376a6b57685a875a19491726172213065b8a3b7b5a7a98697863276a7b587b5a6b5768587bab5a7a7b5))).map Grid.toRows)
private def box11968_0_gram26_run0 : Option (Grid 12) := box11968_0_gram26_run0Rows.map Grid.ofRows
private theorem box11968_0_gram26_run0_eq : (box11968_0_gram20_right.bind (run row11968Orientation.signs 26 0xa194a183816361a7a986a376a6b57685a875a19491726172213065b8a3b7b5a7a98697863276a7b587b5a6b5768587bab5a7a7b5)) = box11968_0_gram26_run0 := by decide +kernel

private theorem box11968_0_gram26_run : box11968_0_gram20_right.bind (run row11968Orientation.signs 26 0xa194a183816361a7a986a376a6b57685a875a19491726172213065b8a3b7b5a7a98697863276a7b587b5a6b5768587bab5a7a7b5) = box11968_0_gram26_run0 :=
  box11968_0_gram26_run0_eq

def box11968_0_gram26 : Tree 12 := .close 26 0xa194a183816361a7a986a376a6b57685a875a19491726172213065b8a3b7b5a7a98697863276a7b587b5a6b5768587bab5a7a7b5
private theorem box11968_0_gram26_checked : box11968_0_gram26.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box11968_0_gram26_run (by decide +kernel)

def box11968_0_gram20 : Tree 12 := .split 2 0x61306032 5 11 (-61246738316794) box11968_0_gram21 box11968_0_gram26
private theorem box11968_0_gram20_checked : box11968_0_gram20.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box11968_0_gram20_run box11968_0_gram20_left_eq box11968_0_gram20_right_eq box11968_0_gram21_checked box11968_0_gram26_checked

def box11968_0_gram10 : Tree 12 := .split 0 0x0 5 6 (124298901499677) box11968_0_gram11 box11968_0_gram20
private theorem box11968_0_gram10_checked : box11968_0_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_0_gram10_run box11968_0_gram10_left_eq box11968_0_gram10_right_eq box11968_0_gram11_checked box11968_0_gram20_checked

def box11968_0_gram0 : Tree 12 := .split 3 0x6592b3729762 5 11 (-108883598559678) box11968_0_gram1 box11968_0_gram10
private theorem box11968_0_gram0_checked : box11968_0_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_0_start = true :=
  Tree.checkToFrom_split_eq box11968_0_gram0_run box11968_0_gram0_left_eq box11968_0_gram0_right_eq box11968_0_gram1_checked box11968_0_gram10_checked

def box11968_0 : CoherenceTree 12 := .box box11968_0_gram0

theorem box11968_0_checked : box11968_0.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11968_0_gram0)
    box11968_0_start_eq box11968_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
