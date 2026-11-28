module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12272 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12272_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12272Pattern row12272Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box12272_15_start : Option (Grid 12) := box12272_15_startRows.map Grid.ofRows
private theorem box12272_15_start_eq : (some (angleStart row12272Pattern row12272Cuts (209329421742506, 209698857649439))) = box12272_15_start := by decide +kernel

private def box12272_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_start.bind (run row12272Orientation.signs 14 0x21303210904190312130321091a4a19491a4a194a2b591a4a0414031))).map Grid.toRows)
private def box12272_15_gram0_run0 : Option (Grid 12) := box12272_15_gram0_run0Rows.map Grid.ofRows
private theorem box12272_15_gram0_run0_eq : (box12272_15_start.bind (run row12272Orientation.signs 14 0x21303210904190312130321091a4a19491a4a194a2b591a4a0414031)) = box12272_15_gram0_run0 := by decide +kernel

private theorem box12272_15_gram0_run : box12272_15_start.bind (run row12272Orientation.signs 14 0x21303210904190312130321091a4a19491a4a194a2b591a4a0414031) = box12272_15_gram0_run0 :=
  box12272_15_gram0_run0_eq

private def box12272_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram0_run0 0 0 0 9 (-16598046808984) false).map Grid.toRows)
private def box12272_15_gram0_left : Option (Grid 12) := box12272_15_gram0_leftRows.map Grid.ofRows
private theorem box12272_15_gram0_left_eq : splitChild? row12272Orientation.signs box12272_15_gram0_run0 0 0 0 9 (-16598046808984) false = box12272_15_gram0_left := by decide +kernel

private def box12272_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram0_run0 0 0 0 9 (-16598046808984) true).map Grid.toRows)
private def box12272_15_gram0_right : Option (Grid 12) := box12272_15_gram0_rightRows.map Grid.ofRows
private theorem box12272_15_gram0_right_eq : splitChild? row12272Orientation.signs box12272_15_gram0_run0 0 0 0 9 (-16598046808984) true = box12272_15_gram0_right := by decide +kernel

private theorem box12272_15_gram1_run : box12272_15_gram0_left.bind (run row12272Orientation.signs 0 0x0) = box12272_15_gram0_left :=
  run_from_zero row12272Orientation.signs 0 box12272_15_gram0_left

private def box12272_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram0_left 0 0 0 9 (-101097661367851) false).map Grid.toRows)
private def box12272_15_gram1_left : Option (Grid 12) := box12272_15_gram1_leftRows.map Grid.ofRows
private theorem box12272_15_gram1_left_eq : splitChild? row12272Orientation.signs box12272_15_gram0_left 0 0 0 9 (-101097661367851) false = box12272_15_gram1_left := by decide +kernel

private def box12272_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram0_left 0 0 0 9 (-101097661367851) true).map Grid.toRows)
private def box12272_15_gram1_right : Option (Grid 12) := box12272_15_gram1_rightRows.map Grid.ofRows
private theorem box12272_15_gram1_right_eq : splitChild? row12272Orientation.signs box12272_15_gram0_left 0 0 0 9 (-101097661367851) true = box12272_15_gram1_right := by decide +kernel

private def box12272_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram1_left.bind (run row12272Orientation.signs 1 0xa098))).map Grid.toRows)
private def box12272_15_gram2_run0 : Option (Grid 12) := box12272_15_gram2_run0Rows.map Grid.ofRows
private theorem box12272_15_gram2_run0_eq : (box12272_15_gram1_left.bind (run row12272Orientation.signs 1 0xa098)) = box12272_15_gram2_run0 := by decide +kernel

private theorem box12272_15_gram2_run : box12272_15_gram1_left.bind (run row12272Orientation.signs 1 0xa098) = box12272_15_gram2_run0 :=
  box12272_15_gram2_run0_eq

private def box12272_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram2_run0 0 0 1 9 (93259581437970) false).map Grid.toRows)
private def box12272_15_gram2_left : Option (Grid 12) := box12272_15_gram2_leftRows.map Grid.ofRows
private theorem box12272_15_gram2_left_eq : splitChild? row12272Orientation.signs box12272_15_gram2_run0 0 0 1 9 (93259581437970) false = box12272_15_gram2_left := by decide +kernel

private def box12272_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram2_run0 0 0 1 9 (93259581437970) true).map Grid.toRows)
private def box12272_15_gram2_right : Option (Grid 12) := box12272_15_gram2_rightRows.map Grid.ofRows
private theorem box12272_15_gram2_right_eq : splitChild? row12272Orientation.signs box12272_15_gram2_run0 0 0 1 9 (93259581437970) true = box12272_15_gram2_right := by decide +kernel

private def box12272_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram2_left.bind (run row12272Orientation.signs 2 0x61949310))).map Grid.toRows)
private def box12272_15_gram3_run0 : Option (Grid 12) := box12272_15_gram3_run0Rows.map Grid.ofRows
private theorem box12272_15_gram3_run0_eq : (box12272_15_gram2_left.bind (run row12272Orientation.signs 2 0x61949310)) = box12272_15_gram3_run0 := by decide +kernel

private theorem box12272_15_gram3_run : box12272_15_gram2_left.bind (run row12272Orientation.signs 2 0x61949310) = box12272_15_gram3_run0 :=
  box12272_15_gram3_run0_eq

private def box12272_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram3_run0 0 0 1 2 (93259581437970) false).map Grid.toRows)
private def box12272_15_gram3_left : Option (Grid 12) := box12272_15_gram3_leftRows.map Grid.ofRows
private theorem box12272_15_gram3_left_eq : splitChild? row12272Orientation.signs box12272_15_gram3_run0 0 0 1 2 (93259581437970) false = box12272_15_gram3_left := by decide +kernel

private def box12272_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram3_run0 0 0 1 2 (93259581437970) true).map Grid.toRows)
private def box12272_15_gram3_right : Option (Grid 12) := box12272_15_gram3_rightRows.map Grid.ofRows
private theorem box12272_15_gram3_right_eq : splitChild? row12272Orientation.signs box12272_15_gram3_run0 0 0 1 2 (93259581437970) true = box12272_15_gram3_right := by decide +kernel

private def box12272_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram3_left.bind (run row12272Orientation.signs 2 0x61203210))).map Grid.toRows)
private def box12272_15_gram4_run0 : Option (Grid 12) := box12272_15_gram4_run0Rows.map Grid.ofRows
private theorem box12272_15_gram4_run0_eq : (box12272_15_gram3_left.bind (run row12272Orientation.signs 2 0x61203210)) = box12272_15_gram4_run0 := by decide +kernel

private theorem box12272_15_gram4_run : box12272_15_gram3_left.bind (run row12272Orientation.signs 2 0x61203210) = box12272_15_gram4_run0 :=
  box12272_15_gram4_run0_eq

private def box12272_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram4_run0 0 0 0 9 (-133163775939702) false).map Grid.toRows)
private def box12272_15_gram4_left : Option (Grid 12) := box12272_15_gram4_leftRows.map Grid.ofRows
private theorem box12272_15_gram4_left_eq : splitChild? row12272Orientation.signs box12272_15_gram4_run0 0 0 0 9 (-133163775939702) false = box12272_15_gram4_left := by decide +kernel

private def box12272_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram4_run0 0 0 0 9 (-133163775939702) true).map Grid.toRows)
private def box12272_15_gram4_right : Option (Grid 12) := box12272_15_gram4_rightRows.map Grid.ofRows
private theorem box12272_15_gram4_right_eq : splitChild? row12272Orientation.signs box12272_15_gram4_run0 0 0 0 9 (-133163775939702) true = box12272_15_gram4_right := by decide +kernel

private def box12272_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram4_left.bind (run row12272Orientation.signs 2 0x30414390))).map Grid.toRows)
private def box12272_15_gram5_run0 : Option (Grid 12) := box12272_15_gram5_run0Rows.map Grid.ofRows
private theorem box12272_15_gram5_run0_eq : (box12272_15_gram4_left.bind (run row12272Orientation.signs 2 0x30414390)) = box12272_15_gram5_run0 := by decide +kernel

private theorem box12272_15_gram5_run : box12272_15_gram4_left.bind (run row12272Orientation.signs 2 0x30414390) = box12272_15_gram5_run0 :=
  box12272_15_gram5_run0_eq

def box12272_15_gram5 : Tree 12 := .close 2 0x30414390
private theorem box12272_15_gram5_checked : box12272_15_gram5.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box12272_15_gram5_run (by decide +kernel)

private def box12272_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram4_right.bind (run row12272Orientation.signs 2 0x431040a9))).map Grid.toRows)
private def box12272_15_gram6_run0 : Option (Grid 12) := box12272_15_gram6_run0Rows.map Grid.ofRows
private theorem box12272_15_gram6_run0_eq : (box12272_15_gram4_right.bind (run row12272Orientation.signs 2 0x431040a9)) = box12272_15_gram6_run0 := by decide +kernel

private theorem box12272_15_gram6_run : box12272_15_gram4_right.bind (run row12272Orientation.signs 2 0x431040a9) = box12272_15_gram6_run0 :=
  box12272_15_gram6_run0_eq

private def box12272_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram6_run0 0 0 1 9 (61567976695786) false).map Grid.toRows)
private def box12272_15_gram6_left : Option (Grid 12) := box12272_15_gram6_leftRows.map Grid.ofRows
private theorem box12272_15_gram6_left_eq : splitChild? row12272Orientation.signs box12272_15_gram6_run0 0 0 1 9 (61567976695786) false = box12272_15_gram6_left := by decide +kernel

private def box12272_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram6_run0 0 0 1 9 (61567976695786) true).map Grid.toRows)
private def box12272_15_gram6_right : Option (Grid 12) := box12272_15_gram6_rightRows.map Grid.ofRows
private theorem box12272_15_gram6_right_eq : splitChild? row12272Orientation.signs box12272_15_gram6_run0 0 0 1 9 (61567976695786) true = box12272_15_gram6_right := by decide +kernel

private def box12272_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram6_left.bind (run row12272Orientation.signs 28 0x9076709370327291329197212130321032917261934121304310729632919341923140314310934140314310403143104031619443919731))).map Grid.toRows)
private def box12272_15_gram7_run0 : Option (Grid 12) := box12272_15_gram7_run0Rows.map Grid.ofRows
private theorem box12272_15_gram7_run0_eq : (box12272_15_gram6_left.bind (run row12272Orientation.signs 28 0x9076709370327291329197212130321032917261934121304310729632919341923140314310934140314310403143104031619443919731)) = box12272_15_gram7_run0 := by decide +kernel

private theorem box12272_15_gram7_run : box12272_15_gram6_left.bind (run row12272Orientation.signs 28 0x9076709370327291329197212130321032917261934121304310729632919341923140314310934140314310403143104031619443919731) = box12272_15_gram7_run0 :=
  box12272_15_gram7_run0_eq

def box12272_15_gram7 : Tree 12 := .close 28 0x9076709370327291329197212130321032917261934121304310729632919341923140314310934140314310403143104031619443919731
private theorem box12272_15_gram7_checked : box12272_15_gram7.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box12272_15_gram7_run (by decide +kernel)

private def box12272_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram6_right.bind (run row12272Orientation.signs 6 0x61a9a693a391a394a1949310))).map Grid.toRows)
private def box12272_15_gram8_run0 : Option (Grid 12) := box12272_15_gram8_run0Rows.map Grid.ofRows
private theorem box12272_15_gram8_run0_eq : (box12272_15_gram6_right.bind (run row12272Orientation.signs 6 0x61a9a693a391a394a1949310)) = box12272_15_gram8_run0 := by decide +kernel

private theorem box12272_15_gram8_run : box12272_15_gram6_right.bind (run row12272Orientation.signs 6 0x61a9a693a391a394a1949310) = box12272_15_gram8_run0 :=
  box12272_15_gram8_run0_eq

private def box12272_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram8_run0 0 0 1 2 (61567976695786) false).map Grid.toRows)
private def box12272_15_gram8_left : Option (Grid 12) := box12272_15_gram8_leftRows.map Grid.ofRows
private theorem box12272_15_gram8_left_eq : splitChild? row12272Orientation.signs box12272_15_gram8_run0 0 0 1 2 (61567976695786) false = box12272_15_gram8_left := by decide +kernel

private def box12272_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram8_run0 0 0 1 2 (61567976695786) true).map Grid.toRows)
private def box12272_15_gram8_right : Option (Grid 12) := box12272_15_gram8_rightRows.map Grid.ofRows
private theorem box12272_15_gram8_right_eq : splitChild? row12272Orientation.signs box12272_15_gram8_run0 0 0 1 2 (61567976695786) true = box12272_15_gram8_right := by decide +kernel

private def box12272_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram8_left.bind (run row12272Orientation.signs 10 0xa931a32193213210217672a1a291923161203210))).map Grid.toRows)
private def box12272_15_gram9_run0 : Option (Grid 12) := box12272_15_gram9_run0Rows.map Grid.ofRows
private theorem box12272_15_gram9_run0_eq : (box12272_15_gram8_left.bind (run row12272Orientation.signs 10 0xa931a32193213210217672a1a291923161203210)) = box12272_15_gram9_run0 := by decide +kernel

private theorem box12272_15_gram9_run : box12272_15_gram8_left.bind (run row12272Orientation.signs 10 0xa931a32193213210217672a1a291923161203210) = box12272_15_gram9_run0 :=
  box12272_15_gram9_run0_eq

def box12272_15_gram9 : Tree 12 := .close 10 0xa931a32193213210217672a1a291923161203210
private theorem box12272_15_gram9_checked : box12272_15_gram9.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box12272_15_gram9_run (by decide +kernel)

private def box12272_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram8_right.bind (run row12272Orientation.signs 4 0x9062603292313210))).map Grid.toRows)
private def box12272_15_gram10_run0 : Option (Grid 12) := box12272_15_gram10_run0Rows.map Grid.ofRows
private theorem box12272_15_gram10_run0_eq : (box12272_15_gram8_right.bind (run row12272Orientation.signs 4 0x9062603292313210)) = box12272_15_gram10_run0 := by decide +kernel

private theorem box12272_15_gram10_run : box12272_15_gram8_right.bind (run row12272Orientation.signs 4 0x9062603292313210) = box12272_15_gram10_run0 :=
  box12272_15_gram10_run0_eq

def box12272_15_gram10 : Tree 12 := .close 4 0x9062603292313210
private theorem box12272_15_gram10_checked : box12272_15_gram10.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box12272_15_gram10_run (by decide +kernel)

def box12272_15_gram8 : Tree 12 := .split 6 0x61a9a693a391a394a1949310 1 2 (61567976695786) box12272_15_gram9 box12272_15_gram10
private theorem box12272_15_gram8_checked : box12272_15_gram8.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box12272_15_gram8_run box12272_15_gram8_left_eq box12272_15_gram8_right_eq box12272_15_gram9_checked box12272_15_gram10_checked

def box12272_15_gram6 : Tree 12 := .split 2 0x431040a9 1 9 (61567976695786) box12272_15_gram7 box12272_15_gram8
private theorem box12272_15_gram6_checked : box12272_15_gram6.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box12272_15_gram6_run box12272_15_gram6_left_eq box12272_15_gram6_right_eq box12272_15_gram7_checked box12272_15_gram8_checked

def box12272_15_gram4 : Tree 12 := .split 2 0x61203210 0 9 (-133163775939702) box12272_15_gram5 box12272_15_gram6
private theorem box12272_15_gram4_checked : box12272_15_gram4.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box12272_15_gram4_run box12272_15_gram4_left_eq box12272_15_gram4_right_eq box12272_15_gram5_checked box12272_15_gram6_checked

private def box12272_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram3_right.bind (run row12272Orientation.signs 11 0x90626032923121309310321090626032923121303210))).map Grid.toRows)
private def box12272_15_gram11_run0 : Option (Grid 12) := box12272_15_gram11_run0Rows.map Grid.ofRows
private theorem box12272_15_gram11_run0_eq : (box12272_15_gram3_right.bind (run row12272Orientation.signs 11 0x90626032923121309310321090626032923121303210)) = box12272_15_gram11_run0 := by decide +kernel

private theorem box12272_15_gram11_run : box12272_15_gram3_right.bind (run row12272Orientation.signs 11 0x90626032923121309310321090626032923121303210) = box12272_15_gram11_run0 :=
  box12272_15_gram11_run0_eq

def box12272_15_gram11 : Tree 12 := .close 11 0x90626032923121309310321090626032923121303210
private theorem box12272_15_gram11_checked : box12272_15_gram11.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box12272_15_gram11_run (by decide +kernel)

def box12272_15_gram3 : Tree 12 := .split 2 0x61949310 1 2 (93259581437970) box12272_15_gram4 box12272_15_gram11
private theorem box12272_15_gram3_checked : box12272_15_gram3.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12272_15_gram3_run box12272_15_gram3_left_eq box12272_15_gram3_right_eq box12272_15_gram4_checked box12272_15_gram11_checked

private def box12272_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram2_right.bind (run row12272Orientation.signs 32 0x6430631061a960a96394a6936390931060a991a4a194a6934093a3914391637190316190931061a960a991a4a194a67190316190931061a960a991a4a194a693a3919031931091a4a394a19461944391903191a4a19491309310))).map Grid.toRows)
private def box12272_15_gram12_run0 : Option (Grid 12) := box12272_15_gram12_run0Rows.map Grid.ofRows
private theorem box12272_15_gram12_run0_eq : (box12272_15_gram2_right.bind (run row12272Orientation.signs 32 0x6430631061a960a96394a6936390931060a991a4a194a6934093a3914391637190316190931061a960a991a4a194a67190316190931061a960a991a4a194a693a3919031931091a4a394a19461944391903191a4a19491309310)) = box12272_15_gram12_run0 := by decide +kernel

private def box12272_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram12_run0.bind (run row12272Orientation.signs 13 0x6430631061a960a96394a6936390931060a991a4a194a6934093))).map Grid.toRows)
private def box12272_15_gram12_run32 : Option (Grid 12) := box12272_15_gram12_run32Rows.map Grid.ofRows
private theorem box12272_15_gram12_run32_eq : (box12272_15_gram12_run0.bind (run row12272Orientation.signs 13 0x6430631061a960a96394a6936390931060a991a4a194a6934093)) = box12272_15_gram12_run32 := by decide +kernel

private theorem box12272_15_gram12_run : box12272_15_gram2_right.bind (run row12272Orientation.signs 45 0x6430631061a960a96394a6936390931060a991a4a194a6934093a3914391637190316190931061a960a991a4a194a67190316190931061a960a991a4a194a693a3919031931091a4a394a19461944391903191a4a19491309310) = box12272_15_gram12_run32 :=
  run_from_eq row12272Orientation.signs 32 13 0x6430631061a960a96394a6936390931060a991a4a194a6934093a3914391637190316190931061a960a991a4a194a67190316190931061a960a991a4a194a693a3919031931091a4a394a19461944391903191a4a19491309310 box12272_15_gram12_run0_eq (box12272_15_gram12_run32_eq)

def box12272_15_gram12 : Tree 12 := .close 45 0x6430631061a960a96394a6936390931060a991a4a194a6934093a3914391637190316190931061a960a991a4a194a67190316190931061a960a991a4a194a693a3919031931091a4a394a19461944391903191a4a19491309310
private theorem box12272_15_gram12_checked : box12272_15_gram12.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box12272_15_gram12_run (by decide +kernel)

def box12272_15_gram2 : Tree 12 := .split 1 0xa098 1 9 (93259581437970) box12272_15_gram3 box12272_15_gram12
private theorem box12272_15_gram2_checked : box12272_15_gram2.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12272_15_gram2_run box12272_15_gram2_left_eq box12272_15_gram2_right_eq box12272_15_gram3_checked box12272_15_gram12_checked

private theorem box12272_15_gram13_run : box12272_15_gram1_right.bind (run row12272Orientation.signs 0 0x0) = box12272_15_gram1_right :=
  run_from_zero row12272Orientation.signs 0 box12272_15_gram1_right

private def box12272_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram1_right 0 0 1 9 (93259581437970) false).map Grid.toRows)
private def box12272_15_gram13_left : Option (Grid 12) := box12272_15_gram13_leftRows.map Grid.ofRows
private theorem box12272_15_gram13_left_eq : splitChild? row12272Orientation.signs box12272_15_gram1_right 0 0 1 9 (93259581437970) false = box12272_15_gram13_left := by decide +kernel

private def box12272_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram1_right 0 0 1 9 (93259581437970) true).map Grid.toRows)
private def box12272_15_gram13_right : Option (Grid 12) := box12272_15_gram13_rightRows.map Grid.ofRows
private theorem box12272_15_gram13_right_eq : splitChild? row12272Orientation.signs box12272_15_gram1_right 0 0 1 9 (93259581437970) true = box12272_15_gram13_right := by decide +kernel

private def box12272_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram13_left.bind (run row12272Orientation.signs 6 0x403143104031619443919371))).map Grid.toRows)
private def box12272_15_gram14_run0 : Option (Grid 12) := box12272_15_gram14_run0Rows.map Grid.ofRows
private theorem box12272_15_gram14_run0_eq : (box12272_15_gram13_left.bind (run row12272Orientation.signs 6 0x403143104031619443919371)) = box12272_15_gram14_run0 := by decide +kernel

private theorem box12272_15_gram14_run : box12272_15_gram13_left.bind (run row12272Orientation.signs 6 0x403143104031619443919371) = box12272_15_gram14_run0 :=
  box12272_15_gram14_run0_eq

private def box12272_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram14_run0 0 0 1 2 (93259581437970) false).map Grid.toRows)
private def box12272_15_gram14_left : Option (Grid 12) := box12272_15_gram14_leftRows.map Grid.ofRows
private theorem box12272_15_gram14_left_eq : splitChild? row12272Orientation.signs box12272_15_gram14_run0 0 0 1 2 (93259581437970) false = box12272_15_gram14_left := by decide +kernel

private def box12272_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram14_run0 0 0 1 2 (93259581437970) true).map Grid.toRows)
private def box12272_15_gram14_right : Option (Grid 12) := box12272_15_gram14_rightRows.map Grid.ofRows
private theorem box12272_15_gram14_right_eq : splitChild? row12272Orientation.signs box12272_15_gram14_run0 0 0 1 2 (93259581437970) true = box12272_15_gram14_right := by decide +kernel

private def box12272_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram14_left.bind (run row12272Orientation.signs 2 0x61203210))).map Grid.toRows)
private def box12272_15_gram15_run0 : Option (Grid 12) := box12272_15_gram15_run0Rows.map Grid.ofRows
private theorem box12272_15_gram15_run0_eq : (box12272_15_gram14_left.bind (run row12272Orientation.signs 2 0x61203210)) = box12272_15_gram15_run0 := by decide +kernel

private theorem box12272_15_gram15_run : box12272_15_gram14_left.bind (run row12272Orientation.signs 2 0x61203210) = box12272_15_gram15_run0 :=
  box12272_15_gram15_run0_eq

private def box12272_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram15_run0 0 0 0 9 (-58847854088418) false).map Grid.toRows)
private def box12272_15_gram15_left : Option (Grid 12) := box12272_15_gram15_leftRows.map Grid.ofRows
private theorem box12272_15_gram15_left_eq : splitChild? row12272Orientation.signs box12272_15_gram15_run0 0 0 0 9 (-58847854088418) false = box12272_15_gram15_left := by decide +kernel

private def box12272_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram15_run0 0 0 0 9 (-58847854088418) true).map Grid.toRows)
private def box12272_15_gram15_right : Option (Grid 12) := box12272_15_gram15_rightRows.map Grid.ofRows
private theorem box12272_15_gram15_right_eq : splitChild? row12272Orientation.signs box12272_15_gram15_run0 0 0 0 9 (-58847854088418) true = box12272_15_gram15_right := by decide +kernel

private theorem box12272_15_gram16_run : box12272_15_gram15_left.bind (run row12272Orientation.signs 0 0x0) = box12272_15_gram15_left :=
  run_from_zero row12272Orientation.signs 0 box12272_15_gram15_left

private def box12272_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram15_left 0 0 1 9 (61567976695786) false).map Grid.toRows)
private def box12272_15_gram16_left : Option (Grid 12) := box12272_15_gram16_leftRows.map Grid.ofRows
private theorem box12272_15_gram16_left_eq : splitChild? row12272Orientation.signs box12272_15_gram15_left 0 0 1 9 (61567976695786) false = box12272_15_gram16_left := by decide +kernel

private def box12272_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram15_left 0 0 1 9 (61567976695786) true).map Grid.toRows)
private def box12272_15_gram16_right : Option (Grid 12) := box12272_15_gram16_rightRows.map Grid.ofRows
private theorem box12272_15_gram16_right_eq : splitChild? row12272Orientation.signs box12272_15_gram15_left 0 0 1 9 (61567976695786) true = box12272_15_gram16_right := by decide +kernel

private def box12272_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram16_left.bind (run row12272Orientation.signs 8 0x90414031431040314310403143919310))).map Grid.toRows)
private def box12272_15_gram17_run0 : Option (Grid 12) := box12272_15_gram17_run0Rows.map Grid.ofRows
private theorem box12272_15_gram17_run0_eq : (box12272_15_gram16_left.bind (run row12272Orientation.signs 8 0x90414031431040314310403143919310)) = box12272_15_gram17_run0 := by decide +kernel

private theorem box12272_15_gram17_run : box12272_15_gram16_left.bind (run row12272Orientation.signs 8 0x90414031431040314310403143919310) = box12272_15_gram17_run0 :=
  box12272_15_gram17_run0_eq

def box12272_15_gram17 : Tree 12 := .close 8 0x90414031431040314310403143919310
private theorem box12272_15_gram17_checked : box12272_15_gram17.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box12272_15_gram17_run (by decide +kernel)

private def box12272_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram16_right.bind (run row12272Orientation.signs 6 0xa3414310a2914031a1944391))).map Grid.toRows)
private def box12272_15_gram18_run0 : Option (Grid 12) := box12272_15_gram18_run0Rows.map Grid.ofRows
private theorem box12272_15_gram18_run0_eq : (box12272_15_gram16_right.bind (run row12272Orientation.signs 6 0xa3414310a2914031a1944391)) = box12272_15_gram18_run0 := by decide +kernel

private theorem box12272_15_gram18_run : box12272_15_gram16_right.bind (run row12272Orientation.signs 6 0xa3414310a2914031a1944391) = box12272_15_gram18_run0 :=
  box12272_15_gram18_run0_eq

private def box12272_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram18_run0 0 0 1 2 (61567976695786) false).map Grid.toRows)
private def box12272_15_gram18_left : Option (Grid 12) := box12272_15_gram18_leftRows.map Grid.ofRows
private theorem box12272_15_gram18_left_eq : splitChild? row12272Orientation.signs box12272_15_gram18_run0 0 0 1 2 (61567976695786) false = box12272_15_gram18_left := by decide +kernel

private def box12272_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram18_run0 0 0 1 2 (61567976695786) true).map Grid.toRows)
private def box12272_15_gram18_right : Option (Grid 12) := box12272_15_gram18_rightRows.map Grid.ofRows
private theorem box12272_15_gram18_right_eq : splitChild? row12272Orientation.signs box12272_15_gram18_run0 0 0 1 2 (61567976695786) true = box12272_15_gram18_right := by decide +kernel

private def box12272_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram18_left.bind (run row12272Orientation.signs 6 0xa321a2919231932161203210))).map Grid.toRows)
private def box12272_15_gram19_run0 : Option (Grid 12) := box12272_15_gram19_run0Rows.map Grid.ofRows
private theorem box12272_15_gram19_run0_eq : (box12272_15_gram18_left.bind (run row12272Orientation.signs 6 0xa321a2919231932161203210)) = box12272_15_gram19_run0 := by decide +kernel

private theorem box12272_15_gram19_run : box12272_15_gram18_left.bind (run row12272Orientation.signs 6 0xa321a2919231932161203210) = box12272_15_gram19_run0 :=
  box12272_15_gram19_run0_eq

private def box12272_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram19_run0 0 0 0 9 (-79972757728135) false).map Grid.toRows)
private def box12272_15_gram19_left : Option (Grid 12) := box12272_15_gram19_leftRows.map Grid.ofRows
private theorem box12272_15_gram19_left_eq : splitChild? row12272Orientation.signs box12272_15_gram19_run0 0 0 0 9 (-79972757728135) false = box12272_15_gram19_left := by decide +kernel

private def box12272_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram19_run0 0 0 0 9 (-79972757728135) true).map Grid.toRows)
private def box12272_15_gram19_right : Option (Grid 12) := box12272_15_gram19_rightRows.map Grid.ofRows
private theorem box12272_15_gram19_right_eq : splitChild? row12272Orientation.signs box12272_15_gram19_run0 0 0 0 9 (-79972757728135) true = box12272_15_gram19_right := by decide +kernel

private def box12272_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram19_left.bind (run row12272Orientation.signs 19 0x907397a1a7219721a210a296a693a0937261a32161a9a296a693a293a3217296a29392319310))).map Grid.toRows)
private def box12272_15_gram20_run0 : Option (Grid 12) := box12272_15_gram20_run0Rows.map Grid.ofRows
private theorem box12272_15_gram20_run0_eq : (box12272_15_gram19_left.bind (run row12272Orientation.signs 19 0x907397a1a7219721a210a296a693a0937261a32161a9a296a693a293a3217296a29392319310)) = box12272_15_gram20_run0 := by decide +kernel

private theorem box12272_15_gram20_run : box12272_15_gram19_left.bind (run row12272Orientation.signs 19 0x907397a1a7219721a210a296a693a0937261a32161a9a296a693a293a3217296a29392319310) = box12272_15_gram20_run0 :=
  box12272_15_gram20_run0_eq

def box12272_15_gram20 : Tree 12 := .close 19 0x907397a1a7219721a210a296a693a0937261a32161a9a296a693a293a3217296a29392319310
private theorem box12272_15_gram20_checked : box12272_15_gram20.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box12272_15_gram20_run (by decide +kernel)

private def box12272_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram19_right.bind (run row12272Orientation.signs 8 0x7291726161a9a69797a1a79197319310))).map Grid.toRows)
private def box12272_15_gram21_run0 : Option (Grid 12) := box12272_15_gram21_run0Rows.map Grid.ofRows
private theorem box12272_15_gram21_run0_eq : (box12272_15_gram19_right.bind (run row12272Orientation.signs 8 0x7291726161a9a69797a1a79197319310)) = box12272_15_gram21_run0 := by decide +kernel

private theorem box12272_15_gram21_run : box12272_15_gram19_right.bind (run row12272Orientation.signs 8 0x7291726161a9a69797a1a79197319310) = box12272_15_gram21_run0 :=
  box12272_15_gram21_run0_eq

def box12272_15_gram21 : Tree 12 := .close 8 0x7291726161a9a69797a1a79197319310
private theorem box12272_15_gram21_checked : box12272_15_gram21.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box12272_15_gram21_run (by decide +kernel)

def box12272_15_gram19 : Tree 12 := .split 6 0xa321a2919231932161203210 0 9 (-79972757728135) box12272_15_gram20 box12272_15_gram21
private theorem box12272_15_gram19_checked : box12272_15_gram19.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box12272_15_gram19_run box12272_15_gram19_left_eq box12272_15_gram19_right_eq box12272_15_gram20_checked box12272_15_gram21_checked

private def box12272_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram18_right.bind (run row12272Orientation.signs 17 0x62a1a691a291a27192617261a621612061a9a296a693a293603293a19231a3213210))).map Grid.toRows)
private def box12272_15_gram22_run0 : Option (Grid 12) := box12272_15_gram22_run0Rows.map Grid.ofRows
private theorem box12272_15_gram22_run0_eq : (box12272_15_gram18_right.bind (run row12272Orientation.signs 17 0x62a1a691a291a27192617261a621612061a9a296a693a293603293a19231a3213210)) = box12272_15_gram22_run0 := by decide +kernel

private theorem box12272_15_gram22_run : box12272_15_gram18_right.bind (run row12272Orientation.signs 17 0x62a1a691a291a27192617261a621612061a9a296a693a293603293a19231a3213210) = box12272_15_gram22_run0 :=
  box12272_15_gram22_run0_eq

def box12272_15_gram22 : Tree 12 := .close 17 0x62a1a691a291a27192617261a621612061a9a296a693a293603293a19231a3213210
private theorem box12272_15_gram22_checked : box12272_15_gram22.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box12272_15_gram22_run (by decide +kernel)

def box12272_15_gram18 : Tree 12 := .split 6 0xa3414310a2914031a1944391 1 2 (61567976695786) box12272_15_gram19 box12272_15_gram22
private theorem box12272_15_gram18_checked : box12272_15_gram18.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box12272_15_gram18_run box12272_15_gram18_left_eq box12272_15_gram18_right_eq box12272_15_gram19_checked box12272_15_gram22_checked

def box12272_15_gram16 : Tree 12 := .split 0 0x0 1 9 (61567976695786) box12272_15_gram17 box12272_15_gram18
private theorem box12272_15_gram16_checked : box12272_15_gram16.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box12272_15_gram16_run box12272_15_gram16_left_eq box12272_15_gram16_right_eq box12272_15_gram17_checked box12272_15_gram18_checked

private def box12272_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram15_right.bind (run row12272Orientation.signs 32 0x642042a942977496a29672969764a6936371a271927172619731423160317490a140a3209310a21061a9749672966394a094709460849764a69390419731403184907490a1407430a32093104310a0944391709192719341904197314031931043104210a0986394904140314310403174a97496a791439197319310))).map Grid.toRows)
private def box12272_15_gram23_run0 : Option (Grid 12) := box12272_15_gram23_run0Rows.map Grid.ofRows
private theorem box12272_15_gram23_run0_eq : (box12272_15_gram15_right.bind (run row12272Orientation.signs 32 0x642042a942977496a29672969764a6936371a271927172619731423160317490a140a3209310a21061a9749672966394a094709460849764a69390419731403184907490a1407430a32093104310a0944391709192719341904197314031931043104210a0986394904140314310403174a97496a791439197319310)) = box12272_15_gram23_run0 := by decide +kernel

private def box12272_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram23_run0.bind (run row12272Orientation.signs 30 0x642042a942977496a29672969764a6936371a271927172619731423160317490a140a3209310a21061a9749672966394a094709460849764a6939041))).map Grid.toRows)
private def box12272_15_gram23_run32 : Option (Grid 12) := box12272_15_gram23_run32Rows.map Grid.ofRows
private theorem box12272_15_gram23_run32_eq : (box12272_15_gram23_run0.bind (run row12272Orientation.signs 30 0x642042a942977496a29672969764a6936371a271927172619731423160317490a140a3209310a21061a9749672966394a094709460849764a6939041)) = box12272_15_gram23_run32 := by decide +kernel

private theorem box12272_15_gram23_run : box12272_15_gram15_right.bind (run row12272Orientation.signs 62 0x642042a942977496a29672969764a6936371a271927172619731423160317490a140a3209310a21061a9749672966394a094709460849764a69390419731403184907490a1407430a32093104310a0944391709192719341904197314031931043104210a0986394904140314310403174a97496a791439197319310) = box12272_15_gram23_run32 :=
  run_from_eq row12272Orientation.signs 32 30 0x642042a942977496a29672969764a6936371a271927172619731423160317490a140a3209310a21061a9749672966394a094709460849764a69390419731403184907490a1407430a32093104310a0944391709192719341904197314031931043104210a0986394904140314310403174a97496a791439197319310 box12272_15_gram23_run0_eq (box12272_15_gram23_run32_eq)

def box12272_15_gram23 : Tree 12 := .close 62 0x642042a942977496a29672969764a6936371a271927172619731423160317490a140a3209310a21061a9749672966394a094709460849764a69390419731403184907490a1407430a32093104310a0944391709192719341904197314031931043104210a0986394904140314310403174a97496a791439197319310
private theorem box12272_15_gram23_checked : box12272_15_gram23.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box12272_15_gram23_run (by decide +kernel)

def box12272_15_gram15 : Tree 12 := .split 2 0x61203210 0 9 (-58847854088418) box12272_15_gram16 box12272_15_gram23
private theorem box12272_15_gram15_checked : box12272_15_gram15.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box12272_15_gram15_run box12272_15_gram15_left_eq box12272_15_gram15_right_eq box12272_15_gram16_checked box12272_15_gram23_checked

private def box12272_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram14_right.bind (run row12272Orientation.signs 30 0x934143214263634242919261923163214321213061203210426361326032934163214321213061204310321060324291923140312130431042103210))).map Grid.toRows)
private def box12272_15_gram24_run0 : Option (Grid 12) := box12272_15_gram24_run0Rows.map Grid.ofRows
private theorem box12272_15_gram24_run0_eq : (box12272_15_gram14_right.bind (run row12272Orientation.signs 30 0x934143214263634242919261923163214321213061203210426361326032934163214321213061204310321060324291923140312130431042103210)) = box12272_15_gram24_run0 := by decide +kernel

private theorem box12272_15_gram24_run : box12272_15_gram14_right.bind (run row12272Orientation.signs 30 0x934143214263634242919261923163214321213061203210426361326032934163214321213061204310321060324291923140312130431042103210) = box12272_15_gram24_run0 :=
  box12272_15_gram24_run0_eq

def box12272_15_gram24 : Tree 12 := .close 30 0x934143214263634242919261923163214321213061203210426361326032934163214321213061204310321060324291923140312130431042103210
private theorem box12272_15_gram24_checked : box12272_15_gram24.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box12272_15_gram24_run (by decide +kernel)

def box12272_15_gram14 : Tree 12 := .split 6 0x403143104031619443919371 1 2 (93259581437970) box12272_15_gram15 box12272_15_gram24
private theorem box12272_15_gram14_checked : box12272_15_gram14.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box12272_15_gram14_run box12272_15_gram14_left_eq box12272_15_gram14_right_eq box12272_15_gram15_checked box12272_15_gram24_checked

private def box12272_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram13_right.bind (run row12272Orientation.signs 14 0x91a4a19491a4a1946194a2919371a34191a4a1944391937191a4a194))).map Grid.toRows)
private def box12272_15_gram25_run0 : Option (Grid 12) := box12272_15_gram25_run0Rows.map Grid.ofRows
private theorem box12272_15_gram25_run0_eq : (box12272_15_gram13_right.bind (run row12272Orientation.signs 14 0x91a4a19491a4a1946194a2919371a34191a4a1944391937191a4a194)) = box12272_15_gram25_run0 := by decide +kernel

private theorem box12272_15_gram25_run : box12272_15_gram13_right.bind (run row12272Orientation.signs 14 0x91a4a19491a4a1946194a2919371a34191a4a1944391937191a4a194) = box12272_15_gram25_run0 :=
  box12272_15_gram25_run0_eq

private def box12272_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram25_run0 0 0 1 2 (93259581437970) false).map Grid.toRows)
private def box12272_15_gram25_left : Option (Grid 12) := box12272_15_gram25_leftRows.map Grid.ofRows
private theorem box12272_15_gram25_left_eq : splitChild? row12272Orientation.signs box12272_15_gram25_run0 0 0 1 2 (93259581437970) false = box12272_15_gram25_left := by decide +kernel

private def box12272_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram25_run0 0 0 1 2 (93259581437970) true).map Grid.toRows)
private def box12272_15_gram25_right : Option (Grid 12) := box12272_15_gram25_rightRows.map Grid.ofRows
private theorem box12272_15_gram25_right_eq : splitChild? row12272Orientation.signs box12272_15_gram25_run0 0 0 1 2 (93259581437970) true = box12272_15_gram25_right := by decide +kernel

private theorem box12272_15_gram26_run : box12272_15_gram25_left.bind (run row12272Orientation.signs 0 0x0) = box12272_15_gram25_left :=
  run_from_zero row12272Orientation.signs 0 box12272_15_gram25_left

private def box12272_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram25_left 0 0 0 9 (-58847854088418) false).map Grid.toRows)
private def box12272_15_gram26_left : Option (Grid 12) := box12272_15_gram26_leftRows.map Grid.ofRows
private theorem box12272_15_gram26_left_eq : splitChild? row12272Orientation.signs box12272_15_gram25_left 0 0 0 9 (-58847854088418) false = box12272_15_gram26_left := by decide +kernel

private def box12272_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram25_left 0 0 0 9 (-58847854088418) true).map Grid.toRows)
private def box12272_15_gram26_right : Option (Grid 12) := box12272_15_gram26_rightRows.map Grid.ofRows
private theorem box12272_15_gram26_right_eq : splitChild? row12272Orientation.signs box12272_15_gram25_left 0 0 0 9 (-58847854088418) true = box12272_15_gram26_right := by decide +kernel

private def box12272_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram26_left.bind (run row12272Orientation.signs 4 0xa041403143919310))).map Grid.toRows)
private def box12272_15_gram27_run0 : Option (Grid 12) := box12272_15_gram27_run0Rows.map Grid.ofRows
private theorem box12272_15_gram27_run0_eq : (box12272_15_gram26_left.bind (run row12272Orientation.signs 4 0xa041403143919310)) = box12272_15_gram27_run0 := by decide +kernel

private theorem box12272_15_gram27_run : box12272_15_gram26_left.bind (run row12272Orientation.signs 4 0xa041403143919310) = box12272_15_gram27_run0 :=
  box12272_15_gram27_run0_eq

private def box12272_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram27_run0 0 0 1 2 (61567976695786) false).map Grid.toRows)
private def box12272_15_gram27_left : Option (Grid 12) := box12272_15_gram27_leftRows.map Grid.ofRows
private theorem box12272_15_gram27_left_eq : splitChild? row12272Orientation.signs box12272_15_gram27_run0 0 0 1 2 (61567976695786) false = box12272_15_gram27_left := by decide +kernel

private def box12272_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram27_run0 0 0 1 2 (61567976695786) true).map Grid.toRows)
private def box12272_15_gram27_right : Option (Grid 12) := box12272_15_gram27_rightRows.map Grid.ofRows
private theorem box12272_15_gram27_right_eq : splitChild? row12272Orientation.signs box12272_15_gram27_run0 0 0 1 2 (61567976695786) true = box12272_15_gram27_right := by decide +kernel

private def box12272_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram27_left.bind (run row12272Orientation.signs 11 0x716272a1a291923161a9a69393a1a3216120a2103210))).map Grid.toRows)
private def box12272_15_gram28_run0 : Option (Grid 12) := box12272_15_gram28_run0Rows.map Grid.ofRows
private theorem box12272_15_gram28_run0_eq : (box12272_15_gram27_left.bind (run row12272Orientation.signs 11 0x716272a1a291923161a9a69393a1a3216120a2103210)) = box12272_15_gram28_run0 := by decide +kernel

private theorem box12272_15_gram28_run : box12272_15_gram27_left.bind (run row12272Orientation.signs 11 0x716272a1a291923161a9a69393a1a3216120a2103210) = box12272_15_gram28_run0 :=
  box12272_15_gram28_run0_eq

def box12272_15_gram28 : Tree 12 := .close 11 0x716272a1a291923161a9a69393a1a3216120a2103210
private theorem box12272_15_gram28_checked : box12272_15_gram28.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box12272_15_gram28_run (by decide +kernel)

private def box12272_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram27_right.bind (run row12272Orientation.signs 13 0xa271a2617261a621612061a9a296a693a29360329231a3213210))).map Grid.toRows)
private def box12272_15_gram29_run0 : Option (Grid 12) := box12272_15_gram29_run0Rows.map Grid.ofRows
private theorem box12272_15_gram29_run0_eq : (box12272_15_gram27_right.bind (run row12272Orientation.signs 13 0xa271a2617261a621612061a9a296a693a29360329231a3213210)) = box12272_15_gram29_run0 := by decide +kernel

private theorem box12272_15_gram29_run : box12272_15_gram27_right.bind (run row12272Orientation.signs 13 0xa271a2617261a621612061a9a296a693a29360329231a3213210) = box12272_15_gram29_run0 :=
  box12272_15_gram29_run0_eq

def box12272_15_gram29 : Tree 12 := .close 13 0xa271a2617261a621612061a9a296a693a29360329231a3213210
private theorem box12272_15_gram29_checked : box12272_15_gram29.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box12272_15_gram29_run (by decide +kernel)

def box12272_15_gram27 : Tree 12 := .split 4 0xa041403143919310 1 2 (61567976695786) box12272_15_gram28 box12272_15_gram29
private theorem box12272_15_gram27_checked : box12272_15_gram27.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box12272_15_gram27_run box12272_15_gram27_left_eq box12272_15_gram27_right_eq box12272_15_gram28_checked box12272_15_gram29_checked

private def box12272_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram26_right.bind (run row12272Orientation.signs 6 0x749697a174a1a79197319310))).map Grid.toRows)
private def box12272_15_gram30_run0 : Option (Grid 12) := box12272_15_gram30_run0Rows.map Grid.ofRows
private theorem box12272_15_gram30_run0_eq : (box12272_15_gram26_right.bind (run row12272Orientation.signs 6 0x749697a174a1a79197319310)) = box12272_15_gram30_run0 := by decide +kernel

private theorem box12272_15_gram30_run : box12272_15_gram26_right.bind (run row12272Orientation.signs 6 0x749697a174a1a79197319310) = box12272_15_gram30_run0 :=
  box12272_15_gram30_run0_eq

def box12272_15_gram30 : Tree 12 := .close 6 0x749697a174a1a79197319310
private theorem box12272_15_gram30_checked : box12272_15_gram30.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box12272_15_gram30_run (by decide +kernel)

def box12272_15_gram26 : Tree 12 := .split 0 0x0 0 9 (-58847854088418) box12272_15_gram27 box12272_15_gram30
private theorem box12272_15_gram26_checked : box12272_15_gram26.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box12272_15_gram26_run box12272_15_gram26_left_eq box12272_15_gram26_right_eq box12272_15_gram27_checked box12272_15_gram30_checked

private def box12272_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram25_right.bind (run row12272Orientation.signs 17 0xa062a0326032a691a271726121306120321061a9a6936032a2919231a32121303210))).map Grid.toRows)
private def box12272_15_gram31_run0 : Option (Grid 12) := box12272_15_gram31_run0Rows.map Grid.ofRows
private theorem box12272_15_gram31_run0_eq : (box12272_15_gram25_right.bind (run row12272Orientation.signs 17 0xa062a0326032a691a271726121306120321061a9a6936032a2919231a32121303210)) = box12272_15_gram31_run0 := by decide +kernel

private theorem box12272_15_gram31_run : box12272_15_gram25_right.bind (run row12272Orientation.signs 17 0xa062a0326032a691a271726121306120321061a9a6936032a2919231a32121303210) = box12272_15_gram31_run0 :=
  box12272_15_gram31_run0_eq

def box12272_15_gram31 : Tree 12 := .close 17 0xa062a0326032a691a271726121306120321061a9a6936032a2919231a32121303210
private theorem box12272_15_gram31_checked : box12272_15_gram31.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box12272_15_gram31_run (by decide +kernel)

def box12272_15_gram25 : Tree 12 := .split 14 0x91a4a19491a4a1946194a2919371a34191a4a1944391937191a4a194 1 2 (93259581437970) box12272_15_gram26 box12272_15_gram31
private theorem box12272_15_gram25_checked : box12272_15_gram25.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box12272_15_gram25_run box12272_15_gram25_left_eq box12272_15_gram25_right_eq box12272_15_gram26_checked box12272_15_gram31_checked

def box12272_15_gram13 : Tree 12 := .split 0 0x0 1 9 (93259581437970) box12272_15_gram14 box12272_15_gram25
private theorem box12272_15_gram13_checked : box12272_15_gram13.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12272_15_gram13_run box12272_15_gram13_left_eq box12272_15_gram13_right_eq box12272_15_gram14_checked box12272_15_gram25_checked

def box12272_15_gram1 : Tree 12 := .split 0 0x0 0 9 (-101097661367851) box12272_15_gram2 box12272_15_gram13
private theorem box12272_15_gram1_checked : box12272_15_gram1.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12272_15_gram1_run box12272_15_gram1_left_eq box12272_15_gram1_right_eq box12272_15_gram2_checked box12272_15_gram13_checked

private theorem box12272_15_gram32_run : box12272_15_gram0_right.bind (run row12272Orientation.signs 0 0x0) = box12272_15_gram0_right :=
  run_from_zero row12272Orientation.signs 0 box12272_15_gram0_right

private def box12272_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram0_right 0 0 0 9 (67901567749882) false).map Grid.toRows)
private def box12272_15_gram32_left : Option (Grid 12) := box12272_15_gram32_leftRows.map Grid.ofRows
private theorem box12272_15_gram32_left_eq : splitChild? row12272Orientation.signs box12272_15_gram0_right 0 0 0 9 (67901567749882) false = box12272_15_gram32_left := by decide +kernel

private def box12272_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram0_right 0 0 0 9 (67901567749882) true).map Grid.toRows)
private def box12272_15_gram32_right : Option (Grid 12) := box12272_15_gram32_rightRows.map Grid.ofRows
private theorem box12272_15_gram32_right_eq : splitChild? row12272Orientation.signs box12272_15_gram0_right 0 0 0 9 (67901567749882) true = box12272_15_gram32_right := by decide +kernel

private theorem box12272_15_gram33_run : box12272_15_gram32_left.bind (run row12272Orientation.signs 0 0x0) = box12272_15_gram32_left :=
  run_from_zero row12272Orientation.signs 0 box12272_15_gram32_left

private def box12272_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram32_left 0 0 1 9 (93259581437970) false).map Grid.toRows)
private def box12272_15_gram33_left : Option (Grid 12) := box12272_15_gram33_leftRows.map Grid.ofRows
private theorem box12272_15_gram33_left_eq : splitChild? row12272Orientation.signs box12272_15_gram32_left 0 0 1 9 (93259581437970) false = box12272_15_gram33_left := by decide +kernel

private def box12272_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_15_gram32_left 0 0 1 9 (93259581437970) true).map Grid.toRows)
private def box12272_15_gram33_right : Option (Grid 12) := box12272_15_gram33_rightRows.map Grid.ofRows
private theorem box12272_15_gram33_right_eq : splitChild? row12272Orientation.signs box12272_15_gram32_left 0 0 1 9 (93259581437970) true = box12272_15_gram33_right := by decide +kernel

private def box12272_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram33_left.bind (run row12272Orientation.signs 9 0x908180414031819091808193439193719310))).map Grid.toRows)
private def box12272_15_gram34_run0 : Option (Grid 12) := box12272_15_gram34_run0Rows.map Grid.ofRows
private theorem box12272_15_gram34_run0_eq : (box12272_15_gram33_left.bind (run row12272Orientation.signs 9 0x908180414031819091808193439193719310)) = box12272_15_gram34_run0 := by decide +kernel

private theorem box12272_15_gram34_run : box12272_15_gram33_left.bind (run row12272Orientation.signs 9 0x908180414031819091808193439193719310) = box12272_15_gram34_run0 :=
  box12272_15_gram34_run0_eq

def box12272_15_gram34 : Tree 12 := .close 9 0x908180414031819091808193439193719310
private theorem box12272_15_gram34_checked : box12272_15_gram34.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box12272_15_gram34_run (by decide +kernel)

private def box12272_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram33_right.bind (run row12272Orientation.signs 12 0x403143104097749674a1a791439197319031931091a4a194))).map Grid.toRows)
private def box12272_15_gram35_run0 : Option (Grid 12) := box12272_15_gram35_run0Rows.map Grid.ofRows
private theorem box12272_15_gram35_run0_eq : (box12272_15_gram33_right.bind (run row12272Orientation.signs 12 0x403143104097749674a1a791439197319031931091a4a194)) = box12272_15_gram35_run0 := by decide +kernel

private theorem box12272_15_gram35_run : box12272_15_gram33_right.bind (run row12272Orientation.signs 12 0x403143104097749674a1a791439197319031931091a4a194) = box12272_15_gram35_run0 :=
  box12272_15_gram35_run0_eq

def box12272_15_gram35 : Tree 12 := .close 12 0x403143104097749674a1a791439197319031931091a4a194
private theorem box12272_15_gram35_checked : box12272_15_gram35.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box12272_15_gram35_run (by decide +kernel)

def box12272_15_gram33 : Tree 12 := .split 0 0x0 1 9 (93259581437970) box12272_15_gram34 box12272_15_gram35
private theorem box12272_15_gram33_checked : box12272_15_gram33.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box12272_15_gram33_run box12272_15_gram33_left_eq box12272_15_gram33_right_eq box12272_15_gram34_checked box12272_15_gram35_checked

private def box12272_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_15_gram32_right.bind (run row12272Orientation.signs 7 0x9031913091a4a194917393109380))).map Grid.toRows)
private def box12272_15_gram36_run0 : Option (Grid 12) := box12272_15_gram36_run0Rows.map Grid.ofRows
private theorem box12272_15_gram36_run0_eq : (box12272_15_gram32_right.bind (run row12272Orientation.signs 7 0x9031913091a4a194917393109380)) = box12272_15_gram36_run0 := by decide +kernel

private theorem box12272_15_gram36_run : box12272_15_gram32_right.bind (run row12272Orientation.signs 7 0x9031913091a4a194917393109380) = box12272_15_gram36_run0 :=
  box12272_15_gram36_run0_eq

def box12272_15_gram36 : Tree 12 := .close 7 0x9031913091a4a194917393109380
private theorem box12272_15_gram36_checked : box12272_15_gram36.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box12272_15_gram36_run (by decide +kernel)

def box12272_15_gram32 : Tree 12 := .split 0 0x0 0 9 (67901567749882) box12272_15_gram33 box12272_15_gram36
private theorem box12272_15_gram32_checked : box12272_15_gram32.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12272_15_gram32_run box12272_15_gram32_left_eq box12272_15_gram32_right_eq box12272_15_gram33_checked box12272_15_gram36_checked

def box12272_15_gram0 : Tree 12 := .split 14 0x21303210904190312130321091a4a19491a4a194a2b591a4a0414031 0 9 (-16598046808984) box12272_15_gram1 box12272_15_gram32
private theorem box12272_15_gram0_checked : box12272_15_gram0.checkToFrom row12272Orientation.signs (fun _ => false) box12272_15_start = true :=
  Tree.checkToFrom_split_eq box12272_15_gram0_run box12272_15_gram0_left_eq box12272_15_gram0_right_eq box12272_15_gram1_checked box12272_15_gram32_checked

def box12272_15 : CoherenceTree 12 := .box box12272_15_gram0

theorem box12272_15_checked : box12272_15.withAngles row12272Pattern row12272Orientation.signs row12272Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12272Pattern) (s := row12272Orientation.signs) (cuts := row12272Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12272_15_gram0)
    box12272_15_start_eq box12272_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
