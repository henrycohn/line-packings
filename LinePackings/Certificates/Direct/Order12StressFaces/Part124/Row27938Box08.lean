module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27938 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27938_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27938Pattern row27938Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27938_8_start : Option (Grid 12) := box27938_8_startRows.map Grid.ofRows
private theorem box27938_8_start_eq : (some (angleStart row27938Pattern row27938Cuts (207482242207841, 207851678114774))) = box27938_8_start := by decide +kernel

private def box27938_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_8_start.bind (run row27938Orientation.signs 14 0x96402130321021303210946096402130321071842160213076426042))).map Grid.toRows)
private def box27938_8_gram0_run0 : Option (Grid 12) := box27938_8_gram0_run0Rows.map Grid.ofRows
private theorem box27938_8_gram0_run0_eq : (box27938_8_start.bind (run row27938Orientation.signs 14 0x96402130321021303210946096402130321071842160213076426042)) = box27938_8_gram0_run0 := by decide +kernel

private theorem box27938_8_gram0_run : box27938_8_start.bind (run row27938Orientation.signs 14 0x96402130321021303210946096402130321071842160213076426042) = box27938_8_gram0_run0 :=
  box27938_8_gram0_run0_eq

private def box27938_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram0_run0 0 0 0 7 (114965182942012) false).map Grid.toRows)
private def box27938_8_gram0_left : Option (Grid 12) := box27938_8_gram0_leftRows.map Grid.ofRows
private theorem box27938_8_gram0_left_eq : splitChild? row27938Orientation.signs box27938_8_gram0_run0 0 0 0 7 (114965182942012) false = box27938_8_gram0_left := by decide +kernel

private def box27938_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram0_run0 0 0 0 7 (114965182942012) true).map Grid.toRows)
private def box27938_8_gram0_right : Option (Grid 12) := box27938_8_gram0_rightRows.map Grid.ofRows
private theorem box27938_8_gram0_right_eq : splitChild? row27938Orientation.signs box27938_8_gram0_run0 0 0 0 7 (114965182942012) true = box27938_8_gram0_right := by decide +kernel

private def box27938_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_8_gram0_left.bind (run row27938Orientation.signs 3 0x631076906120))).map Grid.toRows)
private def box27938_8_gram1_run0 : Option (Grid 12) := box27938_8_gram1_run0Rows.map Grid.ofRows
private theorem box27938_8_gram1_run0_eq : (box27938_8_gram0_left.bind (run row27938Orientation.signs 3 0x631076906120)) = box27938_8_gram1_run0 := by decide +kernel

private theorem box27938_8_gram1_run : box27938_8_gram0_left.bind (run row27938Orientation.signs 3 0x631076906120) = box27938_8_gram1_run0 :=
  box27938_8_gram1_run0_eq

private def box27938_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram1_run0 0 0 1 7 (-84426563938953) false).map Grid.toRows)
private def box27938_8_gram1_left : Option (Grid 12) := box27938_8_gram1_leftRows.map Grid.ofRows
private theorem box27938_8_gram1_left_eq : splitChild? row27938Orientation.signs box27938_8_gram1_run0 0 0 1 7 (-84426563938953) false = box27938_8_gram1_left := by decide +kernel

private def box27938_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram1_run0 0 0 1 7 (-84426563938953) true).map Grid.toRows)
private def box27938_8_gram1_right : Option (Grid 12) := box27938_8_gram1_rightRows.map Grid.ofRows
private theorem box27938_8_gram1_right_eq : splitChild? row27938Orientation.signs box27938_8_gram1_run0 0 0 1 7 (-84426563938953) true = box27938_8_gram1_right := by decide +kernel

private def box27938_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_8_gram1_left.bind (run row27938Orientation.signs 16 0xa18781a671a6a186a17481746173716386537653637286716371736176317531))).map Grid.toRows)
private def box27938_8_gram2_run0 : Option (Grid 12) := box27938_8_gram2_run0Rows.map Grid.ofRows
private theorem box27938_8_gram2_run0_eq : (box27938_8_gram1_left.bind (run row27938Orientation.signs 16 0xa18781a671a6a186a17481746173716386537653637286716371736176317531)) = box27938_8_gram2_run0 := by decide +kernel

private theorem box27938_8_gram2_run : box27938_8_gram1_left.bind (run row27938Orientation.signs 16 0xa18781a671a6a186a17481746173716386537653637286716371736176317531) = box27938_8_gram2_run0 :=
  box27938_8_gram2_run0_eq

def box27938_8_gram2 : Tree 12 := .close 16 0xa18781a671a6a186a17481746173716386537653637286716371736176317531
private theorem box27938_8_gram2_checked : box27938_8_gram2.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box27938_8_gram2_run (by decide +kernel)

private theorem box27938_8_gram3_run : box27938_8_gram1_right.bind (run row27938Orientation.signs 0 0x0) = box27938_8_gram1_right :=
  run_from_zero row27938Orientation.signs 0 box27938_8_gram1_right

private def box27938_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram1_right 0 0 0 7 (69685450903131) false).map Grid.toRows)
private def box27938_8_gram3_left : Option (Grid 12) := box27938_8_gram3_leftRows.map Grid.ofRows
private theorem box27938_8_gram3_left_eq : splitChild? row27938Orientation.signs box27938_8_gram1_right 0 0 0 7 (69685450903131) false = box27938_8_gram3_left := by decide +kernel

private def box27938_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram1_right 0 0 0 7 (69685450903131) true).map Grid.toRows)
private def box27938_8_gram3_right : Option (Grid 12) := box27938_8_gram3_rightRows.map Grid.ofRows
private theorem box27938_8_gram3_right_eq : splitChild? row27938Orientation.signs box27938_8_gram1_right 0 0 0 7 (69685450903131) true = box27938_8_gram3_right := by decide +kernel

private def box27938_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_8_gram3_left.bind (run row27938Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27938_8_gram4_run0 : Option (Grid 12) := box27938_8_gram4_run0Rows.map Grid.ofRows
private theorem box27938_8_gram4_run0_eq : (box27938_8_gram3_left.bind (run row27938Orientation.signs 2 0x73207310)) = box27938_8_gram4_run0 := by decide +kernel

private theorem box27938_8_gram4_run : box27938_8_gram3_left.bind (run row27938Orientation.signs 2 0x73207310) = box27938_8_gram4_run0 :=
  box27938_8_gram4_run0_eq

def box27938_8_gram4 : Tree 12 := .close 2 0x73207310
private theorem box27938_8_gram4_checked : box27938_8_gram4.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box27938_8_gram4_run (by decide +kernel)

private def box27938_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_8_gram3_right.bind (run row27938Orientation.signs 1 0x7690))).map Grid.toRows)
private def box27938_8_gram5_run0 : Option (Grid 12) := box27938_8_gram5_run0Rows.map Grid.ofRows
private theorem box27938_8_gram5_run0_eq : (box27938_8_gram3_right.bind (run row27938Orientation.signs 1 0x7690)) = box27938_8_gram5_run0 := by decide +kernel

private theorem box27938_8_gram5_run : box27938_8_gram3_right.bind (run row27938Orientation.signs 1 0x7690) = box27938_8_gram5_run0 :=
  box27938_8_gram5_run0_eq

private def box27938_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram5_run0 0 0 1 7 (-54416141401602) false).map Grid.toRows)
private def box27938_8_gram5_left : Option (Grid 12) := box27938_8_gram5_leftRows.map Grid.ofRows
private theorem box27938_8_gram5_left_eq : splitChild? row27938Orientation.signs box27938_8_gram5_run0 0 0 1 7 (-54416141401602) false = box27938_8_gram5_left := by decide +kernel

private def box27938_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram5_run0 0 0 1 7 (-54416141401602) true).map Grid.toRows)
private def box27938_8_gram5_right : Option (Grid 12) := box27938_8_gram5_rightRows.map Grid.ofRows
private theorem box27938_8_gram5_right_eq : splitChild? row27938Orientation.signs box27938_8_gram5_run0 0 0 1 7 (-54416141401602) true = box27938_8_gram5_right := by decide +kernel

private def box27938_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_8_gram5_left.bind (run row27938Orientation.signs 9 0x76a176316320321061a721a7a284a1748471))).map Grid.toRows)
private def box27938_8_gram6_run0 : Option (Grid 12) := box27938_8_gram6_run0Rows.map Grid.ofRows
private theorem box27938_8_gram6_run0_eq : (box27938_8_gram5_left.bind (run row27938Orientation.signs 9 0x76a176316320321061a721a7a284a1748471)) = box27938_8_gram6_run0 := by decide +kernel

private theorem box27938_8_gram6_run : box27938_8_gram5_left.bind (run row27938Orientation.signs 9 0x76a176316320321061a721a7a284a1748471) = box27938_8_gram6_run0 :=
  box27938_8_gram6_run0_eq

def box27938_8_gram6 : Tree 12 := .close 9 0x76a176316320321061a721a7a284a1748471
private theorem box27938_8_gram6_checked : box27938_8_gram6.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27938_8_gram6_run (by decide +kernel)

private def box27938_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_8_gram5_right.bind (run row27938Orientation.signs 7 0x6043437243626342637143717310))).map Grid.toRows)
private def box27938_8_gram7_run0 : Option (Grid 12) := box27938_8_gram7_run0Rows.map Grid.ofRows
private theorem box27938_8_gram7_run0_eq : (box27938_8_gram5_right.bind (run row27938Orientation.signs 7 0x6043437243626342637143717310)) = box27938_8_gram7_run0 := by decide +kernel

private theorem box27938_8_gram7_run : box27938_8_gram5_right.bind (run row27938Orientation.signs 7 0x6043437243626342637143717310) = box27938_8_gram7_run0 :=
  box27938_8_gram7_run0_eq

def box27938_8_gram7 : Tree 12 := .close 7 0x6043437243626342637143717310
private theorem box27938_8_gram7_checked : box27938_8_gram7.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box27938_8_gram7_run (by decide +kernel)

def box27938_8_gram5 : Tree 12 := .split 1 0x7690 1 7 (-54416141401602) box27938_8_gram6 box27938_8_gram7
private theorem box27938_8_gram5_checked : box27938_8_gram5.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27938_8_gram5_run box27938_8_gram5_left_eq box27938_8_gram5_right_eq box27938_8_gram6_checked box27938_8_gram7_checked

def box27938_8_gram3 : Tree 12 := .split 0 0x0 0 7 (69685450903131) box27938_8_gram4 box27938_8_gram5
private theorem box27938_8_gram3_checked : box27938_8_gram3.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27938_8_gram3_run box27938_8_gram3_left_eq box27938_8_gram3_right_eq box27938_8_gram4_checked box27938_8_gram5_checked

def box27938_8_gram1 : Tree 12 := .split 3 0x631076906120 1 7 (-84426563938953) box27938_8_gram2 box27938_8_gram3
private theorem box27938_8_gram1_checked : box27938_8_gram1.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27938_8_gram1_run box27938_8_gram1_left_eq box27938_8_gram1_right_eq box27938_8_gram2_checked box27938_8_gram3_checked

private theorem box27938_8_gram8_run : box27938_8_gram0_right.bind (run row27938Orientation.signs 0 0x0) = box27938_8_gram0_right :=
  run_from_zero row27938Orientation.signs 0 box27938_8_gram0_right

private def box27938_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram0_right 0 0 1 7 (-76265646677541) false).map Grid.toRows)
private def box27938_8_gram8_left : Option (Grid 12) := box27938_8_gram8_leftRows.map Grid.ofRows
private theorem box27938_8_gram8_left_eq : splitChild? row27938Orientation.signs box27938_8_gram0_right 0 0 1 7 (-76265646677541) false = box27938_8_gram8_left := by decide +kernel

private def box27938_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram0_right 0 0 1 7 (-76265646677541) true).map Grid.toRows)
private def box27938_8_gram8_right : Option (Grid 12) := box27938_8_gram8_rightRows.map Grid.ofRows
private theorem box27938_8_gram8_right_eq : splitChild? row27938Orientation.signs box27938_8_gram0_right 0 0 1 7 (-76265646677541) true = box27938_8_gram8_right := by decide +kernel

private def box27938_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_8_gram8_left.bind (run row27938Orientation.signs 10 0x60a990a6a072a281a0717031731071a4a1748271))).map Grid.toRows)
private def box27938_8_gram9_run0 : Option (Grid 12) := box27938_8_gram9_run0Rows.map Grid.ofRows
private theorem box27938_8_gram9_run0_eq : (box27938_8_gram8_left.bind (run row27938Orientation.signs 10 0x60a990a6a072a281a0717031731071a4a1748271)) = box27938_8_gram9_run0 := by decide +kernel

private theorem box27938_8_gram9_run : box27938_8_gram8_left.bind (run row27938Orientation.signs 10 0x60a990a6a072a281a0717031731071a4a1748271) = box27938_8_gram9_run0 :=
  box27938_8_gram9_run0_eq

def box27938_8_gram9 : Tree 12 := .close 10 0x60a990a6a072a281a0717031731071a4a1748271
private theorem box27938_8_gram9_checked : box27938_8_gram9.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27938_8_gram9_run (by decide +kernel)

private def box27938_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_8_gram8_right.bind (run row27938Orientation.signs 3 0x92a6a281a174))).map Grid.toRows)
private def box27938_8_gram10_run0 : Option (Grid 12) := box27938_8_gram10_run0Rows.map Grid.ofRows
private theorem box27938_8_gram10_run0_eq : (box27938_8_gram8_right.bind (run row27938Orientation.signs 3 0x92a6a281a174)) = box27938_8_gram10_run0 := by decide +kernel

private theorem box27938_8_gram10_run : box27938_8_gram8_right.bind (run row27938Orientation.signs 3 0x92a6a281a174) = box27938_8_gram10_run0 :=
  box27938_8_gram10_run0_eq

private def box27938_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram10_run0 0 0 0 7 (160244914980893) false).map Grid.toRows)
private def box27938_8_gram10_left : Option (Grid 12) := box27938_8_gram10_leftRows.map Grid.ofRows
private theorem box27938_8_gram10_left_eq : splitChild? row27938Orientation.signs box27938_8_gram10_run0 0 0 0 7 (160244914980893) false = box27938_8_gram10_left := by decide +kernel

private def box27938_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram10_run0 0 0 0 7 (160244914980893) true).map Grid.toRows)
private def box27938_8_gram10_right : Option (Grid 12) := box27938_8_gram10_rightRows.map Grid.ofRows
private theorem box27938_8_gram10_right_eq : splitChild? row27938Orientation.signs box27938_8_gram10_run0 0 0 0 7 (160244914980893) true = box27938_8_gram10_right := by decide +kernel

private def box27938_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_8_gram10_left.bind (run row27938Orientation.signs 23 0x7631762176902160213097206310321061a792a6a294a17460727162769092709460926021609640612060727690))).map Grid.toRows)
private def box27938_8_gram11_run0 : Option (Grid 12) := box27938_8_gram11_run0Rows.map Grid.ofRows
private theorem box27938_8_gram11_run0_eq : (box27938_8_gram10_left.bind (run row27938Orientation.signs 23 0x7631762176902160213097206310321061a792a6a294a17460727162769092709460926021609640612060727690)) = box27938_8_gram11_run0 := by decide +kernel

private theorem box27938_8_gram11_run : box27938_8_gram10_left.bind (run row27938Orientation.signs 23 0x7631762176902160213097206310321061a792a6a294a17460727162769092709460926021609640612060727690) = box27938_8_gram11_run0 :=
  box27938_8_gram11_run0_eq

def box27938_8_gram11 : Tree 12 := .close 23 0x7631762176902160213097206310321061a792a6a294a17460727162769092709460926021609640612060727690
private theorem box27938_8_gram11_checked : box27938_8_gram11.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27938_8_gram11_run (by decide +kernel)

private theorem box27938_8_gram12_run : box27938_8_gram10_right.bind (run row27938Orientation.signs 0 0x0) = box27938_8_gram10_right :=
  run_from_zero row27938Orientation.signs 0 box27938_8_gram10_right

private def box27938_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram10_right 0 0 1 7 (-50263510645413) false).map Grid.toRows)
private def box27938_8_gram12_left : Option (Grid 12) := box27938_8_gram12_leftRows.map Grid.ofRows
private theorem box27938_8_gram12_left_eq : splitChild? row27938Orientation.signs box27938_8_gram10_right 0 0 1 7 (-50263510645413) false = box27938_8_gram12_left := by decide +kernel

private def box27938_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_8_gram10_right 0 0 1 7 (-50263510645413) true).map Grid.toRows)
private def box27938_8_gram12_right : Option (Grid 12) := box27938_8_gram12_rightRows.map Grid.ofRows
private theorem box27938_8_gram12_right_eq : splitChild? row27938Orientation.signs box27938_8_gram10_right 0 0 1 7 (-50263510645413) true = box27938_8_gram12_right := by decide +kernel

private def box27938_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_8_gram12_left.bind (run row27938Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27938_8_gram13_run0 : Option (Grid 12) := box27938_8_gram13_run0Rows.map Grid.ofRows
private theorem box27938_8_gram13_run0_eq : (box27938_8_gram12_left.bind (run row27938Orientation.signs 1 0x7210)) = box27938_8_gram13_run0 := by decide +kernel

private theorem box27938_8_gram13_run : box27938_8_gram12_left.bind (run row27938Orientation.signs 1 0x7210) = box27938_8_gram13_run0 :=
  box27938_8_gram13_run0_eq

def box27938_8_gram13 : Tree 12 := .close 1 0x7210
private theorem box27938_8_gram13_checked : box27938_8_gram13.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27938_8_gram13_run (by decide +kernel)

private def box27938_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_8_gram12_right.bind (run row27938Orientation.signs 11 0x1074709292409230321021a792a6a174a28182714071))).map Grid.toRows)
private def box27938_8_gram14_run0 : Option (Grid 12) := box27938_8_gram14_run0Rows.map Grid.ofRows
private theorem box27938_8_gram14_run0_eq : (box27938_8_gram12_right.bind (run row27938Orientation.signs 11 0x1074709292409230321021a792a6a174a28182714071)) = box27938_8_gram14_run0 := by decide +kernel

private theorem box27938_8_gram14_run : box27938_8_gram12_right.bind (run row27938Orientation.signs 11 0x1074709292409230321021a792a6a174a28182714071) = box27938_8_gram14_run0 :=
  box27938_8_gram14_run0_eq

def box27938_8_gram14 : Tree 12 := .close 11 0x1074709292409230321021a792a6a174a28182714071
private theorem box27938_8_gram14_checked : box27938_8_gram14.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box27938_8_gram14_run (by decide +kernel)

def box27938_8_gram12 : Tree 12 := .split 0 0x0 1 7 (-50263510645413) box27938_8_gram13 box27938_8_gram14
private theorem box27938_8_gram12_checked : box27938_8_gram12.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box27938_8_gram12_run box27938_8_gram12_left_eq box27938_8_gram12_right_eq box27938_8_gram13_checked box27938_8_gram14_checked

def box27938_8_gram10 : Tree 12 := .split 3 0x92a6a281a174 0 7 (160244914980893) box27938_8_gram11 box27938_8_gram12
private theorem box27938_8_gram10_checked : box27938_8_gram10.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27938_8_gram10_run box27938_8_gram10_left_eq box27938_8_gram10_right_eq box27938_8_gram11_checked box27938_8_gram12_checked

def box27938_8_gram8 : Tree 12 := .split 0 0x0 1 7 (-76265646677541) box27938_8_gram9 box27938_8_gram10
private theorem box27938_8_gram8_checked : box27938_8_gram8.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27938_8_gram8_run box27938_8_gram8_left_eq box27938_8_gram8_right_eq box27938_8_gram9_checked box27938_8_gram10_checked

def box27938_8_gram0 : Tree 12 := .split 14 0x96402130321021303210946096402130321071842160213076426042 0 7 (114965182942012) box27938_8_gram1 box27938_8_gram8
private theorem box27938_8_gram0_checked : box27938_8_gram0.checkToFrom row27938Orientation.signs (fun _ => false) box27938_8_start = true :=
  Tree.checkToFrom_split_eq box27938_8_gram0_run box27938_8_gram0_left_eq box27938_8_gram0_right_eq box27938_8_gram1_checked box27938_8_gram8_checked

def box27938_8 : CoherenceTree 12 := .box box27938_8_gram0

theorem box27938_8_checked : box27938_8.withAngles row27938Pattern row27938Orientation.signs row27938Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27938Pattern) (s := row27938Orientation.signs) (cuts := row27938Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27938_8_gram0)
    box27938_8_start_eq box27938_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
