module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30316 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30316_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30316Pattern row30316Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30316_6_start : Option (Grid 12) := box30316_6_startRows.map Grid.ofRows
private theorem box30316_6_start_eq : (some (angleStart row30316Pattern row30316Cuts (206004498580110, 206373934487043))) = box30316_6_start := by decide +kernel

private def box30316_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_start.bind (run row30316Orientation.signs 19 0x53a885a686b5ba65b265a26585ba65ba85a686b5ba6565baa3b8b4a8ba6565ba61a5ba6565a2))).map Grid.toRows)
private def box30316_6_gram0_run0 : Option (Grid 12) := box30316_6_gram0_run0Rows.map Grid.ofRows
private theorem box30316_6_gram0_run0_eq : (box30316_6_start.bind (run row30316Orientation.signs 19 0x53a885a686b5ba65b265a26585ba65ba85a686b5ba6565baa3b8b4a8ba6565ba61a5ba6565a2)) = box30316_6_gram0_run0 := by decide +kernel

private theorem box30316_6_gram0_run : box30316_6_start.bind (run row30316Orientation.signs 19 0x53a885a686b5ba65b265a26585ba65ba85a686b5ba6565baa3b8b4a8ba6565ba61a5ba6565a2) = box30316_6_gram0_run0 :=
  box30316_6_gram0_run0_eq

private def box30316_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram0_run0 0 0 8 9 (111150425799842) false).map Grid.toRows)
private def box30316_6_gram0_left : Option (Grid 12) := box30316_6_gram0_leftRows.map Grid.ofRows
private theorem box30316_6_gram0_left_eq : splitChild? row30316Orientation.signs box30316_6_gram0_run0 0 0 8 9 (111150425799842) false = box30316_6_gram0_left := by decide +kernel

private def box30316_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram0_run0 0 0 8 9 (111150425799842) true).map Grid.toRows)
private def box30316_6_gram0_right : Option (Grid 12) := box30316_6_gram0_rightRows.map Grid.ofRows
private theorem box30316_6_gram0_right_eq : splitChild? row30316Orientation.signs box30316_6_gram0_run0 0 0 8 9 (111150425799842) true = box30316_6_gram0_right := by decide +kernel

private def box30316_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram0_left.bind (run row30316Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30316_6_gram1_run0 : Option (Grid 12) := box30316_6_gram1_run0Rows.map Grid.ofRows
private theorem box30316_6_gram1_run0_eq : (box30316_6_gram0_left.bind (run row30316Orientation.signs 1 0xb498)) = box30316_6_gram1_run0 := by decide +kernel

private theorem box30316_6_gram1_run : box30316_6_gram0_left.bind (run row30316Orientation.signs 1 0xb498) = box30316_6_gram1_run0 :=
  box30316_6_gram1_run0_eq

private def box30316_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram1_run0 0 0 9 10 (118098057414727) false).map Grid.toRows)
private def box30316_6_gram1_left : Option (Grid 12) := box30316_6_gram1_leftRows.map Grid.ofRows
private theorem box30316_6_gram1_left_eq : splitChild? row30316Orientation.signs box30316_6_gram1_run0 0 0 9 10 (118098057414727) false = box30316_6_gram1_left := by decide +kernel

private def box30316_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram1_run0 0 0 9 10 (118098057414727) true).map Grid.toRows)
private def box30316_6_gram1_right : Option (Grid 12) := box30316_6_gram1_rightRows.map Grid.ofRows
private theorem box30316_6_gram1_right_eq : splitChild? row30316Orientation.signs box30316_6_gram1_run0 0 0 9 10 (118098057414727) true = box30316_6_gram1_right := by decide +kernel

private def box30316_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram1_left.bind (run row30316Orientation.signs 18 0xa392321031ba21a991a2a392a972321031ba63a921a996a796a592a5a295b1a4b19491a2))).map Grid.toRows)
private def box30316_6_gram2_run0 : Option (Grid 12) := box30316_6_gram2_run0Rows.map Grid.ofRows
private theorem box30316_6_gram2_run0_eq : (box30316_6_gram1_left.bind (run row30316Orientation.signs 18 0xa392321031ba21a991a2a392a972321031ba63a921a996a796a592a5a295b1a4b19491a2)) = box30316_6_gram2_run0 := by decide +kernel

private theorem box30316_6_gram2_run : box30316_6_gram1_left.bind (run row30316Orientation.signs 18 0xa392321031ba21a991a2a392a972321031ba63a921a996a796a592a5a295b1a4b19491a2) = box30316_6_gram2_run0 :=
  box30316_6_gram2_run0_eq

private def box30316_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram2_run0 0 0 8 9 (65607266942910) false).map Grid.toRows)
private def box30316_6_gram2_left : Option (Grid 12) := box30316_6_gram2_leftRows.map Grid.ofRows
private theorem box30316_6_gram2_left_eq : splitChild? row30316Orientation.signs box30316_6_gram2_run0 0 0 8 9 (65607266942910) false = box30316_6_gram2_left := by decide +kernel

private def box30316_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram2_run0 0 0 8 9 (65607266942910) true).map Grid.toRows)
private def box30316_6_gram2_right : Option (Grid 12) := box30316_6_gram2_rightRows.map Grid.ofRows
private theorem box30316_6_gram2_right_eq : splitChild? row30316Orientation.signs box30316_6_gram2_run0 0 0 8 9 (65607266942910) true = box30316_6_gram2_right := by decide +kernel

private def box30316_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram2_left.bind (run row30316Orientation.signs 13 0x321031ba32a993a8a39893a798b4a983a392312093a8b498a983))).map Grid.toRows)
private def box30316_6_gram3_run0 : Option (Grid 12) := box30316_6_gram3_run0Rows.map Grid.ofRows
private theorem box30316_6_gram3_run0_eq : (box30316_6_gram2_left.bind (run row30316Orientation.signs 13 0x321031ba32a993a8a39893a798b4a983a392312093a8b498a983)) = box30316_6_gram3_run0 := by decide +kernel

private theorem box30316_6_gram3_run : box30316_6_gram2_left.bind (run row30316Orientation.signs 13 0x321031ba32a993a8a39893a798b4a983a392312093a8b498a983) = box30316_6_gram3_run0 :=
  box30316_6_gram3_run0_eq

def box30316_6_gram3 : Tree 12 := .close 13 0x321031ba32a993a8a39893a798b4a983a392312093a8b498a983
private theorem box30316_6_gram3_checked : box30316_6_gram3.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box30316_6_gram3_run (by decide +kernel)

private def box30316_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram2_right.bind (run row30316Orientation.signs 2 0x61206032))).map Grid.toRows)
private def box30316_6_gram4_run0 : Option (Grid 12) := box30316_6_gram4_run0Rows.map Grid.ofRows
private theorem box30316_6_gram4_run0_eq : (box30316_6_gram2_right.bind (run row30316Orientation.signs 2 0x61206032)) = box30316_6_gram4_run0 := by decide +kernel

private theorem box30316_6_gram4_run : box30316_6_gram2_right.bind (run row30316Orientation.signs 2 0x61206032) = box30316_6_gram4_run0 :=
  box30316_6_gram4_run0_eq

private def box30316_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram4_run0 0 0 9 10 (84791743781277) false).map Grid.toRows)
private def box30316_6_gram4_left : Option (Grid 12) := box30316_6_gram4_leftRows.map Grid.ofRows
private theorem box30316_6_gram4_left_eq : splitChild? row30316Orientation.signs box30316_6_gram4_run0 0 0 9 10 (84791743781277) false = box30316_6_gram4_left := by decide +kernel

private def box30316_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram4_run0 0 0 9 10 (84791743781277) true).map Grid.toRows)
private def box30316_6_gram4_right : Option (Grid 12) := box30316_6_gram4_rightRows.map Grid.ofRows
private theorem box30316_6_gram4_right_eq : splitChild? row30316Orientation.signs box30316_6_gram4_run0 0 0 9 10 (84791743781277) true = box30316_6_gram4_right := by decide +kernel

private def box30316_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram4_left.bind (run row30316Orientation.signs 3 0xa19696a591a4))).map Grid.toRows)
private def box30316_6_gram5_run0 : Option (Grid 12) := box30316_6_gram5_run0Rows.map Grid.ofRows
private theorem box30316_6_gram5_run0_eq : (box30316_6_gram4_left.bind (run row30316Orientation.signs 3 0xa19696a591a4)) = box30316_6_gram5_run0 := by decide +kernel

private theorem box30316_6_gram5_run : box30316_6_gram4_left.bind (run row30316Orientation.signs 3 0xa19696a591a4) = box30316_6_gram5_run0 :=
  box30316_6_gram5_run0_eq

def box30316_6_gram5 : Tree 12 := .close 3 0xa19696a591a4
private theorem box30316_6_gram5_checked : box30316_6_gram5.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box30316_6_gram5_run (by decide +kernel)

private def box30316_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram4_right.bind (run row30316Orientation.signs 32 0x432121303120321042a932a931a8a19592a4819421b3a29391a2439242a1425121303120321042ba32a921a931a854a793a7429772a5a1958194a293b1a291a2a392b2a12130321031ba75a932a921a993a7a293a392))).map Grid.toRows)
private def box30316_6_gram6_run0 : Option (Grid 12) := box30316_6_gram6_run0Rows.map Grid.ofRows
private theorem box30316_6_gram6_run0_eq : (box30316_6_gram4_right.bind (run row30316Orientation.signs 32 0x432121303120321042a932a931a8a19592a4819421b3a29391a2439242a1425121303120321042ba32a921a931a854a793a7429772a5a1958194a293b1a291a2a392b2a12130321031ba75a932a921a993a7a293a392)) = box30316_6_gram6_run0 := by decide +kernel

private def box30316_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram6_run0.bind (run row30316Orientation.signs 11 0x432121303120321042a932a931a8a19592a4819421b3))).map Grid.toRows)
private def box30316_6_gram6_run32 : Option (Grid 12) := box30316_6_gram6_run32Rows.map Grid.ofRows
private theorem box30316_6_gram6_run32_eq : (box30316_6_gram6_run0.bind (run row30316Orientation.signs 11 0x432121303120321042a932a931a8a19592a4819421b3)) = box30316_6_gram6_run32 := by decide +kernel

private theorem box30316_6_gram6_run : box30316_6_gram4_right.bind (run row30316Orientation.signs 43 0x432121303120321042a932a931a8a19592a4819421b3a29391a2439242a1425121303120321042ba32a921a931a854a793a7429772a5a1958194a293b1a291a2a392b2a12130321031ba75a932a921a993a7a293a392) = box30316_6_gram6_run32 :=
  run_from_eq row30316Orientation.signs 32 11 0x432121303120321042a932a931a8a19592a4819421b3a29391a2439242a1425121303120321042ba32a921a931a854a793a7429772a5a1958194a293b1a291a2a392b2a12130321031ba75a932a921a993a7a293a392 box30316_6_gram6_run0_eq (box30316_6_gram6_run32_eq)

def box30316_6_gram6 : Tree 12 := .close 43 0x432121303120321042a932a931a8a19592a4819421b3a29391a2439242a1425121303120321042ba32a921a931a854a793a7429772a5a1958194a293b1a291a2a392b2a12130321031ba75a932a921a993a7a293a392
private theorem box30316_6_gram6_checked : box30316_6_gram6.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box30316_6_gram6_run (by decide +kernel)

def box30316_6_gram4 : Tree 12 := .split 2 0x61206032 9 10 (84791743781277) box30316_6_gram5 box30316_6_gram6
private theorem box30316_6_gram4_checked : box30316_6_gram4.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30316_6_gram4_run box30316_6_gram4_left_eq box30316_6_gram4_right_eq box30316_6_gram5_checked box30316_6_gram6_checked

def box30316_6_gram2 : Tree 12 := .split 18 0xa392321031ba21a991a2a392a972321031ba63a921a996a796a592a5a295b1a4b19491a2 8 9 (65607266942910) box30316_6_gram3 box30316_6_gram4
private theorem box30316_6_gram2_checked : box30316_6_gram2.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30316_6_gram2_run box30316_6_gram2_left_eq box30316_6_gram2_right_eq box30316_6_gram3_checked box30316_6_gram4_checked

private def box30316_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram1_right.bind (run row30316Orientation.signs 2 0xb19491a4))).map Grid.toRows)
private def box30316_6_gram7_run0 : Option (Grid 12) := box30316_6_gram7_run0Rows.map Grid.ofRows
private theorem box30316_6_gram7_run0_eq : (box30316_6_gram1_right.bind (run row30316Orientation.signs 2 0xb19491a4)) = box30316_6_gram7_run0 := by decide +kernel

private theorem box30316_6_gram7_run : box30316_6_gram1_right.bind (run row30316Orientation.signs 2 0xb19491a4) = box30316_6_gram7_run0 :=
  box30316_6_gram7_run0_eq

private def box30316_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram7_run0 0 0 8 9 (65607266942910) false).map Grid.toRows)
private def box30316_6_gram7_left : Option (Grid 12) := box30316_6_gram7_leftRows.map Grid.ofRows
private theorem box30316_6_gram7_left_eq : splitChild? row30316Orientation.signs box30316_6_gram7_run0 0 0 8 9 (65607266942910) false = box30316_6_gram7_left := by decide +kernel

private def box30316_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram7_run0 0 0 8 9 (65607266942910) true).map Grid.toRows)
private def box30316_6_gram7_right : Option (Grid 12) := box30316_6_gram7_rightRows.map Grid.ofRows
private theorem box30316_6_gram7_right_eq : splitChild? row30316Orientation.signs box30316_6_gram7_run0 0 0 8 9 (65607266942910) true = box30316_6_gram7_right := by decide +kernel

private def box30316_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram7_left.bind (run row30316Orientation.signs 5 0xb49898b4b49898b4b498))).map Grid.toRows)
private def box30316_6_gram8_run0 : Option (Grid 12) := box30316_6_gram8_run0Rows.map Grid.ofRows
private theorem box30316_6_gram8_run0_eq : (box30316_6_gram7_left.bind (run row30316Orientation.signs 5 0xb49898b4b49898b4b498)) = box30316_6_gram8_run0 := by decide +kernel

private theorem box30316_6_gram8_run : box30316_6_gram7_left.bind (run row30316Orientation.signs 5 0xb49898b4b49898b4b498) = box30316_6_gram8_run0 :=
  box30316_6_gram8_run0_eq

def box30316_6_gram8 : Tree 12 := .close 5 0xb49898b4b49898b4b498
private theorem box30316_6_gram8_checked : box30316_6_gram8.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box30316_6_gram8_run (by decide +kernel)

private theorem box30316_6_gram9_run : box30316_6_gram7_right.bind (run row30316Orientation.signs 0 0x0) = box30316_6_gram7_right :=
  run_from_zero row30316Orientation.signs 0 box30316_6_gram7_right

private def box30316_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram7_right 0 0 9 10 (147312753867551) false).map Grid.toRows)
private def box30316_6_gram9_left : Option (Grid 12) := box30316_6_gram9_leftRows.map Grid.ofRows
private theorem box30316_6_gram9_left_eq : splitChild? row30316Orientation.signs box30316_6_gram7_right 0 0 9 10 (147312753867551) false = box30316_6_gram9_left := by decide +kernel

private def box30316_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram7_right 0 0 9 10 (147312753867551) true).map Grid.toRows)
private def box30316_6_gram9_right : Option (Grid 12) := box30316_6_gram9_rightRows.map Grid.ofRows
private theorem box30316_6_gram9_right_eq : splitChild? row30316Orientation.signs box30316_6_gram7_right 0 0 9 10 (147312753867551) true = box30316_6_gram9_right := by decide +kernel

private def box30316_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram9_left.bind (run row30316Orientation.signs 3 0x53a775a992a5))).map Grid.toRows)
private def box30316_6_gram10_run0 : Option (Grid 12) := box30316_6_gram10_run0Rows.map Grid.ofRows
private theorem box30316_6_gram10_run0_eq : (box30316_6_gram9_left.bind (run row30316Orientation.signs 3 0x53a775a992a5)) = box30316_6_gram10_run0 := by decide +kernel

private theorem box30316_6_gram10_run : box30316_6_gram9_left.bind (run row30316Orientation.signs 3 0x53a775a992a5) = box30316_6_gram10_run0 :=
  box30316_6_gram10_run0_eq

private def box30316_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram10_run0 0 0 8 9 (88378846371376) false).map Grid.toRows)
private def box30316_6_gram10_left : Option (Grid 12) := box30316_6_gram10_leftRows.map Grid.ofRows
private theorem box30316_6_gram10_left_eq : splitChild? row30316Orientation.signs box30316_6_gram10_run0 0 0 8 9 (88378846371376) false = box30316_6_gram10_left := by decide +kernel

private def box30316_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram10_run0 0 0 8 9 (88378846371376) true).map Grid.toRows)
private def box30316_6_gram10_right : Option (Grid 12) := box30316_6_gram10_rightRows.map Grid.ofRows
private theorem box30316_6_gram10_right_eq : splitChild? row30316Orientation.signs box30316_6_gram10_run0 0 0 8 9 (88378846371376) true = box30316_6_gram10_right := by decide +kernel

private def box30316_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram10_left.bind (run row30316Orientation.signs 32 0x31ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab398a195b1a4b293a29391a2321031ba21ba93a7a195b293a29391a2a392321031ba21bab39893a7b293a293a392321031ba21bab39893a7b1a4b293a293a392321031ba21bab498539893a7b1a4))).map Grid.toRows)
private def box30316_6_gram11_run0 : Option (Grid 12) := box30316_6_gram11_run0Rows.map Grid.ofRows
private theorem box30316_6_gram11_run0_eq : (box30316_6_gram10_left.bind (run row30316Orientation.signs 32 0x31ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab398a195b1a4b293a29391a2321031ba21ba93a7a195b293a29391a2a392321031ba21bab39893a7b293a293a392321031ba21bab39893a7b1a4b293a293a392321031ba21bab498539893a7b1a4)) = box30316_6_gram11_run0 := by decide +kernel

private def box30316_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram11_run0.bind (run row30316Orientation.signs 32 0x31ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab398a195b1a4b293a29391a23210))).map Grid.toRows)
private def box30316_6_gram11_run32 : Option (Grid 12) := box30316_6_gram11_run32Rows.map Grid.ofRows
private theorem box30316_6_gram11_run32_eq : (box30316_6_gram11_run0.bind (run row30316Orientation.signs 32 0x31ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab398a195b1a4b293a29391a23210)) = box30316_6_gram11_run32 := by decide +kernel

private def box30316_6_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram11_run32.bind (run row30316Orientation.signs 32 0x31ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392))).map Grid.toRows)
private def box30316_6_gram11_run64 : Option (Grid 12) := box30316_6_gram11_run64Rows.map Grid.ofRows
private theorem box30316_6_gram11_run64_eq : (box30316_6_gram11_run32.bind (run row30316Orientation.signs 32 0x31ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392)) = box30316_6_gram11_run64 := by decide +kernel

private def box30316_6_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram11_run64.bind (run row30316Orientation.signs 32 0x31ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265))).map Grid.toRows)
private def box30316_6_gram11_run96 : Option (Grid 12) := box30316_6_gram11_run96Rows.map Grid.ofRows
private theorem box30316_6_gram11_run96_eq : (box30316_6_gram11_run64.bind (run row30316Orientation.signs 32 0x31ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265)) = box30316_6_gram11_run96 := by decide +kernel

private theorem box30316_6_gram11_run : box30316_6_gram10_left.bind (run row30316Orientation.signs 128 0x31ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab398a195b1a4b293a29391a2321031ba21ba93a7a195b293a29391a2a392321031ba21bab39893a7b293a293a392321031ba21bab39893a7b1a4b293a293a392321031ba21bab498539893a7b1a4) = box30316_6_gram11_run96 :=
  run_from_eq row30316Orientation.signs 32 96 0x31ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab398a195b1a4b293a29391a2321031ba21ba93a7a195b293a29391a2a392321031ba21bab39893a7b293a293a392321031ba21bab39893a7b1a4b293a293a392321031ba21bab498539893a7b1a4 box30316_6_gram11_run0_eq (run_from_eq row30316Orientation.signs 32 64 0x31ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab398a195b1a4b293a29391a23210 box30316_6_gram11_run32_eq (run_from_eq row30316Orientation.signs 32 32 0x31ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392 box30316_6_gram11_run64_eq (box30316_6_gram11_run96_eq)))

private def box30316_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram11_run96 0 0 9 10 (132705405641139) false).map Grid.toRows)
private def box30316_6_gram11_left : Option (Grid 12) := box30316_6_gram11_leftRows.map Grid.ofRows
private theorem box30316_6_gram11_left_eq : splitChild? row30316Orientation.signs box30316_6_gram11_run96 0 0 9 10 (132705405641139) false = box30316_6_gram11_left := by decide +kernel

private def box30316_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_6_gram11_run96 0 0 9 10 (132705405641139) true).map Grid.toRows)
private def box30316_6_gram11_right : Option (Grid 12) := box30316_6_gram11_rightRows.map Grid.ofRows
private theorem box30316_6_gram11_right_eq : splitChild? row30316Orientation.signs box30316_6_gram11_run96 0 0 9 10 (132705405641139) true = box30316_6_gram11_right := by decide +kernel

private def box30316_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram11_left.bind (run row30316Orientation.signs 32 0xba3232b1b32121303120321021ba32a9b39893a731b592a5a195b265b1a4b593a293b1a291a2a392b2a121303120321031ba53a932a921a9b39893a792a5a195b265b1a4b593a293b1a291a2a39231203210))).map Grid.toRows)
private def box30316_6_gram12_run0 : Option (Grid 12) := box30316_6_gram12_run0Rows.map Grid.ofRows
private theorem box30316_6_gram12_run0_eq : (box30316_6_gram11_left.bind (run row30316Orientation.signs 32 0xba3232b1b32121303120321021ba32a9b39893a731b592a5a195b265b1a4b593a293b1a291a2a392b2a121303120321031ba53a932a921a9b39893a792a5a195b265b1a4b593a293b1a291a2a39231203210)) = box30316_6_gram12_run0 := by decide +kernel

private def box30316_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram12_run0.bind (run row30316Orientation.signs 9 0xba3232b1b32121303120321021ba32a9b398))).map Grid.toRows)
private def box30316_6_gram12_run32 : Option (Grid 12) := box30316_6_gram12_run32Rows.map Grid.ofRows
private theorem box30316_6_gram12_run32_eq : (box30316_6_gram12_run0.bind (run row30316Orientation.signs 9 0xba3232b1b32121303120321021ba32a9b398)) = box30316_6_gram12_run32 := by decide +kernel

private theorem box30316_6_gram12_run : box30316_6_gram11_left.bind (run row30316Orientation.signs 41 0xba3232b1b32121303120321021ba32a9b39893a731b592a5a195b265b1a4b593a293b1a291a2a392b2a121303120321031ba53a932a921a9b39893a792a5a195b265b1a4b593a293b1a291a2a39231203210) = box30316_6_gram12_run32 :=
  run_from_eq row30316Orientation.signs 32 9 0xba3232b1b32121303120321021ba32a9b39893a731b592a5a195b265b1a4b593a293b1a291a2a392b2a121303120321031ba53a932a921a9b39893a792a5a195b265b1a4b593a293b1a291a2a39231203210 box30316_6_gram12_run0_eq (box30316_6_gram12_run32_eq)

def box30316_6_gram12 : Tree 12 := .close 41 0xba3232b1b32121303120321021ba32a9b39893a731b592a5a195b265b1a4b593a293b1a291a2a392b2a121303120321031ba53a932a921a9b39893a792a5a195b265b1a4b593a293b1a291a2a39231203210
private theorem box30316_6_gram12_checked : box30316_6_gram12.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box30316_6_gram12_run (by decide +kernel)

private def box30316_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram11_right.bind (run row30316Orientation.signs 32 0x6130632031206310321063ba61ba31ba21baa697a195b265b1a4b593a293b1a291a26152603221303120321096ba65ba63ba31ba21baba98a39893a7a19591a4))).map Grid.toRows)
private def box30316_6_gram13_run0 : Option (Grid 12) := box30316_6_gram13_run0Rows.map Grid.ofRows
private theorem box30316_6_gram13_run0_eq : (box30316_6_gram11_right.bind (run row30316Orientation.signs 32 0x6130632031206310321063ba61ba31ba21baa697a195b265b1a4b593a293b1a291a26152603221303120321096ba65ba63ba31ba21baba98a39893a7a19591a4)) = box30316_6_gram13_run0 := by decide +kernel

private theorem box30316_6_gram13_run : box30316_6_gram11_right.bind (run row30316Orientation.signs 32 0x6130632031206310321063ba61ba31ba21baa697a195b265b1a4b593a293b1a291a26152603221303120321096ba65ba63ba31ba21baba98a39893a7a19591a4) = box30316_6_gram13_run0 :=
  box30316_6_gram13_run0_eq

def box30316_6_gram13 : Tree 12 := .close 32 0x6130632031206310321063ba61ba31ba21baa697a195b265b1a4b593a293b1a291a26152603221303120321096ba65ba63ba31ba21baba98a39893a7a19591a4
private theorem box30316_6_gram13_checked : box30316_6_gram13.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box30316_6_gram13_run (by decide +kernel)

def box30316_6_gram11 : Tree 12 := .split 128 0x31ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab39893a7a195b1a4b293a29391a2a392321031ba21bab398a195b1a4b293a29391a2321031ba21ba93a7a195b293a29391a2a392321031ba21bab39893a7b293a293a392321031ba21bab39893a7b1a4b293a293a392321031ba21bab498539893a7b1a4 9 10 (132705405641139) box30316_6_gram12 box30316_6_gram13
private theorem box30316_6_gram11_checked : box30316_6_gram11.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box30316_6_gram11_run box30316_6_gram11_left_eq box30316_6_gram11_right_eq box30316_6_gram12_checked box30316_6_gram13_checked

private def box30316_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram10_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_6_gram14_run0 : Option (Grid 12) := box30316_6_gram14_run0Rows.map Grid.ofRows
private theorem box30316_6_gram14_run0_eq : (box30316_6_gram10_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_6_gram14_run0 := by decide +kernel

private theorem box30316_6_gram14_run : box30316_6_gram10_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_6_gram14_run0 :=
  box30316_6_gram14_run0_eq

def box30316_6_gram14 : Tree 12 := .close 1 0xa098
private theorem box30316_6_gram14_checked : box30316_6_gram14.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box30316_6_gram14_run (by decide +kernel)

def box30316_6_gram10 : Tree 12 := .split 3 0x53a775a992a5 8 9 (88378846371376) box30316_6_gram11 box30316_6_gram14
private theorem box30316_6_gram10_checked : box30316_6_gram10.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box30316_6_gram10_run box30316_6_gram10_left_eq box30316_6_gram10_right_eq box30316_6_gram11_checked box30316_6_gram14_checked

private def box30316_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram9_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_6_gram15_run0 : Option (Grid 12) := box30316_6_gram15_run0Rows.map Grid.ofRows
private theorem box30316_6_gram15_run0_eq : (box30316_6_gram9_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_6_gram15_run0 := by decide +kernel

private theorem box30316_6_gram15_run : box30316_6_gram9_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_6_gram15_run0 :=
  box30316_6_gram15_run0_eq

def box30316_6_gram15 : Tree 12 := .close 1 0xa098
private theorem box30316_6_gram15_checked : box30316_6_gram15.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box30316_6_gram15_run (by decide +kernel)

def box30316_6_gram9 : Tree 12 := .split 0 0x0 9 10 (147312753867551) box30316_6_gram10 box30316_6_gram15
private theorem box30316_6_gram9_checked : box30316_6_gram9.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box30316_6_gram9_run box30316_6_gram9_left_eq box30316_6_gram9_right_eq box30316_6_gram10_checked box30316_6_gram15_checked

def box30316_6_gram7 : Tree 12 := .split 2 0xb19491a4 8 9 (65607266942910) box30316_6_gram8 box30316_6_gram9
private theorem box30316_6_gram7_checked : box30316_6_gram7.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30316_6_gram7_run box30316_6_gram7_left_eq box30316_6_gram7_right_eq box30316_6_gram8_checked box30316_6_gram9_checked

def box30316_6_gram1 : Tree 12 := .split 1 0xb498 9 10 (118098057414727) box30316_6_gram2 box30316_6_gram7
private theorem box30316_6_gram1_checked : box30316_6_gram1.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30316_6_gram1_run box30316_6_gram1_left_eq box30316_6_gram1_right_eq box30316_6_gram2_checked box30316_6_gram7_checked

private def box30316_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram0_right.bind (run row30316Orientation.signs 32 0xb165b194918465828152b132913286b1b4a1ba818651825161203120321031956185218581948593b1a26032b2a1321021ba86b963a991b853a831a8b1a461a481948593b1a261a991b853a8b498319581948593a293a9839853b1a291a2b2a1321064b921a931a853a796876487a387b185b1a4b194819485938293985391a28792a97221a953a87598539896a592a5a2958295918591848593a983))).map Grid.toRows)
private def box30316_6_gram16_run0 : Option (Grid 12) := box30316_6_gram16_run0Rows.map Grid.ofRows
private theorem box30316_6_gram16_run0_eq : (box30316_6_gram0_right.bind (run row30316Orientation.signs 32 0xb165b194918465828152b132913286b1b4a1ba818651825161203120321031956185218581948593b1a26032b2a1321021ba86b963a991b853a831a8b1a461a481948593b1a261a991b853a8b498319581948593a293a9839853b1a291a2b2a1321064b921a931a853a796876487a387b185b1a4b194819485938293985391a28792a97221a953a87598539896a592a5a2958295918591848593a983)) = box30316_6_gram16_run0 := by decide +kernel

private def box30316_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram16_run0.bind (run row30316Orientation.signs 32 0xb165b194918465828152b132913286b1b4a1ba818651825161203120321031956185218581948593b1a26032b2a1321021ba86b963a991b853a831a8b1a461a481948593b1a261a991b853a8b498319581948593a293a9839853b1a2))).map Grid.toRows)
private def box30316_6_gram16_run32 : Option (Grid 12) := box30316_6_gram16_run32Rows.map Grid.ofRows
private theorem box30316_6_gram16_run32_eq : (box30316_6_gram16_run0.bind (run row30316Orientation.signs 32 0xb165b194918465828152b132913286b1b4a1ba818651825161203120321031956185218581948593b1a26032b2a1321021ba86b963a991b853a831a8b1a461a481948593b1a261a991b853a8b498319581948593a293a9839853b1a2)) = box30316_6_gram16_run32 := by decide +kernel

private def box30316_6_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_6_gram16_run32.bind (run row30316Orientation.signs 14 0xb165b194918465828152b132913286b1b4a1ba818651825161203120))).map Grid.toRows)
private def box30316_6_gram16_run64 : Option (Grid 12) := box30316_6_gram16_run64Rows.map Grid.ofRows
private theorem box30316_6_gram16_run64_eq : (box30316_6_gram16_run32.bind (run row30316Orientation.signs 14 0xb165b194918465828152b132913286b1b4a1ba818651825161203120)) = box30316_6_gram16_run64 := by decide +kernel

private theorem box30316_6_gram16_run : box30316_6_gram0_right.bind (run row30316Orientation.signs 78 0xb165b194918465828152b132913286b1b4a1ba818651825161203120321031956185218581948593b1a26032b2a1321021ba86b963a991b853a831a8b1a461a481948593b1a261a991b853a8b498319581948593a293a9839853b1a291a2b2a1321064b921a931a853a796876487a387b185b1a4b194819485938293985391a28792a97221a953a87598539896a592a5a2958295918591848593a983) = box30316_6_gram16_run64 :=
  run_from_eq row30316Orientation.signs 32 46 0xb165b194918465828152b132913286b1b4a1ba818651825161203120321031956185218581948593b1a26032b2a1321021ba86b963a991b853a831a8b1a461a481948593b1a261a991b853a8b498319581948593a293a9839853b1a291a2b2a1321064b921a931a853a796876487a387b185b1a4b194819485938293985391a28792a97221a953a87598539896a592a5a2958295918591848593a983 box30316_6_gram16_run0_eq (run_from_eq row30316Orientation.signs 32 14 0xb165b194918465828152b132913286b1b4a1ba818651825161203120321031956185218581948593b1a26032b2a1321021ba86b963a991b853a831a8b1a461a481948593b1a261a991b853a8b498319581948593a293a9839853b1a2 box30316_6_gram16_run32_eq (box30316_6_gram16_run64_eq))

def box30316_6_gram16 : Tree 12 := .close 78 0xb165b194918465828152b132913286b1b4a1ba818651825161203120321031956185218581948593b1a26032b2a1321021ba86b963a991b853a831a8b1a461a481948593b1a261a991b853a8b498319581948593a293a9839853b1a291a2b2a1321064b921a931a853a796876487a387b185b1a4b194819485938293985391a28792a97221a953a87598539896a592a5a2958295918591848593a983
private theorem box30316_6_gram16_checked : box30316_6_gram16.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box30316_6_gram16_run (by decide +kernel)

def box30316_6_gram0 : Tree 12 := .split 19 0x53a885a686b5ba65b265a26585ba65ba85a686b5ba6565baa3b8b4a8ba6565ba61a5ba6565a2 8 9 (111150425799842) box30316_6_gram1 box30316_6_gram16
private theorem box30316_6_gram0_checked : box30316_6_gram0.checkToFrom row30316Orientation.signs (fun _ => false) box30316_6_start = true :=
  Tree.checkToFrom_split_eq box30316_6_gram0_run box30316_6_gram0_left_eq box30316_6_gram0_right_eq box30316_6_gram1_checked box30316_6_gram16_checked

def box30316_6 : CoherenceTree 12 := .box box30316_6_gram0

theorem box30316_6_checked : box30316_6.withAngles row30316Pattern row30316Orientation.signs row30316Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30316Pattern) (s := row30316Orientation.signs) (cuts := row30316Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30316_6_gram0)
    box30316_6_start_eq box30316_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
