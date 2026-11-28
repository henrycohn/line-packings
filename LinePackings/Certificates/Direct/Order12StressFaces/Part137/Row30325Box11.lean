module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30325_11_start : Option (Grid 12) := box30325_11_startRows.map Grid.ofRows
private theorem box30325_11_start_eq : (some (angleStart row30325Pattern row30325Cuts (207851678114774, 208221114021707))) = box30325_11_start := by decide +kernel

private def box30325_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_start.bind (run row30325Orientation.signs 8 0x60323260603295b1b37691b487636582))).map Grid.toRows)
private def box30325_11_gram0_run0 : Option (Grid 12) := box30325_11_gram0_run0Rows.map Grid.ofRows
private theorem box30325_11_gram0_run0_eq : (box30325_11_start.bind (run row30325Orientation.signs 8 0x60323260603295b1b37691b487636582)) = box30325_11_gram0_run0 := by decide +kernel

private theorem box30325_11_gram0_run : box30325_11_start.bind (run row30325Orientation.signs 8 0x60323260603295b1b37691b487636582) = box30325_11_gram0_run0 :=
  box30325_11_gram0_run0_eq

private def box30325_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram0_run0 0 0 10 11 (118922601472234) false).map Grid.toRows)
private def box30325_11_gram0_left : Option (Grid 12) := box30325_11_gram0_leftRows.map Grid.ofRows
private theorem box30325_11_gram0_left_eq : splitChild? row30325Orientation.signs box30325_11_gram0_run0 0 0 10 11 (118922601472234) false = box30325_11_gram0_left := by decide +kernel

private def box30325_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram0_run0 0 0 10 11 (118922601472234) true).map Grid.toRows)
private def box30325_11_gram0_right : Option (Grid 12) := box30325_11_gram0_rightRows.map Grid.ofRows
private theorem box30325_11_gram0_right_eq : splitChild? row30325Orientation.signs box30325_11_gram0_run0 0 0 10 11 (118922601472234) true = box30325_11_gram0_right := by decide +kernel

private def box30325_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box30325_11_gram1_run0 : Option (Grid 12) := box30325_11_gram1_run0Rows.map Grid.ofRows
private theorem box30325_11_gram1_run0_eq : (box30325_11_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5)) = box30325_11_gram1_run0 := by decide +kernel

private theorem box30325_11_gram1_run : box30325_11_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5) = box30325_11_gram1_run0 :=
  box30325_11_gram1_run0_eq

private def box30325_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram1_run0 0 0 6 10 (-107227142061897) false).map Grid.toRows)
private def box30325_11_gram1_left : Option (Grid 12) := box30325_11_gram1_leftRows.map Grid.ofRows
private theorem box30325_11_gram1_left_eq : splitChild? row30325Orientation.signs box30325_11_gram1_run0 0 0 6 10 (-107227142061897) false = box30325_11_gram1_left := by decide +kernel

private def box30325_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram1_run0 0 0 6 10 (-107227142061897) true).map Grid.toRows)
private def box30325_11_gram1_right : Option (Grid 12) := box30325_11_gram1_rightRows.map Grid.ofRows
private theorem box30325_11_gram1_right_eq : splitChild? row30325Orientation.signs box30325_11_gram1_run0 0 0 6 10 (-107227142061897) true = box30325_11_gram1_right := by decide +kernel

private def box30325_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram1_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_11_gram2_run0 : Option (Grid 12) := box30325_11_gram2_run0Rows.map Grid.ofRows
private theorem box30325_11_gram2_run0_eq : (box30325_11_gram1_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_11_gram2_run0 := by decide +kernel

private theorem box30325_11_gram2_run : box30325_11_gram1_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_11_gram2_run0 :=
  box30325_11_gram2_run0_eq

def box30325_11_gram2 : Tree 12 := .close 1 0xa296
private theorem box30325_11_gram2_checked : box30325_11_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box30325_11_gram2_run (by decide +kernel)

private theorem box30325_11_gram3_run : box30325_11_gram1_right.bind (run row30325Orientation.signs 0 0x0) = box30325_11_gram1_right :=
  run_from_zero row30325Orientation.signs 0 box30325_11_gram1_right

private def box30325_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram1_right 0 0 10 11 (74273345197498) false).map Grid.toRows)
private def box30325_11_gram3_left : Option (Grid 12) := box30325_11_gram3_leftRows.map Grid.ofRows
private theorem box30325_11_gram3_left_eq : splitChild? row30325Orientation.signs box30325_11_gram1_right 0 0 10 11 (74273345197498) false = box30325_11_gram3_left := by decide +kernel

private def box30325_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram1_right 0 0 10 11 (74273345197498) true).map Grid.toRows)
private def box30325_11_gram3_right : Option (Grid 12) := box30325_11_gram3_rightRows.map Grid.ofRows
private theorem box30325_11_gram3_right_eq : splitChild? row30325Orientation.signs box30325_11_gram1_right 0 0 10 11 (74273345197498) true = box30325_11_gram3_right := by decide +kernel

private def box30325_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram3_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9))).map Grid.toRows)
private def box30325_11_gram4_run0 : Option (Grid 12) := box30325_11_gram4_run0Rows.map Grid.ofRows
private theorem box30325_11_gram4_run0_eq : (box30325_11_gram3_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9)) = box30325_11_gram4_run0 := by decide +kernel

private theorem box30325_11_gram4_run : box30325_11_gram3_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9) = box30325_11_gram4_run0 :=
  box30325_11_gram4_run0_eq

def box30325_11_gram4 : Tree 12 := .close 3 0xa941a4b9a1b9
private theorem box30325_11_gram4_checked : box30325_11_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box30325_11_gram4_run (by decide +kernel)

private theorem box30325_11_gram5_run : box30325_11_gram3_right.bind (run row30325Orientation.signs 0 0x0) = box30325_11_gram3_right :=
  run_from_zero row30325Orientation.signs 0 box30325_11_gram3_right

private def box30325_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram3_right 0 0 6 10 (-66361556233498) false).map Grid.toRows)
private def box30325_11_gram5_left : Option (Grid 12) := box30325_11_gram5_leftRows.map Grid.ofRows
private theorem box30325_11_gram5_left_eq : splitChild? row30325Orientation.signs box30325_11_gram3_right 0 0 6 10 (-66361556233498) false = box30325_11_gram5_left := by decide +kernel

private def box30325_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram3_right 0 0 6 10 (-66361556233498) true).map Grid.toRows)
private def box30325_11_gram5_right : Option (Grid 12) := box30325_11_gram5_rightRows.map Grid.ofRows
private theorem box30325_11_gram5_right_eq : splitChild? row30325Orientation.signs box30325_11_gram3_right 0 0 6 10 (-66361556233498) true = box30325_11_gram5_right := by decide +kernel

private def box30325_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram5_left.bind (run row30325Orientation.signs 6 0xa896986297a692a6a376a862))).map Grid.toRows)
private def box30325_11_gram6_run0 : Option (Grid 12) := box30325_11_gram6_run0Rows.map Grid.ofRows
private theorem box30325_11_gram6_run0_eq : (box30325_11_gram5_left.bind (run row30325Orientation.signs 6 0xa896986297a692a6a376a862)) = box30325_11_gram6_run0 := by decide +kernel

private theorem box30325_11_gram6_run : box30325_11_gram5_left.bind (run row30325Orientation.signs 6 0xa896986297a692a6a376a862) = box30325_11_gram6_run0 :=
  box30325_11_gram6_run0_eq

private def box30325_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram6_run0 0 0 10 11 (96597973334866) false).map Grid.toRows)
private def box30325_11_gram6_left : Option (Grid 12) := box30325_11_gram6_leftRows.map Grid.ofRows
private theorem box30325_11_gram6_left_eq : splitChild? row30325Orientation.signs box30325_11_gram6_run0 0 0 10 11 (96597973334866) false = box30325_11_gram6_left := by decide +kernel

private def box30325_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram6_run0 0 0 10 11 (96597973334866) true).map Grid.toRows)
private def box30325_11_gram6_right : Option (Grid 12) := box30325_11_gram6_rightRows.map Grid.ofRows
private theorem box30325_11_gram6_right_eq : splitChild? row30325Orientation.signs box30325_11_gram6_run0 0 0 10 11 (96597973334866) true = box30325_11_gram6_right := by decide +kernel

private def box30325_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram6_left.bind (run row30325Orientation.signs 7 0xa2b9b2a992a6a29692bab2a9b2a8))).map Grid.toRows)
private def box30325_11_gram7_run0 : Option (Grid 12) := box30325_11_gram7_run0Rows.map Grid.ofRows
private theorem box30325_11_gram7_run0_eq : (box30325_11_gram6_left.bind (run row30325Orientation.signs 7 0xa2b9b2a992a6a29692bab2a9b2a8)) = box30325_11_gram7_run0 := by decide +kernel

private theorem box30325_11_gram7_run : box30325_11_gram6_left.bind (run row30325Orientation.signs 7 0xa2b9b2a992a6a29692bab2a9b2a8) = box30325_11_gram7_run0 :=
  box30325_11_gram7_run0_eq

def box30325_11_gram7 : Tree 12 := .close 7 0xa2b9b2a992a6a29692bab2a9b2a8
private theorem box30325_11_gram7_checked : box30325_11_gram7.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box30325_11_gram7_run (by decide +kernel)

private def box30325_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram6_right.bind (run row30325Orientation.signs 32 0x81768194619391637163765393a293825382a3729362536261528732653221303120321071b963b832a8a8b7a3b753b7b3a72197b38798a692a6a89698763176a2b57285716398a297a287a2a3826172a83287323120321021b976a9a3b7b2a7a8963176726398a2b362a83297b132106197a8963176716398626152312071b921b961a992a6a2b572b571a575ba65baa1b9b2a6))).map Grid.toRows)
private def box30325_11_gram8_run0 : Option (Grid 12) := box30325_11_gram8_run0Rows.map Grid.ofRows
private theorem box30325_11_gram8_run0_eq : (box30325_11_gram6_right.bind (run row30325Orientation.signs 32 0x81768194619391637163765393a293825382a3729362536261528732653221303120321071b963b832a8a8b7a3b753b7b3a72197b38798a692a6a89698763176a2b57285716398a297a287a2a3826172a83287323120321021b976a9a3b7b2a7a8963176726398a2b362a83297b132106197a8963176716398626152312071b921b961a992a6a2b572b571a575ba65baa1b9b2a6)) = box30325_11_gram8_run0 := by decide +kernel

private def box30325_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram8_run0.bind (run row30325Orientation.signs 32 0x81768194619391637163765393a293825382a3729362536261528732653221303120321071b963b832a8a8b7a3b753b7b3a72197b38798a692a6a89698763176a2b57285716398a297a287a2a3826172a8328732))).map Grid.toRows)
private def box30325_11_gram8_run32 : Option (Grid 12) := box30325_11_gram8_run32Rows.map Grid.ofRows
private theorem box30325_11_gram8_run32_eq : (box30325_11_gram8_run0.bind (run row30325Orientation.signs 32 0x81768194619391637163765393a293825382a3729362536261528732653221303120321071b963b832a8a8b7a3b753b7b3a72197b38798a692a6a89698763176a2b57285716398a297a287a2a3826172a8328732)) = box30325_11_gram8_run32 := by decide +kernel

private def box30325_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram8_run32.bind (run row30325Orientation.signs 10 0x81768194619391637163765393a293825382a372))).map Grid.toRows)
private def box30325_11_gram8_run64 : Option (Grid 12) := box30325_11_gram8_run64Rows.map Grid.ofRows
private theorem box30325_11_gram8_run64_eq : (box30325_11_gram8_run32.bind (run row30325Orientation.signs 10 0x81768194619391637163765393a293825382a372)) = box30325_11_gram8_run64 := by decide +kernel

private theorem box30325_11_gram8_run : box30325_11_gram6_right.bind (run row30325Orientation.signs 74 0x81768194619391637163765393a293825382a3729362536261528732653221303120321071b963b832a8a8b7a3b753b7b3a72197b38798a692a6a89698763176a2b57285716398a297a287a2a3826172a83287323120321021b976a9a3b7b2a7a8963176726398a2b362a83297b132106197a8963176716398626152312071b921b961a992a6a2b572b571a575ba65baa1b9b2a6) = box30325_11_gram8_run64 :=
  run_from_eq row30325Orientation.signs 32 42 0x81768194619391637163765393a293825382a3729362536261528732653221303120321071b963b832a8a8b7a3b753b7b3a72197b38798a692a6a89698763176a2b57285716398a297a287a2a3826172a83287323120321021b976a9a3b7b2a7a8963176726398a2b362a83297b132106197a8963176716398626152312071b921b961a992a6a2b572b571a575ba65baa1b9b2a6 box30325_11_gram8_run0_eq (run_from_eq row30325Orientation.signs 32 10 0x81768194619391637163765393a293825382a3729362536261528732653221303120321071b963b832a8a8b7a3b753b7b3a72197b38798a692a6a89698763176a2b57285716398a297a287a2a3826172a8328732 box30325_11_gram8_run32_eq (box30325_11_gram8_run64_eq))

def box30325_11_gram8 : Tree 12 := .close 74 0x81768194619391637163765393a293825382a3729362536261528732653221303120321071b963b832a8a8b7a3b753b7b3a72197b38798a692a6a89698763176a2b57285716398a297a287a2a3826172a83287323120321021b976a9a3b7b2a7a8963176726398a2b362a83297b132106197a8963176716398626152312071b921b961a992a6a2b572b571a575ba65baa1b9b2a6
private theorem box30325_11_gram8_checked : box30325_11_gram8.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box30325_11_gram8_run (by decide +kernel)

def box30325_11_gram6 : Tree 12 := .split 6 0xa896986297a692a6a376a862 10 11 (96597973334866) box30325_11_gram7 box30325_11_gram8
private theorem box30325_11_gram6_checked : box30325_11_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box30325_11_gram6_run box30325_11_gram6_left_eq box30325_11_gram6_right_eq box30325_11_gram7_checked box30325_11_gram8_checked

private def box30325_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram5_right.bind (run row30325Orientation.signs 1 0xa376))).map Grid.toRows)
private def box30325_11_gram9_run0 : Option (Grid 12) := box30325_11_gram9_run0Rows.map Grid.ofRows
private theorem box30325_11_gram9_run0_eq : (box30325_11_gram5_right.bind (run row30325Orientation.signs 1 0xa376)) = box30325_11_gram9_run0 := by decide +kernel

private theorem box30325_11_gram9_run : box30325_11_gram5_right.bind (run row30325Orientation.signs 1 0xa376) = box30325_11_gram9_run0 :=
  box30325_11_gram9_run0_eq

private def box30325_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram9_run0 0 0 10 11 (96597973334866) false).map Grid.toRows)
private def box30325_11_gram9_left : Option (Grid 12) := box30325_11_gram9_leftRows.map Grid.ofRows
private theorem box30325_11_gram9_left_eq : splitChild? row30325Orientation.signs box30325_11_gram9_run0 0 0 10 11 (96597973334866) false = box30325_11_gram9_left := by decide +kernel

private def box30325_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram9_run0 0 0 10 11 (96597973334866) true).map Grid.toRows)
private def box30325_11_gram9_right : Option (Grid 12) := box30325_11_gram9_rightRows.map Grid.ofRows
private theorem box30325_11_gram9_right_eq : splitChild? row30325Orientation.signs box30325_11_gram9_run0 0 0 10 11 (96597973334866) true = box30325_11_gram9_right := by decide +kernel

private def box30325_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram9_left.bind (run row30325Orientation.signs 6 0x94baa4b9b4a9a4b1a491a1b9))).map Grid.toRows)
private def box30325_11_gram10_run0 : Option (Grid 12) := box30325_11_gram10_run0Rows.map Grid.ofRows
private theorem box30325_11_gram10_run0_eq : (box30325_11_gram9_left.bind (run row30325Orientation.signs 6 0x94baa4b9b4a9a4b1a491a1b9)) = box30325_11_gram10_run0 := by decide +kernel

private theorem box30325_11_gram10_run : box30325_11_gram9_left.bind (run row30325Orientation.signs 6 0x94baa4b9b4a9a4b1a491a1b9) = box30325_11_gram10_run0 :=
  box30325_11_gram10_run0_eq

def box30325_11_gram10 : Tree 12 := .close 6 0x94baa4b9b4a9a4b1a491a1b9
private theorem box30325_11_gram10_checked : box30325_11_gram10.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box30325_11_gram10_run (by decide +kernel)

private def box30325_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram9_right.bind (run row30325Orientation.signs 6 0xa3b7b3a661a971a575baa8b7))).map Grid.toRows)
private def box30325_11_gram11_run0 : Option (Grid 12) := box30325_11_gram11_run0Rows.map Grid.ofRows
private theorem box30325_11_gram11_run0_eq : (box30325_11_gram9_right.bind (run row30325Orientation.signs 6 0xa3b7b3a661a971a575baa8b7)) = box30325_11_gram11_run0 := by decide +kernel

private theorem box30325_11_gram11_run : box30325_11_gram9_right.bind (run row30325Orientation.signs 6 0xa3b7b3a661a971a575baa8b7) = box30325_11_gram11_run0 :=
  box30325_11_gram11_run0_eq

private def box30325_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram11_run0 0 0 6 10 (-45928763319298) false).map Grid.toRows)
private def box30325_11_gram11_left : Option (Grid 12) := box30325_11_gram11_leftRows.map Grid.ofRows
private theorem box30325_11_gram11_left_eq : splitChild? row30325Orientation.signs box30325_11_gram11_run0 0 0 6 10 (-45928763319298) false = box30325_11_gram11_left := by decide +kernel

private def box30325_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram11_run0 0 0 6 10 (-45928763319298) true).map Grid.toRows)
private def box30325_11_gram11_right : Option (Grid 12) := box30325_11_gram11_rightRows.map Grid.ofRows
private theorem box30325_11_gram11_right_eq : splitChild? row30325Orientation.signs box30325_11_gram11_run0 0 0 6 10 (-45928763319298) true = box30325_11_gram11_right := by decide +kernel

private def box30325_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram11_left.bind (run row30325Orientation.signs 22 0x3120321032a8a3b782b621b6b3a6a896b29631766173716398626152312065ba71b921b997a6b2a692a632a6))).map Grid.toRows)
private def box30325_11_gram12_run0 : Option (Grid 12) := box30325_11_gram12_run0Rows.map Grid.ofRows
private theorem box30325_11_gram12_run0_eq : (box30325_11_gram11_left.bind (run row30325Orientation.signs 22 0x3120321032a8a3b782b621b6b3a6a896b29631766173716398626152312065ba71b921b997a6b2a692a632a6)) = box30325_11_gram12_run0 := by decide +kernel

private theorem box30325_11_gram12_run : box30325_11_gram11_left.bind (run row30325Orientation.signs 22 0x3120321032a8a3b782b621b6b3a6a896b29631766173716398626152312065ba71b921b997a6b2a692a632a6) = box30325_11_gram12_run0 :=
  box30325_11_gram12_run0_eq

def box30325_11_gram12 : Tree 12 := .close 22 0x3120321032a8a3b782b621b6b3a6a896b29631766173716398626152312065ba71b921b997a6b2a692a632a6
private theorem box30325_11_gram12_checked : box30325_11_gram12.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box30325_11_gram12_run (by decide +kernel)

private def box30325_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram11_right.bind (run row30325Orientation.signs 13 0xb1a7b1a5a16371636152312065ba21b965a7b2a692a632a6a376))).map Grid.toRows)
private def box30325_11_gram13_run0 : Option (Grid 12) := box30325_11_gram13_run0Rows.map Grid.ofRows
private theorem box30325_11_gram13_run0_eq : (box30325_11_gram11_right.bind (run row30325Orientation.signs 13 0xb1a7b1a5a16371636152312065ba21b965a7b2a692a632a6a376)) = box30325_11_gram13_run0 := by decide +kernel

private theorem box30325_11_gram13_run : box30325_11_gram11_right.bind (run row30325Orientation.signs 13 0xb1a7b1a5a16371636152312065ba21b965a7b2a692a632a6a376) = box30325_11_gram13_run0 :=
  box30325_11_gram13_run0_eq

def box30325_11_gram13 : Tree 12 := .close 13 0xb1a7b1a5a16371636152312065ba21b965a7b2a692a632a6a376
private theorem box30325_11_gram13_checked : box30325_11_gram13.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box30325_11_gram13_run (by decide +kernel)

def box30325_11_gram11 : Tree 12 := .split 6 0xa3b7b3a661a971a575baa8b7 6 10 (-45928763319298) box30325_11_gram12 box30325_11_gram13
private theorem box30325_11_gram11_checked : box30325_11_gram11.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box30325_11_gram11_run box30325_11_gram11_left_eq box30325_11_gram11_right_eq box30325_11_gram12_checked box30325_11_gram13_checked

def box30325_11_gram9 : Tree 12 := .split 1 0xa376 10 11 (96597973334866) box30325_11_gram10 box30325_11_gram11
private theorem box30325_11_gram9_checked : box30325_11_gram9.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box30325_11_gram9_run box30325_11_gram9_left_eq box30325_11_gram9_right_eq box30325_11_gram10_checked box30325_11_gram11_checked

def box30325_11_gram5 : Tree 12 := .split 0 0x0 6 10 (-66361556233498) box30325_11_gram6 box30325_11_gram9
private theorem box30325_11_gram5_checked : box30325_11_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box30325_11_gram5_run box30325_11_gram5_left_eq box30325_11_gram5_right_eq box30325_11_gram6_checked box30325_11_gram9_checked

def box30325_11_gram3 : Tree 12 := .split 0 0x0 10 11 (74273345197498) box30325_11_gram4 box30325_11_gram5
private theorem box30325_11_gram3_checked : box30325_11_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30325_11_gram3_run box30325_11_gram3_left_eq box30325_11_gram3_right_eq box30325_11_gram4_checked box30325_11_gram5_checked

def box30325_11_gram1 : Tree 12 := .split 1 0xa1b5 6 10 (-107227142061897) box30325_11_gram2 box30325_11_gram3
private theorem box30325_11_gram1_checked : box30325_11_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30325_11_gram1_run box30325_11_gram1_left_eq box30325_11_gram1_right_eq box30325_11_gram2_checked box30325_11_gram3_checked

private def box30325_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram0_right.bind (run row30325Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box30325_11_gram14_run0 : Option (Grid 12) := box30325_11_gram14_run0Rows.map Grid.ofRows
private theorem box30325_11_gram14_run0_eq : (box30325_11_gram0_right.bind (run row30325Orientation.signs 1 0xb3a7)) = box30325_11_gram14_run0 := by decide +kernel

private theorem box30325_11_gram14_run : box30325_11_gram0_right.bind (run row30325Orientation.signs 1 0xb3a7) = box30325_11_gram14_run0 :=
  box30325_11_gram14_run0_eq

private def box30325_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram14_run0 0 0 6 10 (-77127722985846) false).map Grid.toRows)
private def box30325_11_gram14_left : Option (Grid 12) := box30325_11_gram14_leftRows.map Grid.ofRows
private theorem box30325_11_gram14_left_eq : splitChild? row30325Orientation.signs box30325_11_gram14_run0 0 0 6 10 (-77127722985846) false = box30325_11_gram14_left := by decide +kernel

private def box30325_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram14_run0 0 0 6 10 (-77127722985846) true).map Grid.toRows)
private def box30325_11_gram14_right : Option (Grid 12) := box30325_11_gram14_rightRows.map Grid.ofRows
private theorem box30325_11_gram14_right_eq : splitChild? row30325Orientation.signs box30325_11_gram14_run0 0 0 6 10 (-77127722985846) true = box30325_11_gram14_right := by decide +kernel

private def box30325_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram14_left.bind (run row30325Orientation.signs 24 0x63a9a3b7b3919320312021b9937697a290b1905192a6a2b572b5506275a672a6ba86a6b565b26582a862b06282b6b2a6))).map Grid.toRows)
private def box30325_11_gram15_run0 : Option (Grid 12) := box30325_11_gram15_run0Rows.map Grid.ofRows
private theorem box30325_11_gram15_run0_eq : (box30325_11_gram14_left.bind (run row30325Orientation.signs 24 0x63a9a3b7b3919320312021b9937697a290b1905192a6a2b572b5506275a672a6ba86a6b565b26582a862b06282b6b2a6)) = box30325_11_gram15_run0 := by decide +kernel

private theorem box30325_11_gram15_run : box30325_11_gram14_left.bind (run row30325Orientation.signs 24 0x63a9a3b7b3919320312021b9937697a290b1905192a6a2b572b5506275a672a6ba86a6b565b26582a862b06282b6b2a6) = box30325_11_gram15_run0 :=
  box30325_11_gram15_run0_eq

def box30325_11_gram15 : Tree 12 := .close 24 0x63a9a3b7b3919320312021b9937697a290b1905192a6a2b572b5506275a672a6ba86a6b565b26582a862b06282b6b2a6
private theorem box30325_11_gram15_checked : box30325_11_gram15.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box30325_11_gram15_run (by decide +kernel)

private theorem box30325_11_gram16_run : box30325_11_gram14_right.bind (run row30325Orientation.signs 0 0x0) = box30325_11_gram14_right :=
  run_from_zero row30325Orientation.signs 0 box30325_11_gram14_right

private def box30325_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram14_right 0 0 10 11 (163571857746970) false).map Grid.toRows)
private def box30325_11_gram16_left : Option (Grid 12) := box30325_11_gram16_leftRows.map Grid.ofRows
private theorem box30325_11_gram16_left_eq : splitChild? row30325Orientation.signs box30325_11_gram14_right 0 0 10 11 (163571857746970) false = box30325_11_gram16_left := by decide +kernel

private def box30325_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram14_right 0 0 10 11 (163571857746970) true).map Grid.toRows)
private def box30325_11_gram16_right : Option (Grid 12) := box30325_11_gram16_rightRows.map Grid.ofRows
private theorem box30325_11_gram16_right_eq : splitChild? row30325Orientation.signs box30325_11_gram14_right 0 0 10 11 (163571857746970) true = box30325_11_gram16_right := by decide +kernel

private theorem box30325_11_gram17_run : box30325_11_gram16_left.bind (run row30325Orientation.signs 0 0x0) = box30325_11_gram16_left :=
  run_from_zero row30325Orientation.signs 0 box30325_11_gram16_left

private def box30325_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram16_left 0 0 6 10 (-51311846695472) false).map Grid.toRows)
private def box30325_11_gram17_left : Option (Grid 12) := box30325_11_gram17_leftRows.map Grid.ofRows
private theorem box30325_11_gram17_left_eq : splitChild? row30325Orientation.signs box30325_11_gram16_left 0 0 6 10 (-51311846695472) false = box30325_11_gram17_left := by decide +kernel

private def box30325_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram16_left 0 0 6 10 (-51311846695472) true).map Grid.toRows)
private def box30325_11_gram17_right : Option (Grid 12) := box30325_11_gram17_rightRows.map Grid.ofRows
private theorem box30325_11_gram17_right_eq : splitChild? row30325Orientation.signs box30325_11_gram16_left 0 0 6 10 (-51311846695472) true = box30325_11_gram17_right := by decide +kernel

private def box30325_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram17_left.bind (run row30325Orientation.signs 29 0xb96393b1b391b931932121303120321031b932a8a3b793a6a89693a2a8629862b3913120321031b921b992a632a69376a2b597a693a6b2a6a376))).map Grid.toRows)
private def box30325_11_gram18_run0 : Option (Grid 12) := box30325_11_gram18_run0Rows.map Grid.ofRows
private theorem box30325_11_gram18_run0_eq : (box30325_11_gram17_left.bind (run row30325Orientation.signs 29 0xb96393b1b391b931932121303120321031b932a8a3b793a6a89693a2a8629862b3913120321031b921b992a632a69376a2b597a693a6b2a6a376)) = box30325_11_gram18_run0 := by decide +kernel

private theorem box30325_11_gram18_run : box30325_11_gram17_left.bind (run row30325Orientation.signs 29 0xb96393b1b391b931932121303120321031b932a8a3b793a6a89693a2a8629862b3913120321031b921b992a632a69376a2b597a693a6b2a6a376) = box30325_11_gram18_run0 :=
  box30325_11_gram18_run0_eq

def box30325_11_gram18 : Tree 12 := .close 29 0xb96393b1b391b931932121303120321031b932a8a3b793a6a89693a2a8629862b3913120321031b921b992a632a69376a2b597a693a6b2a6a376
private theorem box30325_11_gram18_checked : box30325_11_gram18.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box30325_11_gram18_run (by decide +kernel)

private def box30325_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram17_right.bind (run row30325Orientation.signs 17 0xa16370636152603265a2312061a932a6a2b5a1636152312021b9b2a692a632a6a376))).map Grid.toRows)
private def box30325_11_gram19_run0 : Option (Grid 12) := box30325_11_gram19_run0Rows.map Grid.ofRows
private theorem box30325_11_gram19_run0_eq : (box30325_11_gram17_right.bind (run row30325Orientation.signs 17 0xa16370636152603265a2312061a932a6a2b5a1636152312021b9b2a692a632a6a376)) = box30325_11_gram19_run0 := by decide +kernel

private theorem box30325_11_gram19_run : box30325_11_gram17_right.bind (run row30325Orientation.signs 17 0xa16370636152603265a2312061a932a6a2b5a1636152312021b9b2a692a632a6a376) = box30325_11_gram19_run0 :=
  box30325_11_gram19_run0_eq

private def box30325_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram19_run0 0 0 10 11 (141247229609602) false).map Grid.toRows)
private def box30325_11_gram19_left : Option (Grid 12) := box30325_11_gram19_leftRows.map Grid.ofRows
private theorem box30325_11_gram19_left_eq : splitChild? row30325Orientation.signs box30325_11_gram19_run0 0 0 10 11 (141247229609602) false = box30325_11_gram19_left := by decide +kernel

private def box30325_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram19_run0 0 0 10 11 (141247229609602) true).map Grid.toRows)
private def box30325_11_gram19_right : Option (Grid 12) := box30325_11_gram19_rightRows.map Grid.ofRows
private theorem box30325_11_gram19_right_eq : splitChild? row30325Orientation.signs box30325_11_gram19_run0 0 0 10 11 (141247229609602) true = box30325_11_gram19_right := by decide +kernel

private def box30325_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram19_left.bind (run row30325Orientation.signs 8 0x61a971a5615265a353b7b3a675bab3a7))).map Grid.toRows)
private def box30325_11_gram20_run0 : Option (Grid 12) := box30325_11_gram20_run0Rows.map Grid.ofRows
private theorem box30325_11_gram20_run0_eq : (box30325_11_gram19_left.bind (run row30325Orientation.signs 8 0x61a971a5615265a353b7b3a675bab3a7)) = box30325_11_gram20_run0 := by decide +kernel

private theorem box30325_11_gram20_run : box30325_11_gram19_left.bind (run row30325Orientation.signs 8 0x61a971a5615265a353b7b3a675bab3a7) = box30325_11_gram20_run0 :=
  box30325_11_gram20_run0_eq

private def box30325_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram20_run0 0 0 6 10 (-38403908550285) false).map Grid.toRows)
private def box30325_11_gram20_left : Option (Grid 12) := box30325_11_gram20_leftRows.map Grid.ofRows
private theorem box30325_11_gram20_left_eq : splitChild? row30325Orientation.signs box30325_11_gram20_run0 0 0 6 10 (-38403908550285) false = box30325_11_gram20_left := by decide +kernel

private def box30325_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram20_run0 0 0 6 10 (-38403908550285) true).map Grid.toRows)
private def box30325_11_gram20_right : Option (Grid 12) := box30325_11_gram20_rightRows.map Grid.ofRows
private theorem box30325_11_gram20_right_eq : splitChild? row30325Orientation.signs box30325_11_gram20_run0 0 0 6 10 (-38403908550285) true = box30325_11_gram20_right := by decide +kernel

private def box30325_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram20_left.bind (run row30325Orientation.signs 13 0x76317130312071b931b921b993a797a693a6b2a692a632a6a376))).map Grid.toRows)
private def box30325_11_gram21_run0 : Option (Grid 12) := box30325_11_gram21_run0Rows.map Grid.ofRows
private theorem box30325_11_gram21_run0_eq : (box30325_11_gram20_left.bind (run row30325Orientation.signs 13 0x76317130312071b931b921b993a797a693a6b2a692a632a6a376)) = box30325_11_gram21_run0 := by decide +kernel

private theorem box30325_11_gram21_run : box30325_11_gram20_left.bind (run row30325Orientation.signs 13 0x76317130312071b931b921b993a797a693a6b2a692a632a6a376) = box30325_11_gram21_run0 :=
  box30325_11_gram21_run0_eq

def box30325_11_gram21 : Tree 12 := .close 13 0x76317130312071b931b921b993a797a693a6b2a692a632a6a376
private theorem box30325_11_gram21_checked : box30325_11_gram21.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box30325_11_gram21_run (by decide +kernel)

private def box30325_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram20_right.bind (run row30325Orientation.signs 11 0x71636152312065ba21b965a7b2a632a6a37671a5a163))).map Grid.toRows)
private def box30325_11_gram22_run0 : Option (Grid 12) := box30325_11_gram22_run0Rows.map Grid.ofRows
private theorem box30325_11_gram22_run0_eq : (box30325_11_gram20_right.bind (run row30325Orientation.signs 11 0x71636152312065ba21b965a7b2a632a6a37671a5a163)) = box30325_11_gram22_run0 := by decide +kernel

private theorem box30325_11_gram22_run : box30325_11_gram20_right.bind (run row30325Orientation.signs 11 0x71636152312065ba21b965a7b2a632a6a37671a5a163) = box30325_11_gram22_run0 :=
  box30325_11_gram22_run0_eq

def box30325_11_gram22 : Tree 12 := .close 11 0x71636152312065ba21b965a7b2a632a6a37671a5a163
private theorem box30325_11_gram22_checked : box30325_11_gram22.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box30325_11_gram22_run (by decide +kernel)

def box30325_11_gram20 : Tree 12 := .split 8 0x61a971a5615265a353b7b3a675bab3a7 6 10 (-38403908550285) box30325_11_gram21 box30325_11_gram22
private theorem box30325_11_gram20_checked : box30325_11_gram20.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box30325_11_gram20_run box30325_11_gram20_left_eq box30325_11_gram20_right_eq box30325_11_gram21_checked box30325_11_gram22_checked

private def box30325_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram19_right.bind (run row30325Orientation.signs 17 0xb1a9a1b7b1a571a591b4a163716361527130312075ba65ba21b9b2a632a6a2b5b1a5))).map Grid.toRows)
private def box30325_11_gram23_run0 : Option (Grid 12) := box30325_11_gram23_run0Rows.map Grid.ofRows
private theorem box30325_11_gram23_run0_eq : (box30325_11_gram19_right.bind (run row30325Orientation.signs 17 0xb1a9a1b7b1a571a591b4a163716361527130312075ba65ba21b9b2a632a6a2b5b1a5)) = box30325_11_gram23_run0 := by decide +kernel

private theorem box30325_11_gram23_run : box30325_11_gram19_right.bind (run row30325Orientation.signs 17 0xb1a9a1b7b1a571a591b4a163716361527130312075ba65ba21b9b2a632a6a2b5b1a5) = box30325_11_gram23_run0 :=
  box30325_11_gram23_run0_eq

def box30325_11_gram23 : Tree 12 := .close 17 0xb1a9a1b7b1a571a591b4a163716361527130312075ba65ba21b9b2a632a6a2b5b1a5
private theorem box30325_11_gram23_checked : box30325_11_gram23.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box30325_11_gram23_run (by decide +kernel)

def box30325_11_gram19 : Tree 12 := .split 17 0xa16370636152603265a2312061a932a6a2b5a1636152312021b9b2a692a632a6a376 10 11 (141247229609602) box30325_11_gram20 box30325_11_gram23
private theorem box30325_11_gram19_checked : box30325_11_gram19.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box30325_11_gram19_run box30325_11_gram19_left_eq box30325_11_gram19_right_eq box30325_11_gram20_checked box30325_11_gram23_checked

def box30325_11_gram17 : Tree 12 := .split 0 0x0 6 10 (-51311846695472) box30325_11_gram18 box30325_11_gram19
private theorem box30325_11_gram17_checked : box30325_11_gram17.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box30325_11_gram17_run box30325_11_gram17_left_eq box30325_11_gram17_right_eq box30325_11_gram18_checked box30325_11_gram19_checked

private def box30325_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram16_right.bind (run row30325Orientation.signs 27 0x61a971a5a1633120a1b921b961a932a875a6a28591b487b370636582a862615221b9b3a7a8b682b6b9a692a6a37665b275baa6b7b2a6))).map Grid.toRows)
private def box30325_11_gram24_run0 : Option (Grid 12) := box30325_11_gram24_run0Rows.map Grid.ofRows
private theorem box30325_11_gram24_run0_eq : (box30325_11_gram16_right.bind (run row30325Orientation.signs 27 0x61a971a5a1633120a1b921b961a932a875a6a28591b487b370636582a862615221b9b3a7a8b682b6b9a692a6a37665b275baa6b7b2a6)) = box30325_11_gram24_run0 := by decide +kernel

private theorem box30325_11_gram24_run : box30325_11_gram16_right.bind (run row30325Orientation.signs 27 0x61a971a5a1633120a1b921b961a932a875a6a28591b487b370636582a862615221b9b3a7a8b682b6b9a692a6a37665b275baa6b7b2a6) = box30325_11_gram24_run0 :=
  box30325_11_gram24_run0_eq

private def box30325_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram24_run0 0 0 10 11 (185896485884338) false).map Grid.toRows)
private def box30325_11_gram24_left : Option (Grid 12) := box30325_11_gram24_leftRows.map Grid.ofRows
private theorem box30325_11_gram24_left_eq : splitChild? row30325Orientation.signs box30325_11_gram24_run0 0 0 10 11 (185896485884338) false = box30325_11_gram24_left := by decide +kernel

private def box30325_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_11_gram24_run0 0 0 10 11 (185896485884338) true).map Grid.toRows)
private def box30325_11_gram24_right : Option (Grid 12) := box30325_11_gram24_rightRows.map Grid.ofRows
private theorem box30325_11_gram24_right_eq : splitChild? row30325Orientation.signs box30325_11_gram24_run0 0 0 10 11 (185896485884338) true = box30325_11_gram24_right := by decide +kernel

private def box30325_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram24_left.bind (run row30325Orientation.signs 15 0x71a571959175716361527130312097ba95ba75ba65ba32a8a8b7a3b7a2b5))).map Grid.toRows)
private def box30325_11_gram25_run0 : Option (Grid 12) := box30325_11_gram25_run0Rows.map Grid.ofRows
private theorem box30325_11_gram25_run0_eq : (box30325_11_gram24_left.bind (run row30325Orientation.signs 15 0x71a571959175716361527130312097ba95ba75ba65ba32a8a8b7a3b7a2b5)) = box30325_11_gram25_run0 := by decide +kernel

private theorem box30325_11_gram25_run : box30325_11_gram24_left.bind (run row30325Orientation.signs 15 0x71a571959175716361527130312097ba95ba75ba65ba32a8a8b7a3b7a2b5) = box30325_11_gram25_run0 :=
  box30325_11_gram25_run0_eq

def box30325_11_gram25 : Tree 12 := .close 15 0x71a571959175716361527130312097ba95ba75ba65ba32a8a8b7a3b7a2b5
private theorem box30325_11_gram25_checked : box30325_11_gram25.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box30325_11_gram25_run (by decide +kernel)

private def box30325_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_11_gram24_right.bind (run row30325Orientation.signs 1 0xb0a6))).map Grid.toRows)
private def box30325_11_gram26_run0 : Option (Grid 12) := box30325_11_gram26_run0Rows.map Grid.ofRows
private theorem box30325_11_gram26_run0_eq : (box30325_11_gram24_right.bind (run row30325Orientation.signs 1 0xb0a6)) = box30325_11_gram26_run0 := by decide +kernel

private theorem box30325_11_gram26_run : box30325_11_gram24_right.bind (run row30325Orientation.signs 1 0xb0a6) = box30325_11_gram26_run0 :=
  box30325_11_gram26_run0_eq

def box30325_11_gram26 : Tree 12 := .close 1 0xb0a6
private theorem box30325_11_gram26_checked : box30325_11_gram26.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box30325_11_gram26_run (by decide +kernel)

def box30325_11_gram24 : Tree 12 := .split 27 0x61a971a5a1633120a1b921b961a932a875a6a28591b487b370636582a862615221b9b3a7a8b682b6b9a692a6a37665b275baa6b7b2a6 10 11 (185896485884338) box30325_11_gram25 box30325_11_gram26
private theorem box30325_11_gram24_checked : box30325_11_gram24.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box30325_11_gram24_run box30325_11_gram24_left_eq box30325_11_gram24_right_eq box30325_11_gram25_checked box30325_11_gram26_checked

def box30325_11_gram16 : Tree 12 := .split 0 0x0 10 11 (163571857746970) box30325_11_gram17 box30325_11_gram24
private theorem box30325_11_gram16_checked : box30325_11_gram16.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box30325_11_gram16_run box30325_11_gram16_left_eq box30325_11_gram16_right_eq box30325_11_gram17_checked box30325_11_gram24_checked

def box30325_11_gram14 : Tree 12 := .split 1 0xb3a7 6 10 (-77127722985846) box30325_11_gram15 box30325_11_gram16
private theorem box30325_11_gram14_checked : box30325_11_gram14.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_11_gram14_run box30325_11_gram14_left_eq box30325_11_gram14_right_eq box30325_11_gram15_checked box30325_11_gram16_checked

def box30325_11_gram0 : Tree 12 := .split 8 0x60323260603295b1b37691b487636582 10 11 (118922601472234) box30325_11_gram1 box30325_11_gram14
private theorem box30325_11_gram0_checked : box30325_11_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_11_start = true :=
  Tree.checkToFrom_split_eq box30325_11_gram0_run box30325_11_gram0_left_eq box30325_11_gram0_right_eq box30325_11_gram1_checked box30325_11_gram14_checked

def box30325_11 : CoherenceTree 12 := .box box30325_11_gram0

theorem box30325_11_checked : box30325_11.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30325_11_gram0)
    box30325_11_start_eq box30325_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
