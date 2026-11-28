module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27929 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27929_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27929Pattern row27929Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27929_6_start : Option (Grid 12) := box27929_6_startRows.map Grid.ofRows
private theorem box27929_6_start_eq : (some (angleStart row27929Pattern row27929Cuts (206373934487043, 206743370393976))) = box27929_6_start := by decide +kernel

private def box27929_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_start.bind (run row27929Orientation.signs 4 0xa1847563b6537092))).map Grid.toRows)
private def box27929_6_gram0_run0 : Option (Grid 12) := box27929_6_gram0_run0Rows.map Grid.ofRows
private theorem box27929_6_gram0_run0_eq : (box27929_6_start.bind (run row27929Orientation.signs 4 0xa1847563b6537092)) = box27929_6_gram0_run0 := by decide +kernel

private theorem box27929_6_gram0_run : box27929_6_start.bind (run row27929Orientation.signs 4 0xa1847563b6537092) = box27929_6_gram0_run0 :=
  box27929_6_gram0_run0_eq

private def box27929_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram0_run0 0 0 3 7 (116139792878994) false).map Grid.toRows)
private def box27929_6_gram0_left : Option (Grid 12) := box27929_6_gram0_leftRows.map Grid.ofRows
private theorem box27929_6_gram0_left_eq : splitChild? row27929Orientation.signs box27929_6_gram0_run0 0 0 3 7 (116139792878994) false = box27929_6_gram0_left := by decide +kernel

private def box27929_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram0_run0 0 0 3 7 (116139792878994) true).map Grid.toRows)
private def box27929_6_gram0_right : Option (Grid 12) := box27929_6_gram0_rightRows.map Grid.ofRows
private theorem box27929_6_gram0_right_eq : splitChild? row27929Orientation.signs box27929_6_gram0_run0 0 0 3 7 (116139792878994) true = box27929_6_gram0_right := by decide +kernel

private def box27929_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram0_left.bind (run row27929Orientation.signs 3 0x54a885b775b3))).map Grid.toRows)
private def box27929_6_gram1_run0 : Option (Grid 12) := box27929_6_gram1_run0Rows.map Grid.ofRows
private theorem box27929_6_gram1_run0_eq : (box27929_6_gram0_left.bind (run row27929Orientation.signs 3 0x54a885b775b3)) = box27929_6_gram1_run0 := by decide +kernel

private theorem box27929_6_gram1_run : box27929_6_gram0_left.bind (run row27929Orientation.signs 3 0x54a885b775b3) = box27929_6_gram1_run0 :=
  box27929_6_gram1_run0_eq

private def box27929_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram1_run0 0 0 0 7 (77306659759406) false).map Grid.toRows)
private def box27929_6_gram1_left : Option (Grid 12) := box27929_6_gram1_leftRows.map Grid.ofRows
private theorem box27929_6_gram1_left_eq : splitChild? row27929Orientation.signs box27929_6_gram1_run0 0 0 0 7 (77306659759406) false = box27929_6_gram1_left := by decide +kernel

private def box27929_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram1_run0 0 0 0 7 (77306659759406) true).map Grid.toRows)
private def box27929_6_gram1_right : Option (Grid 12) := box27929_6_gram1_rightRows.map Grid.ofRows
private theorem box27929_6_gram1_right_eq : splitChild? row27929Orientation.signs box27929_6_gram1_run0 0 0 0 7 (77306659759406) true = box27929_6_gram1_right := by decide +kernel

private def box27929_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram1_left.bind (run row27929Orientation.signs 30 0x64a994a6321064a994a62130321064a994a676942130321064a994a62130321064a994a62130321064a994a62130321064a994a6213064a994703270))).map Grid.toRows)
private def box27929_6_gram2_run0 : Option (Grid 12) := box27929_6_gram2_run0Rows.map Grid.ofRows
private theorem box27929_6_gram2_run0_eq : (box27929_6_gram1_left.bind (run row27929Orientation.signs 30 0x64a994a6321064a994a62130321064a994a676942130321064a994a62130321064a994a62130321064a994a62130321064a994a6213064a994703270)) = box27929_6_gram2_run0 := by decide +kernel

private theorem box27929_6_gram2_run : box27929_6_gram1_left.bind (run row27929Orientation.signs 30 0x64a994a6321064a994a62130321064a994a676942130321064a994a62130321064a994a62130321064a994a62130321064a994a6213064a994703270) = box27929_6_gram2_run0 :=
  box27929_6_gram2_run0_eq

private def box27929_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram2_run0 0 0 3 7 (70838004121503) false).map Grid.toRows)
private def box27929_6_gram2_left : Option (Grid 12) := box27929_6_gram2_leftRows.map Grid.ofRows
private theorem box27929_6_gram2_left_eq : splitChild? row27929Orientation.signs box27929_6_gram2_run0 0 0 3 7 (70838004121503) false = box27929_6_gram2_left := by decide +kernel

private def box27929_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram2_run0 0 0 3 7 (70838004121503) true).map Grid.toRows)
private def box27929_6_gram2_right : Option (Grid 12) := box27929_6_gram2_rightRows.map Grid.ofRows
private theorem box27929_6_gram2_right_eq : splitChild? row27929Orientation.signs box27929_6_gram2_run0 0 0 3 7 (70838004121503) true = box27929_6_gram2_right := by decide +kernel

private def box27929_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram2_left.bind (run row27929Orientation.signs 11 0x7541713054a885b773b5754154a885b775b375417130))).map Grid.toRows)
private def box27929_6_gram3_run0 : Option (Grid 12) := box27929_6_gram3_run0Rows.map Grid.ofRows
private theorem box27929_6_gram3_run0_eq : (box27929_6_gram2_left.bind (run row27929Orientation.signs 11 0x7541713054a885b773b5754154a885b775b375417130)) = box27929_6_gram3_run0 := by decide +kernel

private theorem box27929_6_gram3_run : box27929_6_gram2_left.bind (run row27929Orientation.signs 11 0x7541713054a885b773b5754154a885b775b375417130) = box27929_6_gram3_run0 :=
  box27929_6_gram3_run0_eq

def box27929_6_gram3 : Tree 12 := .close 11 0x7541713054a885b773b5754154a885b775b375417130
private theorem box27929_6_gram3_checked : box27929_6_gram3.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27929_6_gram3_run (by decide +kernel)

private def box27929_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram2_right.bind (run row27929Orientation.signs 29 0x2165617476b352b3b673b273b653715376325321213073207120321064a994a652b3532194703270213064a9b38794a652b39783907370323270))).map Grid.toRows)
private def box27929_6_gram4_run0 : Option (Grid 12) := box27929_6_gram4_run0Rows.map Grid.ofRows
private theorem box27929_6_gram4_run0_eq : (box27929_6_gram2_right.bind (run row27929Orientation.signs 29 0x2165617476b352b3b673b273b653715376325321213073207120321064a994a652b3532194703270213064a9b38794a652b39783907370323270)) = box27929_6_gram4_run0 := by decide +kernel

private theorem box27929_6_gram4_run : box27929_6_gram2_right.bind (run row27929Orientation.signs 29 0x2165617476b352b3b673b273b653715376325321213073207120321064a994a652b3532194703270213064a9b38794a652b39783907370323270) = box27929_6_gram4_run0 :=
  box27929_6_gram4_run0_eq

def box27929_6_gram4 : Tree 12 := .close 29 0x2165617476b352b3b673b273b653715376325321213073207120321064a994a652b3532194703270213064a9b38794a652b39783907370323270
private theorem box27929_6_gram4_checked : box27929_6_gram4.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27929_6_gram4_run (by decide +kernel)

def box27929_6_gram2 : Tree 12 := .split 30 0x64a994a6321064a994a62130321064a994a676942130321064a994a62130321064a994a62130321064a994a62130321064a994a6213064a994703270 3 7 (70838004121503) box27929_6_gram3 box27929_6_gram4
private theorem box27929_6_gram2_checked : box27929_6_gram2.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27929_6_gram2_run box27929_6_gram2_left_eq box27929_6_gram2_right_eq box27929_6_gram3_checked box27929_6_gram4_checked

private theorem box27929_6_gram5_run : box27929_6_gram1_right.bind (run row27929Orientation.signs 0 0x0) = box27929_6_gram1_right :=
  run_from_zero row27929Orientation.signs 0 box27929_6_gram1_right

private def box27929_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram1_right 0 0 3 7 (70838004121503) false).map Grid.toRows)
private def box27929_6_gram5_left : Option (Grid 12) := box27929_6_gram5_leftRows.map Grid.ofRows
private theorem box27929_6_gram5_left_eq : splitChild? row27929Orientation.signs box27929_6_gram1_right 0 0 3 7 (70838004121503) false = box27929_6_gram5_left := by decide +kernel

private def box27929_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram1_right 0 0 3 7 (70838004121503) true).map Grid.toRows)
private def box27929_6_gram5_right : Option (Grid 12) := box27929_6_gram5_rightRows.map Grid.ofRows
private theorem box27929_6_gram5_right_eq : splitChild? row27929Orientation.signs box27929_6_gram1_right 0 0 3 7 (70838004121503) true = box27929_6_gram5_right := by decide +kernel

private def box27929_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram5_left.bind (run row27929Orientation.signs 6 0x91758673957385b775b37130))).map Grid.toRows)
private def box27929_6_gram6_run0 : Option (Grid 12) := box27929_6_gram6_run0Rows.map Grid.ofRows
private theorem box27929_6_gram6_run0_eq : (box27929_6_gram5_left.bind (run row27929Orientation.signs 6 0x91758673957385b775b37130)) = box27929_6_gram6_run0 := by decide +kernel

private theorem box27929_6_gram6_run : box27929_6_gram5_left.bind (run row27929Orientation.signs 6 0x91758673957385b775b37130) = box27929_6_gram6_run0 :=
  box27929_6_gram6_run0_eq

private def box27929_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram6_run0 0 0 0 7 (104046285697644) false).map Grid.toRows)
private def box27929_6_gram6_left : Option (Grid 12) := box27929_6_gram6_leftRows.map Grid.ofRows
private theorem box27929_6_gram6_left_eq : splitChild? row27929Orientation.signs box27929_6_gram6_run0 0 0 0 7 (104046285697644) false = box27929_6_gram6_left := by decide +kernel

private def box27929_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram6_run0 0 0 0 7 (104046285697644) true).map Grid.toRows)
private def box27929_6_gram6_right : Option (Grid 12) := box27929_6_gram6_rightRows.map Grid.ofRows
private theorem box27929_6_gram6_right_eq : splitChild? row27929Orientation.signs box27929_6_gram6_run0 0 0 0 7 (104046285697644) true = box27929_6_gram6_right := by decide +kernel

private def box27929_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram6_left.bind (run row27929Orientation.signs 26 0xa17575a4a174a7547154547154a885b7a78571545471754154a885b771545471754154a885b7754154a8a5969510907350737130))).map Grid.toRows)
private def box27929_6_gram7_run0 : Option (Grid 12) := box27929_6_gram7_run0Rows.map Grid.ofRows
private theorem box27929_6_gram7_run0_eq : (box27929_6_gram6_left.bind (run row27929Orientation.signs 26 0xa17575a4a174a7547154547154a885b7a78571545471754154a885b771545471754154a885b7754154a8a5969510907350737130)) = box27929_6_gram7_run0 := by decide +kernel

private theorem box27929_6_gram7_run : box27929_6_gram6_left.bind (run row27929Orientation.signs 26 0xa17575a4a174a7547154547154a885b7a78571545471754154a885b771545471754154a885b7754154a8a5969510907350737130) = box27929_6_gram7_run0 :=
  box27929_6_gram7_run0_eq

def box27929_6_gram7 : Tree 12 := .close 26 0xa17575a4a174a7547154547154a885b7a78571545471754154a885b771545471754154a885b7754154a8a5969510907350737130
private theorem box27929_6_gram7_checked : box27929_6_gram7.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27929_6_gram7_run (by decide +kernel)

private def box27929_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram6_right.bind (run row27929Orientation.signs 32 0x64a8b28761b571946094b6736072b13286914091827194a09470631064a8b28761b57194609476b3b673a062b13286914091827194a094706310b28761b571946094b673a0624091827194a0631064a871946072a0628691409194a076b3b6736072a062409194a0631060a976b3b6736072a062a091409194a0631060a954a885b7a19661b576b3b6737532b132a0915263a06276323270631061a93297a596a19661b564a59573607370926072b132a29182912190927091309720a596957676b3b673b2735273907276323270))).map Grid.toRows)
private def box27929_6_gram8_run0 : Option (Grid 12) := box27929_6_gram8_run0Rows.map Grid.ofRows
private theorem box27929_6_gram8_run0_eq : (box27929_6_gram6_right.bind (run row27929Orientation.signs 32 0x64a8b28761b571946094b6736072b13286914091827194a09470631064a8b28761b57194609476b3b673a062b13286914091827194a094706310b28761b571946094b673a0624091827194a0631064a871946072a0628691409194a076b3b6736072a062409194a0631060a976b3b6736072a062a091409194a0631060a954a885b7a19661b576b3b6737532b132a0915263a06276323270631061a93297a596a19661b564a59573607370926072b132a29182912190927091309720a596957676b3b673b2735273907276323270)) = box27929_6_gram8_run0 := by decide +kernel

private def box27929_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram8_run0.bind (run row27929Orientation.signs 32 0x64a8b28761b571946094b6736072b13286914091827194a09470631064a8b28761b57194609476b3b673a062b13286914091827194a094706310b28761b571946094b673a0624091827194a0631064a871946072a0628691409194a076b3b6736072a062409194a0631060a976b3b6736072a062a091409194a0631060a954a885b7a19661b576b3b6737532b132))).map Grid.toRows)
private def box27929_6_gram8_run32 : Option (Grid 12) := box27929_6_gram8_run32Rows.map Grid.ofRows
private theorem box27929_6_gram8_run32_eq : (box27929_6_gram8_run0.bind (run row27929Orientation.signs 32 0x64a8b28761b571946094b6736072b13286914091827194a09470631064a8b28761b57194609476b3b673a062b13286914091827194a094706310b28761b571946094b673a0624091827194a0631064a871946072a0628691409194a076b3b6736072a062409194a0631060a976b3b6736072a062a091409194a0631060a954a885b7a19661b576b3b6737532b132)) = box27929_6_gram8_run32 := by decide +kernel

private def box27929_6_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram8_run32.bind (run row27929Orientation.signs 32 0x64a8b28761b571946094b6736072b13286914091827194a09470631064a8b28761b57194609476b3b673a062b13286914091827194a094706310b28761b571946094b673a0624091827194a06310))).map Grid.toRows)
private def box27929_6_gram8_run64 : Option (Grid 12) := box27929_6_gram8_run64Rows.map Grid.ofRows
private theorem box27929_6_gram8_run64_eq : (box27929_6_gram8_run32.bind (run row27929Orientation.signs 32 0x64a8b28761b571946094b6736072b13286914091827194a09470631064a8b28761b57194609476b3b673a062b13286914091827194a094706310b28761b571946094b673a0624091827194a06310)) = box27929_6_gram8_run64 := by decide +kernel

private def box27929_6_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram8_run64.bind (run row27929Orientation.signs 7 0x64a8b28761b571946094b6736072))).map Grid.toRows)
private def box27929_6_gram8_run96 : Option (Grid 12) := box27929_6_gram8_run96Rows.map Grid.ofRows
private theorem box27929_6_gram8_run96_eq : (box27929_6_gram8_run64.bind (run row27929Orientation.signs 7 0x64a8b28761b571946094b6736072)) = box27929_6_gram8_run96 := by decide +kernel

private theorem box27929_6_gram8_run : box27929_6_gram6_right.bind (run row27929Orientation.signs 103 0x64a8b28761b571946094b6736072b13286914091827194a09470631064a8b28761b57194609476b3b673a062b13286914091827194a094706310b28761b571946094b673a0624091827194a0631064a871946072a0628691409194a076b3b6736072a062409194a0631060a976b3b6736072a062a091409194a0631060a954a885b7a19661b576b3b6737532b132a0915263a06276323270631061a93297a596a19661b564a59573607370926072b132a29182912190927091309720a596957676b3b673b2735273907276323270) = box27929_6_gram8_run96 :=
  run_from_eq row27929Orientation.signs 32 71 0x64a8b28761b571946094b6736072b13286914091827194a09470631064a8b28761b57194609476b3b673a062b13286914091827194a094706310b28761b571946094b673a0624091827194a0631064a871946072a0628691409194a076b3b6736072a062409194a0631060a976b3b6736072a062a091409194a0631060a954a885b7a19661b576b3b6737532b132a0915263a06276323270631061a93297a596a19661b564a59573607370926072b132a29182912190927091309720a596957676b3b673b2735273907276323270 box27929_6_gram8_run0_eq (run_from_eq row27929Orientation.signs 32 39 0x64a8b28761b571946094b6736072b13286914091827194a09470631064a8b28761b57194609476b3b673a062b13286914091827194a094706310b28761b571946094b673a0624091827194a0631064a871946072a0628691409194a076b3b6736072a062409194a0631060a976b3b6736072a062a091409194a0631060a954a885b7a19661b576b3b6737532b132 box27929_6_gram8_run32_eq (run_from_eq row27929Orientation.signs 32 7 0x64a8b28761b571946094b6736072b13286914091827194a09470631064a8b28761b57194609476b3b673a062b13286914091827194a094706310b28761b571946094b673a0624091827194a06310 box27929_6_gram8_run64_eq (box27929_6_gram8_run96_eq)))

private def box27929_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram8_run96 0 0 3 7 (48187109742757) false).map Grid.toRows)
private def box27929_6_gram8_left : Option (Grid 12) := box27929_6_gram8_leftRows.map Grid.ofRows
private theorem box27929_6_gram8_left_eq : splitChild? row27929Orientation.signs box27929_6_gram8_run96 0 0 3 7 (48187109742757) false = box27929_6_gram8_left := by decide +kernel

private def box27929_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram8_run96 0 0 3 7 (48187109742757) true).map Grid.toRows)
private def box27929_6_gram8_right : Option (Grid 12) := box27929_6_gram8_rightRows.map Grid.ofRows
private theorem box27929_6_gram8_right_eq : splitChild? row27929Orientation.signs box27929_6_gram8_run96 0 0 3 7 (48187109742757) true = box27929_6_gram8_right := by decide +kernel

private def box27929_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram8_left.bind (run row27929Orientation.signs 20 0x21a6a296a27661b5b6756174a75476b375b3b673927375637632b1325471a7417541327071306310))).map Grid.toRows)
private def box27929_6_gram9_run0 : Option (Grid 12) := box27929_6_gram9_run0Rows.map Grid.ofRows
private theorem box27929_6_gram9_run0_eq : (box27929_6_gram8_left.bind (run row27929Orientation.signs 20 0x21a6a296a27661b5b6756174a75476b375b3b673927375637632b1325471a7417541327071306310)) = box27929_6_gram9_run0 := by decide +kernel

private theorem box27929_6_gram9_run : box27929_6_gram8_left.bind (run row27929Orientation.signs 20 0x21a6a296a27661b5b6756174a75476b375b3b673927375637632b1325471a7417541327071306310) = box27929_6_gram9_run0 :=
  box27929_6_gram9_run0_eq

def box27929_6_gram9 : Tree 12 := .close 20 0x21a6a296a27661b5b6756174a75476b375b3b673927375637632b1325471a7417541327071306310
private theorem box27929_6_gram9_checked : box27929_6_gram9.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27929_6_gram9_run (by decide +kernel)

private def box27929_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram8_right.bind (run row27929Orientation.signs 6 0x709697839083807360737632))).map Grid.toRows)
private def box27929_6_gram10_run0 : Option (Grid 12) := box27929_6_gram10_run0Rows.map Grid.ofRows
private theorem box27929_6_gram10_run0_eq : (box27929_6_gram8_right.bind (run row27929Orientation.signs 6 0x709697839083807360737632)) = box27929_6_gram10_run0 := by decide +kernel

private theorem box27929_6_gram10_run : box27929_6_gram8_right.bind (run row27929Orientation.signs 6 0x709697839083807360737632) = box27929_6_gram10_run0 :=
  box27929_6_gram10_run0_eq

def box27929_6_gram10 : Tree 12 := .close 6 0x709697839083807360737632
private theorem box27929_6_gram10_checked : box27929_6_gram10.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27929_6_gram10_run (by decide +kernel)

def box27929_6_gram8 : Tree 12 := .split 103 0x64a8b28761b571946094b6736072b13286914091827194a09470631064a8b28761b57194609476b3b673a062b13286914091827194a094706310b28761b571946094b673a0624091827194a0631064a871946072a0628691409194a076b3b6736072a062409194a0631060a976b3b6736072a062a091409194a0631060a954a885b7a19661b576b3b6737532b132a0915263a06276323270631061a93297a596a19661b564a59573607370926072b132a29182912190927091309720a596957676b3b673b2735273907276323270 3 7 (48187109742757) box27929_6_gram9 box27929_6_gram10
private theorem box27929_6_gram8_checked : box27929_6_gram8.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27929_6_gram8_run box27929_6_gram8_left_eq box27929_6_gram8_right_eq box27929_6_gram9_checked box27929_6_gram10_checked

def box27929_6_gram6 : Tree 12 := .split 6 0x91758673957385b775b37130 0 7 (104046285697644) box27929_6_gram7 box27929_6_gram8
private theorem box27929_6_gram6_checked : box27929_6_gram6.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27929_6_gram6_run box27929_6_gram6_left_eq box27929_6_gram6_right_eq box27929_6_gram7_checked box27929_6_gram8_checked

private def box27929_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram5_right.bind (run row27929Orientation.signs 12 0x321052b38293213032102130321021303297b38797833270))).map Grid.toRows)
private def box27929_6_gram11_run0 : Option (Grid 12) := box27929_6_gram11_run0Rows.map Grid.ofRows
private theorem box27929_6_gram11_run0_eq : (box27929_6_gram5_right.bind (run row27929Orientation.signs 12 0x321052b38293213032102130321021303297b38797833270)) = box27929_6_gram11_run0 := by decide +kernel

private theorem box27929_6_gram11_run : box27929_6_gram5_right.bind (run row27929Orientation.signs 12 0x321052b38293213032102130321021303297b38797833270) = box27929_6_gram11_run0 :=
  box27929_6_gram11_run0_eq

private def box27929_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram11_run0 0 0 3 7 (93488898500248) false).map Grid.toRows)
private def box27929_6_gram11_left : Option (Grid 12) := box27929_6_gram11_leftRows.map Grid.ofRows
private theorem box27929_6_gram11_left_eq : splitChild? row27929Orientation.signs box27929_6_gram11_run0 0 0 3 7 (93488898500248) false = box27929_6_gram11_left := by decide +kernel

private def box27929_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram11_run0 0 0 3 7 (93488898500248) true).map Grid.toRows)
private def box27929_6_gram11_right : Option (Grid 12) := box27929_6_gram11_rightRows.map Grid.ofRows
private theorem box27929_6_gram11_right_eq : splitChild? row27929Orientation.signs box27929_6_gram11_run0 0 0 3 7 (93488898500248) true = box27929_6_gram11_right := by decide +kernel

private def box27929_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram11_left.bind (run row27929Orientation.signs 5 0x70937092907297839073))).map Grid.toRows)
private def box27929_6_gram12_run0 : Option (Grid 12) := box27929_6_gram12_run0Rows.map Grid.ofRows
private theorem box27929_6_gram12_run0_eq : (box27929_6_gram11_left.bind (run row27929Orientation.signs 5 0x70937092907297839073)) = box27929_6_gram12_run0 := by decide +kernel

private theorem box27929_6_gram12_run : box27929_6_gram11_left.bind (run row27929Orientation.signs 5 0x70937092907297839073) = box27929_6_gram12_run0 :=
  box27929_6_gram12_run0_eq

def box27929_6_gram12 : Tree 12 := .close 5 0x70937092907297839073
private theorem box27929_6_gram12_checked : box27929_6_gram12.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box27929_6_gram12_run (by decide +kernel)

private def box27929_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram11_right.bind (run row27929Orientation.signs 8 0xb352523121303297b387b28797838273))).map Grid.toRows)
private def box27929_6_gram13_run0 : Option (Grid 12) := box27929_6_gram13_run0Rows.map Grid.ofRows
private theorem box27929_6_gram13_run0_eq : (box27929_6_gram11_right.bind (run row27929Orientation.signs 8 0xb352523121303297b387b28797838273)) = box27929_6_gram13_run0 := by decide +kernel

private theorem box27929_6_gram13_run : box27929_6_gram11_right.bind (run row27929Orientation.signs 8 0xb352523121303297b387b28797838273) = box27929_6_gram13_run0 :=
  box27929_6_gram13_run0_eq

def box27929_6_gram13 : Tree 12 := .close 8 0xb352523121303297b387b28797838273
private theorem box27929_6_gram13_checked : box27929_6_gram13.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box27929_6_gram13_run (by decide +kernel)

def box27929_6_gram11 : Tree 12 := .split 12 0x321052b38293213032102130321021303297b38797833270 3 7 (93488898500248) box27929_6_gram12 box27929_6_gram13
private theorem box27929_6_gram11_checked : box27929_6_gram11.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27929_6_gram11_run box27929_6_gram11_left_eq box27929_6_gram11_right_eq box27929_6_gram12_checked box27929_6_gram13_checked

def box27929_6_gram5 : Tree 12 := .split 0 0x0 3 7 (70838004121503) box27929_6_gram6 box27929_6_gram11
private theorem box27929_6_gram5_checked : box27929_6_gram5.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27929_6_gram5_run box27929_6_gram5_left_eq box27929_6_gram5_right_eq box27929_6_gram6_checked box27929_6_gram11_checked

def box27929_6_gram1 : Tree 12 := .split 3 0x54a885b775b3 0 7 (77306659759406) box27929_6_gram2 box27929_6_gram5
private theorem box27929_6_gram1_checked : box27929_6_gram1.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27929_6_gram1_run box27929_6_gram1_left_eq box27929_6_gram1_right_eq box27929_6_gram2_checked box27929_6_gram5_checked

private theorem box27929_6_gram14_run : box27929_6_gram0_right.bind (run row27929Orientation.signs 0 0x0) = box27929_6_gram0_right :=
  run_from_zero row27929Orientation.signs 0 box27929_6_gram0_right

private def box27929_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram0_right 0 0 0 7 (77306659759406) false).map Grid.toRows)
private def box27929_6_gram14_left : Option (Grid 12) := box27929_6_gram14_leftRows.map Grid.ofRows
private theorem box27929_6_gram14_left_eq : splitChild? row27929Orientation.signs box27929_6_gram0_right 0 0 0 7 (77306659759406) false = box27929_6_gram14_left := by decide +kernel

private def box27929_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram0_right 0 0 0 7 (77306659759406) true).map Grid.toRows)
private def box27929_6_gram14_right : Option (Grid 12) := box27929_6_gram14_rightRows.map Grid.ofRows
private theorem box27929_6_gram14_right_eq : splitChild? row27929Orientation.signs box27929_6_gram0_right 0 0 0 7 (77306659759406) true = box27929_6_gram14_right := by decide +kernel

private def box27929_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram14_left.bind (run row27929Orientation.signs 2 0x31203270))).map Grid.toRows)
private def box27929_6_gram15_run0 : Option (Grid 12) := box27929_6_gram15_run0Rows.map Grid.ofRows
private theorem box27929_6_gram15_run0_eq : (box27929_6_gram14_left.bind (run row27929Orientation.signs 2 0x31203270)) = box27929_6_gram15_run0 := by decide +kernel

private theorem box27929_6_gram15_run : box27929_6_gram14_left.bind (run row27929Orientation.signs 2 0x31203270) = box27929_6_gram15_run0 :=
  box27929_6_gram15_run0_eq

def box27929_6_gram15 : Tree 12 := .close 2 0x31203270
private theorem box27929_6_gram15_checked : box27929_6_gram15.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box27929_6_gram15_run (by decide +kernel)

private def box27929_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram14_right.bind (run row27929Orientation.signs 4 0x3210213032103270))).map Grid.toRows)
private def box27929_6_gram16_run0 : Option (Grid 12) := box27929_6_gram16_run0Rows.map Grid.ofRows
private theorem box27929_6_gram16_run0_eq : (box27929_6_gram14_right.bind (run row27929Orientation.signs 4 0x3210213032103270)) = box27929_6_gram16_run0 := by decide +kernel

private theorem box27929_6_gram16_run : box27929_6_gram14_right.bind (run row27929Orientation.signs 4 0x3210213032103270) = box27929_6_gram16_run0 :=
  box27929_6_gram16_run0_eq

private def box27929_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram16_run0 0 0 3 7 (156996709940799) false).map Grid.toRows)
private def box27929_6_gram16_left : Option (Grid 12) := box27929_6_gram16_leftRows.map Grid.ofRows
private theorem box27929_6_gram16_left_eq : splitChild? row27929Orientation.signs box27929_6_gram16_run0 0 0 3 7 (156996709940799) false = box27929_6_gram16_left := by decide +kernel

private def box27929_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_6_gram16_run0 0 0 3 7 (156996709940799) true).map Grid.toRows)
private def box27929_6_gram16_right : Option (Grid 12) := box27929_6_gram16_rightRows.map Grid.ofRows
private theorem box27929_6_gram16_right_eq : splitChild? row27929Orientation.signs box27929_6_gram16_run0 0 0 3 7 (156996709940799) true = box27929_6_gram16_right := by decide +kernel

private def box27929_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram16_left.bind (run row27929Orientation.signs 6 0x328782933210213032979783))).map Grid.toRows)
private def box27929_6_gram17_run0 : Option (Grid 12) := box27929_6_gram17_run0Rows.map Grid.ofRows
private theorem box27929_6_gram17_run0_eq : (box27929_6_gram16_left.bind (run row27929Orientation.signs 6 0x328782933210213032979783)) = box27929_6_gram17_run0 := by decide +kernel

private theorem box27929_6_gram17_run : box27929_6_gram16_left.bind (run row27929Orientation.signs 6 0x328782933210213032979783) = box27929_6_gram17_run0 :=
  box27929_6_gram17_run0_eq

def box27929_6_gram17 : Tree 12 := .close 6 0x328782933210213032979783
private theorem box27929_6_gram17_checked : box27929_6_gram17.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box27929_6_gram17_run (by decide +kernel)

private def box27929_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_6_gram16_right.bind (run row27929Orientation.signs 7 0xb187b17575637163637175317130))).map Grid.toRows)
private def box27929_6_gram18_run0 : Option (Grid 12) := box27929_6_gram18_run0Rows.map Grid.ofRows
private theorem box27929_6_gram18_run0_eq : (box27929_6_gram16_right.bind (run row27929Orientation.signs 7 0xb187b17575637163637175317130)) = box27929_6_gram18_run0 := by decide +kernel

private theorem box27929_6_gram18_run : box27929_6_gram16_right.bind (run row27929Orientation.signs 7 0xb187b17575637163637175317130) = box27929_6_gram18_run0 :=
  box27929_6_gram18_run0_eq

def box27929_6_gram18 : Tree 12 := .close 7 0xb187b17575637163637175317130
private theorem box27929_6_gram18_checked : box27929_6_gram18.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box27929_6_gram18_run (by decide +kernel)

def box27929_6_gram16 : Tree 12 := .split 4 0x3210213032103270 3 7 (156996709940799) box27929_6_gram17 box27929_6_gram18
private theorem box27929_6_gram16_checked : box27929_6_gram16.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box27929_6_gram16_run box27929_6_gram16_left_eq box27929_6_gram16_right_eq box27929_6_gram17_checked box27929_6_gram18_checked

def box27929_6_gram14 : Tree 12 := .split 0 0x0 0 7 (77306659759406) box27929_6_gram15 box27929_6_gram16
private theorem box27929_6_gram14_checked : box27929_6_gram14.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27929_6_gram14_run box27929_6_gram14_left_eq box27929_6_gram14_right_eq box27929_6_gram15_checked box27929_6_gram16_checked

def box27929_6_gram0 : Tree 12 := .split 4 0xa1847563b6537092 3 7 (116139792878994) box27929_6_gram1 box27929_6_gram14
private theorem box27929_6_gram0_checked : box27929_6_gram0.checkToFrom row27929Orientation.signs (fun _ => false) box27929_6_start = true :=
  Tree.checkToFrom_split_eq box27929_6_gram0_run box27929_6_gram0_left_eq box27929_6_gram0_right_eq box27929_6_gram1_checked box27929_6_gram14_checked

def box27929_6 : CoherenceTree 12 := .box box27929_6_gram0

theorem box27929_6_checked : box27929_6.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27929Pattern) (s := row27929Orientation.signs) (cuts := row27929Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27929_6_gram0)
    box27929_6_start_eq box27929_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
