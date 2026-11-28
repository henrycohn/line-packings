module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12263 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12263_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12263Pattern row12263Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12263_3_start : Option (Grid 12) := box12263_3_startRows.map Grid.ofRows
private theorem box12263_3_start_eq : (some (angleStart row12263Pattern row12263Cuts (204896190859312, 205265626766245))) = box12263_3_start := by decide +kernel

private def box12263_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_start.bind (run row12263Orientation.signs 12 0x92712130321043912130321072b6b976a974917421303210))).map Grid.toRows)
private def box12263_3_gram0_run0 : Option (Grid 12) := box12263_3_gram0_run0Rows.map Grid.ofRows
private theorem box12263_3_gram0_run0_eq : (box12263_3_start.bind (run row12263Orientation.signs 12 0x92712130321043912130321072b6b976a974917421303210)) = box12263_3_gram0_run0 := by decide +kernel

private theorem box12263_3_gram0_run : box12263_3_start.bind (run row12263Orientation.signs 12 0x92712130321043912130321072b6b976a974917421303210) = box12263_3_gram0_run0 :=
  box12263_3_gram0_run0_eq

private def box12263_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram0_run0 0 0 6 8 (-111046945961444) false).map Grid.toRows)
private def box12263_3_gram0_left : Option (Grid 12) := box12263_3_gram0_leftRows.map Grid.ofRows
private theorem box12263_3_gram0_left_eq : splitChild? row12263Orientation.signs box12263_3_gram0_run0 0 0 6 8 (-111046945961444) false = box12263_3_gram0_left := by decide +kernel

private def box12263_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram0_run0 0 0 6 8 (-111046945961444) true).map Grid.toRows)
private def box12263_3_gram0_right : Option (Grid 12) := box12263_3_gram0_rightRows.map Grid.ofRows
private theorem box12263_3_gram0_right_eq : splitChild? row12263Orientation.signs box12263_3_gram0_run0 0 0 6 8 (-111046945961444) true = box12263_3_gram0_right := by decide +kernel

private def box12263_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_gram0_left.bind (run row12263Orientation.signs 28 0x8120829686929280829692717291213032808296927121303280829692719041403121303280431082969271403121304310403132808296))).map Grid.toRows)
private def box12263_3_gram1_run0 : Option (Grid 12) := box12263_3_gram1_run0Rows.map Grid.ofRows
private theorem box12263_3_gram1_run0_eq : (box12263_3_gram0_left.bind (run row12263Orientation.signs 28 0x8120829686929280829692717291213032808296927121303280829692719041403121303280431082969271403121304310403132808296)) = box12263_3_gram1_run0 := by decide +kernel

private theorem box12263_3_gram1_run : box12263_3_gram0_left.bind (run row12263Orientation.signs 28 0x8120829686929280829692717291213032808296927121303280829692719041403121303280431082969271403121304310403132808296) = box12263_3_gram1_run0 :=
  box12263_3_gram1_run0_eq

def box12263_3_gram1 : Tree 12 := .close 28 0x8120829686929280829692717291213032808296927121303280829692719041403121303280431082969271403121304310403132808296
private theorem box12263_3_gram1_checked : box12263_3_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box12263_3_gram1_run (by decide +kernel)

private def box12263_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_gram0_right.bind (run row12263Orientation.signs 12 0x819393419580431090414031431040314310403143104031))).map Grid.toRows)
private def box12263_3_gram2_run0 : Option (Grid 12) := box12263_3_gram2_run0Rows.map Grid.ofRows
private theorem box12263_3_gram2_run0_eq : (box12263_3_gram0_right.bind (run row12263Orientation.signs 12 0x819393419580431090414031431040314310403143104031)) = box12263_3_gram2_run0 := by decide +kernel

private theorem box12263_3_gram2_run : box12263_3_gram0_right.bind (run row12263Orientation.signs 12 0x819393419580431090414031431040314310403143104031) = box12263_3_gram2_run0 :=
  box12263_3_gram2_run0_eq

private def box12263_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram2_run0 0 0 8 11 (-111046945961444) false).map Grid.toRows)
private def box12263_3_gram2_left : Option (Grid 12) := box12263_3_gram2_leftRows.map Grid.ofRows
private theorem box12263_3_gram2_left_eq : splitChild? row12263Orientation.signs box12263_3_gram2_run0 0 0 8 11 (-111046945961444) false = box12263_3_gram2_left := by decide +kernel

private def box12263_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram2_run0 0 0 8 11 (-111046945961444) true).map Grid.toRows)
private def box12263_3_gram2_right : Option (Grid 12) := box12263_3_gram2_rightRows.map Grid.ofRows
private theorem box12263_3_gram2_right_eq : splitChild? row12263Orientation.signs box12263_3_gram2_run0 0 0 8 11 (-111046945961444) true = box12263_3_gram2_right := by decide +kernel

private def box12263_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_gram2_left.bind (run row12263Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12263_3_gram3_run0 : Option (Grid 12) := box12263_3_gram3_run0Rows.map Grid.ofRows
private theorem box12263_3_gram3_run0_eq : (box12263_3_gram2_left.bind (run row12263Orientation.signs 1 0x82b5)) = box12263_3_gram3_run0 := by decide +kernel

private theorem box12263_3_gram3_run : box12263_3_gram2_left.bind (run row12263Orientation.signs 1 0x82b5) = box12263_3_gram3_run0 :=
  box12263_3_gram3_run0_eq

private def box12263_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram3_run0 0 0 6 8 (-63937605559043) false).map Grid.toRows)
private def box12263_3_gram3_left : Option (Grid 12) := box12263_3_gram3_leftRows.map Grid.ofRows
private theorem box12263_3_gram3_left_eq : splitChild? row12263Orientation.signs box12263_3_gram3_run0 0 0 6 8 (-63937605559043) false = box12263_3_gram3_left := by decide +kernel

private def box12263_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram3_run0 0 0 6 8 (-63937605559043) true).map Grid.toRows)
private def box12263_3_gram3_right : Option (Grid 12) := box12263_3_gram3_rightRows.map Grid.ofRows
private theorem box12263_3_gram3_right_eq : splitChild? row12263Orientation.signs box12263_3_gram3_run0 0 0 6 8 (-63937605559043) true = box12263_3_gram3_right := by decide +kernel

private def box12263_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_gram3_left.bind (run row12263Orientation.signs 32 0x4032439142913291927172619341403197219321432161302130321042ba63b7429772b632762176b285b3a29271324061302130321042ba63b74297219772b68296a276b2856072927163ba72b68296b3a2927172baa2b6b28561988296))).map Grid.toRows)
private def box12263_3_gram4_run0 : Option (Grid 12) := box12263_3_gram4_run0Rows.map Grid.ofRows
private theorem box12263_3_gram4_run0_eq : (box12263_3_gram3_left.bind (run row12263Orientation.signs 32 0x4032439142913291927172619341403197219321432161302130321042ba63b7429772b632762176b285b3a29271324061302130321042ba63b74297219772b68296a276b2856072927163ba72b68296b3a2927172baa2b6b28561988296)) = box12263_3_gram4_run0 := by decide +kernel

private def box12263_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_gram4_run0.bind (run row12263Orientation.signs 15 0x4032439142913291927172619341403197219321432161302130321042ba))).map Grid.toRows)
private def box12263_3_gram4_run32 : Option (Grid 12) := box12263_3_gram4_run32Rows.map Grid.ofRows
private theorem box12263_3_gram4_run32_eq : (box12263_3_gram4_run0.bind (run row12263Orientation.signs 15 0x4032439142913291927172619341403197219321432161302130321042ba)) = box12263_3_gram4_run32 := by decide +kernel

private theorem box12263_3_gram4_run : box12263_3_gram3_left.bind (run row12263Orientation.signs 47 0x4032439142913291927172619341403197219321432161302130321042ba63b7429772b632762176b285b3a29271324061302130321042ba63b74297219772b68296a276b2856072927163ba72b68296b3a2927172baa2b6b28561988296) = box12263_3_gram4_run32 :=
  run_from_eq row12263Orientation.signs 32 15 0x4032439142913291927172619341403197219321432161302130321042ba63b7429772b632762176b285b3a29271324061302130321042ba63b74297219772b68296a276b2856072927163ba72b68296b3a2927172baa2b6b28561988296 box12263_3_gram4_run0_eq (box12263_3_gram4_run32_eq)

def box12263_3_gram4 : Tree 12 := .close 47 0x4032439142913291927172619341403197219321432161302130321042ba63b7429772b632762176b285b3a29271324061302130321042ba63b74297219772b68296a276b2856072927163ba72b68296b3a2927172baa2b6b28561988296
private theorem box12263_3_gram4_checked : box12263_3_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box12263_3_gram4_run (by decide +kernel)

private theorem box12263_3_gram5_run : box12263_3_gram3_right.bind (run row12263Orientation.signs 0 0x0) = box12263_3_gram3_right :=
  run_from_zero row12263Orientation.signs 0 box12263_3_gram3_right

private def box12263_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram3_right 0 0 8 11 (-158156286363845) false).map Grid.toRows)
private def box12263_3_gram5_left : Option (Grid 12) := box12263_3_gram5_leftRows.map Grid.ofRows
private theorem box12263_3_gram5_left_eq : splitChild? row12263Orientation.signs box12263_3_gram3_right 0 0 8 11 (-158156286363845) false = box12263_3_gram5_left := by decide +kernel

private def box12263_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram3_right 0 0 8 11 (-158156286363845) true).map Grid.toRows)
private def box12263_3_gram5_right : Option (Grid 12) := box12263_3_gram5_rightRows.map Grid.ofRows
private theorem box12263_3_gram5_right_eq : splitChild? row12263Orientation.signs box12263_3_gram3_right 0 0 8 11 (-158156286363845) true = box12263_3_gram5_right := by decide +kernel

private def box12263_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_gram5_left.bind (run row12263Orientation.signs 2 0x82b5b2a5))).map Grid.toRows)
private def box12263_3_gram6_run0 : Option (Grid 12) := box12263_3_gram6_run0Rows.map Grid.ofRows
private theorem box12263_3_gram6_run0_eq : (box12263_3_gram5_left.bind (run row12263Orientation.signs 2 0x82b5b2a5)) = box12263_3_gram6_run0 := by decide +kernel

private theorem box12263_3_gram6_run : box12263_3_gram5_left.bind (run row12263Orientation.signs 2 0x82b5b2a5) = box12263_3_gram6_run0 :=
  box12263_3_gram6_run0_eq

private def box12263_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram6_run0 0 0 6 8 (-40382935357843) false).map Grid.toRows)
private def box12263_3_gram6_left : Option (Grid 12) := box12263_3_gram6_leftRows.map Grid.ofRows
private theorem box12263_3_gram6_left_eq : splitChild? row12263Orientation.signs box12263_3_gram6_run0 0 0 6 8 (-40382935357843) false = box12263_3_gram6_left := by decide +kernel

private def box12263_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram6_run0 0 0 6 8 (-40382935357843) true).map Grid.toRows)
private def box12263_3_gram6_right : Option (Grid 12) := box12263_3_gram6_rightRows.map Grid.ofRows
private theorem box12263_3_gram6_right_eq : splitChild? row12263Orientation.signs box12263_3_gram6_run0 0 0 6 8 (-40382935357843) true = box12263_3_gram6_right := by decide +kernel

private def box12263_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_gram6_left.bind (run row12263Orientation.signs 22 0xb296928682b5b985b2859562927121303210219772b6b2968296b9859562729192712130321065b821979286))).map Grid.toRows)
private def box12263_3_gram7_run0 : Option (Grid 12) := box12263_3_gram7_run0Rows.map Grid.ofRows
private theorem box12263_3_gram7_run0_eq : (box12263_3_gram6_left.bind (run row12263Orientation.signs 22 0xb296928682b5b985b2859562927121303210219772b6b2968296b9859562729192712130321065b821979286)) = box12263_3_gram7_run0 := by decide +kernel

private theorem box12263_3_gram7_run : box12263_3_gram6_left.bind (run row12263Orientation.signs 22 0xb296928682b5b985b2859562927121303210219772b6b2968296b9859562729192712130321065b821979286) = box12263_3_gram7_run0 :=
  box12263_3_gram7_run0_eq

def box12263_3_gram7 : Tree 12 := .close 22 0xb296928682b5b985b2859562927121303210219772b6b2968296b9859562729192712130321065b821979286
private theorem box12263_3_gram7_checked : box12263_3_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box12263_3_gram7_run (by decide +kernel)

private def box12263_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_gram6_right.bind (run row12263Orientation.signs 18 0x327663827291927121303210219772b6b28682b5927121303210219772b6b28682b5b286))).map Grid.toRows)
private def box12263_3_gram8_run0 : Option (Grid 12) := box12263_3_gram8_run0Rows.map Grid.ofRows
private theorem box12263_3_gram8_run0_eq : (box12263_3_gram6_right.bind (run row12263Orientation.signs 18 0x327663827291927121303210219772b6b28682b5927121303210219772b6b28682b5b286)) = box12263_3_gram8_run0 := by decide +kernel

private theorem box12263_3_gram8_run : box12263_3_gram6_right.bind (run row12263Orientation.signs 18 0x327663827291927121303210219772b6b28682b5927121303210219772b6b28682b5b286) = box12263_3_gram8_run0 :=
  box12263_3_gram8_run0_eq

def box12263_3_gram8 : Tree 12 := .close 18 0x327663827291927121303210219772b6b28682b5927121303210219772b6b28682b5b286
private theorem box12263_3_gram8_checked : box12263_3_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box12263_3_gram8_run (by decide +kernel)

def box12263_3_gram6 : Tree 12 := .split 2 0x82b5b2a5 6 8 (-40382935357843) box12263_3_gram7 box12263_3_gram8
private theorem box12263_3_gram6_checked : box12263_3_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box12263_3_gram6_run box12263_3_gram6_left_eq box12263_3_gram6_right_eq box12263_3_gram7_checked box12263_3_gram8_checked

private def box12263_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_gram5_right.bind (run row12263Orientation.signs 26 0xb28682b5b28582a33210219772b6b296927121303210219772b6b296b985927172b6b2969586b98565a8a8b6958665b8a8b787b6))).map Grid.toRows)
private def box12263_3_gram9_run0 : Option (Grid 12) := box12263_3_gram9_run0Rows.map Grid.ofRows
private theorem box12263_3_gram9_run0_eq : (box12263_3_gram5_right.bind (run row12263Orientation.signs 26 0xb28682b5b28582a33210219772b6b296927121303210219772b6b296b985927172b6b2969586b98565a8a8b6958665b8a8b787b6)) = box12263_3_gram9_run0 := by decide +kernel

private theorem box12263_3_gram9_run : box12263_3_gram5_right.bind (run row12263Orientation.signs 26 0xb28682b5b28582a33210219772b6b296927121303210219772b6b296b985927172b6b2969586b98565a8a8b6958665b8a8b787b6) = box12263_3_gram9_run0 :=
  box12263_3_gram9_run0_eq

def box12263_3_gram9 : Tree 12 := .close 26 0xb28682b5b28582a33210219772b6b296927121303210219772b6b296b985927172b6b2969586b98565a8a8b6958665b8a8b787b6
private theorem box12263_3_gram9_checked : box12263_3_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box12263_3_gram9_run (by decide +kernel)

def box12263_3_gram5 : Tree 12 := .split 0 0x0 8 11 (-158156286363845) box12263_3_gram6 box12263_3_gram9
private theorem box12263_3_gram5_checked : box12263_3_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box12263_3_gram5_run box12263_3_gram5_left_eq box12263_3_gram5_right_eq box12263_3_gram6_checked box12263_3_gram9_checked

def box12263_3_gram3 : Tree 12 := .split 1 0x82b5 6 8 (-63937605559043) box12263_3_gram4 box12263_3_gram5
private theorem box12263_3_gram3_checked : box12263_3_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box12263_3_gram3_run box12263_3_gram3_left_eq box12263_3_gram3_right_eq box12263_3_gram4_checked box12263_3_gram5_checked

private theorem box12263_3_gram10_run : box12263_3_gram2_right.bind (run row12263Orientation.signs 0 0x0) = box12263_3_gram2_right :=
  run_from_zero row12263Orientation.signs 0 box12263_3_gram2_right

private def box12263_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram2_right 0 0 6 8 (-63937605559043) false).map Grid.toRows)
private def box12263_3_gram10_left : Option (Grid 12) := box12263_3_gram10_leftRows.map Grid.ofRows
private theorem box12263_3_gram10_left_eq : splitChild? row12263Orientation.signs box12263_3_gram2_right 0 0 6 8 (-63937605559043) false = box12263_3_gram10_left := by decide +kernel

private def box12263_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram2_right 0 0 6 8 (-63937605559043) true).map Grid.toRows)
private def box12263_3_gram10_right : Option (Grid 12) := box12263_3_gram10_rightRows.map Grid.ofRows
private theorem box12263_3_gram10_right_eq : splitChild? row12263Orientation.signs box12263_3_gram2_right 0 0 6 8 (-63937605559043) true = box12263_3_gram10_right := by decide +kernel

private def box12263_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_gram10_left.bind (run row12263Orientation.signs 14 0xb8a6b896a896b986b98586b9a9b7b8a6b985a8b6b8a6a8b787b6a896))).map Grid.toRows)
private def box12263_3_gram11_run0 : Option (Grid 12) := box12263_3_gram11_run0Rows.map Grid.ofRows
private theorem box12263_3_gram11_run0_eq : (box12263_3_gram10_left.bind (run row12263Orientation.signs 14 0xb8a6b896a896b986b98586b9a9b7b8a6b985a8b6b8a6a8b787b6a896)) = box12263_3_gram11_run0 := by decide +kernel

private theorem box12263_3_gram11_run : box12263_3_gram10_left.bind (run row12263Orientation.signs 14 0xb8a6b896a896b986b98586b9a9b7b8a6b985a8b6b8a6a8b787b6a896) = box12263_3_gram11_run0 :=
  box12263_3_gram11_run0_eq

def box12263_3_gram11 : Tree 12 := .close 14 0xb8a6b896a896b986b98586b9a9b7b8a6b985a8b6b8a6a8b787b6a896
private theorem box12263_3_gram11_checked : box12263_3_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box12263_3_gram11_run (by decide +kernel)

private def box12263_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_gram10_right.bind (run row12263Orientation.signs 4 0xb2a5a8b787b6a896))).map Grid.toRows)
private def box12263_3_gram12_run0 : Option (Grid 12) := box12263_3_gram12_run0Rows.map Grid.ofRows
private theorem box12263_3_gram12_run0_eq : (box12263_3_gram10_right.bind (run row12263Orientation.signs 4 0xb2a5a8b787b6a896)) = box12263_3_gram12_run0 := by decide +kernel

private theorem box12263_3_gram12_run : box12263_3_gram10_right.bind (run row12263Orientation.signs 4 0xb2a5a8b787b6a896) = box12263_3_gram12_run0 :=
  box12263_3_gram12_run0_eq

private def box12263_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram12_run0 0 0 8 11 (-63937605559043) false).map Grid.toRows)
private def box12263_3_gram12_left : Option (Grid 12) := box12263_3_gram12_leftRows.map Grid.ofRows
private theorem box12263_3_gram12_left_eq : splitChild? row12263Orientation.signs box12263_3_gram12_run0 0 0 8 11 (-63937605559043) false = box12263_3_gram12_left := by decide +kernel

private def box12263_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_3_gram12_run0 0 0 8 11 (-63937605559043) true).map Grid.toRows)
private def box12263_3_gram12_right : Option (Grid 12) := box12263_3_gram12_rightRows.map Grid.ofRows
private theorem box12263_3_gram12_right_eq : splitChild? row12263Orientation.signs box12263_3_gram12_run0 0 0 8 11 (-63937605559043) true = box12263_3_gram12_right := by decide +kernel

private def box12263_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_gram12_left.bind (run row12263Orientation.signs 26 0x3210219772b6b29632767291923121303210219772b6b296927121303210219772b6b296b9859580903193b863b8b38787b6b985))).map Grid.toRows)
private def box12263_3_gram13_run0 : Option (Grid 12) := box12263_3_gram13_run0Rows.map Grid.ofRows
private theorem box12263_3_gram13_run0_eq : (box12263_3_gram12_left.bind (run row12263Orientation.signs 26 0x3210219772b6b29632767291923121303210219772b6b296927121303210219772b6b296b9859580903193b863b8b38787b6b985)) = box12263_3_gram13_run0 := by decide +kernel

private theorem box12263_3_gram13_run : box12263_3_gram12_left.bind (run row12263Orientation.signs 26 0x3210219772b6b29632767291923121303210219772b6b296927121303210219772b6b296b9859580903193b863b8b38787b6b985) = box12263_3_gram13_run0 :=
  box12263_3_gram13_run0_eq

def box12263_3_gram13 : Tree 12 := .close 26 0x3210219772b6b29632767291923121303210219772b6b296927121303210219772b6b296b9859580903193b863b8b38787b6b985
private theorem box12263_3_gram13_checked : box12263_3_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box12263_3_gram13_run (by decide +kernel)

private def box12263_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_3_gram12_right.bind (run row12263Orientation.signs 19 0xa89484a08490a980a986a086a083a0b29062903193b860b8b387a8b687b6b086b985b085b083))).map Grid.toRows)
private def box12263_3_gram14_run0 : Option (Grid 12) := box12263_3_gram14_run0Rows.map Grid.ofRows
private theorem box12263_3_gram14_run0_eq : (box12263_3_gram12_right.bind (run row12263Orientation.signs 19 0xa89484a08490a980a986a086a083a0b29062903193b860b8b387a8b687b6b086b985b085b083)) = box12263_3_gram14_run0 := by decide +kernel

private theorem box12263_3_gram14_run : box12263_3_gram12_right.bind (run row12263Orientation.signs 19 0xa89484a08490a980a986a086a083a0b29062903193b860b8b387a8b687b6b086b985b085b083) = box12263_3_gram14_run0 :=
  box12263_3_gram14_run0_eq

def box12263_3_gram14 : Tree 12 := .close 19 0xa89484a08490a980a986a086a083a0b29062903193b860b8b387a8b687b6b086b985b085b083
private theorem box12263_3_gram14_checked : box12263_3_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box12263_3_gram14_run (by decide +kernel)

def box12263_3_gram12 : Tree 12 := .split 4 0xb2a5a8b787b6a896 8 11 (-63937605559043) box12263_3_gram13 box12263_3_gram14
private theorem box12263_3_gram12_checked : box12263_3_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box12263_3_gram12_run box12263_3_gram12_left_eq box12263_3_gram12_right_eq box12263_3_gram13_checked box12263_3_gram14_checked

def box12263_3_gram10 : Tree 12 := .split 0 0x0 6 8 (-63937605559043) box12263_3_gram11 box12263_3_gram12
private theorem box12263_3_gram10_checked : box12263_3_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box12263_3_gram10_run box12263_3_gram10_left_eq box12263_3_gram10_right_eq box12263_3_gram11_checked box12263_3_gram12_checked

def box12263_3_gram2 : Tree 12 := .split 12 0x819393419580431090414031431040314310403143104031 8 11 (-111046945961444) box12263_3_gram3 box12263_3_gram10
private theorem box12263_3_gram2_checked : box12263_3_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_3_gram2_run box12263_3_gram2_left_eq box12263_3_gram2_right_eq box12263_3_gram3_checked box12263_3_gram10_checked

def box12263_3_gram0 : Tree 12 := .split 12 0x92712130321043912130321072b6b976a974917421303210 6 8 (-111046945961444) box12263_3_gram1 box12263_3_gram2
private theorem box12263_3_gram0_checked : box12263_3_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_3_start = true :=
  Tree.checkToFrom_split_eq box12263_3_gram0_run box12263_3_gram0_left_eq box12263_3_gram0_right_eq box12263_3_gram1_checked box12263_3_gram2_checked

def box12263_3 : CoherenceTree 12 := .box box12263_3_gram0

theorem box12263_3_checked : box12263_3.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12263_3_gram0)
    box12263_3_start_eq box12263_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
