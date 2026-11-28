module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10661 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10661_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10661Pattern row10661Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box10661_10_start : Option (Grid 12) := box10661_10_startRows.map Grid.ofRows
private theorem box10661_10_start_eq : (some (angleStart row10661Pattern row10661Cuts (208590549928640, 208959985835573))) = box10661_10_start := by decide +kernel

private def box10661_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_10_start.bind (run row10661Orientation.signs 2 0x98a69063))).map Grid.toRows)
private def box10661_10_gram0_run0 : Option (Grid 12) := box10661_10_gram0_run0Rows.map Grid.ofRows
private theorem box10661_10_gram0_run0_eq : (box10661_10_start.bind (run row10661Orientation.signs 2 0x98a69063)) = box10661_10_gram0_run0 := by decide +kernel

private theorem box10661_10_gram0_run : box10661_10_start.bind (run row10661Orientation.signs 2 0x98a69063) = box10661_10_gram0_run0 :=
  box10661_10_gram0_run0_eq

private def box10661_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_10_gram0_run0 0 0 3 9 (-118321138968951) false).map Grid.toRows)
private def box10661_10_gram0_left : Option (Grid 12) := box10661_10_gram0_leftRows.map Grid.ofRows
private theorem box10661_10_gram0_left_eq : splitChild? row10661Orientation.signs box10661_10_gram0_run0 0 0 3 9 (-118321138968951) false = box10661_10_gram0_left := by decide +kernel

private def box10661_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_10_gram0_run0 0 0 3 9 (-118321138968951) true).map Grid.toRows)
private def box10661_10_gram0_right : Option (Grid 12) := box10661_10_gram0_rightRows.map Grid.ofRows
private theorem box10661_10_gram0_right_eq : splitChild? row10661Orientation.signs box10661_10_gram0_run0 0 0 3 9 (-118321138968951) true = box10661_10_gram0_right := by decide +kernel

private def box10661_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_10_gram0_left.bind (run row10661Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10661_10_gram1_run0 : Option (Grid 12) := box10661_10_gram1_run0Rows.map Grid.ofRows
private theorem box10661_10_gram1_run0_eq : (box10661_10_gram0_left.bind (run row10661Orientation.signs 1 0x6397)) = box10661_10_gram1_run0 := by decide +kernel

private theorem box10661_10_gram1_run : box10661_10_gram0_left.bind (run row10661Orientation.signs 1 0x6397) = box10661_10_gram1_run0 :=
  box10661_10_gram1_run0_eq

def box10661_10_gram1 : Tree 12 := .close 1 0x6397
private theorem box10661_10_gram1_checked : box10661_10_gram1.checkToFrom row10661Orientation.signs (fun _ => false) box10661_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box10661_10_gram1_run (by decide +kernel)

private def box10661_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_10_gram0_right.bind (run row10661Orientation.signs 9 0x403143804310403143804310403143804031))).map Grid.toRows)
private def box10661_10_gram2_run0 : Option (Grid 12) := box10661_10_gram2_run0Rows.map Grid.ofRows
private theorem box10661_10_gram2_run0_eq : (box10661_10_gram0_right.bind (run row10661Orientation.signs 9 0x403143804310403143804310403143804031)) = box10661_10_gram2_run0 := by decide +kernel

private theorem box10661_10_gram2_run : box10661_10_gram0_right.bind (run row10661Orientation.signs 9 0x403143804310403143804310403143804031) = box10661_10_gram2_run0 :=
  box10661_10_gram2_run0_eq

private def box10661_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_10_gram2_run0 0 0 3 4 (99131397433980) false).map Grid.toRows)
private def box10661_10_gram2_left : Option (Grid 12) := box10661_10_gram2_leftRows.map Grid.ofRows
private theorem box10661_10_gram2_left_eq : splitChild? row10661Orientation.signs box10661_10_gram2_run0 0 0 3 4 (99131397433980) false = box10661_10_gram2_left := by decide +kernel

private def box10661_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_10_gram2_run0 0 0 3 4 (99131397433980) true).map Grid.toRows)
private def box10661_10_gram2_right : Option (Grid 12) := box10661_10_gram2_rightRows.map Grid.ofRows
private theorem box10661_10_gram2_right_eq : splitChild? row10661Orientation.signs box10661_10_gram2_run0 0 0 3 4 (99131397433980) true = box10661_10_gram2_right := by decide +kernel

private def box10661_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_10_gram2_left.bind (run row10661Orientation.signs 1 0x8143))).map Grid.toRows)
private def box10661_10_gram3_run0 : Option (Grid 12) := box10661_10_gram3_run0Rows.map Grid.ofRows
private theorem box10661_10_gram3_run0_eq : (box10661_10_gram2_left.bind (run row10661Orientation.signs 1 0x8143)) = box10661_10_gram3_run0 := by decide +kernel

private theorem box10661_10_gram3_run : box10661_10_gram2_left.bind (run row10661Orientation.signs 1 0x8143) = box10661_10_gram3_run0 :=
  box10661_10_gram3_run0_eq

private def box10661_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_10_gram3_run0 0 0 3 9 (-73001715535640) false).map Grid.toRows)
private def box10661_10_gram3_left : Option (Grid 12) := box10661_10_gram3_leftRows.map Grid.ofRows
private theorem box10661_10_gram3_left_eq : splitChild? row10661Orientation.signs box10661_10_gram3_run0 0 0 3 9 (-73001715535640) false = box10661_10_gram3_left := by decide +kernel

private def box10661_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_10_gram3_run0 0 0 3 9 (-73001715535640) true).map Grid.toRows)
private def box10661_10_gram3_right : Option (Grid 12) := box10661_10_gram3_rightRows.map Grid.ofRows
private theorem box10661_10_gram3_right_eq : splitChild? row10661Orientation.signs box10661_10_gram3_run0 0 0 3 9 (-73001715535640) true = box10661_10_gram3_right := by decide +kernel

private def box10661_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_10_gram3_left.bind (run row10661Orientation.signs 12 0x2130603276913260a397a796a39661847693649361939263))).map Grid.toRows)
private def box10661_10_gram4_run0 : Option (Grid 12) := box10661_10_gram4_run0Rows.map Grid.ofRows
private theorem box10661_10_gram4_run0_eq : (box10661_10_gram3_left.bind (run row10661Orientation.signs 12 0x2130603276913260a397a796a39661847693649361939263)) = box10661_10_gram4_run0 := by decide +kernel

private theorem box10661_10_gram4_run : box10661_10_gram3_left.bind (run row10661Orientation.signs 12 0x2130603276913260a397a796a39661847693649361939263) = box10661_10_gram4_run0 :=
  box10661_10_gram4_run0_eq

private def box10661_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_10_gram4_run0 0 0 3 4 (75475717222724) false).map Grid.toRows)
private def box10661_10_gram4_left : Option (Grid 12) := box10661_10_gram4_leftRows.map Grid.ofRows
private theorem box10661_10_gram4_left_eq : splitChild? row10661Orientation.signs box10661_10_gram4_run0 0 0 3 4 (75475717222724) false = box10661_10_gram4_left := by decide +kernel

private def box10661_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_10_gram4_run0 0 0 3 4 (75475717222724) true).map Grid.toRows)
private def box10661_10_gram4_right : Option (Grid 12) := box10661_10_gram4_rightRows.map Grid.ofRows
private theorem box10661_10_gram4_right_eq : splitChild? row10661Orientation.signs box10661_10_gram4_run0 0 0 3 4 (75475717222724) true = box10661_10_gram4_right := by decide +kernel

private def box10661_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_10_gram4_left.bind (run row10661Orientation.signs 7 0x6074648340836073764370434031))).map Grid.toRows)
private def box10661_10_gram5_run0 : Option (Grid 12) := box10661_10_gram5_run0Rows.map Grid.ofRows
private theorem box10661_10_gram5_run0_eq : (box10661_10_gram4_left.bind (run row10661Orientation.signs 7 0x6074648340836073764370434031)) = box10661_10_gram5_run0 := by decide +kernel

private theorem box10661_10_gram5_run : box10661_10_gram4_left.bind (run row10661Orientation.signs 7 0x6074648340836073764370434031) = box10661_10_gram5_run0 :=
  box10661_10_gram5_run0_eq

def box10661_10_gram5 : Tree 12 := .close 7 0x6074648340836073764370434031
private theorem box10661_10_gram5_checked : box10661_10_gram5.checkToFrom row10661Orientation.signs (fun _ => false) box10661_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box10661_10_gram5_run (by decide +kernel)

private def box10661_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_10_gram4_right.bind (run row10661Orientation.signs 32 0xa7b5a794746376436470a54075406320a5b7a796a076607470635062a761a041746076407540a094908460749873a163706387436543506260327691647061708740534032404210429653846184508460746493706365438043704360434031))).map Grid.toRows)
private def box10661_10_gram6_run0 : Option (Grid 12) := box10661_10_gram6_run0Rows.map Grid.ofRows
private theorem box10661_10_gram6_run0_eq : (box10661_10_gram4_right.bind (run row10661Orientation.signs 32 0xa7b5a794746376436470a54075406320a5b7a796a076607470635062a761a041746076407540a094908460749873a163706387436543506260327691647061708740534032404210429653846184508460746493706365438043704360434031)) = box10661_10_gram6_run0 := by decide +kernel

private def box10661_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_10_gram6_run0.bind (run row10661Orientation.signs 16 0xa7b5a794746376436470a54075406320a5b7a796a076607470635062a761a041))).map Grid.toRows)
private def box10661_10_gram6_run32 : Option (Grid 12) := box10661_10_gram6_run32Rows.map Grid.ofRows
private theorem box10661_10_gram6_run32_eq : (box10661_10_gram6_run0.bind (run row10661Orientation.signs 16 0xa7b5a794746376436470a54075406320a5b7a796a076607470635062a761a041)) = box10661_10_gram6_run32 := by decide +kernel

private theorem box10661_10_gram6_run : box10661_10_gram4_right.bind (run row10661Orientation.signs 48 0xa7b5a794746376436470a54075406320a5b7a796a076607470635062a761a041746076407540a094908460749873a163706387436543506260327691647061708740534032404210429653846184508460746493706365438043704360434031) = box10661_10_gram6_run32 :=
  run_from_eq row10661Orientation.signs 32 16 0xa7b5a794746376436470a54075406320a5b7a796a076607470635062a761a041746076407540a094908460749873a163706387436543506260327691647061708740534032404210429653846184508460746493706365438043704360434031 box10661_10_gram6_run0_eq (box10661_10_gram6_run32_eq)

def box10661_10_gram6 : Tree 12 := .close 48 0xa7b5a794746376436470a54075406320a5b7a796a076607470635062a761a041746076407540a094908460749873a163706387436543506260327691647061708740534032404210429653846184508460746493706365438043704360434031
private theorem box10661_10_gram6_checked : box10661_10_gram6.checkToFrom row10661Orientation.signs (fun _ => false) box10661_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box10661_10_gram6_run (by decide +kernel)

def box10661_10_gram4 : Tree 12 := .split 12 0x2130603276913260a397a796a39661847693649361939263 3 4 (75475717222724) box10661_10_gram5 box10661_10_gram6
private theorem box10661_10_gram4_checked : box10661_10_gram4.checkToFrom row10661Orientation.signs (fun _ => false) box10661_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box10661_10_gram4_run box10661_10_gram4_left_eq box10661_10_gram4_right_eq box10661_10_gram5_checked box10661_10_gram6_checked

private def box10661_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_10_gram3_right.bind (run row10661Orientation.signs 4 0x6032649370939031))).map Grid.toRows)
private def box10661_10_gram7_run0 : Option (Grid 12) := box10661_10_gram7_run0Rows.map Grid.ofRows
private theorem box10661_10_gram7_run0_eq : (box10661_10_gram3_right.bind (run row10661Orientation.signs 4 0x6032649370939031)) = box10661_10_gram7_run0 := by decide +kernel

private theorem box10661_10_gram7_run : box10661_10_gram3_right.bind (run row10661Orientation.signs 4 0x6032649370939031) = box10661_10_gram7_run0 :=
  box10661_10_gram7_run0_eq

private def box10661_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_10_gram7_run0 0 0 3 4 (75475717222724) false).map Grid.toRows)
private def box10661_10_gram7_left : Option (Grid 12) := box10661_10_gram7_leftRows.map Grid.ofRows
private theorem box10661_10_gram7_left_eq : splitChild? row10661Orientation.signs box10661_10_gram7_run0 0 0 3 4 (75475717222724) false = box10661_10_gram7_left := by decide +kernel

private def box10661_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_10_gram7_run0 0 0 3 4 (75475717222724) true).map Grid.toRows)
private def box10661_10_gram7_right : Option (Grid 12) := box10661_10_gram7_rightRows.map Grid.ofRows
private theorem box10661_10_gram7_right_eq : splitChild? row10661Orientation.signs box10661_10_gram7_run0 0 0 3 4 (75475717222724) true = box10661_10_gram7_right := by decide +kernel

private def box10661_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_10_gram7_left.bind (run row10661Orientation.signs 2 0x70434031))).map Grid.toRows)
private def box10661_10_gram8_run0 : Option (Grid 12) := box10661_10_gram8_run0Rows.map Grid.ofRows
private theorem box10661_10_gram8_run0_eq : (box10661_10_gram7_left.bind (run row10661Orientation.signs 2 0x70434031)) = box10661_10_gram8_run0 := by decide +kernel

private theorem box10661_10_gram8_run : box10661_10_gram7_left.bind (run row10661Orientation.signs 2 0x70434031) = box10661_10_gram8_run0 :=
  box10661_10_gram8_run0_eq

def box10661_10_gram8 : Tree 12 := .close 2 0x70434031
private theorem box10661_10_gram8_checked : box10661_10_gram8.checkToFrom row10661Orientation.signs (fun _ => false) box10661_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box10661_10_gram8_run (by decide +kernel)

private def box10661_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_10_gram7_right.bind (run row10661Orientation.signs 8 0x60944093648390739043704360434031))).map Grid.toRows)
private def box10661_10_gram9_run0 : Option (Grid 12) := box10661_10_gram9_run0Rows.map Grid.ofRows
private theorem box10661_10_gram9_run0_eq : (box10661_10_gram7_right.bind (run row10661Orientation.signs 8 0x60944093648390739043704360434031)) = box10661_10_gram9_run0 := by decide +kernel

private theorem box10661_10_gram9_run : box10661_10_gram7_right.bind (run row10661Orientation.signs 8 0x60944093648390739043704360434031) = box10661_10_gram9_run0 :=
  box10661_10_gram9_run0_eq

def box10661_10_gram9 : Tree 12 := .close 8 0x60944093648390739043704360434031
private theorem box10661_10_gram9_checked : box10661_10_gram9.checkToFrom row10661Orientation.signs (fun _ => false) box10661_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box10661_10_gram9_run (by decide +kernel)

def box10661_10_gram7 : Tree 12 := .split 4 0x6032649370939031 3 4 (75475717222724) box10661_10_gram8 box10661_10_gram9
private theorem box10661_10_gram7_checked : box10661_10_gram7.checkToFrom row10661Orientation.signs (fun _ => false) box10661_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box10661_10_gram7_run box10661_10_gram7_left_eq box10661_10_gram7_right_eq box10661_10_gram8_checked box10661_10_gram9_checked

def box10661_10_gram3 : Tree 12 := .split 1 0x8143 3 9 (-73001715535640) box10661_10_gram4 box10661_10_gram7
private theorem box10661_10_gram3_checked : box10661_10_gram3.checkToFrom row10661Orientation.signs (fun _ => false) box10661_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box10661_10_gram3_run box10661_10_gram3_left_eq box10661_10_gram3_right_eq box10661_10_gram4_checked box10661_10_gram7_checked

private def box10661_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_10_gram2_right.bind (run row10661Orientation.signs 32 0x754075baa5b7a796a586a894a69498748743764370435062648064707460764075406540431064876084874380437043506260327691403164706170326087407630431061846084654381438043704360324031326053404310538460436032403132604310649340314310))).map Grid.toRows)
private def box10661_10_gram10_run0 : Option (Grid 12) := box10661_10_gram10_run0Rows.map Grid.ofRows
private theorem box10661_10_gram10_run0_eq : (box10661_10_gram2_right.bind (run row10661Orientation.signs 32 0x754075baa5b7a796a586a894a69498748743764370435062648064707460764075406540431064876084874380437043506260327691403164706170326087407630431061846084654381438043704360324031326053404310538460436032403132604310649340314310)) = box10661_10_gram10_run0 := by decide +kernel

private def box10661_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_10_gram10_run0.bind (run row10661Orientation.signs 22 0x754075baa5b7a796a586a894a694987487437643704350626480647074607640754065404310648760848743))).map Grid.toRows)
private def box10661_10_gram10_run32 : Option (Grid 12) := box10661_10_gram10_run32Rows.map Grid.ofRows
private theorem box10661_10_gram10_run32_eq : (box10661_10_gram10_run0.bind (run row10661Orientation.signs 22 0x754075baa5b7a796a586a894a694987487437643704350626480647074607640754065404310648760848743)) = box10661_10_gram10_run32 := by decide +kernel

private theorem box10661_10_gram10_run : box10661_10_gram2_right.bind (run row10661Orientation.signs 54 0x754075baa5b7a796a586a894a69498748743764370435062648064707460764075406540431064876084874380437043506260327691403164706170326087407630431061846084654381438043704360324031326053404310538460436032403132604310649340314310) = box10661_10_gram10_run32 :=
  run_from_eq row10661Orientation.signs 32 22 0x754075baa5b7a796a586a894a69498748743764370435062648064707460764075406540431064876084874380437043506260327691403164706170326087407630431061846084654381438043704360324031326053404310538460436032403132604310649340314310 box10661_10_gram10_run0_eq (box10661_10_gram10_run32_eq)

def box10661_10_gram10 : Tree 12 := .close 54 0x754075baa5b7a796a586a894a69498748743764370435062648064707460764075406540431064876084874380437043506260327691403164706170326087407630431061846084654381438043704360324031326053404310538460436032403132604310649340314310
private theorem box10661_10_gram10_checked : box10661_10_gram10.checkToFrom row10661Orientation.signs (fun _ => false) box10661_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box10661_10_gram10_run (by decide +kernel)

def box10661_10_gram2 : Tree 12 := .split 9 0x403143804310403143804310403143804031 3 4 (99131397433980) box10661_10_gram3 box10661_10_gram10
private theorem box10661_10_gram2_checked : box10661_10_gram2.checkToFrom row10661Orientation.signs (fun _ => false) box10661_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box10661_10_gram2_run box10661_10_gram2_left_eq box10661_10_gram2_right_eq box10661_10_gram3_checked box10661_10_gram10_checked

def box10661_10_gram0 : Tree 12 := .split 2 0x98a69063 3 9 (-118321138968951) box10661_10_gram1 box10661_10_gram2
private theorem box10661_10_gram0_checked : box10661_10_gram0.checkToFrom row10661Orientation.signs (fun _ => false) box10661_10_start = true :=
  Tree.checkToFrom_split_eq box10661_10_gram0_run box10661_10_gram0_left_eq box10661_10_gram0_right_eq box10661_10_gram1_checked box10661_10_gram2_checked

def box10661_10 : CoherenceTree 12 := .box box10661_10_gram0

theorem box10661_10_checked : box10661_10.withAngles row10661Pattern row10661Orientation.signs row10661Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10661Pattern) (s := row10661Orientation.signs) (cuts := row10661Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10661_10_gram0)
    box10661_10_start_eq box10661_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
