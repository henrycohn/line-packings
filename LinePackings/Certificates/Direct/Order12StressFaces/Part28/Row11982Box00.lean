module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11982_0_start : Option (Grid 12) := box11982_0_startRows.map Grid.ofRows
private theorem box11982_0_start_eq : (some (angleStart row11982Pattern row11982Cuts (203787883138514, 204157319045446))) = box11982_0_start := by decide +kernel

private def box11982_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_start.bind (run row11982Orientation.signs 8 0x213053a8b27692b5b495b26340313270))).map Grid.toRows)
private def box11982_0_gram0_run0 : Option (Grid 12) := box11982_0_gram0_run0Rows.map Grid.ofRows
private theorem box11982_0_gram0_run0_eq : (box11982_0_start.bind (run row11982Orientation.signs 8 0x213053a8b27692b5b495b26340313270)) = box11982_0_gram0_run0 := by decide +kernel

private theorem box11982_0_gram0_run : box11982_0_start.bind (run row11982Orientation.signs 8 0x213053a8b27692b5b495b26340313270) = box11982_0_gram0_run0 :=
  box11982_0_gram0_run0_eq

private def box11982_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram0_run0 0 0 0 5 (108883598559678) false).map Grid.toRows)
private def box11982_0_gram0_left : Option (Grid 12) := box11982_0_gram0_leftRows.map Grid.ofRows
private theorem box11982_0_gram0_left_eq : splitChild? row11982Orientation.signs box11982_0_gram0_run0 0 0 0 5 (108883598559678) false = box11982_0_gram0_left := by decide +kernel

private def box11982_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram0_run0 0 0 0 5 (108883598559678) true).map Grid.toRows)
private def box11982_0_gram0_right : Option (Grid 12) := box11982_0_gram0_rightRows.map Grid.ofRows
private theorem box11982_0_gram0_right_eq : splitChild? row11982Orientation.signs box11982_0_gram0_run0 0 0 0 5 (108883598559678) true = box11982_0_gram0_right := by decide +kernel

private theorem box11982_0_gram1_run : box11982_0_gram0_left.bind (run row11982Orientation.signs 0 0x0) = box11982_0_gram0_left :=
  run_from_zero row11982Orientation.signs 0 box11982_0_gram0_left

private def box11982_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram0_left 0 0 3 5 (-124298901499678) false).map Grid.toRows)
private def box11982_0_gram1_left : Option (Grid 12) := box11982_0_gram1_leftRows.map Grid.ofRows
private theorem box11982_0_gram1_left_eq : splitChild? row11982Orientation.signs box11982_0_gram0_left 0 0 3 5 (-124298901499678) false = box11982_0_gram1_left := by decide +kernel

private def box11982_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram0_left 0 0 3 5 (-124298901499678) true).map Grid.toRows)
private def box11982_0_gram1_right : Option (Grid 12) := box11982_0_gram1_rightRows.map Grid.ofRows
private theorem box11982_0_gram1_right_eq : splitChild? row11982Orientation.signs box11982_0_gram0_left 0 0 3 5 (-124298901499678) true = box11982_0_gram1_right := by decide +kernel

private theorem box11982_0_gram2_run : box11982_0_gram1_left.bind (run row11982Orientation.signs 0 0x0) = box11982_0_gram1_left :=
  run_from_zero row11982Orientation.signs 0 box11982_0_gram1_left

private def box11982_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram1_left 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box11982_0_gram2_left : Option (Grid 12) := box11982_0_gram2_leftRows.map Grid.ofRows
private theorem box11982_0_gram2_left_eq : splitChild? row11982Orientation.signs box11982_0_gram1_left 0 0 0 5 (61246738316794) false = box11982_0_gram2_left := by decide +kernel

private def box11982_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram1_left 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box11982_0_gram2_right : Option (Grid 12) := box11982_0_gram2_rightRows.map Grid.ofRows
private theorem box11982_0_gram2_right_eq : splitChild? row11982Orientation.signs box11982_0_gram1_left 0 0 0 5 (61246738316794) true = box11982_0_gram2_right := by decide +kernel

private theorem box11982_0_gram3_run : box11982_0_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_0_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_0_gram2_left

private def box11982_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram2_left 0 0 3 5 (-164228110272562) false).map Grid.toRows)
private def box11982_0_gram3_left : Option (Grid 12) := box11982_0_gram3_leftRows.map Grid.ofRows
private theorem box11982_0_gram3_left_eq : splitChild? row11982Orientation.signs box11982_0_gram2_left 0 0 3 5 (-164228110272562) false = box11982_0_gram3_left := by decide +kernel

private def box11982_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram2_left 0 0 3 5 (-164228110272562) true).map Grid.toRows)
private def box11982_0_gram3_right : Option (Grid 12) := box11982_0_gram3_rightRows.map Grid.ofRows
private theorem box11982_0_gram3_right_eq : splitChild? row11982Orientation.signs box11982_0_gram2_left 0 0 3 5 (-164228110272562) true = box11982_0_gram3_right := by decide +kernel

private def box11982_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram3_left.bind (run row11982Orientation.signs 9 0x51a4a183817287a32130a375327582738753))).map Grid.toRows)
private def box11982_0_gram4_run0 : Option (Grid 12) := box11982_0_gram4_run0Rows.map Grid.ofRows
private theorem box11982_0_gram4_run0_eq : (box11982_0_gram3_left.bind (run row11982Orientation.signs 9 0x51a4a183817287a32130a375327582738753)) = box11982_0_gram4_run0 := by decide +kernel

private theorem box11982_0_gram4_run : box11982_0_gram3_left.bind (run row11982Orientation.signs 9 0x51a4a183817287a32130a375327582738753) = box11982_0_gram4_run0 :=
  box11982_0_gram4_run0_eq

private def box11982_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram4_run0 0 0 0 5 (37428308195352) false).map Grid.toRows)
private def box11982_0_gram4_left : Option (Grid 12) := box11982_0_gram4_leftRows.map Grid.ofRows
private theorem box11982_0_gram4_left_eq : splitChild? row11982Orientation.signs box11982_0_gram4_run0 0 0 0 5 (37428308195352) false = box11982_0_gram4_left := by decide +kernel

private def box11982_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram4_run0 0 0 0 5 (37428308195352) true).map Grid.toRows)
private def box11982_0_gram4_right : Option (Grid 12) := box11982_0_gram4_rightRows.map Grid.ofRows
private theorem box11982_0_gram4_right_eq : splitChild? row11982Orientation.signs box11982_0_gram4_run0 0 0 0 5 (37428308195352) true = box11982_0_gram4_right := by decide +kernel

private def box11982_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram4_left.bind (run row11982Orientation.signs 1 0x5132))).map Grid.toRows)
private def box11982_0_gram5_run0 : Option (Grid 12) := box11982_0_gram5_run0Rows.map Grid.ofRows
private theorem box11982_0_gram5_run0_eq : (box11982_0_gram4_left.bind (run row11982Orientation.signs 1 0x5132)) = box11982_0_gram5_run0 := by decide +kernel

private theorem box11982_0_gram5_run : box11982_0_gram4_left.bind (run row11982Orientation.signs 1 0x5132) = box11982_0_gram5_run0 :=
  box11982_0_gram5_run0_eq

private def box11982_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram5_run0 0 0 3 5 (-184069828523298) false).map Grid.toRows)
private def box11982_0_gram5_left : Option (Grid 12) := box11982_0_gram5_leftRows.map Grid.ofRows
private theorem box11982_0_gram5_left_eq : splitChild? row11982Orientation.signs box11982_0_gram5_run0 0 0 3 5 (-184069828523298) false = box11982_0_gram5_left := by decide +kernel

private def box11982_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram5_run0 0 0 3 5 (-184069828523298) true).map Grid.toRows)
private def box11982_0_gram5_right : Option (Grid 12) := box11982_0_gram5_rightRows.map Grid.ofRows
private theorem box11982_0_gram5_right_eq : splitChild? row11982Orientation.signs box11982_0_gram5_run0 0 0 3 5 (-184069828523298) true = box11982_0_gram5_right := by decide +kernel

private def box11982_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram5_left.bind (run row11982Orientation.signs 1 0x8530))).map Grid.toRows)
private def box11982_0_gram6_run0 : Option (Grid 12) := box11982_0_gram6_run0Rows.map Grid.ofRows
private theorem box11982_0_gram6_run0_eq : (box11982_0_gram5_left.bind (run row11982Orientation.signs 1 0x8530)) = box11982_0_gram6_run0 := by decide +kernel

private theorem box11982_0_gram6_run : box11982_0_gram5_left.bind (run row11982Orientation.signs 1 0x8530) = box11982_0_gram6_run0 :=
  box11982_0_gram6_run0_eq

def box11982_0_gram6 : Tree 12 := .close 1 0x8530
private theorem box11982_0_gram6_checked : box11982_0_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box11982_0_gram6_run (by decide +kernel)

private def box11982_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram5_right.bind (run row11982Orientation.signs 32 0xa194a96396509350915090b5b09590858073a6326532513270326032905190419150213032109085b07540a170519041215091a451a4a183a253a053a6528150a875a375a075518370838753a253))).map Grid.toRows)
private def box11982_0_gram7_run0 : Option (Grid 12) := box11982_0_gram7_run0Rows.map Grid.ofRows
private theorem box11982_0_gram7_run0_eq : (box11982_0_gram5_right.bind (run row11982Orientation.signs 32 0xa194a96396509350915090b5b09590858073a6326532513270326032905190419150213032109085b07540a170519041215091a451a4a183a253a053a6528150a875a375a075518370838753a253)) = box11982_0_gram7_run0 := by decide +kernel

private def box11982_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram7_run0.bind (run row11982Orientation.signs 7 0xa194a96396509350915090b5b095))).map Grid.toRows)
private def box11982_0_gram7_run32 : Option (Grid 12) := box11982_0_gram7_run32Rows.map Grid.ofRows
private theorem box11982_0_gram7_run32_eq : (box11982_0_gram7_run0.bind (run row11982Orientation.signs 7 0xa194a96396509350915090b5b095)) = box11982_0_gram7_run32 := by decide +kernel

private theorem box11982_0_gram7_run : box11982_0_gram5_right.bind (run row11982Orientation.signs 39 0xa194a96396509350915090b5b09590858073a6326532513270326032905190419150213032109085b07540a170519041215091a451a4a183a253a053a6528150a875a375a075518370838753a253) = box11982_0_gram7_run32 :=
  run_from_eq row11982Orientation.signs 32 7 0xa194a96396509350915090b5b09590858073a6326532513270326032905190419150213032109085b07540a170519041215091a451a4a183a253a053a6528150a875a375a075518370838753a253 box11982_0_gram7_run0_eq (box11982_0_gram7_run32_eq)

def box11982_0_gram7 : Tree 12 := .close 39 0xa194a96396509350915090b5b09590858073a6326532513270326032905190419150213032109085b07540a170519041215091a451a4a183a253a053a6528150a875a375a075518370838753a253
private theorem box11982_0_gram7_checked : box11982_0_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box11982_0_gram7_run (by decide +kernel)

def box11982_0_gram5 : Tree 12 := .split 1 0x5132 3 5 (-184069828523298) box11982_0_gram6 box11982_0_gram7
private theorem box11982_0_gram5_checked : box11982_0_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box11982_0_gram5_run box11982_0_gram5_left_eq box11982_0_gram5_right_eq box11982_0_gram6_checked box11982_0_gram7_checked

private def box11982_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram4_right.bind (run row11982Orientation.signs 32 0xa091a951a0519051a941a9509150a175a075906591a451a4a1547083508380738753a05390537053605254a190414031658043505310a17591a451a4a154a183817260526532713240314350325021505130))).map Grid.toRows)
private def box11982_0_gram8_run0 : Option (Grid 12) := box11982_0_gram8_run0Rows.map Grid.ofRows
private theorem box11982_0_gram8_run0_eq : (box11982_0_gram4_right.bind (run row11982Orientation.signs 32 0xa091a951a0519051a941a9509150a175a075906591a451a4a1547083508380738753a05390537053605254a190414031658043505310a17591a451a4a154a183817260526532713240314350325021505130)) = box11982_0_gram8_run0 := by decide +kernel

private def box11982_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram8_run0.bind (run row11982Orientation.signs 9 0xa091a951a0519051a941a9509150a175a075))).map Grid.toRows)
private def box11982_0_gram8_run32 : Option (Grid 12) := box11982_0_gram8_run32Rows.map Grid.ofRows
private theorem box11982_0_gram8_run32_eq : (box11982_0_gram8_run0.bind (run row11982Orientation.signs 9 0xa091a951a0519051a941a9509150a175a075)) = box11982_0_gram8_run32 := by decide +kernel

private theorem box11982_0_gram8_run : box11982_0_gram4_right.bind (run row11982Orientation.signs 41 0xa091a951a0519051a941a9509150a175a075906591a451a4a1547083508380738753a05390537053605254a190414031658043505310a17591a451a4a154a183817260526532713240314350325021505130) = box11982_0_gram8_run32 :=
  run_from_eq row11982Orientation.signs 32 9 0xa091a951a0519051a941a9509150a175a075906591a451a4a1547083508380738753a05390537053605254a190414031658043505310a17591a451a4a154a183817260526532713240314350325021505130 box11982_0_gram8_run0_eq (box11982_0_gram8_run32_eq)

def box11982_0_gram8 : Tree 12 := .close 41 0xa091a951a0519051a941a9509150a175a075906591a451a4a1547083508380738753a05390537053605254a190414031658043505310a17591a451a4a154a183817260526532713240314350325021505130
private theorem box11982_0_gram8_checked : box11982_0_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box11982_0_gram8_run (by decide +kernel)

def box11982_0_gram4 : Tree 12 := .split 9 0x51a4a183817287a32130a375327582738753 0 5 (37428308195352) box11982_0_gram5 box11982_0_gram8
private theorem box11982_0_gram4_checked : box11982_0_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box11982_0_gram4_run box11982_0_gram4_left_eq box11982_0_gram4_right_eq box11982_0_gram5_checked box11982_0_gram8_checked

private def box11982_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram3_right.bind (run row11982Orientation.signs 3 0x518381738753))).map Grid.toRows)
private def box11982_0_gram9_run0 : Option (Grid 12) := box11982_0_gram9_run0Rows.map Grid.ofRows
private theorem box11982_0_gram9_run0_eq : (box11982_0_gram3_right.bind (run row11982Orientation.signs 3 0x518381738753)) = box11982_0_gram9_run0 := by decide +kernel

private theorem box11982_0_gram9_run : box11982_0_gram3_right.bind (run row11982Orientation.signs 3 0x518381738753) = box11982_0_gram9_run0 :=
  box11982_0_gram9_run0_eq

private def box11982_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram9_run0 0 0 0 5 (37428308195352) false).map Grid.toRows)
private def box11982_0_gram9_left : Option (Grid 12) := box11982_0_gram9_leftRows.map Grid.ofRows
private theorem box11982_0_gram9_left_eq : splitChild? row11982Orientation.signs box11982_0_gram9_run0 0 0 0 5 (37428308195352) false = box11982_0_gram9_left := by decide +kernel

private def box11982_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram9_run0 0 0 0 5 (37428308195352) true).map Grid.toRows)
private def box11982_0_gram9_right : Option (Grid 12) := box11982_0_gram9_rightRows.map Grid.ofRows
private theorem box11982_0_gram9_right_eq : splitChild? row11982Orientation.signs box11982_0_gram9_run0 0 0 0 5 (37428308195352) true = box11982_0_gram9_right := by decide +kernel

private def box11982_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram9_left.bind (run row11982Orientation.signs 4 0x92b6708560323250))).map Grid.toRows)
private def box11982_0_gram10_run0 : Option (Grid 12) := box11982_0_gram10_run0Rows.map Grid.ofRows
private theorem box11982_0_gram10_run0_eq : (box11982_0_gram9_left.bind (run row11982Orientation.signs 4 0x92b6708560323250)) = box11982_0_gram10_run0 := by decide +kernel

private theorem box11982_0_gram10_run : box11982_0_gram9_left.bind (run row11982Orientation.signs 4 0x92b6708560323250) = box11982_0_gram10_run0 :=
  box11982_0_gram10_run0_eq

private def box11982_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram10_run0 0 0 3 5 (-144263505886120) false).map Grid.toRows)
private def box11982_0_gram10_left : Option (Grid 12) := box11982_0_gram10_leftRows.map Grid.ofRows
private theorem box11982_0_gram10_left_eq : splitChild? row11982Orientation.signs box11982_0_gram10_run0 0 0 3 5 (-144263505886120) false = box11982_0_gram10_left := by decide +kernel

private def box11982_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram10_run0 0 0 3 5 (-144263505886120) true).map Grid.toRows)
private def box11982_0_gram10_right : Option (Grid 12) := box11982_0_gram10_rightRows.map Grid.ofRows
private theorem box11982_0_gram10_right_eq : splitChild? row11982Orientation.signs box11982_0_gram10_run0 0 0 3 5 (-144263505886120) true = box11982_0_gram10_right := by decide +kernel

private def box11982_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram10_left.bind (run row11982Orientation.signs 32 0x93219280935091502150213032109286908591a451a4a18381729051215021303210968791a451a4a1839041972181502150213051203210928691a451a4a1838172215021309687a985a875a375827551838273817387533250))).map Grid.toRows)
private def box11982_0_gram11_run0 : Option (Grid 12) := box11982_0_gram11_run0Rows.map Grid.ofRows
private theorem box11982_0_gram11_run0_eq : (box11982_0_gram10_left.bind (run row11982Orientation.signs 32 0x93219280935091502150213032109286908591a451a4a18381729051215021303210968791a451a4a1839041972181502150213051203210928691a451a4a1838172215021309687a985a875a375827551838273817387533250)) = box11982_0_gram11_run0 := by decide +kernel

private def box11982_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram11_run0.bind (run row11982Orientation.signs 13 0x93219280935091502150213032109286908591a451a4a1838172))).map Grid.toRows)
private def box11982_0_gram11_run32 : Option (Grid 12) := box11982_0_gram11_run32Rows.map Grid.ofRows
private theorem box11982_0_gram11_run32_eq : (box11982_0_gram11_run0.bind (run row11982Orientation.signs 13 0x93219280935091502150213032109286908591a451a4a1838172)) = box11982_0_gram11_run32 := by decide +kernel

private theorem box11982_0_gram11_run : box11982_0_gram10_left.bind (run row11982Orientation.signs 45 0x93219280935091502150213032109286908591a451a4a18381729051215021303210968791a451a4a1839041972181502150213051203210928691a451a4a1838172215021309687a985a875a375827551838273817387533250) = box11982_0_gram11_run32 :=
  run_from_eq row11982Orientation.signs 32 13 0x93219280935091502150213032109286908591a451a4a18381729051215021303210968791a451a4a1839041972181502150213051203210928691a451a4a1838172215021309687a985a875a375827551838273817387533250 box11982_0_gram11_run0_eq (box11982_0_gram11_run32_eq)

def box11982_0_gram11 : Tree 12 := .close 45 0x93219280935091502150213032109286908591a451a4a18381729051215021303210968791a451a4a1839041972181502150213051203210928691a451a4a1838172215021309687a985a875a375827551838273817387533250
private theorem box11982_0_gram11_checked : box11982_0_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box11982_0_gram11_run (by decide +kernel)

private def box11982_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram10_right.bind (run row11982Orientation.signs 30 0x916591a4a194a18396539172817261727132613251326580815072302130652061203210a9859785a875a37582738073875370536072705121505130))).map Grid.toRows)
private def box11982_0_gram12_run0 : Option (Grid 12) := box11982_0_gram12_run0Rows.map Grid.ofRows
private theorem box11982_0_gram12_run0_eq : (box11982_0_gram10_right.bind (run row11982Orientation.signs 30 0x916591a4a194a18396539172817261727132613251326580815072302130652061203210a9859785a875a37582738073875370536072705121505130)) = box11982_0_gram12_run0 := by decide +kernel

private theorem box11982_0_gram12_run : box11982_0_gram10_right.bind (run row11982Orientation.signs 30 0x916591a4a194a18396539172817261727132613251326580815072302130652061203210a9859785a875a37582738073875370536072705121505130) = box11982_0_gram12_run0 :=
  box11982_0_gram12_run0_eq

def box11982_0_gram12 : Tree 12 := .close 30 0x916591a4a194a18396539172817261727132613251326580815072302130652061203210a9859785a875a37582738073875370536072705121505130
private theorem box11982_0_gram12_checked : box11982_0_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box11982_0_gram12_run (by decide +kernel)

def box11982_0_gram10 : Tree 12 := .split 4 0x92b6708560323250 3 5 (-144263505886120) box11982_0_gram11 box11982_0_gram12
private theorem box11982_0_gram10_checked : box11982_0_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box11982_0_gram10_run box11982_0_gram10_left_eq box11982_0_gram10_right_eq box11982_0_gram11_checked box11982_0_gram12_checked

private def box11982_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram9_right.bind (run row11982Orientation.signs 3 0x213090853250))).map Grid.toRows)
private def box11982_0_gram13_run0 : Option (Grid 12) := box11982_0_gram13_run0Rows.map Grid.ofRows
private theorem box11982_0_gram13_run0_eq : (box11982_0_gram9_right.bind (run row11982Orientation.signs 3 0x213090853250)) = box11982_0_gram13_run0 := by decide +kernel

private theorem box11982_0_gram13_run : box11982_0_gram9_right.bind (run row11982Orientation.signs 3 0x213090853250) = box11982_0_gram13_run0 :=
  box11982_0_gram13_run0_eq

private def box11982_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram13_run0 0 0 3 5 (-144263505886120) false).map Grid.toRows)
private def box11982_0_gram13_left : Option (Grid 12) := box11982_0_gram13_leftRows.map Grid.ofRows
private theorem box11982_0_gram13_left_eq : splitChild? row11982Orientation.signs box11982_0_gram13_run0 0 0 3 5 (-144263505886120) false = box11982_0_gram13_left := by decide +kernel

private def box11982_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram13_run0 0 0 3 5 (-144263505886120) true).map Grid.toRows)
private def box11982_0_gram13_right : Option (Grid 12) := box11982_0_gram13_rightRows.map Grid.ofRows
private theorem box11982_0_gram13_right_eq : splitChild? row11982Orientation.signs box11982_0_gram13_run0 0 0 3 5 (-144263505886120) true = box11982_0_gram13_right := by decide +kernel

private def box11982_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram13_left.bind (run row11982Orientation.signs 31 0x923193509150213032102195927591a451a4a1839051904197218150928691a451a4a183815021309687a985a875a3758275518382738173875332505130))).map Grid.toRows)
private def box11982_0_gram14_run0 : Option (Grid 12) := box11982_0_gram14_run0Rows.map Grid.ofRows
private theorem box11982_0_gram14_run0_eq : (box11982_0_gram13_left.bind (run row11982Orientation.signs 31 0x923193509150213032102195927591a451a4a1839051904197218150928691a451a4a183815021309687a985a875a3758275518382738173875332505130)) = box11982_0_gram14_run0 := by decide +kernel

private theorem box11982_0_gram14_run : box11982_0_gram13_left.bind (run row11982Orientation.signs 31 0x923193509150213032102195927591a451a4a1839051904197218150928691a451a4a183815021309687a985a875a3758275518382738173875332505130) = box11982_0_gram14_run0 :=
  box11982_0_gram14_run0_eq

def box11982_0_gram14 : Tree 12 := .close 31 0x923193509150213032102195927591a451a4a1839051904197218150928691a451a4a183815021309687a985a875a3758275518382738173875332505130
private theorem box11982_0_gram14_checked : box11982_0_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box11982_0_gram14_run (by decide +kernel)

private def box11982_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram13_right.bind (run row11982Orientation.signs 15 0x92719041928691a4a1839687a9859785a875a37582755183827381738753))).map Grid.toRows)
private def box11982_0_gram15_run0 : Option (Grid 12) := box11982_0_gram15_run0Rows.map Grid.ofRows
private theorem box11982_0_gram15_run0_eq : (box11982_0_gram13_right.bind (run row11982Orientation.signs 15 0x92719041928691a4a1839687a9859785a875a37582755183827381738753)) = box11982_0_gram15_run0 := by decide +kernel

private theorem box11982_0_gram15_run : box11982_0_gram13_right.bind (run row11982Orientation.signs 15 0x92719041928691a4a1839687a9859785a875a37582755183827381738753) = box11982_0_gram15_run0 :=
  box11982_0_gram15_run0_eq

private def box11982_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram15_run0 0 0 0 5 (49337523256073) false).map Grid.toRows)
private def box11982_0_gram15_left : Option (Grid 12) := box11982_0_gram15_leftRows.map Grid.ofRows
private theorem box11982_0_gram15_left_eq : splitChild? row11982Orientation.signs box11982_0_gram15_run0 0 0 0 5 (49337523256073) false = box11982_0_gram15_left := by decide +kernel

private def box11982_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram15_run0 0 0 0 5 (49337523256073) true).map Grid.toRows)
private def box11982_0_gram15_right : Option (Grid 12) := box11982_0_gram15_rightRows.map Grid.ofRows
private theorem box11982_0_gram15_right_eq : splitChild? row11982Orientation.signs box11982_0_gram15_run0 0 0 0 5 (49337523256073) true = box11982_0_gram15_right := by decide +kernel

private def box11982_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram15_left.bind (run row11982Orientation.signs 16 0x951090b5b07591a4a194a1837053519291529251905170519150815021505130))).map Grid.toRows)
private def box11982_0_gram16_run0 : Option (Grid 12) := box11982_0_gram16_run0Rows.map Grid.ofRows
private theorem box11982_0_gram16_run0_eq : (box11982_0_gram15_left.bind (run row11982Orientation.signs 16 0x951090b5b07591a4a194a1837053519291529251905170519150815021505130)) = box11982_0_gram16_run0 := by decide +kernel

private theorem box11982_0_gram16_run : box11982_0_gram15_left.bind (run row11982Orientation.signs 16 0x951090b5b07591a4a194a1837053519291529251905170519150815021505130) = box11982_0_gram16_run0 :=
  box11982_0_gram16_run0_eq

def box11982_0_gram16 : Tree 12 := .close 16 0x951090b5b07591a4a194a1837053519291529251905170519150815021505130
private theorem box11982_0_gram16_checked : box11982_0_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box11982_0_gram16_run (by decide +kernel)

private def box11982_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram15_right.bind (run row11982Orientation.signs 12 0x973197219321915021303210219591a451a4a18381505130))).map Grid.toRows)
private def box11982_0_gram17_run0 : Option (Grid 12) := box11982_0_gram17_run0Rows.map Grid.ofRows
private theorem box11982_0_gram17_run0_eq : (box11982_0_gram15_right.bind (run row11982Orientation.signs 12 0x973197219321915021303210219591a451a4a18381505130)) = box11982_0_gram17_run0 := by decide +kernel

private theorem box11982_0_gram17_run : box11982_0_gram15_right.bind (run row11982Orientation.signs 12 0x973197219321915021303210219591a451a4a18381505130) = box11982_0_gram17_run0 :=
  box11982_0_gram17_run0_eq

def box11982_0_gram17 : Tree 12 := .close 12 0x973197219321915021303210219591a451a4a18381505130
private theorem box11982_0_gram17_checked : box11982_0_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box11982_0_gram17_run (by decide +kernel)

def box11982_0_gram15 : Tree 12 := .split 15 0x92719041928691a4a1839687a9859785a875a37582755183827381738753 0 5 (49337523256073) box11982_0_gram16 box11982_0_gram17
private theorem box11982_0_gram15_checked : box11982_0_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box11982_0_gram15_run box11982_0_gram15_left_eq box11982_0_gram15_right_eq box11982_0_gram16_checked box11982_0_gram17_checked

def box11982_0_gram13 : Tree 12 := .split 3 0x213090853250 3 5 (-144263505886120) box11982_0_gram14 box11982_0_gram15
private theorem box11982_0_gram13_checked : box11982_0_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box11982_0_gram13_run box11982_0_gram13_left_eq box11982_0_gram13_right_eq box11982_0_gram14_checked box11982_0_gram15_checked

def box11982_0_gram9 : Tree 12 := .split 3 0x518381738753 0 5 (37428308195352) box11982_0_gram10 box11982_0_gram13
private theorem box11982_0_gram9_checked : box11982_0_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_0_gram9_run box11982_0_gram9_left_eq box11982_0_gram9_right_eq box11982_0_gram10_checked box11982_0_gram13_checked

def box11982_0_gram3 : Tree 12 := .split 0 0x0 3 5 (-164228110272562) box11982_0_gram4 box11982_0_gram9
private theorem box11982_0_gram3_checked : box11982_0_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_0_gram3_run box11982_0_gram3_left_eq box11982_0_gram3_right_eq box11982_0_gram4_checked box11982_0_gram9_checked

private theorem box11982_0_gram18_run : box11982_0_gram2_right.bind (run row11982Orientation.signs 0 0x0) = box11982_0_gram2_right :=
  run_from_zero row11982Orientation.signs 0 box11982_0_gram2_right

private def box11982_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram2_right 0 0 3 5 (-160112388819042) false).map Grid.toRows)
private def box11982_0_gram18_left : Option (Grid 12) := box11982_0_gram18_leftRows.map Grid.ofRows
private theorem box11982_0_gram18_left_eq : splitChild? row11982Orientation.signs box11982_0_gram2_right 0 0 3 5 (-160112388819042) false = box11982_0_gram18_left := by decide +kernel

private def box11982_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram2_right 0 0 3 5 (-160112388819042) true).map Grid.toRows)
private def box11982_0_gram18_right : Option (Grid 12) := box11982_0_gram18_rightRows.map Grid.ofRows
private theorem box11982_0_gram18_right_eq : splitChild? row11982Orientation.signs box11982_0_gram2_right 0 0 3 5 (-160112388819042) true = box11982_0_gram18_right := by decide +kernel

private def box11982_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram18_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_0_gram19_run0 : Option (Grid 12) := box11982_0_gram19_run0Rows.map Grid.ofRows
private theorem box11982_0_gram19_run0_eq : (box11982_0_gram18_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_0_gram19_run0 := by decide +kernel

private theorem box11982_0_gram19_run : box11982_0_gram18_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_0_gram19_run0 :=
  box11982_0_gram19_run0_eq

def box11982_0_gram19 : Tree 12 := .close 1 0x5130
private theorem box11982_0_gram19_checked : box11982_0_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box11982_0_gram19_run (by decide +kernel)

private theorem box11982_0_gram20_run : box11982_0_gram18_right.bind (run row11982Orientation.signs 0 0x0) = box11982_0_gram18_right :=
  run_from_zero row11982Orientation.signs 0 box11982_0_gram18_right

private def box11982_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram18_right 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box11982_0_gram20_left : Option (Grid 12) := box11982_0_gram20_leftRows.map Grid.ofRows
private theorem box11982_0_gram20_left_eq : splitChild? row11982Orientation.signs box11982_0_gram18_right 0 0 0 5 (85065168438236) false = box11982_0_gram20_left := by decide +kernel

private def box11982_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram18_right 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box11982_0_gram20_right : Option (Grid 12) := box11982_0_gram20_rightRows.map Grid.ofRows
private theorem box11982_0_gram20_right_eq : splitChild? row11982Orientation.signs box11982_0_gram18_right 0 0 0 5 (85065168438236) true = box11982_0_gram20_right := by decide +kernel

private def box11982_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram20_left.bind (run row11982Orientation.signs 2 0x32505130))).map Grid.toRows)
private def box11982_0_gram21_run0 : Option (Grid 12) := box11982_0_gram21_run0Rows.map Grid.ofRows
private theorem box11982_0_gram21_run0_eq : (box11982_0_gram20_left.bind (run row11982Orientation.signs 2 0x32505130)) = box11982_0_gram21_run0 := by decide +kernel

private theorem box11982_0_gram21_run : box11982_0_gram20_left.bind (run row11982Orientation.signs 2 0x32505130) = box11982_0_gram21_run0 :=
  box11982_0_gram21_run0_eq

private def box11982_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram21_run0 0 0 3 5 (-142205645159360) false).map Grid.toRows)
private def box11982_0_gram21_left : Option (Grid 12) := box11982_0_gram21_leftRows.map Grid.ofRows
private theorem box11982_0_gram21_left_eq : splitChild? row11982Orientation.signs box11982_0_gram21_run0 0 0 3 5 (-142205645159360) false = box11982_0_gram21_left := by decide +kernel

private def box11982_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram21_run0 0 0 3 5 (-142205645159360) true).map Grid.toRows)
private def box11982_0_gram21_right : Option (Grid 12) := box11982_0_gram21_rightRows.map Grid.ofRows
private theorem box11982_0_gram21_right_eq : splitChild? row11982Orientation.signs box11982_0_gram21_run0 0 0 3 5 (-142205645159360) true = box11982_0_gram21_right := by decide +kernel

private def box11982_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram21_left.bind (run row11982Orientation.signs 15 0x918591a451a481a3a1838130a985a875a3758175a1548073875370535130))).map Grid.toRows)
private def box11982_0_gram22_run0 : Option (Grid 12) := box11982_0_gram22_run0Rows.map Grid.ofRows
private theorem box11982_0_gram22_run0_eq : (box11982_0_gram21_left.bind (run row11982Orientation.signs 15 0x918591a451a481a3a1838130a985a875a3758175a1548073875370535130)) = box11982_0_gram22_run0 := by decide +kernel

private theorem box11982_0_gram22_run : box11982_0_gram21_left.bind (run row11982Orientation.signs 15 0x918591a451a481a3a1838130a985a875a3758175a1548073875370535130) = box11982_0_gram22_run0 :=
  box11982_0_gram22_run0_eq

def box11982_0_gram22 : Tree 12 := .close 15 0x918591a451a481a3a1838130a985a875a3758175a1548073875370535130
private theorem box11982_0_gram22_checked : box11982_0_gram22.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box11982_0_gram22_run (by decide +kernel)

private def box11982_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram21_right.bind (run row11982Orientation.signs 20 0x9132329193719271972193212150928691a451a4a18381709687a9857085a875a375827582738753))).map Grid.toRows)
private def box11982_0_gram23_run0 : Option (Grid 12) := box11982_0_gram23_run0Rows.map Grid.ofRows
private theorem box11982_0_gram23_run0_eq : (box11982_0_gram21_right.bind (run row11982Orientation.signs 20 0x9132329193719271972193212150928691a451a4a18381709687a9857085a875a375827582738753)) = box11982_0_gram23_run0 := by decide +kernel

private theorem box11982_0_gram23_run : box11982_0_gram21_right.bind (run row11982Orientation.signs 20 0x9132329193719271972193212150928691a451a4a18381709687a9857085a875a375827582738753) = box11982_0_gram23_run0 :=
  box11982_0_gram23_run0_eq

def box11982_0_gram23 : Tree 12 := .close 20 0x9132329193719271972193212150928691a451a4a18381709687a9857085a875a375827582738753
private theorem box11982_0_gram23_checked : box11982_0_gram23.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box11982_0_gram23_run (by decide +kernel)

def box11982_0_gram21 : Tree 12 := .split 2 0x32505130 3 5 (-142205645159360) box11982_0_gram22 box11982_0_gram23
private theorem box11982_0_gram21_checked : box11982_0_gram21.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box11982_0_gram21_run box11982_0_gram21_left_eq box11982_0_gram21_right_eq box11982_0_gram22_checked box11982_0_gram23_checked

private def box11982_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram20_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_0_gram24_run0 : Option (Grid 12) := box11982_0_gram24_run0Rows.map Grid.ofRows
private theorem box11982_0_gram24_run0_eq : (box11982_0_gram20_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_0_gram24_run0 := by decide +kernel

private theorem box11982_0_gram24_run : box11982_0_gram20_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_0_gram24_run0 :=
  box11982_0_gram24_run0_eq

def box11982_0_gram24 : Tree 12 := .close 1 0x5130
private theorem box11982_0_gram24_checked : box11982_0_gram24.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box11982_0_gram24_run (by decide +kernel)

def box11982_0_gram20 : Tree 12 := .split 0 0x0 0 5 (85065168438236) box11982_0_gram21 box11982_0_gram24
private theorem box11982_0_gram20_checked : box11982_0_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box11982_0_gram20_run box11982_0_gram20_left_eq box11982_0_gram20_right_eq box11982_0_gram21_checked box11982_0_gram24_checked

def box11982_0_gram18 : Tree 12 := .split 0 0x0 3 5 (-160112388819042) box11982_0_gram19 box11982_0_gram20
private theorem box11982_0_gram18_checked : box11982_0_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_0_gram18_run box11982_0_gram18_left_eq box11982_0_gram18_right_eq box11982_0_gram19_checked box11982_0_gram20_checked

def box11982_0_gram2 : Tree 12 := .split 0 0x0 0 5 (61246738316794) box11982_0_gram3 box11982_0_gram18
private theorem box11982_0_gram2_checked : box11982_0_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_0_gram2_run box11982_0_gram2_left_eq box11982_0_gram2_right_eq box11982_0_gram3_checked box11982_0_gram18_checked

private def box11982_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram1_right.bind (run row11982Orientation.signs 6 0x92b693756583657387539653))).map Grid.toRows)
private def box11982_0_gram25_run0 : Option (Grid 12) := box11982_0_gram25_run0Rows.map Grid.ofRows
private theorem box11982_0_gram25_run0_eq : (box11982_0_gram1_right.bind (run row11982Orientation.signs 6 0x92b693756583657387539653)) = box11982_0_gram25_run0 := by decide +kernel

private theorem box11982_0_gram25_run : box11982_0_gram1_right.bind (run row11982Orientation.signs 6 0x92b693756583657387539653) = box11982_0_gram25_run0 :=
  box11982_0_gram25_run0_eq

private def box11982_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram25_run0 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box11982_0_gram25_left : Option (Grid 12) := box11982_0_gram25_leftRows.map Grid.ofRows
private theorem box11982_0_gram25_left_eq : splitChild? row11982Orientation.signs box11982_0_gram25_run0 0 0 0 5 (61246738316794) false = box11982_0_gram25_left := by decide +kernel

private def box11982_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram25_run0 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box11982_0_gram25_right : Option (Grid 12) := box11982_0_gram25_rightRows.map Grid.ofRows
private theorem box11982_0_gram25_right_eq : splitChild? row11982Orientation.signs box11982_0_gram25_run0 0 0 0 5 (61246738316794) true = box11982_0_gram25_right := by decide +kernel

private def box11982_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram25_left.bind (run row11982Orientation.signs 3 0x213032707085))).map Grid.toRows)
private def box11982_0_gram26_run0 : Option (Grid 12) := box11982_0_gram26_run0Rows.map Grid.ofRows
private theorem box11982_0_gram26_run0_eq : (box11982_0_gram25_left.bind (run row11982Orientation.signs 3 0x213032707085)) = box11982_0_gram26_run0 := by decide +kernel

private theorem box11982_0_gram26_run : box11982_0_gram25_left.bind (run row11982Orientation.signs 3 0x213032707085) = box11982_0_gram26_run0 :=
  box11982_0_gram26_run0_eq

private def box11982_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram26_run0 0 0 3 5 (-84369692726794) false).map Grid.toRows)
private def box11982_0_gram26_left : Option (Grid 12) := box11982_0_gram26_leftRows.map Grid.ofRows
private theorem box11982_0_gram26_left_eq : splitChild? row11982Orientation.signs box11982_0_gram26_run0 0 0 3 5 (-84369692726794) false = box11982_0_gram26_left := by decide +kernel

private def box11982_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram26_run0 0 0 3 5 (-84369692726794) true).map Grid.toRows)
private def box11982_0_gram26_right : Option (Grid 12) := box11982_0_gram26_rightRows.map Grid.ofRows
private theorem box11982_0_gram26_right_eq : splitChild? row11982Orientation.signs box11982_0_gram26_run0 0 0 3 5 (-84369692726794) true = box11982_0_gram26_right := by decide +kernel

private def box11982_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram26_left.bind (run row11982Orientation.signs 7 0xb2637062603296877085b3758753))).map Grid.toRows)
private def box11982_0_gram27_run0 : Option (Grid 12) := box11982_0_gram27_run0Rows.map Grid.ofRows
private theorem box11982_0_gram27_run0_eq : (box11982_0_gram26_left.bind (run row11982Orientation.signs 7 0xb2637062603296877085b3758753)) = box11982_0_gram27_run0 := by decide +kernel

private theorem box11982_0_gram27_run : box11982_0_gram26_left.bind (run row11982Orientation.signs 7 0xb2637062603296877085b3758753) = box11982_0_gram27_run0 :=
  box11982_0_gram27_run0_eq

private def box11982_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram27_run0 0 0 0 5 (37428308195352) false).map Grid.toRows)
private def box11982_0_gram27_left : Option (Grid 12) := box11982_0_gram27_leftRows.map Grid.ofRows
private theorem box11982_0_gram27_left_eq : splitChild? row11982Orientation.signs box11982_0_gram27_run0 0 0 0 5 (37428308195352) false = box11982_0_gram27_left := by decide +kernel

private def box11982_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram27_run0 0 0 0 5 (37428308195352) true).map Grid.toRows)
private def box11982_0_gram27_right : Option (Grid 12) := box11982_0_gram27_rightRows.map Grid.ofRows
private theorem box11982_0_gram27_right_eq : splitChild? row11982Orientation.signs box11982_0_gram27_run0 0 0 0 5 (37428308195352) true = box11982_0_gram27_right := by decide +kernel

private def box11982_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram27_left.bind (run row11982Orientation.signs 32 0xa194a983a172a9419350a150915021507230713051302130a0b7b0957085a275a075936590658073ba53b3725062703260326580327051707230b27690b5768590857085b0738073705365205120))).map Grid.toRows)
private def box11982_0_gram28_run0 : Option (Grid 12) := box11982_0_gram28_run0Rows.map Grid.ofRows
private theorem box11982_0_gram28_run0_eq : (box11982_0_gram27_left.bind (run row11982Orientation.signs 32 0xa194a983a172a9419350a150915021507230713051302130a0b7b0957085a275a075936590658073ba53b3725062703260326580327051707230b27690b5768590857085b0738073705365205120)) = box11982_0_gram28_run0 := by decide +kernel

private def box11982_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram28_run0.bind (run row11982Orientation.signs 7 0xa194a983a172a9419350a1509150))).map Grid.toRows)
private def box11982_0_gram28_run32 : Option (Grid 12) := box11982_0_gram28_run32Rows.map Grid.ofRows
private theorem box11982_0_gram28_run32_eq : (box11982_0_gram28_run0.bind (run row11982Orientation.signs 7 0xa194a983a172a9419350a1509150)) = box11982_0_gram28_run32 := by decide +kernel

private theorem box11982_0_gram28_run : box11982_0_gram27_left.bind (run row11982Orientation.signs 39 0xa194a983a172a9419350a150915021507230713051302130a0b7b0957085a275a075936590658073ba53b3725062703260326580327051707230b27690b5768590857085b0738073705365205120) = box11982_0_gram28_run32 :=
  run_from_eq row11982Orientation.signs 32 7 0xa194a983a172a9419350a150915021507230713051302130a0b7b0957085a275a075936590658073ba53b3725062703260326580327051707230b27690b5768590857085b0738073705365205120 box11982_0_gram28_run0_eq (box11982_0_gram28_run32_eq)

def box11982_0_gram28 : Tree 12 := .close 39 0xa194a983a172a9419350a150915021507230713051302130a0b7b0957085a275a075936590658073ba53b3725062703260326580327051707230b27690b5768590857085b0738073705365205120
private theorem box11982_0_gram28_checked : box11982_0_gram28.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box11982_0_gram28_run (by decide +kernel)

private def box11982_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram27_right.bind (run row11982Orientation.signs 1 0x9085))).map Grid.toRows)
private def box11982_0_gram29_run0 : Option (Grid 12) := box11982_0_gram29_run0Rows.map Grid.ofRows
private theorem box11982_0_gram29_run0_eq : (box11982_0_gram27_right.bind (run row11982Orientation.signs 1 0x9085)) = box11982_0_gram29_run0 := by decide +kernel

private theorem box11982_0_gram29_run : box11982_0_gram27_right.bind (run row11982Orientation.signs 1 0x9085) = box11982_0_gram29_run0 :=
  box11982_0_gram29_run0_eq

private def box11982_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram29_run0 0 0 3 5 (-104334297113236) false).map Grid.toRows)
private def box11982_0_gram29_left : Option (Grid 12) := box11982_0_gram29_leftRows.map Grid.ofRows
private theorem box11982_0_gram29_left_eq : splitChild? row11982Orientation.signs box11982_0_gram29_run0 0 0 3 5 (-104334297113236) false = box11982_0_gram29_left := by decide +kernel

private def box11982_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram29_run0 0 0 3 5 (-104334297113236) true).map Grid.toRows)
private def box11982_0_gram29_right : Option (Grid 12) := box11982_0_gram29_rightRows.map Grid.ofRows
private theorem box11982_0_gram29_right_eq : splitChild? row11982Orientation.signs box11982_0_gram29_run0 0 0 3 5 (-104334297113236) true = box11982_0_gram29_right := by decide +kernel

private def box11982_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram29_left.bind (run row11982Orientation.signs 30 0x951090b5906591a4a983a183b07391726052603265803270815072305130213092b6b27697859385a875b375a3755183817380738753705376323250))).map Grid.toRows)
private def box11982_0_gram30_run0 : Option (Grid 12) := box11982_0_gram30_run0Rows.map Grid.ofRows
private theorem box11982_0_gram30_run0_eq : (box11982_0_gram29_left.bind (run row11982Orientation.signs 30 0x951090b5906591a4a983a183b07391726052603265803270815072305130213092b6b27697859385a875b375a3755183817380738753705376323250)) = box11982_0_gram30_run0 := by decide +kernel

private theorem box11982_0_gram30_run : box11982_0_gram29_left.bind (run row11982Orientation.signs 30 0x951090b5906591a4a983a183b07391726052603265803270815072305130213092b6b27697859385a875b375a3755183817380738753705376323250) = box11982_0_gram30_run0 :=
  box11982_0_gram30_run0_eq

def box11982_0_gram30 : Tree 12 := .close 30 0x951090b5906591a4a983a183b07391726052603265803270815072305130213092b6b27697859385a875b375a3755183817380738753705376323250
private theorem box11982_0_gram30_checked : box11982_0_gram30.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box11982_0_gram30_run (by decide +kernel)

private def box11982_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram29_right.bind (run row11982Orientation.signs 26 0xa194a983a1838163917261528150215072305130213065b9968792b6b2763276978576859385a875a37565836573517387537053))).map Grid.toRows)
private def box11982_0_gram31_run0 : Option (Grid 12) := box11982_0_gram31_run0Rows.map Grid.ofRows
private theorem box11982_0_gram31_run0_eq : (box11982_0_gram29_right.bind (run row11982Orientation.signs 26 0xa194a983a1838163917261528150215072305130213065b9968792b6b2763276978576859385a875a37565836573517387537053)) = box11982_0_gram31_run0 := by decide +kernel

private theorem box11982_0_gram31_run : box11982_0_gram29_right.bind (run row11982Orientation.signs 26 0xa194a983a1838163917261528150215072305130213065b9968792b6b2763276978576859385a875a37565836573517387537053) = box11982_0_gram31_run0 :=
  box11982_0_gram31_run0_eq

def box11982_0_gram31 : Tree 12 := .close 26 0xa194a983a1838163917261528150215072305130213065b9968792b6b2763276978576859385a875a37565836573517387537053
private theorem box11982_0_gram31_checked : box11982_0_gram31.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box11982_0_gram31_run (by decide +kernel)

def box11982_0_gram29 : Tree 12 := .split 1 0x9085 3 5 (-104334297113236) box11982_0_gram30 box11982_0_gram31
private theorem box11982_0_gram29_checked : box11982_0_gram29.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram27_right = true :=
  Tree.checkToFrom_split_eq box11982_0_gram29_run box11982_0_gram29_left_eq box11982_0_gram29_right_eq box11982_0_gram30_checked box11982_0_gram31_checked

def box11982_0_gram27 : Tree 12 := .split 7 0xb2637062603296877085b3758753 0 5 (37428308195352) box11982_0_gram28 box11982_0_gram29
private theorem box11982_0_gram27_checked : box11982_0_gram27.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box11982_0_gram27_run box11982_0_gram27_left_eq box11982_0_gram27_right_eq box11982_0_gram28_checked box11982_0_gram29_checked

private def box11982_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram26_right.bind (run row11982Orientation.signs 26 0x21535192536295329271215051302130321065b96398219796879287978692768276978576859385937565836573517387539653))).map Grid.toRows)
private def box11982_0_gram32_run0 : Option (Grid 12) := box11982_0_gram32_run0Rows.map Grid.ofRows
private theorem box11982_0_gram32_run0_eq : (box11982_0_gram26_right.bind (run row11982Orientation.signs 26 0x21535192536295329271215051302130321065b96398219796879287978692768276978576859385937565836573517387539653)) = box11982_0_gram32_run0 := by decide +kernel

private theorem box11982_0_gram32_run : box11982_0_gram26_right.bind (run row11982Orientation.signs 26 0x21535192536295329271215051302130321065b96398219796879287978692768276978576859385937565836573517387539653) = box11982_0_gram32_run0 :=
  box11982_0_gram32_run0_eq

def box11982_0_gram32 : Tree 12 := .close 26 0x21535192536295329271215051302130321065b96398219796879287978692768276978576859385937565836573517387539653
private theorem box11982_0_gram32_checked : box11982_0_gram32.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box11982_0_gram32_run (by decide +kernel)

def box11982_0_gram26 : Tree 12 := .split 3 0x213032707085 3 5 (-84369692726794) box11982_0_gram27 box11982_0_gram32
private theorem box11982_0_gram26_checked : box11982_0_gram26.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram25_left = true :=
  Tree.checkToFrom_split_eq box11982_0_gram26_run box11982_0_gram26_left_eq box11982_0_gram26_right_eq box11982_0_gram27_checked box11982_0_gram32_checked

private theorem box11982_0_gram33_run : box11982_0_gram25_right.bind (run row11982Orientation.signs 0 0x0) = box11982_0_gram25_right :=
  run_from_zero row11982Orientation.signs 0 box11982_0_gram25_right

private def box11982_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram25_right 0 0 3 5 (-84369692726794) false).map Grid.toRows)
private def box11982_0_gram33_left : Option (Grid 12) := box11982_0_gram33_leftRows.map Grid.ofRows
private theorem box11982_0_gram33_left_eq : splitChild? row11982Orientation.signs box11982_0_gram25_right 0 0 3 5 (-84369692726794) false = box11982_0_gram33_left := by decide +kernel

private def box11982_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram25_right 0 0 3 5 (-84369692726794) true).map Grid.toRows)
private def box11982_0_gram33_right : Option (Grid 12) := box11982_0_gram33_rightRows.map Grid.ofRows
private theorem box11982_0_gram33_right_eq : splitChild? row11982Orientation.signs box11982_0_gram25_right 0 0 3 5 (-84369692726794) true = box11982_0_gram33_right := by decide +kernel

private def box11982_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram33_left.bind (run row11982Orientation.signs 4 0xb2639687b3758753))).map Grid.toRows)
private def box11982_0_gram34_run0 : Option (Grid 12) := box11982_0_gram34_run0Rows.map Grid.ofRows
private theorem box11982_0_gram34_run0_eq : (box11982_0_gram33_left.bind (run row11982Orientation.signs 4 0xb2639687b3758753)) = box11982_0_gram34_run0 := by decide +kernel

private theorem box11982_0_gram34_run : box11982_0_gram33_left.bind (run row11982Orientation.signs 4 0xb2639687b3758753) = box11982_0_gram34_run0 :=
  box11982_0_gram34_run0_eq

private def box11982_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram34_run0 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box11982_0_gram34_left : Option (Grid 12) := box11982_0_gram34_leftRows.map Grid.ofRows
private theorem box11982_0_gram34_left_eq : splitChild? row11982Orientation.signs box11982_0_gram34_run0 0 0 0 5 (85065168438236) false = box11982_0_gram34_left := by decide +kernel

private def box11982_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram34_run0 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box11982_0_gram34_right : Option (Grid 12) := box11982_0_gram34_rightRows.map Grid.ofRows
private theorem box11982_0_gram34_right_eq : splitChild? row11982Orientation.signs box11982_0_gram34_run0 0 0 0 5 (85065168438236) true = box11982_0_gram34_right := by decide +kernel

private def box11982_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram34_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_0_gram35_run0 : Option (Grid 12) := box11982_0_gram35_run0Rows.map Grid.ofRows
private theorem box11982_0_gram35_run0_eq : (box11982_0_gram34_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_0_gram35_run0 := by decide +kernel

private theorem box11982_0_gram35_run : box11982_0_gram34_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_0_gram35_run0 :=
  box11982_0_gram35_run0_eq

private def box11982_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram35_run0 0 0 3 5 (-104334297113236) false).map Grid.toRows)
private def box11982_0_gram35_left : Option (Grid 12) := box11982_0_gram35_leftRows.map Grid.ofRows
private theorem box11982_0_gram35_left_eq : splitChild? row11982Orientation.signs box11982_0_gram35_run0 0 0 3 5 (-104334297113236) false = box11982_0_gram35_left := by decide +kernel

private def box11982_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram35_run0 0 0 3 5 (-104334297113236) true).map Grid.toRows)
private def box11982_0_gram35_right : Option (Grid 12) := box11982_0_gram35_rightRows.map Grid.ofRows
private theorem box11982_0_gram35_right_eq : splitChild? row11982Orientation.signs box11982_0_gram35_run0 0 0 3 5 (-104334297113236) true = box11982_0_gram35_right := by decide +kernel

private def box11982_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram35_left.bind (run row11982Orientation.signs 20 0x97319721932121303210219792b691a4a983a18391728170968792b6978593857085a875a3758753))).map Grid.toRows)
private def box11982_0_gram36_run0 : Option (Grid 12) := box11982_0_gram36_run0Rows.map Grid.ofRows
private theorem box11982_0_gram36_run0_eq : (box11982_0_gram35_left.bind (run row11982Orientation.signs 20 0x97319721932121303210219792b691a4a983a18391728170968792b6978593857085a875a3758753)) = box11982_0_gram36_run0 := by decide +kernel

private theorem box11982_0_gram36_run : box11982_0_gram35_left.bind (run row11982Orientation.signs 20 0x97319721932121303210219792b691a4a983a18391728170968792b6978593857085a875a3758753) = box11982_0_gram36_run0 :=
  box11982_0_gram36_run0_eq

def box11982_0_gram36 : Tree 12 := .close 20 0x97319721932121303210219792b691a4a983a18391728170968792b6978593857085a875a3758753
private theorem box11982_0_gram36_checked : box11982_0_gram36.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram35_left = true :=
  Tree.checkToFrom_close_eq box11982_0_gram36_run (by decide +kernel)

private def box11982_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram35_right.bind (run row11982Orientation.signs 23 0xa15051a75197a085a07591a4a194a983a17370539172213092b6b27632769785768593857085a875a37551738753))).map Grid.toRows)
private def box11982_0_gram37_run0 : Option (Grid 12) := box11982_0_gram37_run0Rows.map Grid.ofRows
private theorem box11982_0_gram37_run0_eq : (box11982_0_gram35_right.bind (run row11982Orientation.signs 23 0xa15051a75197a085a07591a4a194a983a17370539172213092b6b27632769785768593857085a875a37551738753)) = box11982_0_gram37_run0 := by decide +kernel

private theorem box11982_0_gram37_run : box11982_0_gram35_right.bind (run row11982Orientation.signs 23 0xa15051a75197a085a07591a4a194a983a17370539172213092b6b27632769785768593857085a875a37551738753) = box11982_0_gram37_run0 :=
  box11982_0_gram37_run0_eq

def box11982_0_gram37 : Tree 12 := .close 23 0xa15051a75197a085a07591a4a194a983a17370539172213092b6b27632769785768593857085a875a37551738753
private theorem box11982_0_gram37_checked : box11982_0_gram37.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box11982_0_gram37_run (by decide +kernel)

def box11982_0_gram35 : Tree 12 := .split 1 0x5130 3 5 (-104334297113236) box11982_0_gram36 box11982_0_gram37
private theorem box11982_0_gram35_checked : box11982_0_gram35.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram34_left = true :=
  Tree.checkToFrom_split_eq box11982_0_gram35_run box11982_0_gram35_left_eq box11982_0_gram35_right_eq box11982_0_gram36_checked box11982_0_gram37_checked

private def box11982_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram34_right.bind (run row11982Orientation.signs 3 0x613060525130))).map Grid.toRows)
private def box11982_0_gram38_run0 : Option (Grid 12) := box11982_0_gram38_run0Rows.map Grid.ofRows
private theorem box11982_0_gram38_run0_eq : (box11982_0_gram34_right.bind (run row11982Orientation.signs 3 0x613060525130)) = box11982_0_gram38_run0 := by decide +kernel

private theorem box11982_0_gram38_run : box11982_0_gram34_right.bind (run row11982Orientation.signs 3 0x613060525130) = box11982_0_gram38_run0 :=
  box11982_0_gram38_run0_eq

private def box11982_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram38_run0 0 0 3 5 (-104334297113236) false).map Grid.toRows)
private def box11982_0_gram38_left : Option (Grid 12) := box11982_0_gram38_leftRows.map Grid.ofRows
private theorem box11982_0_gram38_left_eq : splitChild? row11982Orientation.signs box11982_0_gram38_run0 0 0 3 5 (-104334297113236) false = box11982_0_gram38_left := by decide +kernel

private def box11982_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram38_run0 0 0 3 5 (-104334297113236) true).map Grid.toRows)
private def box11982_0_gram38_right : Option (Grid 12) := box11982_0_gram38_rightRows.map Grid.ofRows
private theorem box11982_0_gram38_right_eq : splitChild? row11982Orientation.signs box11982_0_gram38_run0 0 0 3 5 (-104334297113236) true = box11982_0_gram38_right := by decide +kernel

private def box11982_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram38_left.bind (run row11982Orientation.signs 23 0x61986197819591a451a4a194a983a1837183917281706170968792b697859385a875a37587537053763232505130))).map Grid.toRows)
private def box11982_0_gram39_run0 : Option (Grid 12) := box11982_0_gram39_run0Rows.map Grid.ofRows
private theorem box11982_0_gram39_run0_eq : (box11982_0_gram38_left.bind (run row11982Orientation.signs 23 0x61986197819591a451a4a194a983a1837183917281706170968792b697859385a875a37587537053763232505130)) = box11982_0_gram39_run0 := by decide +kernel

private theorem box11982_0_gram39_run : box11982_0_gram38_left.bind (run row11982Orientation.signs 23 0x61986197819591a451a4a194a983a1837183917281706170968792b697859385a875a37587537053763232505130) = box11982_0_gram39_run0 :=
  box11982_0_gram39_run0_eq

def box11982_0_gram39 : Tree 12 := .close 23 0x61986197819591a451a4a194a983a1837183917281706170968792b697859385a875a37587537053763232505130
private theorem box11982_0_gram39_checked : box11982_0_gram39.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram38_left = true :=
  Tree.checkToFrom_close_eq box11982_0_gram39_run (by decide +kernel)

private def box11982_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram38_right.bind (run row11982Orientation.signs 30 0x61b7b1a76197b1957685b1a491a4a194a983a1835183ba5391728170213065b9968792b6b376b2763276978576859385a875b375a375658387537053))).map Grid.toRows)
private def box11982_0_gram40_run0 : Option (Grid 12) := box11982_0_gram40_run0Rows.map Grid.ofRows
private theorem box11982_0_gram40_run0_eq : (box11982_0_gram38_right.bind (run row11982Orientation.signs 30 0x61b7b1a76197b1957685b1a491a4a194a983a1835183ba5391728170213065b9968792b6b376b2763276978576859385a875b375a375658387537053)) = box11982_0_gram40_run0 := by decide +kernel

private theorem box11982_0_gram40_run : box11982_0_gram38_right.bind (run row11982Orientation.signs 30 0x61b7b1a76197b1957685b1a491a4a194a983a1835183ba5391728170213065b9968792b6b376b2763276978576859385a875b375a375658387537053) = box11982_0_gram40_run0 :=
  box11982_0_gram40_run0_eq

def box11982_0_gram40 : Tree 12 := .close 30 0x61b7b1a76197b1957685b1a491a4a194a983a1835183ba5391728170213065b9968792b6b376b2763276978576859385a875b375a375658387537053
private theorem box11982_0_gram40_checked : box11982_0_gram40.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box11982_0_gram40_run (by decide +kernel)

def box11982_0_gram38 : Tree 12 := .split 3 0x613060525130 3 5 (-104334297113236) box11982_0_gram39 box11982_0_gram40
private theorem box11982_0_gram38_checked : box11982_0_gram38.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram34_right = true :=
  Tree.checkToFrom_split_eq box11982_0_gram38_run box11982_0_gram38_left_eq box11982_0_gram38_right_eq box11982_0_gram39_checked box11982_0_gram40_checked

def box11982_0_gram34 : Tree 12 := .split 4 0xb2639687b3758753 0 5 (85065168438236) box11982_0_gram35 box11982_0_gram38
private theorem box11982_0_gram34_checked : box11982_0_gram34.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram33_left = true :=
  Tree.checkToFrom_split_eq box11982_0_gram34_run box11982_0_gram34_left_eq box11982_0_gram34_right_eq box11982_0_gram35_checked box11982_0_gram38_checked

private def box11982_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram33_right.bind (run row11982Orientation.signs 21 0x965353629352635265329271321065b92197968792879786927682769785768593756583657387539653))).map Grid.toRows)
private def box11982_0_gram41_run0 : Option (Grid 12) := box11982_0_gram41_run0Rows.map Grid.ofRows
private theorem box11982_0_gram41_run0_eq : (box11982_0_gram33_right.bind (run row11982Orientation.signs 21 0x965353629352635265329271321065b92197968792879786927682769785768593756583657387539653)) = box11982_0_gram41_run0 := by decide +kernel

private theorem box11982_0_gram41_run : box11982_0_gram33_right.bind (run row11982Orientation.signs 21 0x965353629352635265329271321065b92197968792879786927682769785768593756583657387539653) = box11982_0_gram41_run0 :=
  box11982_0_gram41_run0_eq

def box11982_0_gram41 : Tree 12 := .close 21 0x965353629352635265329271321065b92197968792879786927682769785768593756583657387539653
private theorem box11982_0_gram41_checked : box11982_0_gram41.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box11982_0_gram41_run (by decide +kernel)

def box11982_0_gram33 : Tree 12 := .split 0 0x0 3 5 (-84369692726794) box11982_0_gram34 box11982_0_gram41
private theorem box11982_0_gram33_checked : box11982_0_gram33.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram25_right = true :=
  Tree.checkToFrom_split_eq box11982_0_gram33_run box11982_0_gram33_left_eq box11982_0_gram33_right_eq box11982_0_gram34_checked box11982_0_gram41_checked

def box11982_0_gram25 : Tree 12 := .split 6 0x92b693756583657387539653 0 5 (61246738316794) box11982_0_gram26 box11982_0_gram33
private theorem box11982_0_gram25_checked : box11982_0_gram25.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11982_0_gram25_run box11982_0_gram25_left_eq box11982_0_gram25_right_eq box11982_0_gram26_checked box11982_0_gram33_checked

def box11982_0_gram1 : Tree 12 := .split 0 0x0 3 5 (-124298901499678) box11982_0_gram2 box11982_0_gram25
private theorem box11982_0_gram1_checked : box11982_0_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_0_gram1_run box11982_0_gram1_left_eq box11982_0_gram1_right_eq box11982_0_gram2_checked box11982_0_gram25_checked

private def box11982_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram0_right.bind (run row11982Orientation.signs 6 0x816361309687605265808750))).map Grid.toRows)
private def box11982_0_gram42_run0 : Option (Grid 12) := box11982_0_gram42_run0Rows.map Grid.ofRows
private theorem box11982_0_gram42_run0_eq : (box11982_0_gram0_right.bind (run row11982Orientation.signs 6 0x816361309687605265808750)) = box11982_0_gram42_run0 := by decide +kernel

private theorem box11982_0_gram42_run : box11982_0_gram0_right.bind (run row11982Orientation.signs 6 0x816361309687605265808750) = box11982_0_gram42_run0 :=
  box11982_0_gram42_run0_eq

private def box11982_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram42_run0 0 0 3 5 (-104909041416780) false).map Grid.toRows)
private def box11982_0_gram42_left : Option (Grid 12) := box11982_0_gram42_leftRows.map Grid.ofRows
private theorem box11982_0_gram42_left_eq : splitChild? row11982Orientation.signs box11982_0_gram42_run0 0 0 3 5 (-104909041416780) false = box11982_0_gram42_left := by decide +kernel

private def box11982_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_0_gram42_run0 0 0 3 5 (-104909041416780) true).map Grid.toRows)
private def box11982_0_gram42_right : Option (Grid 12) := box11982_0_gram42_rightRows.map Grid.ofRows
private theorem box11982_0_gram42_right_eq : splitChild? row11982Orientation.signs box11982_0_gram42_run0 0 0 3 5 (-104909041416780) true = box11982_0_gram42_right := by decide +kernel

private def box11982_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram42_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_0_gram43_run0 : Option (Grid 12) := box11982_0_gram43_run0Rows.map Grid.ofRows
private theorem box11982_0_gram43_run0_eq : (box11982_0_gram42_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_0_gram43_run0 := by decide +kernel

private theorem box11982_0_gram43_run : box11982_0_gram42_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_0_gram43_run0 :=
  box11982_0_gram43_run0_eq

def box11982_0_gram43 : Tree 12 := .close 1 0x5130
private theorem box11982_0_gram43_checked : box11982_0_gram43.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box11982_0_gram43_run (by decide +kernel)

private def box11982_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_0_gram42_right.bind (run row11982Orientation.signs 20 0x3160631061986197968791a4a183a95391726052213092b6b2763276978576859385937565838753))).map Grid.toRows)
private def box11982_0_gram44_run0 : Option (Grid 12) := box11982_0_gram44_run0Rows.map Grid.ofRows
private theorem box11982_0_gram44_run0_eq : (box11982_0_gram42_right.bind (run row11982Orientation.signs 20 0x3160631061986197968791a4a183a95391726052213092b6b2763276978576859385937565838753)) = box11982_0_gram44_run0 := by decide +kernel

private theorem box11982_0_gram44_run : box11982_0_gram42_right.bind (run row11982Orientation.signs 20 0x3160631061986197968791a4a183a95391726052213092b6b2763276978576859385937565838753) = box11982_0_gram44_run0 :=
  box11982_0_gram44_run0_eq

def box11982_0_gram44 : Tree 12 := .close 20 0x3160631061986197968791a4a183a95391726052213092b6b2763276978576859385937565838753
private theorem box11982_0_gram44_checked : box11982_0_gram44.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram42_right = true :=
  Tree.checkToFrom_close_eq box11982_0_gram44_run (by decide +kernel)

def box11982_0_gram42 : Tree 12 := .split 6 0x816361309687605265808750 3 5 (-104909041416780) box11982_0_gram43 box11982_0_gram44
private theorem box11982_0_gram42_checked : box11982_0_gram42.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11982_0_gram42_run box11982_0_gram42_left_eq box11982_0_gram42_right_eq box11982_0_gram43_checked box11982_0_gram44_checked

def box11982_0_gram0 : Tree 12 := .split 8 0x213053a8b27692b5b495b26340313270 0 5 (108883598559678) box11982_0_gram1 box11982_0_gram42
private theorem box11982_0_gram0_checked : box11982_0_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_0_start = true :=
  Tree.checkToFrom_split_eq box11982_0_gram0_run box11982_0_gram0_left_eq box11982_0_gram0_right_eq box11982_0_gram1_checked box11982_0_gram42_checked

def box11982_0 : CoherenceTree 12 := .box box11982_0_gram0

theorem box11982_0_checked : box11982_0.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11982_0_gram0)
    box11982_0_start_eq box11982_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
