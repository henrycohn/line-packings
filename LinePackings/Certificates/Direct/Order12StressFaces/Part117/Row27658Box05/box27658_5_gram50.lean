module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

/-! # Gram checks for row 27658 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram24_right.bind (run row27658Orientation.signs 6 0xb083b3844350807150717130))).map Grid.toRows)
private def box27658_5_gram50_run0 : Option (Grid 12) := box27658_5_gram50_run0Rows.map Grid.ofRows
private theorem box27658_5_gram50_run0_eq : (box27658_5_gram24_right.bind (run row27658Orientation.signs 6 0xb083b3844350807150717130)) = box27658_5_gram50_run0 := by decide +kernel

private theorem box27658_5_gram50_run : box27658_5_gram24_right.bind (run row27658Orientation.signs 6 0xb083b3844350807150717130) = box27658_5_gram50_run0 :=
  box27658_5_gram50_run0_eq

private def box27658_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram50_run0 0 0 1 7 (-115885129863995) false).map Grid.toRows)
private def box27658_5_gram50_left : Option (Grid 12) := box27658_5_gram50_leftRows.map Grid.ofRows
private theorem box27658_5_gram50_left_eq : splitChild? row27658Orientation.signs box27658_5_gram50_run0 0 0 1 7 (-115885129863995) false = box27658_5_gram50_left := by decide +kernel

private def box27658_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram50_run0 0 0 1 7 (-115885129863995) true).map Grid.toRows)
private def box27658_5_gram50_right : Option (Grid 12) := box27658_5_gram50_rightRows.map Grid.ofRows
private theorem box27658_5_gram50_right_eq : splitChild? row27658Orientation.signs box27658_5_gram50_run0 0 0 1 7 (-115885129863995) true = box27658_5_gram50_right := by decide +kernel

private def box27658_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram50_left.bind (run row27658Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27658_5_gram51_run0 : Option (Grid 12) := box27658_5_gram51_run0Rows.map Grid.ofRows
private theorem box27658_5_gram51_run0_eq : (box27658_5_gram50_left.bind (run row27658Orientation.signs 1 0x3071)) = box27658_5_gram51_run0 := by decide +kernel

private theorem box27658_5_gram51_run : box27658_5_gram50_left.bind (run row27658Orientation.signs 1 0x3071) = box27658_5_gram51_run0 :=
  box27658_5_gram51_run0_eq

def box27658_5_gram51 : Tree 12 := .close 1 0x3071
private theorem box27658_5_gram51_checked : box27658_5_gram51.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram51_run (by decide +kernel)

private def box27658_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram50_right.bind (run row27658Orientation.signs 12 0x9540b3849053435095405341504140314350547143715071))).map Grid.toRows)
private def box27658_5_gram52_run0 : Option (Grid 12) := box27658_5_gram52_run0Rows.map Grid.ofRows
private theorem box27658_5_gram52_run0_eq : (box27658_5_gram50_right.bind (run row27658Orientation.signs 12 0x9540b3849053435095405341504140314350547143715071)) = box27658_5_gram52_run0 := by decide +kernel

private theorem box27658_5_gram52_run : box27658_5_gram50_right.bind (run row27658Orientation.signs 12 0x9540b3849053435095405341504140314350547143715071) = box27658_5_gram52_run0 :=
  box27658_5_gram52_run0_eq

private def box27658_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram52_run0 0 0 0 7 (100805217387496) false).map Grid.toRows)
private def box27658_5_gram52_left : Option (Grid 12) := box27658_5_gram52_leftRows.map Grid.ofRows
private theorem box27658_5_gram52_left_eq : splitChild? row27658Orientation.signs box27658_5_gram52_run0 0 0 0 7 (100805217387496) false = box27658_5_gram52_left := by decide +kernel

private def box27658_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram52_run0 0 0 0 7 (100805217387496) true).map Grid.toRows)
private def box27658_5_gram52_right : Option (Grid 12) := box27658_5_gram52_rightRows.map Grid.ofRows
private theorem box27658_5_gram52_right_eq : splitChild? row27658Orientation.signs box27658_5_gram52_run0 0 0 0 7 (100805217387496) true = box27658_5_gram52_right := by decide +kernel

private def box27658_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram52_left.bind (run row27658Orientation.signs 9 0x95404031b384617321737632437132707310))).map Grid.toRows)
private def box27658_5_gram53_run0 : Option (Grid 12) := box27658_5_gram53_run0Rows.map Grid.ofRows
private theorem box27658_5_gram53_run0_eq : (box27658_5_gram52_left.bind (run row27658Orientation.signs 9 0x95404031b384617321737632437132707310)) = box27658_5_gram53_run0 := by decide +kernel

private theorem box27658_5_gram53_run : box27658_5_gram52_left.bind (run row27658Orientation.signs 9 0x95404031b384617321737632437132707310) = box27658_5_gram53_run0 :=
  box27658_5_gram53_run0_eq

private def box27658_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram53_run0 0 0 1 7 (-109710940245358) false).map Grid.toRows)
private def box27658_5_gram53_left : Option (Grid 12) := box27658_5_gram53_leftRows.map Grid.ofRows
private theorem box27658_5_gram53_left_eq : splitChild? row27658Orientation.signs box27658_5_gram53_run0 0 0 1 7 (-109710940245358) false = box27658_5_gram53_left := by decide +kernel

private def box27658_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram53_run0 0 0 1 7 (-109710940245358) true).map Grid.toRows)
private def box27658_5_gram53_right : Option (Grid 12) := box27658_5_gram53_rightRows.map Grid.ofRows
private theorem box27658_5_gram53_right_eq : splitChild? row27658Orientation.signs box27658_5_gram53_run0 0 0 1 7 (-109710940245358) true = box27658_5_gram53_right := by decide +kernel

private def box27658_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram53_left.bind (run row27658Orientation.signs 32 0xa263a253a352635265baa3b9a9b6a296b6a5b593657352739253a35153419540a9b6b6a5a165b384b59365735273617350739053763254714371507140715341437032707310))).map Grid.toRows)
private def box27658_5_gram54_run0 : Option (Grid 12) := box27658_5_gram54_run0Rows.map Grid.ofRows
private theorem box27658_5_gram54_run0_eq : (box27658_5_gram53_left.bind (run row27658Orientation.signs 32 0xa263a253a352635265baa3b9a9b6a296b6a5b593657352739253a35153419540a9b6b6a5a165b384b59365735273617350739053763254714371507140715341437032707310)) = box27658_5_gram54_run0 := by decide +kernel

private def box27658_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram54_run0.bind (run row27658Orientation.signs 3 0xa263a253a352))).map Grid.toRows)
private def box27658_5_gram54_run32 : Option (Grid 12) := box27658_5_gram54_run32Rows.map Grid.ofRows
private theorem box27658_5_gram54_run32_eq : (box27658_5_gram54_run0.bind (run row27658Orientation.signs 3 0xa263a253a352)) = box27658_5_gram54_run32 := by decide +kernel

private theorem box27658_5_gram54_run : box27658_5_gram53_left.bind (run row27658Orientation.signs 35 0xa263a253a352635265baa3b9a9b6a296b6a5b593657352739253a35153419540a9b6b6a5a165b384b59365735273617350739053763254714371507140715341437032707310) = box27658_5_gram54_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0xa263a253a352635265baa3b9a9b6a296b6a5b593657352739253a35153419540a9b6b6a5a165b384b59365735273617350739053763254714371507140715341437032707310 box27658_5_gram54_run0_eq (box27658_5_gram54_run32_eq)

def box27658_5_gram54 : Tree 12 := .close 35 0xa263a253a352635265baa3b9a9b6a296b6a5b593657352739253a35153419540a9b6b6a5a165b384b59365735273617350739053763254714371507140715341437032707310
private theorem box27658_5_gram54_checked : box27658_5_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram53_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram54_run (by decide +kernel)

private def box27658_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram53_right.bind (run row27658Orientation.signs 32 0x716565a3a352a3b9a296a952b352a9509540a296b2a5a052b29092709740a9b6a296b6a5b59392539053613292709740954065baa9b6b6a52174b593905365324270954065bab084b5935273905342515341504140319540b3848471547143715071))).map Grid.toRows)
private def box27658_5_gram55_run0 : Option (Grid 12) := box27658_5_gram55_run0Rows.map Grid.ofRows
private theorem box27658_5_gram55_run0_eq : (box27658_5_gram53_right.bind (run row27658Orientation.signs 32 0x716565a3a352a3b9a296a952b352a9509540a296b2a5a052b29092709740a9b6a296b6a5b59392539053613292709740954065baa9b6b6a52174b593905365324270954065bab084b5935273905342515341504140319540b3848471547143715071)) = box27658_5_gram55_run0 := by decide +kernel

private def box27658_5_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram55_run0.bind (run row27658Orientation.signs 17 0x716565a3a352a3b9a296a952b352a9509540a296b2a5a052b29092709740a9b6a296))).map Grid.toRows)
private def box27658_5_gram55_run32 : Option (Grid 12) := box27658_5_gram55_run32Rows.map Grid.ofRows
private theorem box27658_5_gram55_run32_eq : (box27658_5_gram55_run0.bind (run row27658Orientation.signs 17 0x716565a3a352a3b9a296a952b352a9509540a296b2a5a052b29092709740a9b6a296)) = box27658_5_gram55_run32 := by decide +kernel

private theorem box27658_5_gram55_run : box27658_5_gram53_right.bind (run row27658Orientation.signs 49 0x716565a3a352a3b9a296a952b352a9509540a296b2a5a052b29092709740a9b6a296b6a5b59392539053613292709740954065baa9b6b6a52174b593905365324270954065bab084b5935273905342515341504140319540b3848471547143715071) = box27658_5_gram55_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0x716565a3a352a3b9a296a952b352a9509540a296b2a5a052b29092709740a9b6a296b6a5b59392539053613292709740954065baa9b6b6a52174b593905365324270954065bab084b5935273905342515341504140319540b3848471547143715071 box27658_5_gram55_run0_eq (box27658_5_gram55_run32_eq)

def box27658_5_gram55 : Tree 12 := .close 49 0x716565a3a352a3b9a296a952b352a9509540a296b2a5a052b29092709740a9b6a296b6a5b59392539053613292709740954065baa9b6b6a52174b593905365324270954065bab084b5935273905342515341504140319540b3848471547143715071
private theorem box27658_5_gram55_checked : box27658_5_gram55.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram53_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram55_run (by decide +kernel)

def box27658_5_gram53 : Tree 12 := .split 9 0x95404031b384617321737632437132707310 1 7 (-109710940245358) box27658_5_gram54 box27658_5_gram55
private theorem box27658_5_gram53_checked : box27658_5_gram53.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram52_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram53_run box27658_5_gram53_left_eq box27658_5_gram53_right_eq box27658_5_gram54_checked box27658_5_gram55_checked

private def box27658_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram52_right.bind (run row27658Orientation.signs 20 0xa263a253a352a261a3b9a9b6b6a5a165b384b5936573527361732173763243715341437032707310))).map Grid.toRows)
private def box27658_5_gram56_run0 : Option (Grid 12) := box27658_5_gram56_run0Rows.map Grid.ofRows
private theorem box27658_5_gram56_run0_eq : (box27658_5_gram52_right.bind (run row27658Orientation.signs 20 0xa263a253a352a261a3b9a9b6b6a5a165b384b5936573527361732173763243715341437032707310)) = box27658_5_gram56_run0 := by decide +kernel

private theorem box27658_5_gram56_run : box27658_5_gram52_right.bind (run row27658Orientation.signs 20 0xa263a253a352a261a3b9a9b6b6a5a165b384b5936573527361732173763243715341437032707310) = box27658_5_gram56_run0 :=
  box27658_5_gram56_run0_eq

def box27658_5_gram56 : Tree 12 := .close 20 0xa263a253a352a261a3b9a9b6b6a5a165b384b5936573527361732173763243715341437032707310
private theorem box27658_5_gram56_checked : box27658_5_gram56.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram52_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram56_run (by decide +kernel)

def box27658_5_gram52 : Tree 12 := .split 12 0x9540b3849053435095405341504140314350547143715071 0 7 (100805217387496) box27658_5_gram53 box27658_5_gram56
private theorem box27658_5_gram52_checked : box27658_5_gram52.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram52_run box27658_5_gram52_left_eq box27658_5_gram52_right_eq box27658_5_gram53_checked box27658_5_gram56_checked

def box27658_5_gram50 : Tree 12 := .split 6 0xb083b3844350807150717130 1 7 (-115885129863995) box27658_5_gram51 box27658_5_gram52
theorem box27658_5_gram50_checked : box27658_5_gram50.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram50_run box27658_5_gram50_left_eq box27658_5_gram50_right_eq box27658_5_gram51_checked box27658_5_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
