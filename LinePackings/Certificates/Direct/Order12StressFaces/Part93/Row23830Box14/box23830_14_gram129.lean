module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.Bounds

/-! # Gram checks for row 23830 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_14_gram129_run : box23830_14_gram111_right.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram111_right :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram111_right

private def box23830_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram111_right 0 0 1 11 (135168954351016) false).map Grid.toRows)
private def box23830_14_gram129_left : Option (Grid 12) := box23830_14_gram129_leftRows.map Grid.ofRows
private theorem box23830_14_gram129_left_eq : splitChild? row23830Orientation.signs box23830_14_gram111_right 0 0 1 11 (135168954351016) false = box23830_14_gram129_left := by decide +kernel

private def box23830_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram111_right 0 0 1 11 (135168954351016) true).map Grid.toRows)
private def box23830_14_gram129_right : Option (Grid 12) := box23830_14_gram129_rightRows.map Grid.ofRows
private theorem box23830_14_gram129_right_eq : splitChild? row23830Orientation.signs box23830_14_gram111_right 0 0 1 11 (135168954351016) true = box23830_14_gram129_right := by decide +kernel

private theorem box23830_14_gram130_run : box23830_14_gram129_left.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram129_left :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram129_left

private def box23830_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram129_left 0 0 0 5 (198587637295604) false).map Grid.toRows)
private def box23830_14_gram130_left : Option (Grid 12) := box23830_14_gram130_leftRows.map Grid.ofRows
private theorem box23830_14_gram130_left_eq : splitChild? row23830Orientation.signs box23830_14_gram129_left 0 0 0 5 (198587637295604) false = box23830_14_gram130_left := by decide +kernel

private def box23830_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram129_left 0 0 0 5 (198587637295604) true).map Grid.toRows)
private def box23830_14_gram130_right : Option (Grid 12) := box23830_14_gram130_rightRows.map Grid.ofRows
private theorem box23830_14_gram130_right_eq : splitChild? row23830Orientation.signs box23830_14_gram129_left 0 0 0 5 (198587637295604) true = box23830_14_gram130_right := by decide +kernel

private def box23830_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram130_left.bind (run row23830Orientation.signs 4 0x3210738521505310))).map Grid.toRows)
private def box23830_14_gram131_run0 : Option (Grid 12) := box23830_14_gram131_run0Rows.map Grid.ofRows
private theorem box23830_14_gram131_run0_eq : (box23830_14_gram130_left.bind (run row23830Orientation.signs 4 0x3210738521505310)) = box23830_14_gram131_run0 := by decide +kernel

private theorem box23830_14_gram131_run : box23830_14_gram130_left.bind (run row23830Orientation.signs 4 0x3210738521505310) = box23830_14_gram131_run0 :=
  box23830_14_gram131_run0_eq

private def box23830_14_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram131_run0 0 0 1 11 (124529895141785) false).map Grid.toRows)
private def box23830_14_gram131_left : Option (Grid 12) := box23830_14_gram131_leftRows.map Grid.ofRows
private theorem box23830_14_gram131_left_eq : splitChild? row23830Orientation.signs box23830_14_gram131_run0 0 0 1 11 (124529895141785) false = box23830_14_gram131_left := by decide +kernel

private def box23830_14_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram131_run0 0 0 1 11 (124529895141785) true).map Grid.toRows)
private def box23830_14_gram131_right : Option (Grid 12) := box23830_14_gram131_rightRows.map Grid.ofRows
private theorem box23830_14_gram131_right_eq : splitChild? row23830Orientation.signs box23830_14_gram131_run0 0 0 1 11 (124529895141785) true = box23830_14_gram131_right := by decide +kernel

private def box23830_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram131_left.bind (run row23830Orientation.signs 10 0xa243a372a243a372a3944253435198b354b1b351))).map Grid.toRows)
private def box23830_14_gram132_run0 : Option (Grid 12) := box23830_14_gram132_run0Rows.map Grid.ofRows
private theorem box23830_14_gram132_run0_eq : (box23830_14_gram131_left.bind (run row23830Orientation.signs 10 0xa243a372a243a372a3944253435198b354b1b351)) = box23830_14_gram132_run0 := by decide +kernel

private theorem box23830_14_gram132_run : box23830_14_gram131_left.bind (run row23830Orientation.signs 10 0xa243a372a243a372a3944253435198b354b1b351) = box23830_14_gram132_run0 :=
  box23830_14_gram132_run0_eq

private def box23830_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram132_run0 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box23830_14_gram132_left : Option (Grid 12) := box23830_14_gram132_leftRows.map Grid.ofRows
private theorem box23830_14_gram132_left_eq : splitChild? row23830Orientation.signs box23830_14_gram132_run0 0 0 0 5 (193216745072153) false = box23830_14_gram132_left := by decide +kernel

private def box23830_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram132_run0 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box23830_14_gram132_right : Option (Grid 12) := box23830_14_gram132_rightRows.map Grid.ofRows
private theorem box23830_14_gram132_right_eq : splitChild? row23830Orientation.signs box23830_14_gram132_run0 0 0 0 5 (193216745072153) true = box23830_14_gram132_right := by decide +kernel

private def box23830_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram132_left.bind (run row23830Orientation.signs 32 0xa094a964a07264a0649094a6a29660a4a09460b2a07264b064a0b690a960a940a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a243a3724351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram133_run0 : Option (Grid 12) := box23830_14_gram133_run0Rows.map Grid.ofRows
private theorem box23830_14_gram133_run0_eq : (box23830_14_gram132_left.bind (run row23830Orientation.signs 32 0xa094a964a07264a0649094a6a29660a4a09460b2a07264b064a0b690a960a940a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a243a3724351b2514251b0514051325021505310)) = box23830_14_gram133_run0 := by decide +kernel

private def box23830_14_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram133_run0.bind (run row23830Orientation.signs 11 0xa094a964a07264a0649094a6a29660a4a09460b2a072))).map Grid.toRows)
private def box23830_14_gram133_run32 : Option (Grid 12) := box23830_14_gram133_run32Rows.map Grid.ofRows
private theorem box23830_14_gram133_run32_eq : (box23830_14_gram133_run0.bind (run row23830Orientation.signs 11 0xa094a964a07264a0649094a6a29660a4a09460b2a072)) = box23830_14_gram133_run32 := by decide +kernel

private theorem box23830_14_gram133_run : box23830_14_gram132_left.bind (run row23830Orientation.signs 43 0xa094a964a07264a0649094a6a29660a4a09460b2a07264b064a0b690a960a940a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a243a3724351b2514251b0514051325021505310) = box23830_14_gram133_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0xa094a964a07264a0649094a6a29660a4a09460b2a07264b064a0b690a960a940a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a243a3724351b2514251b0514051325021505310 box23830_14_gram133_run0_eq (box23830_14_gram133_run32_eq)

def box23830_14_gram133 : Tree 12 := .close 43 0xa094a964a07264a0649094a6a29660a4a09460b2a07264b064a0b690a960a940a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a243a3724351b2514251b0514051325021505310
private theorem box23830_14_gram133_checked : box23830_14_gram133.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram132_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram133_run (by decide +kernel)

private def box23830_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram132_right.bind (run row23830Orientation.signs 32 0xa09660a4a094a072a960a940a296a094a243a372a0727052753264b0b690a960a9407385a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a243a37275324351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram134_run0 : Option (Grid 12) := box23830_14_gram134_run0Rows.map Grid.ofRows
private theorem box23830_14_gram134_run0_eq : (box23830_14_gram132_right.bind (run row23830Orientation.signs 32 0xa09660a4a094a072a960a940a296a094a243a372a0727052753264b0b690a960a9407385a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a243a37275324351b2514251b0514051325021505310)) = box23830_14_gram134_run0 := by decide +kernel

private def box23830_14_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram134_run0.bind (run row23830Orientation.signs 14 0xa09660a4a094a072a960a940a296a094a243a372a0727052753264b0))).map Grid.toRows)
private def box23830_14_gram134_run32 : Option (Grid 12) := box23830_14_gram134_run32Rows.map Grid.ofRows
private theorem box23830_14_gram134_run32_eq : (box23830_14_gram134_run0.bind (run row23830Orientation.signs 14 0xa09660a4a094a072a960a940a296a094a243a372a0727052753264b0)) = box23830_14_gram134_run32 := by decide +kernel

private theorem box23830_14_gram134_run : box23830_14_gram132_right.bind (run row23830Orientation.signs 46 0xa09660a4a094a072a960a940a296a094a243a372a0727052753264b0b690a960a9407385a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a243a37275324351b2514251b0514051325021505310) = box23830_14_gram134_run32 :=
  run_from_eq row23830Orientation.signs 32 14 0xa09660a4a094a072a960a940a296a094a243a372a0727052753264b0b690a960a9407385a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a243a37275324351b2514251b0514051325021505310 box23830_14_gram134_run0_eq (box23830_14_gram134_run32_eq)

def box23830_14_gram134 : Tree 12 := .close 46 0xa09660a4a094a072a960a940a296a094a243a372a0727052753264b0b690a960a9407385a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a243a37275324351b2514251b0514051325021505310
private theorem box23830_14_gram134_checked : box23830_14_gram134.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram132_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram134_run (by decide +kernel)

def box23830_14_gram132 : Tree 12 := .split 10 0xa243a372a243a372a3944253435198b354b1b351 0 5 (193216745072153) box23830_14_gram133 box23830_14_gram134
private theorem box23830_14_gram132_checked : box23830_14_gram132.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram131_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram132_run box23830_14_gram132_left_eq box23830_14_gram132_right_eq box23830_14_gram133_checked box23830_14_gram134_checked

private def box23830_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram131_right.bind (run row23830Orientation.signs 12 0xa243a372a243a372a394435142514051b69098b154b1b051))).map Grid.toRows)
private def box23830_14_gram135_run0 : Option (Grid 12) := box23830_14_gram135_run0Rows.map Grid.ofRows
private theorem box23830_14_gram135_run0_eq : (box23830_14_gram131_right.bind (run row23830Orientation.signs 12 0xa243a372a243a372a394435142514051b69098b154b1b051)) = box23830_14_gram135_run0 := by decide +kernel

private theorem box23830_14_gram135_run : box23830_14_gram131_right.bind (run row23830Orientation.signs 12 0xa243a372a243a372a394435142514051b69098b154b1b051) = box23830_14_gram135_run0 :=
  box23830_14_gram135_run0_eq

private def box23830_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram135_run0 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box23830_14_gram135_left : Option (Grid 12) := box23830_14_gram135_leftRows.map Grid.ofRows
private theorem box23830_14_gram135_left_eq : splitChild? row23830Orientation.signs box23830_14_gram135_run0 0 0 0 5 (193216745072153) false = box23830_14_gram135_left := by decide +kernel

private def box23830_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram135_run0 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box23830_14_gram135_right : Option (Grid 12) := box23830_14_gram135_rightRows.map Grid.ofRows
private theorem box23830_14_gram135_right_eq : splitChild? row23830Orientation.signs box23830_14_gram135_run0 0 0 0 5 (193216745072153) true = box23830_14_gram135_right := by decide +kernel

private def box23830_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram135_left.bind (run row23830Orientation.signs 32 0xa09660a4a06460b2a09164b064a0b690a960a940a16461b260b2a07270527532703294b064b091b061b0b690321090838053a24360b2a3724351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram136_run0 : Option (Grid 12) := box23830_14_gram136_run0Rows.map Grid.ofRows
private theorem box23830_14_gram136_run0_eq : (box23830_14_gram135_left.bind (run row23830Orientation.signs 32 0xa09660a4a06460b2a09164b064a0b690a960a940a16461b260b2a07270527532703294b064b091b061b0b690321090838053a24360b2a3724351b2514251b0514051325021505310)) = box23830_14_gram136_run0 := by decide +kernel

private def box23830_14_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram136_run0.bind (run row23830Orientation.signs 4 0xa09660a4a06460b2))).map Grid.toRows)
private def box23830_14_gram136_run32 : Option (Grid 12) := box23830_14_gram136_run32Rows.map Grid.ofRows
private theorem box23830_14_gram136_run32_eq : (box23830_14_gram136_run0.bind (run row23830Orientation.signs 4 0xa09660a4a06460b2)) = box23830_14_gram136_run32 := by decide +kernel

private theorem box23830_14_gram136_run : box23830_14_gram135_left.bind (run row23830Orientation.signs 36 0xa09660a4a06460b2a09164b064a0b690a960a940a16461b260b2a07270527532703294b064b091b061b0b690321090838053a24360b2a3724351b2514251b0514051325021505310) = box23830_14_gram136_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0xa09660a4a06460b2a09164b064a0b690a960a940a16461b260b2a07270527532703294b064b091b061b0b690321090838053a24360b2a3724351b2514251b0514051325021505310 box23830_14_gram136_run0_eq (box23830_14_gram136_run32_eq)

def box23830_14_gram136 : Tree 12 := .close 36 0xa09660a4a06460b2a09164b064a0b690a960a940a16461b260b2a07270527532703294b064b091b061b0b690321090838053a24360b2a3724351b2514251b0514051325021505310
private theorem box23830_14_gram136_checked : box23830_14_gram136.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram135_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram136_run (by decide +kernel)

private def box23830_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram135_right.bind (run row23830Orientation.signs 32 0xa09660a4a964a064a043a072a09164b0a3b064a0b690a960ba40a940a164a24360b2a372a0727052753294b064b091b061b0b690321073859083b2538053a243904360b2a37275327032b3514351b2514251b051325021505310))).map Grid.toRows)
private def box23830_14_gram137_run0 : Option (Grid 12) := box23830_14_gram137_run0Rows.map Grid.ofRows
private theorem box23830_14_gram137_run0_eq : (box23830_14_gram135_right.bind (run row23830Orientation.signs 32 0xa09660a4a964a064a043a072a09164b0a3b064a0b690a960ba40a940a164a24360b2a372a0727052753294b064b091b061b0b690321073859083b2538053a243904360b2a37275327032b3514351b2514251b051325021505310)) = box23830_14_gram137_run0 := by decide +kernel

private def box23830_14_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram137_run0.bind (run row23830Orientation.signs 13 0xa09660a4a964a064a043a072a09164b0a3b064a0b690a960ba40))).map Grid.toRows)
private def box23830_14_gram137_run32 : Option (Grid 12) := box23830_14_gram137_run32Rows.map Grid.ofRows
private theorem box23830_14_gram137_run32_eq : (box23830_14_gram137_run0.bind (run row23830Orientation.signs 13 0xa09660a4a964a064a043a072a09164b0a3b064a0b690a960ba40)) = box23830_14_gram137_run32 := by decide +kernel

private theorem box23830_14_gram137_run : box23830_14_gram135_right.bind (run row23830Orientation.signs 45 0xa09660a4a964a064a043a072a09164b0a3b064a0b690a960ba40a940a164a24360b2a372a0727052753294b064b091b061b0b690321073859083b2538053a243904360b2a37275327032b3514351b2514251b051325021505310) = box23830_14_gram137_run32 :=
  run_from_eq row23830Orientation.signs 32 13 0xa09660a4a964a064a043a072a09164b0a3b064a0b690a960ba40a940a164a24360b2a372a0727052753294b064b091b061b0b690321073859083b2538053a243904360b2a37275327032b3514351b2514251b051325021505310 box23830_14_gram137_run0_eq (box23830_14_gram137_run32_eq)

def box23830_14_gram137 : Tree 12 := .close 45 0xa09660a4a964a064a043a072a09164b0a3b064a0b690a960ba40a940a164a24360b2a372a0727052753294b064b091b061b0b690321073859083b2538053a243904360b2a37275327032b3514351b2514251b051325021505310
private theorem box23830_14_gram137_checked : box23830_14_gram137.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram135_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram137_run (by decide +kernel)

def box23830_14_gram135 : Tree 12 := .split 12 0xa243a372a243a372a394435142514051b69098b154b1b051 0 5 (193216745072153) box23830_14_gram136 box23830_14_gram137
private theorem box23830_14_gram135_checked : box23830_14_gram135.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram131_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram135_run box23830_14_gram135_left_eq box23830_14_gram135_right_eq box23830_14_gram136_checked box23830_14_gram137_checked

def box23830_14_gram131 : Tree 12 := .split 4 0x3210738521505310 1 11 (124529895141785) box23830_14_gram132 box23830_14_gram135
private theorem box23830_14_gram131_checked : box23830_14_gram131.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram130_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram131_run box23830_14_gram131_left_eq box23830_14_gram131_right_eq box23830_14_gram132_checked box23830_14_gram135_checked

private def box23830_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram130_right.bind (run row23830Orientation.signs 15 0x90838053802182532153321021533210738598b32153b351325021505310))).map Grid.toRows)
private def box23830_14_gram138_run0 : Option (Grid 12) := box23830_14_gram138_run0Rows.map Grid.ofRows
private theorem box23830_14_gram138_run0_eq : (box23830_14_gram130_right.bind (run row23830Orientation.signs 15 0x90838053802182532153321021533210738598b32153b351325021505310)) = box23830_14_gram138_run0 := by decide +kernel

private theorem box23830_14_gram138_run : box23830_14_gram130_right.bind (run row23830Orientation.signs 15 0x90838053802182532153321021533210738598b32153b351325021505310) = box23830_14_gram138_run0 :=
  box23830_14_gram138_run0_eq

private def box23830_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram138_run0 0 0 1 11 (124529895141785) false).map Grid.toRows)
private def box23830_14_gram138_left : Option (Grid 12) := box23830_14_gram138_leftRows.map Grid.ofRows
private theorem box23830_14_gram138_left_eq : splitChild? row23830Orientation.signs box23830_14_gram138_run0 0 0 1 11 (124529895141785) false = box23830_14_gram138_left := by decide +kernel

private def box23830_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram138_run0 0 0 1 11 (124529895141785) true).map Grid.toRows)
private def box23830_14_gram138_right : Option (Grid 12) := box23830_14_gram138_rightRows.map Grid.ofRows
private theorem box23830_14_gram138_right_eq : splitChild? row23830Orientation.signs box23830_14_gram138_run0 0 0 1 11 (124529895141785) true = box23830_14_gram138_right := by decide +kernel

private def box23830_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram138_left.bind (run row23830Orientation.signs 2 0xa39454b1))).map Grid.toRows)
private def box23830_14_gram139_run0 : Option (Grid 12) := box23830_14_gram139_run0Rows.map Grid.ofRows
private theorem box23830_14_gram139_run0_eq : (box23830_14_gram138_left.bind (run row23830Orientation.signs 2 0xa39454b1)) = box23830_14_gram139_run0 := by decide +kernel

private theorem box23830_14_gram139_run : box23830_14_gram138_left.bind (run row23830Orientation.signs 2 0xa39454b1) = box23830_14_gram139_run0 :=
  box23830_14_gram139_run0_eq

private def box23830_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram139_run0 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box23830_14_gram139_left : Option (Grid 12) := box23830_14_gram139_leftRows.map Grid.ofRows
private theorem box23830_14_gram139_left_eq : splitChild? row23830Orientation.signs box23830_14_gram139_run0 0 0 0 5 (203958529519055) false = box23830_14_gram139_left := by decide +kernel

private def box23830_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram139_run0 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box23830_14_gram139_right : Option (Grid 12) := box23830_14_gram139_rightRows.map Grid.ofRows
private theorem box23830_14_gram139_right_eq : splitChild? row23830Orientation.signs box23830_14_gram139_run0 0 0 0 5 (203958529519055) true = box23830_14_gram139_right := by decide +kernel

private def box23830_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram139_left.bind (run row23830Orientation.signs 32 0x60a4a094a072a960a296a243a372a0727052753264b0b690a940a24360b2a372a072a964928382534253a243a372703294b064b0b69032107385908342538053a243a37275324351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram140_run0 : Option (Grid 12) := box23830_14_gram140_run0Rows.map Grid.ofRows
private theorem box23830_14_gram140_run0_eq : (box23830_14_gram139_left.bind (run row23830Orientation.signs 32 0x60a4a094a072a960a296a243a372a0727052753264b0b690a940a24360b2a372a072a964928382534253a243a372703294b064b0b69032107385908342538053a243a37275324351b2514251b0514051325021505310)) = box23830_14_gram140_run0 := by decide +kernel

private def box23830_14_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram140_run0.bind (run row23830Orientation.signs 11 0x60a4a094a072a960a296a243a372a0727052753264b0))).map Grid.toRows)
private def box23830_14_gram140_run32 : Option (Grid 12) := box23830_14_gram140_run32Rows.map Grid.ofRows
private theorem box23830_14_gram140_run32_eq : (box23830_14_gram140_run0.bind (run row23830Orientation.signs 11 0x60a4a094a072a960a296a243a372a0727052753264b0)) = box23830_14_gram140_run32 := by decide +kernel

private theorem box23830_14_gram140_run : box23830_14_gram139_left.bind (run row23830Orientation.signs 43 0x60a4a094a072a960a296a243a372a0727052753264b0b690a940a24360b2a372a072a964928382534253a243a372703294b064b0b69032107385908342538053a243a37275324351b2514251b0514051325021505310) = box23830_14_gram140_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0x60a4a094a072a960a296a243a372a0727052753264b0b690a940a24360b2a372a072a964928382534253a243a372703294b064b0b69032107385908342538053a243a37275324351b2514251b0514051325021505310 box23830_14_gram140_run0_eq (box23830_14_gram140_run32_eq)

def box23830_14_gram140 : Tree 12 := .close 43 0x60a4a094a072a960a296a243a372a0727052753264b0b690a940a24360b2a372a072a964928382534253a243a372703294b064b0b69032107385908342538053a243a37275324351b2514251b0514051325021505310
private theorem box23830_14_gram140_checked : box23830_14_gram140.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram139_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram140_run (by decide +kernel)

private def box23830_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram139_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a072a960a940a296a094a243a372a0726490a960a940a964a24360b2a372a0727052753294b064b0b69073859283908382534253a24360b2a37275327032b6903210738580b39083b25342538053a243a372b3514351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram141_run0 : Option (Grid 12) := box23830_14_gram141_run0Rows.map Grid.ofRows
private theorem box23830_14_gram141_run0_eq : (box23830_14_gram139_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a072a960a940a296a094a243a372a0726490a960a940a964a24360b2a372a0727052753294b064b0b69073859283908382534253a24360b2a37275327032b6903210738580b39083b25342538053a243a372b3514351b2514251b0514051325021505310)) = box23830_14_gram141_run0 := by decide +kernel

private def box23830_14_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram141_run0.bind (run row23830Orientation.signs 22 0x40a6a09660a4a094a072a960a940a296a094a243a372a0726490a960a940a964a24360b2a372a07270527532))).map Grid.toRows)
private def box23830_14_gram141_run32 : Option (Grid 12) := box23830_14_gram141_run32Rows.map Grid.ofRows
private theorem box23830_14_gram141_run32_eq : (box23830_14_gram141_run0.bind (run row23830Orientation.signs 22 0x40a6a09660a4a094a072a960a940a296a094a243a372a0726490a960a940a964a24360b2a372a07270527532)) = box23830_14_gram141_run32 := by decide +kernel

private theorem box23830_14_gram141_run : box23830_14_gram139_right.bind (run row23830Orientation.signs 54 0x40a6a09660a4a094a072a960a940a296a094a243a372a0726490a960a940a964a24360b2a372a0727052753294b064b0b69073859283908382534253a24360b2a37275327032b6903210738580b39083b25342538053a243a372b3514351b2514251b0514051325021505310) = box23830_14_gram141_run32 :=
  run_from_eq row23830Orientation.signs 32 22 0x40a6a09660a4a094a072a960a940a296a094a243a372a0726490a960a940a964a24360b2a372a0727052753294b064b0b69073859283908382534253a24360b2a37275327032b6903210738580b39083b25342538053a243a372b3514351b2514251b0514051325021505310 box23830_14_gram141_run0_eq (box23830_14_gram141_run32_eq)

def box23830_14_gram141 : Tree 12 := .close 54 0x40a6a09660a4a094a072a960a940a296a094a243a372a0726490a960a940a964a24360b2a372a0727052753294b064b0b69073859283908382534253a24360b2a37275327032b6903210738580b39083b25342538053a243a372b3514351b2514251b0514051325021505310
private theorem box23830_14_gram141_checked : box23830_14_gram141.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram139_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram141_run (by decide +kernel)

def box23830_14_gram139 : Tree 12 := .split 2 0xa39454b1 0 5 (203958529519055) box23830_14_gram140 box23830_14_gram141
private theorem box23830_14_gram139_checked : box23830_14_gram139.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram138_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram139_run box23830_14_gram139_left_eq box23830_14_gram139_right_eq box23830_14_gram140_checked box23830_14_gram141_checked

private def box23830_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram138_right.bind (run row23830Orientation.signs 11 0xa243a372a243a372a394425343514051b69054b1b051))).map Grid.toRows)
private def box23830_14_gram142_run0 : Option (Grid 12) := box23830_14_gram142_run0Rows.map Grid.ofRows
private theorem box23830_14_gram142_run0_eq : (box23830_14_gram138_right.bind (run row23830Orientation.signs 11 0xa243a372a243a372a394425343514051b69054b1b051)) = box23830_14_gram142_run0 := by decide +kernel

private theorem box23830_14_gram142_run : box23830_14_gram138_right.bind (run row23830Orientation.signs 11 0xa243a372a243a372a394425343514051b69054b1b051) = box23830_14_gram142_run0 :=
  box23830_14_gram142_run0_eq

private def box23830_14_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram142_run0 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box23830_14_gram142_left : Option (Grid 12) := box23830_14_gram142_leftRows.map Grid.ofRows
private theorem box23830_14_gram142_left_eq : splitChild? row23830Orientation.signs box23830_14_gram142_run0 0 0 0 5 (203958529519055) false = box23830_14_gram142_left := by decide +kernel

private def box23830_14_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram142_run0 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box23830_14_gram142_right : Option (Grid 12) := box23830_14_gram142_rightRows.map Grid.ofRows
private theorem box23830_14_gram142_right_eq : splitChild? row23830Orientation.signs box23830_14_gram142_run0 0 0 0 5 (203958529519055) true = box23830_14_gram142_right := by decide +kernel

private def box23830_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram142_left.bind (run row23830Orientation.signs 21 0x94a664b0b690a94060b2a072703294b0b69090838053a243a3724351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram143_run0 : Option (Grid 12) := box23830_14_gram143_run0Rows.map Grid.ofRows
private theorem box23830_14_gram143_run0_eq : (box23830_14_gram142_left.bind (run row23830Orientation.signs 21 0x94a664b0b690a94060b2a072703294b0b69090838053a243a3724351b2514251b0514051325021505310)) = box23830_14_gram143_run0 := by decide +kernel

private theorem box23830_14_gram143_run : box23830_14_gram142_left.bind (run row23830Orientation.signs 21 0x94a664b0b690a94060b2a072703294b0b69090838053a243a3724351b2514251b0514051325021505310) = box23830_14_gram143_run0 :=
  box23830_14_gram143_run0_eq

def box23830_14_gram143 : Tree 12 := .close 21 0x94a664b0b690a94060b2a072703294b0b69090838053a243a3724351b2514251b0514051325021505310
private theorem box23830_14_gram143_checked : box23830_14_gram143.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram142_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram143_run (by decide +kernel)

private def box23830_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram142_right.bind (run row23830Orientation.signs 32 0xa942a2b1a190a960ba40924094a642a6a29660a4a094a164a07264b091b061b064a0b6906490a960a9409283908382534253a243924360b2a372a07270527532703294b0b6903210738580b39083b25342538053a243904360b2a3727532b3514351b2514251b051325021505310))).map Grid.toRows)
private def box23830_14_gram144_run0 : Option (Grid 12) := box23830_14_gram144_run0Rows.map Grid.ofRows
private theorem box23830_14_gram144_run0_eq : (box23830_14_gram142_right.bind (run row23830Orientation.signs 32 0xa942a2b1a190a960ba40924094a642a6a29660a4a094a164a07264b091b061b064a0b6906490a960a9409283908382534253a243924360b2a372a07270527532703294b0b6903210738580b39083b25342538053a243904360b2a3727532b3514351b2514251b051325021505310)) = box23830_14_gram144_run0 := by decide +kernel

private def box23830_14_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram144_run0.bind (run row23830Orientation.signs 23 0xa942a2b1a190a960ba40924094a642a6a29660a4a094a164a07264b091b061b064a0b6906490a960a94092839083))).map Grid.toRows)
private def box23830_14_gram144_run32 : Option (Grid 12) := box23830_14_gram144_run32Rows.map Grid.ofRows
private theorem box23830_14_gram144_run32_eq : (box23830_14_gram144_run0.bind (run row23830Orientation.signs 23 0xa942a2b1a190a960ba40924094a642a6a29660a4a094a164a07264b091b061b064a0b6906490a960a94092839083)) = box23830_14_gram144_run32 := by decide +kernel

private theorem box23830_14_gram144_run : box23830_14_gram142_right.bind (run row23830Orientation.signs 55 0xa942a2b1a190a960ba40924094a642a6a29660a4a094a164a07264b091b061b064a0b6906490a960a9409283908382534253a243924360b2a372a07270527532703294b0b6903210738580b39083b25342538053a243904360b2a3727532b3514351b2514251b051325021505310) = box23830_14_gram144_run32 :=
  run_from_eq row23830Orientation.signs 32 23 0xa942a2b1a190a960ba40924094a642a6a29660a4a094a164a07264b091b061b064a0b6906490a960a9409283908382534253a243924360b2a372a07270527532703294b0b6903210738580b39083b25342538053a243904360b2a3727532b3514351b2514251b051325021505310 box23830_14_gram144_run0_eq (box23830_14_gram144_run32_eq)

def box23830_14_gram144 : Tree 12 := .close 55 0xa942a2b1a190a960ba40924094a642a6a29660a4a094a164a07264b091b061b064a0b6906490a960a9409283908382534253a243924360b2a372a07270527532703294b0b6903210738580b39083b25342538053a243904360b2a3727532b3514351b2514251b051325021505310
private theorem box23830_14_gram144_checked : box23830_14_gram144.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram142_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram144_run (by decide +kernel)

def box23830_14_gram142 : Tree 12 := .split 11 0xa243a372a243a372a394425343514051b69054b1b051 0 5 (203958529519055) box23830_14_gram143 box23830_14_gram144
private theorem box23830_14_gram142_checked : box23830_14_gram142.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram138_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram142_run box23830_14_gram142_left_eq box23830_14_gram142_right_eq box23830_14_gram143_checked box23830_14_gram144_checked

def box23830_14_gram138 : Tree 12 := .split 15 0x90838053802182532153321021533210738598b32153b351325021505310 1 11 (124529895141785) box23830_14_gram139 box23830_14_gram142
private theorem box23830_14_gram138_checked : box23830_14_gram138.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram130_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram138_run box23830_14_gram138_left_eq box23830_14_gram138_right_eq box23830_14_gram139_checked box23830_14_gram142_checked

def box23830_14_gram130 : Tree 12 := .split 0 0x0 0 5 (198587637295604) box23830_14_gram131 box23830_14_gram138
private theorem box23830_14_gram130_checked : box23830_14_gram130.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram129_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram130_run box23830_14_gram130_left_eq box23830_14_gram130_right_eq box23830_14_gram131_checked box23830_14_gram138_checked

private def box23830_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram129_right.bind (run row23830Orientation.signs 3 0x80b998b1b051))).map Grid.toRows)
private def box23830_14_gram145_run0 : Option (Grid 12) := box23830_14_gram145_run0Rows.map Grid.ofRows
private theorem box23830_14_gram145_run0_eq : (box23830_14_gram129_right.bind (run row23830Orientation.signs 3 0x80b998b1b051)) = box23830_14_gram145_run0 := by decide +kernel

private theorem box23830_14_gram145_run : box23830_14_gram129_right.bind (run row23830Orientation.signs 3 0x80b998b1b051) = box23830_14_gram145_run0 :=
  box23830_14_gram145_run0_eq

private def box23830_14_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram145_run0 0 0 0 5 (198587637295604) false).map Grid.toRows)
private def box23830_14_gram145_left : Option (Grid 12) := box23830_14_gram145_leftRows.map Grid.ofRows
private theorem box23830_14_gram145_left_eq : splitChild? row23830Orientation.signs box23830_14_gram145_run0 0 0 0 5 (198587637295604) false = box23830_14_gram145_left := by decide +kernel

private def box23830_14_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram145_run0 0 0 0 5 (198587637295604) true).map Grid.toRows)
private def box23830_14_gram145_right : Option (Grid 12) := box23830_14_gram145_rightRows.map Grid.ofRows
private theorem box23830_14_gram145_right_eq : splitChild? row23830Orientation.signs box23830_14_gram145_run0 0 0 0 5 (198587637295604) true = box23830_14_gram145_right := by decide +kernel

private def box23830_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram145_left.bind (run row23830Orientation.signs 4 0x7385908380535310))).map Grid.toRows)
private def box23830_14_gram146_run0 : Option (Grid 12) := box23830_14_gram146_run0Rows.map Grid.ofRows
private theorem box23830_14_gram146_run0_eq : (box23830_14_gram145_left.bind (run row23830Orientation.signs 4 0x7385908380535310)) = box23830_14_gram146_run0 := by decide +kernel

private theorem box23830_14_gram146_run : box23830_14_gram145_left.bind (run row23830Orientation.signs 4 0x7385908380535310) = box23830_14_gram146_run0 :=
  box23830_14_gram146_run0_eq

private def box23830_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram146_run0 0 0 1 11 (145808013560246) false).map Grid.toRows)
private def box23830_14_gram146_left : Option (Grid 12) := box23830_14_gram146_leftRows.map Grid.ofRows
private theorem box23830_14_gram146_left_eq : splitChild? row23830Orientation.signs box23830_14_gram146_run0 0 0 1 11 (145808013560246) false = box23830_14_gram146_left := by decide +kernel

private def box23830_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram146_run0 0 0 1 11 (145808013560246) true).map Grid.toRows)
private def box23830_14_gram146_right : Option (Grid 12) := box23830_14_gram146_rightRows.map Grid.ofRows
private theorem box23830_14_gram146_right_eq : splitChild? row23830Orientation.signs box23830_14_gram146_run0 0 0 1 11 (145808013560246) true = box23830_14_gram146_right := by decide +kernel

private def box23830_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram146_left.bind (run row23830Orientation.signs 6 0xa39442534351405154b1b051))).map Grid.toRows)
private def box23830_14_gram147_run0 : Option (Grid 12) := box23830_14_gram147_run0Rows.map Grid.ofRows
private theorem box23830_14_gram147_run0_eq : (box23830_14_gram146_left.bind (run row23830Orientation.signs 6 0xa39442534351405154b1b051)) = box23830_14_gram147_run0 := by decide +kernel

private theorem box23830_14_gram147_run : box23830_14_gram146_left.bind (run row23830Orientation.signs 6 0xa39442534351405154b1b051) = box23830_14_gram147_run0 :=
  box23830_14_gram147_run0_eq

private def box23830_14_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram147_run0 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box23830_14_gram147_left : Option (Grid 12) := box23830_14_gram147_leftRows.map Grid.ofRows
private theorem box23830_14_gram147_left_eq : splitChild? row23830Orientation.signs box23830_14_gram147_run0 0 0 0 5 (193216745072153) false = box23830_14_gram147_left := by decide +kernel

private def box23830_14_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram147_run0 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box23830_14_gram147_right : Option (Grid 12) := box23830_14_gram147_rightRows.map Grid.ofRows
private theorem box23830_14_gram147_right_eq : splitChild? row23830Orientation.signs box23830_14_gram147_run0 0 0 0 5 (193216745072153) true = box23830_14_gram147_right := by decide +kernel

private def box23830_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram147_left.bind (run row23830Orientation.signs 32 0x60a460b2a072a2b1a09164b091b064a0b690ba40a940a16460b2a07264b061b0b6909083b2538053a24360b2a372703290b1b3514351b251b0514051b6904250325021505310))).map Grid.toRows)
private def box23830_14_gram148_run0 : Option (Grid 12) := box23830_14_gram148_run0Rows.map Grid.ofRows
private theorem box23830_14_gram148_run0_eq : (box23830_14_gram147_left.bind (run row23830Orientation.signs 32 0x60a460b2a072a2b1a09164b091b064a0b690ba40a940a16460b2a07264b061b0b6909083b2538053a24360b2a372703290b1b3514351b251b0514051b6904250325021505310)) = box23830_14_gram148_run0 := by decide +kernel

private def box23830_14_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram148_run0.bind (run row23830Orientation.signs 3 0x60a460b2a072))).map Grid.toRows)
private def box23830_14_gram148_run32 : Option (Grid 12) := box23830_14_gram148_run32Rows.map Grid.ofRows
private theorem box23830_14_gram148_run32_eq : (box23830_14_gram148_run0.bind (run row23830Orientation.signs 3 0x60a460b2a072)) = box23830_14_gram148_run32 := by decide +kernel

private theorem box23830_14_gram148_run : box23830_14_gram147_left.bind (run row23830Orientation.signs 35 0x60a460b2a072a2b1a09164b091b064a0b690ba40a940a16460b2a07264b061b0b6909083b2538053a24360b2a372703290b1b3514351b251b0514051b6904250325021505310) = box23830_14_gram148_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0x60a460b2a072a2b1a09164b091b064a0b690ba40a940a16460b2a07264b061b0b6909083b2538053a24360b2a372703290b1b3514351b251b0514051b6904250325021505310 box23830_14_gram148_run0_eq (box23830_14_gram148_run32_eq)

def box23830_14_gram148 : Tree 12 := .close 35 0x60a460b2a072a2b1a09164b091b064a0b690ba40a940a16460b2a07264b061b0b6909083b2538053a24360b2a372703290b1b3514351b251b0514051b6904250325021505310
private theorem box23830_14_gram148_checked : box23830_14_gram148.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram147_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram148_run (by decide +kernel)

private def box23830_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram147_right.bind (run row23830Orientation.signs 32 0x60a460b2a072a2b164b064a0b690ba40a164b25360b2a172a07270527532713264b061b0b690649071203210b398738598b39083b2538053a243904360b2a3727032b3514351b251b0514051b6904250325021505310))).map Grid.toRows)
private def box23830_14_gram149_run0 : Option (Grid 12) := box23830_14_gram149_run0Rows.map Grid.ofRows
private theorem box23830_14_gram149_run0_eq : (box23830_14_gram147_right.bind (run row23830Orientation.signs 32 0x60a460b2a072a2b164b064a0b690ba40a164b25360b2a172a07270527532713264b061b0b690649071203210b398738598b39083b2538053a243904360b2a3727032b3514351b251b0514051b6904250325021505310)) = box23830_14_gram149_run0 := by decide +kernel

private def box23830_14_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram149_run0.bind (run row23830Orientation.signs 11 0x60a460b2a072a2b164b064a0b690ba40a164b25360b2))).map Grid.toRows)
private def box23830_14_gram149_run32 : Option (Grid 12) := box23830_14_gram149_run32Rows.map Grid.ofRows
private theorem box23830_14_gram149_run32_eq : (box23830_14_gram149_run0.bind (run row23830Orientation.signs 11 0x60a460b2a072a2b164b064a0b690ba40a164b25360b2)) = box23830_14_gram149_run32 := by decide +kernel

private theorem box23830_14_gram149_run : box23830_14_gram147_right.bind (run row23830Orientation.signs 43 0x60a460b2a072a2b164b064a0b690ba40a164b25360b2a172a07270527532713264b061b0b690649071203210b398738598b39083b2538053a243904360b2a3727032b3514351b251b0514051b6904250325021505310) = box23830_14_gram149_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0x60a460b2a072a2b164b064a0b690ba40a164b25360b2a172a07270527532713264b061b0b690649071203210b398738598b39083b2538053a243904360b2a3727032b3514351b251b0514051b6904250325021505310 box23830_14_gram149_run0_eq (box23830_14_gram149_run32_eq)

def box23830_14_gram149 : Tree 12 := .close 43 0x60a460b2a072a2b164b064a0b690ba40a164b25360b2a172a07270527532713264b061b0b690649071203210b398738598b39083b2538053a243904360b2a3727032b3514351b251b0514051b6904250325021505310
private theorem box23830_14_gram149_checked : box23830_14_gram149.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram147_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram149_run (by decide +kernel)

def box23830_14_gram147 : Tree 12 := .split 6 0xa39442534351405154b1b051 0 5 (193216745072153) box23830_14_gram148 box23830_14_gram149
private theorem box23830_14_gram147_checked : box23830_14_gram147.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram146_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram147_run box23830_14_gram147_left_eq box23830_14_gram147_right_eq box23830_14_gram148_checked box23830_14_gram149_checked

private def box23830_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram146_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_14_gram150_run0 : Option (Grid 12) := box23830_14_gram150_run0Rows.map Grid.ofRows
private theorem box23830_14_gram150_run0_eq : (box23830_14_gram146_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_14_gram150_run0 := by decide +kernel

private theorem box23830_14_gram150_run : box23830_14_gram146_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_14_gram150_run0 :=
  box23830_14_gram150_run0_eq

def box23830_14_gram150 : Tree 12 := .close 1 0x98b1
private theorem box23830_14_gram150_checked : box23830_14_gram150.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram146_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram150_run (by decide +kernel)

def box23830_14_gram146 : Tree 12 := .split 4 0x7385908380535310 1 11 (145808013560246) box23830_14_gram147 box23830_14_gram150
private theorem box23830_14_gram146_checked : box23830_14_gram146.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram145_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram146_run box23830_14_gram146_left_eq box23830_14_gram146_right_eq box23830_14_gram147_checked box23830_14_gram150_checked

private def box23830_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram145_right.bind (run row23830Orientation.signs 4 0x7385805332505310))).map Grid.toRows)
private def box23830_14_gram151_run0 : Option (Grid 12) := box23830_14_gram151_run0Rows.map Grid.ofRows
private theorem box23830_14_gram151_run0_eq : (box23830_14_gram145_right.bind (run row23830Orientation.signs 4 0x7385805332505310)) = box23830_14_gram151_run0 := by decide +kernel

private theorem box23830_14_gram151_run : box23830_14_gram145_right.bind (run row23830Orientation.signs 4 0x7385805332505310) = box23830_14_gram151_run0 :=
  box23830_14_gram151_run0_eq

private def box23830_14_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram151_run0 0 0 1 11 (145808013560246) false).map Grid.toRows)
private def box23830_14_gram151_left : Option (Grid 12) := box23830_14_gram151_leftRows.map Grid.ofRows
private theorem box23830_14_gram151_left_eq : splitChild? row23830Orientation.signs box23830_14_gram151_run0 0 0 1 11 (145808013560246) false = box23830_14_gram151_left := by decide +kernel

private def box23830_14_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram151_run0 0 0 1 11 (145808013560246) true).map Grid.toRows)
private def box23830_14_gram151_right : Option (Grid 12) := box23830_14_gram151_rightRows.map Grid.ofRows
private theorem box23830_14_gram151_right_eq : splitChild? row23830Orientation.signs box23830_14_gram151_run0 0 0 1 11 (145808013560246) true = box23830_14_gram151_right := by decide +kernel

private def box23830_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram151_left.bind (run row23830Orientation.signs 20 0xa24360b2b690b25360b2a372b690b398a3949083b25398b380b342534351b39898b354b1b351b051))).map Grid.toRows)
private def box23830_14_gram152_run0 : Option (Grid 12) := box23830_14_gram152_run0Rows.map Grid.ofRows
private theorem box23830_14_gram152_run0_eq : (box23830_14_gram151_left.bind (run row23830Orientation.signs 20 0xa24360b2b690b25360b2a372b690b398a3949083b25398b380b342534351b39898b354b1b351b051)) = box23830_14_gram152_run0 := by decide +kernel

private theorem box23830_14_gram152_run : box23830_14_gram151_left.bind (run row23830Orientation.signs 20 0xa24360b2b690b25360b2a372b690b398a3949083b25398b380b342534351b39898b354b1b351b051) = box23830_14_gram152_run0 :=
  box23830_14_gram152_run0_eq

private def box23830_14_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram152_run0 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box23830_14_gram152_left : Option (Grid 12) := box23830_14_gram152_leftRows.map Grid.ofRows
private theorem box23830_14_gram152_left_eq : splitChild? row23830Orientation.signs box23830_14_gram152_run0 0 0 0 5 (203958529519055) false = box23830_14_gram152_left := by decide +kernel

private def box23830_14_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram152_run0 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box23830_14_gram152_right : Option (Grid 12) := box23830_14_gram152_rightRows.map Grid.ofRows
private theorem box23830_14_gram152_right_eq : splitChild? row23830Orientation.signs box23830_14_gram152_run0 0 0 0 5 (203958529519055) true = box23830_14_gram152_right := by decide +kernel

private def box23830_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram152_left.bind (run row23830Orientation.signs 32 0x60a4a06460b2a072a2b164b064a0b690ba40a1649083b25360b2a172a07270527532713264b061b0b690649061907120321080b9b39891b5738598b39083b2538053a243904360b2a37275327032b3514351b2514251b0514051b6903250215095405310))).map Grid.toRows)
private def box23830_14_gram153_run0 : Option (Grid 12) := box23830_14_gram153_run0Rows.map Grid.ofRows
private theorem box23830_14_gram153_run0_eq : (box23830_14_gram152_left.bind (run row23830Orientation.signs 32 0x60a4a06460b2a072a2b164b064a0b690ba40a1649083b25360b2a172a07270527532713264b061b0b690649061907120321080b9b39891b5738598b39083b2538053a243904360b2a37275327032b3514351b2514251b0514051b6903250215095405310)) = box23830_14_gram153_run0 := by decide +kernel

private def box23830_14_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram153_run0.bind (run row23830Orientation.signs 18 0x60a4a06460b2a072a2b164b064a0b690ba40a1649083b25360b2a172a072705275327132))).map Grid.toRows)
private def box23830_14_gram153_run32 : Option (Grid 12) := box23830_14_gram153_run32Rows.map Grid.ofRows
private theorem box23830_14_gram153_run32_eq : (box23830_14_gram153_run0.bind (run row23830Orientation.signs 18 0x60a4a06460b2a072a2b164b064a0b690ba40a1649083b25360b2a172a072705275327132)) = box23830_14_gram153_run32 := by decide +kernel

private theorem box23830_14_gram153_run : box23830_14_gram152_left.bind (run row23830Orientation.signs 50 0x60a4a06460b2a072a2b164b064a0b690ba40a1649083b25360b2a172a07270527532713264b061b0b690649061907120321080b9b39891b5738598b39083b2538053a243904360b2a37275327032b3514351b2514251b0514051b6903250215095405310) = box23830_14_gram153_run32 :=
  run_from_eq row23830Orientation.signs 32 18 0x60a4a06460b2a072a2b164b064a0b690ba40a1649083b25360b2a172a07270527532713264b061b0b690649061907120321080b9b39891b5738598b39083b2538053a243904360b2a37275327032b3514351b2514251b0514051b6903250215095405310 box23830_14_gram153_run0_eq (box23830_14_gram153_run32_eq)

def box23830_14_gram153 : Tree 12 := .close 50 0x60a4a06460b2a072a2b164b064a0b690ba40a1649083b25360b2a172a07270527532713264b061b0b690649061907120321080b9b39891b5738598b39083b2538053a243904360b2a37275327032b3514351b2514251b0514051b6903250215095405310
private theorem box23830_14_gram153_checked : box23830_14_gram153.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram152_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram153_run (by decide +kernel)

private def box23830_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram152_right.bind (run row23830Orientation.signs 7 0xb031b39898b3b39898b3b3515310))).map Grid.toRows)
private def box23830_14_gram154_run0 : Option (Grid 12) := box23830_14_gram154_run0Rows.map Grid.ofRows
private theorem box23830_14_gram154_run0_eq : (box23830_14_gram152_right.bind (run row23830Orientation.signs 7 0xb031b39898b3b39898b3b3515310)) = box23830_14_gram154_run0 := by decide +kernel

private theorem box23830_14_gram154_run : box23830_14_gram152_right.bind (run row23830Orientation.signs 7 0xb031b39898b3b39898b3b3515310) = box23830_14_gram154_run0 :=
  box23830_14_gram154_run0_eq

def box23830_14_gram154 : Tree 12 := .close 7 0xb031b39898b3b39898b3b3515310
private theorem box23830_14_gram154_checked : box23830_14_gram154.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram152_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram154_run (by decide +kernel)

def box23830_14_gram152 : Tree 12 := .split 20 0xa24360b2b690b25360b2a372b690b398a3949083b25398b380b342534351b39898b354b1b351b051 0 5 (203958529519055) box23830_14_gram153 box23830_14_gram154
private theorem box23830_14_gram152_checked : box23830_14_gram152.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram151_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram152_run box23830_14_gram152_left_eq box23830_14_gram152_right_eq box23830_14_gram153_checked box23830_14_gram154_checked

private def box23830_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram151_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_14_gram155_run0 : Option (Grid 12) := box23830_14_gram155_run0Rows.map Grid.ofRows
private theorem box23830_14_gram155_run0_eq : (box23830_14_gram151_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_14_gram155_run0 := by decide +kernel

private theorem box23830_14_gram155_run : box23830_14_gram151_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_14_gram155_run0 :=
  box23830_14_gram155_run0_eq

def box23830_14_gram155 : Tree 12 := .close 1 0x98b1
private theorem box23830_14_gram155_checked : box23830_14_gram155.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram151_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram155_run (by decide +kernel)

def box23830_14_gram151 : Tree 12 := .split 4 0x7385805332505310 1 11 (145808013560246) box23830_14_gram152 box23830_14_gram155
private theorem box23830_14_gram151_checked : box23830_14_gram151.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram145_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram151_run box23830_14_gram151_left_eq box23830_14_gram151_right_eq box23830_14_gram152_checked box23830_14_gram155_checked

def box23830_14_gram145 : Tree 12 := .split 3 0x80b998b1b051 0 5 (198587637295604) box23830_14_gram146 box23830_14_gram151
private theorem box23830_14_gram145_checked : box23830_14_gram145.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram129_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram145_run box23830_14_gram145_left_eq box23830_14_gram145_right_eq box23830_14_gram146_checked box23830_14_gram151_checked

def box23830_14_gram129 : Tree 12 := .split 0 0x0 1 11 (135168954351016) box23830_14_gram130 box23830_14_gram145
theorem box23830_14_gram129_checked : box23830_14_gram129.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram111_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram129_run box23830_14_gram129_left_eq box23830_14_gram129_right_eq box23830_14_gram130_checked box23830_14_gram145_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
