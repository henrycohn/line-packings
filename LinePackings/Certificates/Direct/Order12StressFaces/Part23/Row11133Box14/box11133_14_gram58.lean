module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14.Bounds

/-! # Gram checks for row 11133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11133_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram0_right.bind (run row11133Orientation.signs 3 0x8496a3428631))).map Grid.toRows)
private def box11133_14_gram58_run0 : Option (Grid 12) := box11133_14_gram58_run0Rows.map Grid.ofRows
private theorem box11133_14_gram58_run0_eq : (box11133_14_gram0_right.bind (run row11133Orientation.signs 3 0x8496a3428631)) = box11133_14_gram58_run0 := by decide +kernel

private theorem box11133_14_gram58_run : box11133_14_gram0_right.bind (run row11133Orientation.signs 3 0x8496a3428631) = box11133_14_gram58_run0 :=
  box11133_14_gram58_run0_eq

private def box11133_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram58_run0 0 0 3 4 (73466208390839) false).map Grid.toRows)
private def box11133_14_gram58_left : Option (Grid 12) := box11133_14_gram58_leftRows.map Grid.ofRows
private theorem box11133_14_gram58_left_eq : splitChild? row11133Orientation.signs box11133_14_gram58_run0 0 0 3 4 (73466208390839) false = box11133_14_gram58_left := by decide +kernel

private def box11133_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram58_run0 0 0 3 4 (73466208390839) true).map Grid.toRows)
private def box11133_14_gram58_right : Option (Grid 12) := box11133_14_gram58_rightRows.map Grid.ofRows
private theorem box11133_14_gram58_right_eq : splitChild? row11133Orientation.signs box11133_14_gram58_run0 0 0 3 4 (73466208390839) true = box11133_14_gram58_right := by decide +kernel

private def box11133_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram58_left.bind (run row11133Orientation.signs 6 0x321021309083639493643264))).map Grid.toRows)
private def box11133_14_gram59_run0 : Option (Grid 12) := box11133_14_gram59_run0Rows.map Grid.ofRows
private theorem box11133_14_gram59_run0_eq : (box11133_14_gram58_left.bind (run row11133Orientation.signs 6 0x321021309083639493643264)) = box11133_14_gram59_run0 := by decide +kernel

private theorem box11133_14_gram59_run : box11133_14_gram58_left.bind (run row11133Orientation.signs 6 0x321021309083639493643264) = box11133_14_gram59_run0 :=
  box11133_14_gram59_run0_eq

private def box11133_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram59_run0 0 0 3 6 (136380016240259) false).map Grid.toRows)
private def box11133_14_gram59_left : Option (Grid 12) := box11133_14_gram59_leftRows.map Grid.ofRows
private theorem box11133_14_gram59_left_eq : splitChild? row11133Orientation.signs box11133_14_gram59_run0 0 0 3 6 (136380016240259) false = box11133_14_gram59_left := by decide +kernel

private def box11133_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram59_run0 0 0 3 6 (136380016240259) true).map Grid.toRows)
private def box11133_14_gram59_right : Option (Grid 12) := box11133_14_gram59_rightRows.map Grid.ofRows
private theorem box11133_14_gram59_right_eq : splitChild? row11133Orientation.signs box11133_14_gram59_run0 0 0 3 6 (136380016240259) true = box11133_14_gram59_right := by decide +kernel

private theorem box11133_14_gram60_run : box11133_14_gram59_left.bind (run row11133Orientation.signs 0 0x0) = box11133_14_gram59_left :=
  run_from_zero row11133Orientation.signs 0 box11133_14_gram59_left

private def box11133_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram59_left 0 0 3 4 (51122285324774) false).map Grid.toRows)
private def box11133_14_gram60_left : Option (Grid 12) := box11133_14_gram60_leftRows.map Grid.ofRows
private theorem box11133_14_gram60_left_eq : splitChild? row11133Orientation.signs box11133_14_gram59_left 0 0 3 4 (51122285324774) false = box11133_14_gram60_left := by decide +kernel

private def box11133_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram59_left 0 0 3 4 (51122285324774) true).map Grid.toRows)
private def box11133_14_gram60_right : Option (Grid 12) := box11133_14_gram60_rightRows.map Grid.ofRows
private theorem box11133_14_gram60_right_eq : splitChild? row11133Orientation.signs box11133_14_gram59_left 0 0 3 4 (51122285324774) true = box11133_14_gram60_right := by decide +kernel

private def box11133_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram60_left.bind (run row11133Orientation.signs 6 0x321021303210213032644031))).map Grid.toRows)
private def box11133_14_gram61_run0 : Option (Grid 12) := box11133_14_gram61_run0Rows.map Grid.ofRows
private theorem box11133_14_gram61_run0_eq : (box11133_14_gram60_left.bind (run row11133Orientation.signs 6 0x321021303210213032644031)) = box11133_14_gram61_run0 := by decide +kernel

private theorem box11133_14_gram61_run : box11133_14_gram60_left.bind (run row11133Orientation.signs 6 0x321021303210213032644031) = box11133_14_gram61_run0 :=
  box11133_14_gram61_run0_eq

private def box11133_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram61_run0 0 0 3 6 (124261756597850) false).map Grid.toRows)
private def box11133_14_gram61_left : Option (Grid 12) := box11133_14_gram61_leftRows.map Grid.ofRows
private theorem box11133_14_gram61_left_eq : splitChild? row11133Orientation.signs box11133_14_gram61_run0 0 0 3 6 (124261756597850) false = box11133_14_gram61_left := by decide +kernel

private def box11133_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram61_run0 0 0 3 6 (124261756597850) true).map Grid.toRows)
private def box11133_14_gram61_right : Option (Grid 12) := box11133_14_gram61_rightRows.map Grid.ofRows
private theorem box11133_14_gram61_right_eq : splitChild? row11133Orientation.signs box11133_14_gram61_run0 0 0 3 6 (124261756597850) true = box11133_14_gram61_right := by decide +kernel

private def box11133_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram61_left.bind (run row11133Orientation.signs 2 0x74327263))).map Grid.toRows)
private def box11133_14_gram62_run0 : Option (Grid 12) := box11133_14_gram62_run0Rows.map Grid.ofRows
private theorem box11133_14_gram62_run0_eq : (box11133_14_gram61_left.bind (run row11133Orientation.signs 2 0x74327263)) = box11133_14_gram62_run0 := by decide +kernel

private theorem box11133_14_gram62_run : box11133_14_gram61_left.bind (run row11133Orientation.signs 2 0x74327263) = box11133_14_gram62_run0 :=
  box11133_14_gram62_run0_eq

private def box11133_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram62_run0 0 0 3 4 (39950323791742) false).map Grid.toRows)
private def box11133_14_gram62_left : Option (Grid 12) := box11133_14_gram62_leftRows.map Grid.ofRows
private theorem box11133_14_gram62_left_eq : splitChild? row11133Orientation.signs box11133_14_gram62_run0 0 0 3 4 (39950323791742) false = box11133_14_gram62_left := by decide +kernel

private def box11133_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram62_run0 0 0 3 4 (39950323791742) true).map Grid.toRows)
private def box11133_14_gram62_right : Option (Grid 12) := box11133_14_gram62_rightRows.map Grid.ofRows
private theorem box11133_14_gram62_right_eq : splitChild? row11133Orientation.signs box11133_14_gram62_run0 0 0 3 4 (39950323791742) true = box11133_14_gram62_right := by decide +kernel

private def box11133_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram62_left.bind (run row11133Orientation.signs 17 0x3210213032102130321021303210a397a964a6432130a39797649364326474634031))).map Grid.toRows)
private def box11133_14_gram63_run0 : Option (Grid 12) := box11133_14_gram63_run0Rows.map Grid.ofRows
private theorem box11133_14_gram63_run0_eq : (box11133_14_gram62_left.bind (run row11133Orientation.signs 17 0x3210213032102130321021303210a397a964a6432130a39797649364326474634031)) = box11133_14_gram63_run0 := by decide +kernel

private theorem box11133_14_gram63_run : box11133_14_gram62_left.bind (run row11133Orientation.signs 17 0x3210213032102130321021303210a397a964a6432130a39797649364326474634031) = box11133_14_gram63_run0 :=
  box11133_14_gram63_run0_eq

private def box11133_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram63_run0 0 0 3 6 (118202626776646) false).map Grid.toRows)
private def box11133_14_gram63_left : Option (Grid 12) := box11133_14_gram63_leftRows.map Grid.ofRows
private theorem box11133_14_gram63_left_eq : splitChild? row11133Orientation.signs box11133_14_gram63_run0 0 0 3 6 (118202626776646) false = box11133_14_gram63_left := by decide +kernel

private def box11133_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram63_run0 0 0 3 6 (118202626776646) true).map Grid.toRows)
private def box11133_14_gram63_right : Option (Grid 12) := box11133_14_gram63_rightRows.map Grid.ofRows
private theorem box11133_14_gram63_right_eq : splitChild? row11133Orientation.signs box11133_14_gram63_run0 0 0 3 6 (118202626776646) true = box11133_14_gram63_right := by decide +kernel

private def box11133_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram63_left.bind (run row11133Orientation.signs 32 0x54b3b4a354a3b483a3b2b3a2a3425320321053ba32bab398b9a7a2b5b2a5a964a643b243b7a2a342217072bab398b9a7a2b5b2a572634263b243504354a25362b742321053bab398b9a7a2b5b2a5a964a643b243b7422170b398b9a7a397a2b5b2a5a964a26372634263a643b243b74272613210b398b9a7a397b2a56194a9648493a263a6439143b7422170a397b2a5a964976493647463a263726342637063a6436043))).map Grid.toRows)
private def box11133_14_gram64_run0 : Option (Grid 12) := box11133_14_gram64_run0Rows.map Grid.ofRows
private theorem box11133_14_gram64_run0_eq : (box11133_14_gram63_left.bind (run row11133Orientation.signs 32 0x54b3b4a354a3b483a3b2b3a2a3425320321053ba32bab398b9a7a2b5b2a5a964a643b243b7a2a342217072bab398b9a7a2b5b2a572634263b243504354a25362b742321053bab398b9a7a2b5b2a5a964a643b243b7422170b398b9a7a397a2b5b2a5a964a26372634263a643b243b74272613210b398b9a7a397b2a56194a9648493a263a6439143b7422170a397b2a5a964976493647463a263726342637063a6436043)) = box11133_14_gram64_run0 := by decide +kernel

private def box11133_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram64_run0.bind (run row11133Orientation.signs 32 0x54b3b4a354a3b483a3b2b3a2a3425320321053ba32bab398b9a7a2b5b2a5a964a643b243b7a2a342217072bab398b9a7a2b5b2a572634263b243504354a25362b742321053bab398b9a7a2b5b2a5a964a643b243b7422170b398b9a7a397a2b5b2a5a964))).map Grid.toRows)
private def box11133_14_gram64_run32 : Option (Grid 12) := box11133_14_gram64_run32Rows.map Grid.ofRows
private theorem box11133_14_gram64_run32_eq : (box11133_14_gram64_run0.bind (run row11133Orientation.signs 32 0x54b3b4a354a3b483a3b2b3a2a3425320321053ba32bab398b9a7a2b5b2a5a964a643b243b7a2a342217072bab398b9a7a2b5b2a572634263b243504354a25362b742321053bab398b9a7a2b5b2a5a964a643b243b7422170b398b9a7a397a2b5b2a5a964)) = box11133_14_gram64_run32 := by decide +kernel

private def box11133_14_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram64_run32.bind (run row11133Orientation.signs 18 0x54b3b4a354a3b483a3b2b3a2a3425320321053ba32bab398b9a7a2b5b2a5a964a643b243))).map Grid.toRows)
private def box11133_14_gram64_run64 : Option (Grid 12) := box11133_14_gram64_run64Rows.map Grid.ofRows
private theorem box11133_14_gram64_run64_eq : (box11133_14_gram64_run32.bind (run row11133Orientation.signs 18 0x54b3b4a354a3b483a3b2b3a2a3425320321053ba32bab398b9a7a2b5b2a5a964a643b243)) = box11133_14_gram64_run64 := by decide +kernel

private theorem box11133_14_gram64_run : box11133_14_gram63_left.bind (run row11133Orientation.signs 82 0x54b3b4a354a3b483a3b2b3a2a3425320321053ba32bab398b9a7a2b5b2a5a964a643b243b7a2a342217072bab398b9a7a2b5b2a572634263b243504354a25362b742321053bab398b9a7a2b5b2a5a964a643b243b7422170b398b9a7a397a2b5b2a5a964a26372634263a643b243b74272613210b398b9a7a397b2a56194a9648493a263a6439143b7422170a397b2a5a964976493647463a263726342637063a6436043) = box11133_14_gram64_run64 :=
  run_from_eq row11133Orientation.signs 32 50 0x54b3b4a354a3b483a3b2b3a2a3425320321053ba32bab398b9a7a2b5b2a5a964a643b243b7a2a342217072bab398b9a7a2b5b2a572634263b243504354a25362b742321053bab398b9a7a2b5b2a5a964a643b243b7422170b398b9a7a397a2b5b2a5a964a26372634263a643b243b74272613210b398b9a7a397b2a56194a9648493a263a6439143b7422170a397b2a5a964976493647463a263726342637063a6436043 box11133_14_gram64_run0_eq (run_from_eq row11133Orientation.signs 32 18 0x54b3b4a354a3b483a3b2b3a2a3425320321053ba32bab398b9a7a2b5b2a5a964a643b243b7a2a342217072bab398b9a7a2b5b2a572634263b243504354a25362b742321053bab398b9a7a2b5b2a5a964a643b243b7422170b398b9a7a397a2b5b2a5a964 box11133_14_gram64_run32_eq (box11133_14_gram64_run64_eq))

def box11133_14_gram64 : Tree 12 := .close 82 0x54b3b4a354a3b483a3b2b3a2a3425320321053ba32bab398b9a7a2b5b2a5a964a643b243b7a2a342217072bab398b9a7a2b5b2a572634263b243504354a25362b742321053bab398b9a7a2b5b2a5a964a643b243b7422170b398b9a7a397a2b5b2a5a964a26372634263a643b243b74272613210b398b9a7a397b2a56194a9648493a263a6439143b7422170a397b2a5a964976493647463a263726342637063a6436043
private theorem box11133_14_gram64_checked : box11133_14_gram64.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box11133_14_gram64_run (by decide +kernel)

private def box11133_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram63_right.bind (run row11133Orientation.signs 32 0xa473a3b274a2a342b398b9a7a2b5b2a532b497647263b243b7a274a2321072bab398b9a7a2b5b2a5b243b7a2b74221303210b398b9a7a2b5b2a5a9647263a643b243b74221303210b398b9a7a397a2b5b2a5a964a26372634263a643b243b74221303210b398b9a7a397b2a5a964a2637263b7422130a397b2a5a674a9649764936432647463a26372634263a643))).map Grid.toRows)
private def box11133_14_gram65_run0 : Option (Grid 12) := box11133_14_gram65_run0Rows.map Grid.ofRows
private theorem box11133_14_gram65_run0_eq : (box11133_14_gram63_right.bind (run row11133Orientation.signs 32 0xa473a3b274a2a342b398b9a7a2b5b2a532b497647263b243b7a274a2321072bab398b9a7a2b5b2a5b243b7a2b74221303210b398b9a7a2b5b2a5a9647263a643b243b74221303210b398b9a7a397a2b5b2a5a964a26372634263a643b243b74221303210b398b9a7a397b2a5a964a2637263b7422130a397b2a5a674a9649764936432647463a26372634263a643)) = box11133_14_gram65_run0 := by decide +kernel

private def box11133_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram65_run0.bind (run row11133Orientation.signs 32 0xa473a3b274a2a342b398b9a7a2b5b2a532b497647263b243b7a274a2321072bab398b9a7a2b5b2a5b243b7a2b74221303210b398b9a7a2b5b2a5a9647263a643b243b74221303210b398b9a7a397))).map Grid.toRows)
private def box11133_14_gram65_run32 : Option (Grid 12) := box11133_14_gram65_run32Rows.map Grid.ofRows
private theorem box11133_14_gram65_run32_eq : (box11133_14_gram65_run0.bind (run row11133Orientation.signs 32 0xa473a3b274a2a342b398b9a7a2b5b2a532b497647263b243b7a274a2321072bab398b9a7a2b5b2a5b243b7a2b74221303210b398b9a7a2b5b2a5a9647263a643b243b74221303210b398b9a7a397)) = box11133_14_gram65_run32 := by decide +kernel

private def box11133_14_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram65_run32.bind (run row11133Orientation.signs 7 0xa473a3b274a2a342b398b9a7a2b5))).map Grid.toRows)
private def box11133_14_gram65_run64 : Option (Grid 12) := box11133_14_gram65_run64Rows.map Grid.ofRows
private theorem box11133_14_gram65_run64_eq : (box11133_14_gram65_run32.bind (run row11133Orientation.signs 7 0xa473a3b274a2a342b398b9a7a2b5)) = box11133_14_gram65_run64 := by decide +kernel

private theorem box11133_14_gram65_run : box11133_14_gram63_right.bind (run row11133Orientation.signs 71 0xa473a3b274a2a342b398b9a7a2b5b2a532b497647263b243b7a274a2321072bab398b9a7a2b5b2a5b243b7a2b74221303210b398b9a7a2b5b2a5a9647263a643b243b74221303210b398b9a7a397a2b5b2a5a964a26372634263a643b243b74221303210b398b9a7a397b2a5a964a2637263b7422130a397b2a5a674a9649764936432647463a26372634263a643) = box11133_14_gram65_run64 :=
  run_from_eq row11133Orientation.signs 32 39 0xa473a3b274a2a342b398b9a7a2b5b2a532b497647263b243b7a274a2321072bab398b9a7a2b5b2a5b243b7a2b74221303210b398b9a7a2b5b2a5a9647263a643b243b74221303210b398b9a7a397a2b5b2a5a964a26372634263a643b243b74221303210b398b9a7a397b2a5a964a2637263b7422130a397b2a5a674a9649764936432647463a26372634263a643 box11133_14_gram65_run0_eq (run_from_eq row11133Orientation.signs 32 7 0xa473a3b274a2a342b398b9a7a2b5b2a532b497647263b243b7a274a2321072bab398b9a7a2b5b2a5b243b7a2b74221303210b398b9a7a2b5b2a5a9647263a643b243b74221303210b398b9a7a397 box11133_14_gram65_run32_eq (box11133_14_gram65_run64_eq))

def box11133_14_gram65 : Tree 12 := .close 71 0xa473a3b274a2a342b398b9a7a2b5b2a532b497647263b243b7a274a2321072bab398b9a7a2b5b2a5b243b7a2b74221303210b398b9a7a2b5b2a5a9647263a643b243b74221303210b398b9a7a397a2b5b2a5a964a26372634263a643b243b74221303210b398b9a7a397b2a5a964a2637263b7422130a397b2a5a674a9649764936432647463a26372634263a643
private theorem box11133_14_gram65_checked : box11133_14_gram65.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram65_run (by decide +kernel)

def box11133_14_gram63 : Tree 12 := .split 17 0x3210213032102130321021303210a397a964a6432130a39797649364326474634031 3 6 (118202626776646) box11133_14_gram64 box11133_14_gram65
private theorem box11133_14_gram63_checked : box11133_14_gram63.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram63_run box11133_14_gram63_left_eq box11133_14_gram63_right_eq box11133_14_gram64_checked box11133_14_gram65_checked

private def box11133_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram62_right.bind (run row11133Orientation.signs 25 0x75323240532053765076327572637063536250626532603240323240532065a753a7a3979764936432647463a64350424031))).map Grid.toRows)
private def box11133_14_gram66_run0 : Option (Grid 12) := box11133_14_gram66_run0Rows.map Grid.ofRows
private theorem box11133_14_gram66_run0_eq : (box11133_14_gram62_right.bind (run row11133Orientation.signs 25 0x75323240532053765076327572637063536250626532603240323240532065a753a7a3979764936432647463a64350424031)) = box11133_14_gram66_run0 := by decide +kernel

private theorem box11133_14_gram66_run : box11133_14_gram62_right.bind (run row11133Orientation.signs 25 0x75323240532053765076327572637063536250626532603240323240532065a753a7a3979764936432647463a64350424031) = box11133_14_gram66_run0 :=
  box11133_14_gram66_run0_eq

def box11133_14_gram66 : Tree 12 := .close 25 0x75323240532053765076327572637063536250626532603240323240532065a753a7a3979764936432647463a64350424031
private theorem box11133_14_gram66_checked : box11133_14_gram66.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram66_run (by decide +kernel)

def box11133_14_gram62 : Tree 12 := .split 2 0x74327263 3 4 (39950323791742) box11133_14_gram63 box11133_14_gram66
private theorem box11133_14_gram62_checked : box11133_14_gram62.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram62_run box11133_14_gram62_left_eq box11133_14_gram62_right_eq box11133_14_gram63_checked box11133_14_gram66_checked

private def box11133_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram61_right.bind (run row11133Orientation.signs 32 0x326565735362653232105376657353726532537672636532213053203210537665325361502121305320512032105097706365435172907251427132603221305320321050976194926472634263706395629162603221303210924391439043213093643264))).map Grid.toRows)
private def box11133_14_gram67_run0 : Option (Grid 12) := box11133_14_gram67_run0Rows.map Grid.ofRows
private theorem box11133_14_gram67_run0_eq : (box11133_14_gram61_right.bind (run row11133Orientation.signs 32 0x326565735362653232105376657353726532537672636532213053203210537665325361502121305320512032105097706365435172907251427132603221305320321050976194926472634263706395629162603221303210924391439043213093643264)) = box11133_14_gram67_run0 := by decide +kernel

private def box11133_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram67_run0.bind (run row11133Orientation.signs 19 0x3265657353626532321053766573537265325376726365322130532032105376653253615021))).map Grid.toRows)
private def box11133_14_gram67_run32 : Option (Grid 12) := box11133_14_gram67_run32Rows.map Grid.ofRows
private theorem box11133_14_gram67_run32_eq : (box11133_14_gram67_run0.bind (run row11133Orientation.signs 19 0x3265657353626532321053766573537265325376726365322130532032105376653253615021)) = box11133_14_gram67_run32 := by decide +kernel

private theorem box11133_14_gram67_run : box11133_14_gram61_right.bind (run row11133Orientation.signs 51 0x326565735362653232105376657353726532537672636532213053203210537665325361502121305320512032105097706365435172907251427132603221305320321050976194926472634263706395629162603221303210924391439043213093643264) = box11133_14_gram67_run32 :=
  run_from_eq row11133Orientation.signs 32 19 0x326565735362653232105376657353726532537672636532213053203210537665325361502121305320512032105097706365435172907251427132603221305320321050976194926472634263706395629162603221303210924391439043213093643264 box11133_14_gram67_run0_eq (box11133_14_gram67_run32_eq)

def box11133_14_gram67 : Tree 12 := .close 51 0x326565735362653232105376657353726532537672636532213053203210537665325361502121305320512032105097706365435172907251427132603221305320321050976194926472634263706395629162603221303210924391439043213093643264
private theorem box11133_14_gram67_checked : box11133_14_gram67.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram67_run (by decide +kernel)

def box11133_14_gram61 : Tree 12 := .split 6 0x321021303210213032644031 3 6 (124261756597850) box11133_14_gram62 box11133_14_gram67
private theorem box11133_14_gram61_checked : box11133_14_gram61.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram61_run box11133_14_gram61_left_eq box11133_14_gram61_right_eq box11133_14_gram62_checked box11133_14_gram67_checked

private def box11133_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram60_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_14_gram68_run0 : Option (Grid 12) := box11133_14_gram68_run0Rows.map Grid.ofRows
private theorem box11133_14_gram68_run0_eq : (box11133_14_gram60_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_14_gram68_run0 := by decide +kernel

private theorem box11133_14_gram68_run : box11133_14_gram60_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_14_gram68_run0 :=
  box11133_14_gram68_run0_eq

def box11133_14_gram68 : Tree 12 := .close 3 0x432032644031
private theorem box11133_14_gram68_checked : box11133_14_gram68.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram60_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram68_run (by decide +kernel)

def box11133_14_gram60 : Tree 12 := .split 0 0x0 3 4 (51122285324774) box11133_14_gram61 box11133_14_gram68
private theorem box11133_14_gram60_checked : box11133_14_gram60.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram60_run box11133_14_gram60_left_eq box11133_14_gram60_right_eq box11133_14_gram61_checked box11133_14_gram68_checked

private def box11133_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram59_right.bind (run row11133Orientation.signs 32 0x537253203210508653768694326472636582856243626032824182312130321085ba849686946394a8643264432121303210849665a4869453643264846381632163a643))).map Grid.toRows)
private def box11133_14_gram69_run0 : Option (Grid 12) := box11133_14_gram69_run0Rows.map Grid.ofRows
private theorem box11133_14_gram69_run0_eq : (box11133_14_gram59_right.bind (run row11133Orientation.signs 32 0x537253203210508653768694326472636582856243626032824182312130321085ba849686946394a8643264432121303210849665a4869453643264846381632163a643)) = box11133_14_gram69_run0 := by decide +kernel

private def box11133_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram69_run0.bind (run row11133Orientation.signs 2 0x53725320))).map Grid.toRows)
private def box11133_14_gram69_run32 : Option (Grid 12) := box11133_14_gram69_run32Rows.map Grid.ofRows
private theorem box11133_14_gram69_run32_eq : (box11133_14_gram69_run0.bind (run row11133Orientation.signs 2 0x53725320)) = box11133_14_gram69_run32 := by decide +kernel

private theorem box11133_14_gram69_run : box11133_14_gram59_right.bind (run row11133Orientation.signs 34 0x537253203210508653768694326472636582856243626032824182312130321085ba849686946394a8643264432121303210849665a4869453643264846381632163a643) = box11133_14_gram69_run32 :=
  run_from_eq row11133Orientation.signs 32 2 0x537253203210508653768694326472636582856243626032824182312130321085ba849686946394a8643264432121303210849665a4869453643264846381632163a643 box11133_14_gram69_run0_eq (box11133_14_gram69_run32_eq)

def box11133_14_gram69 : Tree 12 := .close 34 0x537253203210508653768694326472636582856243626032824182312130321085ba849686946394a8643264432121303210849665a4869453643264846381632163a643
private theorem box11133_14_gram69_checked : box11133_14_gram69.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram69_run (by decide +kernel)

def box11133_14_gram59 : Tree 12 := .split 6 0x321021309083639493643264 3 6 (136380016240259) box11133_14_gram60 box11133_14_gram69
private theorem box11133_14_gram59_checked : box11133_14_gram59.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram59_run box11133_14_gram59_left_eq box11133_14_gram59_right_eq box11133_14_gram60_checked box11133_14_gram69_checked

private def box11133_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram58_right.bind (run row11133Orientation.signs 4 0x6498849686948463))).map Grid.toRows)
private def box11133_14_gram70_run0 : Option (Grid 12) := box11133_14_gram70_run0Rows.map Grid.ofRows
private theorem box11133_14_gram70_run0_eq : (box11133_14_gram58_right.bind (run row11133Orientation.signs 4 0x6498849686948463)) = box11133_14_gram70_run0 := by decide +kernel

private theorem box11133_14_gram70_run : box11133_14_gram58_right.bind (run row11133Orientation.signs 4 0x6498849686948463) = box11133_14_gram70_run0 :=
  box11133_14_gram70_run0_eq

def box11133_14_gram70 : Tree 12 := .close 4 0x6498849686948463
private theorem box11133_14_gram70_checked : box11133_14_gram70.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram70_run (by decide +kernel)

def box11133_14_gram58 : Tree 12 := .split 3 0x8496a3428631 3 4 (73466208390839) box11133_14_gram59 box11133_14_gram70
theorem box11133_14_gram58_checked : box11133_14_gram58.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_14_gram58_run box11133_14_gram58_left_eq box11133_14_gram58_right_eq box11133_14_gram59_checked box11133_14_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
