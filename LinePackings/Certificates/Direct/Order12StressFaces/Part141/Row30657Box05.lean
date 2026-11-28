module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30657_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30657_5_start : Option (Grid 12) := box30657_5_startRows.map Grid.ofRows
private theorem box30657_5_start_eq : (some (angleStart row30657Pattern row30657Cuts (205635062673177, 206004498580110))) = box30657_5_start := by decide +kernel

private def box30657_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_5_start.bind (run row30657Orientation.signs 14 0x817484a7a28771a473b8a4b782b782bab3a973a9a4b842b753967685))).map Grid.toRows)
private def box30657_5_gram0_run0 : Option (Grid 12) := box30657_5_gram0_run0Rows.map Grid.ofRows
private theorem box30657_5_gram0_run0_eq : (box30657_5_start.bind (run row30657Orientation.signs 14 0x817484a7a28771a473b8a4b782b782bab3a973a9a4b842b753967685)) = box30657_5_gram0_run0 := by decide +kernel

private theorem box30657_5_gram0_run : box30657_5_start.bind (run row30657Orientation.signs 14 0x817484a7a28771a473b8a4b782b782bab3a973a9a4b842b753967685) = box30657_5_gram0_run0 :=
  box30657_5_gram0_run0_eq

private def box30657_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_5_gram0_run0 0 0 6 7 (81613069584240) false).map Grid.toRows)
private def box30657_5_gram0_left : Option (Grid 12) := box30657_5_gram0_leftRows.map Grid.ofRows
private theorem box30657_5_gram0_left_eq : splitChild? row30657Orientation.signs box30657_5_gram0_run0 0 0 6 7 (81613069584240) false = box30657_5_gram0_left := by decide +kernel

private def box30657_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_5_gram0_run0 0 0 6 7 (81613069584240) true).map Grid.toRows)
private def box30657_5_gram0_right : Option (Grid 12) := box30657_5_gram0_rightRows.map Grid.ofRows
private theorem box30657_5_gram0_right_eq : splitChild? row30657Orientation.signs box30657_5_gram0_run0 0 0 6 7 (81613069584240) true = box30657_5_gram0_right := by decide +kernel

private def box30657_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_5_gram0_left.bind (run row30657Orientation.signs 32 0x73b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b9b07373b87082b37676b4b083807364b77386b3766472))).map Grid.toRows)
private def box30657_5_gram1_run0 : Option (Grid 12) := box30657_5_gram1_run0Rows.map Grid.ofRows
private theorem box30657_5_gram1_run0_eq : (box30657_5_gram0_left.bind (run row30657Orientation.signs 32 0x73b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b9b07373b87082b37676b4b083807364b77386b3766472)) = box30657_5_gram1_run0 := by decide +kernel

private def box30657_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_5_gram1_run0.bind (run row30657Orientation.signs 14 0x73b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b2))).map Grid.toRows)
private def box30657_5_gram1_run32 : Option (Grid 12) := box30657_5_gram1_run32Rows.map Grid.ofRows
private theorem box30657_5_gram1_run32_eq : (box30657_5_gram1_run0.bind (run row30657Orientation.signs 14 0x73b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b2)) = box30657_5_gram1_run32 := by decide +kernel

private theorem box30657_5_gram1_run : box30657_5_gram0_left.bind (run row30657Orientation.signs 46 0x73b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b9b07373b87082b37676b4b083807364b77386b3766472) = box30657_5_gram1_run32 :=
  run_from_eq row30657Orientation.signs 32 14 0x73b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b9b07373b87082b37676b4b083807364b77386b3766472 box30657_5_gram1_run0_eq (box30657_5_gram1_run32_eq)

private def box30657_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_5_gram1_run32 0 0 6 7 (52183242243926) false).map Grid.toRows)
private def box30657_5_gram1_left : Option (Grid 12) := box30657_5_gram1_leftRows.map Grid.ofRows
private theorem box30657_5_gram1_left_eq : splitChild? row30657Orientation.signs box30657_5_gram1_run32 0 0 6 7 (52183242243926) false = box30657_5_gram1_left := by decide +kernel

private def box30657_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_5_gram1_run32 0 0 6 7 (52183242243926) true).map Grid.toRows)
private def box30657_5_gram1_right : Option (Grid 12) := box30657_5_gram1_rightRows.map Grid.ofRows
private theorem box30657_5_gram1_right_eq : splitChild? row30657Orientation.signs box30657_5_gram1_run32 0 0 6 7 (52183242243926) true = box30657_5_gram1_right := by decide +kernel

private def box30657_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_5_gram1_left.bind (run row30657Orientation.signs 3 0x769363b797b6))).map Grid.toRows)
private def box30657_5_gram2_run0 : Option (Grid 12) := box30657_5_gram2_run0Rows.map Grid.ofRows
private theorem box30657_5_gram2_run0_eq : (box30657_5_gram1_left.bind (run row30657Orientation.signs 3 0x769363b797b6)) = box30657_5_gram2_run0 := by decide +kernel

private theorem box30657_5_gram2_run : box30657_5_gram1_left.bind (run row30657Orientation.signs 3 0x769363b797b6) = box30657_5_gram2_run0 :=
  box30657_5_gram2_run0_eq

def box30657_5_gram2 : Tree 12 := .close 3 0x769363b797b6
private theorem box30657_5_gram2_checked : box30657_5_gram2.checkToFrom row30657Orientation.signs (fun _ => false) box30657_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30657_5_gram2_run (by decide +kernel)

private def box30657_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_5_gram1_right.bind (run row30657Orientation.signs 32 0x907690a560a5a06570946083a073807350737053904370b240b240515341504175ba63b953a950a9a3b873b842b743a7a9b695b6b5a6b296b58654867386b3769276907697a392a36083b073a0738073607370b240b2a07263b9a3b873b8a6b786b742b732b797b6b376b276a673b07370b2))).map Grid.toRows)
private def box30657_5_gram3_run0 : Option (Grid 12) := box30657_5_gram3_run0Rows.map Grid.ofRows
private theorem box30657_5_gram3_run0_eq : (box30657_5_gram1_right.bind (run row30657Orientation.signs 32 0x907690a560a5a06570946083a073807350737053904370b240b240515341504175ba63b953a950a9a3b873b842b743a7a9b695b6b5a6b296b58654867386b3769276907697a392a36083b073a0738073607370b240b2a07263b9a3b873b8a6b786b742b732b797b6b376b276a673b07370b2)) = box30657_5_gram3_run0 := by decide +kernel

private def box30657_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_5_gram3_run0.bind (run row30657Orientation.signs 25 0x907690a560a5a06570946083a073807350737053904370b240b240515341504175ba63b953a950a9a3b873b842b743a7a9b6))).map Grid.toRows)
private def box30657_5_gram3_run32 : Option (Grid 12) := box30657_5_gram3_run32Rows.map Grid.ofRows
private theorem box30657_5_gram3_run32_eq : (box30657_5_gram3_run0.bind (run row30657Orientation.signs 25 0x907690a560a5a06570946083a073807350737053904370b240b240515341504175ba63b953a950a9a3b873b842b743a7a9b6)) = box30657_5_gram3_run32 := by decide +kernel

private theorem box30657_5_gram3_run : box30657_5_gram1_right.bind (run row30657Orientation.signs 57 0x907690a560a5a06570946083a073807350737053904370b240b240515341504175ba63b953a950a9a3b873b842b743a7a9b695b6b5a6b296b58654867386b3769276907697a392a36083b073a0738073607370b240b2a07263b9a3b873b8a6b786b742b732b797b6b376b276a673b07370b2) = box30657_5_gram3_run32 :=
  run_from_eq row30657Orientation.signs 32 25 0x907690a560a5a06570946083a073807350737053904370b240b240515341504175ba63b953a950a9a3b873b842b743a7a9b695b6b5a6b296b58654867386b3769276907697a392a36083b073a0738073607370b240b2a07263b9a3b873b8a6b786b742b732b797b6b376b276a673b07370b2 box30657_5_gram3_run0_eq (box30657_5_gram3_run32_eq)

def box30657_5_gram3 : Tree 12 := .close 57 0x907690a560a5a06570946083a073807350737053904370b240b240515341504175ba63b953a950a9a3b873b842b743a7a9b695b6b5a6b296b58654867386b3769276907697a392a36083b073a0738073607370b240b2a07263b9a3b873b8a6b786b742b732b797b6b376b276a673b07370b2
private theorem box30657_5_gram3_checked : box30657_5_gram3.checkToFrom row30657Orientation.signs (fun _ => false) box30657_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30657_5_gram3_run (by decide +kernel)

def box30657_5_gram1 : Tree 12 := .split 46 0x73b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b973b8b376b07370b263b9b07373b87082b37676b4b083807364b77386b3766472 6 7 (52183242243926) box30657_5_gram2 box30657_5_gram3
private theorem box30657_5_gram1_checked : box30657_5_gram1.checkToFrom row30657Orientation.signs (fun _ => false) box30657_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30657_5_gram1_run box30657_5_gram1_left_eq box30657_5_gram1_right_eq box30657_5_gram2_checked box30657_5_gram3_checked

private def box30657_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_5_gram0_right.bind (run row30657Orientation.signs 1 0x7586))).map Grid.toRows)
private def box30657_5_gram4_run0 : Option (Grid 12) := box30657_5_gram4_run0Rows.map Grid.ofRows
private theorem box30657_5_gram4_run0_eq : (box30657_5_gram0_right.bind (run row30657Orientation.signs 1 0x7586)) = box30657_5_gram4_run0 := by decide +kernel

private theorem box30657_5_gram4_run : box30657_5_gram0_right.bind (run row30657Orientation.signs 1 0x7586) = box30657_5_gram4_run0 :=
  box30657_5_gram4_run0_eq

private def box30657_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_5_gram4_run0 0 0 6 7 (112927827257517) false).map Grid.toRows)
private def box30657_5_gram4_left : Option (Grid 12) := box30657_5_gram4_leftRows.map Grid.ofRows
private theorem box30657_5_gram4_left_eq : splitChild? row30657Orientation.signs box30657_5_gram4_run0 0 0 6 7 (112927827257517) false = box30657_5_gram4_left := by decide +kernel

private def box30657_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_5_gram4_run0 0 0 6 7 (112927827257517) true).map Grid.toRows)
private def box30657_5_gram4_right : Option (Grid 12) := box30657_5_gram4_rightRows.map Grid.ofRows
private theorem box30657_5_gram4_right_eq : splitChild? row30657Orientation.signs box30657_5_gram4_run0 0 0 6 7 (112927827257517) true = box30657_5_gram4_right := by decide +kernel

private def box30657_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_5_gram4_left.bind (run row30657Orientation.signs 13 0xb073607370b2b073b0727082b37680737386538686b782b7b276))).map Grid.toRows)
private def box30657_5_gram5_run0 : Option (Grid 12) := box30657_5_gram5_run0Rows.map Grid.ofRows
private theorem box30657_5_gram5_run0_eq : (box30657_5_gram4_left.bind (run row30657Orientation.signs 13 0xb073607370b2b073b0727082b37680737386538686b782b7b276)) = box30657_5_gram5_run0 := by decide +kernel

private theorem box30657_5_gram5_run : box30657_5_gram4_left.bind (run row30657Orientation.signs 13 0xb073607370b2b073b0727082b37680737386538686b782b7b276) = box30657_5_gram5_run0 :=
  box30657_5_gram5_run0_eq

private def box30657_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_5_gram5_run0 0 0 6 7 (97270448420878) false).map Grid.toRows)
private def box30657_5_gram5_left : Option (Grid 12) := box30657_5_gram5_leftRows.map Grid.ofRows
private theorem box30657_5_gram5_left_eq : splitChild? row30657Orientation.signs box30657_5_gram5_run0 0 0 6 7 (97270448420878) false = box30657_5_gram5_left := by decide +kernel

private def box30657_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_5_gram5_run0 0 0 6 7 (97270448420878) true).map Grid.toRows)
private def box30657_5_gram5_right : Option (Grid 12) := box30657_5_gram5_rightRows.map Grid.ofRows
private theorem box30657_5_gram5_right_eq : splitChild? row30657Orientation.signs box30657_5_gram5_run0 0 0 6 7 (97270448420878) true = box30657_5_gram5_right := by decide +kernel

private def box30657_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_5_gram5_left.bind (run row30657Orientation.signs 20 0x504150b7b5a65486b07370b240b275baa6b742b76497b397b097a68797b67386b576b276b07370b2))).map Grid.toRows)
private def box30657_5_gram6_run0 : Option (Grid 12) := box30657_5_gram6_run0Rows.map Grid.ofRows
private theorem box30657_5_gram6_run0_eq : (box30657_5_gram5_left.bind (run row30657Orientation.signs 20 0x504150b7b5a65486b07370b240b275baa6b742b76497b397b097a68797b67386b576b276b07370b2)) = box30657_5_gram6_run0 := by decide +kernel

private theorem box30657_5_gram6_run : box30657_5_gram5_left.bind (run row30657Orientation.signs 20 0x504150b7b5a65486b07370b240b275baa6b742b76497b397b097a68797b67386b576b276b07370b2) = box30657_5_gram6_run0 :=
  box30657_5_gram6_run0_eq

def box30657_5_gram6 : Tree 12 := .close 20 0x504150b7b5a65486b07370b240b275baa6b742b76497b397b097a68797b67386b576b276b07370b2
private theorem box30657_5_gram6_checked : box30657_5_gram6.checkToFrom row30657Orientation.signs (fun _ => false) box30657_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box30657_5_gram6_run (by decide +kernel)

private def box30657_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_5_gram5_right.bind (run row30657Orientation.signs 25 0xb072b06270626052b0424051504152a65486b073507370b240b275baa6b786b742b76497a687528797b6b576b276b0737062))).map Grid.toRows)
private def box30657_5_gram7_run0 : Option (Grid 12) := box30657_5_gram7_run0Rows.map Grid.ofRows
private theorem box30657_5_gram7_run0_eq : (box30657_5_gram5_right.bind (run row30657Orientation.signs 25 0xb072b06270626052b0424051504152a65486b073507370b240b275baa6b786b742b76497a687528797b6b576b276b0737062)) = box30657_5_gram7_run0 := by decide +kernel

private theorem box30657_5_gram7_run : box30657_5_gram5_right.bind (run row30657Orientation.signs 25 0xb072b06270626052b0424051504152a65486b073507370b240b275baa6b786b742b76497a687528797b6b576b276b0737062) = box30657_5_gram7_run0 :=
  box30657_5_gram7_run0_eq

def box30657_5_gram7 : Tree 12 := .close 25 0xb072b06270626052b0424051504152a65486b073507370b240b275baa6b786b742b76497a687528797b6b576b276b0737062
private theorem box30657_5_gram7_checked : box30657_5_gram7.checkToFrom row30657Orientation.signs (fun _ => false) box30657_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box30657_5_gram7_run (by decide +kernel)

def box30657_5_gram5 : Tree 12 := .split 13 0xb073607370b2b073b0727082b37680737386538686b782b7b276 6 7 (97270448420878) box30657_5_gram6 box30657_5_gram7
private theorem box30657_5_gram5_checked : box30657_5_gram5.checkToFrom row30657Orientation.signs (fun _ => false) box30657_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box30657_5_gram5_run box30657_5_gram5_left_eq box30657_5_gram5_right_eq box30657_5_gram6_checked box30657_5_gram7_checked

private def box30657_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_5_gram4_right.bind (run row30657Orientation.signs 32 0x10955084917490a38093a9b297b290a240a271625481b261a0514051a2419241a421502121303120321032a981b731868176b1a591a56185817571b42194b174a1748163a9b261a27162213063a932a998a692a631a6a386b1a591a56185a1758175a9b27162213063a932a9a6b754b75287a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b795b6b576))).map Grid.toRows)
private def box30657_5_gram8_run0 : Option (Grid 12) := box30657_5_gram8_run0Rows.map Grid.ofRows
private theorem box30657_5_gram8_run0_eq : (box30657_5_gram4_right.bind (run row30657Orientation.signs 32 0x10955084917490a38093a9b297b290a240a271625481b261a0514051a2419241a421502121303120321032a981b731868176b1a591a56185817571b42194b174a1748163a9b261a27162213063a932a998a692a631a6a386b1a591a56185a1758175a9b27162213063a932a9a6b754b75287a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b795b6b576)) = box30657_5_gram8_run0 := by decide +kernel

private def box30657_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_5_gram8_run0.bind (run row30657Orientation.signs 32 0x10955084917490a38093a9b297b290a240a271625481b261a0514051a2419241a421502121303120321032a981b731868176b1a591a56185817571b42194b174a1748163a9b261a27162213063a932a998a692a631a6))).map Grid.toRows)
private def box30657_5_gram8_run32 : Option (Grid 12) := box30657_5_gram8_run32Rows.map Grid.ofRows
private theorem box30657_5_gram8_run32_eq : (box30657_5_gram8_run0.bind (run row30657Orientation.signs 32 0x10955084917490a38093a9b297b290a240a271625481b261a0514051a2419241a421502121303120321032a981b731868176b1a591a56185817571b42194b174a1748163a9b261a27162213063a932a998a692a631a6)) = box30657_5_gram8_run32 := by decide +kernel

private def box30657_5_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_5_gram8_run32.bind (run row30657Orientation.signs 11 0x10955084917490a38093a9b297b290a240a271625481))).map Grid.toRows)
private def box30657_5_gram8_run64 : Option (Grid 12) := box30657_5_gram8_run64Rows.map Grid.ofRows
private theorem box30657_5_gram8_run64_eq : (box30657_5_gram8_run32.bind (run row30657Orientation.signs 11 0x10955084917490a38093a9b297b290a240a271625481)) = box30657_5_gram8_run64 := by decide +kernel

private theorem box30657_5_gram8_run : box30657_5_gram4_right.bind (run row30657Orientation.signs 75 0x10955084917490a38093a9b297b290a240a271625481b261a0514051a2419241a421502121303120321032a981b731868176b1a591a56185817571b42194b174a1748163a9b261a27162213063a932a998a692a631a6a386b1a591a56185a1758175a9b27162213063a932a9a6b754b75287a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b795b6b576) = box30657_5_gram8_run64 :=
  run_from_eq row30657Orientation.signs 32 43 0x10955084917490a38093a9b297b290a240a271625481b261a0514051a2419241a421502121303120321032a981b731868176b1a591a56185817571b42194b174a1748163a9b261a27162213063a932a998a692a631a6a386b1a591a56185a1758175a9b27162213063a932a9a6b754b75287a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b795b6b576 box30657_5_gram8_run0_eq (run_from_eq row30657Orientation.signs 32 11 0x10955084917490a38093a9b297b290a240a271625481b261a0514051a2419241a421502121303120321032a981b731868176b1a591a56185817571b42194b174a1748163a9b261a27162213063a932a998a692a631a6 box30657_5_gram8_run32_eq (box30657_5_gram8_run64_eq))

def box30657_5_gram8 : Tree 12 := .close 75 0x10955084917490a38093a9b297b290a240a271625481b261a0514051a2419241a421502121303120321032a981b731868176b1a591a56185817571b42194b174a1748163a9b261a27162213063a932a998a692a631a6a386b1a591a56185a1758175a9b27162213063a932a9a6b754b75287a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b795b6b576
private theorem box30657_5_gram8_checked : box30657_5_gram8.checkToFrom row30657Orientation.signs (fun _ => false) box30657_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box30657_5_gram8_run (by decide +kernel)

def box30657_5_gram4 : Tree 12 := .split 1 0x7586 6 7 (112927827257517) box30657_5_gram5 box30657_5_gram8
private theorem box30657_5_gram4_checked : box30657_5_gram4.checkToFrom row30657Orientation.signs (fun _ => false) box30657_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_5_gram4_run box30657_5_gram4_left_eq box30657_5_gram4_right_eq box30657_5_gram5_checked box30657_5_gram8_checked

def box30657_5_gram0 : Tree 12 := .split 14 0x817484a7a28771a473b8a4b782b782bab3a973a9a4b842b753967685 6 7 (81613069584240) box30657_5_gram1 box30657_5_gram4
private theorem box30657_5_gram0_checked : box30657_5_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_5_start = true :=
  Tree.checkToFrom_split_eq box30657_5_gram0_run box30657_5_gram0_left_eq box30657_5_gram0_right_eq box30657_5_gram1_checked box30657_5_gram4_checked

def box30657_5 : CoherenceTree 12 := .box box30657_5_gram0

theorem box30657_5_checked : box30657_5.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30657_5_gram0)
    box30657_5_start_eq box30657_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
