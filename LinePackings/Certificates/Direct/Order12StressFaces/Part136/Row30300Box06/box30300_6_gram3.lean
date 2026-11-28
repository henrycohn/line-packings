module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.Bounds

/-! # Gram checks for row 30300 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram2_left.bind (run row30300Orientation.signs 18 0x9154549191545491915454919154549191545491a2549154549191545491a94121949154))).map Grid.toRows)
private def box30300_6_gram3_run0 : Option (Grid 12) := box30300_6_gram3_run0Rows.map Grid.ofRows
private theorem box30300_6_gram3_run0_eq : (box30300_6_gram2_left.bind (run row30300Orientation.signs 18 0x9154549191545491915454919154549191545491a2549154549191545491a94121949154)) = box30300_6_gram3_run0 := by decide +kernel

private theorem box30300_6_gram3_run : box30300_6_gram2_left.bind (run row30300Orientation.signs 18 0x9154549191545491915454919154549191545491a2549154549191545491a94121949154) = box30300_6_gram3_run0 :=
  box30300_6_gram3_run0_eq

private def box30300_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram3_run0 0 0 5 6 (62929221345545) false).map Grid.toRows)
private def box30300_6_gram3_left : Option (Grid 12) := box30300_6_gram3_leftRows.map Grid.ofRows
private theorem box30300_6_gram3_left_eq : splitChild? row30300Orientation.signs box30300_6_gram3_run0 0 0 5 6 (62929221345545) false = box30300_6_gram3_left := by decide +kernel

private def box30300_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram3_run0 0 0 5 6 (62929221345545) true).map Grid.toRows)
private def box30300_6_gram3_right : Option (Grid 12) := box30300_6_gram3_rightRows.map Grid.ofRows
private theorem box30300_6_gram3_right_eq : splitChild? row30300Orientation.signs box30300_6_gram3_run0 0 0 5 6 (62929221345545) true = box30300_6_gram3_right := by decide +kernel

private def box30300_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram3_left.bind (run row30300Orientation.signs 22 0xb3a7ba73ba61b361a3613120b198b3a731a6a386a195816565a4619498648564a954a65496542154a6529651))).map Grid.toRows)
private def box30300_6_gram4_run0 : Option (Grid 12) := box30300_6_gram4_run0Rows.map Grid.ofRows
private theorem box30300_6_gram4_run0_eq : (box30300_6_gram3_left.bind (run row30300Orientation.signs 22 0xb3a7ba73ba61b361a3613120b198b3a731a6a386a195816565a4619498648564a954a65496542154a6529651)) = box30300_6_gram4_run0 := by decide +kernel

private theorem box30300_6_gram4_run : box30300_6_gram3_left.bind (run row30300Orientation.signs 22 0xb3a7ba73ba61b361a3613120b198b3a731a6a386a195816565a4619498648564a954a65496542154a6529651) = box30300_6_gram4_run0 :=
  box30300_6_gram4_run0_eq

def box30300_6_gram4 : Tree 12 := .close 22 0xb3a7ba73ba61b361a3613120b198b3a731a6a386a195816565a4619498648564a954a65496542154a6529651
private theorem box30300_6_gram4_checked : box30300_6_gram4.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram4_run (by decide +kernel)

private def box30300_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram3_right.bind (run row30300Orientation.signs 32 0x53a8a3b7ba958564b563536263526532b361321031b853a8b198a3b7b3a785648164ba61b361a361b19831a6a195819461949864a954a654965491548154549196513120a68585649154615421545491))).map Grid.toRows)
private def box30300_6_gram5_run0 : Option (Grid 12) := box30300_6_gram5_run0Rows.map Grid.ofRows
private theorem box30300_6_gram5_run0_eq : (box30300_6_gram3_right.bind (run row30300Orientation.signs 32 0x53a8a3b7ba958564b563536263526532b361321031b853a8b198a3b7b3a785648164ba61b361a361b19831a6a195819461949864a954a654965491548154549196513120a68585649154615421545491)) = box30300_6_gram5_run0 := by decide +kernel

private def box30300_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram5_run0.bind (run row30300Orientation.signs 8 0x53a8a3b7ba958564b563536263526532))).map Grid.toRows)
private def box30300_6_gram5_run32 : Option (Grid 12) := box30300_6_gram5_run32Rows.map Grid.ofRows
private theorem box30300_6_gram5_run32_eq : (box30300_6_gram5_run0.bind (run row30300Orientation.signs 8 0x53a8a3b7ba958564b563536263526532)) = box30300_6_gram5_run32 := by decide +kernel

private theorem box30300_6_gram5_run : box30300_6_gram3_right.bind (run row30300Orientation.signs 40 0x53a8a3b7ba958564b563536263526532b361321031b853a8b198a3b7b3a785648164ba61b361a361b19831a6a195819461949864a954a654965491548154549196513120a68585649154615421545491) = box30300_6_gram5_run32 :=
  run_from_eq row30300Orientation.signs 32 8 0x53a8a3b7ba958564b563536263526532b361321031b853a8b198a3b7b3a785648164ba61b361a361b19831a6a195819461949864a954a654965491548154549196513120a68585649154615421545491 box30300_6_gram5_run0_eq (box30300_6_gram5_run32_eq)

def box30300_6_gram5 : Tree 12 := .close 40 0x53a8a3b7ba958564b563536263526532b361321031b853a8b198a3b7b3a785648164ba61b361a361b19831a6a195819461949864a954a654965491548154549196513120a68585649154615421545491
private theorem box30300_6_gram5_checked : box30300_6_gram5.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram5_run (by decide +kernel)

def box30300_6_gram3 : Tree 12 := .split 18 0x9154549191545491915454919154549191545491a2549154549191545491a94121949154 5 6 (62929221345545) box30300_6_gram4 box30300_6_gram5
theorem box30300_6_gram3_checked : box30300_6_gram3.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram3_run box30300_6_gram3_left_eq box30300_6_gram3_right_eq box30300_6_gram4_checked box30300_6_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
