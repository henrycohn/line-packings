module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box01.Bounds

/-! # Gram checks for row 23817 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram0_left.bind (run row23817Orientation.signs 4 0x7032321021303210))).map Grid.toRows)
private def box23817_1_gram1_run0 : Option (Grid 12) := box23817_1_gram1_run0Rows.map Grid.ofRows
private theorem box23817_1_gram1_run0_eq : (box23817_1_gram0_left.bind (run row23817Orientation.signs 4 0x7032321021303210)) = box23817_1_gram1_run0 := by decide +kernel

private theorem box23817_1_gram1_run : box23817_1_gram0_left.bind (run row23817Orientation.signs 4 0x7032321021303210) = box23817_1_gram1_run0 :=
  box23817_1_gram1_run0_eq

private def box23817_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram1_run0 0 0 0 7 (90687402104882) false).map Grid.toRows)
private def box23817_1_gram1_left : Option (Grid 12) := box23817_1_gram1_leftRows.map Grid.ofRows
private theorem box23817_1_gram1_left_eq : splitChild? row23817Orientation.signs box23817_1_gram1_run0 0 0 0 7 (90687402104882) false = box23817_1_gram1_left := by decide +kernel

private def box23817_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram1_run0 0 0 0 7 (90687402104882) true).map Grid.toRows)
private def box23817_1_gram1_right : Option (Grid 12) := box23817_1_gram1_rightRows.map Grid.ofRows
private theorem box23817_1_gram1_right_eq : splitChild? row23817Orientation.signs box23817_1_gram1_run0 0 0 0 7 (90687402104882) true = box23817_1_gram1_right := by decide +kernel

private def box23817_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_1_gram2_run0 : Option (Grid 12) := box23817_1_gram2_run0Rows.map Grid.ofRows
private theorem box23817_1_gram2_run0_eq : (box23817_1_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_1_gram2_run0 := by decide +kernel

private theorem box23817_1_gram2_run : box23817_1_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_1_gram2_run0 :=
  box23817_1_gram2_run0_eq

def box23817_1_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_1_gram2_checked : box23817_1_gram2.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box23817_1_gram2_run (by decide +kernel)

private def box23817_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram1_right.bind (run row23817Orientation.signs 1 0x2130))).map Grid.toRows)
private def box23817_1_gram3_run0 : Option (Grid 12) := box23817_1_gram3_run0Rows.map Grid.ofRows
private theorem box23817_1_gram3_run0_eq : (box23817_1_gram1_right.bind (run row23817Orientation.signs 1 0x2130)) = box23817_1_gram3_run0 := by decide +kernel

private theorem box23817_1_gram3_run : box23817_1_gram1_right.bind (run row23817Orientation.signs 1 0x2130) = box23817_1_gram3_run0 :=
  box23817_1_gram3_run0_eq

private def box23817_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram3_run0 0 0 1 2 (78280744192661) false).map Grid.toRows)
private def box23817_1_gram3_left : Option (Grid 12) := box23817_1_gram3_leftRows.map Grid.ofRows
private theorem box23817_1_gram3_left_eq : splitChild? row23817Orientation.signs box23817_1_gram3_run0 0 0 1 2 (78280744192661) false = box23817_1_gram3_left := by decide +kernel

private def box23817_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram3_run0 0 0 1 2 (78280744192661) true).map Grid.toRows)
private def box23817_1_gram3_right : Option (Grid 12) := box23817_1_gram3_rightRows.map Grid.ofRows
private theorem box23817_1_gram3_right_eq : splitChild? row23817Orientation.signs box23817_1_gram3_run0 0 0 1 2 (78280744192661) true = box23817_1_gram3_right := by decide +kernel

private def box23817_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram3_left.bind (run row23817Orientation.signs 32 0x4370734074a994a797a49453547143215490976042607430762074a994a797a49453432164905490976042607160216094a797a4945376214321649054909760426094a7975394537153615260527532502197607160743073203210762153214321426021607620712071536052532150217320612042103210))).map Grid.toRows)
private def box23817_1_gram4_run0 : Option (Grid 12) := box23817_1_gram4_run0Rows.map Grid.ofRows
private theorem box23817_1_gram4_run0_eq : (box23817_1_gram3_left.bind (run row23817Orientation.signs 32 0x4370734074a994a797a49453547143215490976042607430762074a994a797a49453432164905490976042607160216094a797a4945376214321649054909760426094a7975394537153615260527532502197607160743073203210762153214321426021607620712071536052532150217320612042103210)) = box23817_1_gram4_run0 := by decide +kernel

private def box23817_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram4_run0.bind (run row23817Orientation.signs 29 0x4370734074a994a797a49453547143215490976042607430762074a994a797a49453432164905490976042607160216094a797a4945376214321))).map Grid.toRows)
private def box23817_1_gram4_run32 : Option (Grid 12) := box23817_1_gram4_run32Rows.map Grid.ofRows
private theorem box23817_1_gram4_run32_eq : (box23817_1_gram4_run0.bind (run row23817Orientation.signs 29 0x4370734074a994a797a49453547143215490976042607430762074a994a797a49453432164905490976042607160216094a797a4945376214321)) = box23817_1_gram4_run32 := by decide +kernel

private theorem box23817_1_gram4_run : box23817_1_gram3_left.bind (run row23817Orientation.signs 61 0x4370734074a994a797a49453547143215490976042607430762074a994a797a49453432164905490976042607160216094a797a4945376214321649054909760426094a7975394537153615260527532502197607160743073203210762153214321426021607620712071536052532150217320612042103210) = box23817_1_gram4_run32 :=
  run_from_eq row23817Orientation.signs 32 29 0x4370734074a994a797a49453547143215490976042607430762074a994a797a49453432164905490976042607160216094a797a4945376214321649054909760426094a7975394537153615260527532502197607160743073203210762153214321426021607620712071536052532150217320612042103210 box23817_1_gram4_run0_eq (box23817_1_gram4_run32_eq)

def box23817_1_gram4 : Tree 12 := .close 61 0x4370734074a994a797a49453547143215490976042607430762074a994a797a49453432164905490976042607160216094a797a4945376214321649054909760426094a7975394537153615260527532502197607160743073203210762153214321426021607620712071536052532150217320612042103210
private theorem box23817_1_gram4_checked : box23817_1_gram4.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box23817_1_gram4_run (by decide +kernel)

private def box23817_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram3_right.bind (run row23817Orientation.signs 14 0x73217130732073103210713270317130213073203210713221303210))).map Grid.toRows)
private def box23817_1_gram5_run0 : Option (Grid 12) := box23817_1_gram5_run0Rows.map Grid.ofRows
private theorem box23817_1_gram5_run0_eq : (box23817_1_gram3_right.bind (run row23817Orientation.signs 14 0x73217130732073103210713270317130213073203210713221303210)) = box23817_1_gram5_run0 := by decide +kernel

private theorem box23817_1_gram5_run : box23817_1_gram3_right.bind (run row23817Orientation.signs 14 0x73217130732073103210713270317130213073203210713221303210) = box23817_1_gram5_run0 :=
  box23817_1_gram5_run0_eq

def box23817_1_gram5 : Tree 12 := .close 14 0x73217130732073103210713270317130213073203210713221303210
private theorem box23817_1_gram5_checked : box23817_1_gram5.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box23817_1_gram5_run (by decide +kernel)

def box23817_1_gram3 : Tree 12 := .split 1 0x2130 1 2 (78280744192661) box23817_1_gram4 box23817_1_gram5
private theorem box23817_1_gram3_checked : box23817_1_gram3.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box23817_1_gram3_run box23817_1_gram3_left_eq box23817_1_gram3_right_eq box23817_1_gram4_checked box23817_1_gram5_checked

def box23817_1_gram1 : Tree 12 := .split 4 0x7032321021303210 0 7 (90687402104882) box23817_1_gram2 box23817_1_gram3
theorem box23817_1_gram1_checked : box23817_1_gram1.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box23817_1_gram1_run box23817_1_gram1_left_eq box23817_1_gram1_right_eq box23817_1_gram2_checked box23817_1_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
