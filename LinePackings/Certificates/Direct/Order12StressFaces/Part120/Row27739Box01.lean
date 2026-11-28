module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27739_1_start : Option (Grid 12) := box27739_1_startRows.map Grid.ofRows
private theorem box27739_1_start_eq : (some (angleStart row27739Pattern row27739Cuts (204157319045446, 204526754952379))) = box27739_1_start := by decide +kernel

private def box27739_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_1_start.bind (run row27739Orientation.signs 18 0x80a4a0847054a781a871a751a05150212150b5a8a1877395a785a8b48571847143718541))).map Grid.toRows)
private def box27739_1_gram0_run0 : Option (Grid 12) := box27739_1_gram0_run0Rows.map Grid.ofRows
private theorem box27739_1_gram0_run0_eq : (box27739_1_start.bind (run row27739Orientation.signs 18 0x80a4a0847054a781a871a751a05150212150b5a8a1877395a785a8b48571847143718541)) = box27739_1_gram0_run0 := by decide +kernel

private theorem box27739_1_gram0_run : box27739_1_start.bind (run row27739Orientation.signs 18 0x80a4a0847054a781a871a751a05150212150b5a8a1877395a785a8b48571847143718541) = box27739_1_gram0_run0 :=
  box27739_1_gram0_run0_eq

private def box27739_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_1_gram0_run0 0 0 0 7 (103395418684976) false).map Grid.toRows)
private def box27739_1_gram0_left : Option (Grid 12) := box27739_1_gram0_leftRows.map Grid.ofRows
private theorem box27739_1_gram0_left_eq : splitChild? row27739Orientation.signs box27739_1_gram0_run0 0 0 0 7 (103395418684976) false = box27739_1_gram0_left := by decide +kernel

private def box27739_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_1_gram0_run0 0 0 0 7 (103395418684976) true).map Grid.toRows)
private def box27739_1_gram0_right : Option (Grid 12) := box27739_1_gram0_rightRows.map Grid.ofRows
private theorem box27739_1_gram0_right_eq : splitChild? row27739Orientation.signs box27739_1_gram0_run0 0 0 0 7 (103395418684976) true = box27739_1_gram0_right := by decide +kernel

private def box27739_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_1_gram0_left.bind (run row27739Orientation.signs 29 0x1083816261528271807121702130321086a561a5869565a370833270a340a310731065baa387a187b69580a4a08470838073a871437140717310))).map Grid.toRows)
private def box27739_1_gram1_run0 : Option (Grid 12) := box27739_1_gram1_run0Rows.map Grid.ofRows
private theorem box27739_1_gram1_run0_eq : (box27739_1_gram0_left.bind (run row27739Orientation.signs 29 0x1083816261528271807121702130321086a561a5869565a370833270a340a310731065baa387a187b69580a4a08470838073a871437140717310)) = box27739_1_gram1_run0 := by decide +kernel

private theorem box27739_1_gram1_run : box27739_1_gram0_left.bind (run row27739Orientation.signs 29 0x1083816261528271807121702130321086a561a5869565a370833270a340a310731065baa387a187b69580a4a08470838073a871437140717310) = box27739_1_gram1_run0 :=
  box27739_1_gram1_run0_eq

def box27739_1_gram1 : Tree 12 := .close 29 0x1083816261528271807121702130321086a561a5869565a370833270a340a310731065baa387a187b69580a4a08470838073a871437140717310
private theorem box27739_1_gram1_checked : box27739_1_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box27739_1_gram1_run (by decide +kernel)

private def box27739_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_1_gram0_right.bind (run row27739Orientation.signs 24 0xa18761a5a871a751a187a751a187a871a751a1876053a871a75165baa187b695a871a751a187a871a751a187a8715071))).map Grid.toRows)
private def box27739_1_gram2_run0 : Option (Grid 12) := box27739_1_gram2_run0Rows.map Grid.ofRows
private theorem box27739_1_gram2_run0_eq : (box27739_1_gram0_right.bind (run row27739Orientation.signs 24 0xa18761a5a871a751a187a751a187a871a751a1876053a871a75165baa187b695a871a751a187a871a751a187a8715071)) = box27739_1_gram2_run0 := by decide +kernel

private theorem box27739_1_gram2_run : box27739_1_gram0_right.bind (run row27739Orientation.signs 24 0xa18761a5a871a751a187a751a187a871a751a1876053a871a75165baa187b695a871a751a187a871a751a187a8715071) = box27739_1_gram2_run0 :=
  box27739_1_gram2_run0_eq

private def box27739_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_1_gram2_run0 0 0 0 7 (140162666071222) false).map Grid.toRows)
private def box27739_1_gram2_left : Option (Grid 12) := box27739_1_gram2_leftRows.map Grid.ofRows
private theorem box27739_1_gram2_left_eq : splitChild? row27739Orientation.signs box27739_1_gram2_run0 0 0 0 7 (140162666071222) false = box27739_1_gram2_left := by decide +kernel

private def box27739_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_1_gram2_run0 0 0 0 7 (140162666071222) true).map Grid.toRows)
private def box27739_1_gram2_right : Option (Grid 12) := box27739_1_gram2_rightRows.map Grid.ofRows
private theorem box27739_1_gram2_right_eq : splitChild? row27739Orientation.signs box27739_1_gram2_run0 0 0 0 7 (140162666071222) true = box27739_1_gram2_right := by decide +kernel

private theorem box27739_1_gram3_run : box27739_1_gram2_left.bind (run row27739Orientation.signs 0 0x0) = box27739_1_gram2_left :=
  run_from_zero row27739Orientation.signs 0 box27739_1_gram2_left

private def box27739_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_1_gram2_left 0 0 0 7 (121779042378099) false).map Grid.toRows)
private def box27739_1_gram3_left : Option (Grid 12) := box27739_1_gram3_leftRows.map Grid.ofRows
private theorem box27739_1_gram3_left_eq : splitChild? row27739Orientation.signs box27739_1_gram2_left 0 0 0 7 (121779042378099) false = box27739_1_gram3_left := by decide +kernel

private def box27739_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_1_gram2_left 0 0 0 7 (121779042378099) true).map Grid.toRows)
private def box27739_1_gram3_right : Option (Grid 12) := box27739_1_gram3_rightRows.map Grid.ofRows
private theorem box27739_1_gram3_right_eq : splitChild? row27739Orientation.signs box27739_1_gram2_left 0 0 0 7 (121779042378099) true = box27739_1_gram3_right := by decide +kernel

private def box27739_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_1_gram3_left.bind (run row27739Orientation.signs 29 0x65a365828632653285718271527153418621827021704350a34081302130862086baa38780b4b0a4a084827361738073b6434371407132707310))).map Grid.toRows)
private def box27739_1_gram4_run0 : Option (Grid 12) := box27739_1_gram4_run0Rows.map Grid.ofRows
private theorem box27739_1_gram4_run0_eq : (box27739_1_gram3_left.bind (run row27739Orientation.signs 29 0x65a365828632653285718271527153418621827021704350a34081302130862086baa38780b4b0a4a084827361738073b6434371407132707310)) = box27739_1_gram4_run0 := by decide +kernel

private theorem box27739_1_gram4_run : box27739_1_gram3_left.bind (run row27739Orientation.signs 29 0x65a365828632653285718271527153418621827021704350a34081302130862086baa38780b4b0a4a084827361738073b6434371407132707310) = box27739_1_gram4_run0 :=
  box27739_1_gram4_run0_eq

def box27739_1_gram4 : Tree 12 := .close 29 0x65a365828632653285718271527153418621827021704350a34081302130862086baa38780b4b0a4a084827361738073b6434371407132707310
private theorem box27739_1_gram4_checked : box27739_1_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box27739_1_gram4_run (by decide +kernel)

private def box27739_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_1_gram3_right.bind (run row27739Orientation.signs 22 0x71a6a786a876a17661a586a486716471a7516587a17686a561a5617486727632653253718270327076207310))).map Grid.toRows)
private def box27739_1_gram5_run0 : Option (Grid 12) := box27739_1_gram5_run0Rows.map Grid.ofRows
private theorem box27739_1_gram5_run0_eq : (box27739_1_gram3_right.bind (run row27739Orientation.signs 22 0x71a6a786a876a17661a586a486716471a7516587a17686a561a5617486727632653253718270327076207310)) = box27739_1_gram5_run0 := by decide +kernel

private theorem box27739_1_gram5_run : box27739_1_gram3_right.bind (run row27739Orientation.signs 22 0x71a6a786a876a17661a586a486716471a7516587a17686a561a5617486727632653253718270327076207310) = box27739_1_gram5_run0 :=
  box27739_1_gram5_run0_eq

def box27739_1_gram5 : Tree 12 := .close 22 0x71a6a786a876a17661a586a486716471a7516587a17686a561a5617486727632653253718270327076207310
private theorem box27739_1_gram5_checked : box27739_1_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box27739_1_gram5_run (by decide +kernel)

def box27739_1_gram3 : Tree 12 := .split 0 0x0 0 7 (121779042378099) box27739_1_gram4 box27739_1_gram5
private theorem box27739_1_gram3_checked : box27739_1_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box27739_1_gram3_run box27739_1_gram3_left_eq box27739_1_gram3_right_eq box27739_1_gram4_checked box27739_1_gram5_checked

private def box27739_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_1_gram2_right.bind (run row27739Orientation.signs 12 0xa17661a56174763265325341435032507310705450714071))).map Grid.toRows)
private def box27739_1_gram6_run0 : Option (Grid 12) := box27739_1_gram6_run0Rows.map Grid.ofRows
private theorem box27739_1_gram6_run0_eq : (box27739_1_gram2_right.bind (run row27739Orientation.signs 12 0xa17661a56174763265325341435032507310705450714071)) = box27739_1_gram6_run0 := by decide +kernel

private theorem box27739_1_gram6_run : box27739_1_gram2_right.bind (run row27739Orientation.signs 12 0xa17661a56174763265325341435032507310705450714071) = box27739_1_gram6_run0 :=
  box27739_1_gram6_run0_eq

def box27739_1_gram6 : Tree 12 := .close 12 0xa17661a56174763265325341435032507310705450714071
private theorem box27739_1_gram6_checked : box27739_1_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box27739_1_gram6_run (by decide +kernel)

def box27739_1_gram2 : Tree 12 := .split 24 0xa18761a5a871a751a187a751a187a871a751a1876053a871a75165baa187b695a871a751a187a871a751a187a8715071 0 7 (140162666071222) box27739_1_gram3 box27739_1_gram6
private theorem box27739_1_gram2_checked : box27739_1_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_1_gram2_run box27739_1_gram2_left_eq box27739_1_gram2_right_eq box27739_1_gram3_checked box27739_1_gram6_checked

def box27739_1_gram0 : Tree 12 := .split 18 0x80a4a0847054a781a871a751a05150212150b5a8a1877395a785a8b48571847143718541 0 7 (103395418684976) box27739_1_gram1 box27739_1_gram2
private theorem box27739_1_gram0_checked : box27739_1_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_1_start = true :=
  Tree.checkToFrom_split_eq box27739_1_gram0_run box27739_1_gram0_left_eq box27739_1_gram0_right_eq box27739_1_gram1_checked box27739_1_gram2_checked

def box27739_1 : CoherenceTree 12 := .box box27739_1_gram0

theorem box27739_1_checked : box27739_1.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27739_1_gram0)
    box27739_1_start_eq box27739_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
