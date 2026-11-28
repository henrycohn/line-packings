module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27739_2_start : Option (Grid 12) := box27739_2_startRows.map Grid.ofRows
private theorem box27739_2_start_eq : (some (angleStart row27739Pattern row27739Cuts (204526754952379, 204896190859312))) = box27739_2_start := by decide +kernel

private def box27739_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_2_start.bind (run row27739Orientation.signs 18 0xa871a7513210b5a861a5a184a0847054502121507395a785a8b4a0528571847185415021))).map Grid.toRows)
private def box27739_2_gram0_run0 : Option (Grid 12) := box27739_2_gram0_run0Rows.map Grid.ofRows
private theorem box27739_2_gram0_run0_eq : (box27739_2_start.bind (run row27739Orientation.signs 18 0xa871a7513210b5a861a5a184a0847054502121507395a785a8b4a0528571847185415021)) = box27739_2_gram0_run0 := by decide +kernel

private theorem box27739_2_gram0_run : box27739_2_start.bind (run row27739Orientation.signs 18 0xa871a7513210b5a861a5a184a0847054502121507395a785a8b4a0528571847185415021) = box27739_2_gram0_run0 :=
  box27739_2_gram0_run0_eq

private def box27739_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_2_gram0_run0 0 0 0 7 (102643234189745) false).map Grid.toRows)
private def box27739_2_gram0_left : Option (Grid 12) := box27739_2_gram0_leftRows.map Grid.ofRows
private theorem box27739_2_gram0_left_eq : splitChild? row27739Orientation.signs box27739_2_gram0_run0 0 0 0 7 (102643234189745) false = box27739_2_gram0_left := by decide +kernel

private def box27739_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_2_gram0_run0 0 0 0 7 (102643234189745) true).map Grid.toRows)
private def box27739_2_gram0_right : Option (Grid 12) := box27739_2_gram0_rightRows.map Grid.ofRows
private theorem box27739_2_gram0_right_eq : splitChild? row27739Orientation.signs box27739_2_gram0_run0 0 0 0 7 (102643234189745) true = box27739_2_gram0_right := by decide +kernel

private def box27739_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_2_gram0_left.bind (run row27739Orientation.signs 32 0x321032b8218782a6b29686a5a2659265326565a3b683a2539253a8718271a7518621a350a150b34021305310521032106197a3877653437182715071407170515021439032709170974021307310321086a58695b0a4b084a0845074705465a34071705150213270a3402130a31073106597a3879875b0a480a4a084507470548073437140713270974097307310))).map Grid.toRows)
private def box27739_2_gram1_run0 : Option (Grid 12) := box27739_2_gram1_run0Rows.map Grid.ofRows
private theorem box27739_2_gram1_run0_eq : (box27739_2_gram0_left.bind (run row27739Orientation.signs 32 0x321032b8218782a6b29686a5a2659265326565a3b683a2539253a8718271a7518621a350a150b34021305310521032106197a3877653437182715071407170515021439032709170974021307310321086a58695b0a4b084a0845074705465a34071705150213270a3402130a31073106597a3879875b0a480a4a084507470548073437140713270974097307310)) = box27739_2_gram1_run0 := by decide +kernel

private def box27739_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_2_gram1_run0.bind (run row27739Orientation.signs 32 0x321032b8218782a6b29686a5a2659265326565a3b683a2539253a8718271a7518621a350a150b34021305310521032106197a3877653437182715071407170515021439032709170974021307310))).map Grid.toRows)
private def box27739_2_gram1_run32 : Option (Grid 12) := box27739_2_gram1_run32Rows.map Grid.ofRows
private theorem box27739_2_gram1_run32_eq : (box27739_2_gram1_run0.bind (run row27739Orientation.signs 32 0x321032b8218782a6b29686a5a2659265326565a3b683a2539253a8718271a7518621a350a150b34021305310521032106197a3877653437182715071407170515021439032709170974021307310)) = box27739_2_gram1_run32 := by decide +kernel

private def box27739_2_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_2_gram1_run32.bind (run row27739Orientation.signs 7 0x321032b8218782a6b29686a5a265))).map Grid.toRows)
private def box27739_2_gram1_run64 : Option (Grid 12) := box27739_2_gram1_run64Rows.map Grid.ofRows
private theorem box27739_2_gram1_run64_eq : (box27739_2_gram1_run32.bind (run row27739Orientation.signs 7 0x321032b8218782a6b29686a5a265)) = box27739_2_gram1_run64 := by decide +kernel

private theorem box27739_2_gram1_run : box27739_2_gram0_left.bind (run row27739Orientation.signs 71 0x321032b8218782a6b29686a5a2659265326565a3b683a2539253a8718271a7518621a350a150b34021305310521032106197a3877653437182715071407170515021439032709170974021307310321086a58695b0a4b084a0845074705465a34071705150213270a3402130a31073106597a3879875b0a480a4a084507470548073437140713270974097307310) = box27739_2_gram1_run64 :=
  run_from_eq row27739Orientation.signs 32 39 0x321032b8218782a6b29686a5a2659265326565a3b683a2539253a8718271a7518621a350a150b34021305310521032106197a3877653437182715071407170515021439032709170974021307310321086a58695b0a4b084a0845074705465a34071705150213270a3402130a31073106597a3879875b0a480a4a084507470548073437140713270974097307310 box27739_2_gram1_run0_eq (run_from_eq row27739Orientation.signs 32 7 0x321032b8218782a6b29686a5a2659265326565a3b683a2539253a8718271a7518621a350a150b34021305310521032106197a3877653437182715071407170515021439032709170974021307310 box27739_2_gram1_run32_eq (box27739_2_gram1_run64_eq))

def box27739_2_gram1 : Tree 12 := .close 71 0x321032b8218782a6b29686a5a2659265326565a3b683a2539253a8718271a7518621a350a150b34021305310521032106197a3877653437182715071407170515021439032709170974021307310321086a58695b0a4b084a0845074705465a34071705150213270a3402130a31073106597a3879875b0a480a4a084507470548073437140713270974097307310
private theorem box27739_2_gram1_checked : box27739_2_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box27739_2_gram1_run (by decide +kernel)

private def box27739_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_2_gram0_right.bind (run row27739Orientation.signs 1 0x5071))).map Grid.toRows)
private def box27739_2_gram2_run0 : Option (Grid 12) := box27739_2_gram2_run0Rows.map Grid.ofRows
private theorem box27739_2_gram2_run0_eq : (box27739_2_gram0_right.bind (run row27739Orientation.signs 1 0x5071)) = box27739_2_gram2_run0 := by decide +kernel

private theorem box27739_2_gram2_run : box27739_2_gram0_right.bind (run row27739Orientation.signs 1 0x5071) = box27739_2_gram2_run0 :=
  box27739_2_gram2_run0_eq

private def box27739_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_2_gram2_run0 0 0 0 7 (139133377179221) false).map Grid.toRows)
private def box27739_2_gram2_left : Option (Grid 12) := box27739_2_gram2_leftRows.map Grid.ofRows
private theorem box27739_2_gram2_left_eq : splitChild? row27739Orientation.signs box27739_2_gram2_run0 0 0 0 7 (139133377179221) false = box27739_2_gram2_left := by decide +kernel

private def box27739_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_2_gram2_run0 0 0 0 7 (139133377179221) true).map Grid.toRows)
private def box27739_2_gram2_right : Option (Grid 12) := box27739_2_gram2_rightRows.map Grid.ofRows
private theorem box27739_2_gram2_right_eq : splitChild? row27739Orientation.signs box27739_2_gram2_run0 0 0 0 7 (139133377179221) true = box27739_2_gram2_right := by decide +kernel

private theorem box27739_2_gram3_run : box27739_2_gram2_left.bind (run row27739Orientation.signs 0 0x0) = box27739_2_gram2_left :=
  run_from_zero row27739Orientation.signs 0 box27739_2_gram2_left

private def box27739_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_2_gram2_left 0 0 0 7 (120888305684483) false).map Grid.toRows)
private def box27739_2_gram3_left : Option (Grid 12) := box27739_2_gram3_leftRows.map Grid.ofRows
private theorem box27739_2_gram3_left_eq : splitChild? row27739Orientation.signs box27739_2_gram2_left 0 0 0 7 (120888305684483) false = box27739_2_gram3_left := by decide +kernel

private def box27739_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_2_gram2_left 0 0 0 7 (120888305684483) true).map Grid.toRows)
private def box27739_2_gram3_right : Option (Grid 12) := box27739_2_gram3_rightRows.map Grid.ofRows
private theorem box27739_2_gram3_right_eq : splitChild? row27739Orientation.signs box27739_2_gram2_left 0 0 0 7 (120888305684483) true = box27739_2_gram3_right := by decide +kernel

private def box27739_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_2_gram3_left.bind (run row27739Orientation.signs 23 0x32a5a265a38465a3653284715271534121704350a3408130a38780b4b0a4a0845074217380734371407132707310))).map Grid.toRows)
private def box27739_2_gram4_run0 : Option (Grid 12) := box27739_2_gram4_run0Rows.map Grid.ofRows
private theorem box27739_2_gram4_run0_eq : (box27739_2_gram3_left.bind (run row27739Orientation.signs 23 0x32a5a265a38465a3653284715271534121704350a3408130a38780b4b0a4a0845074217380734371407132707310)) = box27739_2_gram4_run0 := by decide +kernel

private theorem box27739_2_gram4_run : box27739_2_gram3_left.bind (run row27739Orientation.signs 23 0x32a5a265a38465a3653284715271534121704350a3408130a38780b4b0a4a0845074217380734371407132707310) = box27739_2_gram4_run0 :=
  box27739_2_gram4_run0_eq

def box27739_2_gram4 : Tree 12 := .close 23 0x32a5a265a38465a3653284715271534121704350a3408130a38780b4b0a4a0845074217380734371407132707310
private theorem box27739_2_gram4_checked : box27739_2_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box27739_2_gram4_run (by decide +kernel)

private def box27739_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_2_gram3_right.bind (run row27739Orientation.signs 32 0xa3523250a38752a6a296738686a5a25392536532867153414350a940954065ba61a5b695a395a08490538672763240715341403182704350a9409540a387765390536532537143718071507132707310))).map Grid.toRows)
private def box27739_2_gram5_run0 : Option (Grid 12) := box27739_2_gram5_run0Rows.map Grid.ofRows
private theorem box27739_2_gram5_run0_eq : (box27739_2_gram3_right.bind (run row27739Orientation.signs 32 0xa3523250a38752a6a296738686a5a25392536532867153414350a940954065ba61a5b695a395a08490538672763240715341403182704350a9409540a387765390536532537143718071507132707310)) = box27739_2_gram5_run0 := by decide +kernel

private def box27739_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_2_gram5_run0.bind (run row27739Orientation.signs 8 0xa3523250a38752a6a296738686a5a253))).map Grid.toRows)
private def box27739_2_gram5_run32 : Option (Grid 12) := box27739_2_gram5_run32Rows.map Grid.ofRows
private theorem box27739_2_gram5_run32_eq : (box27739_2_gram5_run0.bind (run row27739Orientation.signs 8 0xa3523250a38752a6a296738686a5a253)) = box27739_2_gram5_run32 := by decide +kernel

private theorem box27739_2_gram5_run : box27739_2_gram3_right.bind (run row27739Orientation.signs 40 0xa3523250a38752a6a296738686a5a25392536532867153414350a940954065ba61a5b695a395a08490538672763240715341403182704350a9409540a387765390536532537143718071507132707310) = box27739_2_gram5_run32 :=
  run_from_eq row27739Orientation.signs 32 8 0xa3523250a38752a6a296738686a5a25392536532867153414350a940954065ba61a5b695a395a08490538672763240715341403182704350a9409540a387765390536532537143718071507132707310 box27739_2_gram5_run0_eq (box27739_2_gram5_run32_eq)

def box27739_2_gram5 : Tree 12 := .close 40 0xa3523250a38752a6a296738686a5a25392536532867153414350a940954065ba61a5b695a395a08490538672763240715341403182704350a9409540a387765390536532537143718071507132707310
private theorem box27739_2_gram5_checked : box27739_2_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box27739_2_gram5_run (by decide +kernel)

def box27739_2_gram3 : Tree 12 := .split 0 0x0 0 7 (120888305684483) box27739_2_gram4 box27739_2_gram5
private theorem box27739_2_gram3_checked : box27739_2_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box27739_2_gram3_run box27739_2_gram3_left_eq box27739_2_gram3_right_eq box27739_2_gram4_checked box27739_2_gram5_checked

private def box27739_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_2_gram2_right.bind (run row27739Orientation.signs 9 0x71a6a17661a5617476326532325073105071))).map Grid.toRows)
private def box27739_2_gram6_run0 : Option (Grid 12) := box27739_2_gram6_run0Rows.map Grid.ofRows
private theorem box27739_2_gram6_run0_eq : (box27739_2_gram2_right.bind (run row27739Orientation.signs 9 0x71a6a17661a5617476326532325073105071)) = box27739_2_gram6_run0 := by decide +kernel

private theorem box27739_2_gram6_run : box27739_2_gram2_right.bind (run row27739Orientation.signs 9 0x71a6a17661a5617476326532325073105071) = box27739_2_gram6_run0 :=
  box27739_2_gram6_run0_eq

def box27739_2_gram6 : Tree 12 := .close 9 0x71a6a17661a5617476326532325073105071
private theorem box27739_2_gram6_checked : box27739_2_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box27739_2_gram6_run (by decide +kernel)

def box27739_2_gram2 : Tree 12 := .split 1 0x5071 0 7 (139133377179221) box27739_2_gram3 box27739_2_gram6
private theorem box27739_2_gram2_checked : box27739_2_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_2_gram2_run box27739_2_gram2_left_eq box27739_2_gram2_right_eq box27739_2_gram3_checked box27739_2_gram6_checked

def box27739_2_gram0 : Tree 12 := .split 18 0xa871a7513210b5a861a5a184a0847054502121507395a785a8b4a0528571847185415021 0 7 (102643234189745) box27739_2_gram1 box27739_2_gram2
private theorem box27739_2_gram0_checked : box27739_2_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_2_start = true :=
  Tree.checkToFrom_split_eq box27739_2_gram0_run box27739_2_gram0_left_eq box27739_2_gram0_right_eq box27739_2_gram1_checked box27739_2_gram2_checked

def box27739_2 : CoherenceTree 12 := .box box27739_2_gram0

theorem box27739_2_checked : box27739_2.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27739_2_gram0)
    box27739_2_start_eq box27739_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
