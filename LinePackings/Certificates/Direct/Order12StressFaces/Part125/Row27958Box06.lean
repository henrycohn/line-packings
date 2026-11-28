module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27958 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27958_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27958Pattern row27958Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27958_6_start : Option (Grid 12) := box27958_6_startRows.map Grid.ofRows
private theorem box27958_6_start_eq : (some (angleStart row27958Pattern row27958Cuts (208221114021707, 208590549928640))) = box27958_6_start := by decide +kernel

private def box27958_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_6_start.bind (run row27958Orientation.signs 9 0x321021505021215095838571847173518541))).map Grid.toRows)
private def box27958_6_gram0_run0 : Option (Grid 12) := box27958_6_gram0_run0Rows.map Grid.ofRows
private theorem box27958_6_gram0_run0_eq : (box27958_6_start.bind (run row27958Orientation.signs 9 0x321021505021215095838571847173518541)) = box27958_6_gram0_run0 := by decide +kernel

private theorem box27958_6_gram0_run : box27958_6_start.bind (run row27958Orientation.signs 9 0x321021505021215095838571847173518541) = box27958_6_gram0_run0 :=
  box27958_6_gram0_run0_eq

private def box27958_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_6_gram0_run0 0 0 3 7 (104807862411870) false).map Grid.toRows)
private def box27958_6_gram0_left : Option (Grid 12) := box27958_6_gram0_leftRows.map Grid.ofRows
private theorem box27958_6_gram0_left_eq : splitChild? row27958Orientation.signs box27958_6_gram0_run0 0 0 3 7 (104807862411870) false = box27958_6_gram0_left := by decide +kernel

private def box27958_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_6_gram0_run0 0 0 3 7 (104807862411870) true).map Grid.toRows)
private def box27958_6_gram0_right : Option (Grid 12) := box27958_6_gram0_rightRows.map Grid.ofRows
private theorem box27958_6_gram0_right_eq : splitChild? row27958Orientation.signs box27958_6_gram0_run0 0 0 3 7 (104807862411870) true = box27958_6_gram0_right := by decide +kernel

private theorem box27958_6_gram1_run : box27958_6_gram0_left.bind (run row27958Orientation.signs 0 0x0) = box27958_6_gram0_left :=
  run_from_zero row27958Orientation.signs 0 box27958_6_gram0_left

private def box27958_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_6_gram0_left 0 0 3 7 (67730239958819) false).map Grid.toRows)
private def box27958_6_gram1_left : Option (Grid 12) := box27958_6_gram1_leftRows.map Grid.ofRows
private theorem box27958_6_gram1_left_eq : splitChild? row27958Orientation.signs box27958_6_gram0_left 0 0 3 7 (67730239958819) false = box27958_6_gram1_left := by decide +kernel

private def box27958_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_6_gram0_left 0 0 3 7 (67730239958819) true).map Grid.toRows)
private def box27958_6_gram1_right : Option (Grid 12) := box27958_6_gram1_rightRows.map Grid.ofRows
private theorem box27958_6_gram1_right_eq : splitChild? row27958Orientation.signs box27958_6_gram0_left 0 0 3 7 (67730239958819) true = box27958_6_gram1_right := by decide +kernel

private def box27958_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_6_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371))).map Grid.toRows)
private def box27958_6_gram2_run0 : Option (Grid 12) := box27958_6_gram2_run0Rows.map Grid.ofRows
private theorem box27958_6_gram2_run0_eq : (box27958_6_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371)) = box27958_6_gram2_run0 := by decide +kernel

private theorem box27958_6_gram2_run : box27958_6_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371) = box27958_6_gram2_run0 :=
  box27958_6_gram2_run0_eq

def box27958_6_gram2 : Tree 12 := .close 3 0xb783b7535371
private theorem box27958_6_gram2_checked : box27958_6_gram2.checkToFrom row27958Orientation.signs (fun _ => false) box27958_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27958_6_gram2_run (by decide +kernel)

private def box27958_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_6_gram1_right.bind (run row27958Orientation.signs 32 0xa154a5b3ba53a1b2ba62b352a352b152a2818271527121303210a2b6b2a632a5a395a184a8938193ba53b253a253ba62a35252712130321095b8a2b6b2a632a5a3959175ba53b253a253ba62a3528571847152712130321095b8b398b2a632a58193b973ba53a253a3528571527121303210b39832a5a39591758193b973a253a35252712130321095b8b39832a5a3959175a253a35285712130321095b832a5a3958193b9738571219092a5b17591758193b753a253925395715341321095b8a39591759573917390739143b781857143719271213095b894b84375b17597839283b97382738173b753537132717031))).map Grid.toRows)
private def box27958_6_gram3_run0 : Option (Grid 12) := box27958_6_gram3_run0Rows.map Grid.ofRows
private theorem box27958_6_gram3_run0_eq : (box27958_6_gram1_right.bind (run row27958Orientation.signs 32 0xa154a5b3ba53a1b2ba62b352a352b152a2818271527121303210a2b6b2a632a5a395a184a8938193ba53b253a253ba62a35252712130321095b8a2b6b2a632a5a3959175ba53b253a253ba62a3528571847152712130321095b8b398b2a632a58193b973ba53a253a3528571527121303210b39832a5a39591758193b973a253a35252712130321095b8b39832a5a3959175a253a35285712130321095b832a5a3958193b9738571219092a5b17591758193b753a253925395715341321095b8a39591759573917390739143b781857143719271213095b894b84375b17597839283b97382738173b753537132717031)) = box27958_6_gram3_run0 := by decide +kernel

private def box27958_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_6_gram3_run0.bind (run row27958Orientation.signs 32 0xa154a5b3ba53a1b2ba62b352a352b152a2818271527121303210a2b6b2a632a5a395a184a8938193ba53b253a253ba62a35252712130321095b8a2b6b2a632a5a3959175ba53b253a253ba62a3528571847152712130321095b8b398b2a632a58193b973ba53a253a3528571527121303210b39832a5a39591758193b973a253a35252712130321095b8b39832a5a3959175a253a35285712130321095b832a5a3958193b9738571219092a5b1759175))).map Grid.toRows)
private def box27958_6_gram3_run32 : Option (Grid 12) := box27958_6_gram3_run32Rows.map Grid.ofRows
private theorem box27958_6_gram3_run32_eq : (box27958_6_gram3_run0.bind (run row27958Orientation.signs 32 0xa154a5b3ba53a1b2ba62b352a352b152a2818271527121303210a2b6b2a632a5a395a184a8938193ba53b253a253ba62a35252712130321095b8a2b6b2a632a5a3959175ba53b253a253ba62a3528571847152712130321095b8b398b2a632a58193b973ba53a253a3528571527121303210b39832a5a39591758193b973a253a35252712130321095b8b39832a5a3959175a253a35285712130321095b832a5a3958193b9738571219092a5b1759175)) = box27958_6_gram3_run32 := by decide +kernel

private def box27958_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_6_gram3_run32.bind (run row27958Orientation.signs 32 0xa154a5b3ba53a1b2ba62b352a352b152a2818271527121303210a2b6b2a632a5a395a184a8938193ba53b253a253ba62a35252712130321095b8a2b6b2a632a5a3959175ba53b253a253ba62a3528571847152712130321095b8b398b2a632a58193b973ba53a253a352857152712130))).map Grid.toRows)
private def box27958_6_gram3_run64 : Option (Grid 12) := box27958_6_gram3_run64Rows.map Grid.ofRows
private theorem box27958_6_gram3_run64_eq : (box27958_6_gram3_run32.bind (run row27958Orientation.signs 32 0xa154a5b3ba53a1b2ba62b352a352b152a2818271527121303210a2b6b2a632a5a395a184a8938193ba53b253a253ba62a35252712130321095b8a2b6b2a632a5a3959175ba53b253a253ba62a3528571847152712130321095b8b398b2a632a58193b973ba53a253a352857152712130)) = box27958_6_gram3_run64 := by decide +kernel

private def box27958_6_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_6_gram3_run64.bind (run row27958Orientation.signs 24 0xa154a5b3ba53a1b2ba62b352a352b152a2818271527121303210a2b6b2a632a5a395a184a8938193ba53b253a253ba62))).map Grid.toRows)
private def box27958_6_gram3_run96 : Option (Grid 12) := box27958_6_gram3_run96Rows.map Grid.ofRows
private theorem box27958_6_gram3_run96_eq : (box27958_6_gram3_run64.bind (run row27958Orientation.signs 24 0xa154a5b3ba53a1b2ba62b352a352b152a2818271527121303210a2b6b2a632a5a395a184a8938193ba53b253a253ba62)) = box27958_6_gram3_run96 := by decide +kernel

private theorem box27958_6_gram3_run : box27958_6_gram1_right.bind (run row27958Orientation.signs 120 0xa154a5b3ba53a1b2ba62b352a352b152a2818271527121303210a2b6b2a632a5a395a184a8938193ba53b253a253ba62a35252712130321095b8a2b6b2a632a5a3959175ba53b253a253ba62a3528571847152712130321095b8b398b2a632a58193b973ba53a253a3528571527121303210b39832a5a39591758193b973a253a35252712130321095b8b39832a5a3959175a253a35285712130321095b832a5a3958193b9738571219092a5b17591758193b753a253925395715341321095b8a39591759573917390739143b781857143719271213095b894b84375b17597839283b97382738173b753537132717031) = box27958_6_gram3_run96 :=
  run_from_eq row27958Orientation.signs 32 88 0xa154a5b3ba53a1b2ba62b352a352b152a2818271527121303210a2b6b2a632a5a395a184a8938193ba53b253a253ba62a35252712130321095b8a2b6b2a632a5a3959175ba53b253a253ba62a3528571847152712130321095b8b398b2a632a58193b973ba53a253a3528571527121303210b39832a5a39591758193b973a253a35252712130321095b8b39832a5a3959175a253a35285712130321095b832a5a3958193b9738571219092a5b17591758193b753a253925395715341321095b8a39591759573917390739143b781857143719271213095b894b84375b17597839283b97382738173b753537132717031 box27958_6_gram3_run0_eq (run_from_eq row27958Orientation.signs 32 56 0xa154a5b3ba53a1b2ba62b352a352b152a2818271527121303210a2b6b2a632a5a395a184a8938193ba53b253a253ba62a35252712130321095b8a2b6b2a632a5a3959175ba53b253a253ba62a3528571847152712130321095b8b398b2a632a58193b973ba53a253a3528571527121303210b39832a5a39591758193b973a253a35252712130321095b8b39832a5a3959175a253a35285712130321095b832a5a3958193b9738571219092a5b1759175 box27958_6_gram3_run32_eq (run_from_eq row27958Orientation.signs 32 24 0xa154a5b3ba53a1b2ba62b352a352b152a2818271527121303210a2b6b2a632a5a395a184a8938193ba53b253a253ba62a35252712130321095b8a2b6b2a632a5a3959175ba53b253a253ba62a3528571847152712130321095b8b398b2a632a58193b973ba53a253a352857152712130 box27958_6_gram3_run64_eq (box27958_6_gram3_run96_eq)))

def box27958_6_gram3 : Tree 12 := .close 120 0xa154a5b3ba53a1b2ba62b352a352b152a2818271527121303210a2b6b2a632a5a395a184a8938193ba53b253a253ba62a35252712130321095b8a2b6b2a632a5a3959175ba53b253a253ba62a3528571847152712130321095b8b398b2a632a58193b973ba53a253a3528571527121303210b39832a5a39591758193b973a253a35252712130321095b8b39832a5a3959175a253a35285712130321095b832a5a3958193b9738571219092a5b17591758193b753a253925395715341321095b8a39591759573917390739143b781857143719271213095b894b84375b17597839283b97382738173b753537132717031
private theorem box27958_6_gram3_checked : box27958_6_gram3.checkToFrom row27958Orientation.signs (fun _ => false) box27958_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27958_6_gram3_run (by decide +kernel)

def box27958_6_gram1 : Tree 12 := .split 0 0x0 3 7 (67730239958819) box27958_6_gram2 box27958_6_gram3
private theorem box27958_6_gram1_checked : box27958_6_gram1.checkToFrom row27958Orientation.signs (fun _ => false) box27958_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27958_6_gram1_run box27958_6_gram1_left_eq box27958_6_gram1_right_eq box27958_6_gram2_checked box27958_6_gram3_checked

private def box27958_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_6_gram0_right.bind (run row27958Orientation.signs 32 0x745252a942a995b894b8a2b692a5a2959283b97395738273ba53b753b453b253a352853282715271427173215321435021303210a295a2659783928395738271527173215021954021303210948321734253504343713271))).map Grid.toRows)
private def box27958_6_gram4_run0 : Option (Grid 12) := box27958_6_gram4_run0Rows.map Grid.ofRows
private theorem box27958_6_gram4_run0_eq : (box27958_6_gram0_right.bind (run row27958Orientation.signs 32 0x745252a942a995b894b8a2b692a5a2959283b97395738273ba53b753b453b253a352853282715271427173215321435021303210a295a2659783928395738271527173215021954021303210948321734253504343713271)) = box27958_6_gram4_run0 := by decide +kernel

private def box27958_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_6_gram4_run0.bind (run row27958Orientation.signs 12 0x745252a942a995b894b8a2b692a5a2959283b97395738273))).map Grid.toRows)
private def box27958_6_gram4_run32 : Option (Grid 12) := box27958_6_gram4_run32Rows.map Grid.ofRows
private theorem box27958_6_gram4_run32_eq : (box27958_6_gram4_run0.bind (run row27958Orientation.signs 12 0x745252a942a995b894b8a2b692a5a2959283b97395738273)) = box27958_6_gram4_run32 := by decide +kernel

private theorem box27958_6_gram4_run : box27958_6_gram0_right.bind (run row27958Orientation.signs 44 0x745252a942a995b894b8a2b692a5a2959283b97395738273ba53b753b453b253a352853282715271427173215321435021303210a295a2659783928395738271527173215021954021303210948321734253504343713271) = box27958_6_gram4_run32 :=
  run_from_eq row27958Orientation.signs 32 12 0x745252a942a995b894b8a2b692a5a2959283b97395738273ba53b753b453b253a352853282715271427173215321435021303210a295a2659783928395738271527173215021954021303210948321734253504343713271 box27958_6_gram4_run0_eq (box27958_6_gram4_run32_eq)

def box27958_6_gram4 : Tree 12 := .close 44 0x745252a942a995b894b8a2b692a5a2959283b97395738273ba53b753b453b253a352853282715271427173215321435021303210a295a2659783928395738271527173215021954021303210948321734253504343713271
private theorem box27958_6_gram4_checked : box27958_6_gram4.checkToFrom row27958Orientation.signs (fun _ => false) box27958_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box27958_6_gram4_run (by decide +kernel)

def box27958_6_gram0 : Tree 12 := .split 9 0x321021505021215095838571847173518541 3 7 (104807862411870) box27958_6_gram1 box27958_6_gram4
private theorem box27958_6_gram0_checked : box27958_6_gram0.checkToFrom row27958Orientation.signs (fun _ => false) box27958_6_start = true :=
  Tree.checkToFrom_split_eq box27958_6_gram0_run box27958_6_gram0_left_eq box27958_6_gram0_right_eq box27958_6_gram1_checked box27958_6_gram4_checked

def box27958_6 : CoherenceTree 12 := .box box27958_6_gram0

theorem box27958_6_checked : box27958_6.withAngles row27958Pattern row27958Orientation.signs row27958Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27958Pattern) (s := row27958Orientation.signs) (cuts := row27958Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27958_6_gram0)
    box27958_6_start_eq box27958_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
