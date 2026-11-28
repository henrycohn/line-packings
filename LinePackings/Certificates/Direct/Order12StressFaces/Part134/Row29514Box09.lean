module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29514 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29514_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29514Pattern row29514Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box29514_9_start : Option (Grid 12) := box29514_9_startRows.map Grid.ofRows
private theorem box29514_9_start_eq : (some (angleStart row29514Pattern row29514Cuts (207482242207841, 207851678114774))) = box29514_9_start := by decide +kernel

private def box29514_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_9_start.bind (run row29514Orientation.signs 8 0x61756374b04350713270734071407310))).map Grid.toRows)
private def box29514_9_gram0_run0 : Option (Grid 12) := box29514_9_gram0_run0Rows.map Grid.ofRows
private theorem box29514_9_gram0_run0_eq : (box29514_9_start.bind (run row29514Orientation.signs 8 0x61756374b04350713270734071407310)) = box29514_9_gram0_run0 := by decide +kernel

private theorem box29514_9_gram0_run : box29514_9_start.bind (run row29514Orientation.signs 8 0x61756374b04350713270734071407310) = box29514_9_gram0_run0 :=
  box29514_9_gram0_run0_eq

private def box29514_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_9_gram0_run0 0 0 2 4 (-102570999380163) false).map Grid.toRows)
private def box29514_9_gram0_left : Option (Grid 12) := box29514_9_gram0_leftRows.map Grid.ofRows
private theorem box29514_9_gram0_left_eq : splitChild? row29514Orientation.signs box29514_9_gram0_run0 0 0 2 4 (-102570999380163) false = box29514_9_gram0_left := by decide +kernel

private def box29514_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_9_gram0_run0 0 0 2 4 (-102570999380163) true).map Grid.toRows)
private def box29514_9_gram0_right : Option (Grid 12) := box29514_9_gram0_rightRows.map Grid.ofRows
private theorem box29514_9_gram0_right_eq : splitChild? row29514Orientation.signs box29514_9_gram0_run0 0 0 2 4 (-102570999380163) true = box29514_9_gram0_right := by decide +kernel

private def box29514_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_9_gram0_left.bind (run row29514Orientation.signs 32 0x943294b192b192313240b1402140b13021b74276b3a5b175b075b1653274b76461436472b742b3426342b0427042b5704276b76494b36472b0424276647242312140))).map Grid.toRows)
private def box29514_9_gram1_run0 : Option (Grid 12) := box29514_9_gram1_run0Rows.map Grid.ofRows
private theorem box29514_9_gram1_run0_eq : (box29514_9_gram0_left.bind (run row29514Orientation.signs 32 0x943294b192b192313240b1402140b13021b74276b3a5b175b075b1653274b76461436472b742b3426342b0427042b5704276b76494b36472b0424276647242312140)) = box29514_9_gram1_run0 := by decide +kernel

private def box29514_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_9_gram1_run0.bind (run row29514Orientation.signs 1 0x9432))).map Grid.toRows)
private def box29514_9_gram1_run32 : Option (Grid 12) := box29514_9_gram1_run32Rows.map Grid.ofRows
private theorem box29514_9_gram1_run32_eq : (box29514_9_gram1_run0.bind (run row29514Orientation.signs 1 0x9432)) = box29514_9_gram1_run32 := by decide +kernel

private theorem box29514_9_gram1_run : box29514_9_gram0_left.bind (run row29514Orientation.signs 33 0x943294b192b192313240b1402140b13021b74276b3a5b175b075b1653274b76461436472b742b3426342b0427042b5704276b76494b36472b0424276647242312140) = box29514_9_gram1_run32 :=
  run_from_eq row29514Orientation.signs 32 1 0x943294b192b192313240b1402140b13021b74276b3a5b175b075b1653274b76461436472b742b3426342b0427042b5704276b76494b36472b0424276647242312140 box29514_9_gram1_run0_eq (box29514_9_gram1_run32_eq)

def box29514_9_gram1 : Tree 12 := .close 33 0x943294b192b192313240b1402140b13021b74276b3a5b175b075b1653274b76461436472b742b3426342b0427042b5704276b76494b36472b0424276647242312140
private theorem box29514_9_gram1_checked : box29514_9_gram1.checkToFrom row29514Orientation.signs (fun _ => false) box29514_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box29514_9_gram1_run (by decide +kernel)

private theorem box29514_9_gram2_run : box29514_9_gram0_right.bind (run row29514Orientation.signs 0 0x0) = box29514_9_gram0_right :=
  run_from_zero row29514Orientation.signs 0 box29514_9_gram0_right

private def box29514_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_9_gram0_right 0 0 2 4 (-63488359122207) false).map Grid.toRows)
private def box29514_9_gram2_left : Option (Grid 12) := box29514_9_gram2_leftRows.map Grid.ofRows
private theorem box29514_9_gram2_left_eq : splitChild? row29514Orientation.signs box29514_9_gram0_right 0 0 2 4 (-63488359122207) false = box29514_9_gram2_left := by decide +kernel

private def box29514_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_9_gram0_right 0 0 2 4 (-63488359122207) true).map Grid.toRows)
private def box29514_9_gram2_right : Option (Grid 12) := box29514_9_gram2_rightRows.map Grid.ofRows
private theorem box29514_9_gram2_right_eq : splitChild? row29514Orientation.signs box29514_9_gram0_right 0 0 2 4 (-63488359122207) true = box29514_9_gram2_right := by decide +kernel

private def box29514_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_9_gram2_left.bind (run row29514Orientation.signs 11 0xb570634061406042507160b43274b7646472b0427042))).map Grid.toRows)
private def box29514_9_gram3_run0 : Option (Grid 12) := box29514_9_gram3_run0Rows.map Grid.ofRows
private theorem box29514_9_gram3_run0_eq : (box29514_9_gram2_left.bind (run row29514Orientation.signs 11 0xb570634061406042507160b43274b7646472b0427042)) = box29514_9_gram3_run0 := by decide +kernel

private theorem box29514_9_gram3_run : box29514_9_gram2_left.bind (run row29514Orientation.signs 11 0xb570634061406042507160b43274b7646472b0427042) = box29514_9_gram3_run0 :=
  box29514_9_gram3_run0_eq

private def box29514_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_9_gram3_run0 0 0 2 4 (-83029679251185) false).map Grid.toRows)
private def box29514_9_gram3_left : Option (Grid 12) := box29514_9_gram3_leftRows.map Grid.ofRows
private theorem box29514_9_gram3_left_eq : splitChild? row29514Orientation.signs box29514_9_gram3_run0 0 0 2 4 (-83029679251185) false = box29514_9_gram3_left := by decide +kernel

private def box29514_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_9_gram3_run0 0 0 2 4 (-83029679251185) true).map Grid.toRows)
private def box29514_9_gram3_right : Option (Grid 12) := box29514_9_gram3_rightRows.map Grid.ofRows
private theorem box29514_9_gram3_right_eq : splitChild? row29514Orientation.signs box29514_9_gram3_run0 0 0 2 4 (-83029679251185) true = box29514_9_gram3_right := by decide +kernel

private def box29514_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_9_gram3_left.bind (run row29514Orientation.signs 27 0xb941b165b194b5636342943292b1b5712160b3403240b1406140b16592b4b2643264b164b06494b361436472b3426342b04260422140))).map Grid.toRows)
private def box29514_9_gram4_run0 : Option (Grid 12) := box29514_9_gram4_run0Rows.map Grid.ofRows
private theorem box29514_9_gram4_run0_eq : (box29514_9_gram3_left.bind (run row29514Orientation.signs 27 0xb941b165b194b5636342943292b1b5712160b3403240b1406140b16592b4b2643264b164b06494b361436472b3426342b04260422140)) = box29514_9_gram4_run0 := by decide +kernel

private theorem box29514_9_gram4_run : box29514_9_gram3_left.bind (run row29514Orientation.signs 27 0xb941b165b194b5636342943292b1b5712160b3403240b1406140b16592b4b2643264b164b06494b361436472b3426342b04260422140) = box29514_9_gram4_run0 :=
  box29514_9_gram4_run0_eq

def box29514_9_gram4 : Tree 12 := .close 27 0xb941b165b194b5636342943292b1b5712160b3403240b1406140b16592b4b2643264b164b06494b361436472b3426342b04260422140
private theorem box29514_9_gram4_checked : box29514_9_gram4.checkToFrom row29514Orientation.signs (fun _ => false) box29514_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box29514_9_gram4_run (by decide +kernel)

private def box29514_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_9_gram3_right.bind (run row29514Orientation.signs 3 0x312021433240))).map Grid.toRows)
private def box29514_9_gram5_run0 : Option (Grid 12) := box29514_9_gram5_run0Rows.map Grid.ofRows
private theorem box29514_9_gram5_run0_eq : (box29514_9_gram3_right.bind (run row29514Orientation.signs 3 0x312021433240)) = box29514_9_gram5_run0 := by decide +kernel

private theorem box29514_9_gram5_run : box29514_9_gram3_right.bind (run row29514Orientation.signs 3 0x312021433240) = box29514_9_gram5_run0 :=
  box29514_9_gram5_run0_eq

def box29514_9_gram5 : Tree 12 := .close 3 0x312021433240
private theorem box29514_9_gram5_checked : box29514_9_gram5.checkToFrom row29514Orientation.signs (fun _ => false) box29514_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box29514_9_gram5_run (by decide +kernel)

def box29514_9_gram3 : Tree 12 := .split 11 0xb570634061406042507160b43274b7646472b0427042 2 4 (-83029679251185) box29514_9_gram4 box29514_9_gram5
private theorem box29514_9_gram3_checked : box29514_9_gram3.checkToFrom row29514Orientation.signs (fun _ => false) box29514_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box29514_9_gram3_run box29514_9_gram3_left_eq box29514_9_gram3_right_eq box29514_9_gram4_checked box29514_9_gram5_checked

private def box29514_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_9_gram2_right.bind (run row29514Orientation.signs 3 0x312021433240))).map Grid.toRows)
private def box29514_9_gram6_run0 : Option (Grid 12) := box29514_9_gram6_run0Rows.map Grid.ofRows
private theorem box29514_9_gram6_run0_eq : (box29514_9_gram2_right.bind (run row29514Orientation.signs 3 0x312021433240)) = box29514_9_gram6_run0 := by decide +kernel

private theorem box29514_9_gram6_run : box29514_9_gram2_right.bind (run row29514Orientation.signs 3 0x312021433240) = box29514_9_gram6_run0 :=
  box29514_9_gram6_run0_eq

def box29514_9_gram6 : Tree 12 := .close 3 0x312021433240
private theorem box29514_9_gram6_checked : box29514_9_gram6.checkToFrom row29514Orientation.signs (fun _ => false) box29514_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box29514_9_gram6_run (by decide +kernel)

def box29514_9_gram2 : Tree 12 := .split 0 0x0 2 4 (-63488359122207) box29514_9_gram3 box29514_9_gram6
private theorem box29514_9_gram2_checked : box29514_9_gram2.checkToFrom row29514Orientation.signs (fun _ => false) box29514_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box29514_9_gram2_run box29514_9_gram2_left_eq box29514_9_gram2_right_eq box29514_9_gram3_checked box29514_9_gram6_checked

def box29514_9_gram0 : Tree 12 := .split 8 0x61756374b04350713270734071407310 2 4 (-102570999380163) box29514_9_gram1 box29514_9_gram2
private theorem box29514_9_gram0_checked : box29514_9_gram0.checkToFrom row29514Orientation.signs (fun _ => false) box29514_9_start = true :=
  Tree.checkToFrom_split_eq box29514_9_gram0_run box29514_9_gram0_left_eq box29514_9_gram0_right_eq box29514_9_gram1_checked box29514_9_gram2_checked

def box29514_9 : CoherenceTree 12 := .box box29514_9_gram0

theorem box29514_9_checked : box29514_9.withAngles row29514Pattern row29514Orientation.signs row29514Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29514Pattern) (s := row29514Orientation.signs) (cuts := row29514Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box29514_9_gram0)
    box29514_9_start_eq box29514_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
