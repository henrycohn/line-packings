module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29514 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29514_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29514Pattern row29514Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box29514_13_start : Option (Grid 12) := box29514_13_startRows.map Grid.ofRows
private theorem box29514_13_start_eq : (some (angleStart row29514Pattern row29514Cuts (208959985835573, 209329421742506))) = box29514_13_start := by decide +kernel

private def box29514_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_13_start.bind (run row29514Orientation.signs 9 0x6374b043a043547150713270734071407310))).map Grid.toRows)
private def box29514_13_gram0_run0 : Option (Grid 12) := box29514_13_gram0_run0Rows.map Grid.ofRows
private theorem box29514_13_gram0_run0_eq : (box29514_13_start.bind (run row29514Orientation.signs 9 0x6374b043a043547150713270734071407310)) = box29514_13_gram0_run0 := by decide +kernel

private theorem box29514_13_gram0_run : box29514_13_start.bind (run row29514Orientation.signs 9 0x6374b043a043547150713270734071407310) = box29514_13_gram0_run0 :=
  box29514_13_gram0_run0_eq

private def box29514_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_13_gram0_run0 0 0 2 4 (-102952171314187) false).map Grid.toRows)
private def box29514_13_gram0_left : Option (Grid 12) := box29514_13_gram0_leftRows.map Grid.ofRows
private theorem box29514_13_gram0_left_eq : splitChild? row29514Orientation.signs box29514_13_gram0_run0 0 0 2 4 (-102952171314187) false = box29514_13_gram0_left := by decide +kernel

private def box29514_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_13_gram0_run0 0 0 2 4 (-102952171314187) true).map Grid.toRows)
private def box29514_13_gram0_right : Option (Grid 12) := box29514_13_gram0_rightRows.map Grid.ofRows
private theorem box29514_13_gram0_right_eq : splitChild? row29514Orientation.signs box29514_13_gram0_run0 0 0 2 4 (-102952171314187) true = box29514_13_gram0_right := by decide +kernel

private def box29514_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_13_gram0_left.bind (run row29514Orientation.signs 32 0x21b5216552b3526361436472b3426342b5415341b140541052b750b754b6b5a64276b3a5b1653274b764b264a65361436472b7426342b042b132b570a6404276b075b7646472b3424276b1646472b042423132402140))).map Grid.toRows)
private def box29514_13_gram1_run0 : Option (Grid 12) := box29514_13_gram1_run0Rows.map Grid.ofRows
private theorem box29514_13_gram1_run0_eq : (box29514_13_gram0_left.bind (run row29514Orientation.signs 32 0x21b5216552b3526361436472b3426342b5415341b140541052b750b754b6b5a64276b3a5b1653274b764b264a65361436472b7426342b042b132b570a6404276b075b7646472b3424276b1646472b042423132402140)) = box29514_13_gram1_run0 := by decide +kernel

private def box29514_13_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_13_gram1_run0.bind (run row29514Orientation.signs 11 0x21b5216552b3526361436472b3426342b5415341b140))).map Grid.toRows)
private def box29514_13_gram1_run32 : Option (Grid 12) := box29514_13_gram1_run32Rows.map Grid.ofRows
private theorem box29514_13_gram1_run32_eq : (box29514_13_gram1_run0.bind (run row29514Orientation.signs 11 0x21b5216552b3526361436472b3426342b5415341b140)) = box29514_13_gram1_run32 := by decide +kernel

private theorem box29514_13_gram1_run : box29514_13_gram0_left.bind (run row29514Orientation.signs 43 0x21b5216552b3526361436472b3426342b5415341b140541052b750b754b6b5a64276b3a5b1653274b764b264a65361436472b7426342b042b132b570a6404276b075b7646472b3424276b1646472b042423132402140) = box29514_13_gram1_run32 :=
  run_from_eq row29514Orientation.signs 32 11 0x21b5216552b3526361436472b3426342b5415341b140541052b750b754b6b5a64276b3a5b1653274b764b264a65361436472b7426342b042b132b570a6404276b075b7646472b3424276b1646472b042423132402140 box29514_13_gram1_run0_eq (box29514_13_gram1_run32_eq)

def box29514_13_gram1 : Tree 12 := .close 43 0x21b5216552b3526361436472b3426342b5415341b140541052b750b754b6b5a64276b3a5b1653274b764b264a65361436472b7426342b042b132b570a6404276b075b7646472b3424276b1646472b042423132402140
private theorem box29514_13_gram1_checked : box29514_13_gram1.checkToFrom row29514Orientation.signs (fun _ => false) box29514_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box29514_13_gram1_run (by decide +kernel)

private theorem box29514_13_gram2_run : box29514_13_gram0_right.bind (run row29514Orientation.signs 0 0x0) = box29514_13_gram0_right :=
  run_from_zero row29514Orientation.signs 0 box29514_13_gram0_right

private def box29514_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_13_gram0_right 0 0 2 4 (-65865266786449) false).map Grid.toRows)
private def box29514_13_gram2_left : Option (Grid 12) := box29514_13_gram2_leftRows.map Grid.ofRows
private theorem box29514_13_gram2_left_eq : splitChild? row29514Orientation.signs box29514_13_gram0_right 0 0 2 4 (-65865266786449) false = box29514_13_gram2_left := by decide +kernel

private def box29514_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_13_gram0_right 0 0 2 4 (-65865266786449) true).map Grid.toRows)
private def box29514_13_gram2_right : Option (Grid 12) := box29514_13_gram2_rightRows.map Grid.ofRows
private theorem box29514_13_gram2_right_eq : splitChild? row29514Orientation.signs box29514_13_gram0_right 0 0 2 4 (-65865266786449) true = box29514_13_gram2_right := by decide +kernel

private def box29514_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_13_gram2_left.bind (run row29514Orientation.signs 4 0x3274734064727042))).map Grid.toRows)
private def box29514_13_gram3_run0 : Option (Grid 12) := box29514_13_gram3_run0Rows.map Grid.ofRows
private theorem box29514_13_gram3_run0_eq : (box29514_13_gram2_left.bind (run row29514Orientation.signs 4 0x3274734064727042)) = box29514_13_gram3_run0 := by decide +kernel

private theorem box29514_13_gram3_run : box29514_13_gram2_left.bind (run row29514Orientation.signs 4 0x3274734064727042) = box29514_13_gram3_run0 :=
  box29514_13_gram3_run0_eq

private def box29514_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_13_gram3_run0 0 0 2 4 (-84408719050318) false).map Grid.toRows)
private def box29514_13_gram3_left : Option (Grid 12) := box29514_13_gram3_leftRows.map Grid.ofRows
private theorem box29514_13_gram3_left_eq : splitChild? row29514Orientation.signs box29514_13_gram3_run0 0 0 2 4 (-84408719050318) false = box29514_13_gram3_left := by decide +kernel

private def box29514_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_13_gram3_run0 0 0 2 4 (-84408719050318) true).map Grid.toRows)
private def box29514_13_gram3_right : Option (Grid 12) := box29514_13_gram3_rightRows.map Grid.ofRows
private theorem box29514_13_gram3_right_eq : splitChild? row29514Orientation.signs box29514_13_gram3_run0 0 0 2 4 (-84408719050318) true = box29514_13_gram3_right := by decide +kernel

private def box29514_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_13_gram3_left.bind (run row29514Orientation.signs 30 0x943294b192b192313240b140214021b7b075b1653264b5639463964263425071b570634071406140b764b264b16461436472b3426342b04270426042))).map Grid.toRows)
private def box29514_13_gram4_run0 : Option (Grid 12) := box29514_13_gram4_run0Rows.map Grid.ofRows
private theorem box29514_13_gram4_run0_eq : (box29514_13_gram3_left.bind (run row29514Orientation.signs 30 0x943294b192b192313240b140214021b7b075b1653264b5639463964263425071b570634071406140b764b264b16461436472b3426342b04270426042)) = box29514_13_gram4_run0 := by decide +kernel

private theorem box29514_13_gram4_run : box29514_13_gram3_left.bind (run row29514Orientation.signs 30 0x943294b192b192313240b140214021b7b075b1653264b5639463964263425071b570634071406140b764b264b16461436472b3426342b04270426042) = box29514_13_gram4_run0 :=
  box29514_13_gram4_run0_eq

def box29514_13_gram4 : Tree 12 := .close 30 0x943294b192b192313240b140214021b7b075b1653264b5639463964263425071b570634071406140b764b264b16461436472b3426342b04270426042
private theorem box29514_13_gram4_checked : box29514_13_gram4.checkToFrom row29514Orientation.signs (fun _ => false) box29514_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box29514_13_gram4_run (by decide +kernel)

private def box29514_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_13_gram3_right.bind (run row29514Orientation.signs 3 0x214021303240))).map Grid.toRows)
private def box29514_13_gram5_run0 : Option (Grid 12) := box29514_13_gram5_run0Rows.map Grid.ofRows
private theorem box29514_13_gram5_run0_eq : (box29514_13_gram3_right.bind (run row29514Orientation.signs 3 0x214021303240)) = box29514_13_gram5_run0 := by decide +kernel

private theorem box29514_13_gram5_run : box29514_13_gram3_right.bind (run row29514Orientation.signs 3 0x214021303240) = box29514_13_gram5_run0 :=
  box29514_13_gram5_run0_eq

def box29514_13_gram5 : Tree 12 := .close 3 0x214021303240
private theorem box29514_13_gram5_checked : box29514_13_gram5.checkToFrom row29514Orientation.signs (fun _ => false) box29514_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box29514_13_gram5_run (by decide +kernel)

def box29514_13_gram3 : Tree 12 := .split 4 0x3274734064727042 2 4 (-84408719050318) box29514_13_gram4 box29514_13_gram5
private theorem box29514_13_gram3_checked : box29514_13_gram3.checkToFrom row29514Orientation.signs (fun _ => false) box29514_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box29514_13_gram3_run box29514_13_gram3_left_eq box29514_13_gram3_right_eq box29514_13_gram4_checked box29514_13_gram5_checked

private def box29514_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_13_gram2_right.bind (run row29514Orientation.signs 3 0x312021433240))).map Grid.toRows)
private def box29514_13_gram6_run0 : Option (Grid 12) := box29514_13_gram6_run0Rows.map Grid.ofRows
private theorem box29514_13_gram6_run0_eq : (box29514_13_gram2_right.bind (run row29514Orientation.signs 3 0x312021433240)) = box29514_13_gram6_run0 := by decide +kernel

private theorem box29514_13_gram6_run : box29514_13_gram2_right.bind (run row29514Orientation.signs 3 0x312021433240) = box29514_13_gram6_run0 :=
  box29514_13_gram6_run0_eq

def box29514_13_gram6 : Tree 12 := .close 3 0x312021433240
private theorem box29514_13_gram6_checked : box29514_13_gram6.checkToFrom row29514Orientation.signs (fun _ => false) box29514_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box29514_13_gram6_run (by decide +kernel)

def box29514_13_gram2 : Tree 12 := .split 0 0x0 2 4 (-65865266786449) box29514_13_gram3 box29514_13_gram6
private theorem box29514_13_gram2_checked : box29514_13_gram2.checkToFrom row29514Orientation.signs (fun _ => false) box29514_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box29514_13_gram2_run box29514_13_gram2_left_eq box29514_13_gram2_right_eq box29514_13_gram3_checked box29514_13_gram6_checked

def box29514_13_gram0 : Tree 12 := .split 9 0x6374b043a043547150713270734071407310 2 4 (-102952171314187) box29514_13_gram1 box29514_13_gram2
private theorem box29514_13_gram0_checked : box29514_13_gram0.checkToFrom row29514Orientation.signs (fun _ => false) box29514_13_start = true :=
  Tree.checkToFrom_split_eq box29514_13_gram0_run box29514_13_gram0_left_eq box29514_13_gram0_right_eq box29514_13_gram1_checked box29514_13_gram2_checked

def box29514_13 : CoherenceTree 12 := .box box29514_13_gram0

theorem box29514_13_checked : box29514_13.withAngles row29514Pattern row29514Orientation.signs row29514Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29514Pattern) (s := row29514Orientation.signs) (cuts := row29514Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box29514_13_gram0)
    box29514_13_start_eq box29514_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
