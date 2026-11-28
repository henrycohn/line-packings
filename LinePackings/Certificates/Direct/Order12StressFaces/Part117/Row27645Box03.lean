module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27645 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27645_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27645Pattern row27645Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27645_3_start : Option (Grid 12) := box27645_3_startRows.map Grid.ofRows
private theorem box27645_3_start_eq : (some (angleStart row27645Pattern row27645Cuts (207482242207841, 207851678114774))) = box27645_3_start := by decide +kernel

private def box27645_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_3_start.bind (run row27645Orientation.signs 8 0x3210a092a0722160a297709243616031))).map Grid.toRows)
private def box27645_3_gram0_run0 : Option (Grid 12) := box27645_3_gram0_run0Rows.map Grid.ofRows
private theorem box27645_3_gram0_run0_eq : (box27645_3_start.bind (run row27645Orientation.signs 8 0x3210a092a0722160a297709243616031)) = box27645_3_gram0_run0 := by decide +kernel

private theorem box27645_3_gram0_run : box27645_3_start.bind (run row27645Orientation.signs 8 0x3210a092a0722160a297709243616031) = box27645_3_gram0_run0 :=
  box27645_3_gram0_run0_eq

private def box27645_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_3_gram0_run0 0 0 3 4 (130641247215582) false).map Grid.toRows)
private def box27645_3_gram0_left : Option (Grid 12) := box27645_3_gram0_leftRows.map Grid.ofRows
private theorem box27645_3_gram0_left_eq : splitChild? row27645Orientation.signs box27645_3_gram0_run0 0 0 3 4 (130641247215582) false = box27645_3_gram0_left := by decide +kernel

private def box27645_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_3_gram0_run0 0 0 3 4 (130641247215582) true).map Grid.toRows)
private def box27645_3_gram0_right : Option (Grid 12) := box27645_3_gram0_rightRows.map Grid.ofRows
private theorem box27645_3_gram0_right_eq : splitChild? row27645Orientation.signs box27645_3_gram0_run0 0 0 3 4 (130641247215582) true = box27645_3_gram0_right := by decide +kernel

private def box27645_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_3_gram0_left.bind (run row27645Orientation.signs 32 0x63416321213032104396613232616321213061203210609440813261849021306120321060948193914380434081436132618490213032109164326121306120321060948043408143613261849032802180823061203210609480434081436184902180823061203210609440818490218082308043))).map Grid.toRows)
private def box27645_3_gram1_run0 : Option (Grid 12) := box27645_3_gram1_run0Rows.map Grid.ofRows
private theorem box27645_3_gram1_run0_eq : (box27645_3_gram0_left.bind (run row27645Orientation.signs 32 0x63416321213032104396613232616321213061203210609440813261849021306120321060948193914380434081436132618490213032109164326121306120321060948043408143613261849032802180823061203210609480434081436184902180823061203210609440818490218082308043)) = box27645_3_gram1_run0 := by decide +kernel

private def box27645_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_3_gram1_run0.bind (run row27645Orientation.signs 27 0x634163212130321043966132326163212130612032106094408132618490213061203210609481939143804340814361326184902130))).map Grid.toRows)
private def box27645_3_gram1_run32 : Option (Grid 12) := box27645_3_gram1_run32Rows.map Grid.ofRows
private theorem box27645_3_gram1_run32_eq : (box27645_3_gram1_run0.bind (run row27645Orientation.signs 27 0x634163212130321043966132326163212130612032106094408132618490213061203210609481939143804340814361326184902130)) = box27645_3_gram1_run32 := by decide +kernel

private theorem box27645_3_gram1_run : box27645_3_gram0_left.bind (run row27645Orientation.signs 59 0x63416321213032104396613232616321213061203210609440813261849021306120321060948193914380434081436132618490213032109164326121306120321060948043408143613261849032802180823061203210609480434081436184902180823061203210609440818490218082308043) = box27645_3_gram1_run32 :=
  run_from_eq row27645Orientation.signs 32 27 0x63416321213032104396613232616321213061203210609440813261849021306120321060948193914380434081436132618490213032109164326121306120321060948043408143613261849032802180823061203210609480434081436184902180823061203210609440818490218082308043 box27645_3_gram1_run0_eq (box27645_3_gram1_run32_eq)

def box27645_3_gram1 : Tree 12 := .close 59 0x63416321213032104396613232616321213061203210609440813261849021306120321060948193914380434081436132618490213032109164326121306120321060948043408143613261849032802180823061203210609480434081436184902180823061203210609440818490218082308043
private theorem box27645_3_gram1_checked : box27645_3_gram1.checkToFrom row27645Orientation.signs (fun _ => false) box27645_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box27645_3_gram1_run (by decide +kernel)

private theorem box27645_3_gram2_run : box27645_3_gram0_right.bind (run row27645Orientation.signs 0 0x0) = box27645_3_gram0_right :=
  run_from_zero row27645Orientation.signs 0 box27645_3_gram0_right

private def box27645_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_3_gram0_right 0 0 3 4 (169246462665178) false).map Grid.toRows)
private def box27645_3_gram2_left : Option (Grid 12) := box27645_3_gram2_leftRows.map Grid.ofRows
private theorem box27645_3_gram2_left_eq : splitChild? row27645Orientation.signs box27645_3_gram0_right 0 0 3 4 (169246462665178) false = box27645_3_gram2_left := by decide +kernel

private def box27645_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_3_gram0_right 0 0 3 4 (169246462665178) true).map Grid.toRows)
private def box27645_3_gram2_right : Option (Grid 12) := box27645_3_gram2_rightRows.map Grid.ofRows
private theorem box27645_3_gram2_right_eq : splitChild? row27645Orientation.signs box27645_3_gram0_right 0 0 3 4 (169246462665178) true = box27645_3_gram2_right := by decide +kernel

private def box27645_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_3_gram2_left.bind (run row27645Orientation.signs 32 0xa263a653a64353a2a352536152613261a251a341632121306120321065b352a3a253a192536152613261a3416031a34021306120321065b3a192326160312190914061206394609491434031))).map Grid.toRows)
private def box27645_3_gram3_run0 : Option (Grid 12) := box27645_3_gram3_run0Rows.map Grid.ofRows
private theorem box27645_3_gram3_run0_eq : (box27645_3_gram2_left.bind (run row27645Orientation.signs 32 0xa263a653a64353a2a352536152613261a251a341632121306120321065b352a3a253a192536152613261a3416031a34021306120321065b3a192326160312190914061206394609491434031)) = box27645_3_gram3_run0 := by decide +kernel

private def box27645_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_3_gram3_run0.bind (run row27645Orientation.signs 6 0xa263a653a64353a2a3525361))).map Grid.toRows)
private def box27645_3_gram3_run32 : Option (Grid 12) := box27645_3_gram3_run32Rows.map Grid.ofRows
private theorem box27645_3_gram3_run32_eq : (box27645_3_gram3_run0.bind (run row27645Orientation.signs 6 0xa263a653a64353a2a3525361)) = box27645_3_gram3_run32 := by decide +kernel

private theorem box27645_3_gram3_run : box27645_3_gram2_left.bind (run row27645Orientation.signs 38 0xa263a653a64353a2a352536152613261a251a341632121306120321065b352a3a253a192536152613261a3416031a34021306120321065b3a192326160312190914061206394609491434031) = box27645_3_gram3_run32 :=
  run_from_eq row27645Orientation.signs 32 6 0xa263a653a64353a2a352536152613261a251a341632121306120321065b352a3a253a192536152613261a3416031a34021306120321065b3a192326160312190914061206394609491434031 box27645_3_gram3_run0_eq (box27645_3_gram3_run32_eq)

def box27645_3_gram3 : Tree 12 := .close 38 0xa263a653a64353a2a352536152613261a251a341632121306120321065b352a3a253a192536152613261a3416031a34021306120321065b3a192326160312190914061206394609491434031
private theorem box27645_3_gram3_checked : box27645_3_gram3.checkToFrom row27645Orientation.signs (fun _ => false) box27645_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27645_3_gram3_run (by decide +kernel)

private def box27645_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_3_gram2_right.bind (run row27645Orientation.signs 32 0x51a2a1525261a2512130321052a995b8a287618465b386938563a253a19295615361826152613261a841a341952121303210b39863988496b9869186618486b365b38163a192526132612130321095b8b398b986618465b38693816386913261219063949184849386439143))).map Grid.toRows)
private def box27645_3_gram4_run0 : Option (Grid 12) := box27645_3_gram4_run0Rows.map Grid.ofRows
private theorem box27645_3_gram4_run0_eq : (box27645_3_gram2_right.bind (run row27645Orientation.signs 32 0x51a2a1525261a2512130321052a995b8a287618465b386938563a253a19295615361826152613261a841a341952121303210b39863988496b9869186618486b365b38163a192526132612130321095b8b398b986618465b38693816386913261219063949184849386439143)) = box27645_3_gram4_run0 := by decide +kernel

private def box27645_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_3_gram4_run0.bind (run row27645Orientation.signs 22 0x51a2a1525261a2512130321052a995b8a287618465b386938563a253a19295615361826152613261a841a341))).map Grid.toRows)
private def box27645_3_gram4_run32 : Option (Grid 12) := box27645_3_gram4_run32Rows.map Grid.ofRows
private theorem box27645_3_gram4_run32_eq : (box27645_3_gram4_run0.bind (run row27645Orientation.signs 22 0x51a2a1525261a2512130321052a995b8a287618465b386938563a253a19295615361826152613261a841a341)) = box27645_3_gram4_run32 := by decide +kernel

private theorem box27645_3_gram4_run : box27645_3_gram2_right.bind (run row27645Orientation.signs 54 0x51a2a1525261a2512130321052a995b8a287618465b386938563a253a19295615361826152613261a841a341952121303210b39863988496b9869186618486b365b38163a192526132612130321095b8b398b986618465b38693816386913261219063949184849386439143) = box27645_3_gram4_run32 :=
  run_from_eq row27645Orientation.signs 32 22 0x51a2a1525261a2512130321052a995b8a287618465b386938563a253a19295615361826152613261a841a341952121303210b39863988496b9869186618486b365b38163a192526132612130321095b8b398b986618465b38693816386913261219063949184849386439143 box27645_3_gram4_run0_eq (box27645_3_gram4_run32_eq)

def box27645_3_gram4 : Tree 12 := .close 54 0x51a2a1525261a2512130321052a995b8a287618465b386938563a253a19295615361826152613261a841a341952121303210b39863988496b9869186618486b365b38163a192526132612130321095b8b398b986618465b38693816386913261219063949184849386439143
private theorem box27645_3_gram4_checked : box27645_3_gram4.checkToFrom row27645Orientation.signs (fun _ => false) box27645_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box27645_3_gram4_run (by decide +kernel)

def box27645_3_gram2 : Tree 12 := .split 0 0x0 3 4 (169246462665178) box27645_3_gram3 box27645_3_gram4
private theorem box27645_3_gram2_checked : box27645_3_gram2.checkToFrom row27645Orientation.signs (fun _ => false) box27645_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27645_3_gram2_run box27645_3_gram2_left_eq box27645_3_gram2_right_eq box27645_3_gram3_checked box27645_3_gram4_checked

def box27645_3_gram0 : Tree 12 := .split 8 0x3210a092a0722160a297709243616031 3 4 (130641247215582) box27645_3_gram1 box27645_3_gram2
private theorem box27645_3_gram0_checked : box27645_3_gram0.checkToFrom row27645Orientation.signs (fun _ => false) box27645_3_start = true :=
  Tree.checkToFrom_split_eq box27645_3_gram0_run box27645_3_gram0_left_eq box27645_3_gram0_right_eq box27645_3_gram1_checked box27645_3_gram2_checked

def box27645_3 : CoherenceTree 12 := .box box27645_3_gram0

theorem box27645_3_checked : box27645_3.withAngles row27645Pattern row27645Orientation.signs row27645Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27645Pattern) (s := row27645Orientation.signs) (cuts := row27645Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27645_3_gram0)
    box27645_3_start_eq box27645_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
