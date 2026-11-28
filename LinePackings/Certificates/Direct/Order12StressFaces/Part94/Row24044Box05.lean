module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 24044 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box24044_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row24044Pattern row24044Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box24044_5_start : Option (Grid 12) := box24044_5_startRows.map Grid.ofRows
private theorem box24044_5_start_eq : (some (angleStart row24044Pattern row24044Cuts (207851678114774, 208221114021707))) = box24044_5_start := by decide +kernel

private def box24044_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_5_start.bind (run row24044Orientation.signs 8 0x805150212130321085b1b04161402140))).map Grid.toRows)
private def box24044_5_gram0_run0 : Option (Grid 12) := box24044_5_gram0_run0Rows.map Grid.ofRows
private theorem box24044_5_gram0_run0_eq : (box24044_5_start.bind (run row24044Orientation.signs 8 0x805150212130321085b1b04161402140)) = box24044_5_gram0_run0 := by decide +kernel

private theorem box24044_5_gram0_run : box24044_5_start.bind (run row24044Orientation.signs 8 0x805150212130321085b1b04161402140) = box24044_5_gram0_run0 :=
  box24044_5_gram0_run0_eq

private def box24044_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_5_gram0_run0 0 0 3 11 (-125877572848732) false).map Grid.toRows)
private def box24044_5_gram0_left : Option (Grid 12) := box24044_5_gram0_leftRows.map Grid.ofRows
private theorem box24044_5_gram0_left_eq : splitChild? row24044Orientation.signs box24044_5_gram0_run0 0 0 3 11 (-125877572848732) false = box24044_5_gram0_left := by decide +kernel

private def box24044_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_5_gram0_run0 0 0 3 11 (-125877572848732) true).map Grid.toRows)
private def box24044_5_gram0_right : Option (Grid 12) := box24044_5_gram0_rightRows.map Grid.ofRows
private theorem box24044_5_gram0_right_eq : splitChild? row24044Orientation.signs box24044_5_gram0_run0 0 0 3 11 (-125877572848732) true = box24044_5_gram0_right := by decide +kernel

private def box24044_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_5_gram0_left.bind (run row24044Orientation.signs 28 0x82534253215340514321502132402130425321534051432150213240213042532153405143215021324021304051324053b150b1b0314321))).map Grid.toRows)
private def box24044_5_gram1_run0 : Option (Grid 12) := box24044_5_gram1_run0Rows.map Grid.ofRows
private theorem box24044_5_gram1_run0_eq : (box24044_5_gram0_left.bind (run row24044Orientation.signs 28 0x82534253215340514321502132402130425321534051432150213240213042532153405143215021324021304051324053b150b1b0314321)) = box24044_5_gram1_run0 := by decide +kernel

private theorem box24044_5_gram1_run : box24044_5_gram0_left.bind (run row24044Orientation.signs 28 0x82534253215340514321502132402130425321534051432150213240213042532153405143215021324021304051324053b150b1b0314321) = box24044_5_gram1_run0 :=
  box24044_5_gram1_run0_eq

private def box24044_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_5_gram1_run0 0 0 3 11 (-141830751794671) false).map Grid.toRows)
private def box24044_5_gram1_left : Option (Grid 12) := box24044_5_gram1_leftRows.map Grid.ofRows
private theorem box24044_5_gram1_left_eq : splitChild? row24044Orientation.signs box24044_5_gram1_run0 0 0 3 11 (-141830751794671) false = box24044_5_gram1_left := by decide +kernel

private def box24044_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_5_gram1_run0 0 0 3 11 (-141830751794671) true).map Grid.toRows)
private def box24044_5_gram1_right : Option (Grid 12) := box24044_5_gram1_rightRows.map Grid.ofRows
private theorem box24044_5_gram1_right_eq : splitChild? row24044Orientation.signs box24044_5_gram1_run0 0 0 3 11 (-141830751794671) true = box24044_5_gram1_right := by decide +kernel

private def box24044_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_5_gram1_left.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_5_gram2_run0 : Option (Grid 12) := box24044_5_gram2_run0Rows.map Grid.ofRows
private theorem box24044_5_gram2_run0_eq : (box24044_5_gram1_left.bind (run row24044Orientation.signs 1 0xb031)) = box24044_5_gram2_run0 := by decide +kernel

private theorem box24044_5_gram2_run : box24044_5_gram1_left.bind (run row24044Orientation.signs 1 0xb031) = box24044_5_gram2_run0 :=
  box24044_5_gram2_run0_eq

def box24044_5_gram2 : Tree 12 := .close 1 0xb031
private theorem box24044_5_gram2_checked : box24044_5_gram2.checkToFrom row24044Orientation.signs (fun _ => false) box24044_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box24044_5_gram2_run (by decide +kernel)

private def box24044_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_5_gram1_right.bind (run row24044Orientation.signs 32 0xa16464a3a37263727642a3426342a1427432a2414321649032402130a3b864a794a6a29661b5a98576857385a185a87585b486a476a442537532743295b165b184b14051432161b0b690869064909240324021307385a87585b486938493819391839083425384b150b140514321502194b063403240213098b391b381b380b3b0834253215395439043843280b1b051405143215021649032402130))).map Grid.toRows)
private def box24044_5_gram3_run0 : Option (Grid 12) := box24044_5_gram3_run0Rows.map Grid.ofRows
private theorem box24044_5_gram3_run0_eq : (box24044_5_gram1_right.bind (run row24044Orientation.signs 32 0xa16464a3a37263727642a3426342a1427432a2414321649032402130a3b864a794a6a29661b5a98576857385a185a87585b486a476a442537532743295b165b184b14051432161b0b690869064909240324021307385a87585b486938493819391839083425384b150b140514321502194b063403240213098b391b381b380b3b0834253215395439043843280b1b051405143215021649032402130)) = box24044_5_gram3_run0 := by decide +kernel

private def box24044_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_5_gram3_run0.bind (run row24044Orientation.signs 32 0xa16464a3a37263727642a3426342a1427432a2414321649032402130a3b864a794a6a29661b5a98576857385a185a87585b486a476a442537532743295b165b184b14051432161b0b690869064909240324021307385a87585b48693))).map Grid.toRows)
private def box24044_5_gram3_run32 : Option (Grid 12) := box24044_5_gram3_run32Rows.map Grid.ofRows
private theorem box24044_5_gram3_run32_eq : (box24044_5_gram3_run0.bind (run row24044Orientation.signs 32 0xa16464a3a37263727642a3426342a1427432a2414321649032402130a3b864a794a6a29661b5a98576857385a185a87585b486a476a442537532743295b165b184b14051432161b0b690869064909240324021307385a87585b48693)) = box24044_5_gram3_run32 := by decide +kernel

private def box24044_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_5_gram3_run32.bind (run row24044Orientation.signs 14 0xa16464a3a37263727642a3426342a1427432a2414321649032402130))).map Grid.toRows)
private def box24044_5_gram3_run64 : Option (Grid 12) := box24044_5_gram3_run64Rows.map Grid.ofRows
private theorem box24044_5_gram3_run64_eq : (box24044_5_gram3_run32.bind (run row24044Orientation.signs 14 0xa16464a3a37263727642a3426342a1427432a2414321649032402130)) = box24044_5_gram3_run64 := by decide +kernel

private theorem box24044_5_gram3_run : box24044_5_gram1_right.bind (run row24044Orientation.signs 78 0xa16464a3a37263727642a3426342a1427432a2414321649032402130a3b864a794a6a29661b5a98576857385a185a87585b486a476a442537532743295b165b184b14051432161b0b690869064909240324021307385a87585b486938493819391839083425384b150b140514321502194b063403240213098b391b381b380b3b0834253215395439043843280b1b051405143215021649032402130) = box24044_5_gram3_run64 :=
  run_from_eq row24044Orientation.signs 32 46 0xa16464a3a37263727642a3426342a1427432a2414321649032402130a3b864a794a6a29661b5a98576857385a185a87585b486a476a442537532743295b165b184b14051432161b0b690869064909240324021307385a87585b486938493819391839083425384b150b140514321502194b063403240213098b391b381b380b3b0834253215395439043843280b1b051405143215021649032402130 box24044_5_gram3_run0_eq (run_from_eq row24044Orientation.signs 32 14 0xa16464a3a37263727642a3426342a1427432a2414321649032402130a3b864a794a6a29661b5a98576857385a185a87585b486a476a442537532743295b165b184b14051432161b0b690869064909240324021307385a87585b48693 box24044_5_gram3_run32_eq (box24044_5_gram3_run64_eq))

def box24044_5_gram3 : Tree 12 := .close 78 0xa16464a3a37263727642a3426342a1427432a2414321649032402130a3b864a794a6a29661b5a98576857385a185a87585b486a476a442537532743295b165b184b14051432161b0b690869064909240324021307385a87585b486938493819391839083425384b150b140514321502194b063403240213098b391b381b380b3b0834253215395439043843280b1b051405143215021649032402130
private theorem box24044_5_gram3_checked : box24044_5_gram3.checkToFrom row24044Orientation.signs (fun _ => false) box24044_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box24044_5_gram3_run (by decide +kernel)

def box24044_5_gram1 : Tree 12 := .split 28 0x82534253215340514321502132402130425321534051432150213240213042532153405143215021324021304051324053b150b1b0314321 3 11 (-141830751794671) box24044_5_gram2 box24044_5_gram3
private theorem box24044_5_gram1_checked : box24044_5_gram1.checkToFrom row24044Orientation.signs (fun _ => false) box24044_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box24044_5_gram1_run box24044_5_gram1_left_eq box24044_5_gram1_right_eq box24044_5_gram2_checked box24044_5_gram3_checked

private def box24044_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_5_gram0_right.bind (run row24044Orientation.signs 29 0xb0839083703298b342533240b35484324051432150212140213032408253425340514321502121303240425340514321502121303240b0514321))).map Grid.toRows)
private def box24044_5_gram4_run0 : Option (Grid 12) := box24044_5_gram4_run0Rows.map Grid.ofRows
private theorem box24044_5_gram4_run0_eq : (box24044_5_gram0_right.bind (run row24044Orientation.signs 29 0xb0839083703298b342533240b35484324051432150212140213032408253425340514321502121303240425340514321502121303240b0514321)) = box24044_5_gram4_run0 := by decide +kernel

private theorem box24044_5_gram4_run : box24044_5_gram0_right.bind (run row24044Orientation.signs 29 0xb0839083703298b342533240b35484324051432150212140213032408253425340514321502121303240425340514321502121303240b0514321) = box24044_5_gram4_run0 :=
  box24044_5_gram4_run0_eq

private def box24044_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_5_gram4_run0 0 0 3 11 (-109545397318680) false).map Grid.toRows)
private def box24044_5_gram4_left : Option (Grid 12) := box24044_5_gram4_leftRows.map Grid.ofRows
private theorem box24044_5_gram4_left_eq : splitChild? row24044Orientation.signs box24044_5_gram4_run0 0 0 3 11 (-109545397318680) false = box24044_5_gram4_left := by decide +kernel

private def box24044_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_5_gram4_run0 0 0 3 11 (-109545397318680) true).map Grid.toRows)
private def box24044_5_gram4_right : Option (Grid 12) := box24044_5_gram4_rightRows.map Grid.ofRows
private theorem box24044_5_gram4_right_eq : splitChild? row24044Orientation.signs box24044_5_gram4_run0 0 0 3 11 (-109545397318680) true = box24044_5_gram4_right := by decide +kernel

private def box24044_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_5_gram4_left.bind (run row24044Orientation.signs 32 0x72a6a296a985a875a86585b486a476a4954392438432743286b195b165b143b182b194b064b091b061b0b6906490b24092403240742043107385a875908384b180b140b1b03186b998b381b3b083b690))).map Grid.toRows)
private def box24044_5_gram5_run0 : Option (Grid 12) := box24044_5_gram5_run0Rows.map Grid.ofRows
private theorem box24044_5_gram5_run0_eq : (box24044_5_gram4_left.bind (run row24044Orientation.signs 32 0x72a6a296a985a875a86585b486a476a4954392438432743286b195b165b143b182b194b064b091b061b0b6906490b24092403240742043107385a875908384b180b140b1b03186b998b381b3b083b690)) = box24044_5_gram5_run0 := by decide +kernel

private def box24044_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_5_gram5_run0.bind (run row24044Orientation.signs 8 0x72a6a296a985a875a86585b486a476a4))).map Grid.toRows)
private def box24044_5_gram5_run32 : Option (Grid 12) := box24044_5_gram5_run32Rows.map Grid.ofRows
private theorem box24044_5_gram5_run32_eq : (box24044_5_gram5_run0.bind (run row24044Orientation.signs 8 0x72a6a296a985a875a86585b486a476a4)) = box24044_5_gram5_run32 := by decide +kernel

private theorem box24044_5_gram5_run : box24044_5_gram4_left.bind (run row24044Orientation.signs 40 0x72a6a296a985a875a86585b486a476a4954392438432743286b195b165b143b182b194b064b091b061b0b6906490b24092403240742043107385a875908384b180b140b1b03186b998b381b3b083b690) = box24044_5_gram5_run32 :=
  run_from_eq row24044Orientation.signs 32 8 0x72a6a296a985a875a86585b486a476a4954392438432743286b195b165b143b182b194b064b091b061b0b6906490b24092403240742043107385a875908384b180b140b1b03186b998b381b3b083b690 box24044_5_gram5_run0_eq (box24044_5_gram5_run32_eq)

def box24044_5_gram5 : Tree 12 := .close 40 0x72a6a296a985a875a86585b486a476a4954392438432743286b195b165b143b182b194b064b091b061b0b6906490b24092403240742043107385a875908384b180b140b1b03186b998b381b3b083b690
private theorem box24044_5_gram5_checked : box24044_5_gram5.checkToFrom row24044Orientation.signs (fun _ => false) box24044_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box24044_5_gram5_run (by decide +kernel)

private def box24044_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_5_gram4_right.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_5_gram6_run0 : Option (Grid 12) := box24044_5_gram6_run0Rows.map Grid.ofRows
private theorem box24044_5_gram6_run0_eq : (box24044_5_gram4_right.bind (run row24044Orientation.signs 1 0xb031)) = box24044_5_gram6_run0 := by decide +kernel

private theorem box24044_5_gram6_run : box24044_5_gram4_right.bind (run row24044Orientation.signs 1 0xb031) = box24044_5_gram6_run0 :=
  box24044_5_gram6_run0_eq

def box24044_5_gram6 : Tree 12 := .close 1 0xb031
private theorem box24044_5_gram6_checked : box24044_5_gram6.checkToFrom row24044Orientation.signs (fun _ => false) box24044_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box24044_5_gram6_run (by decide +kernel)

def box24044_5_gram4 : Tree 12 := .split 29 0xb0839083703298b342533240b35484324051432150212140213032408253425340514321502121303240425340514321502121303240b0514321 3 11 (-109545397318680) box24044_5_gram5 box24044_5_gram6
private theorem box24044_5_gram4_checked : box24044_5_gram4.checkToFrom row24044Orientation.signs (fun _ => false) box24044_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box24044_5_gram4_run box24044_5_gram4_left_eq box24044_5_gram4_right_eq box24044_5_gram5_checked box24044_5_gram6_checked

def box24044_5_gram0 : Tree 12 := .split 8 0x805150212130321085b1b04161402140 3 11 (-125877572848732) box24044_5_gram1 box24044_5_gram4
private theorem box24044_5_gram0_checked : box24044_5_gram0.checkToFrom row24044Orientation.signs (fun _ => false) box24044_5_start = true :=
  Tree.checkToFrom_split_eq box24044_5_gram0_run box24044_5_gram0_left_eq box24044_5_gram0_right_eq box24044_5_gram1_checked box24044_5_gram4_checked

def box24044_5 : CoherenceTree 12 := .box box24044_5_gram0

theorem box24044_5_checked : box24044_5.withAngles row24044Pattern row24044Orientation.signs row24044Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row24044Pattern) (s := row24044Orientation.signs) (cuts := row24044Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box24044_5_gram0)
    box24044_5_start_eq box24044_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
