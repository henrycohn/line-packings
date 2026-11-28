module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27973_1_start : Option (Grid 12) := box27973_1_startRows.map Grid.ofRows
private theorem box27973_1_start_eq : (some (angleStart row27973Pattern row27973Cuts (204526754952379, 204896190859312))) = box27973_1_start := by decide +kernel

private def box27973_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_1_start.bind (run row27973Orientation.signs 12 0x946043602130321085ba94bab4a752636042b78121303210))).map Grid.toRows)
private def box27973_1_gram0_run0 : Option (Grid 12) := box27973_1_gram0_run0Rows.map Grid.ofRows
private theorem box27973_1_gram0_run0_eq : (box27973_1_start.bind (run row27973Orientation.signs 12 0x946043602130321085ba94bab4a752636042b78121303210)) = box27973_1_gram0_run0 := by decide +kernel

private theorem box27973_1_gram0_run : box27973_1_start.bind (run row27973Orientation.signs 12 0x946043602130321085ba94bab4a752636042b78121303210) = box27973_1_gram0_run0 :=
  box27973_1_gram0_run0_eq

private def box27973_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_1_gram0_run0 0 0 1 9 (106549467193594) false).map Grid.toRows)
private def box27973_1_gram0_left : Option (Grid 12) := box27973_1_gram0_leftRows.map Grid.ofRows
private theorem box27973_1_gram0_left_eq : splitChild? row27973Orientation.signs box27973_1_gram0_run0 0 0 1 9 (106549467193594) false = box27973_1_gram0_left := by decide +kernel

private def box27973_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_1_gram0_run0 0 0 1 9 (106549467193594) true).map Grid.toRows)
private def box27973_1_gram0_right : Option (Grid 12) := box27973_1_gram0_rightRows.map Grid.ofRows
private theorem box27973_1_gram0_right_eq : splitChild? row27973Orientation.signs box27973_1_gram0_run0 0 0 1 9 (106549467193594) true = box27973_1_gram0_right := by decide +kernel

private def box27973_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_1_gram0_left.bind (run row27973Orientation.signs 12 0x84519541983192408430a1b794a797a494a797a4819398b1))).map Grid.toRows)
private def box27973_1_gram1_run0 : Option (Grid 12) := box27973_1_gram1_run0Rows.map Grid.ofRows
private theorem box27973_1_gram1_run0_eq : (box27973_1_gram0_left.bind (run row27973Orientation.signs 12 0x84519541983192408430a1b794a797a494a797a4819398b1)) = box27973_1_gram1_run0 := by decide +kernel

private theorem box27973_1_gram1_run : box27973_1_gram0_left.bind (run row27973Orientation.signs 12 0x84519541983192408430a1b794a797a494a797a4819398b1) = box27973_1_gram1_run0 :=
  box27973_1_gram1_run0_eq

private def box27973_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_1_gram1_run0 0 0 5 9 (-86742678917758) false).map Grid.toRows)
private def box27973_1_gram1_left : Option (Grid 12) := box27973_1_gram1_leftRows.map Grid.ofRows
private theorem box27973_1_gram1_left_eq : splitChild? row27973Orientation.signs box27973_1_gram1_run0 0 0 5 9 (-86742678917758) false = box27973_1_gram1_left := by decide +kernel

private def box27973_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_1_gram1_run0 0 0 5 9 (-86742678917758) true).map Grid.toRows)
private def box27973_1_gram1_right : Option (Grid 12) := box27973_1_gram1_rightRows.map Grid.ofRows
private theorem box27973_1_gram1_right_eq : splitChild? row27973Orientation.signs box27973_1_gram1_run0 0 0 5 9 (-86742678917758) true = box27973_1_gram1_right := by decide +kernel

private def box27973_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_1_gram1_left.bind (run row27973Orientation.signs 9 0x425152412130321052962154924052969485))).map Grid.toRows)
private def box27973_1_gram2_run0 : Option (Grid 12) := box27973_1_gram2_run0Rows.map Grid.ofRows
private theorem box27973_1_gram2_run0_eq : (box27973_1_gram1_left.bind (run row27973Orientation.signs 9 0x425152412130321052962154924052969485)) = box27973_1_gram2_run0 := by decide +kernel

private theorem box27973_1_gram2_run : box27973_1_gram1_left.bind (run row27973Orientation.signs 9 0x425152412130321052962154924052969485) = box27973_1_gram2_run0 :=
  box27973_1_gram2_run0_eq

def box27973_1_gram2 : Tree 12 := .close 9 0x425152412130321052962154924052969485
private theorem box27973_1_gram2_checked : box27973_1_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27973_1_gram2_run (by decide +kernel)

private def box27973_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_1_gram1_right.bind (run row27973Orientation.signs 32 0xb0a8b096a0969083a6538053a0726042709150915061a34153414031432143602160613021306120321060b9a395b06597a42154b08350835263a253a05350626042a34153415241a0314031946043602160324061302130a395b36552636042534140314360324032106042a341403143602160613043866083809186b998a5b695))).map Grid.toRows)
private def box27973_1_gram3_run0 : Option (Grid 12) := box27973_1_gram3_run0Rows.map Grid.ofRows
private theorem box27973_1_gram3_run0_eq : (box27973_1_gram1_right.bind (run row27973Orientation.signs 32 0xb0a8b096a0969083a6538053a0726042709150915061a34153414031432143602160613021306120321060b9a395b06597a42154b08350835263a253a05350626042a34153415241a0314031946043602160324061302130a395b36552636042534140314360324032106042a341403143602160613043866083809186b998a5b695)) = box27973_1_gram3_run0 := by decide +kernel

private def box27973_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_1_gram3_run0.bind (run row27973Orientation.signs 32 0xb0a8b096a0969083a6538053a0726042709150915061a34153414031432143602160613021306120321060b9a395b06597a42154b08350835263a253a05350626042))).map Grid.toRows)
private def box27973_1_gram3_run32 : Option (Grid 12) := box27973_1_gram3_run32Rows.map Grid.ofRows
private theorem box27973_1_gram3_run32_eq : (box27973_1_gram3_run0.bind (run row27973Orientation.signs 32 0xb0a8b096a0969083a6538053a0726042709150915061a34153414031432143602160613021306120321060b9a395b06597a42154b08350835263a253a05350626042)) = box27973_1_gram3_run32 := by decide +kernel

private def box27973_1_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_1_gram3_run32.bind (run row27973Orientation.signs 1 0xb0a8))).map Grid.toRows)
private def box27973_1_gram3_run64 : Option (Grid 12) := box27973_1_gram3_run64Rows.map Grid.ofRows
private theorem box27973_1_gram3_run64_eq : (box27973_1_gram3_run32.bind (run row27973Orientation.signs 1 0xb0a8)) = box27973_1_gram3_run64 := by decide +kernel

private theorem box27973_1_gram3_run : box27973_1_gram1_right.bind (run row27973Orientation.signs 65 0xb0a8b096a0969083a6538053a0726042709150915061a34153414031432143602160613021306120321060b9a395b06597a42154b08350835263a253a05350626042a34153415241a0314031946043602160324061302130a395b36552636042534140314360324032106042a341403143602160613043866083809186b998a5b695) = box27973_1_gram3_run64 :=
  run_from_eq row27973Orientation.signs 32 33 0xb0a8b096a0969083a6538053a0726042709150915061a34153414031432143602160613021306120321060b9a395b06597a42154b08350835263a253a05350626042a34153415241a0314031946043602160324061302130a395b36552636042534140314360324032106042a341403143602160613043866083809186b998a5b695 box27973_1_gram3_run0_eq (run_from_eq row27973Orientation.signs 32 1 0xb0a8b096a0969083a6538053a0726042709150915061a34153414031432143602160613021306120321060b9a395b06597a42154b08350835263a253a05350626042 box27973_1_gram3_run32_eq (box27973_1_gram3_run64_eq))

def box27973_1_gram3 : Tree 12 := .close 65 0xb0a8b096a0969083a6538053a0726042709150915061a34153414031432143602160613021306120321060b9a395b06597a42154b08350835263a253a05350626042a34153415241a0314031946043602160324061302130a395b36552636042534140314360324032106042a341403143602160613043866083809186b998a5b695
private theorem box27973_1_gram3_checked : box27973_1_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27973_1_gram3_run (by decide +kernel)

def box27973_1_gram1 : Tree 12 := .split 12 0x84519541983192408430a1b794a797a494a797a4819398b1 5 9 (-86742678917758) box27973_1_gram2 box27973_1_gram3
private theorem box27973_1_gram1_checked : box27973_1_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_1_gram1_run box27973_1_gram1_left_eq box27973_1_gram1_right_eq box27973_1_gram2_checked box27973_1_gram3_checked

private def box27973_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_1_gram0_right.bind (run row27973Orientation.signs 8 0x9762924076b997a494a797a4b6919431))).map Grid.toRows)
private def box27973_1_gram4_run0 : Option (Grid 12) := box27973_1_gram4_run0Rows.map Grid.ofRows
private theorem box27973_1_gram4_run0_eq : (box27973_1_gram0_right.bind (run row27973Orientation.signs 8 0x9762924076b997a494a797a4b6919431)) = box27973_1_gram4_run0 := by decide +kernel

private theorem box27973_1_gram4_run : box27973_1_gram0_right.bind (run row27973Orientation.signs 8 0x9762924076b997a494a797a4b6919431) = box27973_1_gram4_run0 :=
  box27973_1_gram4_run0_eq

def box27973_1_gram4 : Tree 12 := .close 8 0x9762924076b997a494a797a4b6919431
private theorem box27973_1_gram4_checked : box27973_1_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box27973_1_gram4_run (by decide +kernel)

def box27973_1_gram0 : Tree 12 := .split 12 0x946043602130321085ba94bab4a752636042b78121303210 1 9 (106549467193594) box27973_1_gram1 box27973_1_gram4
private theorem box27973_1_gram0_checked : box27973_1_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_1_start = true :=
  Tree.checkToFrom_split_eq box27973_1_gram0_run box27973_1_gram0_left_eq box27973_1_gram0_right_eq box27973_1_gram1_checked box27973_1_gram4_checked

def box27973_1 : CoherenceTree 12 := .box box27973_1_gram0

theorem box27973_1_checked : box27973_1.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27973_1_gram0)
    box27973_1_start_eq box27973_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
