module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13176 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13176_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13176Pattern row13176Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box13176_5_start : Option (Grid 12) := box13176_5_startRows.map Grid.ofRows
private theorem box13176_5_start_eq : (some (angleStart row13176Pattern row13176Cuts (206743370393976, 207112806300908))) = box13176_5_start := by decide +kernel

private def box13176_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_5_start.bind (run row13176Orientation.signs 32 0x76a260b842a6a276b07476a2a251425121306120a27676a2a251327021307054405132705074a1547054405161baa1b4b17451745074b05451ba86b964b954b754a7b1a7a276a8b5))).map Grid.toRows)
private def box13176_5_gram0_run0 : Option (Grid 12) := box13176_5_gram0_run0Rows.map Grid.ofRows
private theorem box13176_5_gram0_run0_eq : (box13176_5_start.bind (run row13176Orientation.signs 32 0x76a260b842a6a276b07476a2a251425121306120a27676a2a251327021307054405132705074a1547054405161baa1b4b17451745074b05451ba86b964b954b754a7b1a7a276a8b5)) = box13176_5_gram0_run0 := by decide +kernel

private def box13176_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_5_gram0_run0.bind (run row13176Orientation.signs 4 0x76a260b842a6a276))).map Grid.toRows)
private def box13176_5_gram0_run32 : Option (Grid 12) := box13176_5_gram0_run32Rows.map Grid.ofRows
private theorem box13176_5_gram0_run32_eq : (box13176_5_gram0_run0.bind (run row13176Orientation.signs 4 0x76a260b842a6a276)) = box13176_5_gram0_run32 := by decide +kernel

private theorem box13176_5_gram0_run : box13176_5_start.bind (run row13176Orientation.signs 36 0x76a260b842a6a276b07476a2a251425121306120a27676a2a251327021307054405132705074a1547054405161baa1b4b17451745074b05451ba86b964b954b754a7b1a7a276a8b5) = box13176_5_gram0_run32 :=
  run_from_eq row13176Orientation.signs 32 4 0x76a260b842a6a276b07476a2a251425121306120a27676a2a251327021307054405132705074a1547054405161baa1b4b17451745074b05451ba86b964b954b754a7b1a7a276a8b5 box13176_5_gram0_run0_eq (box13176_5_gram0_run32_eq)

private def box13176_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_5_gram0_run32 0 0 1 6 (25764638845519) false).map Grid.toRows)
private def box13176_5_gram0_left : Option (Grid 12) := box13176_5_gram0_leftRows.map Grid.ofRows
private theorem box13176_5_gram0_left_eq : splitChild? row13176Orientation.signs box13176_5_gram0_run32 0 0 1 6 (25764638845519) false = box13176_5_gram0_left := by decide +kernel

private def box13176_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_5_gram0_run32 0 0 1 6 (25764638845519) true).map Grid.toRows)
private def box13176_5_gram0_right : Option (Grid 12) := box13176_5_gram0_rightRows.map Grid.ofRows
private theorem box13176_5_gram0_right_eq : splitChild? row13176Orientation.signs box13176_5_gram0_run32 0 0 1 6 (25764638845519) true = box13176_5_gram0_right := by decide +kernel

private def box13176_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_5_gram0_left.bind (run row13176Orientation.signs 16 0xa56165212130321061a851a881a681a521a5a285a865826565a46174647276a1))).map Grid.toRows)
private def box13176_5_gram1_run0 : Option (Grid 12) := box13176_5_gram1_run0Rows.map Grid.ofRows
private theorem box13176_5_gram1_run0_eq : (box13176_5_gram0_left.bind (run row13176Orientation.signs 16 0xa56165212130321061a851a881a681a521a5a285a865826565a46174647276a1)) = box13176_5_gram1_run0 := by decide +kernel

private theorem box13176_5_gram1_run : box13176_5_gram0_left.bind (run row13176Orientation.signs 16 0xa56165212130321061a851a881a681a521a5a285a865826565a46174647276a1) = box13176_5_gram1_run0 :=
  box13176_5_gram1_run0_eq

def box13176_5_gram1 : Tree 12 := .close 16 0xa56165212130321061a851a881a681a521a5a285a865826565a46174647276a1
private theorem box13176_5_gram1_checked : box13176_5_gram1.checkToFrom row13176Orientation.signs (fun _ => false) box13176_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box13176_5_gram1_run (by decide +kernel)

private def box13176_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_5_gram0_right.bind (run row13176Orientation.signs 32 0x21a6a286a865826565a46452615265a164a1a2514251652121306120321065a421542130321042a6a276215476a164a1a251425121306120321042a6a276215476a242a6a27676a164a1))).map Grid.toRows)
private def box13176_5_gram2_run0 : Option (Grid 12) := box13176_5_gram2_run0Rows.map Grid.ofRows
private theorem box13176_5_gram2_run0_eq : (box13176_5_gram0_right.bind (run row13176Orientation.signs 32 0x21a6a286a865826565a46452615265a164a1a2514251652121306120321065a421542130321042a6a276215476a164a1a251425121306120321042a6a276215476a242a6a27676a164a1)) = box13176_5_gram2_run0 := by decide +kernel

private def box13176_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_5_gram2_run0.bind (run row13176Orientation.signs 5 0x21a6a286a865826565a4))).map Grid.toRows)
private def box13176_5_gram2_run32 : Option (Grid 12) := box13176_5_gram2_run32Rows.map Grid.ofRows
private theorem box13176_5_gram2_run32_eq : (box13176_5_gram2_run0.bind (run row13176Orientation.signs 5 0x21a6a286a865826565a4)) = box13176_5_gram2_run32 := by decide +kernel

private theorem box13176_5_gram2_run : box13176_5_gram0_right.bind (run row13176Orientation.signs 37 0x21a6a286a865826565a46452615265a164a1a2514251652121306120321065a421542130321042a6a276215476a164a1a251425121306120321042a6a276215476a242a6a27676a164a1) = box13176_5_gram2_run32 :=
  run_from_eq row13176Orientation.signs 32 5 0x21a6a286a865826565a46452615265a164a1a2514251652121306120321065a421542130321042a6a276215476a164a1a251425121306120321042a6a276215476a242a6a27676a164a1 box13176_5_gram2_run0_eq (box13176_5_gram2_run32_eq)

def box13176_5_gram2 : Tree 12 := .close 37 0x21a6a286a865826565a46452615265a164a1a2514251652121306120321065a421542130321042a6a276215476a164a1a251425121306120321042a6a276215476a242a6a27676a164a1
private theorem box13176_5_gram2_checked : box13176_5_gram2.checkToFrom row13176Orientation.signs (fun _ => false) box13176_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box13176_5_gram2_run (by decide +kernel)

def box13176_5_gram0 : Tree 12 := .split 36 0x76a260b842a6a276b07476a2a251425121306120a27676a2a251327021307054405132705074a1547054405161baa1b4b17451745074b05451ba86b964b954b754a7b1a7a276a8b5 1 6 (25764638845519) box13176_5_gram1 box13176_5_gram2
private theorem box13176_5_gram0_checked : box13176_5_gram0.checkToFrom row13176Orientation.signs (fun _ => false) box13176_5_start = true :=
  Tree.checkToFrom_split_eq box13176_5_gram0_run box13176_5_gram0_left_eq box13176_5_gram0_right_eq box13176_5_gram1_checked box13176_5_gram2_checked

def box13176_5 : CoherenceTree 12 := .box box13176_5_gram0

theorem box13176_5_checked : box13176_5.withAngles row13176Pattern row13176Orientation.signs row13176Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13176Pattern) (s := row13176Orientation.signs) (cuts := row13176Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box13176_5_gram0)
    box13176_5_start_eq box13176_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
