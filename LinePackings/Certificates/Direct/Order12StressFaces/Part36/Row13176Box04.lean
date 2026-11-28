module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13176 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13176_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13176Pattern row13176Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box13176_4_start : Option (Grid 12) := box13176_4_startRows.map Grid.ofRows
private theorem box13176_4_start_eq : (some (angleStart row13176Pattern row13176Cuts (206373934487043, 206743370393976))) = box13176_4_start := by decide +kernel

private def box13176_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_4_start.bind (run row13176Orientation.signs 32 0x60b842b5b074705476a250624051327060b8b07470545062405160b8b0747054506260b8b2969286b0744051506260b892a6a276b074a25140515062213060b882a5b07440513270a062506260b8b074a1544051b086a1b465a4b17451745074b041403151ba86b964b963b943b993b854b754a7b1a7a9b6a8b56372))).map Grid.toRows)
private def box13176_4_gram0_run0 : Option (Grid 12) := box13176_4_gram0_run0Rows.map Grid.ofRows
private theorem box13176_4_gram0_run0_eq : (box13176_4_start.bind (run row13176Orientation.signs 32 0x60b842b5b074705476a250624051327060b8b07470545062405160b8b0747054506260b8b2969286b0744051506260b892a6a276b074a25140515062213060b882a5b07440513270a062506260b8b074a1544051b086a1b465a4b17451745074b041403151ba86b964b963b943b993b854b754a7b1a7a9b6a8b56372)) = box13176_4_gram0_run0 := by decide +kernel

private def box13176_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_4_gram0_run0.bind (run row13176Orientation.signs 30 0x60b842b5b074705476a250624051327060b8b07470545062405160b8b0747054506260b8b2969286b0744051506260b892a6a276b074a25140515062))).map Grid.toRows)
private def box13176_4_gram0_run32 : Option (Grid 12) := box13176_4_gram0_run32Rows.map Grid.ofRows
private theorem box13176_4_gram0_run32_eq : (box13176_4_gram0_run0.bind (run row13176Orientation.signs 30 0x60b842b5b074705476a250624051327060b8b07470545062405160b8b0747054506260b8b2969286b0744051506260b892a6a276b074a25140515062)) = box13176_4_gram0_run32 := by decide +kernel

private theorem box13176_4_gram0_run : box13176_4_start.bind (run row13176Orientation.signs 62 0x60b842b5b074705476a250624051327060b8b07470545062405160b8b0747054506260b8b2969286b0744051506260b892a6a276b074a25140515062213060b882a5b07440513270a062506260b8b074a1544051b086a1b465a4b17451745074b041403151ba86b964b963b943b993b854b754a7b1a7a9b6a8b56372) = box13176_4_gram0_run32 :=
  run_from_eq row13176Orientation.signs 32 30 0x60b842b5b074705476a250624051327060b8b07470545062405160b8b0747054506260b8b2969286b0744051506260b892a6a276b074a25140515062213060b882a5b07440513270a062506260b8b074a1544051b086a1b465a4b17451745074b041403151ba86b964b963b943b993b854b754a7b1a7a9b6a8b56372 box13176_4_gram0_run0_eq (box13176_4_gram0_run32_eq)

private def box13176_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_4_gram0_run32 0 0 1 6 (25400353162527) false).map Grid.toRows)
private def box13176_4_gram0_left : Option (Grid 12) := box13176_4_gram0_leftRows.map Grid.ofRows
private theorem box13176_4_gram0_left_eq : splitChild? row13176Orientation.signs box13176_4_gram0_run32 0 0 1 6 (25400353162527) false = box13176_4_gram0_left := by decide +kernel

private def box13176_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_4_gram0_run32 0 0 1 6 (25400353162527) true).map Grid.toRows)
private def box13176_4_gram0_right : Option (Grid 12) := box13176_4_gram0_rightRows.map Grid.ofRows
private theorem box13176_4_gram0_right_eq : splitChild? row13176Orientation.signs box13176_4_gram0_run32 0 0 1 6 (25400353162527) true = box13176_4_gram0_right := by decide +kernel

private def box13176_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_4_gram0_left.bind (run row13176Orientation.signs 16 0x813080a6a0b581a56085a86565a4a0546472506276a165a14251405161302130))).map Grid.toRows)
private def box13176_4_gram1_run0 : Option (Grid 12) := box13176_4_gram1_run0Rows.map Grid.ofRows
private theorem box13176_4_gram1_run0_eq : (box13176_4_gram0_left.bind (run row13176Orientation.signs 16 0x813080a6a0b581a56085a86565a4a0546472506276a165a14251405161302130)) = box13176_4_gram1_run0 := by decide +kernel

private theorem box13176_4_gram1_run : box13176_4_gram0_left.bind (run row13176Orientation.signs 16 0x813080a6a0b581a56085a86565a4a0546472506276a165a14251405161302130) = box13176_4_gram1_run0 :=
  box13176_4_gram1_run0_eq

def box13176_4_gram1 : Tree 12 := .close 16 0x813080a6a0b581a56085a86565a4a0546472506276a165a14251405161302130
private theorem box13176_4_gram1_checked : box13176_4_gram1.checkToFrom row13176Orientation.signs (fun _ => false) box13176_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box13176_4_gram1_run (by decide +kernel)

private def box13176_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_4_gram0_right.bind (run row13176Orientation.signs 19 0xa162615265a1a261a2512130612032102154213042a6a27676a164a1a2514251327061302130))).map Grid.toRows)
private def box13176_4_gram2_run0 : Option (Grid 12) := box13176_4_gram2_run0Rows.map Grid.ofRows
private theorem box13176_4_gram2_run0_eq : (box13176_4_gram0_right.bind (run row13176Orientation.signs 19 0xa162615265a1a261a2512130612032102154213042a6a27676a164a1a2514251327061302130)) = box13176_4_gram2_run0 := by decide +kernel

private theorem box13176_4_gram2_run : box13176_4_gram0_right.bind (run row13176Orientation.signs 19 0xa162615265a1a261a2512130612032102154213042a6a27676a164a1a2514251327061302130) = box13176_4_gram2_run0 :=
  box13176_4_gram2_run0_eq

def box13176_4_gram2 : Tree 12 := .close 19 0xa162615265a1a261a2512130612032102154213042a6a27676a164a1a2514251327061302130
private theorem box13176_4_gram2_checked : box13176_4_gram2.checkToFrom row13176Orientation.signs (fun _ => false) box13176_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box13176_4_gram2_run (by decide +kernel)

def box13176_4_gram0 : Tree 12 := .split 62 0x60b842b5b074705476a250624051327060b8b07470545062405160b8b0747054506260b8b2969286b0744051506260b892a6a276b074a25140515062213060b882a5b07440513270a062506260b8b074a1544051b086a1b465a4b17451745074b041403151ba86b964b963b943b993b854b754a7b1a7a9b6a8b56372 1 6 (25400353162527) box13176_4_gram1 box13176_4_gram2
private theorem box13176_4_gram0_checked : box13176_4_gram0.checkToFrom row13176Orientation.signs (fun _ => false) box13176_4_start = true :=
  Tree.checkToFrom_split_eq box13176_4_gram0_run box13176_4_gram0_left_eq box13176_4_gram0_right_eq box13176_4_gram1_checked box13176_4_gram2_checked

def box13176_4 : CoherenceTree 12 := .box box13176_4_gram0

theorem box13176_4_checked : box13176_4.withAngles row13176Pattern row13176Orientation.signs row13176Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13176Pattern) (s := row13176Orientation.signs) (cuts := row13176Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box13176_4_gram0)
    box13176_4_start_eq box13176_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
