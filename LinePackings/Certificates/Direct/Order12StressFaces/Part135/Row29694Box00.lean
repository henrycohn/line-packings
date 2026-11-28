module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29694 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29694_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29694Pattern row29694Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box29694_0_start : Option (Grid 12) := box29694_0_startRows.map Grid.ofRows
private theorem box29694_0_start_eq : (some (angleStart row29694Pattern row29694Cuts (203787883138514, 205265626766245))) = box29694_0_start := by decide +kernel

private def box29694_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_0_start.bind (run row29694Orientation.signs 18 0x90646493904363414370734063406320321043a7948673a532a560a475a0a570a4702130))).map Grid.toRows)
private def box29694_0_gram0_run0 : Option (Grid 12) := box29694_0_gram0_run0Rows.map Grid.ofRows
private theorem box29694_0_gram0_run0_eq : (box29694_0_start.bind (run row29694Orientation.signs 18 0x90646493904363414370734063406320321043a7948673a532a560a475a0a570a4702130)) = box29694_0_gram0_run0 := by decide +kernel

private theorem box29694_0_gram0_run : box29694_0_start.bind (run row29694Orientation.signs 18 0x90646493904363414370734063406320321043a7948673a532a560a475a0a570a4702130) = box29694_0_gram0_run0 :=
  box29694_0_gram0_run0_eq

def box29694_0_gram0 : Tree 12 := .close 18 0x90646493904363414370734063406320321043a7948673a532a560a475a0a570a4702130
private theorem box29694_0_gram0_checked : box29694_0_gram0.checkToFrom row29694Orientation.signs (fun _ => false) box29694_0_start = true :=
  Tree.checkToFrom_close_eq box29694_0_gram0_run (by decide +kernel)

def box29694_0 : CoherenceTree 12 := .box box29694_0_gram0

theorem box29694_0_checked : box29694_0.withAngles row29694Pattern row29694Orientation.signs row29694Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29694Pattern) (s := row29694Orientation.signs) (cuts := row29694Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box29694_0_gram0)
    box29694_0_start_eq box29694_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
