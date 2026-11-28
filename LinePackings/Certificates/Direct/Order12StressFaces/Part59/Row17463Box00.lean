module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17463 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17463_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17463Pattern row17463Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box17463_0_start : Option (Grid 12) := box17463_0_startRows.map Grid.ofRows
private theorem box17463_0_start_eq : (some (angleStart row17463Pattern row17463Cuts (203787883138514, 205265626766245))) = box17463_0_start := by decide +kernel

private def box17463_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_0_start.bind (run row17463Orientation.signs 20 0x9041913090a6a9859874914387b1a04140317120431021a8409771b47094a182a062403121303210))).map Grid.toRows)
private def box17463_0_gram0_run0 : Option (Grid 12) := box17463_0_gram0_run0Rows.map Grid.ofRows
private theorem box17463_0_gram0_run0_eq : (box17463_0_start.bind (run row17463Orientation.signs 20 0x9041913090a6a9859874914387b1a04140317120431021a8409771b47094a182a062403121303210)) = box17463_0_gram0_run0 := by decide +kernel

private theorem box17463_0_gram0_run : box17463_0_start.bind (run row17463Orientation.signs 20 0x9041913090a6a9859874914387b1a04140317120431021a8409771b47094a182a062403121303210) = box17463_0_gram0_run0 :=
  box17463_0_gram0_run0_eq

def box17463_0_gram0 : Tree 12 := .close 20 0x9041913090a6a9859874914387b1a04140317120431021a8409771b47094a182a062403121303210
private theorem box17463_0_gram0_checked : box17463_0_gram0.checkToFrom row17463Orientation.signs (fun _ => false) box17463_0_start = true :=
  Tree.checkToFrom_close_eq box17463_0_gram0_run (by decide +kernel)

def box17463_0 : CoherenceTree 12 := .box box17463_0_gram0

theorem box17463_0_checked : box17463_0.withAngles row17463Pattern row17463Orientation.signs row17463Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17463Pattern) (s := row17463Orientation.signs) (cuts := row17463Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box17463_0_gram0)
    box17463_0_start_eq box17463_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
