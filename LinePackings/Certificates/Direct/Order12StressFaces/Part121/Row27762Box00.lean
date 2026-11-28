module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27762 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27762_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27762Pattern row27762Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box27762_0_start : Option (Grid 12) := box27762_0_startRows.map Grid.ofRows
private theorem box27762_0_start_eq : (some (angleStart row27762Pattern row27762Cuts (203787883138514, 205265626766245))) = box27762_0_start := by decide +kernel

private def box27762_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_0_start.bind (run row27762Orientation.signs 18 0x312032baa3b521a552b3b253a38252a1a281a27121303210a2872187b39587a121303210))).map Grid.toRows)
private def box27762_0_gram0_run0 : Option (Grid 12) := box27762_0_gram0_run0Rows.map Grid.ofRows
private theorem box27762_0_gram0_run0_eq : (box27762_0_start.bind (run row27762Orientation.signs 18 0x312032baa3b521a552b3b253a38252a1a281a27121303210a2872187b39587a121303210)) = box27762_0_gram0_run0 := by decide +kernel

private theorem box27762_0_gram0_run : box27762_0_start.bind (run row27762Orientation.signs 18 0x312032baa3b521a552b3b253a38252a1a281a27121303210a2872187b39587a121303210) = box27762_0_gram0_run0 :=
  box27762_0_gram0_run0_eq

def box27762_0_gram0 : Tree 12 := .close 18 0x312032baa3b521a552b3b253a38252a1a281a27121303210a2872187b39587a121303210
private theorem box27762_0_gram0_checked : box27762_0_gram0.checkToFrom row27762Orientation.signs (fun _ => false) box27762_0_start = true :=
  Tree.checkToFrom_close_eq box27762_0_gram0_run (by decide +kernel)

def box27762_0 : CoherenceTree 12 := .box box27762_0_gram0

theorem box27762_0_checked : box27762_0.withAngles row27762Pattern row27762Orientation.signs row27762Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27762Pattern) (s := row27762Orientation.signs) (cuts := row27762Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box27762_0_gram0)
    box27762_0_start_eq box27762_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
