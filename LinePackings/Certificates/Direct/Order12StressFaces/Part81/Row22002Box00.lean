module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22002 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22002_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22002Pattern row22002Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box22002_0_start : Option (Grid 12) := box22002_0_startRows.map Grid.ofRows
private theorem box22002_0_start_eq : (some (angleStart row22002Pattern row22002Cuts (203787883138514, 205265626766245))) = box22002_0_start := by decide +kernel

private def box22002_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_0_start.bind (run row22002Orientation.signs 14 0x4096948585949083985398549583805154975094985495b754819460))).map Grid.toRows)
private def box22002_0_gram0_run0 : Option (Grid 12) := box22002_0_gram0_run0Rows.map Grid.ofRows
private theorem box22002_0_gram0_run0_eq : (box22002_0_start.bind (run row22002Orientation.signs 14 0x4096948585949083985398549583805154975094985495b754819460)) = box22002_0_gram0_run0 := by decide +kernel

private theorem box22002_0_gram0_run : box22002_0_start.bind (run row22002Orientation.signs 14 0x4096948585949083985398549583805154975094985495b754819460) = box22002_0_gram0_run0 :=
  box22002_0_gram0_run0_eq

def box22002_0_gram0 : Tree 12 := .close 14 0x4096948585949083985398549583805154975094985495b754819460
private theorem box22002_0_gram0_checked : box22002_0_gram0.checkToFrom row22002Orientation.signs (fun _ => false) box22002_0_start = true :=
  Tree.checkToFrom_close_eq box22002_0_gram0_run (by decide +kernel)

def box22002_0 : CoherenceTree 12 := .box box22002_0_gram0

theorem box22002_0_checked : box22002_0.withAngles row22002Pattern row22002Orientation.signs row22002Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22002Pattern) (s := row22002Orientation.signs) (cuts := row22002Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box22002_0_gram0)
    box22002_0_start_eq box22002_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
