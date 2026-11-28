module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26298Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26298Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26298 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26298_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26298Pattern row26298Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box26298_0_start : Option (Grid 12) := box26298_0_startRows.map Grid.ofRows
private theorem box26298_0_start_eq : (some (angleStart row26298Pattern row26298Cuts (203787883138514, 205265626766245))) = box26298_0_start := by decide +kernel

private def box26298_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26298_0_start.bind (run row26298Orientation.signs 26 0x41707140703232717031732171402130712032107054217375327032327152312130521032102173327021607320705450437032))).map Grid.toRows)
private def box26298_0_gram0_run0 : Option (Grid 12) := box26298_0_gram0_run0Rows.map Grid.ofRows
private theorem box26298_0_gram0_run0_eq : (box26298_0_start.bind (run row26298Orientation.signs 26 0x41707140703232717031732171402130712032107054217375327032327152312130521032102173327021607320705450437032)) = box26298_0_gram0_run0 := by decide +kernel

private theorem box26298_0_gram0_run : box26298_0_start.bind (run row26298Orientation.signs 26 0x41707140703232717031732171402130712032107054217375327032327152312130521032102173327021607320705450437032) = box26298_0_gram0_run0 :=
  box26298_0_gram0_run0_eq

def box26298_0_gram0 : Tree 12 := .close 26 0x41707140703232717031732171402130712032107054217375327032327152312130521032102173327021607320705450437032
private theorem box26298_0_gram0_checked : box26298_0_gram0.checkToFrom row26298Orientation.signs (fun _ => false) box26298_0_start = true :=
  Tree.checkToFrom_close_eq box26298_0_gram0_run (by decide +kernel)

def box26298_0 : CoherenceTree 12 := .box box26298_0_gram0

theorem box26298_0_checked : box26298_0.withAngles row26298Pattern row26298Orientation.signs row26298Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26298Pattern) (s := row26298Orientation.signs) (cuts := row26298Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box26298_0_gram0)
    box26298_0_start_eq box26298_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
