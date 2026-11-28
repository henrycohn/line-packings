module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27061_0_start : Option (Grid 12) := box27061_0_startRows.map Grid.ofRows
private theorem box27061_0_start_eq : (some (angleStart row27061Pattern row27061Cuts (203787883138514, 204157319045446))) = box27061_0_start := by decide +kernel

private def box27061_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_0_start.bind (run row27061Orientation.signs 32 0xa092a062926190619641602121306120a28792a39043928182613261603161203210a287826160312160612060316120869160316120603161206031612060316120603192406120869484a3a043a89190416031))).map Grid.toRows)
private def box27061_0_gram0_run0 : Option (Grid 12) := box27061_0_gram0_run0Rows.map Grid.ofRows
private theorem box27061_0_gram0_run0_eq : (box27061_0_start.bind (run row27061Orientation.signs 32 0xa092a062926190619641602121306120a28792a39043928182613261603161203210a287826160312160612060316120869160316120603161206031612060316120603192406120869484a3a043a89190416031)) = box27061_0_gram0_run0 := by decide +kernel

private def box27061_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_0_gram0_run0.bind (run row27061Orientation.signs 10 0xa092a062926190619641602121306120a28792a3))).map Grid.toRows)
private def box27061_0_gram0_run32 : Option (Grid 12) := box27061_0_gram0_run32Rows.map Grid.ofRows
private theorem box27061_0_gram0_run32_eq : (box27061_0_gram0_run0.bind (run row27061Orientation.signs 10 0xa092a062926190619641602121306120a28792a3)) = box27061_0_gram0_run32 := by decide +kernel

private theorem box27061_0_gram0_run : box27061_0_start.bind (run row27061Orientation.signs 42 0xa092a062926190619641602121306120a28792a39043928182613261603161203210a287826160312160612060316120869160316120603161206031612060316120603192406120869484a3a043a89190416031) = box27061_0_gram0_run32 :=
  run_from_eq row27061Orientation.signs 32 10 0xa092a062926190619641602121306120a28792a39043928182613261603161203210a287826160312160612060316120869160316120603161206031612060316120603192406120869484a3a043a89190416031 box27061_0_gram0_run0_eq (box27061_0_gram0_run32_eq)

def box27061_0_gram0 : Tree 12 := .close 42 0xa092a062926190619641602121306120a28792a39043928182613261603161203210a287826160312160612060316120869160316120603161206031612060316120603192406120869484a3a043a89190416031
private theorem box27061_0_gram0_checked : box27061_0_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_0_start = true :=
  Tree.checkToFrom_close_eq box27061_0_gram0_run (by decide +kernel)

def box27061_0 : CoherenceTree 12 := .box box27061_0_gram0

theorem box27061_0_checked : box27061_0.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27061_0_gram0)
    box27061_0_start_eq box27061_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
