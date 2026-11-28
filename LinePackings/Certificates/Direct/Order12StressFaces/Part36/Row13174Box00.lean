module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13174 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13174_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13174Pattern row13174Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box13174_0_start : Option (Grid 12) := box13174_0_startRows.map Grid.ofRows
private theorem box13174_0_start_eq : (some (angleStart row13174Pattern row13174Cuts (203787883138514, 205265626766245))) = box13174_0_start := by decide +kernel

private def box13174_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_0_start.bind (run row13174Orientation.signs 18 0x74324321213032104297219792a6a971a271927142712130321042a72197917421303210))).map Grid.toRows)
private def box13174_0_gram0_run0 : Option (Grid 12) := box13174_0_gram0_run0Rows.map Grid.ofRows
private theorem box13174_0_gram0_run0_eq : (box13174_0_start.bind (run row13174Orientation.signs 18 0x74324321213032104297219792a6a971a271927142712130321042a72197917421303210)) = box13174_0_gram0_run0 := by decide +kernel

private theorem box13174_0_gram0_run : box13174_0_start.bind (run row13174Orientation.signs 18 0x74324321213032104297219792a6a971a271927142712130321042a72197917421303210) = box13174_0_gram0_run0 :=
  box13174_0_gram0_run0_eq

def box13174_0_gram0 : Tree 12 := .close 18 0x74324321213032104297219792a6a971a271927142712130321042a72197917421303210
private theorem box13174_0_gram0_checked : box13174_0_gram0.checkToFrom row13174Orientation.signs (fun _ => false) box13174_0_start = true :=
  Tree.checkToFrom_close_eq box13174_0_gram0_run (by decide +kernel)

def box13174_0 : CoherenceTree 12 := .box box13174_0_gram0

theorem box13174_0_checked : box13174_0.withAngles row13174Pattern row13174Orientation.signs row13174Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13174Pattern) (s := row13174Orientation.signs) (cuts := row13174Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box13174_0_gram0)
    box13174_0_start_eq box13174_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
