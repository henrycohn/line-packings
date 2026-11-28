module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22006 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22006_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22006Pattern row22006Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box22006_0_start : Option (Grid 12) := box22006_0_startRows.map Grid.ofRows
private theorem box22006_0_start_eq : (some (angleStart row22006Pattern row22006Cuts (203787883138514, 204526754952379))) = box22006_0_start := by decide +kernel

private def box22006_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_0_start.bind (run row22006Orientation.signs 30 0xa18771a4a182a142a1908270a86021303210a09742767185a094a67471832153a0727042805150212130321074a97385706421537490946021303210))).map Grid.toRows)
private def box22006_0_gram0_run0 : Option (Grid 12) := box22006_0_gram0_run0Rows.map Grid.ofRows
private theorem box22006_0_gram0_run0_eq : (box22006_0_start.bind (run row22006Orientation.signs 30 0xa18771a4a182a142a1908270a86021303210a09742767185a094a67471832153a0727042805150212130321074a97385706421537490946021303210)) = box22006_0_gram0_run0 := by decide +kernel

private theorem box22006_0_gram0_run : box22006_0_start.bind (run row22006Orientation.signs 30 0xa18771a4a182a142a1908270a86021303210a09742767185a094a67471832153a0727042805150212130321074a97385706421537490946021303210) = box22006_0_gram0_run0 :=
  box22006_0_gram0_run0_eq

def box22006_0_gram0 : Tree 12 := .close 30 0xa18771a4a182a142a1908270a86021303210a09742767185a094a67471832153a0727042805150212130321074a97385706421537490946021303210
private theorem box22006_0_gram0_checked : box22006_0_gram0.checkToFrom row22006Orientation.signs (fun _ => false) box22006_0_start = true :=
  Tree.checkToFrom_close_eq box22006_0_gram0_run (by decide +kernel)

def box22006_0 : CoherenceTree 12 := .box box22006_0_gram0

theorem box22006_0_checked : box22006_0.withAngles row22006Pattern row22006Orientation.signs row22006Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22006Pattern) (s := row22006Orientation.signs) (cuts := row22006Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box22006_0_gram0)
    box22006_0_start_eq box22006_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
