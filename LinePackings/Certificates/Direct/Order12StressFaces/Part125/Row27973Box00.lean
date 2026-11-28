module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box27973_0_start : Option (Grid 12) := box27973_0_startRows.map Grid.ofRows
private theorem box27973_0_start_eq : (some (angleStart row27973Pattern row27973Cuts (203787883138514, 204526754952379))) = box27973_0_start := by decide +kernel

private def box27973_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_0_start.bind (run row27973Orientation.signs 32 0x3210325421545263524353414321213032102154526352412130321021545263534143603240213032106042403143602160613021303210604240314360213032106042403143818451436085ba6042))).map Grid.toRows)
private def box27973_0_gram0_run0 : Option (Grid 12) := box27973_0_gram0_run0Rows.map Grid.ofRows
private theorem box27973_0_gram0_run0_eq : (box27973_0_start.bind (run row27973Orientation.signs 32 0x3210325421545263524353414321213032102154526352412130321021545263534143603240213032106042403143602160613021303210604240314360213032106042403143818451436085ba6042)) = box27973_0_gram0_run0 := by decide +kernel

private def box27973_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_0_gram0_run0.bind (run row27973Orientation.signs 8 0x32103254215452635243534143212130))).map Grid.toRows)
private def box27973_0_gram0_run32 : Option (Grid 12) := box27973_0_gram0_run32Rows.map Grid.ofRows
private theorem box27973_0_gram0_run32_eq : (box27973_0_gram0_run0.bind (run row27973Orientation.signs 8 0x32103254215452635243534143212130)) = box27973_0_gram0_run32 := by decide +kernel

private theorem box27973_0_gram0_run : box27973_0_start.bind (run row27973Orientation.signs 40 0x3210325421545263524353414321213032102154526352412130321021545263534143603240213032106042403143602160613021303210604240314360213032106042403143818451436085ba6042) = box27973_0_gram0_run32 :=
  run_from_eq row27973Orientation.signs 32 8 0x3210325421545263524353414321213032102154526352412130321021545263534143603240213032106042403143602160613021303210604240314360213032106042403143818451436085ba6042 box27973_0_gram0_run0_eq (box27973_0_gram0_run32_eq)

def box27973_0_gram0 : Tree 12 := .close 40 0x3210325421545263524353414321213032102154526352412130321021545263534143603240213032106042403143602160613021303210604240314360213032106042403143818451436085ba6042
private theorem box27973_0_gram0_checked : box27973_0_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_0_start = true :=
  Tree.checkToFrom_close_eq box27973_0_gram0_run (by decide +kernel)

def box27973_0 : CoherenceTree 12 := .box box27973_0_gram0

theorem box27973_0_checked : box27973_0.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box27973_0_gram0)
    box27973_0_start_eq box27973_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
