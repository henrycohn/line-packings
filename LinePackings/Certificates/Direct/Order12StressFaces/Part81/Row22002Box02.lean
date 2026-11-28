module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22002 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22002_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22002Pattern row22002Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box22002_2_start : Option (Grid 12) := box22002_2_startRows.map Grid.ofRows
private theorem box22002_2_start_eq : (some (angleStart row22002Pattern row22002Cuts (206004498580110, 206373934487043))) = box22002_2_start := by decide +kernel

private def box22002_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_2_start.bind (run row22002Orientation.signs 32 0xa273a253539773b57385a5b38753a532321073a9a3b8b3a8b375a25321532130321073a9a3b8b3a8b37521532130321073b973a9a3b8b3a821532130321073b9a3b8b3a82153213073203210b3a9a3b8b3a895b7a597706474909460))).map Grid.toRows)
private def box22002_2_gram0_run0 : Option (Grid 12) := box22002_2_gram0_run0Rows.map Grid.ofRows
private theorem box22002_2_gram0_run0_eq : (box22002_2_start.bind (run row22002Orientation.signs 32 0xa273a253539773b57385a5b38753a532321073a9a3b8b3a8b375a25321532130321073a9a3b8b3a8b37521532130321073b973a9a3b8b3a821532130321073b9a3b8b3a82153213073203210b3a9a3b8b3a895b7a597706474909460)) = box22002_2_gram0_run0 := by decide +kernel

private def box22002_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_2_gram0_run0.bind (run row22002Orientation.signs 14 0xa273a253539773b57385a5b38753a532321073a9a3b8b3a8b375a253))).map Grid.toRows)
private def box22002_2_gram0_run32 : Option (Grid 12) := box22002_2_gram0_run32Rows.map Grid.ofRows
private theorem box22002_2_gram0_run32_eq : (box22002_2_gram0_run0.bind (run row22002Orientation.signs 14 0xa273a253539773b57385a5b38753a532321073a9a3b8b3a8b375a253)) = box22002_2_gram0_run32 := by decide +kernel

private theorem box22002_2_gram0_run : box22002_2_start.bind (run row22002Orientation.signs 46 0xa273a253539773b57385a5b38753a532321073a9a3b8b3a8b375a25321532130321073a9a3b8b3a8b37521532130321073b973a9a3b8b3a821532130321073b9a3b8b3a82153213073203210b3a9a3b8b3a895b7a597706474909460) = box22002_2_gram0_run32 :=
  run_from_eq row22002Orientation.signs 32 14 0xa273a253539773b57385a5b38753a532321073a9a3b8b3a8b375a25321532130321073a9a3b8b3a8b37521532130321073b973a9a3b8b3a821532130321073b9a3b8b3a82153213073203210b3a9a3b8b3a895b7a597706474909460 box22002_2_gram0_run0_eq (box22002_2_gram0_run32_eq)

def box22002_2_gram0 : Tree 12 := .close 46 0xa273a253539773b57385a5b38753a532321073a9a3b8b3a8b375a25321532130321073a9a3b8b3a8b37521532130321073b973a9a3b8b3a821532130321073b9a3b8b3a82153213073203210b3a9a3b8b3a895b7a597706474909460
private theorem box22002_2_gram0_checked : box22002_2_gram0.checkToFrom row22002Orientation.signs (fun _ => false) box22002_2_start = true :=
  Tree.checkToFrom_close_eq box22002_2_gram0_run (by decide +kernel)

def box22002_2 : CoherenceTree 12 := .box box22002_2_gram0

theorem box22002_2_checked : box22002_2.withAngles row22002Pattern row22002Orientation.signs row22002Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22002Pattern) (s := row22002Orientation.signs) (cuts := row22002Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box22002_2_gram0)
    box22002_2_start_eq box22002_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
