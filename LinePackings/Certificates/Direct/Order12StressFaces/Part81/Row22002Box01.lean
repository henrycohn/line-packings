module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22002 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22002_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22002Pattern row22002Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box22002_1_start : Option (Grid 12) := box22002_1_startRows.map Grid.ofRows
private theorem box22002_1_start_eq : (some (angleStart row22002Pattern row22002Cuts (205265626766245, 206004498580110))) = box22002_1_start := by decide +kernel

private def box22002_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_1_start.bind (run row22002Orientation.signs 32 0x5042543254314231503150212130321053b743a7b397a39773b574957385b37575b39583b753875321532130321073a9a3b8b3a8b37598b321532130321073a9a3b8b3a8b37521532130321073b973a9a3b8b3a873b9a3b8b3a87320b3a9a3b8b3a895b770642153548132517490946021303210))).map Grid.toRows)
private def box22002_1_gram0_run0 : Option (Grid 12) := box22002_1_gram0_run0Rows.map Grid.ofRows
private theorem box22002_1_gram0_run0_eq : (box22002_1_start.bind (run row22002Orientation.signs 32 0x5042543254314231503150212130321053b743a7b397a39773b574957385b37575b39583b753875321532130321073a9a3b8b3a8b37598b321532130321073a9a3b8b3a8b37521532130321073b973a9a3b8b3a873b9a3b8b3a87320b3a9a3b8b3a895b770642153548132517490946021303210)) = box22002_1_gram0_run0 := by decide +kernel

private def box22002_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_1_gram0_run0.bind (run row22002Orientation.signs 26 0x5042543254314231503150212130321053b743a7b397a39773b574957385b37575b39583b753875321532130321073a9a3b8b3a8))).map Grid.toRows)
private def box22002_1_gram0_run32 : Option (Grid 12) := box22002_1_gram0_run32Rows.map Grid.ofRows
private theorem box22002_1_gram0_run32_eq : (box22002_1_gram0_run0.bind (run row22002Orientation.signs 26 0x5042543254314231503150212130321053b743a7b397a39773b574957385b37575b39583b753875321532130321073a9a3b8b3a8)) = box22002_1_gram0_run32 := by decide +kernel

private theorem box22002_1_gram0_run : box22002_1_start.bind (run row22002Orientation.signs 58 0x5042543254314231503150212130321053b743a7b397a39773b574957385b37575b39583b753875321532130321073a9a3b8b3a8b37598b321532130321073a9a3b8b3a8b37521532130321073b973a9a3b8b3a873b9a3b8b3a87320b3a9a3b8b3a895b770642153548132517490946021303210) = box22002_1_gram0_run32 :=
  run_from_eq row22002Orientation.signs 32 26 0x5042543254314231503150212130321053b743a7b397a39773b574957385b37575b39583b753875321532130321073a9a3b8b3a8b37598b321532130321073a9a3b8b3a8b37521532130321073b973a9a3b8b3a873b9a3b8b3a87320b3a9a3b8b3a895b770642153548132517490946021303210 box22002_1_gram0_run0_eq (box22002_1_gram0_run32_eq)

def box22002_1_gram0 : Tree 12 := .close 58 0x5042543254314231503150212130321053b743a7b397a39773b574957385b37575b39583b753875321532130321073a9a3b8b3a8b37598b321532130321073a9a3b8b3a8b37521532130321073b973a9a3b8b3a873b9a3b8b3a87320b3a9a3b8b3a895b770642153548132517490946021303210
private theorem box22002_1_gram0_checked : box22002_1_gram0.checkToFrom row22002Orientation.signs (fun _ => false) box22002_1_start = true :=
  Tree.checkToFrom_close_eq box22002_1_gram0_run (by decide +kernel)

def box22002_1 : CoherenceTree 12 := .box box22002_1_gram0

theorem box22002_1_checked : box22002_1.withAngles row22002Pattern row22002Orientation.signs row22002Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22002Pattern) (s := row22002Orientation.signs) (cuts := row22002Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box22002_1_gram0)
    box22002_1_start_eq box22002_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
