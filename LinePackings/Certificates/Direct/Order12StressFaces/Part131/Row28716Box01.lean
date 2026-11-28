module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28716 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28716_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28716Pattern row28716Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box28716_1_start : Option (Grid 12) := box28716_1_startRows.map Grid.ofRows
private theorem box28716_1_start_eq : (some (angleStart row28716Pattern row28716Cuts (206743370393976, 207112806300908))) = box28716_1_start := by decide +kernel

private def box28716_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_1_start.bind (run row28716Orientation.signs 32 0x307170317310739871b4b13297213210b1982197b287b786b26571a452b3b6a386a3a793b763b2635263b653b932b632321063a8739863972197b287b783b2837392709273828291709192718271972176217190321061a8219786a37092769163212190))).map Grid.toRows)
private def box28716_1_gram0_run0 : Option (Grid 12) := box28716_1_gram0_run0Rows.map Grid.ofRows
private theorem box28716_1_gram0_run0_eq : (box28716_1_start.bind (run row28716Orientation.signs 32 0x307170317310739871b4b13297213210b1982197b287b786b26571a452b3b6a386a3a793b763b2635263b653b932b632321063a8739863972197b287b783b2837392709273828291709192718271972176217190321061a8219786a37092769163212190)) = box28716_1_gram0_run0 := by decide +kernel

private def box28716_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_1_gram0_run0.bind (run row28716Orientation.signs 18 0x307170317310739871b4b13297213210b1982197b287b786b26571a452b3b6a386a3a793))).map Grid.toRows)
private def box28716_1_gram0_run32 : Option (Grid 12) := box28716_1_gram0_run32Rows.map Grid.ofRows
private theorem box28716_1_gram0_run32_eq : (box28716_1_gram0_run0.bind (run row28716Orientation.signs 18 0x307170317310739871b4b13297213210b1982197b287b786b26571a452b3b6a386a3a793)) = box28716_1_gram0_run32 := by decide +kernel

private theorem box28716_1_gram0_run : box28716_1_start.bind (run row28716Orientation.signs 50 0x307170317310739871b4b13297213210b1982197b287b786b26571a452b3b6a386a3a793b763b2635263b653b932b632321063a8739863972197b287b783b2837392709273828291709192718271972176217190321061a8219786a37092769163212190) = box28716_1_gram0_run32 :=
  run_from_eq row28716Orientation.signs 32 18 0x307170317310739871b4b13297213210b1982197b287b786b26571a452b3b6a386a3a793b763b2635263b653b932b632321063a8739863972197b287b783b2837392709273828291709192718271972176217190321061a8219786a37092769163212190 box28716_1_gram0_run0_eq (box28716_1_gram0_run32_eq)

def box28716_1_gram0 : Tree 12 := .close 50 0x307170317310739871b4b13297213210b1982197b287b786b26571a452b3b6a386a3a793b763b2635263b653b932b632321063a8739863972197b287b783b2837392709273828291709192718271972176217190321061a8219786a37092769163212190
private theorem box28716_1_gram0_checked : box28716_1_gram0.checkToFrom row28716Orientation.signs (fun _ => false) box28716_1_start = true :=
  Tree.checkToFrom_close_eq box28716_1_gram0_run (by decide +kernel)

def box28716_1 : CoherenceTree 12 := .box box28716_1_gram0

theorem box28716_1_checked : box28716_1.withAngles row28716Pattern row28716Orientation.signs row28716Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28716Pattern) (s := row28716Orientation.signs) (cuts := row28716Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box28716_1_gram0)
    box28716_1_start_eq box28716_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
