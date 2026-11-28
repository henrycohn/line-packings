module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28709 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28709_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28709Pattern row28709Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box28709_2_start : Option (Grid 12) := box28709_2_startRows.map Grid.ofRows
private theorem box28709_2_start_eq : (some (angleStart row28709Pattern row28709Cuts (206743370393976, 207482242207841))) = box28709_2_start := by decide +kernel

private def box28709_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_2_start.bind (run row28709Orientation.signs 31 0x86a997b8b9a8b7947194a6b3ba40b398b051b198b9a85043ba4054b3b653b04343a9409194a0b0a8b398b091409194a086b9b9a8b198b9a34391409194a0))).map Grid.toRows)
private def box28709_2_gram0_run0 : Option (Grid 12) := box28709_2_gram0_run0Rows.map Grid.ofRows
private theorem box28709_2_gram0_run0_eq : (box28709_2_start.bind (run row28709Orientation.signs 31 0x86a997b8b9a8b7947194a6b3ba40b398b051b198b9a85043ba4054b3b653b04343a9409194a0b0a8b398b091409194a086b9b9a8b198b9a34391409194a0)) = box28709_2_gram0_run0 := by decide +kernel

private theorem box28709_2_gram0_run : box28709_2_start.bind (run row28709Orientation.signs 31 0x86a997b8b9a8b7947194a6b3ba40b398b051b198b9a85043ba4054b3b653b04343a9409194a0b0a8b398b091409194a086b9b9a8b198b9a34391409194a0) = box28709_2_gram0_run0 :=
  box28709_2_gram0_run0_eq

private def box28709_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_2_gram0_run0 0 0 1 10 (168174823601824) false).map Grid.toRows)
private def box28709_2_gram0_left : Option (Grid 12) := box28709_2_gram0_leftRows.map Grid.ofRows
private theorem box28709_2_gram0_left_eq : splitChild? row28709Orientation.signs box28709_2_gram0_run0 0 0 1 10 (168174823601824) false = box28709_2_gram0_left := by decide +kernel

private def box28709_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_2_gram0_run0 0 0 1 10 (168174823601824) true).map Grid.toRows)
private def box28709_2_gram0_right : Option (Grid 12) := box28709_2_gram0_rightRows.map Grid.ofRows
private theorem box28709_2_gram0_right_eq : splitChild? row28709Orientation.signs box28709_2_gram0_run0 0 0 1 10 (168174823601824) true = box28709_2_gram0_right := by decide +kernel

private def box28709_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_2_gram0_left.bind (run row28709Orientation.signs 32 0x9460643063a943a960a9a6976497a79490436072706243917091409164b094a0762043a960a997b876b8b7a8b6a86497a7947194a6b391a39083a143904360727062439170914091a781803194a0ba40762086a960a997b876b8b7a8b0a8b39871947094a6b391a381a380a3b653b04343a1a781a031))).map Grid.toRows)
private def box28709_2_gram1_run0 : Option (Grid 12) := box28709_2_gram1_run0Rows.map Grid.ofRows
private theorem box28709_2_gram1_run0_eq : (box28709_2_gram0_left.bind (run row28709Orientation.signs 32 0x9460643063a943a960a9a6976497a79490436072706243917091409164b094a0762043a960a997b876b8b7a8b6a86497a7947194a6b391a39083a143904360727062439170914091a781803194a0ba40762086a960a997b876b8b7a8b0a8b39871947094a6b391a381a380a3b653b04343a1a781a031)) = box28709_2_gram1_run0 := by decide +kernel

private def box28709_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_2_gram1_run0.bind (run row28709Orientation.signs 27 0x9460643063a943a960a9a6976497a79490436072706243917091409164b094a0762043a960a997b876b8b7a8b6a86497a7947194a6b3))).map Grid.toRows)
private def box28709_2_gram1_run32 : Option (Grid 12) := box28709_2_gram1_run32Rows.map Grid.ofRows
private theorem box28709_2_gram1_run32_eq : (box28709_2_gram1_run0.bind (run row28709Orientation.signs 27 0x9460643063a943a960a9a6976497a79490436072706243917091409164b094a0762043a960a997b876b8b7a8b6a86497a7947194a6b3)) = box28709_2_gram1_run32 := by decide +kernel

private theorem box28709_2_gram1_run : box28709_2_gram0_left.bind (run row28709Orientation.signs 59 0x9460643063a943a960a9a6976497a79490436072706243917091409164b094a0762043a960a997b876b8b7a8b6a86497a7947194a6b391a39083a143904360727062439170914091a781803194a0ba40762086a960a997b876b8b7a8b0a8b39871947094a6b391a381a380a3b653b04343a1a781a031) = box28709_2_gram1_run32 :=
  run_from_eq row28709Orientation.signs 32 27 0x9460643063a943a960a9a6976497a79490436072706243917091409164b094a0762043a960a997b876b8b7a8b6a86497a7947194a6b391a39083a143904360727062439170914091a781803194a0ba40762086a960a997b876b8b7a8b0a8b39871947094a6b391a381a380a3b653b04343a1a781a031 box28709_2_gram1_run0_eq (box28709_2_gram1_run32_eq)

def box28709_2_gram1 : Tree 12 := .close 59 0x9460643063a943a960a9a6976497a79490436072706243917091409164b094a0762043a960a997b876b8b7a8b6a86497a7947194a6b391a39083a143904360727062439170914091a781803194a0ba40762086a960a997b876b8b7a8b0a8b39871947094a6b391a381a380a3b653b04343a1a781a031
private theorem box28709_2_gram1_checked : box28709_2_gram1.checkToFrom row28709Orientation.signs (fun _ => false) box28709_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box28709_2_gram1_run (by decide +kernel)

private def box28709_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_2_gram0_right.bind (run row28709Orientation.signs 32 0x94606430649760727062762076947094609464b343a96497607294a0762060a997b876b8b7a8709490836072439170914091a7819781803194a076b8b794719491a381a3b653a031))).map Grid.toRows)
private def box28709_2_gram2_run0 : Option (Grid 12) := box28709_2_gram2_run0Rows.map Grid.ofRows
private theorem box28709_2_gram2_run0_eq : (box28709_2_gram0_right.bind (run row28709Orientation.signs 32 0x94606430649760727062762076947094609464b343a96497607294a0762060a997b876b8b7a8709490836072439170914091a7819781803194a076b8b794719491a381a3b653a031)) = box28709_2_gram2_run0 := by decide +kernel

private def box28709_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_2_gram2_run0.bind (run row28709Orientation.signs 4 0x9460643064976072))).map Grid.toRows)
private def box28709_2_gram2_run32 : Option (Grid 12) := box28709_2_gram2_run32Rows.map Grid.ofRows
private theorem box28709_2_gram2_run32_eq : (box28709_2_gram2_run0.bind (run row28709Orientation.signs 4 0x9460643064976072)) = box28709_2_gram2_run32 := by decide +kernel

private theorem box28709_2_gram2_run : box28709_2_gram0_right.bind (run row28709Orientation.signs 36 0x94606430649760727062762076947094609464b343a96497607294a0762060a997b876b8b7a8709490836072439170914091a7819781803194a076b8b794719491a381a3b653a031) = box28709_2_gram2_run32 :=
  run_from_eq row28709Orientation.signs 32 4 0x94606430649760727062762076947094609464b343a96497607294a0762060a997b876b8b7a8709490836072439170914091a7819781803194a076b8b794719491a381a3b653a031 box28709_2_gram2_run0_eq (box28709_2_gram2_run32_eq)

def box28709_2_gram2 : Tree 12 := .close 36 0x94606430649760727062762076947094609464b343a96497607294a0762060a997b876b8b7a8709490836072439170914091a7819781803194a076b8b794719491a381a3b653a031
private theorem box28709_2_gram2_checked : box28709_2_gram2.checkToFrom row28709Orientation.signs (fun _ => false) box28709_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box28709_2_gram2_run (by decide +kernel)

def box28709_2_gram0 : Tree 12 := .split 31 0x86a997b8b9a8b7947194a6b3ba40b398b051b198b9a85043ba4054b3b653b04343a9409194a0b0a8b398b091409194a086b9b9a8b198b9a34391409194a0 1 10 (168174823601824) box28709_2_gram1 box28709_2_gram2
private theorem box28709_2_gram0_checked : box28709_2_gram0.checkToFrom row28709Orientation.signs (fun _ => false) box28709_2_start = true :=
  Tree.checkToFrom_split_eq box28709_2_gram0_run box28709_2_gram0_left_eq box28709_2_gram0_right_eq box28709_2_gram1_checked box28709_2_gram2_checked

def box28709_2 : CoherenceTree 12 := .box box28709_2_gram0

theorem box28709_2_checked : box28709_2.withAngles row28709Pattern row28709Orientation.signs row28709Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28709Pattern) (s := row28709Orientation.signs) (cuts := row28709Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box28709_2_gram0)
    box28709_2_start_eq box28709_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
