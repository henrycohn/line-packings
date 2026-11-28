module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21909_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21909Pattern row21909Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box21909_8_start : Option (Grid 12) := box21909_8_startRows.map Grid.ofRows
private theorem box21909_8_start_eq : (some (angleStart row21909Pattern row21909Cuts (207112806300908, 207482242207841))) = box21909_8_start := by decide +kernel

private def box21909_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_8_start.bind (run row21909Orientation.signs 32 0xb190912092b6967421539762b052b29196b021909210321092b62153b052b291b261619021909210321092b6967492837691b09197819871537197612130321096b491b461b4b094b254978382532153b052b491b2619831543150315021619021303210738596b491b497642153b491439153717351914021303210))).map Grid.toRows)
private def box21909_8_gram0_run0 : Option (Grid 12) := box21909_8_gram0_run0Rows.map Grid.ofRows
private theorem box21909_8_gram0_run0_eq : (box21909_8_start.bind (run row21909Orientation.signs 32 0xb190912092b6967421539762b052b29196b021909210321092b62153b052b291b261619021909210321092b6967492837691b09197819871537197612130321096b491b461b4b094b254978382532153b052b491b2619831543150315021619021303210738596b491b497642153b491439153717351914021303210)) = box21909_8_gram0_run0 := by decide +kernel

private def box21909_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_8_gram0_run0.bind (run row21909Orientation.signs 30 0xb190912092b6967421539762b052b29196b021909210321092b62153b052b291b261619021909210321092b6967492837691b0919781987153719761))).map Grid.toRows)
private def box21909_8_gram0_run32 : Option (Grid 12) := box21909_8_gram0_run32Rows.map Grid.ofRows
private theorem box21909_8_gram0_run32_eq : (box21909_8_gram0_run0.bind (run row21909Orientation.signs 30 0xb190912092b6967421539762b052b29196b021909210321092b62153b052b291b261619021909210321092b6967492837691b0919781987153719761)) = box21909_8_gram0_run32 := by decide +kernel

private theorem box21909_8_gram0_run : box21909_8_start.bind (run row21909Orientation.signs 62 0xb190912092b6967421539762b052b29196b021909210321092b62153b052b291b261619021909210321092b6967492837691b09197819871537197612130321096b491b461b4b094b254978382532153b052b491b2619831543150315021619021303210738596b491b497642153b491439153717351914021303210) = box21909_8_gram0_run32 :=
  run_from_eq row21909Orientation.signs 32 30 0xb190912092b6967421539762b052b29196b021909210321092b62153b052b291b261619021909210321092b6967492837691b09197819871537197612130321096b491b461b4b094b254978382532153b052b491b2619831543150315021619021303210738596b491b497642153b491439153717351914021303210 box21909_8_gram0_run0_eq (box21909_8_gram0_run32_eq)

def box21909_8_gram0 : Tree 12 := .close 62 0xb190912092b6967421539762b052b29196b021909210321092b62153b052b291b261619021909210321092b6967492837691b09197819871537197612130321096b491b461b4b094b254978382532153b052b491b2619831543150315021619021303210738596b491b497642153b491439153717351914021303210
private theorem box21909_8_gram0_checked : box21909_8_gram0.checkToFrom row21909Orientation.signs (fun _ => false) box21909_8_start = true :=
  Tree.checkToFrom_close_eq box21909_8_gram0_run (by decide +kernel)

def box21909_8 : CoherenceTree 12 := .box box21909_8_gram0

theorem box21909_8_checked : box21909_8.withAngles row21909Pattern row21909Orientation.signs row21909Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21909Pattern) (s := row21909Orientation.signs) (cuts := row21909Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21909_8_gram0)
    box21909_8_start_eq box21909_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
