module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21909_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21909Pattern row21909Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box21909_7_start : Option (Grid 12) := box21909_7_startRows.map Grid.ofRows
private theorem box21909_7_start_eq : (some (angleStart row21909Pattern row21909Cuts (206743370393976, 207112806300908))) = box21909_7_start := by decide +kernel

private def box21909_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_7_start.bind (run row21909Orientation.signs 32 0xb190912092b696749762b052b29196b02190921092b6b052b291b2a992b6967421537691b091978198719761b261619021309210321096b4978392838253215396b1ba91b49121303210738591b461b4b094a164b49153719831b0315021619021303210738596b491b461b421539743b49143917351914021303210))).map Grid.toRows)
private def box21909_7_gram0_run0 : Option (Grid 12) := box21909_7_gram0_run0Rows.map Grid.ofRows
private theorem box21909_7_gram0_run0_eq : (box21909_7_start.bind (run row21909Orientation.signs 32 0xb190912092b696749762b052b29196b02190921092b6b052b291b2a992b6967421537691b091978198719761b261619021309210321096b4978392838253215396b1ba91b49121303210738591b461b4b094a164b49153719831b0315021619021303210738596b491b461b421539743b49143917351914021303210)) = box21909_7_gram0_run0 := by decide +kernel

private def box21909_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_7_gram0_run0.bind (run row21909Orientation.signs 30 0xb190912092b696749762b052b29196b02190921092b6b052b291b2a992b6967421537691b091978198719761b261619021309210321096b497839283))).map Grid.toRows)
private def box21909_7_gram0_run32 : Option (Grid 12) := box21909_7_gram0_run32Rows.map Grid.ofRows
private theorem box21909_7_gram0_run32_eq : (box21909_7_gram0_run0.bind (run row21909Orientation.signs 30 0xb190912092b696749762b052b29196b02190921092b6b052b291b2a992b6967421537691b091978198719761b261619021309210321096b497839283)) = box21909_7_gram0_run32 := by decide +kernel

private theorem box21909_7_gram0_run : box21909_7_start.bind (run row21909Orientation.signs 62 0xb190912092b696749762b052b29196b02190921092b6b052b291b2a992b6967421537691b091978198719761b261619021309210321096b4978392838253215396b1ba91b49121303210738591b461b4b094a164b49153719831b0315021619021303210738596b491b461b421539743b49143917351914021303210) = box21909_7_gram0_run32 :=
  run_from_eq row21909Orientation.signs 32 30 0xb190912092b696749762b052b29196b02190921092b6b052b291b2a992b6967421537691b091978198719761b261619021309210321096b4978392838253215396b1ba91b49121303210738591b461b4b094a164b49153719831b0315021619021303210738596b491b461b421539743b49143917351914021303210 box21909_7_gram0_run0_eq (box21909_7_gram0_run32_eq)

def box21909_7_gram0 : Tree 12 := .close 62 0xb190912092b696749762b052b29196b02190921092b6b052b291b2a992b6967421537691b091978198719761b261619021309210321096b4978392838253215396b1ba91b49121303210738591b461b4b094a164b49153719831b0315021619021303210738596b491b461b421539743b49143917351914021303210
private theorem box21909_7_gram0_checked : box21909_7_gram0.checkToFrom row21909Orientation.signs (fun _ => false) box21909_7_start = true :=
  Tree.checkToFrom_close_eq box21909_7_gram0_run (by decide +kernel)

def box21909_7 : CoherenceTree 12 := .box box21909_7_gram0

theorem box21909_7_checked : box21909_7.withAngles row21909Pattern row21909Orientation.signs row21909Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21909Pattern) (s := row21909Orientation.signs) (cuts := row21909Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21909_7_gram0)
    box21909_7_start_eq box21909_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
