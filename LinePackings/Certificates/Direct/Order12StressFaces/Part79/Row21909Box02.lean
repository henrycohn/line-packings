module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21909 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21909_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21909Pattern row21909Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box21909_2_start : Option (Grid 12) := box21909_2_startRows.map Grid.ofRows
private theorem box21909_2_start_eq : (some (angleStart row21909Pattern row21909Cuts (204896190859312, 205265626766245))) = box21909_2_start := by decide +kernel

private def box21909_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_2_start.bind (run row21909Orientation.signs 32 0xb190912092b6b094b05296b0b460b2a992b6b052b2a992b696b4b261ba216190b46021309210321096b491b4b094a1642153b052b251b46092302130321061b4b0942153b052b251b46021303210b0942153b052b4915371b25121303210738591b42153b491b03150212130321021539143964021303210))).map Grid.toRows)
private def box21909_2_gram0_run0 : Option (Grid 12) := box21909_2_gram0_run0Rows.map Grid.ofRows
private theorem box21909_2_gram0_run0_eq : (box21909_2_start.bind (run row21909Orientation.signs 32 0xb190912092b6b094b05296b0b460b2a992b6b052b2a992b696b4b261ba216190b46021309210321096b491b4b094a1642153b052b251b46092302130321061b4b0942153b052b251b46021303210b0942153b052b4915371b25121303210738591b42153b491b03150212130321021539143964021303210)) = box21909_2_gram0_run0 := by decide +kernel

private def box21909_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_2_gram0_run0.bind (run row21909Orientation.signs 28 0xb190912092b6b094b05296b0b460b2a992b6b052b2a992b696b4b261ba216190b46021309210321096b491b4b094a1642153b052b251b460))).map Grid.toRows)
private def box21909_2_gram0_run32 : Option (Grid 12) := box21909_2_gram0_run32Rows.map Grid.ofRows
private theorem box21909_2_gram0_run32_eq : (box21909_2_gram0_run0.bind (run row21909Orientation.signs 28 0xb190912092b6b094b05296b0b460b2a992b6b052b2a992b696b4b261ba216190b46021309210321096b491b4b094a1642153b052b251b460)) = box21909_2_gram0_run32 := by decide +kernel

private theorem box21909_2_gram0_run : box21909_2_start.bind (run row21909Orientation.signs 60 0xb190912092b6b094b05296b0b460b2a992b6b052b2a992b696b4b261ba216190b46021309210321096b491b4b094a1642153b052b251b46092302130321061b4b0942153b052b251b46021303210b0942153b052b4915371b25121303210738591b42153b491b03150212130321021539143964021303210) = box21909_2_gram0_run32 :=
  run_from_eq row21909Orientation.signs 32 28 0xb190912092b6b094b05296b0b460b2a992b6b052b2a992b696b4b261ba216190b46021309210321096b491b4b094a1642153b052b251b46092302130321061b4b0942153b052b251b46021303210b0942153b052b4915371b25121303210738591b42153b491b03150212130321021539143964021303210 box21909_2_gram0_run0_eq (box21909_2_gram0_run32_eq)

def box21909_2_gram0 : Tree 12 := .close 60 0xb190912092b6b094b05296b0b460b2a992b6b052b2a992b696b4b261ba216190b46021309210321096b491b4b094a1642153b052b251b46092302130321061b4b0942153b052b251b46021303210b0942153b052b4915371b25121303210738591b42153b491b03150212130321021539143964021303210
private theorem box21909_2_gram0_checked : box21909_2_gram0.checkToFrom row21909Orientation.signs (fun _ => false) box21909_2_start = true :=
  Tree.checkToFrom_close_eq box21909_2_gram0_run (by decide +kernel)

def box21909_2 : CoherenceTree 12 := .box box21909_2_gram0

theorem box21909_2_checked : box21909_2.withAngles row21909Pattern row21909Orientation.signs row21909Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21909Pattern) (s := row21909Orientation.signs) (cuts := row21909Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box21909_2_gram0)
    box21909_2_start_eq box21909_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
