module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21892 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21892_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21892Pattern row21892Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box21892_0_start : Option (Grid 12) := box21892_0_startRows.map Grid.ofRows
private theorem box21892_0_start_eq : (some (angleStart row21892Pattern row21892Cuts (203787883138514, 204526754952379))) = box21892_0_start := by decide +kernel

private def box21892_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_0_start.bind (run row21892Orientation.signs 32 0x31b991b8b198b1a581b3b573917373b1b78173b8b198a186b1a581b3b5739173b75375326190321073b8b198b1a5b5739173b75321532130321073b891759573b75321532130321095ba73b8a186b573b753b15321537351))).map Grid.toRows)
private def box21892_0_gram0_run0 : Option (Grid 12) := box21892_0_gram0_run0Rows.map Grid.ofRows
private theorem box21892_0_gram0_run0_eq : (box21892_0_start.bind (run row21892Orientation.signs 32 0x31b991b8b198b1a581b3b573917373b1b78173b8b198a186b1a581b3b5739173b75375326190321073b8b198b1a5b5739173b75321532130321073b891759573b75321532130321095ba73b8a186b573b753b15321537351)) = box21892_0_gram0_run0 := by decide +kernel

private def box21892_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_0_gram0_run0.bind (run row21892Orientation.signs 12 0x31b991b8b198b1a581b3b573917373b1b78173b8b198a186))).map Grid.toRows)
private def box21892_0_gram0_run32 : Option (Grid 12) := box21892_0_gram0_run32Rows.map Grid.ofRows
private theorem box21892_0_gram0_run32_eq : (box21892_0_gram0_run0.bind (run row21892Orientation.signs 12 0x31b991b8b198b1a581b3b573917373b1b78173b8b198a186)) = box21892_0_gram0_run32 := by decide +kernel

private theorem box21892_0_gram0_run : box21892_0_start.bind (run row21892Orientation.signs 44 0x31b991b8b198b1a581b3b573917373b1b78173b8b198a186b1a581b3b5739173b75375326190321073b8b198b1a5b5739173b75321532130321073b891759573b75321532130321095ba73b8a186b573b753b15321537351) = box21892_0_gram0_run32 :=
  run_from_eq row21892Orientation.signs 32 12 0x31b991b8b198b1a581b3b573917373b1b78173b8b198a186b1a581b3b5739173b75375326190321073b8b198b1a5b5739173b75321532130321073b891759573b75321532130321095ba73b8a186b573b753b15321537351 box21892_0_gram0_run0_eq (box21892_0_gram0_run32_eq)

def box21892_0_gram0 : Tree 12 := .close 44 0x31b991b8b198b1a581b3b573917373b1b78173b8b198a186b1a581b3b5739173b75375326190321073b8b198b1a5b5739173b75321532130321073b891759573b75321532130321095ba73b8a186b573b753b15321537351
private theorem box21892_0_gram0_checked : box21892_0_gram0.checkToFrom row21892Orientation.signs (fun _ => false) box21892_0_start = true :=
  Tree.checkToFrom_close_eq box21892_0_gram0_run (by decide +kernel)

def box21892_0 : CoherenceTree 12 := .box box21892_0_gram0

theorem box21892_0_checked : box21892_0.withAngles row21892Pattern row21892Orientation.signs row21892Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21892Pattern) (s := row21892Orientation.signs) (cuts := row21892Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box21892_0_gram0)
    box21892_0_start_eq box21892_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
