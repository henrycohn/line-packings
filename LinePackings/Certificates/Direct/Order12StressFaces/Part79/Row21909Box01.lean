module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21909 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21909_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21909Pattern row21909Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box21909_1_start : Option (Grid 12) := box21909_1_startRows.map Grid.ofRows
private theorem box21909_1_start_eq : (some (angleStart row21909Pattern row21909Cuts (204526754952379, 204896190859312))) = box21909_1_start := by decide +kernel

private def box21909_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_1_start.bind (run row21909Orientation.signs 32 0xb193b35291b0b052b2a992b6ba212130921096b491b4b46092303210b094a1642153b052b251b4602130321061b4b0942153b052b251b46021303210b0942153b052b491b251b03150212130321091b42153b491b3412130321091434391964021303210))).map Grid.toRows)
private def box21909_1_gram0_run0 : Option (Grid 12) := box21909_1_gram0_run0Rows.map Grid.ofRows
private theorem box21909_1_gram0_run0_eq : (box21909_1_start.bind (run row21909Orientation.signs 32 0xb193b35291b0b052b2a992b6ba212130921096b491b4b46092303210b094a1642153b052b251b4602130321061b4b0942153b052b251b46021303210b0942153b052b491b251b03150212130321091b42153b491b3412130321091434391964021303210)) = box21909_1_gram0_run0 := by decide +kernel

private def box21909_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_1_gram0_run0.bind (run row21909Orientation.signs 18 0xb193b35291b0b052b2a992b6ba212130921096b491b4b46092303210b094a1642153b052))).map Grid.toRows)
private def box21909_1_gram0_run32 : Option (Grid 12) := box21909_1_gram0_run32Rows.map Grid.ofRows
private theorem box21909_1_gram0_run32_eq : (box21909_1_gram0_run0.bind (run row21909Orientation.signs 18 0xb193b35291b0b052b2a992b6ba212130921096b491b4b46092303210b094a1642153b052)) = box21909_1_gram0_run32 := by decide +kernel

private theorem box21909_1_gram0_run : box21909_1_start.bind (run row21909Orientation.signs 50 0xb193b35291b0b052b2a992b6ba212130921096b491b4b46092303210b094a1642153b052b251b4602130321061b4b0942153b052b251b46021303210b0942153b052b491b251b03150212130321091b42153b491b3412130321091434391964021303210) = box21909_1_gram0_run32 :=
  run_from_eq row21909Orientation.signs 32 18 0xb193b35291b0b052b2a992b6ba212130921096b491b4b46092303210b094a1642153b052b251b4602130321061b4b0942153b052b251b46021303210b0942153b052b491b251b03150212130321091b42153b491b3412130321091434391964021303210 box21909_1_gram0_run0_eq (box21909_1_gram0_run32_eq)

def box21909_1_gram0 : Tree 12 := .close 50 0xb193b35291b0b052b2a992b6ba212130921096b491b4b46092303210b094a1642153b052b251b4602130321061b4b0942153b052b251b46021303210b0942153b052b491b251b03150212130321091b42153b491b3412130321091434391964021303210
private theorem box21909_1_gram0_checked : box21909_1_gram0.checkToFrom row21909Orientation.signs (fun _ => false) box21909_1_start = true :=
  Tree.checkToFrom_close_eq box21909_1_gram0_run (by decide +kernel)

def box21909_1 : CoherenceTree 12 := .box box21909_1_gram0

theorem box21909_1_checked : box21909_1.withAngles row21909Pattern row21909Orientation.signs row21909Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21909Pattern) (s := row21909Orientation.signs) (cuts := row21909Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box21909_1_gram0)
    box21909_1_start_eq box21909_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
