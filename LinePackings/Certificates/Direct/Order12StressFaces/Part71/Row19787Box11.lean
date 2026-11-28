module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19787 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19787_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19787Pattern row19787Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box19787_11_start : Option (Grid 12) := box19787_11_startRows.map Grid.ofRows
private theorem box19787_11_start_eq : (some (angleStart row19787Pattern row19787Cuts (207851678114774, 208221114021707))) = box19787_11_start := by decide +kernel

private def box19787_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_11_start.bind (run row19787Orientation.signs 32 0x81b0b180b05280b15031b21021535362b0526571b2103210217572b5b72121306120b210321072b5b18472532153b0526052603284b1b781b081b271b72150212130321081b4b1847253215384b172b1b781b48187312130321081b4b184b084b783b7532153b481b381873121303210637581b4b3842153b481b031814021303210))).map Grid.toRows)
private def box19787_11_gram0_run0 : Option (Grid 12) := box19787_11_gram0_run0Rows.map Grid.ofRows
private theorem box19787_11_gram0_run0_eq : (box19787_11_start.bind (run row19787Orientation.signs 32 0x81b0b180b05280b15031b21021535362b0526571b2103210217572b5b72121306120b210321072b5b18472532153b0526052603284b1b781b081b271b72150212130321081b4b1847253215384b172b1b781b48187312130321081b4b184b084b783b7532153b481b381873121303210637581b4b3842153b481b031814021303210)) = box19787_11_gram0_run0 := by decide +kernel

private def box19787_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_11_gram0_run0.bind (run row19787Orientation.signs 32 0x81b0b180b05280b15031b21021535362b0526571b2103210217572b5b72121306120b210321072b5b18472532153b0526052603284b1b781b081b271b72150212130))).map Grid.toRows)
private def box19787_11_gram0_run32 : Option (Grid 12) := box19787_11_gram0_run32Rows.map Grid.ofRows
private theorem box19787_11_gram0_run32_eq : (box19787_11_gram0_run0.bind (run row19787Orientation.signs 32 0x81b0b180b05280b15031b21021535362b0526571b2103210217572b5b72121306120b210321072b5b18472532153b0526052603284b1b781b081b271b72150212130)) = box19787_11_gram0_run32 := by decide +kernel

private def box19787_11_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_11_gram0_run32.bind (run row19787Orientation.signs 1 0x81b0))).map Grid.toRows)
private def box19787_11_gram0_run64 : Option (Grid 12) := box19787_11_gram0_run64Rows.map Grid.ofRows
private theorem box19787_11_gram0_run64_eq : (box19787_11_gram0_run32.bind (run row19787Orientation.signs 1 0x81b0)) = box19787_11_gram0_run64 := by decide +kernel

private theorem box19787_11_gram0_run : box19787_11_start.bind (run row19787Orientation.signs 65 0x81b0b180b05280b15031b21021535362b0526571b2103210217572b5b72121306120b210321072b5b18472532153b0526052603284b1b781b081b271b72150212130321081b4b1847253215384b172b1b781b48187312130321081b4b184b084b783b7532153b481b381873121303210637581b4b3842153b481b031814021303210) = box19787_11_gram0_run64 :=
  run_from_eq row19787Orientation.signs 32 33 0x81b0b180b05280b15031b21021535362b0526571b2103210217572b5b72121306120b210321072b5b18472532153b0526052603284b1b781b081b271b72150212130321081b4b1847253215384b172b1b781b48187312130321081b4b184b084b783b7532153b481b381873121303210637581b4b3842153b481b031814021303210 box19787_11_gram0_run0_eq (run_from_eq row19787Orientation.signs 32 1 0x81b0b180b05280b15031b21021535362b0526571b2103210217572b5b72121306120b210321072b5b18472532153b0526052603284b1b781b081b271b72150212130 box19787_11_gram0_run32_eq (box19787_11_gram0_run64_eq))

def box19787_11_gram0 : Tree 12 := .close 65 0x81b0b180b05280b15031b21021535362b0526571b2103210217572b5b72121306120b210321072b5b18472532153b0526052603284b1b781b081b271b72150212130321081b4b1847253215384b172b1b781b48187312130321081b4b184b084b783b7532153b481b381873121303210637581b4b3842153b481b031814021303210
private theorem box19787_11_gram0_checked : box19787_11_gram0.checkToFrom row19787Orientation.signs (fun _ => false) box19787_11_start = true :=
  Tree.checkToFrom_close_eq box19787_11_gram0_run (by decide +kernel)

def box19787_11 : CoherenceTree 12 := .box box19787_11_gram0

theorem box19787_11_checked : box19787_11.withAngles row19787Pattern row19787Orientation.signs row19787Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19787Pattern) (s := row19787Orientation.signs) (cuts := row19787Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box19787_11_gram0)
    box19787_11_start_eq box19787_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
