module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19787 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19787_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19787Pattern row19787Cuts (208959985835573, 209698857649439)))).map Grid.toRows)
private def box19787_13_start : Option (Grid 12) := box19787_13_startRows.map Grid.ofRows
private theorem box19787_13_start_eq : (some (angleStart row19787Pattern row19787Cuts (208959985835573, 209698857649439))) = box19787_13_start := by decide +kernel

private def box19787_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_13_start.bind (run row19787Orientation.signs 32 0x107371b2b182715282b172b170b1b781b2717251873181b021b0b180b21082102175b05272b1b281b08121308210321082b5217585b4827372b150b1b781b25172518541873154312130321081b4b184b783215384b154b1b481b3814381b08121303210217581b4b384b184b08484b1b481b041814021303210))).map Grid.toRows)
private def box19787_13_gram0_run0 : Option (Grid 12) := box19787_13_gram0_run0Rows.map Grid.ofRows
private theorem box19787_13_gram0_run0_eq : (box19787_13_start.bind (run row19787Orientation.signs 32 0x107371b2b182715282b172b170b1b781b2717251873181b021b0b180b21082102175b05272b1b281b08121308210321082b5217585b4827372b150b1b781b25172518541873154312130321081b4b184b783215384b154b1b481b3814381b08121303210217581b4b384b184b08484b1b481b041814021303210)) = box19787_13_gram0_run0 := by decide +kernel

private def box19787_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_13_gram0_run0.bind (run row19787Orientation.signs 29 0x107371b2b182715282b172b170b1b781b2717251873181b021b0b180b21082102175b05272b1b281b08121308210321082b5217585b4827372b1))).map Grid.toRows)
private def box19787_13_gram0_run32 : Option (Grid 12) := box19787_13_gram0_run32Rows.map Grid.ofRows
private theorem box19787_13_gram0_run32_eq : (box19787_13_gram0_run0.bind (run row19787Orientation.signs 29 0x107371b2b182715282b172b170b1b781b2717251873181b021b0b180b21082102175b05272b1b281b08121308210321082b5217585b4827372b1)) = box19787_13_gram0_run32 := by decide +kernel

private theorem box19787_13_gram0_run : box19787_13_start.bind (run row19787Orientation.signs 61 0x107371b2b182715282b172b170b1b781b2717251873181b021b0b180b21082102175b05272b1b281b08121308210321082b5217585b4827372b150b1b781b25172518541873154312130321081b4b184b783215384b154b1b481b3814381b08121303210217581b4b384b184b08484b1b481b041814021303210) = box19787_13_gram0_run32 :=
  run_from_eq row19787Orientation.signs 32 29 0x107371b2b182715282b172b170b1b781b2717251873181b021b0b180b21082102175b05272b1b281b08121308210321082b5217585b4827372b150b1b781b25172518541873154312130321081b4b184b783215384b154b1b481b3814381b08121303210217581b4b384b184b08484b1b481b041814021303210 box19787_13_gram0_run0_eq (box19787_13_gram0_run32_eq)

def box19787_13_gram0 : Tree 12 := .close 61 0x107371b2b182715282b172b170b1b781b2717251873181b021b0b180b21082102175b05272b1b281b08121308210321082b5217585b4827372b150b1b781b25172518541873154312130321081b4b184b783215384b154b1b481b3814381b08121303210217581b4b384b184b08484b1b481b041814021303210
private theorem box19787_13_gram0_checked : box19787_13_gram0.checkToFrom row19787Orientation.signs (fun _ => false) box19787_13_start = true :=
  Tree.checkToFrom_close_eq box19787_13_gram0_run (by decide +kernel)

def box19787_13 : CoherenceTree 12 := .box box19787_13_gram0

theorem box19787_13_checked : box19787_13.withAngles row19787Pattern row19787Orientation.signs row19787Cuts
    (fun _ _ => false) (208959985835573, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19787Pattern) (s := row19787Orientation.signs) (cuts := row19787Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209698857649439)) (t := box19787_13_gram0)
    box19787_13_start_eq box19787_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
