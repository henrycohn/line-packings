module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19787 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19787_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19787Pattern row19787Cuts (208221114021707, 208959985835573)))).map Grid.toRows)
private def box19787_12_start : Option (Grid 12) := box19787_12_startRows.map Grid.ofRows
private theorem box19787_12_start_eq : (some (angleStart row19787Pattern row19787Cuts (208221114021707, 208959985835573))) = box19787_12_start := by decide +kernel

private def box19787_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_12_start.bind (run row19787Orientation.signs 32 0x8210217582b172b1b781b271725181b021b0b18082b5b05280b1b210217585b4b05272b12130b21032102153b052b781b081b2718731543150212130321081b4b1847253215384b172b1b781b4812130321081b4b184b084b783b753215384b1b481b38187312130321081b4b3842153b4814381b031814021303210))).map Grid.toRows)
private def box19787_12_gram0_run0 : Option (Grid 12) := box19787_12_gram0_run0Rows.map Grid.ofRows
private theorem box19787_12_gram0_run0_eq : (box19787_12_start.bind (run row19787Orientation.signs 32 0x8210217582b172b1b781b271725181b021b0b18082b5b05280b1b210217585b4b05272b12130b21032102153b052b781b081b2718731543150212130321081b4b1847253215384b172b1b781b4812130321081b4b184b084b783b753215384b1b481b38187312130321081b4b3842153b4814381b031814021303210)) = box19787_12_gram0_run0 := by decide +kernel

private def box19787_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_12_gram0_run0.bind (run row19787Orientation.signs 30 0x8210217582b172b1b781b271725181b021b0b18082b5b05280b1b210217585b4b05272b12130b21032102153b052b781b081b2718731543150212130))).map Grid.toRows)
private def box19787_12_gram0_run32 : Option (Grid 12) := box19787_12_gram0_run32Rows.map Grid.ofRows
private theorem box19787_12_gram0_run32_eq : (box19787_12_gram0_run0.bind (run row19787Orientation.signs 30 0x8210217582b172b1b781b271725181b021b0b18082b5b05280b1b210217585b4b05272b12130b21032102153b052b781b081b2718731543150212130)) = box19787_12_gram0_run32 := by decide +kernel

private theorem box19787_12_gram0_run : box19787_12_start.bind (run row19787Orientation.signs 62 0x8210217582b172b1b781b271725181b021b0b18082b5b05280b1b210217585b4b05272b12130b21032102153b052b781b081b2718731543150212130321081b4b1847253215384b172b1b781b4812130321081b4b184b084b783b753215384b1b481b38187312130321081b4b3842153b4814381b031814021303210) = box19787_12_gram0_run32 :=
  run_from_eq row19787Orientation.signs 32 30 0x8210217582b172b1b781b271725181b021b0b18082b5b05280b1b210217585b4b05272b12130b21032102153b052b781b081b2718731543150212130321081b4b1847253215384b172b1b781b4812130321081b4b184b084b783b753215384b1b481b38187312130321081b4b3842153b4814381b031814021303210 box19787_12_gram0_run0_eq (box19787_12_gram0_run32_eq)

def box19787_12_gram0 : Tree 12 := .close 62 0x8210217582b172b1b781b271725181b021b0b18082b5b05280b1b210217585b4b05272b12130b21032102153b052b781b081b2718731543150212130321081b4b1847253215384b172b1b781b4812130321081b4b184b084b783b753215384b1b481b38187312130321081b4b3842153b4814381b031814021303210
private theorem box19787_12_gram0_checked : box19787_12_gram0.checkToFrom row19787Orientation.signs (fun _ => false) box19787_12_start = true :=
  Tree.checkToFrom_close_eq box19787_12_gram0_run (by decide +kernel)

def box19787_12 : CoherenceTree 12 := .box box19787_12_gram0

theorem box19787_12_checked : box19787_12.withAngles row19787Pattern row19787Orientation.signs row19787Cuts
    (fun _ _ => false) (208221114021707, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19787Pattern) (s := row19787Orientation.signs) (cuts := row19787Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208959985835573)) (t := box19787_12_gram0)
    box19787_12_start_eq box19787_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
