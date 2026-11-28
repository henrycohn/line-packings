module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18975 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18975_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18975Pattern row18975Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box18975_10_start : Option (Grid 12) := box18975_10_startRows.map Grid.ofRows
private theorem box18975_10_start_eq : (some (angleStart row18975Pattern row18975Cuts (209329421742506, 209698857649439))) = box18975_10_start := by decide +kernel

private def box18975_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18975_10_start.bind (run row18975Orientation.signs 32 0x1052504242314031432121303210427621767695649575b4659461946453725365325471435172512130321095ba54b7b9a7a7b59175217575b491b4725374b1b971657154712130321095bab9a7a7b575b491b471b4617376532153b971b4715471437121303210a79875b491b471b47263215387b1b971b4715471326021303210))).map Grid.toRows)
private def box18975_10_gram0_run0 : Option (Grid 12) := box18975_10_gram0_run0Rows.map Grid.ofRows
private theorem box18975_10_gram0_run0_eq : (box18975_10_start.bind (run row18975Orientation.signs 32 0x1052504242314031432121303210427621767695649575b4659461946453725365325471435172512130321095ba54b7b9a7a7b59175217575b491b4725374b1b971657154712130321095bab9a7a7b575b491b471b4617376532153b971b4715471437121303210a79875b491b471b47263215387b1b971b4715471326021303210)) = box18975_10_gram0_run0 := by decide +kernel

private def box18975_10_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18975_10_gram0_run0.bind (run row18975Orientation.signs 32 0x1052504242314031432121303210427621767695649575b4659461946453725365325471435172512130321095ba54b7b9a7a7b59175217575b491b4725374b1b971))).map Grid.toRows)
private def box18975_10_gram0_run32 : Option (Grid 12) := box18975_10_gram0_run32Rows.map Grid.ofRows
private theorem box18975_10_gram0_run32_eq : (box18975_10_gram0_run0.bind (run row18975Orientation.signs 32 0x1052504242314031432121303210427621767695649575b4659461946453725365325471435172512130321095ba54b7b9a7a7b59175217575b491b4725374b1b971)) = box18975_10_gram0_run32 := by decide +kernel

private def box18975_10_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18975_10_gram0_run32.bind (run row18975Orientation.signs 1 0x1052))).map Grid.toRows)
private def box18975_10_gram0_run64 : Option (Grid 12) := box18975_10_gram0_run64Rows.map Grid.ofRows
private theorem box18975_10_gram0_run64_eq : (box18975_10_gram0_run32.bind (run row18975Orientation.signs 1 0x1052)) = box18975_10_gram0_run64 := by decide +kernel

private theorem box18975_10_gram0_run : box18975_10_start.bind (run row18975Orientation.signs 65 0x1052504242314031432121303210427621767695649575b4659461946453725365325471435172512130321095ba54b7b9a7a7b59175217575b491b4725374b1b971657154712130321095bab9a7a7b575b491b471b4617376532153b971b4715471437121303210a79875b491b471b47263215387b1b971b4715471326021303210) = box18975_10_gram0_run64 :=
  run_from_eq row18975Orientation.signs 32 33 0x1052504242314031432121303210427621767695649575b4659461946453725365325471435172512130321095ba54b7b9a7a7b59175217575b491b4725374b1b971657154712130321095bab9a7a7b575b491b471b4617376532153b971b4715471437121303210a79875b491b471b47263215387b1b971b4715471326021303210 box18975_10_gram0_run0_eq (run_from_eq row18975Orientation.signs 32 1 0x1052504242314031432121303210427621767695649575b4659461946453725365325471435172512130321095ba54b7b9a7a7b59175217575b491b4725374b1b971 box18975_10_gram0_run32_eq (box18975_10_gram0_run64_eq))

def box18975_10_gram0 : Tree 12 := .close 65 0x1052504242314031432121303210427621767695649575b4659461946453725365325471435172512130321095ba54b7b9a7a7b59175217575b491b4725374b1b971657154712130321095bab9a7a7b575b491b471b4617376532153b971b4715471437121303210a79875b491b471b47263215387b1b971b4715471326021303210
private theorem box18975_10_gram0_checked : box18975_10_gram0.checkToFrom row18975Orientation.signs (fun _ => false) box18975_10_start = true :=
  Tree.checkToFrom_close_eq box18975_10_gram0_run (by decide +kernel)

def box18975_10 : CoherenceTree 12 := .box box18975_10_gram0

theorem box18975_10_checked : box18975_10.withAngles row18975Pattern row18975Orientation.signs row18975Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18975Pattern) (s := row18975Orientation.signs) (cuts := row18975Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box18975_10_gram0)
    box18975_10_start_eq box18975_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
