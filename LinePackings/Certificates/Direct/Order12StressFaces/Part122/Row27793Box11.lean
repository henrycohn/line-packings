module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27793 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27793_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27793Pattern row27793Cuts (208221114021707, 209698857649439)))).map Grid.toRows)
private def box27793_11_start : Option (Grid 12) := box27793_11_startRows.map Grid.ofRows
private theorem box27793_11_start_eq : (some (angleStart row27793Pattern row27793Cuts (208221114021707, 209698857649439))) = box27793_11_start := by decide +kernel

private def box27793_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_11_start.bind (run row27793Orientation.signs 22 0x543154a953a943b884a795b6b3a5ba95b695a395a78495a3a953b48153a984a795b6b695a395a78495a384b1))).map Grid.toRows)
private def box27793_11_gram0_run0 : Option (Grid 12) := box27793_11_gram0_run0Rows.map Grid.ofRows
private theorem box27793_11_gram0_run0_eq : (box27793_11_start.bind (run row27793Orientation.signs 22 0x543154a953a943b884a795b6b3a5ba95b695a395a78495a3a953b48153a984a795b6b695a395a78495a384b1)) = box27793_11_gram0_run0 := by decide +kernel

private theorem box27793_11_gram0_run : box27793_11_start.bind (run row27793Orientation.signs 22 0x543154a953a943b884a795b6b3a5ba95b695a395a78495a3a953b48153a984a795b6b695a395a78495a384b1) = box27793_11_gram0_run0 :=
  box27793_11_gram0_run0_eq

def box27793_11_gram0 : Tree 12 := .close 22 0x543154a953a943b884a795b6b3a5ba95b695a395a78495a3a953b48153a984a795b6b695a395a78495a384b1
private theorem box27793_11_gram0_checked : box27793_11_gram0.checkToFrom row27793Orientation.signs (fun _ => false) box27793_11_start = true :=
  Tree.checkToFrom_close_eq box27793_11_gram0_run (by decide +kernel)

def box27793_11 : CoherenceTree 12 := .box box27793_11_gram0

theorem box27793_11_checked : box27793_11.withAngles row27793Pattern row27793Orientation.signs row27793Cuts
    (fun _ _ => false) (208221114021707, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27793Pattern) (s := row27793Orientation.signs) (cuts := row27793Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 209698857649439)) (t := box27793_11_gram0)
    box27793_11_start_eq box27793_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
