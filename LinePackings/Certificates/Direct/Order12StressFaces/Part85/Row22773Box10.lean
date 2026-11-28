module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22773 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22773_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22773Pattern row22773Cuts (208221114021707, 209698857649439)))).map Grid.toRows)
private def box22773_10_start : Option (Grid 12) := box22773_10_startRows.map Grid.ofRows
private theorem box22773_10_start_eq : (some (angleStart row22773Pattern row22773Cuts (208221114021707, 209698857649439))) = box22773_10_start := by decide +kernel

private def box22773_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_10_start.bind (run row22773Orientation.signs 24 0x87535372735275815371321085baba85738571852185817575818571537182712130321085baba857185218585718271))).map Grid.toRows)
private def box22773_10_gram0_run0 : Option (Grid 12) := box22773_10_gram0_run0Rows.map Grid.ofRows
private theorem box22773_10_gram0_run0_eq : (box22773_10_start.bind (run row22773Orientation.signs 24 0x87535372735275815371321085baba85738571852185817575818571537182712130321085baba857185218585718271)) = box22773_10_gram0_run0 := by decide +kernel

private theorem box22773_10_gram0_run : box22773_10_start.bind (run row22773Orientation.signs 24 0x87535372735275815371321085baba85738571852185817575818571537182712130321085baba857185218585718271) = box22773_10_gram0_run0 :=
  box22773_10_gram0_run0_eq

def box22773_10_gram0 : Tree 12 := .close 24 0x87535372735275815371321085baba85738571852185817575818571537182712130321085baba857185218585718271
private theorem box22773_10_gram0_checked : box22773_10_gram0.checkToFrom row22773Orientation.signs (fun _ => false) box22773_10_start = true :=
  Tree.checkToFrom_close_eq box22773_10_gram0_run (by decide +kernel)

def box22773_10 : CoherenceTree 12 := .box box22773_10_gram0

theorem box22773_10_checked : box22773_10.withAngles row22773Pattern row22773Orientation.signs row22773Cuts
    (fun _ _ => false) (208221114021707, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22773Pattern) (s := row22773Orientation.signs) (cuts := row22773Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 209698857649439)) (t := box22773_10_gram0)
    box22773_10_start_eq box22773_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
