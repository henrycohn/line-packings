module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21898 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21898_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21898Pattern row21898Cuts (208221114021707, 209698857649439)))).map Grid.toRows)
private def box21898_11_start : Option (Grid 12) := box21898_11_startRows.map Grid.ofRows
private theorem box21898_11_start_eq : (some (angleStart row21898Pattern row21898Cuts (208221114021707, 209698857649439))) = box21898_11_start := by decide +kernel

private def box21898_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_11_start.bind (run row21898Orientation.signs 24 0x87535372735275815371321085baba85738571852185817575818571537182712130321085baba857185218585718271))).map Grid.toRows)
private def box21898_11_gram0_run0 : Option (Grid 12) := box21898_11_gram0_run0Rows.map Grid.ofRows
private theorem box21898_11_gram0_run0_eq : (box21898_11_start.bind (run row21898Orientation.signs 24 0x87535372735275815371321085baba85738571852185817575818571537182712130321085baba857185218585718271)) = box21898_11_gram0_run0 := by decide +kernel

private theorem box21898_11_gram0_run : box21898_11_start.bind (run row21898Orientation.signs 24 0x87535372735275815371321085baba85738571852185817575818571537182712130321085baba857185218585718271) = box21898_11_gram0_run0 :=
  box21898_11_gram0_run0_eq

def box21898_11_gram0 : Tree 12 := .close 24 0x87535372735275815371321085baba85738571852185817575818571537182712130321085baba857185218585718271
private theorem box21898_11_gram0_checked : box21898_11_gram0.checkToFrom row21898Orientation.signs (fun _ => false) box21898_11_start = true :=
  Tree.checkToFrom_close_eq box21898_11_gram0_run (by decide +kernel)

def box21898_11 : CoherenceTree 12 := .box box21898_11_gram0

theorem box21898_11_checked : box21898_11.withAngles row21898Pattern row21898Orientation.signs row21898Cuts
    (fun _ _ => false) (208221114021707, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21898Pattern) (s := row21898Orientation.signs) (cuts := row21898Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 209698857649439)) (t := box21898_11_gram0)
    box21898_11_start_eq box21898_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
