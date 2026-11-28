module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12416 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12416_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12416Pattern row12416Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box12416_0_start : Option (Grid 12) := box12416_0_startRows.map Grid.ofRows
private theorem box12416_0_start_eq : (some (angleStart row12416Pattern row12416Cuts (203787883138514, 205265626766245))) = box12416_0_start := by decide +kernel

private def box12416_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_0_start.bind (run row12416Orientation.signs 32 0xb1a7b197ba94b16471838143b172917281a021a0b4a961a8a2b692b6b2869286a08686b4ba94ba84a08460844031431096bab4a9408686b4ba94ba84b4a9ba94ba84b4a9ba94ba8482714031b4a9ba9481434381b4a9ba94ba71b4a9ba64b1722130b4a961a4b184a0723270))).map Grid.toRows)
private def box12416_0_gram0_run0 : Option (Grid 12) := box12416_0_gram0_run0Rows.map Grid.ofRows
private theorem box12416_0_gram0_run0_eq : (box12416_0_start.bind (run row12416Orientation.signs 32 0xb1a7b197ba94b16471838143b172917281a021a0b4a961a8a2b692b6b2869286a08686b4ba94ba84a08460844031431096bab4a9408686b4ba94ba84b4a9ba94ba84b4a9ba94ba8482714031b4a9ba9481434381b4a9ba94ba71b4a9ba64b1722130b4a961a4b184a0723270)) = box12416_0_gram0_run0 := by decide +kernel

private def box12416_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_0_gram0_run0.bind (run row12416Orientation.signs 22 0xb1a7b197ba94b16471838143b172917281a021a0b4a961a8a2b692b6b2869286a08686b4ba94ba84a0846084))).map Grid.toRows)
private def box12416_0_gram0_run32 : Option (Grid 12) := box12416_0_gram0_run32Rows.map Grid.ofRows
private theorem box12416_0_gram0_run32_eq : (box12416_0_gram0_run0.bind (run row12416Orientation.signs 22 0xb1a7b197ba94b16471838143b172917281a021a0b4a961a8a2b692b6b2869286a08686b4ba94ba84a0846084)) = box12416_0_gram0_run32 := by decide +kernel

private theorem box12416_0_gram0_run : box12416_0_start.bind (run row12416Orientation.signs 54 0xb1a7b197ba94b16471838143b172917281a021a0b4a961a8a2b692b6b2869286a08686b4ba94ba84a08460844031431096bab4a9408686b4ba94ba84b4a9ba94ba84b4a9ba94ba8482714031b4a9ba9481434381b4a9ba94ba71b4a9ba64b1722130b4a961a4b184a0723270) = box12416_0_gram0_run32 :=
  run_from_eq row12416Orientation.signs 32 22 0xb1a7b197ba94b16471838143b172917281a021a0b4a961a8a2b692b6b2869286a08686b4ba94ba84a08460844031431096bab4a9408686b4ba94ba84b4a9ba94ba84b4a9ba94ba8482714031b4a9ba9481434381b4a9ba94ba71b4a9ba64b1722130b4a961a4b184a0723270 box12416_0_gram0_run0_eq (box12416_0_gram0_run32_eq)

def box12416_0_gram0 : Tree 12 := .close 54 0xb1a7b197ba94b16471838143b172917281a021a0b4a961a8a2b692b6b2869286a08686b4ba94ba84a08460844031431096bab4a9408686b4ba94ba84b4a9ba94ba84b4a9ba94ba8482714031b4a9ba9481434381b4a9ba94ba71b4a9ba64b1722130b4a961a4b184a0723270
private theorem box12416_0_gram0_checked : box12416_0_gram0.checkToFrom row12416Orientation.signs (fun _ => false) box12416_0_start = true :=
  Tree.checkToFrom_close_eq box12416_0_gram0_run (by decide +kernel)

def box12416_0 : CoherenceTree 12 := .box box12416_0_gram0

theorem box12416_0_checked : box12416_0.withAngles row12416Pattern row12416Orientation.signs row12416Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12416Pattern) (s := row12416Orientation.signs) (cuts := row12416Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box12416_0_gram0)
    box12416_0_start_eq box12416_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
