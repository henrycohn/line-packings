module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.Bounds

/-! # Gram checks for row 6980 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram24_left.bind (run row6980Orientation.signs 8 0x618581656583867387536153536176516531718351638753))).map Grid.toRows)
private def box6980_12_gram25_run0 : Option (Grid 12) := box6980_12_gram25_run0Rows.map Grid.ofRows
private theorem box6980_12_gram25_run0_eq : (box6980_12_gram24_left.bind (run row6980Orientation.signs 8 0x618581656583867387536153536176516531718351638753)) = box6980_12_gram25_run0 := by decide +kernel

private def box6980_12_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram25_run0.bind (run row6980Orientation.signs 4 0x6185816565838673))).map Grid.toRows)
private def box6980_12_gram25_run8 : Option (Grid 12) := box6980_12_gram25_run8Rows.map Grid.ofRows
private theorem box6980_12_gram25_run8_eq : (box6980_12_gram25_run0.bind (run row6980Orientation.signs 4 0x6185816565838673)) = box6980_12_gram25_run8 := by decide +kernel

private theorem box6980_12_gram25_run : box6980_12_gram24_left.bind (run row6980Orientation.signs 12 0x618581656583867387536153536176516531718351638753) = box6980_12_gram25_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x618581656583867387536153536176516531718351638753 box6980_12_gram25_run0_eq (box6980_12_gram25_run8_eq)

def box6980_12_gram25 : Tree 12 := .close 12 0x618581656583867387536153536176516531718351638753
theorem box6980_12_gram25_checked : box6980_12_gram25.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box6980_12_gram25_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
