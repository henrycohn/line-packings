module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09.Bounds

/-! # Gram checks for row 22706 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram33_left.bind (run row22706Orientation.signs 32 0x5021215021303251502121502130532032102153537150212150213053203210738571535371735185315021215021305320321073857153537150212150853021305310321073857351502121508530213053203210805150212150))).map Grid.toRows)
private def box22706_9_gram34_run0 : Option (Grid 12) := box22706_9_gram34_run0Rows.map Grid.ofRows
private theorem box22706_9_gram34_run0_eq : (box22706_9_gram33_left.bind (run row22706Orientation.signs 32 0x5021215021303251502121502130532032102153537150212150213053203210738571535371735185315021215021305320321073857153537150212150853021305310321073857351502121508530213053203210805150212150)) = box22706_9_gram34_run0 := by decide +kernel

private def box22706_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_9_gram34_run0.bind (run row22706Orientation.signs 14 0x50212150213032515021215021305320321021535371502121502130))).map Grid.toRows)
private def box22706_9_gram34_run32 : Option (Grid 12) := box22706_9_gram34_run32Rows.map Grid.ofRows
private theorem box22706_9_gram34_run32_eq : (box22706_9_gram34_run0.bind (run row22706Orientation.signs 14 0x50212150213032515021215021305320321021535371502121502130)) = box22706_9_gram34_run32 := by decide +kernel

private theorem box22706_9_gram34_run : box22706_9_gram33_left.bind (run row22706Orientation.signs 46 0x5021215021303251502121502130532032102153537150212150213053203210738571535371735185315021215021305320321073857153537150212150853021305310321073857351502121508530213053203210805150212150) = box22706_9_gram34_run32 :=
  run_from_eq row22706Orientation.signs 32 14 0x5021215021303251502121502130532032102153537150212150213053203210738571535371735185315021215021305320321073857153537150212150853021305310321073857351502121508530213053203210805150212150 box22706_9_gram34_run0_eq (box22706_9_gram34_run32_eq)

def box22706_9_gram34 : Tree 12 := .close 46 0x5021215021303251502121502130532032102153537150212150213053203210738571535371735185315021215021305320321073857153537150212150853021305310321073857351502121508530213053203210805150212150
theorem box22706_9_gram34_checked : box22706_9_gram34.checkToFrom row22706Orientation.signs (fun _ => false) box22706_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box22706_9_gram34_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
