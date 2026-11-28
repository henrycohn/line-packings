module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.Bounds

/-! # Gram checks for row 22706 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram3_left.bind (run row22706Orientation.signs 32 0x5031502121502130532032102153537132515021215021305320321073857153537173515021215085302130532032107385502121508530213053203210805150212150))).map Grid.toRows)
private def box22706_8_gram4_run0 : Option (Grid 12) := box22706_8_gram4_run0Rows.map Grid.ofRows
private theorem box22706_8_gram4_run0_eq : (box22706_8_gram3_left.bind (run row22706Orientation.signs 32 0x5031502121502130532032102153537132515021215021305320321073857153537173515021215085302130532032107385502121508530213053203210805150212150)) = box22706_8_gram4_run0 := by decide +kernel

private def box22706_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram4_run0.bind (run row22706Orientation.signs 2 0x50315021))).map Grid.toRows)
private def box22706_8_gram4_run32 : Option (Grid 12) := box22706_8_gram4_run32Rows.map Grid.ofRows
private theorem box22706_8_gram4_run32_eq : (box22706_8_gram4_run0.bind (run row22706Orientation.signs 2 0x50315021)) = box22706_8_gram4_run32 := by decide +kernel

private theorem box22706_8_gram4_run : box22706_8_gram3_left.bind (run row22706Orientation.signs 34 0x5031502121502130532032102153537132515021215021305320321073857153537173515021215085302130532032107385502121508530213053203210805150212150) = box22706_8_gram4_run32 :=
  run_from_eq row22706Orientation.signs 32 2 0x5031502121502130532032102153537132515021215021305320321073857153537173515021215085302130532032107385502121508530213053203210805150212150 box22706_8_gram4_run0_eq (box22706_8_gram4_run32_eq)

def box22706_8_gram4 : Tree 12 := .close 34 0x5031502121502130532032102153537132515021215021305320321073857153537173515021215085302130532032107385502121508530213053203210805150212150
theorem box22706_8_gram4_checked : box22706_8_gram4.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box22706_8_gram4_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
