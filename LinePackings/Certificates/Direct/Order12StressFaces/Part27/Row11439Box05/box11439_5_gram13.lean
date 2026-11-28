module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.Bounds

/-! # Gram checks for row 11439 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram12_left.bind (run row11439Orientation.signs 32 0xa583a3528532823185a0815021305320321085a3a043a352a052215051305073a2537053a243703242517051403143214021215082305130213053205120431032107253425342514051502121305320512032102130321021505130))).map Grid.toRows)
private def box11439_5_gram13_run0 : Option (Grid 12) := box11439_5_gram13_run0Rows.map Grid.ofRows
private theorem box11439_5_gram13_run0_eq : (box11439_5_gram12_left.bind (run row11439Orientation.signs 32 0xa583a3528532823185a0815021305320321085a3a043a352a052215051305073a2537053a243703242517051403143214021215082305130213053205120431032107253425342514051502121305320512032102130321021505130)) = box11439_5_gram13_run0 := by decide +kernel

private def box11439_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram13_run0.bind (run row11439Orientation.signs 14 0xa583a3528532823185a0815021305320321085a3a043a352a0522150))).map Grid.toRows)
private def box11439_5_gram13_run32 : Option (Grid 12) := box11439_5_gram13_run32Rows.map Grid.ofRows
private theorem box11439_5_gram13_run32_eq : (box11439_5_gram13_run0.bind (run row11439Orientation.signs 14 0xa583a3528532823185a0815021305320321085a3a043a352a0522150)) = box11439_5_gram13_run32 := by decide +kernel

private theorem box11439_5_gram13_run : box11439_5_gram12_left.bind (run row11439Orientation.signs 46 0xa583a3528532823185a0815021305320321085a3a043a352a052215051305073a2537053a243703242517051403143214021215082305130213053205120431032107253425342514051502121305320512032102130321021505130) = box11439_5_gram13_run32 :=
  run_from_eq row11439Orientation.signs 32 14 0xa583a3528532823185a0815021305320321085a3a043a352a052215051305073a2537053a243703242517051403143214021215082305130213053205120431032107253425342514051502121305320512032102130321021505130 box11439_5_gram13_run0_eq (box11439_5_gram13_run32_eq)

def box11439_5_gram13 : Tree 12 := .close 46 0xa583a3528532823185a0815021305320321085a3a043a352a052215051305073a2537053a243703242517051403143214021215082305130213053205120431032107253425342514051502121305320512032102130321021505130
theorem box11439_5_gram13_checked : box11439_5_gram13.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram13_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
