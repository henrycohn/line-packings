module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.Bounds

/-! # Gram checks for row 27031 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_9_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram356_right.bind (run row27031Orientation.signs 32 0xa450541050a4a04354a1a45154a0a451a05150212130a120321052a332a0a430a2302130a3203210a051504132a02130a1203210a04354a1a45132a0a4302130a1203210a043a4512130a120321032a02130a043a45132a0a1203210a043a4512130a1203210213032a0))).map Grid.toRows)
private def box27031_9_gram478_run0 : Option (Grid 12) := box27031_9_gram478_run0Rows.map Grid.ofRows
private theorem box27031_9_gram478_run0_eq : (box27031_9_gram356_right.bind (run row27031Orientation.signs 32 0xa450541050a4a04354a1a45154a0a451a05150212130a120321052a332a0a430a2302130a3203210a051504132a02130a1203210a04354a1a45132a0a4302130a1203210a043a4512130a120321032a02130a043a45132a0a1203210a043a4512130a1203210213032a0)) = box27031_9_gram478_run0 := by decide +kernel

private def box27031_9_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram478_run0.bind (run row27031Orientation.signs 21 0xa450541050a4a04354a1a45154a0a451a05150212130a120321052a332a0a430a2302130a3203210a051))).map Grid.toRows)
private def box27031_9_gram478_run32 : Option (Grid 12) := box27031_9_gram478_run32Rows.map Grid.ofRows
private theorem box27031_9_gram478_run32_eq : (box27031_9_gram478_run0.bind (run row27031Orientation.signs 21 0xa450541050a4a04354a1a45154a0a451a05150212130a120321052a332a0a430a2302130a3203210a051)) = box27031_9_gram478_run32 := by decide +kernel

private theorem box27031_9_gram478_run : box27031_9_gram356_right.bind (run row27031Orientation.signs 53 0xa450541050a4a04354a1a45154a0a451a05150212130a120321052a332a0a430a2302130a3203210a051504132a02130a1203210a04354a1a45132a0a4302130a1203210a043a4512130a120321032a02130a043a45132a0a1203210a043a4512130a1203210213032a0) = box27031_9_gram478_run32 :=
  run_from_eq row27031Orientation.signs 32 21 0xa450541050a4a04354a1a45154a0a451a05150212130a120321052a332a0a430a2302130a3203210a051504132a02130a1203210a04354a1a45132a0a4302130a1203210a043a4512130a120321032a02130a043a45132a0a1203210a043a4512130a1203210213032a0 box27031_9_gram478_run0_eq (box27031_9_gram478_run32_eq)

def box27031_9_gram478 : Tree 12 := .close 53 0xa450541050a4a04354a1a45154a0a451a05150212130a120321052a332a0a430a2302130a3203210a051504132a02130a1203210a04354a1a45132a0a4302130a1203210a043a4512130a120321032a02130a043a45132a0a1203210a043a4512130a1203210213032a0
theorem box27031_9_gram478_checked : box27031_9_gram478.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram356_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram478_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
