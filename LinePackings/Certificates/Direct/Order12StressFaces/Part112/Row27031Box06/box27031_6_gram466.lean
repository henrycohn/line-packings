module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

/-! # Gram checks for row 27031 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_6_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram356_right.bind (run row27031Orientation.signs 32 0x54a1a051504132a0a4302130a120321054a1a051504132a0a4302130a1203210a04354a1a45132a0a4302130a1203210a043a45132a02130a1203210a043a45132a02130a1203210a043a45132a02130a1203210a043a45132a02130a120a043a45132a02130a1203210a043a45132a02130a1203210a043a4512130a1203210213032a0))).map Grid.toRows)
private def box27031_6_gram466_run0 : Option (Grid 12) := box27031_6_gram466_run0Rows.map Grid.ofRows
private theorem box27031_6_gram466_run0_eq : (box27031_6_gram356_right.bind (run row27031Orientation.signs 32 0x54a1a051504132a0a4302130a120321054a1a051504132a0a4302130a1203210a04354a1a45132a0a4302130a1203210a043a45132a02130a1203210a043a45132a02130a1203210a043a45132a02130a1203210a043a45132a02130a120a043a45132a02130a1203210a043a45132a02130a1203210a043a4512130a1203210213032a0)) = box27031_6_gram466_run0 := by decide +kernel

private def box27031_6_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram466_run0.bind (run row27031Orientation.signs 32 0x54a1a051504132a0a4302130a120321054a1a051504132a0a4302130a1203210a04354a1a45132a0a4302130a1203210a043a45132a02130a1203210a043a45132a02130))).map Grid.toRows)
private def box27031_6_gram466_run32 : Option (Grid 12) := box27031_6_gram466_run32Rows.map Grid.ofRows
private theorem box27031_6_gram466_run32_eq : (box27031_6_gram466_run0.bind (run row27031Orientation.signs 32 0x54a1a051504132a0a4302130a120321054a1a051504132a0a4302130a1203210a04354a1a45132a0a4302130a1203210a043a45132a02130a1203210a043a45132a02130)) = box27031_6_gram466_run32 := by decide +kernel

private def box27031_6_gram466_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram466_run32.bind (run row27031Orientation.signs 2 0x54a1a051))).map Grid.toRows)
private def box27031_6_gram466_run64 : Option (Grid 12) := box27031_6_gram466_run64Rows.map Grid.ofRows
private theorem box27031_6_gram466_run64_eq : (box27031_6_gram466_run32.bind (run row27031Orientation.signs 2 0x54a1a051)) = box27031_6_gram466_run64 := by decide +kernel

private theorem box27031_6_gram466_run : box27031_6_gram356_right.bind (run row27031Orientation.signs 66 0x54a1a051504132a0a4302130a120321054a1a051504132a0a4302130a1203210a04354a1a45132a0a4302130a1203210a043a45132a02130a1203210a043a45132a02130a1203210a043a45132a02130a1203210a043a45132a02130a120a043a45132a02130a1203210a043a45132a02130a1203210a043a4512130a1203210213032a0) = box27031_6_gram466_run64 :=
  run_from_eq row27031Orientation.signs 32 34 0x54a1a051504132a0a4302130a120321054a1a051504132a0a4302130a1203210a04354a1a45132a0a4302130a1203210a043a45132a02130a1203210a043a45132a02130a1203210a043a45132a02130a1203210a043a45132a02130a120a043a45132a02130a1203210a043a45132a02130a1203210a043a4512130a1203210213032a0 box27031_6_gram466_run0_eq (run_from_eq row27031Orientation.signs 32 2 0x54a1a051504132a0a4302130a120321054a1a051504132a0a4302130a1203210a04354a1a45132a0a4302130a1203210a043a45132a02130a1203210a043a45132a02130 box27031_6_gram466_run32_eq (box27031_6_gram466_run64_eq))

private def box27031_6_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram466_run64 0 0 4 7 (-113219021286511) false).map Grid.toRows)
private def box27031_6_gram466_left : Option (Grid 12) := box27031_6_gram466_leftRows.map Grid.ofRows
private theorem box27031_6_gram466_left_eq : splitChild? row27031Orientation.signs box27031_6_gram466_run64 0 0 4 7 (-113219021286511) false = box27031_6_gram466_left := by decide +kernel

private def box27031_6_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram466_run64 0 0 4 7 (-113219021286511) true).map Grid.toRows)
private def box27031_6_gram466_right : Option (Grid 12) := box27031_6_gram466_rightRows.map Grid.ofRows
private theorem box27031_6_gram466_right_eq : splitChild? row27031Orientation.signs box27031_6_gram466_run64 0 0 4 7 (-113219021286511) true = box27031_6_gram466_right := by decide +kernel

private def box27031_6_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram466_left.bind (run row27031Orientation.signs 32 0xa0515041502154a0a1402130321052a354a1a451a051502132a0a340a140a2302130321052a3a451a051504132a0a340a2302130a120321054a1a451a051504132a0a4302130a1203210))).map Grid.toRows)
private def box27031_6_gram467_run0 : Option (Grid 12) := box27031_6_gram467_run0Rows.map Grid.ofRows
private theorem box27031_6_gram467_run0_eq : (box27031_6_gram466_left.bind (run row27031Orientation.signs 32 0xa0515041502154a0a1402130321052a354a1a451a051502132a0a340a140a2302130321052a3a451a051504132a0a340a2302130a120321054a1a451a051504132a0a4302130a1203210)) = box27031_6_gram467_run0 := by decide +kernel

private def box27031_6_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram467_run0.bind (run row27031Orientation.signs 5 0xa0515041502154a0a140))).map Grid.toRows)
private def box27031_6_gram467_run32 : Option (Grid 12) := box27031_6_gram467_run32Rows.map Grid.ofRows
private theorem box27031_6_gram467_run32_eq : (box27031_6_gram467_run0.bind (run row27031Orientation.signs 5 0xa0515041502154a0a140)) = box27031_6_gram467_run32 := by decide +kernel

private theorem box27031_6_gram467_run : box27031_6_gram466_left.bind (run row27031Orientation.signs 37 0xa0515041502154a0a1402130321052a354a1a451a051502132a0a340a140a2302130321052a3a451a051504132a0a340a2302130a120321054a1a451a051504132a0a4302130a1203210) = box27031_6_gram467_run32 :=
  run_from_eq row27031Orientation.signs 32 5 0xa0515041502154a0a1402130321052a354a1a451a051502132a0a340a140a2302130321052a3a451a051504132a0a340a2302130a120321054a1a451a051504132a0a4302130a1203210 box27031_6_gram467_run0_eq (box27031_6_gram467_run32_eq)

def box27031_6_gram467 : Tree 12 := .close 37 0xa0515041502154a0a1402130321052a354a1a451a051502132a0a340a140a2302130321052a3a451a051504132a0a340a2302130a120321054a1a451a051504132a0a4302130a1203210
private theorem box27031_6_gram467_checked : box27031_6_gram467.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram466_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram467_run (by decide +kernel)

private def box27031_6_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram466_right.bind (run row27031Orientation.signs 32 0xa0515041502154a0a1402130321052a354a1a451a051502132a0a340a140a2302130321052a3a451a051504132a0a340a2302130a120321054a1a451a051504132a0a4302130a1203210))).map Grid.toRows)
private def box27031_6_gram468_run0 : Option (Grid 12) := box27031_6_gram468_run0Rows.map Grid.ofRows
private theorem box27031_6_gram468_run0_eq : (box27031_6_gram466_right.bind (run row27031Orientation.signs 32 0xa0515041502154a0a1402130321052a354a1a451a051502132a0a340a140a2302130321052a3a451a051504132a0a340a2302130a120321054a1a451a051504132a0a4302130a1203210)) = box27031_6_gram468_run0 := by decide +kernel

private def box27031_6_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram468_run0.bind (run row27031Orientation.signs 5 0xa0515041502154a0a140))).map Grid.toRows)
private def box27031_6_gram468_run32 : Option (Grid 12) := box27031_6_gram468_run32Rows.map Grid.ofRows
private theorem box27031_6_gram468_run32_eq : (box27031_6_gram468_run0.bind (run row27031Orientation.signs 5 0xa0515041502154a0a140)) = box27031_6_gram468_run32 := by decide +kernel

private theorem box27031_6_gram468_run : box27031_6_gram466_right.bind (run row27031Orientation.signs 37 0xa0515041502154a0a1402130321052a354a1a451a051502132a0a340a140a2302130321052a3a451a051504132a0a340a2302130a120321054a1a451a051504132a0a4302130a1203210) = box27031_6_gram468_run32 :=
  run_from_eq row27031Orientation.signs 32 5 0xa0515041502154a0a1402130321052a354a1a451a051502132a0a340a140a2302130321052a3a451a051504132a0a340a2302130a120321054a1a451a051504132a0a4302130a1203210 box27031_6_gram468_run0_eq (box27031_6_gram468_run32_eq)

def box27031_6_gram468 : Tree 12 := .close 37 0xa0515041502154a0a1402130321052a354a1a451a051502132a0a340a140a2302130321052a3a451a051504132a0a340a2302130a120321054a1a451a051504132a0a4302130a1203210
private theorem box27031_6_gram468_checked : box27031_6_gram468.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram466_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram468_run (by decide +kernel)

def box27031_6_gram466 : Tree 12 := .split 66 0x54a1a051504132a0a4302130a120321054a1a051504132a0a4302130a1203210a04354a1a45132a0a4302130a1203210a043a45132a02130a1203210a043a45132a02130a1203210a043a45132a02130a1203210a043a45132a02130a120a043a45132a02130a1203210a043a45132a02130a1203210a043a4512130a1203210213032a0 4 7 (-113219021286511) box27031_6_gram467 box27031_6_gram468
theorem box27031_6_gram466_checked : box27031_6_gram466.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram356_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram466_run box27031_6_gram466_left_eq box27031_6_gram466_right_eq box27031_6_gram467_checked box27031_6_gram468_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
