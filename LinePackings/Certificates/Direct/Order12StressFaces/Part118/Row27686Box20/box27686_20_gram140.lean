module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram139_left.bind (run row27686Orientation.signs 32 0xa47143717031b721732171303210b165907361327031732171302130632032107321702160214370974071302130321021303210923192302130321021a7327170417531))).map Grid.toRows)
private def box27686_20_gram140_run0 : Option (Grid 12) := box27686_20_gram140_run0Rows.map Grid.ofRows
private theorem box27686_20_gram140_run0_eq : (box27686_20_gram139_left.bind (run row27686Orientation.signs 32 0xa47143717031b721732171303210b165907361327031732171302130632032107321702160214370974071302130321021303210923192302130321021a7327170417531)) = box27686_20_gram140_run0 := by decide +kernel

private def box27686_20_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram140_run0.bind (run row27686Orientation.signs 2 0xa4714371))).map Grid.toRows)
private def box27686_20_gram140_run32 : Option (Grid 12) := box27686_20_gram140_run32Rows.map Grid.ofRows
private theorem box27686_20_gram140_run32_eq : (box27686_20_gram140_run0.bind (run row27686Orientation.signs 2 0xa4714371)) = box27686_20_gram140_run32 := by decide +kernel

private theorem box27686_20_gram140_run : box27686_20_gram139_left.bind (run row27686Orientation.signs 34 0xa47143717031b721732171303210b165907361327031732171302130632032107321702160214370974071302130321021303210923192302130321021a7327170417531) = box27686_20_gram140_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa47143717031b721732171303210b165907361327031732171302130632032107321702160214370974071302130321021303210923192302130321021a7327170417531 box27686_20_gram140_run0_eq (box27686_20_gram140_run32_eq)

private def box27686_20_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram140_run32 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram140_left : Option (Grid 12) := box27686_20_gram140_leftRows.map Grid.ofRows
private theorem box27686_20_gram140_left_eq : splitChild? row27686Orientation.signs box27686_20_gram140_run32 0 0 1 10 (138943994674910) false = box27686_20_gram140_left := by decide +kernel

private def box27686_20_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram140_run32 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram140_right : Option (Grid 12) := box27686_20_gram140_rightRows.map Grid.ofRows
private theorem box27686_20_gram140_right_eq : splitChild? row27686Orientation.signs box27686_20_gram140_run32 0 0 1 10 (138943994674910) true = box27686_20_gram140_right := by decide +kernel

private def box27686_20_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram140_left.bind (run row27686Orientation.signs 16 0x98708793987080a38793a041987087a380a38073507375a1a471a341a0419740))).map Grid.toRows)
private def box27686_20_gram141_run0 : Option (Grid 12) := box27686_20_gram141_run0Rows.map Grid.ofRows
private theorem box27686_20_gram141_run0_eq : (box27686_20_gram140_left.bind (run row27686Orientation.signs 16 0x98708793987080a38793a041987087a380a38073507375a1a471a341a0419740)) = box27686_20_gram141_run0 := by decide +kernel

private theorem box27686_20_gram141_run : box27686_20_gram140_left.bind (run row27686Orientation.signs 16 0x98708793987080a38793a041987087a380a38073507375a1a471a341a0419740) = box27686_20_gram141_run0 :=
  box27686_20_gram141_run0_eq

private def box27686_20_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram141_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram141_left : Option (Grid 12) := box27686_20_gram141_leftRows.map Grid.ofRows
private theorem box27686_20_gram141_left_eq : splitChild? row27686Orientation.signs box27686_20_gram141_run0 0 0 1 10 (127490167093844) false = box27686_20_gram141_left := by decide +kernel

private def box27686_20_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram141_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram141_right : Option (Grid 12) := box27686_20_gram141_rightRows.map Grid.ofRows
private theorem box27686_20_gram141_right_eq : splitChild? row27686Orientation.signs box27686_20_gram141_run0 0 0 1 10 (127490167093844) true = box27686_20_gram141_right := by decide +kernel

private def box27686_20_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram141_left.bind (run row27686Orientation.signs 5 0xa094a983a471a051a341))).map Grid.toRows)
private def box27686_20_gram142_run0 : Option (Grid 12) := box27686_20_gram142_run0Rows.map Grid.ofRows
private theorem box27686_20_gram142_run0_eq : (box27686_20_gram141_left.bind (run row27686Orientation.signs 5 0xa094a983a471a051a341)) = box27686_20_gram142_run0 := by decide +kernel

private theorem box27686_20_gram142_run : box27686_20_gram141_left.bind (run row27686Orientation.signs 5 0xa094a983a471a051a341) = box27686_20_gram142_run0 :=
  box27686_20_gram142_run0_eq

def box27686_20_gram142 : Tree 12 := .close 5 0xa094a983a471a051a341
private theorem box27686_20_gram142_checked : box27686_20_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram141_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram142_run (by decide +kernel)

private def box27686_20_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram141_right.bind (run row27686Orientation.signs 6 0x73a887939870a37080a7a051))).map Grid.toRows)
private def box27686_20_gram143_run0 : Option (Grid 12) := box27686_20_gram143_run0Rows.map Grid.ofRows
private theorem box27686_20_gram143_run0_eq : (box27686_20_gram141_right.bind (run row27686Orientation.signs 6 0x73a887939870a37080a7a051)) = box27686_20_gram143_run0 := by decide +kernel

private theorem box27686_20_gram143_run : box27686_20_gram141_right.bind (run row27686Orientation.signs 6 0x73a887939870a37080a7a051) = box27686_20_gram143_run0 :=
  box27686_20_gram143_run0_eq

def box27686_20_gram143 : Tree 12 := .close 6 0x73a887939870a37080a7a051
private theorem box27686_20_gram143_checked : box27686_20_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram141_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram143_run (by decide +kernel)

def box27686_20_gram141 : Tree 12 := .split 16 0x98708793987080a38793a041987087a380a38073507375a1a471a341a0419740 1 10 (127490167093844) box27686_20_gram142 box27686_20_gram143
private theorem box27686_20_gram141_checked : box27686_20_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram140_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram141_run box27686_20_gram141_left_eq box27686_20_gram141_right_eq box27686_20_gram142_checked box27686_20_gram143_checked

private def box27686_20_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram140_right.bind (run row27686Orientation.signs 10 0x5321987087a380a352739173507375a1a341a041))).map Grid.toRows)
private def box27686_20_gram144_run0 : Option (Grid 12) := box27686_20_gram144_run0Rows.map Grid.ofRows
private theorem box27686_20_gram144_run0_eq : (box27686_20_gram140_right.bind (run row27686Orientation.signs 10 0x5321987087a380a352739173507375a1a341a041)) = box27686_20_gram144_run0 := by decide +kernel

private theorem box27686_20_gram144_run : box27686_20_gram140_right.bind (run row27686Orientation.signs 10 0x5321987087a380a352739173507375a1a341a041) = box27686_20_gram144_run0 :=
  box27686_20_gram144_run0_eq

private def box27686_20_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram144_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram144_left : Option (Grid 12) := box27686_20_gram144_leftRows.map Grid.ofRows
private theorem box27686_20_gram144_left_eq : splitChild? row27686Orientation.signs box27686_20_gram144_run0 0 0 1 10 (150397822255976) false = box27686_20_gram144_left := by decide +kernel

private def box27686_20_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram144_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram144_right : Option (Grid 12) := box27686_20_gram144_rightRows.map Grid.ofRows
private theorem box27686_20_gram144_right_eq : splitChild? row27686Orientation.signs box27686_20_gram144_run0 0 0 1 10 (150397822255976) true = box27686_20_gram144_right := by decide +kernel

private def box27686_20_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram144_left.bind (run row27686Orientation.signs 22 0xa094a983a471a341a490a970a370713073a88793a9839073a041a321a3709740a27340a1a471a271a351a051))).map Grid.toRows)
private def box27686_20_gram145_run0 : Option (Grid 12) := box27686_20_gram145_run0Rows.map Grid.ofRows
private theorem box27686_20_gram145_run0_eq : (box27686_20_gram144_left.bind (run row27686Orientation.signs 22 0xa094a983a471a341a490a970a370713073a88793a9839073a041a321a3709740a27340a1a471a271a351a051)) = box27686_20_gram145_run0 := by decide +kernel

private theorem box27686_20_gram145_run : box27686_20_gram144_left.bind (run row27686Orientation.signs 22 0xa094a983a471a341a490a970a370713073a88793a9839073a041a321a3709740a27340a1a471a271a351a051) = box27686_20_gram145_run0 :=
  box27686_20_gram145_run0_eq

def box27686_20_gram145 : Tree 12 := .close 22 0xa094a983a471a341a490a970a370713073a88793a9839073a041a321a3709740a27340a1a471a271a351a051
private theorem box27686_20_gram145_checked : box27686_20_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram144_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram145_run (by decide +kernel)

private def box27686_20_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram144_right.bind (run row27686Orientation.signs 32 0xa9b8ba73b7637653b792ba32b2818271a35163218130b3a9b39880a780a38793b193a9839873a27392735371a351a0415321a9709870974087a3a983527375a140a1a471a351a051))).map Grid.toRows)
private def box27686_20_gram146_run0 : Option (Grid 12) := box27686_20_gram146_run0Rows.map Grid.ofRows
private theorem box27686_20_gram146_run0_eq : (box27686_20_gram144_right.bind (run row27686Orientation.signs 32 0xa9b8ba73b7637653b792ba32b2818271a35163218130b3a9b39880a780a38793b193a9839873a27392735371a351a0415321a9709870974087a3a983527375a140a1a471a351a051)) = box27686_20_gram146_run0 := by decide +kernel

private def box27686_20_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram146_run0.bind (run row27686Orientation.signs 4 0xa9b8ba73b7637653))).map Grid.toRows)
private def box27686_20_gram146_run32 : Option (Grid 12) := box27686_20_gram146_run32Rows.map Grid.ofRows
private theorem box27686_20_gram146_run32_eq : (box27686_20_gram146_run0.bind (run row27686Orientation.signs 4 0xa9b8ba73b7637653)) = box27686_20_gram146_run32 := by decide +kernel

private theorem box27686_20_gram146_run : box27686_20_gram144_right.bind (run row27686Orientation.signs 36 0xa9b8ba73b7637653b792ba32b2818271a35163218130b3a9b39880a780a38793b193a9839873a27392735371a351a0415321a9709870974087a3a983527375a140a1a471a351a051) = box27686_20_gram146_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa9b8ba73b7637653b792ba32b2818271a35163218130b3a9b39880a780a38793b193a9839873a27392735371a351a0415321a9709870974087a3a983527375a140a1a471a351a051 box27686_20_gram146_run0_eq (box27686_20_gram146_run32_eq)

def box27686_20_gram146 : Tree 12 := .close 36 0xa9b8ba73b7637653b792ba32b2818271a35163218130b3a9b39880a780a38793b193a9839873a27392735371a351a0415321a9709870974087a3a983527375a140a1a471a351a051
private theorem box27686_20_gram146_checked : box27686_20_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram144_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram146_run (by decide +kernel)

def box27686_20_gram144 : Tree 12 := .split 10 0x5321987087a380a352739173507375a1a341a041 1 10 (150397822255976) box27686_20_gram145 box27686_20_gram146
private theorem box27686_20_gram144_checked : box27686_20_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram140_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram144_run box27686_20_gram144_left_eq box27686_20_gram144_right_eq box27686_20_gram145_checked box27686_20_gram146_checked

def box27686_20_gram140 : Tree 12 := .split 34 0xa47143717031b721732171303210b165907361327031732171302130632032107321702160214370974071302130321021303210923192302130321021a7327170417531 1 10 (138943994674910) box27686_20_gram141 box27686_20_gram144
theorem box27686_20_gram140_checked : box27686_20_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram139_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram140_run box27686_20_gram140_left_eq box27686_20_gram140_right_eq box27686_20_gram141_checked box27686_20_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
