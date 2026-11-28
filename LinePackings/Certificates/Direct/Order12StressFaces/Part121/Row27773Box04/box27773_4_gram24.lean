module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box04.Bounds

/-! # Gram checks for row 27773 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27773_4_gram24_run : box27773_4_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_4_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_4_gram0_right

private def box27773_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram0_right 0 0 1 2 (84267444761791) false).map Grid.toRows)
private def box27773_4_gram24_left : Option (Grid 12) := box27773_4_gram24_leftRows.map Grid.ofRows
private theorem box27773_4_gram24_left_eq : splitChild? row27773Orientation.signs box27773_4_gram0_right 0 0 1 2 (84267444761791) false = box27773_4_gram24_left := by decide +kernel

private def box27773_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram0_right 0 0 1 2 (84267444761791) true).map Grid.toRows)
private def box27773_4_gram24_right : Option (Grid 12) := box27773_4_gram24_rightRows.map Grid.ofRows
private theorem box27773_4_gram24_right_eq : splitChild? row27773Orientation.signs box27773_4_gram0_right 0 0 1 2 (84267444761791) true = box27773_4_gram24_right := by decide +kernel

private def box27773_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram24_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
private def box27773_4_gram25_run0 : Option (Grid 12) := box27773_4_gram25_run0Rows.map Grid.ofRows
private theorem box27773_4_gram25_run0_eq : (box27773_4_gram24_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_4_gram25_run0 := by decide +kernel

private theorem box27773_4_gram25_run : box27773_4_gram24_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_4_gram25_run0 :=
  box27773_4_gram25_run0_eq

private def box27773_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram25_run0 0 0 0 5 (159850790940001) false).map Grid.toRows)
private def box27773_4_gram25_left : Option (Grid 12) := box27773_4_gram25_leftRows.map Grid.ofRows
private theorem box27773_4_gram25_left_eq : splitChild? row27773Orientation.signs box27773_4_gram25_run0 0 0 0 5 (159850790940001) false = box27773_4_gram25_left := by decide +kernel

private def box27773_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram25_run0 0 0 0 5 (159850790940001) true).map Grid.toRows)
private def box27773_4_gram25_right : Option (Grid 12) := box27773_4_gram25_rightRows.map Grid.ofRows
private theorem box27773_4_gram25_right_eq : splitChild? row27773Orientation.signs box27773_4_gram25_run0 0 0 0 5 (159850790940001) true = box27773_4_gram25_right := by decide +kernel

private def box27773_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram25_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_4_gram26_run0 : Option (Grid 12) := box27773_4_gram26_run0Rows.map Grid.ofRows
private theorem box27773_4_gram26_run0_eq : (box27773_4_gram25_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_4_gram26_run0 := by decide +kernel

private theorem box27773_4_gram26_run : box27773_4_gram25_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_4_gram26_run0 :=
  box27773_4_gram26_run0_eq

private def box27773_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram26_run0 0 0 1 2 (51086192344850) false).map Grid.toRows)
private def box27773_4_gram26_left : Option (Grid 12) := box27773_4_gram26_leftRows.map Grid.ofRows
private theorem box27773_4_gram26_left_eq : splitChild? row27773Orientation.signs box27773_4_gram26_run0 0 0 1 2 (51086192344850) false = box27773_4_gram26_left := by decide +kernel

private def box27773_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram26_run0 0 0 1 2 (51086192344850) true).map Grid.toRows)
private def box27773_4_gram26_right : Option (Grid 12) := box27773_4_gram26_rightRows.map Grid.ofRows
private theorem box27773_4_gram26_right_eq : splitChild? row27773Orientation.signs box27773_4_gram26_run0 0 0 1 2 (51086192344850) true = box27773_4_gram26_right := by decide +kernel

private def box27773_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram26_left.bind (run row27773Orientation.signs 4 0x7642a28182714251))).map Grid.toRows)
private def box27773_4_gram27_run0 : Option (Grid 12) := box27773_4_gram27_run0Rows.map Grid.ofRows
private theorem box27773_4_gram27_run0_eq : (box27773_4_gram26_left.bind (run row27773Orientation.signs 4 0x7642a28182714251)) = box27773_4_gram27_run0 := by decide +kernel

private theorem box27773_4_gram27_run : box27773_4_gram26_left.bind (run row27773Orientation.signs 4 0x7642a28182714251) = box27773_4_gram27_run0 :=
  box27773_4_gram27_run0_eq

private def box27773_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram27_run0 0 0 0 5 (136958655073413) false).map Grid.toRows)
private def box27773_4_gram27_left : Option (Grid 12) := box27773_4_gram27_leftRows.map Grid.ofRows
private theorem box27773_4_gram27_left_eq : splitChild? row27773Orientation.signs box27773_4_gram27_run0 0 0 0 5 (136958655073413) false = box27773_4_gram27_left := by decide +kernel

private def box27773_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram27_run0 0 0 0 5 (136958655073413) true).map Grid.toRows)
private def box27773_4_gram27_right : Option (Grid 12) := box27773_4_gram27_rightRows.map Grid.ofRows
private theorem box27773_4_gram27_right_eq : splitChild? row27773Orientation.signs box27773_4_gram27_run0 0 0 0 5 (136958655073413) true = box27773_4_gram27_right := by decide +kernel

private def box27773_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram27_left.bind (run row27773Orientation.signs 8 0x61507642425160213250615053105210))).map Grid.toRows)
private def box27773_4_gram28_run0 : Option (Grid 12) := box27773_4_gram28_run0Rows.map Grid.ofRows
private theorem box27773_4_gram28_run0_eq : (box27773_4_gram27_left.bind (run row27773Orientation.signs 8 0x61507642425160213250615053105210)) = box27773_4_gram28_run0 := by decide +kernel

private theorem box27773_4_gram28_run : box27773_4_gram27_left.bind (run row27773Orientation.signs 8 0x61507642425160213250615053105210) = box27773_4_gram28_run0 :=
  box27773_4_gram28_run0_eq

private def box27773_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram28_run0 0 0 1 2 (34495566136380) false).map Grid.toRows)
private def box27773_4_gram28_left : Option (Grid 12) := box27773_4_gram28_leftRows.map Grid.ofRows
private theorem box27773_4_gram28_left_eq : splitChild? row27773Orientation.signs box27773_4_gram28_run0 0 0 1 2 (34495566136380) false = box27773_4_gram28_left := by decide +kernel

private def box27773_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram28_run0 0 0 1 2 (34495566136380) true).map Grid.toRows)
private def box27773_4_gram28_right : Option (Grid 12) := box27773_4_gram28_rightRows.map Grid.ofRows
private theorem box27773_4_gram28_right_eq : splitChild? row27773Orientation.signs box27773_4_gram28_run0 0 0 1 2 (34495566136380) true = box27773_4_gram28_right := by decide +kernel

private def box27773_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram28_left.bind (run row27773Orientation.signs 19 0x21a8a2b6a16561a28132a2818271a621a2b6b2648132a281a671827142517621612052103210))).map Grid.toRows)
private def box27773_4_gram29_run0 : Option (Grid 12) := box27773_4_gram29_run0Rows.map Grid.ofRows
private theorem box27773_4_gram29_run0_eq : (box27773_4_gram28_left.bind (run row27773Orientation.signs 19 0x21a8a2b6a16561a28132a2818271a621a2b6b2648132a281a671827142517621612052103210)) = box27773_4_gram29_run0 := by decide +kernel

private theorem box27773_4_gram29_run : box27773_4_gram28_left.bind (run row27773Orientation.signs 19 0x21a8a2b6a16561a28132a2818271a621a2b6b2648132a281a671827142517621612052103210) = box27773_4_gram29_run0 :=
  box27773_4_gram29_run0_eq

def box27773_4_gram29 : Tree 12 := .close 19 0x21a8a2b6a16561a28132a2818271a621a2b6b2648132a281a671827142517621612052103210
private theorem box27773_4_gram29_checked : box27773_4_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box27773_4_gram29_run (by decide +kernel)

private def box27773_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram28_right.bind (run row27773Orientation.signs 30 0x21a5a2655263a1826372813282a1a28182716321a265a16561a2813282a1a2818271a621a640a265a06561528132a281a67182717621a02152103210))).map Grid.toRows)
private def box27773_4_gram30_run0 : Option (Grid 12) := box27773_4_gram30_run0Rows.map Grid.ofRows
private theorem box27773_4_gram30_run0_eq : (box27773_4_gram28_right.bind (run row27773Orientation.signs 30 0x21a5a2655263a1826372813282a1a28182716321a265a16561a2813282a1a2818271a621a640a265a06561528132a281a67182717621a02152103210)) = box27773_4_gram30_run0 := by decide +kernel

private theorem box27773_4_gram30_run : box27773_4_gram28_right.bind (run row27773Orientation.signs 30 0x21a5a2655263a1826372813282a1a28182716321a265a16561a2813282a1a2818271a621a640a265a06561528132a281a67182717621a02152103210) = box27773_4_gram30_run0 :=
  box27773_4_gram30_run0_eq

def box27773_4_gram30 : Tree 12 := .close 30 0x21a5a2655263a1826372813282a1a28182716321a265a16561a2813282a1a2818271a621a640a265a06561528132a281a67182717621a02152103210
private theorem box27773_4_gram30_checked : box27773_4_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box27773_4_gram30_run (by decide +kernel)

def box27773_4_gram28 : Tree 12 := .split 8 0x61507642425160213250615053105210 1 2 (34495566136380) box27773_4_gram29 box27773_4_gram30
private theorem box27773_4_gram28_checked : box27773_4_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box27773_4_gram28_run box27773_4_gram28_left_eq box27773_4_gram28_right_eq box27773_4_gram29_checked box27773_4_gram30_checked

private def box27773_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram27_right.bind (run row27773Orientation.signs 32 0xa2b65094b264905353414031a621439061509540531043104210a2b65094b264905353414031a62160214390954043104210a2b6905353414031a62143906150954053104310a2b65094b26490535341403143909540431042109053534140314390954053104310905350435341403143909540431090535043a671534140317621439061509540431090535341403143909540431090535043534140316021439061509540431090535043534140314390954090434390431090534051435095405310))).map Grid.toRows)
private def box27773_4_gram31_run0 : Option (Grid 12) := box27773_4_gram31_run0Rows.map Grid.ofRows
private theorem box27773_4_gram31_run0_eq : (box27773_4_gram27_right.bind (run row27773Orientation.signs 32 0xa2b65094b264905353414031a621439061509540531043104210a2b65094b264905353414031a62160214390954043104210a2b6905353414031a62143906150954053104310a2b65094b26490535341403143909540431042109053534140314390954053104310905350435341403143909540431090535043a671534140317621439061509540431090535341403143909540431090535043534140316021439061509540431090535043534140314390954090434390431090534051435095405310)) = box27773_4_gram31_run0 := by decide +kernel

private def box27773_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram31_run0.bind (run row27773Orientation.signs 32 0xa2b65094b264905353414031a621439061509540531043104210a2b65094b264905353414031a62160214390954043104210a2b6905353414031a62143906150954053104310a2b65094b26490535341403143909540431042109053534140314390954053104310905350435341403143909540431090535043a6715341403176214390))).map Grid.toRows)
private def box27773_4_gram31_run32 : Option (Grid 12) := box27773_4_gram31_run32Rows.map Grid.ofRows
private theorem box27773_4_gram31_run32_eq : (box27773_4_gram31_run0.bind (run row27773Orientation.signs 32 0xa2b65094b264905353414031a621439061509540531043104210a2b65094b264905353414031a62160214390954043104210a2b6905353414031a62143906150954053104310a2b65094b26490535341403143909540431042109053534140314390954053104310905350435341403143909540431090535043a6715341403176214390)) = box27773_4_gram31_run32 := by decide +kernel

private def box27773_4_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram31_run32.bind (run row27773Orientation.signs 32 0xa2b65094b264905353414031a621439061509540531043104210a2b65094b264905353414031a62160214390954043104210a2b6905353414031a6214390615095405310))).map Grid.toRows)
private def box27773_4_gram31_run64 : Option (Grid 12) := box27773_4_gram31_run64Rows.map Grid.ofRows
private theorem box27773_4_gram31_run64_eq : (box27773_4_gram31_run32.bind (run row27773Orientation.signs 32 0xa2b65094b264905353414031a621439061509540531043104210a2b65094b264905353414031a62160214390954043104210a2b6905353414031a6214390615095405310)) = box27773_4_gram31_run64 := by decide +kernel

private def box27773_4_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram31_run64.bind (run row27773Orientation.signs 2 0xa2b65094))).map Grid.toRows)
private def box27773_4_gram31_run96 : Option (Grid 12) := box27773_4_gram31_run96Rows.map Grid.ofRows
private theorem box27773_4_gram31_run96_eq : (box27773_4_gram31_run64.bind (run row27773Orientation.signs 2 0xa2b65094)) = box27773_4_gram31_run96 := by decide +kernel

private theorem box27773_4_gram31_run : box27773_4_gram27_right.bind (run row27773Orientation.signs 98 0xa2b65094b264905353414031a621439061509540531043104210a2b65094b264905353414031a62160214390954043104210a2b6905353414031a62143906150954053104310a2b65094b26490535341403143909540431042109053534140314390954053104310905350435341403143909540431090535043a671534140317621439061509540431090535341403143909540431090535043534140316021439061509540431090535043534140314390954090434390431090534051435095405310) = box27773_4_gram31_run96 :=
  run_from_eq row27773Orientation.signs 32 66 0xa2b65094b264905353414031a621439061509540531043104210a2b65094b264905353414031a62160214390954043104210a2b6905353414031a62143906150954053104310a2b65094b26490535341403143909540431042109053534140314390954053104310905350435341403143909540431090535043a671534140317621439061509540431090535341403143909540431090535043534140316021439061509540431090535043534140314390954090434390431090534051435095405310 box27773_4_gram31_run0_eq (run_from_eq row27773Orientation.signs 32 34 0xa2b65094b264905353414031a621439061509540531043104210a2b65094b264905353414031a62160214390954043104210a2b6905353414031a62143906150954053104310a2b65094b26490535341403143909540431042109053534140314390954053104310905350435341403143909540431090535043a6715341403176214390 box27773_4_gram31_run32_eq (run_from_eq row27773Orientation.signs 32 2 0xa2b65094b264905353414031a621439061509540531043104210a2b65094b264905353414031a62160214390954043104210a2b6905353414031a6214390615095405310 box27773_4_gram31_run64_eq (box27773_4_gram31_run96_eq)))

private def box27773_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram31_run96 0 0 1 2 (34495566136380) false).map Grid.toRows)
private def box27773_4_gram31_left : Option (Grid 12) := box27773_4_gram31_leftRows.map Grid.ofRows
private theorem box27773_4_gram31_left_eq : splitChild? row27773Orientation.signs box27773_4_gram31_run96 0 0 1 2 (34495566136380) false = box27773_4_gram31_left := by decide +kernel

private def box27773_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram31_run96 0 0 1 2 (34495566136380) true).map Grid.toRows)
private def box27773_4_gram31_right : Option (Grid 12) := box27773_4_gram31_rightRows.map Grid.ofRows
private theorem box27773_4_gram31_right_eq : splitChild? row27773Orientation.signs box27773_4_gram31_run96 0 0 1 2 (34495566136380) true = box27773_4_gram31_right := by decide +kernel

private def box27773_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram31_left.bind (run row27773Orientation.signs 32 0x70627632703276a1a78132716051a721a62173216321615063403240431073a871a8a387a2b6427660a5a365a1655094b2647354905361a26472813282a1a2818271534142314031a721a621762173216321a02143906150954063403240531043104210a2b6427660a55094b264905361a264728132a281827153414031a6217621a02160214390954061205310431042103210))).map Grid.toRows)
private def box27773_4_gram32_run0 : Option (Grid 12) := box27773_4_gram32_run0Rows.map Grid.ofRows
private theorem box27773_4_gram32_run0_eq : (box27773_4_gram31_left.bind (run row27773Orientation.signs 32 0x70627632703276a1a78132716051a721a62173216321615063403240431073a871a8a387a2b6427660a5a365a1655094b2647354905361a26472813282a1a2818271534142314031a721a621762173216321a02143906150954063403240531043104210a2b6427660a55094b264905361a264728132a281827153414031a6217621a02160214390954061205310431042103210)) = box27773_4_gram32_run0 := by decide +kernel

private def box27773_4_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram32_run0.bind (run row27773Orientation.signs 32 0x70627632703276a1a78132716051a721a62173216321615063403240431073a871a8a387a2b6427660a5a365a1655094b2647354905361a26472813282a1a2818271534142314031a721a621762173216321a021))).map Grid.toRows)
private def box27773_4_gram32_run32 : Option (Grid 12) := box27773_4_gram32_run32Rows.map Grid.ofRows
private theorem box27773_4_gram32_run32_eq : (box27773_4_gram32_run0.bind (run row27773Orientation.signs 32 0x70627632703276a1a78132716051a721a62173216321615063403240431073a871a8a387a2b6427660a5a365a1655094b2647354905361a26472813282a1a2818271534142314031a721a621762173216321a021)) = box27773_4_gram32_run32 := by decide +kernel

private def box27773_4_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram32_run32.bind (run row27773Orientation.signs 10 0x70627632703276a1a78132716051a721a6217321))).map Grid.toRows)
private def box27773_4_gram32_run64 : Option (Grid 12) := box27773_4_gram32_run64Rows.map Grid.ofRows
private theorem box27773_4_gram32_run64_eq : (box27773_4_gram32_run32.bind (run row27773Orientation.signs 10 0x70627632703276a1a78132716051a721a6217321)) = box27773_4_gram32_run64 := by decide +kernel

private theorem box27773_4_gram32_run : box27773_4_gram31_left.bind (run row27773Orientation.signs 74 0x70627632703276a1a78132716051a721a62173216321615063403240431073a871a8a387a2b6427660a5a365a1655094b2647354905361a26472813282a1a2818271534142314031a721a621762173216321a02143906150954063403240531043104210a2b6427660a55094b264905361a264728132a281827153414031a6217621a02160214390954061205310431042103210) = box27773_4_gram32_run64 :=
  run_from_eq row27773Orientation.signs 32 42 0x70627632703276a1a78132716051a721a62173216321615063403240431073a871a8a387a2b6427660a5a365a1655094b2647354905361a26472813282a1a2818271534142314031a721a621762173216321a02143906150954063403240531043104210a2b6427660a55094b264905361a264728132a281827153414031a6217621a02160214390954061205310431042103210 box27773_4_gram32_run0_eq (run_from_eq row27773Orientation.signs 32 10 0x70627632703276a1a78132716051a721a62173216321615063403240431073a871a8a387a2b6427660a5a365a1655094b2647354905361a26472813282a1a2818271534142314031a721a621762173216321a021 box27773_4_gram32_run32_eq (box27773_4_gram32_run64_eq))

def box27773_4_gram32 : Tree 12 := .close 74 0x70627632703276a1a78132716051a721a62173216321615063403240431073a871a8a387a2b6427660a5a365a1655094b2647354905361a26472813282a1a2818271534142314031a721a621762173216321a02143906150954063403240531043104210a2b6427660a55094b264905361a264728132a281827153414031a6217621a02160214390954061205310431042103210
private theorem box27773_4_gram32_checked : box27773_4_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box27773_4_gram32_run (by decide +kernel)

private def box27773_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram31_right.bind (run row27773Orientation.signs 3 0x21a8a2655210))).map Grid.toRows)
private def box27773_4_gram33_run0 : Option (Grid 12) := box27773_4_gram33_run0Rows.map Grid.ofRows
private theorem box27773_4_gram33_run0_eq : (box27773_4_gram31_right.bind (run row27773Orientation.signs 3 0x21a8a2655210)) = box27773_4_gram33_run0 := by decide +kernel

private theorem box27773_4_gram33_run : box27773_4_gram31_right.bind (run row27773Orientation.signs 3 0x21a8a2655210) = box27773_4_gram33_run0 :=
  box27773_4_gram33_run0_eq

def box27773_4_gram33 : Tree 12 := .close 3 0x21a8a2655210
private theorem box27773_4_gram33_checked : box27773_4_gram33.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box27773_4_gram33_run (by decide +kernel)

def box27773_4_gram31 : Tree 12 := .split 98 0xa2b65094b264905353414031a621439061509540531043104210a2b65094b264905353414031a62160214390954043104210a2b6905353414031a62143906150954053104310a2b65094b26490535341403143909540431042109053534140314390954053104310905350435341403143909540431090535043a671534140317621439061509540431090535341403143909540431090535043534140316021439061509540431090535043534140314390954090434390431090534051435095405310 1 2 (34495566136380) box27773_4_gram32 box27773_4_gram33
private theorem box27773_4_gram31_checked : box27773_4_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box27773_4_gram31_run box27773_4_gram31_left_eq box27773_4_gram31_right_eq box27773_4_gram32_checked box27773_4_gram33_checked

def box27773_4_gram27 : Tree 12 := .split 4 0x7642a28182714251 0 5 (136958655073413) box27773_4_gram28 box27773_4_gram31
private theorem box27773_4_gram27_checked : box27773_4_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box27773_4_gram27_run box27773_4_gram27_left_eq box27773_4_gram27_right_eq box27773_4_gram28_checked box27773_4_gram31_checked

private def box27773_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram26_right.bind (run row27773Orientation.signs 5 0x63727642a271a3213210))).map Grid.toRows)
private def box27773_4_gram34_run0 : Option (Grid 12) := box27773_4_gram34_run0Rows.map Grid.ofRows
private theorem box27773_4_gram34_run0_eq : (box27773_4_gram26_right.bind (run row27773Orientation.signs 5 0x63727642a271a3213210)) = box27773_4_gram34_run0 := by decide +kernel

private theorem box27773_4_gram34_run : box27773_4_gram26_right.bind (run row27773Orientation.signs 5 0x63727642a271a3213210) = box27773_4_gram34_run0 :=
  box27773_4_gram34_run0_eq

private def box27773_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram34_run0 0 0 0 5 (136958655073413) false).map Grid.toRows)
private def box27773_4_gram34_left : Option (Grid 12) := box27773_4_gram34_leftRows.map Grid.ofRows
private theorem box27773_4_gram34_left_eq : splitChild? row27773Orientation.signs box27773_4_gram34_run0 0 0 0 5 (136958655073413) false = box27773_4_gram34_left := by decide +kernel

private def box27773_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram34_run0 0 0 0 5 (136958655073413) true).map Grid.toRows)
private def box27773_4_gram34_right : Option (Grid 12) := box27773_4_gram34_rightRows.map Grid.ofRows
private theorem box27773_4_gram34_right_eq : splitChild? row27773Orientation.signs box27773_4_gram34_run0 0 0 0 5 (136958655073413) true = box27773_4_gram34_right := by decide +kernel

private def box27773_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram34_left.bind (run row27773Orientation.signs 4 0xa265915053105210))).map Grid.toRows)
private def box27773_4_gram35_run0 : Option (Grid 12) := box27773_4_gram35_run0Rows.map Grid.ofRows
private theorem box27773_4_gram35_run0_eq : (box27773_4_gram34_left.bind (run row27773Orientation.signs 4 0xa265915053105210)) = box27773_4_gram35_run0 := by decide +kernel

private theorem box27773_4_gram35_run : box27773_4_gram34_left.bind (run row27773Orientation.signs 4 0xa265915053105210) = box27773_4_gram35_run0 :=
  box27773_4_gram35_run0_eq

private def box27773_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram35_run0 0 0 1 2 (67676818553320) false).map Grid.toRows)
private def box27773_4_gram35_left : Option (Grid 12) := box27773_4_gram35_leftRows.map Grid.ofRows
private theorem box27773_4_gram35_left_eq : splitChild? row27773Orientation.signs box27773_4_gram35_run0 0 0 1 2 (67676818553320) false = box27773_4_gram35_left := by decide +kernel

private def box27773_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram35_run0 0 0 1 2 (67676818553320) true).map Grid.toRows)
private def box27773_4_gram35_right : Option (Grid 12) := box27773_4_gram35_rightRows.map Grid.ofRows
private theorem box27773_4_gram35_right_eq : splitChild? row27773Orientation.signs box27773_4_gram35_run0 0 0 1 2 (67676818553320) true = box27773_4_gram35_right := by decide +kernel

private def box27773_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram35_left.bind (run row27773Orientation.signs 10 0xa253a38282a1a281a321a265a621615282715210))).map Grid.toRows)
private def box27773_4_gram36_run0 : Option (Grid 12) := box27773_4_gram36_run0Rows.map Grid.ofRows
private theorem box27773_4_gram36_run0_eq : (box27773_4_gram35_left.bind (run row27773Orientation.signs 10 0xa253a38282a1a281a321a265a621615282715210)) = box27773_4_gram36_run0 := by decide +kernel

private theorem box27773_4_gram36_run : box27773_4_gram35_left.bind (run row27773Orientation.signs 10 0xa253a38282a1a281a321a265a621615282715210) = box27773_4_gram36_run0 :=
  box27773_4_gram36_run0_eq

def box27773_4_gram36 : Tree 12 := .close 10 0xa253a38282a1a281a321a265a621615282715210
private theorem box27773_4_gram36_checked : box27773_4_gram36.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box27773_4_gram36_run (by decide +kernel)

private def box27773_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram35_right.bind (run row27773Orientation.signs 32 0x52b652a6b2a3b593a382b35282a18271a621a321a287b5a671949753b253813282a1a721a62173a8b5a6a265813282a1a271a721a621a321a265a653635261527532a271a32152103210))).map Grid.toRows)
private def box27773_4_gram37_run0 : Option (Grid 12) := box27773_4_gram37_run0Rows.map Grid.ofRows
private theorem box27773_4_gram37_run0_eq : (box27773_4_gram35_right.bind (run row27773Orientation.signs 32 0x52b652a6b2a3b593a382b35282a18271a621a321a287b5a671949753b253813282a1a721a62173a8b5a6a265813282a1a271a721a621a321a265a653635261527532a271a32152103210)) = box27773_4_gram37_run0 := by decide +kernel

private def box27773_4_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram37_run0.bind (run row27773Orientation.signs 5 0x52b652a6b2a3b593a382))).map Grid.toRows)
private def box27773_4_gram37_run32 : Option (Grid 12) := box27773_4_gram37_run32Rows.map Grid.ofRows
private theorem box27773_4_gram37_run32_eq : (box27773_4_gram37_run0.bind (run row27773Orientation.signs 5 0x52b652a6b2a3b593a382)) = box27773_4_gram37_run32 := by decide +kernel

private theorem box27773_4_gram37_run : box27773_4_gram35_right.bind (run row27773Orientation.signs 37 0x52b652a6b2a3b593a382b35282a18271a621a321a287b5a671949753b253813282a1a721a62173a8b5a6a265813282a1a271a721a621a321a265a653635261527532a271a32152103210) = box27773_4_gram37_run32 :=
  run_from_eq row27773Orientation.signs 32 5 0x52b652a6b2a3b593a382b35282a18271a621a321a287b5a671949753b253813282a1a721a62173a8b5a6a265813282a1a271a721a621a321a265a653635261527532a271a32152103210 box27773_4_gram37_run0_eq (box27773_4_gram37_run32_eq)

def box27773_4_gram37 : Tree 12 := .close 37 0x52b652a6b2a3b593a382b35282a18271a621a321a287b5a671949753b253813282a1a721a62173a8b5a6a265813282a1a271a721a621a321a265a653635261527532a271a32152103210
private theorem box27773_4_gram37_checked : box27773_4_gram37.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box27773_4_gram37_run (by decide +kernel)

def box27773_4_gram35 : Tree 12 := .split 4 0xa265915053105210 1 2 (67676818553320) box27773_4_gram36 box27773_4_gram37
private theorem box27773_4_gram35_checked : box27773_4_gram35.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram34_left = true :=
  Tree.checkToFrom_split_eq box27773_4_gram35_run box27773_4_gram35_left_eq box27773_4_gram35_right_eq box27773_4_gram36_checked box27773_4_gram37_checked

private def box27773_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram34_right.bind (run row27773Orientation.signs 32 0x706276a1a781a671a76170516051762161a7a17671949753754350436172a7815341762143906150431073a876a5719497539053754350436072a781705153414031a72143909540431073a876a5a26571947094975390537543524391434031a721a32143909540431073a8a26590535243a271534142314031a721a32143909540a2655243904353414231a621439061504310a265a653905363526052605140514350954053105210))).map Grid.toRows)
private def box27773_4_gram38_run0 : Option (Grid 12) := box27773_4_gram38_run0Rows.map Grid.ofRows
private theorem box27773_4_gram38_run0_eq : (box27773_4_gram34_right.bind (run row27773Orientation.signs 32 0x706276a1a781a671a76170516051762161a7a17671949753754350436172a7815341762143906150431073a876a5719497539053754350436072a781705153414031a72143909540431073a876a5a26571947094975390537543524391434031a721a32143909540431073a8a26590535243a271534142314031a721a32143909540a2655243904353414231a621439061504310a265a653905363526052605140514350954053105210)) = box27773_4_gram38_run0 := by decide +kernel

private def box27773_4_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram38_run0.bind (run row27773Orientation.signs 32 0x706276a1a781a671a76170516051762161a7a17671949753754350436172a7815341762143906150431073a876a5719497539053754350436072a781705153414031a72143909540431073a876a5a26571947094975390537543524391434031a721a321439095404310))).map Grid.toRows)
private def box27773_4_gram38_run32 : Option (Grid 12) := box27773_4_gram38_run32Rows.map Grid.ofRows
private theorem box27773_4_gram38_run32_eq : (box27773_4_gram38_run0.bind (run row27773Orientation.signs 32 0x706276a1a781a671a76170516051762161a7a17671949753754350436172a7815341762143906150431073a876a5719497539053754350436072a781705153414031a72143909540431073a876a5a26571947094975390537543524391434031a721a321439095404310)) = box27773_4_gram38_run32 := by decide +kernel

private def box27773_4_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram38_run32.bind (run row27773Orientation.signs 21 0x706276a1a781a671a76170516051762161a7a17671949753754350436172a78153417621439061504310))).map Grid.toRows)
private def box27773_4_gram38_run64 : Option (Grid 12) := box27773_4_gram38_run64Rows.map Grid.ofRows
private theorem box27773_4_gram38_run64_eq : (box27773_4_gram38_run32.bind (run row27773Orientation.signs 21 0x706276a1a781a671a76170516051762161a7a17671949753754350436172a78153417621439061504310)) = box27773_4_gram38_run64 := by decide +kernel

private theorem box27773_4_gram38_run : box27773_4_gram34_right.bind (run row27773Orientation.signs 85 0x706276a1a781a671a76170516051762161a7a17671949753754350436172a7815341762143906150431073a876a5719497539053754350436072a781705153414031a72143909540431073a876a5a26571947094975390537543524391434031a721a32143909540431073a8a26590535243a271534142314031a721a32143909540a2655243904353414231a621439061504310a265a653905363526052605140514350954053105210) = box27773_4_gram38_run64 :=
  run_from_eq row27773Orientation.signs 32 53 0x706276a1a781a671a76170516051762161a7a17671949753754350436172a7815341762143906150431073a876a5719497539053754350436072a781705153414031a72143909540431073a876a5a26571947094975390537543524391434031a721a32143909540431073a8a26590535243a271534142314031a721a32143909540a2655243904353414231a621439061504310a265a653905363526052605140514350954053105210 box27773_4_gram38_run0_eq (run_from_eq row27773Orientation.signs 32 21 0x706276a1a781a671a76170516051762161a7a17671949753754350436172a7815341762143906150431073a876a5719497539053754350436072a781705153414031a72143909540431073a876a5a26571947094975390537543524391434031a721a321439095404310 box27773_4_gram38_run32_eq (box27773_4_gram38_run64_eq))

def box27773_4_gram38 : Tree 12 := .close 85 0x706276a1a781a671a76170516051762161a7a17671949753754350436172a7815341762143906150431073a876a5719497539053754350436072a781705153414031a72143909540431073a876a5a26571947094975390537543524391434031a721a32143909540431073a8a26590535243a271534142314031a721a32143909540a2655243904353414231a621439061504310a265a653905363526052605140514350954053105210
private theorem box27773_4_gram38_checked : box27773_4_gram38.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box27773_4_gram38_run (by decide +kernel)

def box27773_4_gram34 : Tree 12 := .split 5 0x63727642a271a3213210 0 5 (136958655073413) box27773_4_gram35 box27773_4_gram38
private theorem box27773_4_gram34_checked : box27773_4_gram34.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box27773_4_gram34_run box27773_4_gram34_left_eq box27773_4_gram34_right_eq box27773_4_gram35_checked box27773_4_gram38_checked

def box27773_4_gram26 : Tree 12 := .split 1 0x4051 1 2 (51086192344850) box27773_4_gram27 box27773_4_gram34
private theorem box27773_4_gram26_checked : box27773_4_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box27773_4_gram26_run box27773_4_gram26_left_eq box27773_4_gram26_right_eq box27773_4_gram27_checked box27773_4_gram34_checked

private def box27773_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram25_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_4_gram39_run0 : Option (Grid 12) := box27773_4_gram39_run0Rows.map Grid.ofRows
private theorem box27773_4_gram39_run0_eq : (box27773_4_gram25_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_4_gram39_run0 := by decide +kernel

private theorem box27773_4_gram39_run : box27773_4_gram25_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_4_gram39_run0 :=
  box27773_4_gram39_run0_eq

private def box27773_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram39_run0 0 0 1 2 (51086192344850) false).map Grid.toRows)
private def box27773_4_gram39_left : Option (Grid 12) := box27773_4_gram39_leftRows.map Grid.ofRows
private theorem box27773_4_gram39_left_eq : splitChild? row27773Orientation.signs box27773_4_gram39_run0 0 0 1 2 (51086192344850) false = box27773_4_gram39_left := by decide +kernel

private def box27773_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram39_run0 0 0 1 2 (51086192344850) true).map Grid.toRows)
private def box27773_4_gram39_right : Option (Grid 12) := box27773_4_gram39_rightRows.map Grid.ofRows
private theorem box27773_4_gram39_right_eq : splitChild? row27773Orientation.signs box27773_4_gram39_run0 0 0 1 2 (51086192344850) true = box27773_4_gram39_right := by decide +kernel

private theorem box27773_4_gram40_run : box27773_4_gram39_left.bind (run row27773Orientation.signs 0 0x0) = box27773_4_gram39_left :=
  run_from_zero row27773Orientation.signs 0 box27773_4_gram39_left

private def box27773_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram39_left 0 0 0 5 (182742926806589) false).map Grid.toRows)
private def box27773_4_gram40_left : Option (Grid 12) := box27773_4_gram40_leftRows.map Grid.ofRows
private theorem box27773_4_gram40_left_eq : splitChild? row27773Orientation.signs box27773_4_gram39_left 0 0 0 5 (182742926806589) false = box27773_4_gram40_left := by decide +kernel

private def box27773_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_4_gram39_left 0 0 0 5 (182742926806589) true).map Grid.toRows)
private def box27773_4_gram40_right : Option (Grid 12) := box27773_4_gram40_rightRows.map Grid.ofRows
private theorem box27773_4_gram40_right_eq : splitChild? row27773Orientation.signs box27773_4_gram39_left 0 0 0 5 (182742926806589) true = box27773_4_gram40_right := by decide +kernel

private def box27773_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram40_left.bind (run row27773Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27773_4_gram41_run0 : Option (Grid 12) := box27773_4_gram41_run0Rows.map Grid.ofRows
private theorem box27773_4_gram41_run0_eq : (box27773_4_gram40_left.bind (run row27773Orientation.signs 3 0x304143505310)) = box27773_4_gram41_run0 := by decide +kernel

private theorem box27773_4_gram41_run : box27773_4_gram40_left.bind (run row27773Orientation.signs 3 0x304143505310) = box27773_4_gram41_run0 :=
  box27773_4_gram41_run0_eq

def box27773_4_gram41 : Tree 12 := .close 3 0x304143505310
private theorem box27773_4_gram41_checked : box27773_4_gram41.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box27773_4_gram41_run (by decide +kernel)

private def box27773_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram40_right.bind (run row27773Orientation.signs 3 0x543143505340))).map Grid.toRows)
private def box27773_4_gram42_run0 : Option (Grid 12) := box27773_4_gram42_run0Rows.map Grid.ofRows
private theorem box27773_4_gram42_run0_eq : (box27773_4_gram40_right.bind (run row27773Orientation.signs 3 0x543143505340)) = box27773_4_gram42_run0 := by decide +kernel

private theorem box27773_4_gram42_run : box27773_4_gram40_right.bind (run row27773Orientation.signs 3 0x543143505340) = box27773_4_gram42_run0 :=
  box27773_4_gram42_run0_eq

def box27773_4_gram42 : Tree 12 := .close 3 0x543143505340
private theorem box27773_4_gram42_checked : box27773_4_gram42.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box27773_4_gram42_run (by decide +kernel)

def box27773_4_gram40 : Tree 12 := .split 0 0x0 0 5 (182742926806589) box27773_4_gram41 box27773_4_gram42
private theorem box27773_4_gram40_checked : box27773_4_gram40.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram39_left = true :=
  Tree.checkToFrom_split_eq box27773_4_gram40_run box27773_4_gram40_left_eq box27773_4_gram40_right_eq box27773_4_gram41_checked box27773_4_gram42_checked

private def box27773_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram39_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_4_gram43_run0 : Option (Grid 12) := box27773_4_gram43_run0Rows.map Grid.ofRows
private theorem box27773_4_gram43_run0_eq : (box27773_4_gram39_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_4_gram43_run0 := by decide +kernel

private theorem box27773_4_gram43_run : box27773_4_gram39_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_4_gram43_run0 :=
  box27773_4_gram43_run0_eq

def box27773_4_gram43 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_4_gram43_checked : box27773_4_gram43.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram39_right = true :=
  Tree.checkToFrom_close_eq box27773_4_gram43_run (by decide +kernel)

def box27773_4_gram39 : Tree 12 := .split 2 0x43904051 1 2 (51086192344850) box27773_4_gram40 box27773_4_gram43
private theorem box27773_4_gram39_checked : box27773_4_gram39.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box27773_4_gram39_run box27773_4_gram39_left_eq box27773_4_gram39_right_eq box27773_4_gram40_checked box27773_4_gram43_checked

def box27773_4_gram25 : Tree 12 := .split 2 0xa2878271 0 5 (159850790940001) box27773_4_gram26 box27773_4_gram39
private theorem box27773_4_gram25_checked : box27773_4_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box27773_4_gram25_run box27773_4_gram25_left_eq box27773_4_gram25_right_eq box27773_4_gram26_checked box27773_4_gram39_checked

private def box27773_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram24_right.bind (run row27773Orientation.signs 32 0x61a26182813286a182a1a2818231a62186212130321061a5a162614282a1a28142518231a621213052103210a26561528132a28152418231a621502121303210a2656152a2818271a2515241213052103210))).map Grid.toRows)
private def box27773_4_gram44_run0 : Option (Grid 12) := box27773_4_gram44_run0Rows.map Grid.ofRows
private theorem box27773_4_gram44_run0_eq : (box27773_4_gram24_right.bind (run row27773Orientation.signs 32 0x61a26182813286a182a1a2818231a62186212130321061a5a162614282a1a28142518231a621213052103210a26561528132a28152418231a621502121303210a2656152a2818271a2515241213052103210)) = box27773_4_gram44_run0 := by decide +kernel

private def box27773_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_4_gram44_run0.bind (run row27773Orientation.signs 9 0x61a26182813286a182a1a2818231a6218621))).map Grid.toRows)
private def box27773_4_gram44_run32 : Option (Grid 12) := box27773_4_gram44_run32Rows.map Grid.ofRows
private theorem box27773_4_gram44_run32_eq : (box27773_4_gram44_run0.bind (run row27773Orientation.signs 9 0x61a26182813286a182a1a2818231a6218621)) = box27773_4_gram44_run32 := by decide +kernel

private theorem box27773_4_gram44_run : box27773_4_gram24_right.bind (run row27773Orientation.signs 41 0x61a26182813286a182a1a2818231a62186212130321061a5a162614282a1a28142518231a621213052103210a26561528132a28152418231a621502121303210a2656152a2818271a2515241213052103210) = box27773_4_gram44_run32 :=
  run_from_eq row27773Orientation.signs 32 9 0x61a26182813286a182a1a2818231a62186212130321061a5a162614282a1a28142518231a621213052103210a26561528132a28152418231a621502121303210a2656152a2818271a2515241213052103210 box27773_4_gram44_run0_eq (box27773_4_gram44_run32_eq)

def box27773_4_gram44 : Tree 12 := .close 41 0x61a26182813286a182a1a2818231a62186212130321061a5a162614282a1a28142518231a621213052103210a26561528132a28152418231a621502121303210a2656152a2818271a2515241213052103210
private theorem box27773_4_gram44_checked : box27773_4_gram44.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box27773_4_gram44_run (by decide +kernel)

def box27773_4_gram24 : Tree 12 := .split 0 0x0 1 2 (84267444761791) box27773_4_gram25 box27773_4_gram44
theorem box27773_4_gram24_checked : box27773_4_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_4_gram24_run box27773_4_gram24_left_eq box27773_4_gram24_right_eq box27773_4_gram25_checked box27773_4_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
