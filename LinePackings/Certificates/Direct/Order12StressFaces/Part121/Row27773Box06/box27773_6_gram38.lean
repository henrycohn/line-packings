module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box06.Bounds

/-! # Gram checks for row 27773 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27773_6_gram38_run : box27773_6_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_6_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_6_gram0_right

private def box27773_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram0_right 0 0 1 2 (85889272239705) false).map Grid.toRows)
private def box27773_6_gram38_left : Option (Grid 12) := box27773_6_gram38_leftRows.map Grid.ofRows
private theorem box27773_6_gram38_left_eq : splitChild? row27773Orientation.signs box27773_6_gram0_right 0 0 1 2 (85889272239705) false = box27773_6_gram38_left := by decide +kernel

private def box27773_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram0_right 0 0 1 2 (85889272239705) true).map Grid.toRows)
private def box27773_6_gram38_right : Option (Grid 12) := box27773_6_gram38_rightRows.map Grid.ofRows
private theorem box27773_6_gram38_right_eq : splitChild? row27773Orientation.signs box27773_6_gram0_right 0 0 1 2 (85889272239705) true = box27773_6_gram38_right := by decide +kernel

private def box27773_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram38_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
private def box27773_6_gram39_run0 : Option (Grid 12) := box27773_6_gram39_run0Rows.map Grid.ofRows
private theorem box27773_6_gram39_run0_eq : (box27773_6_gram38_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_6_gram39_run0 := by decide +kernel

private theorem box27773_6_gram39_run : box27773_6_gram38_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_6_gram39_run0 :=
  box27773_6_gram39_run0_eq

private def box27773_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram39_run0 0 0 0 5 (160910657686000) false).map Grid.toRows)
private def box27773_6_gram39_left : Option (Grid 12) := box27773_6_gram39_leftRows.map Grid.ofRows
private theorem box27773_6_gram39_left_eq : splitChild? row27773Orientation.signs box27773_6_gram39_run0 0 0 0 5 (160910657686000) false = box27773_6_gram39_left := by decide +kernel

private def box27773_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram39_run0 0 0 0 5 (160910657686000) true).map Grid.toRows)
private def box27773_6_gram39_right : Option (Grid 12) := box27773_6_gram39_rightRows.map Grid.ofRows
private theorem box27773_6_gram39_right_eq : splitChild? row27773Orientation.signs box27773_6_gram39_run0 0 0 0 5 (160910657686000) true = box27773_6_gram39_right := by decide +kernel

private def box27773_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram39_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_6_gram40_run0 : Option (Grid 12) := box27773_6_gram40_run0Rows.map Grid.ofRows
private theorem box27773_6_gram40_run0_eq : (box27773_6_gram39_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_6_gram40_run0 := by decide +kernel

private theorem box27773_6_gram40_run : box27773_6_gram39_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_6_gram40_run0 :=
  box27773_6_gram40_run0_eq

private def box27773_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram40_run0 0 0 1 2 (52976690162841) false).map Grid.toRows)
private def box27773_6_gram40_left : Option (Grid 12) := box27773_6_gram40_leftRows.map Grid.ofRows
private theorem box27773_6_gram40_left_eq : splitChild? row27773Orientation.signs box27773_6_gram40_run0 0 0 1 2 (52976690162841) false = box27773_6_gram40_left := by decide +kernel

private def box27773_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram40_run0 0 0 1 2 (52976690162841) true).map Grid.toRows)
private def box27773_6_gram40_right : Option (Grid 12) := box27773_6_gram40_rightRows.map Grid.ofRows
private theorem box27773_6_gram40_right_eq : splitChild? row27773Orientation.signs box27773_6_gram40_run0 0 0 1 2 (52976690162841) true = box27773_6_gram40_right := by decide +kernel

private def box27773_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram40_left.bind (run row27773Orientation.signs 6 0xa0217642a281827163203210))).map Grid.toRows)
private def box27773_6_gram41_run0 : Option (Grid 12) := box27773_6_gram41_run0Rows.map Grid.ofRows
private theorem box27773_6_gram41_run0_eq : (box27773_6_gram40_left.bind (run row27773Orientation.signs 6 0xa0217642a281827163203210)) = box27773_6_gram41_run0 := by decide +kernel

private theorem box27773_6_gram41_run : box27773_6_gram40_left.bind (run row27773Orientation.signs 6 0xa0217642a281827163203210) = box27773_6_gram41_run0 :=
  box27773_6_gram41_run0_eq

private def box27773_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram41_run0 0 0 0 5 (138179019285479) false).map Grid.toRows)
private def box27773_6_gram41_left : Option (Grid 12) := box27773_6_gram41_leftRows.map Grid.ofRows
private theorem box27773_6_gram41_left_eq : splitChild? row27773Orientation.signs box27773_6_gram41_run0 0 0 0 5 (138179019285479) false = box27773_6_gram41_left := by decide +kernel

private def box27773_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram41_run0 0 0 0 5 (138179019285479) true).map Grid.toRows)
private def box27773_6_gram41_right : Option (Grid 12) := box27773_6_gram41_rightRows.map Grid.ofRows
private theorem box27773_6_gram41_right_eq : splitChild? row27773Orientation.signs box27773_6_gram41_run0 0 0 0 5 (138179019285479) true = box27773_6_gram41_right := by decide +kernel

private def box27773_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram41_left.bind (run row27773Orientation.signs 14 0xa640a0654390a640a49543509540a065905360524051325053105210))).map Grid.toRows)
private def box27773_6_gram42_run0 : Option (Grid 12) := box27773_6_gram42_run0Rows.map Grid.ofRows
private theorem box27773_6_gram42_run0_eq : (box27773_6_gram41_left.bind (run row27773Orientation.signs 14 0xa640a0654390a640a49543509540a065905360524051325053105210)) = box27773_6_gram42_run0 := by decide +kernel

private theorem box27773_6_gram42_run : box27773_6_gram41_left.bind (run row27773Orientation.signs 14 0xa640a0654390a640a49543509540a065905360524051325053105210) = box27773_6_gram42_run0 :=
  box27773_6_gram42_run0_eq

private def box27773_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram42_run0 0 0 1 2 (36520399124409) false).map Grid.toRows)
private def box27773_6_gram42_left : Option (Grid 12) := box27773_6_gram42_leftRows.map Grid.ofRows
private theorem box27773_6_gram42_left_eq : splitChild? row27773Orientation.signs box27773_6_gram42_run0 0 0 1 2 (36520399124409) false = box27773_6_gram42_left := by decide +kernel

private def box27773_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram42_run0 0 0 1 2 (36520399124409) true).map Grid.toRows)
private def box27773_6_gram42_right : Option (Grid 12) := box27773_6_gram42_rightRows.map Grid.ofRows
private theorem box27773_6_gram42_right_eq : splitChild? row27773Orientation.signs box27773_6_gram42_run0 0 0 1 2 (36520399124409) true = box27773_6_gram42_right := by decide +kernel

private def box27773_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram42_left.bind (run row27773Orientation.signs 32 0xa05353a2a382a06282a1a2818271327173a8a2b6a365a16561a260727042813282a1a2818271a721a621a3216321a0216340a2b64276a16561a2813282a1a2818271a6217621a2b6b26470646472615260528132a281a671827142517621612052103210))).map Grid.toRows)
private def box27773_6_gram43_run0 : Option (Grid 12) := box27773_6_gram43_run0Rows.map Grid.ofRows
private theorem box27773_6_gram43_run0_eq : (box27773_6_gram42_left.bind (run row27773Orientation.signs 32 0xa05353a2a382a06282a1a2818271327173a8a2b6a365a16561a260727042813282a1a2818271a721a621a3216321a0216340a2b64276a16561a2813282a1a2818271a6217621a2b6b26470646472615260528132a281a671827142517621612052103210)) = box27773_6_gram43_run0 := by decide +kernel

private def box27773_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram43_run0.bind (run row27773Orientation.signs 18 0xa05353a2a382a06282a1a2818271327173a8a2b6a365a16561a260727042813282a1a281))).map Grid.toRows)
private def box27773_6_gram43_run32 : Option (Grid 12) := box27773_6_gram43_run32Rows.map Grid.ofRows
private theorem box27773_6_gram43_run32_eq : (box27773_6_gram43_run0.bind (run row27773Orientation.signs 18 0xa05353a2a382a06282a1a2818271327173a8a2b6a365a16561a260727042813282a1a281)) = box27773_6_gram43_run32 := by decide +kernel

private theorem box27773_6_gram43_run : box27773_6_gram42_left.bind (run row27773Orientation.signs 50 0xa05353a2a382a06282a1a2818271327173a8a2b6a365a16561a260727042813282a1a2818271a721a621a3216321a0216340a2b64276a16561a2813282a1a2818271a6217621a2b6b26470646472615260528132a281a671827142517621612052103210) = box27773_6_gram43_run32 :=
  run_from_eq row27773Orientation.signs 32 18 0xa05353a2a382a06282a1a2818271327173a8a2b6a365a16561a260727042813282a1a2818271a721a621a3216321a0216340a2b64276a16561a2813282a1a2818271a6217621a2b6b26470646472615260528132a281a671827142517621612052103210 box27773_6_gram43_run0_eq (box27773_6_gram43_run32_eq)

def box27773_6_gram43 : Tree 12 := .close 50 0xa05353a2a382a06282a1a2818271327173a8a2b6a365a16561a260727042813282a1a2818271a721a621a3216321a0216340a2b64276a16561a2813282a1a2818271a6217621a2b6b26470646472615260528132a281a671827142517621612052103210
private theorem box27773_6_gram43_checked : box27773_6_gram43.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram43_run (by decide +kernel)

private def box27773_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram42_right.bind (run row27773Orientation.signs 32 0xa172a78121a8a265a16571545263754361a243727532813282a1a281827142516321615073a8a265a165526361a2813282a1a28182716051a721a32161506340a265a165526361a2813282a1a28182716051a62163216150a265a165526361a2813282a1a28182716051a621632161a26372813282a1a2818271813282a18271a265813282a18271a621a265615281328271732152103210))).map Grid.toRows)
private def box27773_6_gram44_run0 : Option (Grid 12) := box27773_6_gram44_run0Rows.map Grid.ofRows
private theorem box27773_6_gram44_run0_eq : (box27773_6_gram42_right.bind (run row27773Orientation.signs 32 0xa172a78121a8a265a16571545263754361a243727532813282a1a281827142516321615073a8a265a165526361a2813282a1a28182716051a721a32161506340a265a165526361a2813282a1a28182716051a62163216150a265a165526361a2813282a1a28182716051a621632161a26372813282a1a2818271813282a18271a265813282a18271a621a265615281328271732152103210)) = box27773_6_gram44_run0 := by decide +kernel

private def box27773_6_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram44_run0.bind (run row27773Orientation.signs 32 0xa172a78121a8a265a16571545263754361a243727532813282a1a281827142516321615073a8a265a165526361a2813282a1a28182716051a721a32161506340a265a165526361a2813282a1a28182716051a62163216150))).map Grid.toRows)
private def box27773_6_gram44_run32 : Option (Grid 12) := box27773_6_gram44_run32Rows.map Grid.ofRows
private theorem box27773_6_gram44_run32_eq : (box27773_6_gram44_run0.bind (run row27773Orientation.signs 32 0xa172a78121a8a265a16571545263754361a243727532813282a1a281827142516321615073a8a265a165526361a2813282a1a28182716051a721a32161506340a265a165526361a2813282a1a28182716051a62163216150)) = box27773_6_gram44_run32 := by decide +kernel

private def box27773_6_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram44_run32.bind (run row27773Orientation.signs 12 0xa172a78121a8a265a16571545263754361a2437275328132))).map Grid.toRows)
private def box27773_6_gram44_run64 : Option (Grid 12) := box27773_6_gram44_run64Rows.map Grid.ofRows
private theorem box27773_6_gram44_run64_eq : (box27773_6_gram44_run32.bind (run row27773Orientation.signs 12 0xa172a78121a8a265a16571545263754361a2437275328132)) = box27773_6_gram44_run64 := by decide +kernel

private theorem box27773_6_gram44_run : box27773_6_gram42_right.bind (run row27773Orientation.signs 76 0xa172a78121a8a265a16571545263754361a243727532813282a1a281827142516321615073a8a265a165526361a2813282a1a28182716051a721a32161506340a265a165526361a2813282a1a28182716051a62163216150a265a165526361a2813282a1a28182716051a621632161a26372813282a1a2818271813282a18271a265813282a18271a621a265615281328271732152103210) = box27773_6_gram44_run64 :=
  run_from_eq row27773Orientation.signs 32 44 0xa172a78121a8a265a16571545263754361a243727532813282a1a281827142516321615073a8a265a165526361a2813282a1a28182716051a721a32161506340a265a165526361a2813282a1a28182716051a62163216150a265a165526361a2813282a1a28182716051a621632161a26372813282a1a2818271813282a18271a265813282a18271a621a265615281328271732152103210 box27773_6_gram44_run0_eq (run_from_eq row27773Orientation.signs 32 12 0xa172a78121a8a265a16571545263754361a243727532813282a1a281827142516321615073a8a265a165526361a2813282a1a28182716051a721a32161506340a265a165526361a2813282a1a28182716051a62163216150 box27773_6_gram44_run32_eq (box27773_6_gram44_run64_eq))

def box27773_6_gram44 : Tree 12 := .close 76 0xa172a78121a8a265a16571545263754361a243727532813282a1a281827142516321615073a8a265a165526361a2813282a1a28182716051a721a32161506340a265a165526361a2813282a1a28182716051a62163216150a265a165526361a2813282a1a28182716051a621632161a26372813282a1a2818271813282a18271a265813282a18271a621a265615281328271732152103210
private theorem box27773_6_gram44_checked : box27773_6_gram44.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram44_run (by decide +kernel)

def box27773_6_gram42 : Tree 12 := .split 14 0xa640a0654390a640a49543509540a065905360524051325053105210 1 2 (36520399124409) box27773_6_gram43 box27773_6_gram44
private theorem box27773_6_gram42_checked : box27773_6_gram42.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box27773_6_gram42_run box27773_6_gram42_left_eq box27773_6_gram42_right_eq box27773_6_gram43_checked box27773_6_gram44_checked

private def box27773_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram41_right.bind (run row27773Orientation.signs 32 0xa0655094905353414031a6214390954053104310a2b65094b2649053534140314390615095405310431050949053a671534140317621602143906150954053104310421050949053534140314390954053104310509490535341403160214390954053104310509490535341403143906150954053104310509490535341403143909540431050949053534140316021439095404310905350435341403143906150954043109053534140314390954090434390431090534051435095405310))).map Grid.toRows)
private def box27773_6_gram45_run0 : Option (Grid 12) := box27773_6_gram45_run0Rows.map Grid.ofRows
private theorem box27773_6_gram45_run0_eq : (box27773_6_gram41_right.bind (run row27773Orientation.signs 32 0xa0655094905353414031a6214390954053104310a2b65094b2649053534140314390615095405310431050949053a671534140317621602143906150954053104310421050949053534140314390954053104310509490535341403160214390954053104310509490535341403143906150954053104310509490535341403143909540431050949053534140316021439095404310905350435341403143906150954043109053534140314390954090434390431090534051435095405310)) = box27773_6_gram45_run0 := by decide +kernel

private def box27773_6_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram45_run0.bind (run row27773Orientation.signs 32 0xa0655094905353414031a6214390954053104310a2b65094b2649053534140314390615095405310431050949053a6715341403176216021439061509540531043104210509490535341403143909540531043105094905353414031602143909540531043105094905353414031439061509540531043105094905353414031))).map Grid.toRows)
private def box27773_6_gram45_run32 : Option (Grid 12) := box27773_6_gram45_run32Rows.map Grid.ofRows
private theorem box27773_6_gram45_run32_eq : (box27773_6_gram45_run0.bind (run row27773Orientation.signs 32 0xa0655094905353414031a6214390954053104310a2b65094b2649053534140314390615095405310431050949053a6715341403176216021439061509540531043104210509490535341403143909540531043105094905353414031602143909540531043105094905353414031439061509540531043105094905353414031)) = box27773_6_gram45_run32 := by decide +kernel

private def box27773_6_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram45_run32.bind (run row27773Orientation.signs 32 0xa0655094905353414031a6214390954053104310a2b65094b2649053534140314390615095405310431050949053a67153414031762160214390615095405310))).map Grid.toRows)
private def box27773_6_gram45_run64 : Option (Grid 12) := box27773_6_gram45_run64Rows.map Grid.ofRows
private theorem box27773_6_gram45_run64_eq : (box27773_6_gram45_run32.bind (run row27773Orientation.signs 32 0xa0655094905353414031a6214390954053104310a2b65094b2649053534140314390615095405310431050949053a67153414031762160214390615095405310)) = box27773_6_gram45_run64 := by decide +kernel

private theorem box27773_6_gram45_run : box27773_6_gram41_right.bind (run row27773Orientation.signs 96 0xa0655094905353414031a6214390954053104310a2b65094b2649053534140314390615095405310431050949053a671534140317621602143906150954053104310421050949053534140314390954053104310509490535341403160214390954053104310509490535341403143906150954053104310509490535341403143909540431050949053534140316021439095404310905350435341403143906150954043109053534140314390954090434390431090534051435095405310) = box27773_6_gram45_run64 :=
  run_from_eq row27773Orientation.signs 32 64 0xa0655094905353414031a6214390954053104310a2b65094b2649053534140314390615095405310431050949053a671534140317621602143906150954053104310421050949053534140314390954053104310509490535341403160214390954053104310509490535341403143906150954053104310509490535341403143909540431050949053534140316021439095404310905350435341403143906150954043109053534140314390954090434390431090534051435095405310 box27773_6_gram45_run0_eq (run_from_eq row27773Orientation.signs 32 32 0xa0655094905353414031a6214390954053104310a2b65094b2649053534140314390615095405310431050949053a6715341403176216021439061509540531043104210509490535341403143909540531043105094905353414031602143909540531043105094905353414031439061509540531043105094905353414031 box27773_6_gram45_run32_eq (box27773_6_gram45_run64_eq))

private def box27773_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram45_run64 0 0 1 2 (36520399124409) false).map Grid.toRows)
private def box27773_6_gram45_left : Option (Grid 12) := box27773_6_gram45_leftRows.map Grid.ofRows
private theorem box27773_6_gram45_left_eq : splitChild? row27773Orientation.signs box27773_6_gram45_run64 0 0 1 2 (36520399124409) false = box27773_6_gram45_left := by decide +kernel

private def box27773_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram45_run64 0 0 1 2 (36520399124409) true).map Grid.toRows)
private def box27773_6_gram45_right : Option (Grid 12) := box27773_6_gram45_rightRows.map Grid.ofRows
private theorem box27773_6_gram45_right_eq : splitChild? row27773Orientation.signs box27773_6_gram45_run64 0 0 1 2 (36520399124409) true = box27773_6_gram45_right := by decide +kernel

private def box27773_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram45_left.bind (run row27773Orientation.signs 32 0x217471542154527342737543753271325341423173214390324043105210421073a84276a36550949053647240515341a721a6217621a3214390615095406340531043104210a2b660a55094b26490536472a2818271405153414031a621a021602143909540612053104310a21042103210))).map Grid.toRows)
private def box27773_6_gram46_run0 : Option (Grid 12) := box27773_6_gram46_run0Rows.map Grid.ofRows
private theorem box27773_6_gram46_run0_eq : (box27773_6_gram45_left.bind (run row27773Orientation.signs 32 0x217471542154527342737543753271325341423173214390324043105210421073a84276a36550949053647240515341a721a6217621a3214390615095406340531043104210a2b660a55094b26490536472a2818271405153414031a621a021602143909540612053104310a21042103210)) = box27773_6_gram46_run0 := by decide +kernel

private def box27773_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram46_run0.bind (run row27773Orientation.signs 25 0x217471542154527342737543753271325341423173214390324043105210421073a84276a36550949053647240515341a721))).map Grid.toRows)
private def box27773_6_gram46_run32 : Option (Grid 12) := box27773_6_gram46_run32Rows.map Grid.ofRows
private theorem box27773_6_gram46_run32_eq : (box27773_6_gram46_run0.bind (run row27773Orientation.signs 25 0x217471542154527342737543753271325341423173214390324043105210421073a84276a36550949053647240515341a721)) = box27773_6_gram46_run32 := by decide +kernel

private theorem box27773_6_gram46_run : box27773_6_gram45_left.bind (run row27773Orientation.signs 57 0x217471542154527342737543753271325341423173214390324043105210421073a84276a36550949053647240515341a721a6217621a3214390615095406340531043104210a2b660a55094b26490536472a2818271405153414031a621a021602143909540612053104310a21042103210) = box27773_6_gram46_run32 :=
  run_from_eq row27773Orientation.signs 32 25 0x217471542154527342737543753271325341423173214390324043105210421073a84276a36550949053647240515341a721a6217621a3214390615095406340531043104210a2b660a55094b26490536472a2818271405153414031a621a021602143909540612053104310a21042103210 box27773_6_gram46_run0_eq (box27773_6_gram46_run32_eq)

def box27773_6_gram46 : Tree 12 := .close 57 0x217471542154527342737543753271325341423173214390324043105210421073a84276a36550949053647240515341a721a6217621a3214390615095406340531043104210a2b660a55094b26490536472a2818271405153414031a621a021602143909540612053104310a21042103210
private theorem box27773_6_gram46_checked : box27773_6_gram46.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram46_run (by decide +kernel)

private def box27773_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram45_right.bind (run row27773Orientation.signs 10 0xa182a1626152813282a1a281a265813252103210))).map Grid.toRows)
private def box27773_6_gram47_run0 : Option (Grid 12) := box27773_6_gram47_run0Rows.map Grid.ofRows
private theorem box27773_6_gram47_run0_eq : (box27773_6_gram45_right.bind (run row27773Orientation.signs 10 0xa182a1626152813282a1a281a265813252103210)) = box27773_6_gram47_run0 := by decide +kernel

private theorem box27773_6_gram47_run : box27773_6_gram45_right.bind (run row27773Orientation.signs 10 0xa182a1626152813282a1a281a265813252103210) = box27773_6_gram47_run0 :=
  box27773_6_gram47_run0_eq

def box27773_6_gram47 : Tree 12 := .close 10 0xa182a1626152813282a1a281a265813252103210
private theorem box27773_6_gram47_checked : box27773_6_gram47.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram47_run (by decide +kernel)

def box27773_6_gram45 : Tree 12 := .split 96 0xa0655094905353414031a6214390954053104310a2b65094b2649053534140314390615095405310431050949053a671534140317621602143906150954053104310421050949053534140314390954053104310509490535341403160214390954053104310509490535341403143906150954053104310509490535341403143909540431050949053534140316021439095404310905350435341403143906150954043109053534140314390954090434390431090534051435095405310 1 2 (36520399124409) box27773_6_gram46 box27773_6_gram47
private theorem box27773_6_gram45_checked : box27773_6_gram45.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram45_run box27773_6_gram45_left_eq box27773_6_gram45_right_eq box27773_6_gram46_checked box27773_6_gram47_checked

def box27773_6_gram41 : Tree 12 := .split 6 0xa0217642a281827163203210 0 5 (138179019285479) box27773_6_gram42 box27773_6_gram45
private theorem box27773_6_gram41_checked : box27773_6_gram41.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box27773_6_gram41_run box27773_6_gram41_left_eq box27773_6_gram41_right_eq box27773_6_gram42_checked box27773_6_gram45_checked

private def box27773_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram40_right.bind (run row27773Orientation.signs 3 0x637276423210))).map Grid.toRows)
private def box27773_6_gram48_run0 : Option (Grid 12) := box27773_6_gram48_run0Rows.map Grid.ofRows
private theorem box27773_6_gram48_run0_eq : (box27773_6_gram40_right.bind (run row27773Orientation.signs 3 0x637276423210)) = box27773_6_gram48_run0 := by decide +kernel

private theorem box27773_6_gram48_run : box27773_6_gram40_right.bind (run row27773Orientation.signs 3 0x637276423210) = box27773_6_gram48_run0 :=
  box27773_6_gram48_run0_eq

private def box27773_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram48_run0 0 0 0 5 (138179019285479) false).map Grid.toRows)
private def box27773_6_gram48_left : Option (Grid 12) := box27773_6_gram48_leftRows.map Grid.ofRows
private theorem box27773_6_gram48_left_eq : splitChild? row27773Orientation.signs box27773_6_gram48_run0 0 0 0 5 (138179019285479) false = box27773_6_gram48_left := by decide +kernel

private def box27773_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram48_run0 0 0 0 5 (138179019285479) true).map Grid.toRows)
private def box27773_6_gram48_right : Option (Grid 12) := box27773_6_gram48_rightRows.map Grid.ofRows
private theorem box27773_6_gram48_right_eq : splitChild? row27773Orientation.signs box27773_6_gram48_run0 0 0 0 5 (138179019285479) true = box27773_6_gram48_right := by decide +kernel

private def box27773_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram48_left.bind (run row27773Orientation.signs 2 0x91505310))).map Grid.toRows)
private def box27773_6_gram49_run0 : Option (Grid 12) := box27773_6_gram49_run0Rows.map Grid.ofRows
private theorem box27773_6_gram49_run0_eq : (box27773_6_gram48_left.bind (run row27773Orientation.signs 2 0x91505310)) = box27773_6_gram49_run0 := by decide +kernel

private theorem box27773_6_gram49_run : box27773_6_gram48_left.bind (run row27773Orientation.signs 2 0x91505310) = box27773_6_gram49_run0 :=
  box27773_6_gram49_run0_eq

private def box27773_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram49_run0 0 0 1 2 (69432981201273) false).map Grid.toRows)
private def box27773_6_gram49_left : Option (Grid 12) := box27773_6_gram49_leftRows.map Grid.ofRows
private theorem box27773_6_gram49_left_eq : splitChild? row27773Orientation.signs box27773_6_gram49_run0 0 0 1 2 (69432981201273) false = box27773_6_gram49_left := by decide +kernel

private def box27773_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram49_run0 0 0 1 2 (69432981201273) true).map Grid.toRows)
private def box27773_6_gram49_right : Option (Grid 12) := box27773_6_gram49_rightRows.map Grid.ofRows
private theorem box27773_6_gram49_right_eq : splitChild? row27773Orientation.signs box27773_6_gram49_run0 0 0 1 2 (69432981201273) true = box27773_6_gram49_right := by decide +kernel

private def box27773_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram49_left.bind (run row27773Orientation.signs 25 0x21a7a187a175a765a26571545273a78175417621719497537532713273a8a721a321a265a621a2656152a271732152103210))).map Grid.toRows)
private def box27773_6_gram50_run0 : Option (Grid 12) := box27773_6_gram50_run0Rows.map Grid.ofRows
private theorem box27773_6_gram50_run0_eq : (box27773_6_gram49_left.bind (run row27773Orientation.signs 25 0x21a7a187a175a765a26571545273a78175417621719497537532713273a8a721a321a265a621a2656152a271732152103210)) = box27773_6_gram50_run0 := by decide +kernel

private theorem box27773_6_gram50_run : box27773_6_gram49_left.bind (run row27773Orientation.signs 25 0x21a7a187a175a765a26571545273a78175417621719497537532713273a8a721a321a265a621a2656152a271732152103210) = box27773_6_gram50_run0 :=
  box27773_6_gram50_run0_eq

def box27773_6_gram50 : Tree 12 := .close 25 0x21a7a187a175a765a26571545273a78175417621719497537532713273a8a721a321a265a621a2656152a271732152103210
private theorem box27773_6_gram50_checked : box27773_6_gram50.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram50_run (by decide +kernel)

private def box27773_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram49_right.bind (run row27773Orientation.signs 32 0xb5a6b253b352a621a2818271b5a671949753a62173a8813282a1a2818271a7217194975373a8b2a3813282a1a721a321a265a62160219640a265b264615260527532a27152103210))).map Grid.toRows)
private def box27773_6_gram51_run0 : Option (Grid 12) := box27773_6_gram51_run0Rows.map Grid.ofRows
private theorem box27773_6_gram51_run0_eq : (box27773_6_gram49_right.bind (run row27773Orientation.signs 32 0xb5a6b253b352a621a2818271b5a671949753a62173a8813282a1a2818271a7217194975373a8b2a3813282a1a721a321a265a62160219640a265b264615260527532a27152103210)) = box27773_6_gram51_run0 := by decide +kernel

private def box27773_6_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram51_run0.bind (run row27773Orientation.signs 4 0xb5a6b253b352a621))).map Grid.toRows)
private def box27773_6_gram51_run32 : Option (Grid 12) := box27773_6_gram51_run32Rows.map Grid.ofRows
private theorem box27773_6_gram51_run32_eq : (box27773_6_gram51_run0.bind (run row27773Orientation.signs 4 0xb5a6b253b352a621)) = box27773_6_gram51_run32 := by decide +kernel

private theorem box27773_6_gram51_run : box27773_6_gram49_right.bind (run row27773Orientation.signs 36 0xb5a6b253b352a621a2818271b5a671949753a62173a8813282a1a2818271a7217194975373a8b2a3813282a1a721a321a265a62160219640a265b264615260527532a27152103210) = box27773_6_gram51_run32 :=
  run_from_eq row27773Orientation.signs 32 4 0xb5a6b253b352a621a2818271b5a671949753a62173a8813282a1a2818271a7217194975373a8b2a3813282a1a721a321a265a62160219640a265b264615260527532a27152103210 box27773_6_gram51_run0_eq (box27773_6_gram51_run32_eq)

private def box27773_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram51_run32 0 0 0 5 (126813200085218) false).map Grid.toRows)
private def box27773_6_gram51_left : Option (Grid 12) := box27773_6_gram51_leftRows.map Grid.ofRows
private theorem box27773_6_gram51_left_eq : splitChild? row27773Orientation.signs box27773_6_gram51_run32 0 0 0 5 (126813200085218) false = box27773_6_gram51_left := by decide +kernel

private def box27773_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram51_run32 0 0 0 5 (126813200085218) true).map Grid.toRows)
private def box27773_6_gram51_right : Option (Grid 12) := box27773_6_gram51_rightRows.map Grid.ofRows
private theorem box27773_6_gram51_right_eq : splitChild? row27773Orientation.signs box27773_6_gram51_run32 0 0 0 5 (126813200085218) true = box27773_6_gram51_right := by decide +kernel

private def box27773_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram51_left.bind (run row27773Orientation.signs 32 0xb065b593b09390536053b043b3a2a382a372a781a2818271b490b4504350954063b9b265a265b0657194b59397539053b352635260527532b0324051965053105210))).map Grid.toRows)
private def box27773_6_gram52_run0 : Option (Grid 12) := box27773_6_gram52_run0Rows.map Grid.ofRows
private theorem box27773_6_gram52_run0_eq : (box27773_6_gram51_left.bind (run row27773Orientation.signs 32 0xb065b593b09390536053b043b3a2a382a372a781a2818271b490b4504350954063b9b265a265b0657194b59397539053b352635260527532b0324051965053105210)) = box27773_6_gram52_run0 := by decide +kernel

private def box27773_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram52_run0.bind (run row27773Orientation.signs 1 0xb065))).map Grid.toRows)
private def box27773_6_gram52_run32 : Option (Grid 12) := box27773_6_gram52_run32Rows.map Grid.ofRows
private theorem box27773_6_gram52_run32_eq : (box27773_6_gram52_run0.bind (run row27773Orientation.signs 1 0xb065)) = box27773_6_gram52_run32 := by decide +kernel

private theorem box27773_6_gram52_run : box27773_6_gram51_left.bind (run row27773Orientation.signs 33 0xb065b593b09390536053b043b3a2a382a372a781a2818271b490b4504350954063b9b265a265b0657194b59397539053b352635260527532b0324051965053105210) = box27773_6_gram52_run32 :=
  run_from_eq row27773Orientation.signs 32 1 0xb065b593b09390536053b043b3a2a382a372a781a2818271b490b4504350954063b9b265a265b0657194b59397539053b352635260527532b0324051965053105210 box27773_6_gram52_run0_eq (box27773_6_gram52_run32_eq)

def box27773_6_gram52 : Tree 12 := .close 33 0xb065b593b09390536053b043b3a2a382a372a781a2818271b490b4504350954063b9b265a265b0657194b59397539053b352635260527532b0324051965053105210
private theorem box27773_6_gram52_checked : box27773_6_gram52.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram52_run (by decide +kernel)

private def box27773_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram51_right.bind (run row27773Orientation.signs 25 0xb06560b4b593b0939053b043b342b032b490b45043509540b265b065b593b2539053b3526052b03242514051954053105210))).map Grid.toRows)
private def box27773_6_gram53_run0 : Option (Grid 12) := box27773_6_gram53_run0Rows.map Grid.ofRows
private theorem box27773_6_gram53_run0_eq : (box27773_6_gram51_right.bind (run row27773Orientation.signs 25 0xb06560b4b593b0939053b043b342b032b490b45043509540b265b065b593b2539053b3526052b03242514051954053105210)) = box27773_6_gram53_run0 := by decide +kernel

private theorem box27773_6_gram53_run : box27773_6_gram51_right.bind (run row27773Orientation.signs 25 0xb06560b4b593b0939053b043b342b032b490b45043509540b265b065b593b2539053b3526052b03242514051954053105210) = box27773_6_gram53_run0 :=
  box27773_6_gram53_run0_eq

def box27773_6_gram53 : Tree 12 := .close 25 0xb06560b4b593b0939053b043b342b032b490b45043509540b265b065b593b2539053b3526052b03242514051954053105210
private theorem box27773_6_gram53_checked : box27773_6_gram53.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram53_run (by decide +kernel)

def box27773_6_gram51 : Tree 12 := .split 36 0xb5a6b253b352a621a2818271b5a671949753a62173a8813282a1a2818271a7217194975373a8b2a3813282a1a721a321a265a62160219640a265b264615260527532a27152103210 0 5 (126813200085218) box27773_6_gram52 box27773_6_gram53
private theorem box27773_6_gram51_checked : box27773_6_gram51.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram49_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram51_run box27773_6_gram51_left_eq box27773_6_gram51_right_eq box27773_6_gram52_checked box27773_6_gram53_checked

def box27773_6_gram49 : Tree 12 := .split 2 0x91505310 1 2 (69432981201273) box27773_6_gram50 box27773_6_gram51
private theorem box27773_6_gram49_checked : box27773_6_gram49.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram48_left = true :=
  Tree.checkToFrom_split_eq box27773_6_gram49_run box27773_6_gram49_left_eq box27773_6_gram49_right_eq box27773_6_gram50_checked box27773_6_gram51_checked

private def box27773_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram48_right.bind (run row27773Orientation.signs 32 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a2717051534142314031439095405310431073a87094509497539053754353414031a721a321439095405310431073a8a2657194509497539053754352439143534142314031a721439095405310431073a8a265509490535243534142314031a721a3214390954053104310a265509490535243534142314031a621439061509540431090535043a27153414031439095404310a2659053504353414031439095404310905350436042534142314031439095409043439043109053425140514350954053105210))).map Grid.toRows)
private def box27773_6_gram54_run0 : Option (Grid 12) := box27773_6_gram54_run0Rows.map Grid.ofRows
private theorem box27773_6_gram54_run0_eq : (box27773_6_gram48_right.bind (run row27773Orientation.signs 32 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a2717051534142314031439095405310431073a87094509497539053754353414031a721a321439095405310431073a8a2657194509497539053754352439143534142314031a721439095405310431073a8a265509490535243534142314031a721a3214390954053104310a265509490535243534142314031a621439061509540431090535043a27153414031439095404310a2659053504353414031439095404310905350436042534142314031439095409043439043109053425140514350954053105210)) = box27773_6_gram54_run0 := by decide +kernel

private def box27773_6_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram54_run0.bind (run row27773Orientation.signs 32 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a2717051534142314031439095405310431073a87094509497539053754353414031a721a321439095405310431073a8a2657194509497539053754352439143534142314031a721439095405310431073a8a265509490535243534142314031a721a3214390954053104310a265509490535243534142314031a621439061509540431090535043))).map Grid.toRows)
private def box27773_6_gram54_run32 : Option (Grid 12) := box27773_6_gram54_run32Rows.map Grid.ofRows
private theorem box27773_6_gram54_run32_eq : (box27773_6_gram54_run0.bind (run row27773Orientation.signs 32 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a2717051534142314031439095405310431073a87094509497539053754353414031a721a321439095405310431073a8a2657194509497539053754352439143534142314031a721439095405310431073a8a265509490535243534142314031a721a3214390954053104310a265509490535243534142314031a621439061509540431090535043)) = box27773_6_gram54_run32 := by decide +kernel

private def box27773_6_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram54_run32.bind (run row27773Orientation.signs 32 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a2717051534142314031439095405310431073a87094509497539053754353414031a721a321439095405310431073a8a2657194509497539053754352439143534142314031a721))).map Grid.toRows)
private def box27773_6_gram54_run64 : Option (Grid 12) := box27773_6_gram54_run64Rows.map Grid.ofRows
private theorem box27773_6_gram54_run64_eq : (box27773_6_gram54_run32.bind (run row27773Orientation.signs 32 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a2717051534142314031439095405310431073a87094509497539053754353414031a721a321439095405310431073a8a2657194509497539053754352439143534142314031a721)) = box27773_6_gram54_run64 := by decide +kernel

private def box27773_6_gram54_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram54_run64.bind (run row27773Orientation.signs 32 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a271705153414231))).map Grid.toRows)
private def box27773_6_gram54_run96 : Option (Grid 12) := box27773_6_gram54_run96Rows.map Grid.ofRows
private theorem box27773_6_gram54_run96_eq : (box27773_6_gram54_run64.bind (run row27773Orientation.signs 32 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a271705153414231)) = box27773_6_gram54_run96 := by decide +kernel

private def box27773_6_gram54_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram54_run96.bind (run row27773Orientation.signs 11 0xa2657194509497539053754352435341423140314390))).map Grid.toRows)
private def box27773_6_gram54_run128 : Option (Grid 12) := box27773_6_gram54_run128Rows.map Grid.ofRows
private theorem box27773_6_gram54_run128_eq : (box27773_6_gram54_run96.bind (run row27773Orientation.signs 11 0xa2657194509497539053754352435341423140314390)) = box27773_6_gram54_run128 := by decide +kernel

private theorem box27773_6_gram54_run : box27773_6_gram48_right.bind (run row27773Orientation.signs 139 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a2717051534142314031439095405310431073a87094509497539053754353414031a721a321439095405310431073a8a2657194509497539053754352439143534142314031a721439095405310431073a8a265509490535243534142314031a721a3214390954053104310a265509490535243534142314031a621439061509540431090535043a27153414031439095404310a2659053504353414031439095404310905350436042534142314031439095409043439043109053425140514350954053105210) = box27773_6_gram54_run128 :=
  run_from_eq row27773Orientation.signs 32 107 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a2717051534142314031439095405310431073a87094509497539053754353414031a721a321439095405310431073a8a2657194509497539053754352439143534142314031a721439095405310431073a8a265509490535243534142314031a721a3214390954053104310a265509490535243534142314031a621439061509540431090535043a27153414031439095404310a2659053504353414031439095404310905350436042534142314031439095409043439043109053425140514350954053105210 box27773_6_gram54_run0_eq (run_from_eq row27773Orientation.signs 32 75 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a2717051534142314031439095405310431073a87094509497539053754353414031a721a321439095405310431073a8a2657194509497539053754352439143534142314031a721439095405310431073a8a265509490535243534142314031a721a3214390954053104310a265509490535243534142314031a621439061509540431090535043 box27773_6_gram54_run32_eq (run_from_eq row27773Orientation.signs 32 43 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a2717051534142314031439095405310431073a87094509497539053754353414031a721a321439095405310431073a8a2657194509497539053754352439143534142314031a721 box27773_6_gram54_run64_eq (run_from_eq row27773Orientation.signs 32 11 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a271705153414231 box27773_6_gram54_run96_eq (box27773_6_gram54_run128_eq))))

private def box27773_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram54_run128 0 0 1 2 (69432981201273) false).map Grid.toRows)
private def box27773_6_gram54_left : Option (Grid 12) := box27773_6_gram54_leftRows.map Grid.ofRows
private theorem box27773_6_gram54_left_eq : splitChild? row27773Orientation.signs box27773_6_gram54_run128 0 0 1 2 (69432981201273) false = box27773_6_gram54_left := by decide +kernel

private def box27773_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram54_run128 0 0 1 2 (69432981201273) true).map Grid.toRows)
private def box27773_6_gram54_right : Option (Grid 12) := box27773_6_gram54_rightRows.map Grid.ofRows
private theorem box27773_6_gram54_right_eq : splitChild? row27773Orientation.signs box27773_6_gram54_run128 0 0 1 2 (69432981201273) true = box27773_6_gram54_right := by decide +kernel

private def box27773_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram54_left.bind (run row27773Orientation.signs 13 0xa2535243a38282a1a281827153414231a3214390531043103210))).map Grid.toRows)
private def box27773_6_gram55_run0 : Option (Grid 12) := box27773_6_gram55_run0Rows.map Grid.ofRows
private theorem box27773_6_gram55_run0_eq : (box27773_6_gram54_left.bind (run row27773Orientation.signs 13 0xa2535243a38282a1a281827153414231a3214390531043103210)) = box27773_6_gram55_run0 := by decide +kernel

private theorem box27773_6_gram55_run : box27773_6_gram54_left.bind (run row27773Orientation.signs 13 0xa2535243a38282a1a281827153414231a3214390531043103210) = box27773_6_gram55_run0 :=
  box27773_6_gram55_run0_eq

def box27773_6_gram55 : Tree 12 := .close 13 0xa2535243a38282a1a281827153414231a3214390531043103210
private theorem box27773_6_gram55_checked : box27773_6_gram55.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram55_run (by decide +kernel)

private def box27773_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram54_right.bind (run row27773Orientation.signs 24 0x7162714276a1a78142514231a721a62121a8a175a265719497549753524361527532a781827142314390431052103210))).map Grid.toRows)
private def box27773_6_gram56_run0 : Option (Grid 12) := box27773_6_gram56_run0Rows.map Grid.ofRows
private theorem box27773_6_gram56_run0_eq : (box27773_6_gram54_right.bind (run row27773Orientation.signs 24 0x7162714276a1a78142514231a721a62121a8a175a265719497549753524361527532a781827142314390431052103210)) = box27773_6_gram56_run0 := by decide +kernel

private theorem box27773_6_gram56_run : box27773_6_gram54_right.bind (run row27773Orientation.signs 24 0x7162714276a1a78142514231a721a62121a8a175a265719497549753524361527532a781827142314390431052103210) = box27773_6_gram56_run0 :=
  box27773_6_gram56_run0_eq

def box27773_6_gram56 : Tree 12 := .close 24 0x7162714276a1a78142514231a721a62121a8a175a265719497549753524361527532a781827142314390431052103210
private theorem box27773_6_gram56_checked : box27773_6_gram56.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram56_run (by decide +kernel)

def box27773_6_gram54 : Tree 12 := .split 139 0xa2657194509497539053754352435341423140314390954032405310431073a842875094905382a1534142314031a721a32143909540843053104310a265719450949753905375435243807282a1a2717051534142314031439095405310431073a87094509497539053754353414031a721a321439095405310431073a8a2657194509497539053754352439143534142314031a721439095405310431073a8a265509490535243534142314031a721a3214390954053104310a265509490535243534142314031a621439061509540431090535043a27153414031439095404310a2659053504353414031439095404310905350436042534142314031439095409043439043109053425140514350954053105210 1 2 (69432981201273) box27773_6_gram55 box27773_6_gram56
private theorem box27773_6_gram54_checked : box27773_6_gram54.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram54_run box27773_6_gram54_left_eq box27773_6_gram54_right_eq box27773_6_gram55_checked box27773_6_gram56_checked

def box27773_6_gram48 : Tree 12 := .split 3 0x637276423210 0 5 (138179019285479) box27773_6_gram49 box27773_6_gram54
private theorem box27773_6_gram48_checked : box27773_6_gram48.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram40_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram48_run box27773_6_gram48_left_eq box27773_6_gram48_right_eq box27773_6_gram49_checked box27773_6_gram54_checked

def box27773_6_gram40 : Tree 12 := .split 1 0x4051 1 2 (52976690162841) box27773_6_gram41 box27773_6_gram48
private theorem box27773_6_gram40_checked : box27773_6_gram40.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box27773_6_gram40_run box27773_6_gram40_left_eq box27773_6_gram40_right_eq box27773_6_gram41_checked box27773_6_gram48_checked

private def box27773_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram39_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_6_gram57_run0 : Option (Grid 12) := box27773_6_gram57_run0Rows.map Grid.ofRows
private theorem box27773_6_gram57_run0_eq : (box27773_6_gram39_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_6_gram57_run0 := by decide +kernel

private theorem box27773_6_gram57_run : box27773_6_gram39_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_6_gram57_run0 :=
  box27773_6_gram57_run0_eq

private def box27773_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram57_run0 0 0 1 2 (52976690162841) false).map Grid.toRows)
private def box27773_6_gram57_left : Option (Grid 12) := box27773_6_gram57_leftRows.map Grid.ofRows
private theorem box27773_6_gram57_left_eq : splitChild? row27773Orientation.signs box27773_6_gram57_run0 0 0 1 2 (52976690162841) false = box27773_6_gram57_left := by decide +kernel

private def box27773_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram57_run0 0 0 1 2 (52976690162841) true).map Grid.toRows)
private def box27773_6_gram57_right : Option (Grid 12) := box27773_6_gram57_rightRows.map Grid.ofRows
private theorem box27773_6_gram57_right_eq : splitChild? row27773Orientation.signs box27773_6_gram57_run0 0 0 1 2 (52976690162841) true = box27773_6_gram57_right := by decide +kernel

private theorem box27773_6_gram58_run : box27773_6_gram57_left.bind (run row27773Orientation.signs 0 0x0) = box27773_6_gram57_left :=
  run_from_zero row27773Orientation.signs 0 box27773_6_gram57_left

private def box27773_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram57_left 0 0 0 5 (183642296086521) false).map Grid.toRows)
private def box27773_6_gram58_left : Option (Grid 12) := box27773_6_gram58_leftRows.map Grid.ofRows
private theorem box27773_6_gram58_left_eq : splitChild? row27773Orientation.signs box27773_6_gram57_left 0 0 0 5 (183642296086521) false = box27773_6_gram58_left := by decide +kernel

private def box27773_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram57_left 0 0 0 5 (183642296086521) true).map Grid.toRows)
private def box27773_6_gram58_right : Option (Grid 12) := box27773_6_gram58_rightRows.map Grid.ofRows
private theorem box27773_6_gram58_right_eq : splitChild? row27773Orientation.signs box27773_6_gram57_left 0 0 0 5 (183642296086521) true = box27773_6_gram58_right := by decide +kernel

private def box27773_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram58_left.bind (run row27773Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27773_6_gram59_run0 : Option (Grid 12) := box27773_6_gram59_run0Rows.map Grid.ofRows
private theorem box27773_6_gram59_run0_eq : (box27773_6_gram58_left.bind (run row27773Orientation.signs 3 0x304143505310)) = box27773_6_gram59_run0 := by decide +kernel

private theorem box27773_6_gram59_run : box27773_6_gram58_left.bind (run row27773Orientation.signs 3 0x304143505310) = box27773_6_gram59_run0 :=
  box27773_6_gram59_run0_eq

def box27773_6_gram59 : Tree 12 := .close 3 0x304143505310
private theorem box27773_6_gram59_checked : box27773_6_gram59.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram58_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram59_run (by decide +kernel)

private def box27773_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram58_right.bind (run row27773Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27773_6_gram60_run0 : Option (Grid 12) := box27773_6_gram60_run0Rows.map Grid.ofRows
private theorem box27773_6_gram60_run0_eq : (box27773_6_gram58_right.bind (run row27773Orientation.signs 3 0x543143505310)) = box27773_6_gram60_run0 := by decide +kernel

private theorem box27773_6_gram60_run : box27773_6_gram58_right.bind (run row27773Orientation.signs 3 0x543143505310) = box27773_6_gram60_run0 :=
  box27773_6_gram60_run0_eq

def box27773_6_gram60 : Tree 12 := .close 3 0x543143505310
private theorem box27773_6_gram60_checked : box27773_6_gram60.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram58_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram60_run (by decide +kernel)

def box27773_6_gram58 : Tree 12 := .split 0 0x0 0 5 (183642296086521) box27773_6_gram59 box27773_6_gram60
private theorem box27773_6_gram58_checked : box27773_6_gram58.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram57_left = true :=
  Tree.checkToFrom_split_eq box27773_6_gram58_run box27773_6_gram58_left_eq box27773_6_gram58_right_eq box27773_6_gram59_checked box27773_6_gram60_checked

private def box27773_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram57_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_6_gram61_run0 : Option (Grid 12) := box27773_6_gram61_run0Rows.map Grid.ofRows
private theorem box27773_6_gram61_run0_eq : (box27773_6_gram57_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_6_gram61_run0 := by decide +kernel

private theorem box27773_6_gram61_run : box27773_6_gram57_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_6_gram61_run0 :=
  box27773_6_gram61_run0_eq

def box27773_6_gram61 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_6_gram61_checked : box27773_6_gram61.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram57_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram61_run (by decide +kernel)

def box27773_6_gram57 : Tree 12 := .split 2 0x43904051 1 2 (52976690162841) box27773_6_gram58 box27773_6_gram61
private theorem box27773_6_gram57_checked : box27773_6_gram57.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram57_run box27773_6_gram57_left_eq box27773_6_gram57_right_eq box27773_6_gram58_checked box27773_6_gram61_checked

def box27773_6_gram39 : Tree 12 := .split 2 0xa2878271 0 5 (160910657686000) box27773_6_gram40 box27773_6_gram57
private theorem box27773_6_gram39_checked : box27773_6_gram39.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box27773_6_gram39_run box27773_6_gram39_left_eq box27773_6_gram39_right_eq box27773_6_gram40_checked box27773_6_gram57_checked

private def box27773_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram38_right.bind (run row27773Orientation.signs 32 0x816286a161a861a5a162813286a182a1a2818231a62186212130321086a5a2656152813282a1a28152418231a621213052103210a265813252418231a6215021213052103210a2656152a2818271a251524182315021213052103210))).map Grid.toRows)
private def box27773_6_gram62_run0 : Option (Grid 12) := box27773_6_gram62_run0Rows.map Grid.ofRows
private theorem box27773_6_gram62_run0_eq : (box27773_6_gram38_right.bind (run row27773Orientation.signs 32 0x816286a161a861a5a162813286a182a1a2818231a62186212130321086a5a2656152813282a1a28152418231a621213052103210a265813252418231a6215021213052103210a2656152a2818271a251524182315021213052103210)) = box27773_6_gram62_run0 := by decide +kernel

private def box27773_6_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram62_run0.bind (run row27773Orientation.signs 14 0x816286a161a861a5a162813286a182a1a2818231a621862121303210))).map Grid.toRows)
private def box27773_6_gram62_run32 : Option (Grid 12) := box27773_6_gram62_run32Rows.map Grid.ofRows
private theorem box27773_6_gram62_run32_eq : (box27773_6_gram62_run0.bind (run row27773Orientation.signs 14 0x816286a161a861a5a162813286a182a1a2818231a621862121303210)) = box27773_6_gram62_run32 := by decide +kernel

private theorem box27773_6_gram62_run : box27773_6_gram38_right.bind (run row27773Orientation.signs 46 0x816286a161a861a5a162813286a182a1a2818231a62186212130321086a5a2656152813282a1a28152418231a621213052103210a265813252418231a6215021213052103210a2656152a2818271a251524182315021213052103210) = box27773_6_gram62_run32 :=
  run_from_eq row27773Orientation.signs 32 14 0x816286a161a861a5a162813286a182a1a2818231a62186212130321086a5a2656152813282a1a28152418231a621213052103210a265813252418231a6215021213052103210a2656152a2818271a251524182315021213052103210 box27773_6_gram62_run0_eq (box27773_6_gram62_run32_eq)

def box27773_6_gram62 : Tree 12 := .close 46 0x816286a161a861a5a162813286a182a1a2818231a62186212130321086a5a2656152813282a1a28152418231a621213052103210a265813252418231a6215021213052103210a2656152a2818271a251524182315021213052103210
private theorem box27773_6_gram62_checked : box27773_6_gram62.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram62_run (by decide +kernel)

def box27773_6_gram38 : Tree 12 := .split 0 0x0 1 2 (85889272239705) box27773_6_gram39 box27773_6_gram62
theorem box27773_6_gram38_checked : box27773_6_gram38.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram38_run box27773_6_gram38_left_eq box27773_6_gram38_right_eq box27773_6_gram39_checked box27773_6_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
