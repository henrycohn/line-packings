module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box02.Bounds

/-! # Gram checks for row 27773 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27773_2_gram1_run : box27773_2_gram0_left.bind (run row27773Orientation.signs 0 0x0) = box27773_2_gram0_left :=
  run_from_zero row27773Orientation.signs 0 box27773_2_gram0_left

private def box27773_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram0_left 0 0 1 2 (82651442371114) false).map Grid.toRows)
private def box27773_2_gram1_left : Option (Grid 12) := box27773_2_gram1_leftRows.map Grid.ofRows
private theorem box27773_2_gram1_left_eq : splitChild? row27773Orientation.signs box27773_2_gram0_left 0 0 1 2 (82651442371114) false = box27773_2_gram1_left := by decide +kernel

private def box27773_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram0_left 0 0 1 2 (82651442371114) true).map Grid.toRows)
private def box27773_2_gram1_right : Option (Grid 12) := box27773_2_gram1_rightRows.map Grid.ofRows
private theorem box27773_2_gram1_right_eq : splitChild? row27773Orientation.signs box27773_2_gram0_left 0 0 1 2 (82651442371114) true = box27773_2_gram1_right := by decide +kernel

private def box27773_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
private def box27773_2_gram2_run0 : Option (Grid 12) := box27773_2_gram2_run0Rows.map Grid.ofRows
private theorem box27773_2_gram2_run0_eq : (box27773_2_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_2_gram2_run0 := by decide +kernel

private theorem box27773_2_gram2_run : box27773_2_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_2_gram2_run0 :=
  box27773_2_gram2_run0_eq

private def box27773_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram2_run0 0 0 0 5 (66588335732533) false).map Grid.toRows)
private def box27773_2_gram2_left : Option (Grid 12) := box27773_2_gram2_leftRows.map Grid.ofRows
private theorem box27773_2_gram2_left_eq : splitChild? row27773Orientation.signs box27773_2_gram2_run0 0 0 0 5 (66588335732533) false = box27773_2_gram2_left := by decide +kernel

private def box27773_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram2_run0 0 0 0 5 (66588335732533) true).map Grid.toRows)
private def box27773_2_gram2_right : Option (Grid 12) := box27773_2_gram2_rightRows.map Grid.ofRows
private theorem box27773_2_gram2_right_eq : splitChild? row27773Orientation.signs box27773_2_gram2_run0 0 0 0 5 (66588335732533) true = box27773_2_gram2_right := by decide +kernel

private def box27773_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram2_left.bind (run row27773Orientation.signs 32 0x96baa6b9a9b6a950a6409640954096baa6b960a4a674a064a08390536072a3527632a781a271a341a9509650a4504350a94096409540736471547054a08390536372a352635260527532803282a1a271403173214350325021509540a2659053764243514251a05153215021325021505210))).map Grid.toRows)
private def box27773_2_gram3_run0 : Option (Grid 12) := box27773_2_gram3_run0Rows.map Grid.ofRows
private theorem box27773_2_gram3_run0_eq : (box27773_2_gram2_left.bind (run row27773Orientation.signs 32 0x96baa6b9a9b6a950a6409640954096baa6b960a4a674a064a08390536072a3527632a781a271a341a9509650a4504350a94096409540736471547054a08390536372a352635260527532803282a1a271403173214350325021509540a2659053764243514251a05153215021325021505210)) = box27773_2_gram3_run0 := by decide +kernel

private def box27773_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram3_run0.bind (run row27773Orientation.signs 25 0x96baa6b9a9b6a950a6409640954096baa6b960a4a674a064a08390536072a3527632a781a271a341a9509650a4504350a940))).map Grid.toRows)
private def box27773_2_gram3_run32 : Option (Grid 12) := box27773_2_gram3_run32Rows.map Grid.ofRows
private theorem box27773_2_gram3_run32_eq : (box27773_2_gram3_run0.bind (run row27773Orientation.signs 25 0x96baa6b9a9b6a950a6409640954096baa6b960a4a674a064a08390536072a3527632a781a271a341a9509650a4504350a940)) = box27773_2_gram3_run32 := by decide +kernel

private theorem box27773_2_gram3_run : box27773_2_gram2_left.bind (run row27773Orientation.signs 57 0x96baa6b9a9b6a950a6409640954096baa6b960a4a674a064a08390536072a3527632a781a271a341a9509650a4504350a94096409540736471547054a08390536372a352635260527532803282a1a271403173214350325021509540a2659053764243514251a05153215021325021505210) = box27773_2_gram3_run32 :=
  run_from_eq row27773Orientation.signs 32 25 0x96baa6b9a9b6a950a6409640954096baa6b960a4a674a064a08390536072a3527632a781a271a341a9509650a4504350a94096409540736471547054a08390536372a352635260527532803282a1a271403173214350325021509540a2659053764243514251a05153215021325021505210 box27773_2_gram3_run0_eq (box27773_2_gram3_run32_eq)

def box27773_2_gram3 : Tree 12 := .close 57 0x96baa6b9a9b6a950a6409640954096baa6b960a4a674a064a08390536072a3527632a781a271a341a9509650a4504350a94096409540736471547054a08390536372a352635260527532803282a1a271403173214350325021509540a2659053764243514251a05153215021325021505210
private theorem box27773_2_gram3_checked : box27773_2_gram3.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27773_2_gram3_run (by decide +kernel)

private theorem box27773_2_gram4_run : box27773_2_gram2_right.bind (run row27773Orientation.signs 0 0x0) = box27773_2_gram2_right :=
  run_from_zero row27773Orientation.signs 0 box27773_2_gram2_right

private def box27773_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram2_right 0 0 1 2 (49202486147500) false).map Grid.toRows)
private def box27773_2_gram4_left : Option (Grid 12) := box27773_2_gram4_leftRows.map Grid.ofRows
private theorem box27773_2_gram4_left_eq : splitChild? row27773Orientation.signs box27773_2_gram2_right 0 0 1 2 (49202486147500) false = box27773_2_gram4_left := by decide +kernel

private def box27773_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram2_right 0 0 1 2 (49202486147500) true).map Grid.toRows)
private def box27773_2_gram4_right : Option (Grid 12) := box27773_2_gram4_rightRows.map Grid.ofRows
private theorem box27773_2_gram4_right_eq : splitChild? row27773Orientation.signs box27773_2_gram2_right 0 0 1 2 (49202486147500) true = box27773_2_gram4_right := by decide +kernel

private def box27773_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram4_left.bind (run row27773Orientation.signs 32 0x312032a821a8a387a2b6a365a165a68461a263828672847263727632813284a182a1a781a2818271a72173216321a45073a8a2b6427686a5a16571a461a2a0627632813282a1a781a2818271a7218521a3216321a021a450a64073a8a2b6a16561a260a2a062813282a1a2818271a721a321a021a450a640a2b660a5a0658132a2818271a621a021a450a640a06561a26372a652813282a1a2818271a42173215321a0213250a265b26464726152605276428132a281827142514051502132505210))).map Grid.toRows)
private def box27773_2_gram5_run0 : Option (Grid 12) := box27773_2_gram5_run0Rows.map Grid.ofRows
private theorem box27773_2_gram5_run0_eq : (box27773_2_gram4_left.bind (run row27773Orientation.signs 32 0x312032a821a8a387a2b6a365a165a68461a263828672847263727632813284a182a1a781a2818271a72173216321a45073a8a2b6427686a5a16571a461a2a0627632813282a1a781a2818271a7218521a3216321a021a450a64073a8a2b6a16561a260a2a062813282a1a2818271a721a321a021a450a640a2b660a5a0658132a2818271a621a021a450a640a06561a26372a652813282a1a2818271a42173215321a0213250a265b26464726152605276428132a281827142514051502132505210)) = box27773_2_gram5_run0 := by decide +kernel

private def box27773_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram5_run0.bind (run row27773Orientation.signs 32 0x312032a821a8a387a2b6a365a165a68461a263828672847263727632813284a182a1a781a2818271a72173216321a45073a8a2b6427686a5a16571a461a2a0627632813282a1a781a2818271a7218521a3216321a021a450a64073a8a2b6a16561a260a2a062813282a1a2818271a721a321a021a450a640a2b660a5a0658132a281))).map Grid.toRows)
private def box27773_2_gram5_run32 : Option (Grid 12) := box27773_2_gram5_run32Rows.map Grid.ofRows
private theorem box27773_2_gram5_run32_eq : (box27773_2_gram5_run0.bind (run row27773Orientation.signs 32 0x312032a821a8a387a2b6a365a165a68461a263828672847263727632813284a182a1a781a2818271a72173216321a45073a8a2b6427686a5a16571a461a2a0627632813282a1a781a2818271a7218521a3216321a021a450a64073a8a2b6a16561a260a2a062813282a1a2818271a721a321a021a450a640a2b660a5a0658132a281)) = box27773_2_gram5_run32 := by decide +kernel

private def box27773_2_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram5_run32.bind (run row27773Orientation.signs 32 0x312032a821a8a387a2b6a365a165a68461a263828672847263727632813284a182a1a781a2818271a72173216321a45073a8a2b6427686a5a16571a461a2a0627632))).map Grid.toRows)
private def box27773_2_gram5_run64 : Option (Grid 12) := box27773_2_gram5_run64Rows.map Grid.ofRows
private theorem box27773_2_gram5_run64_eq : (box27773_2_gram5_run32.bind (run row27773Orientation.signs 32 0x312032a821a8a387a2b6a365a165a68461a263828672847263727632813284a182a1a781a2818271a72173216321a45073a8a2b6427686a5a16571a461a2a0627632)) = box27773_2_gram5_run64 := by decide +kernel

private def box27773_2_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram5_run64.bind (run row27773Orientation.signs 1 0x3120))).map Grid.toRows)
private def box27773_2_gram5_run96 : Option (Grid 12) := box27773_2_gram5_run96Rows.map Grid.ofRows
private theorem box27773_2_gram5_run96_eq : (box27773_2_gram5_run64.bind (run row27773Orientation.signs 1 0x3120)) = box27773_2_gram5_run96 := by decide +kernel

private theorem box27773_2_gram5_run : box27773_2_gram4_left.bind (run row27773Orientation.signs 97 0x312032a821a8a387a2b6a365a165a68461a263828672847263727632813284a182a1a781a2818271a72173216321a45073a8a2b6427686a5a16571a461a2a0627632813282a1a781a2818271a7218521a3216321a021a450a64073a8a2b6a16561a260a2a062813282a1a2818271a721a321a021a450a640a2b660a5a0658132a2818271a621a021a450a640a06561a26372a652813282a1a2818271a42173215321a0213250a265b26464726152605276428132a281827142514051502132505210) = box27773_2_gram5_run96 :=
  run_from_eq row27773Orientation.signs 32 65 0x312032a821a8a387a2b6a365a165a68461a263828672847263727632813284a182a1a781a2818271a72173216321a45073a8a2b6427686a5a16571a461a2a0627632813282a1a781a2818271a7218521a3216321a021a450a64073a8a2b6a16561a260a2a062813282a1a2818271a721a321a021a450a640a2b660a5a0658132a2818271a621a021a450a640a06561a26372a652813282a1a2818271a42173215321a0213250a265b26464726152605276428132a281827142514051502132505210 box27773_2_gram5_run0_eq (run_from_eq row27773Orientation.signs 32 33 0x312032a821a8a387a2b6a365a165a68461a263828672847263727632813284a182a1a781a2818271a72173216321a45073a8a2b6427686a5a16571a461a2a0627632813282a1a781a2818271a7218521a3216321a021a450a64073a8a2b6a16561a260a2a062813282a1a2818271a721a321a021a450a640a2b660a5a0658132a281 box27773_2_gram5_run32_eq (run_from_eq row27773Orientation.signs 32 1 0x312032a821a8a387a2b6a365a165a68461a263828672847263727632813284a182a1a781a2818271a72173216321a45073a8a2b6427686a5a16571a461a2a0627632 box27773_2_gram5_run64_eq (box27773_2_gram5_run96_eq)))

def box27773_2_gram5 : Tree 12 := .close 97 0x312032a821a8a387a2b6a365a165a68461a263828672847263727632813284a182a1a781a2818271a72173216321a45073a8a2b6427686a5a16571a461a2a0627632813282a1a781a2818271a7218521a3216321a021a450a64073a8a2b6a16561a260a2a062813282a1a2818271a721a321a021a450a640a2b660a5a0658132a2818271a621a021a450a640a06561a26372a652813282a1a2818271a42173215321a0213250a265b26464726152605276428132a281827142514051502132505210
private theorem box27773_2_gram5_checked : box27773_2_gram5.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27773_2_gram5_run (by decide +kernel)

private def box27773_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram4_right.bind (run row27773Orientation.signs 1 0xa271))).map Grid.toRows)
private def box27773_2_gram6_run0 : Option (Grid 12) := box27773_2_gram6_run0Rows.map Grid.ofRows
private theorem box27773_2_gram6_run0_eq : (box27773_2_gram4_right.bind (run row27773Orientation.signs 1 0xa271)) = box27773_2_gram6_run0 := by decide +kernel

private theorem box27773_2_gram6_run : box27773_2_gram4_right.bind (run row27773Orientation.signs 1 0xa271) = box27773_2_gram6_run0 :=
  box27773_2_gram6_run0_eq

private def box27773_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram6_run0 0 0 0 5 (89639644920329) false).map Grid.toRows)
private def box27773_2_gram6_left : Option (Grid 12) := box27773_2_gram6_leftRows.map Grid.ofRows
private theorem box27773_2_gram6_left_eq : splitChild? row27773Orientation.signs box27773_2_gram6_run0 0 0 0 5 (89639644920329) false = box27773_2_gram6_left := by decide +kernel

private def box27773_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram6_run0 0 0 0 5 (89639644920329) true).map Grid.toRows)
private def box27773_2_gram6_right : Option (Grid 12) := box27773_2_gram6_rightRows.map Grid.ofRows
private theorem box27773_2_gram6_right_eq : splitChild? row27773Orientation.signs box27773_2_gram6_run0 0 0 0 5 (89639644920329) true = box27773_2_gram6_right := by decide +kernel

private def box27773_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram6_left.bind (run row27773Orientation.signs 8 0xa2657032405142314350325095405210))).map Grid.toRows)
private def box27773_2_gram7_run0 : Option (Grid 12) := box27773_2_gram7_run0Rows.map Grid.ofRows
private theorem box27773_2_gram7_run0_eq : (box27773_2_gram6_left.bind (run row27773Orientation.signs 8 0xa2657032405142314350325095405210)) = box27773_2_gram7_run0 := by decide +kernel

private theorem box27773_2_gram7_run : box27773_2_gram6_left.bind (run row27773Orientation.signs 8 0xa2657032405142314350325095405210) = box27773_2_gram7_run0 :=
  box27773_2_gram7_run0_eq

private def box27773_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram7_run0 0 0 1 2 (65926964259307) false).map Grid.toRows)
private def box27773_2_gram7_left : Option (Grid 12) := box27773_2_gram7_leftRows.map Grid.ofRows
private theorem box27773_2_gram7_left_eq : splitChild? row27773Orientation.signs box27773_2_gram7_run0 0 0 1 2 (65926964259307) false = box27773_2_gram7_left := by decide +kernel

private def box27773_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram7_run0 0 0 1 2 (65926964259307) true).map Grid.toRows)
private def box27773_2_gram7_right : Option (Grid 12) := box27773_2_gram7_rightRows.map Grid.ofRows
private theorem box27773_2_gram7_right_eq : splitChild? row27773Orientation.signs box27773_2_gram7_run0 0 0 1 2 (65926964259307) true = box27773_2_gram7_right := by decide +kernel

private def box27773_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram7_left.bind (run row27773Orientation.signs 32 0x706276a1a781a721a621a6b9a9b6a2b660a5a165715461827532813282a18271a621a0217021a950964095406120a2b6738686a560a5a0657154905361a28672637260727632853275328132a2818271a6217321a0217021a6409540a475a265a065b2647154705490536472637263526152605276427532a2818271423173215321a02152103210))).map Grid.toRows)
private def box27773_2_gram8_run0 : Option (Grid 12) := box27773_2_gram8_run0Rows.map Grid.ofRows
private theorem box27773_2_gram8_run0_eq : (box27773_2_gram7_left.bind (run row27773Orientation.signs 32 0x706276a1a781a721a621a6b9a9b6a2b660a5a165715461827532813282a18271a621a0217021a950964095406120a2b6738686a560a5a0657154905361a28672637260727632853275328132a2818271a6217321a0217021a6409540a475a265a065b2647154705490536472637263526152605276427532a2818271423173215321a02152103210)) = box27773_2_gram8_run0 := by decide +kernel

private def box27773_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram8_run0.bind (run row27773Orientation.signs 32 0x706276a1a781a721a621a6b9a9b6a2b660a5a165715461827532813282a18271a621a0217021a950964095406120a2b6738686a560a5a0657154905361a286726372607276328532))).map Grid.toRows)
private def box27773_2_gram8_run32 : Option (Grid 12) := box27773_2_gram8_run32Rows.map Grid.ofRows
private theorem box27773_2_gram8_run32_eq : (box27773_2_gram8_run0.bind (run row27773Orientation.signs 32 0x706276a1a781a721a621a6b9a9b6a2b660a5a165715461827532813282a18271a621a0217021a950964095406120a2b6738686a560a5a0657154905361a286726372607276328532)) = box27773_2_gram8_run32 := by decide +kernel

private def box27773_2_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram8_run32.bind (run row27773Orientation.signs 4 0x706276a1a781a721))).map Grid.toRows)
private def box27773_2_gram8_run64 : Option (Grid 12) := box27773_2_gram8_run64Rows.map Grid.ofRows
private theorem box27773_2_gram8_run64_eq : (box27773_2_gram8_run32.bind (run row27773Orientation.signs 4 0x706276a1a781a721)) = box27773_2_gram8_run64 := by decide +kernel

private theorem box27773_2_gram8_run : box27773_2_gram7_left.bind (run row27773Orientation.signs 68 0x706276a1a781a721a621a6b9a9b6a2b660a5a165715461827532813282a18271a621a0217021a950964095406120a2b6738686a560a5a0657154905361a28672637260727632853275328132a2818271a6217321a0217021a6409540a475a265a065b2647154705490536472637263526152605276427532a2818271423173215321a02152103210) = box27773_2_gram8_run64 :=
  run_from_eq row27773Orientation.signs 32 36 0x706276a1a781a721a621a6b9a9b6a2b660a5a165715461827532813282a18271a621a0217021a950964095406120a2b6738686a560a5a0657154905361a28672637260727632853275328132a2818271a6217321a0217021a6409540a475a265a065b2647154705490536472637263526152605276427532a2818271423173215321a02152103210 box27773_2_gram8_run0_eq (run_from_eq row27773Orientation.signs 32 4 0x706276a1a781a721a621a6b9a9b6a2b660a5a165715461827532813282a18271a621a0217021a950964095406120a2b6738686a560a5a0657154905361a286726372607276328532 box27773_2_gram8_run32_eq (box27773_2_gram8_run64_eq))

def box27773_2_gram8 : Tree 12 := .close 68 0x706276a1a781a721a621a6b9a9b6a2b660a5a165715461827532813282a18271a621a0217021a950964095406120a2b6738686a560a5a0657154905361a28672637260727632853275328132a2818271a6217321a0217021a6409540a475a265a065b2647154705490536472637263526152605276427532a2818271423173215321a02152103210
private theorem box27773_2_gram8_checked : box27773_2_gram8.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box27773_2_gram8_run (by decide +kernel)

private def box27773_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram7_right.bind (run row27773Orientation.signs 32 0x21a8a265a16561a28271a6b9a9b6a94096baa9b671547532a621a9509650a45061509640954073a860a5a083905361a26182813282a1a271a721a621a321954086a5a265a0659053867260728532a781a2718271a6217021a64095408530a2657154a0839053607261526052764275328032a421a32173215321702152103210))).map Grid.toRows)
private def box27773_2_gram9_run0 : Option (Grid 12) := box27773_2_gram9_run0Rows.map Grid.ofRows
private theorem box27773_2_gram9_run0_eq : (box27773_2_gram7_right.bind (run row27773Orientation.signs 32 0x21a8a265a16561a28271a6b9a9b6a94096baa9b671547532a621a9509650a45061509640954073a860a5a083905361a26182813282a1a271a721a621a321954086a5a265a0659053867260728532a781a2718271a6217021a64095408530a2657154a0839053607261526052764275328032a421a32173215321702152103210)) = box27773_2_gram9_run0 := by decide +kernel

private def box27773_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram9_run0.bind (run row27773Orientation.signs 32 0x21a8a265a16561a28271a6b9a9b6a94096baa9b671547532a621a9509650a45061509640954073a860a5a083905361a26182813282a1a271a721a621a3219540))).map Grid.toRows)
private def box27773_2_gram9_run32 : Option (Grid 12) := box27773_2_gram9_run32Rows.map Grid.ofRows
private theorem box27773_2_gram9_run32_eq : (box27773_2_gram9_run0.bind (run row27773Orientation.signs 32 0x21a8a265a16561a28271a6b9a9b6a94096baa9b671547532a621a9509650a45061509640954073a860a5a083905361a26182813282a1a271a721a621a3219540)) = box27773_2_gram9_run32 := by decide +kernel

private theorem box27773_2_gram9_run : box27773_2_gram7_right.bind (run row27773Orientation.signs 64 0x21a8a265a16561a28271a6b9a9b6a94096baa9b671547532a621a9509650a45061509640954073a860a5a083905361a26182813282a1a271a721a621a321954086a5a265a0659053867260728532a781a2718271a6217021a64095408530a2657154a0839053607261526052764275328032a421a32173215321702152103210) = box27773_2_gram9_run32 :=
  run_from_eq row27773Orientation.signs 32 32 0x21a8a265a16561a28271a6b9a9b6a94096baa9b671547532a621a9509650a45061509640954073a860a5a083905361a26182813282a1a271a721a621a321954086a5a265a0659053867260728532a781a2718271a6217021a64095408530a2657154a0839053607261526052764275328032a421a32173215321702152103210 box27773_2_gram9_run0_eq (box27773_2_gram9_run32_eq)

def box27773_2_gram9 : Tree 12 := .close 64 0x21a8a265a16561a28271a6b9a9b6a94096baa9b671547532a621a9509650a45061509640954073a860a5a083905361a26182813282a1a271a721a621a321954086a5a265a0659053867260728532a781a2718271a6217021a64095408530a2657154a0839053607261526052764275328032a421a32173215321702152103210
private theorem box27773_2_gram9_checked : box27773_2_gram9.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27773_2_gram9_run (by decide +kernel)

def box27773_2_gram7 : Tree 12 := .split 8 0xa2657032405142314350325095405210 1 2 (65926964259307) box27773_2_gram8 box27773_2_gram9
private theorem box27773_2_gram7_checked : box27773_2_gram7.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box27773_2_gram7_run box27773_2_gram7_left_eq box27773_2_gram7_right_eq box27773_2_gram8_checked box27773_2_gram9_checked

private def box27773_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram6_right.bind (run row27773Orientation.signs 3 0xa26540515210))).map Grid.toRows)
private def box27773_2_gram10_run0 : Option (Grid 12) := box27773_2_gram10_run0Rows.map Grid.ofRows
private theorem box27773_2_gram10_run0_eq : (box27773_2_gram6_right.bind (run row27773Orientation.signs 3 0xa26540515210)) = box27773_2_gram10_run0 := by decide +kernel

private theorem box27773_2_gram10_run : box27773_2_gram6_right.bind (run row27773Orientation.signs 3 0xa26540515210) = box27773_2_gram10_run0 :=
  box27773_2_gram10_run0_eq

private def box27773_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram10_run0 0 0 1 2 (65926964259307) false).map Grid.toRows)
private def box27773_2_gram10_left : Option (Grid 12) := box27773_2_gram10_leftRows.map Grid.ofRows
private theorem box27773_2_gram10_left_eq : splitChild? row27773Orientation.signs box27773_2_gram10_run0 0 0 1 2 (65926964259307) false = box27773_2_gram10_left := by decide +kernel

private def box27773_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram10_run0 0 0 1 2 (65926964259307) true).map Grid.toRows)
private def box27773_2_gram10_right : Option (Grid 12) := box27773_2_gram10_rightRows.map Grid.ofRows
private theorem box27773_2_gram10_right_eq : splitChild? row27773Orientation.signs box27773_2_gram10_run0 0 0 1 2 (65926964259307) true = box27773_2_gram10_right := by decide +kernel

private def box27773_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram10_left.bind (run row27773Orientation.signs 32 0x21a7a187a265715475635263763275327132a781632173a8a16561a2a721a321a265a621a640a265a065a653637261527642a271a32173215321a02152103210))).map Grid.toRows)
private def box27773_2_gram11_run0 : Option (Grid 12) := box27773_2_gram11_run0Rows.map Grid.ofRows
private theorem box27773_2_gram11_run0_eq : (box27773_2_gram10_left.bind (run row27773Orientation.signs 32 0x21a7a187a265715475635263763275327132a781632173a8a16561a2a721a321a265a621a640a265a065a653637261527642a271a32173215321a02152103210)) = box27773_2_gram11_run0 := by decide +kernel

private theorem box27773_2_gram11_run : box27773_2_gram10_left.bind (run row27773Orientation.signs 32 0x21a7a187a265715475635263763275327132a781632173a8a16561a2a721a321a265a621a640a265a065a653637261527642a271a32173215321a02152103210) = box27773_2_gram11_run0 :=
  box27773_2_gram11_run0_eq

def box27773_2_gram11 : Tree 12 := .close 32 0x21a7a187a265715475635263763275327132a781632173a8a16561a2a721a321a265a621a640a265a065a653637261527642a271a32173215321a02152103210
private theorem box27773_2_gram11_checked : box27773_2_gram11.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box27773_2_gram11_run (by decide +kernel)

private def box27773_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram10_right.bind (run row27773Orientation.signs 12 0xa182a162a1526152a2718271521021a8a265a62161525210))).map Grid.toRows)
private def box27773_2_gram12_run0 : Option (Grid 12) := box27773_2_gram12_run0Rows.map Grid.ofRows
private theorem box27773_2_gram12_run0_eq : (box27773_2_gram10_right.bind (run row27773Orientation.signs 12 0xa182a162a1526152a2718271521021a8a265a62161525210)) = box27773_2_gram12_run0 := by decide +kernel

private theorem box27773_2_gram12_run : box27773_2_gram10_right.bind (run row27773Orientation.signs 12 0xa182a162a1526152a2718271521021a8a265a62161525210) = box27773_2_gram12_run0 :=
  box27773_2_gram12_run0_eq

def box27773_2_gram12 : Tree 12 := .close 12 0xa182a162a1526152a2718271521021a8a265a62161525210
private theorem box27773_2_gram12_checked : box27773_2_gram12.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27773_2_gram12_run (by decide +kernel)

def box27773_2_gram10 : Tree 12 := .split 3 0xa26540515210 1 2 (65926964259307) box27773_2_gram11 box27773_2_gram12
private theorem box27773_2_gram10_checked : box27773_2_gram10.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27773_2_gram10_run box27773_2_gram10_left_eq box27773_2_gram10_right_eq box27773_2_gram11_checked box27773_2_gram12_checked

def box27773_2_gram6 : Tree 12 := .split 1 0xa271 0 5 (89639644920329) box27773_2_gram7 box27773_2_gram10
private theorem box27773_2_gram6_checked : box27773_2_gram6.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27773_2_gram6_run box27773_2_gram6_left_eq box27773_2_gram6_right_eq box27773_2_gram7_checked box27773_2_gram10_checked

def box27773_2_gram4 : Tree 12 := .split 0 0x0 1 2 (49202486147500) box27773_2_gram5 box27773_2_gram6
private theorem box27773_2_gram4_checked : box27773_2_gram4.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27773_2_gram4_run box27773_2_gram4_left_eq box27773_2_gram4_right_eq box27773_2_gram5_checked box27773_2_gram6_checked

def box27773_2_gram2 : Tree 12 := .split 2 0xa2878271 0 5 (66588335732533) box27773_2_gram3 box27773_2_gram4
private theorem box27773_2_gram2_checked : box27773_2_gram2.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27773_2_gram2_run box27773_2_gram2_left_eq box27773_2_gram2_right_eq box27773_2_gram3_checked box27773_2_gram4_checked

private def box27773_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram1_right.bind (run row27773Orientation.signs 29 0xa2836132a28163724372607281327032827142518231a3217321213052103210a28381328271823121303210a371213032107642732121303210))).map Grid.toRows)
private def box27773_2_gram13_run0 : Option (Grid 12) := box27773_2_gram13_run0Rows.map Grid.ofRows
private theorem box27773_2_gram13_run0_eq : (box27773_2_gram1_right.bind (run row27773Orientation.signs 29 0xa2836132a28163724372607281327032827142518231a3217321213052103210a28381328271823121303210a371213032107642732121303210)) = box27773_2_gram13_run0 := by decide +kernel

private theorem box27773_2_gram13_run : box27773_2_gram1_right.bind (run row27773Orientation.signs 29 0xa2836132a28163724372607281327032827142518231a3217321213052103210a28381328271823121303210a371213032107642732121303210) = box27773_2_gram13_run0 :=
  box27773_2_gram13_run0_eq

private def box27773_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram13_run0 0 0 0 5 (66800224567968) false).map Grid.toRows)
private def box27773_2_gram13_left : Option (Grid 12) := box27773_2_gram13_leftRows.map Grid.ofRows
private theorem box27773_2_gram13_left_eq : splitChild? row27773Orientation.signs box27773_2_gram13_run0 0 0 0 5 (66800224567968) false = box27773_2_gram13_left := by decide +kernel

private def box27773_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram13_run0 0 0 0 5 (66800224567968) true).map Grid.toRows)
private def box27773_2_gram13_right : Option (Grid 12) := box27773_2_gram13_rightRows.map Grid.ofRows
private theorem box27773_2_gram13_right_eq : splitChild? row27773Orientation.signs box27773_2_gram13_run0 0 0 0 5 (66800224567968) true = box27773_2_gram13_right := by decide +kernel

private def box27773_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram13_left.bind (run row27773Orientation.signs 32 0x40a9a9b6a476a065a674a764a083a3527632a3216321964096baa6b961a7a9b6a674905376326321a950a4509640954096ba61a7a2b660a5a065a08390536072a3527632a7814031a621a3217021a9504350a940a6409540a475a265b2647154a0839053a35263526152753243514251a0514031a32153218021435095405210))).map Grid.toRows)
private def box27773_2_gram14_run0 : Option (Grid 12) := box27773_2_gram14_run0Rows.map Grid.ofRows
private theorem box27773_2_gram14_run0_eq : (box27773_2_gram13_left.bind (run row27773Orientation.signs 32 0x40a9a9b6a476a065a674a764a083a3527632a3216321964096baa6b961a7a9b6a674905376326321a950a4509640954096ba61a7a2b660a5a065a08390536072a3527632a7814031a621a3217021a9504350a940a6409540a475a265b2647154a0839053a35263526152753243514251a0514031a32153218021435095405210)) = box27773_2_gram14_run0 := by decide +kernel

private def box27773_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram14_run0.bind (run row27773Orientation.signs 32 0x40a9a9b6a476a065a674a764a083a3527632a3216321964096baa6b961a7a9b6a674905376326321a950a4509640954096ba61a7a2b660a5a065a08390536072))).map Grid.toRows)
private def box27773_2_gram14_run32 : Option (Grid 12) := box27773_2_gram14_run32Rows.map Grid.ofRows
private theorem box27773_2_gram14_run32_eq : (box27773_2_gram14_run0.bind (run row27773Orientation.signs 32 0x40a9a9b6a476a065a674a764a083a3527632a3216321964096baa6b961a7a9b6a674905376326321a950a4509640954096ba61a7a2b660a5a065a08390536072)) = box27773_2_gram14_run32 := by decide +kernel

private theorem box27773_2_gram14_run : box27773_2_gram13_left.bind (run row27773Orientation.signs 64 0x40a9a9b6a476a065a674a764a083a3527632a3216321964096baa6b961a7a9b6a674905376326321a950a4509640954096ba61a7a2b660a5a065a08390536072a3527632a7814031a621a3217021a9504350a940a6409540a475a265b2647154a0839053a35263526152753243514251a0514031a32153218021435095405210) = box27773_2_gram14_run32 :=
  run_from_eq row27773Orientation.signs 32 32 0x40a9a9b6a476a065a674a764a083a3527632a3216321964096baa6b961a7a9b6a674905376326321a950a4509640954096ba61a7a2b660a5a065a08390536072a3527632a7814031a621a3217021a9504350a940a6409540a475a265b2647154a0839053a35263526152753243514251a0514031a32153218021435095405210 box27773_2_gram14_run0_eq (box27773_2_gram14_run32_eq)

def box27773_2_gram14 : Tree 12 := .close 64 0x40a9a9b6a476a065a674a764a083a3527632a3216321964096baa6b961a7a9b6a674905376326321a950a4509640954096ba61a7a2b660a5a065a08390536072a3527632a7814031a621a3217021a9504350a940a6409540a475a265b2647154a0839053a35263526152753243514251a0514031a32153218021435095405210
private theorem box27773_2_gram14_checked : box27773_2_gram14.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box27773_2_gram14_run (by decide +kernel)

private def box27773_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram13_right.bind (run row27773Orientation.signs 19 0xa265a621a640a265a083a321a640a265a083a321a640a265a083604242514051a32180215210))).map Grid.toRows)
private def box27773_2_gram15_run0 : Option (Grid 12) := box27773_2_gram15_run0Rows.map Grid.ofRows
private theorem box27773_2_gram15_run0_eq : (box27773_2_gram13_right.bind (run row27773Orientation.signs 19 0xa265a621a640a265a083a321a640a265a083a321a640a265a083604242514051a32180215210)) = box27773_2_gram15_run0 := by decide +kernel

private theorem box27773_2_gram15_run : box27773_2_gram13_right.bind (run row27773Orientation.signs 19 0xa265a621a640a265a083a321a640a265a083a321a640a265a083604242514051a32180215210) = box27773_2_gram15_run0 :=
  box27773_2_gram15_run0_eq

private def box27773_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram15_run0 0 0 0 5 (89745589338047) false).map Grid.toRows)
private def box27773_2_gram15_left : Option (Grid 12) := box27773_2_gram15_leftRows.map Grid.ofRows
private theorem box27773_2_gram15_left_eq : splitChild? row27773Orientation.signs box27773_2_gram15_run0 0 0 0 5 (89745589338047) false = box27773_2_gram15_left := by decide +kernel

private def box27773_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram15_run0 0 0 0 5 (89745589338047) true).map Grid.toRows)
private def box27773_2_gram15_right : Option (Grid 12) := box27773_2_gram15_rightRows.map Grid.ofRows
private theorem box27773_2_gram15_right_eq : splitChild? row27773Orientation.signs box27773_2_gram15_run0 0 0 0 5 (89745589338047) true = box27773_2_gram15_right := by decide +kernel

private def box27773_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram15_left.bind (run row27773Orientation.signs 3 0x21a8a2655210))).map Grid.toRows)
private def box27773_2_gram16_run0 : Option (Grid 12) := box27773_2_gram16_run0Rows.map Grid.ofRows
private theorem box27773_2_gram16_run0_eq : (box27773_2_gram15_left.bind (run row27773Orientation.signs 3 0x21a8a2655210)) = box27773_2_gram16_run0 := by decide +kernel

private theorem box27773_2_gram16_run : box27773_2_gram15_left.bind (run row27773Orientation.signs 3 0x21a8a2655210) = box27773_2_gram16_run0 :=
  box27773_2_gram16_run0_eq

def box27773_2_gram16 : Tree 12 := .close 3 0x21a8a2655210
private theorem box27773_2_gram16_checked : box27773_2_gram16.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box27773_2_gram16_run (by decide +kernel)

private def box27773_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram15_right.bind (run row27773Orientation.signs 4 0x21a5a16261525210))).map Grid.toRows)
private def box27773_2_gram17_run0 : Option (Grid 12) := box27773_2_gram17_run0Rows.map Grid.ofRows
private theorem box27773_2_gram17_run0_eq : (box27773_2_gram15_right.bind (run row27773Orientation.signs 4 0x21a5a16261525210)) = box27773_2_gram17_run0 := by decide +kernel

private theorem box27773_2_gram17_run : box27773_2_gram15_right.bind (run row27773Orientation.signs 4 0x21a5a16261525210) = box27773_2_gram17_run0 :=
  box27773_2_gram17_run0_eq

def box27773_2_gram17 : Tree 12 := .close 4 0x21a5a16261525210
private theorem box27773_2_gram17_checked : box27773_2_gram17.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box27773_2_gram17_run (by decide +kernel)

def box27773_2_gram15 : Tree 12 := .split 19 0xa265a621a640a265a083a321a640a265a083a321a640a265a083604242514051a32180215210 0 5 (89745589338047) box27773_2_gram16 box27773_2_gram17
private theorem box27773_2_gram15_checked : box27773_2_gram15.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box27773_2_gram15_run box27773_2_gram15_left_eq box27773_2_gram15_right_eq box27773_2_gram16_checked box27773_2_gram17_checked

def box27773_2_gram13 : Tree 12 := .split 29 0xa2836132a28163724372607281327032827142518231a3217321213052103210a28381328271823121303210a371213032107642732121303210 0 5 (66800224567968) box27773_2_gram14 box27773_2_gram15
private theorem box27773_2_gram13_checked : box27773_2_gram13.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27773_2_gram13_run box27773_2_gram13_left_eq box27773_2_gram13_right_eq box27773_2_gram14_checked box27773_2_gram15_checked

def box27773_2_gram1 : Tree 12 := .split 0 0x0 1 2 (82651442371114) box27773_2_gram2 box27773_2_gram13
theorem box27773_2_gram1_checked : box27773_2_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_2_gram1_run box27773_2_gram1_left_eq box27773_2_gram1_right_eq box27773_2_gram2_checked box27773_2_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
