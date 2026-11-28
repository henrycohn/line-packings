module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.Bounds

/-! # Gram checks for row 27785 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram10_left.bind (run row27785Orientation.signs 7 0xb083a0955043954154a391435431))).map Grid.toRows)
private def box27785_15_gram11_run0 : Option (Grid 12) := box27785_15_gram11_run0Rows.map Grid.ofRows
private theorem box27785_15_gram11_run0_eq : (box27785_15_gram10_left.bind (run row27785Orientation.signs 7 0xb083a0955043954154a391435431)) = box27785_15_gram11_run0 := by decide +kernel

private theorem box27785_15_gram11_run : box27785_15_gram10_left.bind (run row27785Orientation.signs 7 0xb083a0955043954154a391435431) = box27785_15_gram11_run0 :=
  box27785_15_gram11_run0_eq

private def box27785_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram11_run0 0 0 4 8 (-89696655934066) false).map Grid.toRows)
private def box27785_15_gram11_left : Option (Grid 12) := box27785_15_gram11_leftRows.map Grid.ofRows
private theorem box27785_15_gram11_left_eq : splitChild? row27785Orientation.signs box27785_15_gram11_run0 0 0 4 8 (-89696655934066) false = box27785_15_gram11_left := by decide +kernel

private def box27785_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram11_run0 0 0 4 8 (-89696655934066) true).map Grid.toRows)
private def box27785_15_gram11_right : Option (Grid 12) := box27785_15_gram11_rightRows.map Grid.ofRows
private theorem box27785_15_gram11_right_eq : splitChild? row27785Orientation.signs box27785_15_gram11_run0 0 0 4 8 (-89696655934066) true = box27785_15_gram11_right := by decide +kernel

private def box27785_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram11_left.bind (run row27785Orientation.signs 2 0xb481b193))).map Grid.toRows)
private def box27785_15_gram12_run0 : Option (Grid 12) := box27785_15_gram12_run0Rows.map Grid.ofRows
private theorem box27785_15_gram12_run0_eq : (box27785_15_gram11_left.bind (run row27785Orientation.signs 2 0xb481b193)) = box27785_15_gram12_run0 := by decide +kernel

private theorem box27785_15_gram12_run : box27785_15_gram11_left.bind (run row27785Orientation.signs 2 0xb481b193) = box27785_15_gram12_run0 :=
  box27785_15_gram12_run0_eq

private def box27785_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram12_run0 0 0 3 4 (73442470514898) false).map Grid.toRows)
private def box27785_15_gram12_left : Option (Grid 12) := box27785_15_gram12_leftRows.map Grid.ofRows
private theorem box27785_15_gram12_left_eq : splitChild? row27785Orientation.signs box27785_15_gram12_run0 0 0 3 4 (73442470514898) false = box27785_15_gram12_left := by decide +kernel

private def box27785_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram12_run0 0 0 3 4 (73442470514898) true).map Grid.toRows)
private def box27785_15_gram12_right : Option (Grid 12) := box27785_15_gram12_rightRows.map Grid.ofRows
private theorem box27785_15_gram12_right_eq : splitChild? row27785Orientation.signs box27785_15_gram12_run0 0 0 3 4 (73442470514898) true = box27785_15_gram12_right := by decide +kernel

private def box27785_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram12_left.bind (run row27785Orientation.signs 2 0x43104093))).map Grid.toRows)
private def box27785_15_gram13_run0 : Option (Grid 12) := box27785_15_gram13_run0Rows.map Grid.ofRows
private theorem box27785_15_gram13_run0_eq : (box27785_15_gram12_left.bind (run row27785Orientation.signs 2 0x43104093)) = box27785_15_gram13_run0 := by decide +kernel

private theorem box27785_15_gram13_run : box27785_15_gram12_left.bind (run row27785Orientation.signs 2 0x43104093) = box27785_15_gram13_run0 :=
  box27785_15_gram13_run0_eq

def box27785_15_gram13 : Tree 12 := .close 2 0x43104093
private theorem box27785_15_gram13_checked : box27785_15_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram13_run (by decide +kernel)

private def box27785_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram12_right.bind (run row27785Orientation.signs 19 0xa09580b4a193b490a940a095b043b490a940b193b0439541b384b0849143a043904380434031))).map Grid.toRows)
private def box27785_15_gram14_run0 : Option (Grid 12) := box27785_15_gram14_run0Rows.map Grid.ofRows
private theorem box27785_15_gram14_run0_eq : (box27785_15_gram12_right.bind (run row27785Orientation.signs 19 0xa09580b4a193b490a940a095b043b490a940b193b0439541b384b0849143a043904380434031)) = box27785_15_gram14_run0 := by decide +kernel

private theorem box27785_15_gram14_run : box27785_15_gram12_right.bind (run row27785Orientation.signs 19 0xa09580b4a193b490a940a095b043b490a940b193b0439541b384b0849143a043904380434031) = box27785_15_gram14_run0 :=
  box27785_15_gram14_run0_eq

private def box27785_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram14_run0 0 0 4 8 (-99666703264143) false).map Grid.toRows)
private def box27785_15_gram14_left : Option (Grid 12) := box27785_15_gram14_leftRows.map Grid.ofRows
private theorem box27785_15_gram14_left_eq : splitChild? row27785Orientation.signs box27785_15_gram14_run0 0 0 4 8 (-99666703264143) false = box27785_15_gram14_left := by decide +kernel

private def box27785_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram14_run0 0 0 4 8 (-99666703264143) true).map Grid.toRows)
private def box27785_15_gram14_right : Option (Grid 12) := box27785_15_gram14_rightRows.map Grid.ofRows
private theorem box27785_15_gram14_right_eq : splitChild? row27785Orientation.signs box27785_15_gram14_run0 0 0 4 8 (-99666703264143) true = box27785_15_gram14_right := by decide +kernel

private def box27785_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram14_left.bind (run row27785Orientation.signs 28 0xa3b8ba40b7a8a0959541ba40a940a09554a3a940a3b8b043a0848043b490ba40213080b4b193b043b49061b7a784b384b184a184b0848043))).map Grid.toRows)
private def box27785_15_gram15_run0 : Option (Grid 12) := box27785_15_gram15_run0Rows.map Grid.ofRows
private theorem box27785_15_gram15_run0_eq : (box27785_15_gram14_left.bind (run row27785Orientation.signs 28 0xa3b8ba40b7a8a0959541ba40a940a09554a3a940a3b8b043a0848043b490ba40213080b4b193b043b49061b7a784b384b184a184b0848043)) = box27785_15_gram15_run0 := by decide +kernel

private theorem box27785_15_gram15_run : box27785_15_gram14_left.bind (run row27785Orientation.signs 28 0xa3b8ba40b7a8a0959541ba40a940a09554a3a940a3b8b043a0848043b490ba40213080b4b193b043b49061b7a784b384b184a184b0848043) = box27785_15_gram15_run0 :=
  box27785_15_gram15_run0_eq

private def box27785_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram15_run0 0 0 3 4 (81042705449802) false).map Grid.toRows)
private def box27785_15_gram15_left : Option (Grid 12) := box27785_15_gram15_leftRows.map Grid.ofRows
private theorem box27785_15_gram15_left_eq : splitChild? row27785Orientation.signs box27785_15_gram15_run0 0 0 3 4 (81042705449802) false = box27785_15_gram15_left := by decide +kernel

private def box27785_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram15_run0 0 0 3 4 (81042705449802) true).map Grid.toRows)
private def box27785_15_gram15_right : Option (Grid 12) := box27785_15_gram15_rightRows.map Grid.ofRows
private theorem box27785_15_gram15_right_eq : splitChild? row27785Orientation.signs box27785_15_gram15_run0 0 0 3 4 (81042705449802) true = box27785_15_gram15_right := by decide +kernel

private def box27785_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram15_left.bind (run row27785Orientation.signs 30 0xb781b76176212180b176617575a471a480a4a184a154a05454a381437621218082708130b7a8617575a471a470a4a384a08454a3a143804354314031))).map Grid.toRows)
private def box27785_15_gram16_run0 : Option (Grid 12) := box27785_15_gram16_run0Rows.map Grid.ofRows
private theorem box27785_15_gram16_run0_eq : (box27785_15_gram15_left.bind (run row27785Orientation.signs 30 0xb781b76176212180b176617575a471a480a4a184a154a05454a381437621218082708130b7a8617575a471a470a4a384a08454a3a143804354314031)) = box27785_15_gram16_run0 := by decide +kernel

private theorem box27785_15_gram16_run : box27785_15_gram15_left.bind (run row27785Orientation.signs 30 0xb781b76176212180b176617575a471a480a4a184a154a05454a381437621218082708130b7a8617575a471a470a4a384a08454a3a143804354314031) = box27785_15_gram16_run0 :=
  box27785_15_gram16_run0_eq

def box27785_15_gram16 : Tree 12 := .close 30 0xb781b76176212180b176617575a471a480a4a184a154a05454a381437621218082708130b7a8617575a471a470a4a384a08454a3a143804354314031
private theorem box27785_15_gram16_checked : box27785_15_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram16_run (by decide +kernel)

private def box27785_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram15_right.bind (run row27785Orientation.signs 32 0x70b6b0766072706276b17620617560b475a454a3607276b164b17621a3b8b7a864b7617575a471a454a3a143ba407620a3b8b7a860b4ba84b19360726481b49021808270ba40813064b770a4b384b084a0849143b043a043904380434031))).map Grid.toRows)
private def box27785_15_gram17_run0 : Option (Grid 12) := box27785_15_gram17_run0Rows.map Grid.ofRows
private theorem box27785_15_gram17_run0_eq : (box27785_15_gram15_right.bind (run row27785Orientation.signs 32 0x70b6b0766072706276b17620617560b475a454a3607276b164b17621a3b8b7a864b7617575a471a454a3a143ba407620a3b8b7a860b4ba84b19360726481b49021808270ba40813064b770a4b384b084a0849143b043a043904380434031)) = box27785_15_gram17_run0 := by decide +kernel

private def box27785_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram17_run0.bind (run row27785Orientation.signs 15 0x70b6b0766072706276b17620617560b475a454a3607276b164b17621a3b8))).map Grid.toRows)
private def box27785_15_gram17_run32 : Option (Grid 12) := box27785_15_gram17_run32Rows.map Grid.ofRows
private theorem box27785_15_gram17_run32_eq : (box27785_15_gram17_run0.bind (run row27785Orientation.signs 15 0x70b6b0766072706276b17620617560b475a454a3607276b164b17621a3b8)) = box27785_15_gram17_run32 := by decide +kernel

private theorem box27785_15_gram17_run : box27785_15_gram15_right.bind (run row27785Orientation.signs 47 0x70b6b0766072706276b17620617560b475a454a3607276b164b17621a3b8b7a864b7617575a471a454a3a143ba407620a3b8b7a860b4ba84b19360726481b49021808270ba40813064b770a4b384b084a0849143b043a043904380434031) = box27785_15_gram17_run32 :=
  run_from_eq row27785Orientation.signs 32 15 0x70b6b0766072706276b17620617560b475a454a3607276b164b17621a3b8b7a864b7617575a471a454a3a143ba407620a3b8b7a860b4ba84b19360726481b49021808270ba40813064b770a4b384b084a0849143b043a043904380434031 box27785_15_gram17_run0_eq (box27785_15_gram17_run32_eq)

def box27785_15_gram17 : Tree 12 := .close 47 0x70b6b0766072706276b17620617560b475a454a3607276b164b17621a3b8b7a864b7617575a471a454a3a143ba407620a3b8b7a860b4ba84b19360726481b49021808270ba40813064b770a4b384b084a0849143b043a043904380434031
private theorem box27785_15_gram17_checked : box27785_15_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram17_run (by decide +kernel)

def box27785_15_gram15 : Tree 12 := .split 28 0xa3b8ba40b7a8a0959541ba40a940a09554a3a940a3b8b043a0848043b490ba40213080b4b193b043b49061b7a784b384b184a184b0848043 3 4 (81042705449802) box27785_15_gram16 box27785_15_gram17
private theorem box27785_15_gram15_checked : box27785_15_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram15_run box27785_15_gram15_left_eq box27785_15_gram15_right_eq box27785_15_gram16_checked box27785_15_gram17_checked

private def box27785_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram14_right.bind (run row27785Orientation.signs 32 0xb46064b7607276b164b17621b490b7a8b176617560b4ba84b193b043b072b78164818671b261b490ba4075b6b176b39564856175b043b07286b1b781b26186217621b576b17661757621b49021806175b5938271954153417621218061a5a68585a475a480a470a454a3854354a1b7818271a051218082708510531071a470a450a4a784a384b184a184b084a08481438043))).map Grid.toRows)
private def box27785_15_gram18_run0 : Option (Grid 12) := box27785_15_gram18_run0Rows.map Grid.ofRows
private theorem box27785_15_gram18_run0_eq : (box27785_15_gram14_right.bind (run row27785Orientation.signs 32 0xb46064b7607276b164b17621b490b7a8b176617560b4ba84b193b043b072b78164818671b261b490ba4075b6b176b39564856175b043b07286b1b781b26186217621b576b17661757621b49021806175b5938271954153417621218061a5a68585a475a480a470a454a3854354a1b7818271a051218082708510531071a470a450a4a784a384b184a184b084a08481438043)) = box27785_15_gram18_run0 := by decide +kernel

private def box27785_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram18_run0.bind (run row27785Orientation.signs 32 0xb46064b7607276b164b17621b490b7a8b176617560b4ba84b193b043b072b78164818671b261b490ba4075b6b176b39564856175b043b07286b1b781b26186217621b576b17661757621b49021806175b593))).map Grid.toRows)
private def box27785_15_gram18_run32 : Option (Grid 12) := box27785_15_gram18_run32Rows.map Grid.ofRows
private theorem box27785_15_gram18_run32_eq : (box27785_15_gram18_run0.bind (run row27785Orientation.signs 32 0xb46064b7607276b164b17621b490b7a8b176617560b4ba84b193b043b072b78164818671b261b490ba4075b6b176b39564856175b043b07286b1b781b26186217621b576b17661757621b49021806175b593)) = box27785_15_gram18_run32 := by decide +kernel

private def box27785_15_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram18_run32.bind (run row27785Orientation.signs 9 0xb46064b7607276b164b17621b490b7a8b176))).map Grid.toRows)
private def box27785_15_gram18_run64 : Option (Grid 12) := box27785_15_gram18_run64Rows.map Grid.ofRows
private theorem box27785_15_gram18_run64_eq : (box27785_15_gram18_run32.bind (run row27785Orientation.signs 9 0xb46064b7607276b164b17621b490b7a8b176)) = box27785_15_gram18_run64 := by decide +kernel

private theorem box27785_15_gram18_run : box27785_15_gram14_right.bind (run row27785Orientation.signs 73 0xb46064b7607276b164b17621b490b7a8b176617560b4ba84b193b043b072b78164818671b261b490ba4075b6b176b39564856175b043b07286b1b781b26186217621b576b17661757621b49021806175b5938271954153417621218061a5a68585a475a480a470a454a3854354a1b7818271a051218082708510531071a470a450a4a784a384b184a184b084a08481438043) = box27785_15_gram18_run64 :=
  run_from_eq row27785Orientation.signs 32 41 0xb46064b7607276b164b17621b490b7a8b176617560b4ba84b193b043b072b78164818671b261b490ba4075b6b176b39564856175b043b07286b1b781b26186217621b576b17661757621b49021806175b5938271954153417621218061a5a68585a475a480a470a454a3854354a1b7818271a051218082708510531071a470a450a4a784a384b184a184b084a08481438043 box27785_15_gram18_run0_eq (run_from_eq row27785Orientation.signs 32 9 0xb46064b7607276b164b17621b490b7a8b176617560b4ba84b193b043b072b78164818671b261b490ba4075b6b176b39564856175b043b07286b1b781b26186217621b576b17661757621b49021806175b593 box27785_15_gram18_run32_eq (box27785_15_gram18_run64_eq))

def box27785_15_gram18 : Tree 12 := .close 73 0xb46064b7607276b164b17621b490b7a8b176617560b4ba84b193b043b072b78164818671b261b490ba4075b6b176b39564856175b043b07286b1b781b26186217621b576b17661757621b49021806175b5938271954153417621218061a5a68585a475a480a470a454a3854354a1b7818271a051218082708510531071a470a450a4a784a384b184a184b084a08481438043
private theorem box27785_15_gram18_checked : box27785_15_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram18_run (by decide +kernel)

def box27785_15_gram14 : Tree 12 := .split 19 0xa09580b4a193b490a940a095b043b490a940b193b0439541b384b0849143a043904380434031 4 8 (-99666703264143) box27785_15_gram15 box27785_15_gram18
private theorem box27785_15_gram14_checked : box27785_15_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram14_run box27785_15_gram14_left_eq box27785_15_gram14_right_eq box27785_15_gram15_checked box27785_15_gram18_checked

def box27785_15_gram12 : Tree 12 := .split 2 0xb481b193 3 4 (73442470514898) box27785_15_gram13 box27785_15_gram14
private theorem box27785_15_gram12_checked : box27785_15_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram12_run box27785_15_gram12_left_eq box27785_15_gram12_right_eq box27785_15_gram13_checked box27785_15_gram14_checked

private def box27785_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram11_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
private def box27785_15_gram19_run0 : Option (Grid 12) := box27785_15_gram19_run0Rows.map Grid.ofRows
private theorem box27785_15_gram19_run0_eq : (box27785_15_gram11_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_15_gram19_run0 := by decide +kernel

private theorem box27785_15_gram19_run : box27785_15_gram11_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_15_gram19_run0 :=
  box27785_15_gram19_run0_eq

private def box27785_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram19_run0 0 0 3 4 (73442470514898) false).map Grid.toRows)
private def box27785_15_gram19_left : Option (Grid 12) := box27785_15_gram19_leftRows.map Grid.ofRows
private theorem box27785_15_gram19_left_eq : splitChild? row27785Orientation.signs box27785_15_gram19_run0 0 0 3 4 (73442470514898) false = box27785_15_gram19_left := by decide +kernel

private def box27785_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram19_run0 0 0 3 4 (73442470514898) true).map Grid.toRows)
private def box27785_15_gram19_right : Option (Grid 12) := box27785_15_gram19_rightRows.map Grid.ofRows
private theorem box27785_15_gram19_right_eq : splitChild? row27785Orientation.signs box27785_15_gram19_run0 0 0 3 4 (73442470514898) true = box27785_15_gram19_right := by decide +kernel

private def box27785_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram19_left.bind (run row27785Orientation.signs 2 0x43104093))).map Grid.toRows)
private def box27785_15_gram20_run0 : Option (Grid 12) := box27785_15_gram20_run0Rows.map Grid.ofRows
private theorem box27785_15_gram20_run0_eq : (box27785_15_gram19_left.bind (run row27785Orientation.signs 2 0x43104093)) = box27785_15_gram20_run0 := by decide +kernel

private theorem box27785_15_gram20_run : box27785_15_gram19_left.bind (run row27785Orientation.signs 2 0x43104093) = box27785_15_gram20_run0 :=
  box27785_15_gram20_run0_eq

def box27785_15_gram20 : Tree 12 := .close 2 0x43104093
private theorem box27785_15_gram20_checked : box27785_15_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram20_run (by decide +kernel)

private def box27785_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram19_right.bind (run row27785Orientation.signs 25 0x8271218082712180827171a4a18454a3819398432180827021409830a18770a4b384a384a08491438143a043904380434031))).map Grid.toRows)
private def box27785_15_gram21_run0 : Option (Grid 12) := box27785_15_gram21_run0Rows.map Grid.ofRows
private theorem box27785_15_gram21_run0_eq : (box27785_15_gram19_right.bind (run row27785Orientation.signs 25 0x8271218082712180827171a4a18454a3819398432180827021409830a18770a4b384a384a08491438143a043904380434031)) = box27785_15_gram21_run0 := by decide +kernel

private theorem box27785_15_gram21_run : box27785_15_gram19_right.bind (run row27785Orientation.signs 25 0x8271218082712180827171a4a18454a3819398432180827021409830a18770a4b384a384a08491438143a043904380434031) = box27785_15_gram21_run0 :=
  box27785_15_gram21_run0_eq

private def box27785_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram21_run0 0 0 4 8 (-79726608603989) false).map Grid.toRows)
private def box27785_15_gram21_left : Option (Grid 12) := box27785_15_gram21_leftRows.map Grid.ofRows
private theorem box27785_15_gram21_left_eq : splitChild? row27785Orientation.signs box27785_15_gram21_run0 0 0 4 8 (-79726608603989) false = box27785_15_gram21_left := by decide +kernel

private def box27785_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram21_run0 0 0 4 8 (-79726608603989) true).map Grid.toRows)
private def box27785_15_gram21_right : Option (Grid 12) := box27785_15_gram21_rightRows.map Grid.ofRows
private theorem box27785_15_gram21_right_eq : splitChild? row27785Orientation.signs box27785_15_gram21_run0 0 0 4 8 (-79726608603989) true = box27785_15_gram21_right := by decide +kernel

private def box27785_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram21_left.bind (run row27785Orientation.signs 32 0x7385736585b463b475a4b38464a35483a6537621b490218085b995b864b863b853b875b6b57698b5b395b384b084b59380939853b07286b182b1b781b26186217621b49085b995b8b098b576b17698b5b395b0956175b593b193b072b781b261762195b875b6b576b176b39563756175b593b193b7817621218063b995b875b6b576b176b3856175b781827176212180b576b1766175827150317621218061756184b5938543b7818271954153417621218061a5a685648585a475a480a470a454a3b19386718271a051218071a4a784b384a3847384b184a184a0849843854381438043))).map Grid.toRows)
private def box27785_15_gram22_run0 : Option (Grid 12) := box27785_15_gram22_run0Rows.map Grid.ofRows
private theorem box27785_15_gram22_run0_eq : (box27785_15_gram21_left.bind (run row27785Orientation.signs 32 0x7385736585b463b475a4b38464a35483a6537621b490218085b995b864b863b853b875b6b57698b5b395b384b084b59380939853b07286b182b1b781b26186217621b49085b995b8b098b576b17698b5b395b0956175b593b193b072b781b261762195b875b6b576b176b39563756175b593b193b7817621218063b995b875b6b576b176b3856175b781827176212180b576b1766175827150317621218061756184b5938543b7818271954153417621218061a5a685648585a475a480a470a454a3b19386718271a051218071a4a784b384a3847384b184a184a0849843854381438043)) = box27785_15_gram22_run0 := by decide +kernel

private def box27785_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram22_run0.bind (run row27785Orientation.signs 32 0x7385736585b463b475a4b38464a35483a6537621b490218085b995b864b863b853b875b6b57698b5b395b384b084b59380939853b07286b182b1b781b26186217621b49085b995b8b098b576b17698b5b395b0956175b593b193b072b781b261762195b875b6b576b176b39563756175b593b193b7817621218063b995b875b6b576b176b3856175b781827176212180b576b1766175827150317621218061756184b593))).map Grid.toRows)
private def box27785_15_gram22_run32 : Option (Grid 12) := box27785_15_gram22_run32Rows.map Grid.ofRows
private theorem box27785_15_gram22_run32_eq : (box27785_15_gram22_run0.bind (run row27785Orientation.signs 32 0x7385736585b463b475a4b38464a35483a6537621b490218085b995b864b863b853b875b6b57698b5b395b384b084b59380939853b07286b182b1b781b26186217621b49085b995b8b098b576b17698b5b395b0956175b593b193b072b781b261762195b875b6b576b176b39563756175b593b193b7817621218063b995b875b6b576b176b3856175b781827176212180b576b1766175827150317621218061756184b593)) = box27785_15_gram22_run32 := by decide +kernel

private def box27785_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram22_run32.bind (run row27785Orientation.signs 32 0x7385736585b463b475a4b38464a35483a6537621b490218085b995b864b863b853b875b6b57698b5b395b384b084b59380939853b07286b182b1b781b26186217621b49085b995b8b098b576b17698b5b395b0956175b593b193b072b781b261762195b8))).map Grid.toRows)
private def box27785_15_gram22_run64 : Option (Grid 12) := box27785_15_gram22_run64Rows.map Grid.ofRows
private theorem box27785_15_gram22_run64_eq : (box27785_15_gram22_run32.bind (run row27785Orientation.signs 32 0x7385736585b463b475a4b38464a35483a6537621b490218085b995b864b863b853b875b6b57698b5b395b384b084b59380939853b07286b182b1b781b26186217621b49085b995b8b098b576b17698b5b395b0956175b593b193b072b781b261762195b8)) = box27785_15_gram22_run64 := by decide +kernel

private def box27785_15_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram22_run64.bind (run row27785Orientation.signs 18 0x7385736585b463b475a4b38464a35483a6537621b490218085b995b864b863b853b875b6))).map Grid.toRows)
private def box27785_15_gram22_run96 : Option (Grid 12) := box27785_15_gram22_run96Rows.map Grid.ofRows
private theorem box27785_15_gram22_run96_eq : (box27785_15_gram22_run64.bind (run row27785Orientation.signs 18 0x7385736585b463b475a4b38464a35483a6537621b490218085b995b864b863b853b875b6)) = box27785_15_gram22_run96 := by decide +kernel

private theorem box27785_15_gram22_run : box27785_15_gram21_left.bind (run row27785Orientation.signs 114 0x7385736585b463b475a4b38464a35483a6537621b490218085b995b864b863b853b875b6b57698b5b395b384b084b59380939853b07286b182b1b781b26186217621b49085b995b8b098b576b17698b5b395b0956175b593b193b072b781b261762195b875b6b576b176b39563756175b593b193b7817621218063b995b875b6b576b176b3856175b781827176212180b576b1766175827150317621218061756184b5938543b7818271954153417621218061a5a685648585a475a480a470a454a3b19386718271a051218071a4a784b384a3847384b184a184a0849843854381438043) = box27785_15_gram22_run96 :=
  run_from_eq row27785Orientation.signs 32 82 0x7385736585b463b475a4b38464a35483a6537621b490218085b995b864b863b853b875b6b57698b5b395b384b084b59380939853b07286b182b1b781b26186217621b49085b995b8b098b576b17698b5b395b0956175b593b193b072b781b261762195b875b6b576b176b39563756175b593b193b7817621218063b995b875b6b576b176b3856175b781827176212180b576b1766175827150317621218061756184b5938543b7818271954153417621218061a5a685648585a475a480a470a454a3b19386718271a051218071a4a784b384a3847384b184a184a0849843854381438043 box27785_15_gram22_run0_eq (run_from_eq row27785Orientation.signs 32 50 0x7385736585b463b475a4b38464a35483a6537621b490218085b995b864b863b853b875b6b57698b5b395b384b084b59380939853b07286b182b1b781b26186217621b49085b995b8b098b576b17698b5b395b0956175b593b193b072b781b261762195b875b6b576b176b39563756175b593b193b7817621218063b995b875b6b576b176b3856175b781827176212180b576b1766175827150317621218061756184b593 box27785_15_gram22_run32_eq (run_from_eq row27785Orientation.signs 32 18 0x7385736585b463b475a4b38464a35483a6537621b490218085b995b864b863b853b875b6b57698b5b395b384b084b59380939853b07286b182b1b781b26186217621b49085b995b8b098b576b17698b5b395b0956175b593b193b072b781b261762195b8 box27785_15_gram22_run64_eq (box27785_15_gram22_run96_eq)))

def box27785_15_gram22 : Tree 12 := .close 114 0x7385736585b463b475a4b38464a35483a6537621b490218085b995b864b863b853b875b6b57698b5b395b384b084b59380939853b07286b182b1b781b26186217621b49085b995b8b098b576b17698b5b395b0956175b593b193b072b781b261762195b875b6b576b176b39563756175b593b193b7817621218063b995b875b6b576b176b3856175b781827176212180b576b1766175827150317621218061756184b5938543b7818271954153417621218061a5a685648585a475a480a470a454a3b19386718271a051218071a4a784b384a3847384b184a184a0849843854381438043
private theorem box27785_15_gram22_checked : box27785_15_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram22_run (by decide +kernel)

private def box27785_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram21_right.bind (run row27785Orientation.signs 32 0x53b995b8b39885b6b57698b5b593b78186217621218085b995b8b576b17661757584b5938543b78182719541534176212180617585a475a454a3b193827176212180b39861a571a4a784a384b184a18481939843804382712180))).map Grid.toRows)
private def box27785_15_gram23_run0 : Option (Grid 12) := box27785_15_gram23_run0Rows.map Grid.ofRows
private theorem box27785_15_gram23_run0_eq : (box27785_15_gram21_right.bind (run row27785Orientation.signs 32 0x53b995b8b39885b6b57698b5b593b78186217621218085b995b8b576b17661757584b5938543b78182719541534176212180617585a475a454a3b193827176212180b39861a571a4a784a384b184a18481939843804382712180)) = box27785_15_gram23_run0 := by decide +kernel

private def box27785_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram23_run0.bind (run row27785Orientation.signs 13 0x53b995b8b39885b6b57698b5b593b78186217621218085b995b8))).map Grid.toRows)
private def box27785_15_gram23_run32 : Option (Grid 12) := box27785_15_gram23_run32Rows.map Grid.ofRows
private theorem box27785_15_gram23_run32_eq : (box27785_15_gram23_run0.bind (run row27785Orientation.signs 13 0x53b995b8b39885b6b57698b5b593b78186217621218085b995b8)) = box27785_15_gram23_run32 := by decide +kernel

private theorem box27785_15_gram23_run : box27785_15_gram21_right.bind (run row27785Orientation.signs 45 0x53b995b8b39885b6b57698b5b593b78186217621218085b995b8b576b17661757584b5938543b78182719541534176212180617585a475a454a3b193827176212180b39861a571a4a784a384b184a18481939843804382712180) = box27785_15_gram23_run32 :=
  run_from_eq row27785Orientation.signs 32 13 0x53b995b8b39885b6b57698b5b593b78186217621218085b995b8b576b17661757584b5938543b78182719541534176212180617585a475a454a3b193827176212180b39861a571a4a784a384b184a18481939843804382712180 box27785_15_gram23_run0_eq (box27785_15_gram23_run32_eq)

def box27785_15_gram23 : Tree 12 := .close 45 0x53b995b8b39885b6b57698b5b593b78186217621218085b995b8b576b17661757584b5938543b78182719541534176212180617585a475a454a3b193827176212180b39861a571a4a784a384b184a18481939843804382712180
private theorem box27785_15_gram23_checked : box27785_15_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram23_run (by decide +kernel)

def box27785_15_gram21 : Tree 12 := .split 25 0x8271218082712180827171a4a18454a3819398432180827021409830a18770a4b384a384a08491438143a043904380434031 4 8 (-79726608603989) box27785_15_gram22 box27785_15_gram23
private theorem box27785_15_gram21_checked : box27785_15_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram21_run box27785_15_gram21_left_eq box27785_15_gram21_right_eq box27785_15_gram22_checked box27785_15_gram23_checked

def box27785_15_gram19 : Tree 12 := .split 1 0xa784 3 4 (73442470514898) box27785_15_gram20 box27785_15_gram21
private theorem box27785_15_gram19_checked : box27785_15_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram19_run box27785_15_gram19_left_eq box27785_15_gram19_right_eq box27785_15_gram20_checked box27785_15_gram21_checked

def box27785_15_gram11 : Tree 12 := .split 7 0xb083a0955043954154a391435431 4 8 (-89696655934066) box27785_15_gram12 box27785_15_gram19
theorem box27785_15_gram11_checked : box27785_15_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram11_run box27785_15_gram11_left_eq box27785_15_gram11_right_eq box27785_15_gram12_checked box27785_15_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
