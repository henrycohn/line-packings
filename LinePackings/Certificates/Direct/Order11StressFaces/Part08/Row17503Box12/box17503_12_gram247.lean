module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram161_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_12_gram247_run0 : Option (Grid 11) := box17503_12_gram247_run0Rows.map Grid.ofRows
private theorem box17503_12_gram247_run0_eq : (box17503_12_gram161_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram247_run0 := by decide +kernel

private theorem box17503_12_gram247_run : box17503_12_gram161_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram247_run0 :=
  box17503_12_gram247_run0_eq

private def box17503_12_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram247_run0 0 0 1 10 (75534551577465) false).map Grid.toRows)
private def box17503_12_gram247_left : Option (Grid 11) := box17503_12_gram247_leftRows.map Grid.ofRows
private theorem box17503_12_gram247_left_eq : splitChild? row17503Orientation.signs box17503_12_gram247_run0 0 0 1 10 (75534551577465) false = box17503_12_gram247_left := by decide +kernel

private def box17503_12_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram247_run0 0 0 1 10 (75534551577465) true).map Grid.toRows)
private def box17503_12_gram247_right : Option (Grid 11) := box17503_12_gram247_rightRows.map Grid.ofRows
private theorem box17503_12_gram247_right_eq : splitChild? row17503Orientation.signs box17503_12_gram247_run0 0 0 1 10 (75534551577465) true = box17503_12_gram247_right := by decide +kernel

private theorem box17503_12_gram248_run : box17503_12_gram247_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram247_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram247_left

private def box17503_12_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram247_left 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram248_left : Option (Grid 11) := box17503_12_gram248_leftRows.map Grid.ofRows
private theorem box17503_12_gram248_left_eq : splitChild? row17503Orientation.signs box17503_12_gram247_left 0 0 8 10 (-174951694146126) false = box17503_12_gram248_left := by decide +kernel

private def box17503_12_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram247_left 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram248_right : Option (Grid 11) := box17503_12_gram248_rightRows.map Grid.ofRows
private theorem box17503_12_gram248_right_eq : splitChild? row17503Orientation.signs box17503_12_gram247_left 0 0 8 10 (-174951694146126) true = box17503_12_gram248_right := by decide +kernel

private def box17503_12_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram248_left.bind (run row17503Orientation.signs 5 0xa941903191a887a184a1))).map Grid.toRows)
private def box17503_12_gram249_run0 : Option (Grid 11) := box17503_12_gram249_run0Rows.map Grid.ofRows
private theorem box17503_12_gram249_run0_eq : (box17503_12_gram248_left.bind (run row17503Orientation.signs 5 0xa941903191a887a184a1)) = box17503_12_gram249_run0 := by decide +kernel

private theorem box17503_12_gram249_run : box17503_12_gram248_left.bind (run row17503Orientation.signs 5 0xa941903191a887a184a1) = box17503_12_gram249_run0 :=
  box17503_12_gram249_run0_eq

private def box17503_12_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram249_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram249_left : Option (Grid 11) := box17503_12_gram249_leftRows.map Grid.ofRows
private theorem box17503_12_gram249_left_eq : splitChild? row17503Orientation.signs box17503_12_gram249_run0 0 0 1 8 (175674654394200) false = box17503_12_gram249_left := by decide +kernel

private def box17503_12_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram249_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram249_right : Option (Grid 11) := box17503_12_gram249_rightRows.map Grid.ofRows
private theorem box17503_12_gram249_right_eq : splitChild? row17503Orientation.signs box17503_12_gram249_run0 0 0 1 8 (175674654394200) true = box17503_12_gram249_right := by decide +kernel

private def box17503_12_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram249_left.bind (run row17503Orientation.signs 8 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271729682a592a1a271a980729697a192a190a121a0a98090a1a0414031a98090a14381a0414031718384a14381a0818031))).map Grid.toRows)
private def box17503_12_gram250_run0 : Option (Grid 11) := box17503_12_gram250_run0Rows.map Grid.ofRows
private theorem box17503_12_gram250_run0_eq : (box17503_12_gram249_left.bind (run row17503Orientation.signs 8 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271729682a592a1a271a980729697a192a190a121a0a98090a1a0414031a98090a14381a0414031718384a14381a0818031)) = box17503_12_gram250_run0 := by decide +kernel

private def box17503_12_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram250_run0.bind (run row17503Orientation.signs 8 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271729682a592a1a271a980729697a192a190a121a0a98090a1a0414031a98090a1))).map Grid.toRows)
private def box17503_12_gram250_run8 : Option (Grid 11) := box17503_12_gram250_run8Rows.map Grid.ofRows
private theorem box17503_12_gram250_run8_eq : (box17503_12_gram250_run0.bind (run row17503Orientation.signs 8 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271729682a592a1a271a980729697a192a190a121a0a98090a1a0414031a98090a1)) = box17503_12_gram250_run8 := by decide +kernel

private def box17503_12_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram250_run8.bind (run row17503Orientation.signs 8 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271729682a592a1a271a980729697a192a1))).map Grid.toRows)
private def box17503_12_gram250_run16 : Option (Grid 11) := box17503_12_gram250_run16Rows.map Grid.ofRows
private theorem box17503_12_gram250_run16_eq : (box17503_12_gram250_run8.bind (run row17503Orientation.signs 8 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271729682a592a1a271a980729697a192a1)) = box17503_12_gram250_run16 := by decide +kernel

private def box17503_12_gram250_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram250_run16.bind (run row17503Orientation.signs 8 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271))).map Grid.toRows)
private def box17503_12_gram250_run24 : Option (Grid 11) := box17503_12_gram250_run24Rows.map Grid.ofRows
private theorem box17503_12_gram250_run24_eq : (box17503_12_gram250_run16.bind (run row17503Orientation.signs 8 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271)) = box17503_12_gram250_run24 := by decide +kernel

private def box17503_12_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram250_run24.bind (run row17503Orientation.signs 8 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a271))).map Grid.toRows)
private def box17503_12_gram250_run32 : Option (Grid 11) := box17503_12_gram250_run32Rows.map Grid.ofRows
private theorem box17503_12_gram250_run32_eq : (box17503_12_gram250_run24.bind (run row17503Orientation.signs 8 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a271)) = box17503_12_gram250_run32 := by decide +kernel

private def box17503_12_gram250_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram250_run32.bind (run row17503Orientation.signs 8 0x8132328182312130321082a5a2853281))).map Grid.toRows)
private def box17503_12_gram250_run40 : Option (Grid 11) := box17503_12_gram250_run40Rows.map Grid.ofRows
private theorem box17503_12_gram250_run40_eq : (box17503_12_gram250_run32.bind (run row17503Orientation.signs 8 0x8132328182312130321082a5a2853281)) = box17503_12_gram250_run40 := by decide +kernel

private theorem box17503_12_gram250_run : box17503_12_gram249_left.bind (run row17503Orientation.signs 48 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271729682a592a1a271a980729697a192a190a121a0a98090a1a0414031a98090a14381a0414031718384a14381a0818031) = box17503_12_gram250_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271729682a592a1a271a980729697a192a190a121a0a98090a1a0414031a98090a14381a0414031718384a14381a0818031 box17503_12_gram250_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271729682a592a1a271a980729697a192a190a121a0a98090a1a0414031a98090a1 box17503_12_gram250_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271729682a592a1a271a980729697a192a1 box17503_12_gram250_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271 box17503_12_gram250_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a271 box17503_12_gram250_run32_eq (box17503_12_gram250_run40_eq)))))

def box17503_12_gram250 : Tree 11 := .close 48 0x8132328182312130321082a5a2853281a271823121803210729682a592a1a27121a07296a28592a121a082a5a285a271729682a592a1a271a980729697a192a190a121a0a98090a1a0414031a98090a14381a0414031718384a14381a0818031
private theorem box17503_12_gram250_checked : box17503_12_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram249_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram250_run (by decide +kernel)

private def box17503_12_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram249_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_12_gram251_run0 : Option (Grid 11) := box17503_12_gram251_run0Rows.map Grid.ofRows
private theorem box17503_12_gram251_run0_eq : (box17503_12_gram249_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_12_gram251_run0 := by decide +kernel

private theorem box17503_12_gram251_run : box17503_12_gram249_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_12_gram251_run0 :=
  box17503_12_gram251_run0_eq

def box17503_12_gram251 : Tree 11 := .close 2 0xa0848431
private theorem box17503_12_gram251_checked : box17503_12_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram249_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram251_run (by decide +kernel)

def box17503_12_gram249 : Tree 11 := .split 5 0xa941903191a887a184a1 1 8 (175674654394200) box17503_12_gram250 box17503_12_gram251
private theorem box17503_12_gram249_checked : box17503_12_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram248_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram249_run box17503_12_gram249_left_eq box17503_12_gram249_right_eq box17503_12_gram250_checked box17503_12_gram251_checked

private def box17503_12_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram248_right.bind (run row17503Orientation.signs 3 0x75a891a8a285))).map Grid.toRows)
private def box17503_12_gram252_run0 : Option (Grid 11) := box17503_12_gram252_run0Rows.map Grid.ofRows
private theorem box17503_12_gram252_run0_eq : (box17503_12_gram248_right.bind (run row17503Orientation.signs 3 0x75a891a8a285)) = box17503_12_gram252_run0 := by decide +kernel

private theorem box17503_12_gram252_run : box17503_12_gram248_right.bind (run row17503Orientation.signs 3 0x75a891a8a285) = box17503_12_gram252_run0 :=
  box17503_12_gram252_run0_eq

private def box17503_12_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram252_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram252_left : Option (Grid 11) := box17503_12_gram252_leftRows.map Grid.ofRows
private theorem box17503_12_gram252_left_eq : splitChild? row17503Orientation.signs box17503_12_gram252_run0 0 0 1 8 (175674654394200) false = box17503_12_gram252_left := by decide +kernel

private def box17503_12_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram252_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram252_right : Option (Grid 11) := box17503_12_gram252_rightRows.map Grid.ofRows
private theorem box17503_12_gram252_right_eq : splitChild? row17503Orientation.signs box17503_12_gram252_run0 0 0 1 8 (175674654394200) true = box17503_12_gram252_right := by decide +kernel

private def box17503_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram252_left.bind (run row17503Orientation.signs 4 0x90839381a0818031))).map Grid.toRows)
private def box17503_12_gram253_run0 : Option (Grid 11) := box17503_12_gram253_run0Rows.map Grid.ofRows
private theorem box17503_12_gram253_run0_eq : (box17503_12_gram252_left.bind (run row17503Orientation.signs 4 0x90839381a0818031)) = box17503_12_gram253_run0 := by decide +kernel

private theorem box17503_12_gram253_run : box17503_12_gram252_left.bind (run row17503Orientation.signs 4 0x90839381a0818031) = box17503_12_gram253_run0 :=
  box17503_12_gram253_run0_eq

private def box17503_12_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram253_run0 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram253_left : Option (Grid 11) := box17503_12_gram253_leftRows.map Grid.ofRows
private theorem box17503_12_gram253_left_eq : splitChild? row17503Orientation.signs box17503_12_gram253_run0 0 0 1 10 (63107408756382) false = box17503_12_gram253_left := by decide +kernel

private def box17503_12_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram253_run0 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram253_right : Option (Grid 11) := box17503_12_gram253_rightRows.map Grid.ofRows
private theorem box17503_12_gram253_right_eq : splitChild? row17503Orientation.signs box17503_12_gram253_run0 0 0 1 10 (63107408756382) true = box17503_12_gram253_right := by decide +kernel

private def box17503_12_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram253_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1))).map Grid.toRows)
private def box17503_12_gram254_run0 : Option (Grid 11) := box17503_12_gram254_run0Rows.map Grid.ofRows
private theorem box17503_12_gram254_run0_eq : (box17503_12_gram253_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1)) = box17503_12_gram254_run0 := by decide +kernel

private theorem box17503_12_gram254_run : box17503_12_gram253_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1) = box17503_12_gram254_run0 :=
  box17503_12_gram254_run0_eq

private def box17503_12_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram254_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram254_left : Option (Grid 11) := box17503_12_gram254_leftRows.map Grid.ofRows
private theorem box17503_12_gram254_left_eq : splitChild? row17503Orientation.signs box17503_12_gram254_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram254_left := by decide +kernel

private def box17503_12_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram254_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram254_right : Option (Grid 11) := box17503_12_gram254_rightRows.map Grid.ofRows
private theorem box17503_12_gram254_right_eq : splitChild? row17503Orientation.signs box17503_12_gram254_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram254_right := by decide +kernel

private def box17503_12_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram254_left.bind (run row17503Orientation.signs 6 0x90a1a98090a1a98090a1a980))).map Grid.toRows)
private def box17503_12_gram255_run0 : Option (Grid 11) := box17503_12_gram255_run0Rows.map Grid.ofRows
private theorem box17503_12_gram255_run0_eq : (box17503_12_gram254_left.bind (run row17503Orientation.signs 6 0x90a1a98090a1a98090a1a980)) = box17503_12_gram255_run0 := by decide +kernel

private theorem box17503_12_gram255_run : box17503_12_gram254_left.bind (run row17503Orientation.signs 6 0x90a1a98090a1a98090a1a980) = box17503_12_gram255_run0 :=
  box17503_12_gram255_run0_eq

private def box17503_12_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram255_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram255_left : Option (Grid 11) := box17503_12_gram255_leftRows.map Grid.ofRows
private theorem box17503_12_gram255_left_eq : splitChild? row17503Orientation.signs box17503_12_gram255_run0 0 0 1 8 (163608991697155) false = box17503_12_gram255_left := by decide +kernel

private def box17503_12_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram255_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram255_right : Option (Grid 11) := box17503_12_gram255_rightRows.map Grid.ofRows
private theorem box17503_12_gram255_right_eq : splitChild? row17503Orientation.signs box17503_12_gram255_run0 0 0 1 8 (163608991697155) true = box17503_12_gram255_right := by decide +kernel

private def box17503_12_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram255_left.bind (run row17503Orientation.signs 8 0x7521218082305120321021a97296927697a175a192a172a1a25121a0a980512051a850a8a08190818031))).map Grid.toRows)
private def box17503_12_gram256_run0 : Option (Grid 11) := box17503_12_gram256_run0Rows.map Grid.ofRows
private theorem box17503_12_gram256_run0_eq : (box17503_12_gram255_left.bind (run row17503Orientation.signs 8 0x7521218082305120321021a97296927697a175a192a172a1a25121a0a980512051a850a8a08190818031)) = box17503_12_gram256_run0 := by decide +kernel

private def box17503_12_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram256_run0.bind (run row17503Orientation.signs 8 0x7521218082305120321021a97296927697a175a192a172a1a251))).map Grid.toRows)
private def box17503_12_gram256_run8 : Option (Grid 11) := box17503_12_gram256_run8Rows.map Grid.ofRows
private theorem box17503_12_gram256_run8_eq : (box17503_12_gram256_run0.bind (run row17503Orientation.signs 8 0x7521218082305120321021a97296927697a175a192a172a1a251)) = box17503_12_gram256_run8 := by decide +kernel

private def box17503_12_gram256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram256_run8.bind (run row17503Orientation.signs 5 0x75212180823051203210))).map Grid.toRows)
private def box17503_12_gram256_run16 : Option (Grid 11) := box17503_12_gram256_run16Rows.map Grid.ofRows
private theorem box17503_12_gram256_run16_eq : (box17503_12_gram256_run8.bind (run row17503Orientation.signs 5 0x75212180823051203210)) = box17503_12_gram256_run16 := by decide +kernel

private theorem box17503_12_gram256_run : box17503_12_gram255_left.bind (run row17503Orientation.signs 21 0x7521218082305120321021a97296927697a175a192a172a1a25121a0a980512051a850a8a08190818031) = box17503_12_gram256_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x7521218082305120321021a97296927697a175a192a172a1a25121a0a980512051a850a8a08190818031 box17503_12_gram256_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x7521218082305120321021a97296927697a175a192a172a1a251 box17503_12_gram256_run8_eq (box17503_12_gram256_run16_eq))

def box17503_12_gram256 : Tree 11 := .close 21 0x7521218082305120321021a97296927697a175a192a172a1a25121a0a980512051a850a8a08190818031
private theorem box17503_12_gram256_checked : box17503_12_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram255_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram256_run (by decide +kernel)

private def box17503_12_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram255_right.bind (run row17503Orientation.signs 8 0x21a7729692767183875397a175a192a172a1a25121a0a980512053a891a851a850a8a384718387a1a3814381a081908184318031))).map Grid.toRows)
private def box17503_12_gram257_run0 : Option (Grid 11) := box17503_12_gram257_run0Rows.map Grid.ofRows
private theorem box17503_12_gram257_run0_eq : (box17503_12_gram255_right.bind (run row17503Orientation.signs 8 0x21a7729692767183875397a175a192a172a1a25121a0a980512053a891a851a850a8a384718387a1a3814381a081908184318031)) = box17503_12_gram257_run0 := by decide +kernel

private def box17503_12_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram257_run0.bind (run row17503Orientation.signs 8 0x21a7729692767183875397a175a192a172a1a25121a0a980512053a891a851a850a8a384))).map Grid.toRows)
private def box17503_12_gram257_run8 : Option (Grid 11) := box17503_12_gram257_run8Rows.map Grid.ofRows
private theorem box17503_12_gram257_run8_eq : (box17503_12_gram257_run0.bind (run row17503Orientation.signs 8 0x21a7729692767183875397a175a192a172a1a25121a0a980512053a891a851a850a8a384)) = box17503_12_gram257_run8 := by decide +kernel

private def box17503_12_gram257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram257_run8.bind (run row17503Orientation.signs 8 0x21a7729692767183875397a175a192a172a1a251))).map Grid.toRows)
private def box17503_12_gram257_run16 : Option (Grid 11) := box17503_12_gram257_run16Rows.map Grid.ofRows
private theorem box17503_12_gram257_run16_eq : (box17503_12_gram257_run8.bind (run row17503Orientation.signs 8 0x21a7729692767183875397a175a192a172a1a251)) = box17503_12_gram257_run16 := by decide +kernel

private def box17503_12_gram257_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram257_run16.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_12_gram257_run24 : Option (Grid 11) := box17503_12_gram257_run24Rows.map Grid.ofRows
private theorem box17503_12_gram257_run24_eq : (box17503_12_gram257_run16.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_12_gram257_run24 := by decide +kernel

private theorem box17503_12_gram257_run : box17503_12_gram255_right.bind (run row17503Orientation.signs 26 0x21a7729692767183875397a175a192a172a1a25121a0a980512053a891a851a850a8a384718387a1a3814381a081908184318031) = box17503_12_gram257_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a7729692767183875397a175a192a172a1a25121a0a980512053a891a851a850a8a384718387a1a3814381a081908184318031 box17503_12_gram257_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7729692767183875397a175a192a172a1a25121a0a980512053a891a851a850a8a384 box17503_12_gram257_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7729692767183875397a175a192a172a1a251 box17503_12_gram257_run16_eq (box17503_12_gram257_run24_eq)))

def box17503_12_gram257 : Tree 11 := .close 26 0x21a7729692767183875397a175a192a172a1a25121a0a980512053a891a851a850a8a384718387a1a3814381a081908184318031
private theorem box17503_12_gram257_checked : box17503_12_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram255_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram257_run (by decide +kernel)

def box17503_12_gram255 : Tree 11 := .split 6 0x90a1a98090a1a98090a1a980 1 8 (163608991697155) box17503_12_gram256 box17503_12_gram257
private theorem box17503_12_gram255_checked : box17503_12_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram254_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram255_run box17503_12_gram255_left_eq box17503_12_gram255_right_eq box17503_12_gram256_checked box17503_12_gram257_checked

private def box17503_12_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram254_right.bind (run row17503Orientation.signs 7 0xa98075a190a1a980512051a850a8))).map Grid.toRows)
private def box17503_12_gram258_run0 : Option (Grid 11) := box17503_12_gram258_run0Rows.map Grid.ofRows
private theorem box17503_12_gram258_run0_eq : (box17503_12_gram254_right.bind (run row17503Orientation.signs 7 0xa98075a190a1a980512051a850a8)) = box17503_12_gram258_run0 := by decide +kernel

private theorem box17503_12_gram258_run : box17503_12_gram254_right.bind (run row17503Orientation.signs 7 0xa98075a190a1a980512051a850a8) = box17503_12_gram258_run0 :=
  box17503_12_gram258_run0_eq

private def box17503_12_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram258_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram258_left : Option (Grid 11) := box17503_12_gram258_leftRows.map Grid.ofRows
private theorem box17503_12_gram258_left_eq : splitChild? row17503Orientation.signs box17503_12_gram258_run0 0 0 1 8 (163608991697155) false = box17503_12_gram258_left := by decide +kernel

private def box17503_12_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram258_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram258_right : Option (Grid 11) := box17503_12_gram258_rightRows.map Grid.ofRows
private theorem box17503_12_gram258_right_eq : splitChild? row17503Orientation.signs box17503_12_gram258_run0 0 0 1 8 (163608991697155) true = box17503_12_gram258_right := by decide +kernel

private def box17503_12_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram258_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a85187918487a384a190a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram259_run0 : Option (Grid 11) := box17503_12_gram259_run0Rows.map Grid.ofRows
private theorem box17503_12_gram259_run0_eq : (box17503_12_gram258_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a85187918487a384a190a1a381a0818031)) = box17503_12_gram259_run0 := by decide +kernel

private def box17503_12_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram259_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a8))).map Grid.toRows)
private def box17503_12_gram259_run8 : Option (Grid 11) := box17503_12_gram259_run8Rows.map Grid.ofRows
private theorem box17503_12_gram259_run8_eq : (box17503_12_gram259_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a8)) = box17503_12_gram259_run8 := by decide +kernel

private theorem box17503_12_gram259_run : box17503_12_gram258_left.bind (run row17503Orientation.signs 16 0x21a7729697a192a1a25121a0a98051a85187918487a384a190a1a381a0818031) = box17503_12_gram259_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a7729697a192a1a25121a0a98051a85187918487a384a190a1a381a0818031 box17503_12_gram259_run0_eq (box17503_12_gram259_run8_eq)

def box17503_12_gram259 : Tree 11 := .close 16 0x21a7729697a192a1a25121a0a98051a85187918487a384a190a1a381a0818031
private theorem box17503_12_gram259_checked : box17503_12_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram258_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram259_run (by decide +kernel)

private def box17503_12_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram258_right.bind (run row17503Orientation.signs 8 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a87296927697a192a172a193819081a251a041403121a0a980512051a850a89184908484a190a14381a081408184318031))).map Grid.toRows)
private def box17503_12_gram260_run0 : Option (Grid 11) := box17503_12_gram260_run0Rows.map Grid.ofRows
private theorem box17503_12_gram260_run0_eq : (box17503_12_gram258_right.bind (run row17503Orientation.signs 8 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a87296927697a192a172a193819081a251a041403121a0a980512051a850a89184908484a190a14381a081408184318031)) = box17503_12_gram260_run0 := by decide +kernel

private def box17503_12_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram260_run0.bind (run row17503Orientation.signs 8 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a87296927697a192a172a193819081a251a041403121a0a980512051a850a89184))).map Grid.toRows)
private def box17503_12_gram260_run8 : Option (Grid 11) := box17503_12_gram260_run8Rows.map Grid.ofRows
private theorem box17503_12_gram260_run8_eq : (box17503_12_gram260_run0.bind (run row17503Orientation.signs 8 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a87296927697a192a172a193819081a251a041403121a0a980512051a850a89184)) = box17503_12_gram260_run8 := by decide +kernel

private def box17503_12_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram260_run8.bind (run row17503Orientation.signs 8 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a87296927697a192a172a193819081a251))).map Grid.toRows)
private def box17503_12_gram260_run16 : Option (Grid 11) := box17503_12_gram260_run16Rows.map Grid.ofRows
private theorem box17503_12_gram260_run16_eq : (box17503_12_gram260_run8.bind (run row17503Orientation.signs 8 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a87296927697a192a172a193819081a251)) = box17503_12_gram260_run16 := by decide +kernel

private def box17503_12_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram260_run16.bind (run row17503Orientation.signs 8 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a8))).map Grid.toRows)
private def box17503_12_gram260_run24 : Option (Grid 11) := box17503_12_gram260_run24Rows.map Grid.ofRows
private theorem box17503_12_gram260_run24_eq : (box17503_12_gram260_run16.bind (run row17503Orientation.signs 8 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a8)) = box17503_12_gram260_run24 := by decide +kernel

private def box17503_12_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram260_run24.bind (run row17503Orientation.signs 8 0x907390a270a2a092709290729762a05292a1))).map Grid.toRows)
private def box17503_12_gram260_run32 : Option (Grid 11) := box17503_12_gram260_run32Rows.map Grid.ofRows
private theorem box17503_12_gram260_run32_eq : (box17503_12_gram260_run24.bind (run row17503Orientation.signs 8 0x907390a270a2a092709290729762a05292a1)) = box17503_12_gram260_run32 := by decide +kernel

private def box17503_12_gram260_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram260_run32.bind (run row17503Orientation.signs 1 0x9073))).map Grid.toRows)
private def box17503_12_gram260_run40 : Option (Grid 11) := box17503_12_gram260_run40Rows.map Grid.ofRows
private theorem box17503_12_gram260_run40_eq : (box17503_12_gram260_run32.bind (run row17503Orientation.signs 1 0x9073)) = box17503_12_gram260_run40 := by decide +kernel

private theorem box17503_12_gram260_run : box17503_12_gram258_right.bind (run row17503Orientation.signs 41 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a87296927697a192a172a193819081a251a041403121a0a980512051a850a89184908484a190a14381a081408184318031) = box17503_12_gram260_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a87296927697a192a172a193819081a251a041403121a0a980512051a850a89184908484a190a14381a081408184318031 box17503_12_gram260_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a87296927697a192a172a193819081a251a041403121a0a980512051a850a89184 box17503_12_gram260_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a87296927697a192a172a193819081a251 box17503_12_gram260_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a8 box17503_12_gram260_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x907390a270a2a092709290729762a05292a1 box17503_12_gram260_run32_eq (box17503_12_gram260_run40_eq)))))

def box17503_12_gram260 : Tree 11 := .close 41 0x907390a270a2a092709290729762a05292a172a170a1a271a25121a0a98051a850a87296927697a192a172a193819081a251a041403121a0a980512051a850a89184908484a190a14381a081408184318031
private theorem box17503_12_gram260_checked : box17503_12_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram258_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram260_run (by decide +kernel)

def box17503_12_gram258 : Tree 11 := .split 7 0xa98075a190a1a980512051a850a8 1 8 (163608991697155) box17503_12_gram259 box17503_12_gram260
private theorem box17503_12_gram258_checked : box17503_12_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram254_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram258_run box17503_12_gram258_left_eq box17503_12_gram258_right_eq box17503_12_gram259_checked box17503_12_gram260_checked

def box17503_12_gram254 : Tree 11 := .split 5 0xa04140314381918484a1 8 10 (-162524551325044) box17503_12_gram255 box17503_12_gram258
private theorem box17503_12_gram254_checked : box17503_12_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram253_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram254_run box17503_12_gram254_left_eq box17503_12_gram254_right_eq box17503_12_gram255_checked box17503_12_gram258_checked

private def box17503_12_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram253_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_12_gram261_run0 : Option (Grid 11) := box17503_12_gram261_run0Rows.map Grid.ofRows
private theorem box17503_12_gram261_run0_eq : (box17503_12_gram253_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_12_gram261_run0 := by decide +kernel

private theorem box17503_12_gram261_run : box17503_12_gram253_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_12_gram261_run0 :=
  box17503_12_gram261_run0_eq

private def box17503_12_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram261_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram261_left : Option (Grid 11) := box17503_12_gram261_leftRows.map Grid.ofRows
private theorem box17503_12_gram261_left_eq : splitChild? row17503Orientation.signs box17503_12_gram261_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram261_left := by decide +kernel

private def box17503_12_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram261_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram261_right : Option (Grid 11) := box17503_12_gram261_rightRows.map Grid.ofRows
private theorem box17503_12_gram261_right_eq : splitChild? row17503Orientation.signs box17503_12_gram261_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram261_right := by decide +kernel

private def box17503_12_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram261_left.bind (run row17503Orientation.signs 8 0x3210729692a121a090a1a041403197a14381a94191a8718387a184a1a081))).map Grid.toRows)
private def box17503_12_gram262_run0 : Option (Grid 11) := box17503_12_gram262_run0Rows.map Grid.ofRows
private theorem box17503_12_gram262_run0_eq : (box17503_12_gram261_left.bind (run row17503Orientation.signs 8 0x3210729692a121a090a1a041403197a14381a94191a8718387a184a1a081)) = box17503_12_gram262_run0 := by decide +kernel

private def box17503_12_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram262_run0.bind (run row17503Orientation.signs 7 0x3210729692a121a090a1a0414031))).map Grid.toRows)
private def box17503_12_gram262_run8 : Option (Grid 11) := box17503_12_gram262_run8Rows.map Grid.ofRows
private theorem box17503_12_gram262_run8_eq : (box17503_12_gram262_run0.bind (run row17503Orientation.signs 7 0x3210729692a121a090a1a0414031)) = box17503_12_gram262_run8 := by decide +kernel

private theorem box17503_12_gram262_run : box17503_12_gram261_left.bind (run row17503Orientation.signs 15 0x3210729692a121a090a1a041403197a14381a94191a8718387a184a1a081) = box17503_12_gram262_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x3210729692a121a090a1a041403197a14381a94191a8718387a184a1a081 box17503_12_gram262_run0_eq (box17503_12_gram262_run8_eq)

private def box17503_12_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram262_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram262_left : Option (Grid 11) := box17503_12_gram262_leftRows.map Grid.ofRows
private theorem box17503_12_gram262_left_eq : splitChild? row17503Orientation.signs box17503_12_gram262_run8 0 0 1 8 (163608991697155) false = box17503_12_gram262_left := by decide +kernel

private def box17503_12_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram262_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram262_right : Option (Grid 11) := box17503_12_gram262_rightRows.map Grid.ofRows
private theorem box17503_12_gram262_right_eq : splitChild? row17503Orientation.signs box17503_12_gram262_run8 0 0 1 8 (163608991697155) true = box17503_12_gram262_right := by decide +kernel

private def box17503_12_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram262_left.bind (run row17503Orientation.signs 8 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5a28597a192a1a3814381a271a251a341a0418231403142a021a0a980512051a850a8718384a140a14381a08190818031))).map Grid.toRows)
private def box17503_12_gram263_run0 : Option (Grid 11) := box17503_12_gram263_run0Rows.map Grid.ofRows
private theorem box17503_12_gram263_run0_eq : (box17503_12_gram262_left.bind (run row17503Orientation.signs 8 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5a28597a192a1a3814381a271a251a341a0418231403142a021a0a980512051a850a8718384a140a14381a08190818031)) = box17503_12_gram263_run0 := by decide +kernel

private def box17503_12_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram263_run0.bind (run row17503Orientation.signs 8 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5a28597a192a1a3814381a271a251a341a0418231403142a021a0a980512051a8))).map Grid.toRows)
private def box17503_12_gram263_run8 : Option (Grid 11) := box17503_12_gram263_run8Rows.map Grid.ofRows
private theorem box17503_12_gram263_run8_eq : (box17503_12_gram263_run0.bind (run row17503Orientation.signs 8 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5a28597a192a1a3814381a271a251a341a0418231403142a021a0a980512051a8)) = box17503_12_gram263_run8 := by decide +kernel

private def box17503_12_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram263_run8.bind (run row17503Orientation.signs 8 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5a28597a192a1a3814381a271a251a341))).map Grid.toRows)
private def box17503_12_gram263_run16 : Option (Grid 11) := box17503_12_gram263_run16Rows.map Grid.ofRows
private theorem box17503_12_gram263_run16_eq : (box17503_12_gram263_run8.bind (run row17503Orientation.signs 8 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5a28597a192a1a3814381a271a251a341)) = box17503_12_gram263_run16 := by decide +kernel

private def box17503_12_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram263_run16.bind (run row17503Orientation.signs 8 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5))).map Grid.toRows)
private def box17503_12_gram263_run24 : Option (Grid 11) := box17503_12_gram263_run24Rows.map Grid.ofRows
private theorem box17503_12_gram263_run24_eq : (box17503_12_gram263_run16.bind (run row17503Orientation.signs 8 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5)) = box17503_12_gram263_run24 := by decide +kernel

private def box17503_12_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram263_run24.bind (run row17503Orientation.signs 8 0x4085405354a250a2408242a1a271a251a04182314031))).map Grid.toRows)
private def box17503_12_gram263_run32 : Option (Grid 11) := box17503_12_gram263_run32Rows.map Grid.ofRows
private theorem box17503_12_gram263_run32_eq : (box17503_12_gram263_run24.bind (run row17503Orientation.signs 8 0x4085405354a250a2408242a1a271a251a04182314031)) = box17503_12_gram263_run32 := by decide +kernel

private def box17503_12_gram263_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram263_run32.bind (run row17503Orientation.signs 3 0x4085405354a2))).map Grid.toRows)
private def box17503_12_gram263_run40 : Option (Grid 11) := box17503_12_gram263_run40Rows.map Grid.ofRows
private theorem box17503_12_gram263_run40_eq : (box17503_12_gram263_run32.bind (run row17503Orientation.signs 3 0x4085405354a2)) = box17503_12_gram263_run40 := by decide +kernel

private theorem box17503_12_gram263_run : box17503_12_gram262_left.bind (run row17503Orientation.signs 43 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5a28597a192a1a3814381a271a251a341a0418231403142a021a0a980512051a850a8718384a140a14381a08190818031) = box17503_12_gram263_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5a28597a192a1a3814381a271a251a341a0418231403142a021a0a980512051a850a8718384a140a14381a08190818031 box17503_12_gram263_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5a28597a192a1a3814381a271a251a341a0418231403142a021a0a980512051a8 box17503_12_gram263_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5a28597a192a1a3814381a271a251a341 box17503_12_gram263_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5 box17503_12_gram263_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x4085405354a250a2408242a1a271a251a04182314031 box17503_12_gram263_run32_eq (box17503_12_gram263_run40_eq)))))

def box17503_12_gram263 : Tree 11 := .close 43 0x4085405354a250a2408242a1a271a251a04182314031428021805120321053a850a8729682a5a28597a192a1a3814381a271a251a341a0418231403142a021a0a980512051a850a8718384a140a14381a08190818031
private theorem box17503_12_gram263_checked : box17503_12_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram262_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram263_run (by decide +kernel)

private def box17503_12_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram262_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031))).map Grid.toRows)
private def box17503_12_gram264_run0 : Option (Grid 11) := box17503_12_gram264_run0Rows.map Grid.ofRows
private theorem box17503_12_gram264_run0_eq : (box17503_12_gram262_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031)) = box17503_12_gram264_run0 := by decide +kernel

private def box17503_12_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram264_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a94121a0))).map Grid.toRows)
private def box17503_12_gram264_run8 : Option (Grid 11) := box17503_12_gram264_run8Rows.map Grid.ofRows
private theorem box17503_12_gram264_run8_eq : (box17503_12_gram264_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a94121a0)) = box17503_12_gram264_run8 := by decide +kernel

private theorem box17503_12_gram264_run : box17503_12_gram262_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031) = box17503_12_gram264_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031 box17503_12_gram264_run0_eq (box17503_12_gram264_run8_eq)

def box17503_12_gram264 : Tree 11 := .close 15 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031
private theorem box17503_12_gram264_checked : box17503_12_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram262_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram264_run (by decide +kernel)

def box17503_12_gram262 : Tree 11 := .split 15 0x3210729692a121a090a1a041403197a14381a94191a8718387a184a1a081 1 8 (163608991697155) box17503_12_gram263 box17503_12_gram264
private theorem box17503_12_gram262_checked : box17503_12_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram261_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram262_run box17503_12_gram262_left_eq box17503_12_gram262_right_eq box17503_12_gram263_checked box17503_12_gram264_checked

private def box17503_12_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram261_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_12_gram265_run0 : Option (Grid 11) := box17503_12_gram265_run0Rows.map Grid.ofRows
private theorem box17503_12_gram265_run0_eq : (box17503_12_gram261_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram265_run0 := by decide +kernel

private theorem box17503_12_gram265_run : box17503_12_gram261_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_12_gram265_run0 :=
  box17503_12_gram265_run0_eq

private def box17503_12_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram265_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram265_left : Option (Grid 11) := box17503_12_gram265_leftRows.map Grid.ofRows
private theorem box17503_12_gram265_left_eq : splitChild? row17503Orientation.signs box17503_12_gram265_run0 0 0 1 8 (163608991697155) false = box17503_12_gram265_left := by decide +kernel

private def box17503_12_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram265_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram265_right : Option (Grid 11) := box17503_12_gram265_rightRows.map Grid.ofRows
private theorem box17503_12_gram265_right_eq : splitChild? row17503Orientation.signs box17503_12_gram265_run0 0 0 1 8 (163608991697155) true = box17503_12_gram265_right := by decide +kernel

private def box17503_12_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram265_left.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a051a8a28597a182a0a980512050a890a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram266_run0 : Option (Grid 11) := box17503_12_gram266_run0Rows.map Grid.ofRows
private theorem box17503_12_gram266_run0_eq : (box17503_12_gram265_left.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a051a8a28597a182a0a980512050a890a1a981a0818031)) = box17503_12_gram266_run0 := by decide +kernel

private def box17503_12_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram266_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a051a8a28597a1))).map Grid.toRows)
private def box17503_12_gram266_run8 : Option (Grid 11) := box17503_12_gram266_run8Rows.map Grid.ofRows
private theorem box17503_12_gram266_run8_eq : (box17503_12_gram266_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a051a8a28597a1)) = box17503_12_gram266_run8 := by decide +kernel

private theorem box17503_12_gram266_run : box17503_12_gram265_left.bind (run row17503Orientation.signs 16 0x927692a172a1a25121a051a8a28597a182a0a980512050a890a1a981a0818031) = box17503_12_gram266_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927692a172a1a25121a051a8a28597a182a0a980512050a890a1a981a0818031 box17503_12_gram266_run0_eq (box17503_12_gram266_run8_eq)

def box17503_12_gram266 : Tree 11 := .close 16 0x927692a172a1a25121a051a8a28597a182a0a980512050a890a1a981a0818031
private theorem box17503_12_gram266_checked : box17503_12_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram265_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram266_run (by decide +kernel)

private def box17503_12_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram265_right.bind (run row17503Orientation.signs 8 0x8132328182312130321032a821a7729682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a172a19081a941a341a041403121a091a851a890a1a981a3814381a08184318031))).map Grid.toRows)
private def box17503_12_gram267_run0 : Option (Grid 11) := box17503_12_gram267_run0Rows.map Grid.ofRows
private theorem box17503_12_gram267_run0_eq : (box17503_12_gram265_right.bind (run row17503Orientation.signs 8 0x8132328182312130321032a821a7729682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a172a19081a941a341a041403121a091a851a890a1a981a3814381a08184318031)) = box17503_12_gram267_run0 := by decide +kernel

private def box17503_12_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram267_run0.bind (run row17503Orientation.signs 8 0x8132328182312130321032a821a7729682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a172a19081a941a341a041403121a091a8))).map Grid.toRows)
private def box17503_12_gram267_run8 : Option (Grid 11) := box17503_12_gram267_run8Rows.map Grid.ofRows
private theorem box17503_12_gram267_run8_eq : (box17503_12_gram267_run0.bind (run row17503Orientation.signs 8 0x8132328182312130321032a821a7729682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a172a19081a941a341a041403121a091a8)) = box17503_12_gram267_run8 := by decide +kernel

private def box17503_12_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram267_run8.bind (run row17503Orientation.signs 8 0x8132328182312130321032a821a7729682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a1))).map Grid.toRows)
private def box17503_12_gram267_run16 : Option (Grid 11) := box17503_12_gram267_run16Rows.map Grid.ofRows
private theorem box17503_12_gram267_run16_eq : (box17503_12_gram267_run8.bind (run row17503Orientation.signs 8 0x8132328182312130321032a821a7729682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a1)) = box17503_12_gram267_run16 := by decide +kernel

private def box17503_12_gram267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram267_run16.bind (run row17503Orientation.signs 8 0x8132328182312130321032a821a7729682a5a28592a172a1a271a2518231))).map Grid.toRows)
private def box17503_12_gram267_run24 : Option (Grid 11) := box17503_12_gram267_run24Rows.map Grid.ofRows
private theorem box17503_12_gram267_run24_eq : (box17503_12_gram267_run16.bind (run row17503Orientation.signs 8 0x8132328182312130321032a821a7729682a5a28592a172a1a271a2518231)) = box17503_12_gram267_run24 := by decide +kernel

private def box17503_12_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram267_run24.bind (run row17503Orientation.signs 7 0x8132328182312130321032a821a7))).map Grid.toRows)
private def box17503_12_gram267_run32 : Option (Grid 11) := box17503_12_gram267_run32Rows.map Grid.ofRows
private theorem box17503_12_gram267_run32_eq : (box17503_12_gram267_run24.bind (run row17503Orientation.signs 7 0x8132328182312130321032a821a7)) = box17503_12_gram267_run32 := by decide +kernel

private theorem box17503_12_gram267_run : box17503_12_gram265_right.bind (run row17503Orientation.signs 39 0x8132328182312130321032a821a7729682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a172a19081a941a341a041403121a091a851a890a1a981a3814381a08184318031) = box17503_12_gram267_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8132328182312130321032a821a7729682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a172a19081a941a341a041403121a091a851a890a1a981a3814381a08184318031 box17503_12_gram267_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8132328182312130321032a821a7729682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a172a19081a941a341a041403121a091a8 box17503_12_gram267_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8132328182312130321032a821a7729682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a1 box17503_12_gram267_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8132328182312130321032a821a7729682a5a28592a172a1a271a2518231 box17503_12_gram267_run24_eq (box17503_12_gram267_run32_eq))))

def box17503_12_gram267 : Tree 11 := .close 39 0x8132328182312130321032a821a7729682a5a28592a172a1a271a251823121a0a9805120321050a8729697a192a172a19081a941a341a041403121a091a851a890a1a981a3814381a08184318031
private theorem box17503_12_gram267_checked : box17503_12_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram265_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram267_run (by decide +kernel)

def box17503_12_gram265 : Tree 11 := .split 1 0xa285 1 8 (163608991697155) box17503_12_gram266 box17503_12_gram267
private theorem box17503_12_gram265_checked : box17503_12_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram261_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram265_run box17503_12_gram265_left_eq box17503_12_gram265_right_eq box17503_12_gram266_checked box17503_12_gram267_checked

def box17503_12_gram261 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-162524551325044) box17503_12_gram262 box17503_12_gram265
private theorem box17503_12_gram261_checked : box17503_12_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram253_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram261_run box17503_12_gram261_left_eq box17503_12_gram261_right_eq box17503_12_gram262_checked box17503_12_gram265_checked

def box17503_12_gram253 : Tree 11 := .split 4 0x90839381a0818031 1 10 (63107408756382) box17503_12_gram254 box17503_12_gram261
private theorem box17503_12_gram253_checked : box17503_12_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram252_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram253_run box17503_12_gram253_left_eq box17503_12_gram253_right_eq box17503_12_gram254_checked box17503_12_gram261_checked

private def box17503_12_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram252_right.bind (run row17503Orientation.signs 8 0x3210a041403121a04381a041403191a884a14381a08184318031))).map Grid.toRows)
private def box17503_12_gram268_run0 : Option (Grid 11) := box17503_12_gram268_run0Rows.map Grid.ofRows
private theorem box17503_12_gram268_run0_eq : (box17503_12_gram252_right.bind (run row17503Orientation.signs 8 0x3210a041403121a04381a041403191a884a14381a08184318031)) = box17503_12_gram268_run0 := by decide +kernel

private def box17503_12_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram268_run0.bind (run row17503Orientation.signs 5 0x3210a041403121a04381))).map Grid.toRows)
private def box17503_12_gram268_run8 : Option (Grid 11) := box17503_12_gram268_run8Rows.map Grid.ofRows
private theorem box17503_12_gram268_run8_eq : (box17503_12_gram268_run0.bind (run row17503Orientation.signs 5 0x3210a041403121a04381)) = box17503_12_gram268_run8 := by decide +kernel

private theorem box17503_12_gram268_run : box17503_12_gram252_right.bind (run row17503Orientation.signs 13 0x3210a041403121a04381a041403191a884a14381a08184318031) = box17503_12_gram268_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x3210a041403121a04381a041403191a884a14381a08184318031 box17503_12_gram268_run0_eq (box17503_12_gram268_run8_eq)

private def box17503_12_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram268_run8 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram268_left : Option (Grid 11) := box17503_12_gram268_leftRows.map Grid.ofRows
private theorem box17503_12_gram268_left_eq : splitChild? row17503Orientation.signs box17503_12_gram268_run8 0 0 1 10 (63107408756382) false = box17503_12_gram268_left := by decide +kernel

private def box17503_12_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram268_run8 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram268_right : Option (Grid 11) := box17503_12_gram268_rightRows.map Grid.ofRows
private theorem box17503_12_gram268_right_eq : splitChild? row17503Orientation.signs box17503_12_gram268_run8 0 0 1 10 (63107408756382) true = box17503_12_gram268_right := by decide +kernel

private def box17503_12_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram268_left.bind (run row17503Orientation.signs 8 0x832132802130321032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0))).map Grid.toRows)
private def box17503_12_gram269_run0 : Option (Grid 11) := box17503_12_gram269_run0Rows.map Grid.ofRows
private theorem box17503_12_gram269_run0_eq : (box17503_12_gram268_left.bind (run row17503Orientation.signs 8 0x832132802130321032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0)) = box17503_12_gram269_run0 := by decide +kernel

private def box17503_12_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram269_run0.bind (run row17503Orientation.signs 8 0x832132802130321032a882a5a285a271823121a0))).map Grid.toRows)
private def box17503_12_gram269_run8 : Option (Grid 11) := box17503_12_gram269_run8Rows.map Grid.ofRows
private theorem box17503_12_gram269_run8_eq : (box17503_12_gram269_run0.bind (run row17503Orientation.signs 8 0x832132802130321032a882a5a285a271823121a0)) = box17503_12_gram269_run8 := by decide +kernel

private def box17503_12_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram269_run8.bind (run row17503Orientation.signs 2 0x83213280))).map Grid.toRows)
private def box17503_12_gram269_run16 : Option (Grid 11) := box17503_12_gram269_run16Rows.map Grid.ofRows
private theorem box17503_12_gram269_run16_eq : (box17503_12_gram269_run8.bind (run row17503Orientation.signs 2 0x83213280)) = box17503_12_gram269_run16 := by decide +kernel

private theorem box17503_12_gram269_run : box17503_12_gram268_left.bind (run row17503Orientation.signs 18 0x832132802130321032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0) = box17503_12_gram269_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x832132802130321032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0 box17503_12_gram269_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x832132802130321032a882a5a285a271823121a0 box17503_12_gram269_run8_eq (box17503_12_gram269_run16_eq))

def box17503_12_gram269 : Tree 11 := .close 18 0x832132802130321032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0
private theorem box17503_12_gram269_checked : box17503_12_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram268_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram269_run (by decide +kernel)

private def box17503_12_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram268_right.bind (run row17503Orientation.signs 8 0xa285824342a1a27121a032107296a28597a192a1a941823142a021a091a8a081))).map Grid.toRows)
private def box17503_12_gram270_run0 : Option (Grid 11) := box17503_12_gram270_run0Rows.map Grid.ofRows
private theorem box17503_12_gram270_run0_eq : (box17503_12_gram268_right.bind (run row17503Orientation.signs 8 0xa285824342a1a27121a032107296a28597a192a1a941823142a021a091a8a081)) = box17503_12_gram270_run0 := by decide +kernel

private def box17503_12_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram270_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a27121a032107296a285))).map Grid.toRows)
private def box17503_12_gram270_run8 : Option (Grid 11) := box17503_12_gram270_run8Rows.map Grid.ofRows
private theorem box17503_12_gram270_run8_eq : (box17503_12_gram270_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a27121a032107296a285)) = box17503_12_gram270_run8 := by decide +kernel

private theorem box17503_12_gram270_run : box17503_12_gram268_right.bind (run row17503Orientation.signs 16 0xa285824342a1a27121a032107296a28597a192a1a941823142a021a091a8a081) = box17503_12_gram270_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa285824342a1a27121a032107296a28597a192a1a941823142a021a091a8a081 box17503_12_gram270_run0_eq (box17503_12_gram270_run8_eq)

def box17503_12_gram270 : Tree 11 := .close 16 0xa285824342a1a27121a032107296a28597a192a1a941823142a021a091a8a081
private theorem box17503_12_gram270_checked : box17503_12_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram268_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram270_run (by decide +kernel)

def box17503_12_gram268 : Tree 11 := .split 13 0x3210a041403121a04381a041403191a884a14381a08184318031 1 10 (63107408756382) box17503_12_gram269 box17503_12_gram270
private theorem box17503_12_gram268_checked : box17503_12_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram252_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram268_run box17503_12_gram268_left_eq box17503_12_gram268_right_eq box17503_12_gram269_checked box17503_12_gram270_checked

def box17503_12_gram252 : Tree 11 := .split 3 0x75a891a8a285 1 8 (175674654394200) box17503_12_gram253 box17503_12_gram268
private theorem box17503_12_gram252_checked : box17503_12_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram248_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram252_run box17503_12_gram252_left_eq box17503_12_gram252_right_eq box17503_12_gram253_checked box17503_12_gram268_checked

def box17503_12_gram248 : Tree 11 := .split 0 0x0 8 10 (-174951694146126) box17503_12_gram249 box17503_12_gram252
private theorem box17503_12_gram248_checked : box17503_12_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram247_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram248_run box17503_12_gram248_left_eq box17503_12_gram248_right_eq box17503_12_gram249_checked box17503_12_gram252_checked

private def box17503_12_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram247_right.bind (run row17503Orientation.signs 3 0x91a887a184a1))).map Grid.toRows)
private def box17503_12_gram271_run0 : Option (Grid 11) := box17503_12_gram271_run0Rows.map Grid.ofRows
private theorem box17503_12_gram271_run0_eq : (box17503_12_gram247_right.bind (run row17503Orientation.signs 3 0x91a887a184a1)) = box17503_12_gram271_run0 := by decide +kernel

private theorem box17503_12_gram271_run : box17503_12_gram247_right.bind (run row17503Orientation.signs 3 0x91a887a184a1) = box17503_12_gram271_run0 :=
  box17503_12_gram271_run0_eq

private def box17503_12_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram271_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram271_left : Option (Grid 11) := box17503_12_gram271_leftRows.map Grid.ofRows
private theorem box17503_12_gram271_left_eq : splitChild? row17503Orientation.signs box17503_12_gram271_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram271_left := by decide +kernel

private def box17503_12_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram271_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram271_right : Option (Grid 11) := box17503_12_gram271_rightRows.map Grid.ofRows
private theorem box17503_12_gram271_right_eq : splitChild? row17503Orientation.signs box17503_12_gram271_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram271_right := by decide +kernel

private def box17503_12_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram271_left.bind (run row17503Orientation.signs 8 0xa285824342a1a271726121a0321061a9a296429692a1a67142a021a06194a08471838491a0818031403164a981a961a943919381a941934191a887a1))).map Grid.toRows)
private def box17503_12_gram272_run0 : Option (Grid 11) := box17503_12_gram272_run0Rows.map Grid.ofRows
private theorem box17503_12_gram272_run0_eq : (box17503_12_gram271_left.bind (run row17503Orientation.signs 8 0xa285824342a1a271726121a0321061a9a296429692a1a67142a021a06194a08471838491a0818031403164a981a961a943919381a941934191a887a1)) = box17503_12_gram272_run0 := by decide +kernel

private def box17503_12_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram272_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a271726121a0321061a9a296429692a1a67142a021a06194a08471838491a0818031403164a9))).map Grid.toRows)
private def box17503_12_gram272_run8 : Option (Grid 11) := box17503_12_gram272_run8Rows.map Grid.ofRows
private theorem box17503_12_gram272_run8_eq : (box17503_12_gram272_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a271726121a0321061a9a296429692a1a67142a021a06194a08471838491a0818031403164a9)) = box17503_12_gram272_run8 := by decide +kernel

private def box17503_12_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram272_run8.bind (run row17503Orientation.signs 8 0xa285824342a1a271726121a0321061a9a296429692a1a67142a021a0))).map Grid.toRows)
private def box17503_12_gram272_run16 : Option (Grid 11) := box17503_12_gram272_run16Rows.map Grid.ofRows
private theorem box17503_12_gram272_run16_eq : (box17503_12_gram272_run8.bind (run row17503Orientation.signs 8 0xa285824342a1a271726121a0321061a9a296429692a1a67142a021a0)) = box17503_12_gram272_run16 := by decide +kernel

private def box17503_12_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram272_run16.bind (run row17503Orientation.signs 6 0xa285824342a1a271726121a0))).map Grid.toRows)
private def box17503_12_gram272_run24 : Option (Grid 11) := box17503_12_gram272_run24Rows.map Grid.ofRows
private theorem box17503_12_gram272_run24_eq : (box17503_12_gram272_run16.bind (run row17503Orientation.signs 6 0xa285824342a1a271726121a0)) = box17503_12_gram272_run24 := by decide +kernel

private theorem box17503_12_gram272_run : box17503_12_gram271_left.bind (run row17503Orientation.signs 30 0xa285824342a1a271726121a0321061a9a296429692a1a67142a021a06194a08471838491a0818031403164a981a961a943919381a941934191a887a1) = box17503_12_gram272_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa285824342a1a271726121a0321061a9a296429692a1a67142a021a06194a08471838491a0818031403164a981a961a943919381a941934191a887a1 box17503_12_gram272_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa285824342a1a271726121a0321061a9a296429692a1a67142a021a06194a08471838491a0818031403164a9 box17503_12_gram272_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa285824342a1a271726121a0321061a9a296429692a1a67142a021a0 box17503_12_gram272_run16_eq (box17503_12_gram272_run24_eq)))

def box17503_12_gram272 : Tree 11 := .close 30 0xa285824342a1a271726121a0321061a9a296429692a1a67142a021a06194a08471838491a0818031403164a981a961a943919381a941934191a887a1
private theorem box17503_12_gram272_checked : box17503_12_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram271_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram272_run (by decide +kernel)

private theorem box17503_12_gram273_run : box17503_12_gram271_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram271_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram271_right

private def box17503_12_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram271_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram273_left : Option (Grid 11) := box17503_12_gram273_leftRows.map Grid.ofRows
private theorem box17503_12_gram273_left_eq : splitChild? row17503Orientation.signs box17503_12_gram271_right 0 0 1 8 (175674654394200) false = box17503_12_gram273_left := by decide +kernel

private def box17503_12_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram271_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram273_right : Option (Grid 11) := box17503_12_gram273_rightRows.map Grid.ofRows
private theorem box17503_12_gram273_right_eq : splitChild? row17503Orientation.signs box17503_12_gram271_right 0 0 1 8 (175674654394200) true = box17503_12_gram273_right := by decide +kernel

private def box17503_12_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram273_left.bind (run row17503Orientation.signs 5 0x438190839381a0818031))).map Grid.toRows)
private def box17503_12_gram274_run0 : Option (Grid 11) := box17503_12_gram274_run0Rows.map Grid.ofRows
private theorem box17503_12_gram274_run0_eq : (box17503_12_gram273_left.bind (run row17503Orientation.signs 5 0x438190839381a0818031)) = box17503_12_gram274_run0 := by decide +kernel

private theorem box17503_12_gram274_run : box17503_12_gram273_left.bind (run row17503Orientation.signs 5 0x438190839381a0818031) = box17503_12_gram274_run0 :=
  box17503_12_gram274_run0_eq

private def box17503_12_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram274_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram274_left : Option (Grid 11) := box17503_12_gram274_leftRows.map Grid.ofRows
private theorem box17503_12_gram274_left_eq : splitChild? row17503Orientation.signs box17503_12_gram274_run0 0 0 1 10 (87961694398547) false = box17503_12_gram274_left := by decide +kernel

private def box17503_12_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram274_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram274_right : Option (Grid 11) := box17503_12_gram274_rightRows.map Grid.ofRows
private theorem box17503_12_gram274_right_eq : splitChild? row17503Orientation.signs box17503_12_gram274_run0 0 0 1 10 (87961694398547) true = box17503_12_gram274_right := by decide +kernel

private def box17503_12_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram274_left.bind (run row17503Orientation.signs 6 0x90a1a0414031438184a1a941))).map Grid.toRows)
private def box17503_12_gram275_run0 : Option (Grid 11) := box17503_12_gram275_run0Rows.map Grid.ofRows
private theorem box17503_12_gram275_run0_eq : (box17503_12_gram274_left.bind (run row17503Orientation.signs 6 0x90a1a0414031438184a1a941)) = box17503_12_gram275_run0 := by decide +kernel

private theorem box17503_12_gram275_run : box17503_12_gram274_left.bind (run row17503Orientation.signs 6 0x90a1a0414031438184a1a941) = box17503_12_gram275_run0 :=
  box17503_12_gram275_run0_eq

private def box17503_12_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram275_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram275_left : Option (Grid 11) := box17503_12_gram275_leftRows.map Grid.ofRows
private theorem box17503_12_gram275_left_eq : splitChild? row17503Orientation.signs box17503_12_gram275_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram275_left := by decide +kernel

private def box17503_12_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram275_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram275_right : Option (Grid 11) := box17503_12_gram275_rightRows.map Grid.ofRows
private theorem box17503_12_gram275_right_eq : splitChild? row17503Orientation.signs box17503_12_gram275_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram275_right := by decide +kernel

private def box17503_12_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram275_left.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a385a271321053a87296a38597a192a1a371a94121a053a891a8718387a1a081))).map Grid.toRows)
private def box17503_12_gram276_run0 : Option (Grid 11) := box17503_12_gram276_run0Rows.map Grid.ofRows
private theorem box17503_12_gram276_run0_eq : (box17503_12_gram275_left.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a385a271321053a87296a38597a192a1a371a94121a053a891a8718387a1a081)) = box17503_12_gram276_run0 := by decide +kernel

private def box17503_12_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram276_run0.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a385a271321053a87296a38597a192a1))).map Grid.toRows)
private def box17503_12_gram276_run8 : Option (Grid 11) := box17503_12_gram276_run8Rows.map Grid.ofRows
private theorem box17503_12_gram276_run8_eq : (box17503_12_gram276_run0.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a385a271321053a87296a38597a192a1)) = box17503_12_gram276_run8 := by decide +kernel

private def box17503_12_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram276_run8.bind (run row17503Orientation.signs 6 0x813232818231213032a882a5))).map Grid.toRows)
private def box17503_12_gram276_run16 : Option (Grid 11) := box17503_12_gram276_run16Rows.map Grid.ofRows
private theorem box17503_12_gram276_run16_eq : (box17503_12_gram276_run8.bind (run row17503Orientation.signs 6 0x813232818231213032a882a5)) = box17503_12_gram276_run16 := by decide +kernel

private theorem box17503_12_gram276_run : box17503_12_gram275_left.bind (run row17503Orientation.signs 22 0x813232818231213032a882a5a385a271321053a87296a38597a192a1a371a94121a053a891a8718387a1a081) = box17503_12_gram276_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x813232818231213032a882a5a385a271321053a87296a38597a192a1a371a94121a053a891a8718387a1a081 box17503_12_gram276_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x813232818231213032a882a5a385a271321053a87296a38597a192a1 box17503_12_gram276_run8_eq (box17503_12_gram276_run16_eq))

def box17503_12_gram276 : Tree 11 := .close 22 0x813232818231213032a882a5a385a271321053a87296a38597a192a1a371a94121a053a891a8718387a1a081
private theorem box17503_12_gram276_checked : box17503_12_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram275_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram276_run (by decide +kernel)

private theorem box17503_12_gram277_run : box17503_12_gram275_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram275_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram275_right

private def box17503_12_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram275_right 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram277_left : Option (Grid 11) := box17503_12_gram277_leftRows.map Grid.ofRows
private theorem box17503_12_gram277_left_eq : splitChild? row17503Orientation.signs box17503_12_gram275_right 0 0 1 8 (163608991697155) false = box17503_12_gram277_left := by decide +kernel

private def box17503_12_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram275_right 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram277_right : Option (Grid 11) := box17503_12_gram277_rightRows.map Grid.ofRows
private theorem box17503_12_gram277_right_eq : splitChild? row17503Orientation.signs box17503_12_gram275_right 0 0 1 8 (163608991697155) true = box17503_12_gram277_right := by decide +kernel

private def box17503_12_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram277_left.bind (run row17503Orientation.signs 8 0xa0414031512050a897a14381a341a0414031718384a14381a08190818031))).map Grid.toRows)
private def box17503_12_gram278_run0 : Option (Grid 11) := box17503_12_gram278_run0Rows.map Grid.ofRows
private theorem box17503_12_gram278_run0_eq : (box17503_12_gram277_left.bind (run row17503Orientation.signs 8 0xa0414031512050a897a14381a341a0414031718384a14381a08190818031)) = box17503_12_gram278_run0 := by decide +kernel

private def box17503_12_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram278_run0.bind (run row17503Orientation.signs 7 0xa0414031512050a897a14381a341))).map Grid.toRows)
private def box17503_12_gram278_run8 : Option (Grid 11) := box17503_12_gram278_run8Rows.map Grid.ofRows
private theorem box17503_12_gram278_run8_eq : (box17503_12_gram278_run0.bind (run row17503Orientation.signs 7 0xa0414031512050a897a14381a341)) = box17503_12_gram278_run8 := by decide +kernel

private theorem box17503_12_gram278_run : box17503_12_gram277_left.bind (run row17503Orientation.signs 15 0xa0414031512050a897a14381a341a0414031718384a14381a08190818031) = box17503_12_gram278_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa0414031512050a897a14381a341a0414031718384a14381a08190818031 box17503_12_gram278_run0_eq (box17503_12_gram278_run8_eq)

private def box17503_12_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram278_run8 0 0 8 10 (-156310979914503) false).map Grid.toRows)
private def box17503_12_gram278_left : Option (Grid 11) := box17503_12_gram278_leftRows.map Grid.ofRows
private theorem box17503_12_gram278_left_eq : splitChild? row17503Orientation.signs box17503_12_gram278_run8 0 0 8 10 (-156310979914503) false = box17503_12_gram278_left := by decide +kernel

private def box17503_12_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram278_run8 0 0 8 10 (-156310979914503) true).map Grid.toRows)
private def box17503_12_gram278_right : Option (Grid 11) := box17503_12_gram278_rightRows.map Grid.ofRows
private theorem box17503_12_gram278_right_eq : splitChild? row17503Orientation.signs box17503_12_gram278_run8 0 0 8 10 (-156310979914503) true = box17503_12_gram278_right := by decide +kernel

private def box17503_12_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram278_left.bind (run row17503Orientation.signs 8 0x715275a1218051a8729682a597a192a1a25121a0a980512091a851a850a8718387a1a081))).map Grid.toRows)
private def box17503_12_gram279_run0 : Option (Grid 11) := box17503_12_gram279_run0Rows.map Grid.ofRows
private theorem box17503_12_gram279_run0_eq : (box17503_12_gram278_left.bind (run row17503Orientation.signs 8 0x715275a1218051a8729682a597a192a1a25121a0a980512091a851a850a8718387a1a081)) = box17503_12_gram279_run0 := by decide +kernel

private def box17503_12_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram279_run0.bind (run row17503Orientation.signs 8 0x715275a1218051a8729682a597a192a1a25121a0))).map Grid.toRows)
private def box17503_12_gram279_run8 : Option (Grid 11) := box17503_12_gram279_run8Rows.map Grid.ofRows
private theorem box17503_12_gram279_run8_eq : (box17503_12_gram279_run0.bind (run row17503Orientation.signs 8 0x715275a1218051a8729682a597a192a1a25121a0)) = box17503_12_gram279_run8 := by decide +kernel

private def box17503_12_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram279_run8.bind (run row17503Orientation.signs 2 0x715275a1))).map Grid.toRows)
private def box17503_12_gram279_run16 : Option (Grid 11) := box17503_12_gram279_run16Rows.map Grid.ofRows
private theorem box17503_12_gram279_run16_eq : (box17503_12_gram279_run8.bind (run row17503Orientation.signs 2 0x715275a1)) = box17503_12_gram279_run16 := by decide +kernel

private theorem box17503_12_gram279_run : box17503_12_gram278_left.bind (run row17503Orientation.signs 18 0x715275a1218051a8729682a597a192a1a25121a0a980512091a851a850a8718387a1a081) = box17503_12_gram279_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x715275a1218051a8729682a597a192a1a25121a0a980512091a851a850a8718387a1a081 box17503_12_gram279_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x715275a1218051a8729682a597a192a1a25121a0 box17503_12_gram279_run8_eq (box17503_12_gram279_run16_eq))

def box17503_12_gram279 : Tree 11 := .close 18 0x715275a1218051a8729682a597a192a1a25121a0a980512091a851a850a8718387a1a081
private theorem box17503_12_gram279_checked : box17503_12_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram278_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram279_run (by decide +kernel)

private def box17503_12_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram278_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a25121a051a8a381a081))).map Grid.toRows)
private def box17503_12_gram280_run0 : Option (Grid 11) := box17503_12_gram280_run0Rows.map Grid.ofRows
private theorem box17503_12_gram280_run0_eq : (box17503_12_gram278_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a25121a051a8a381a081)) = box17503_12_gram280_run0 := by decide +kernel

private def box17503_12_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram280_run0.bind (run row17503Orientation.signs 3 0x321021a932a8))).map Grid.toRows)
private def box17503_12_gram280_run8 : Option (Grid 11) := box17503_12_gram280_run8Rows.map Grid.ofRows
private theorem box17503_12_gram280_run8_eq : (box17503_12_gram280_run0.bind (run row17503Orientation.signs 3 0x321021a932a8)) = box17503_12_gram280_run8 := by decide +kernel

private theorem box17503_12_gram280_run : box17503_12_gram278_right.bind (run row17503Orientation.signs 11 0x321021a932a8927682a572a1a25121a051a8a381a081) = box17503_12_gram280_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x321021a932a8927682a572a1a25121a051a8a381a081 box17503_12_gram280_run0_eq (box17503_12_gram280_run8_eq)

def box17503_12_gram280 : Tree 11 := .close 11 0x321021a932a8927682a572a1a25121a051a8a381a081
private theorem box17503_12_gram280_checked : box17503_12_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram278_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram280_run (by decide +kernel)

def box17503_12_gram278 : Tree 11 := .split 15 0xa0414031512050a897a14381a341a0414031718384a14381a08190818031 8 10 (-156310979914503) box17503_12_gram279 box17503_12_gram280
private theorem box17503_12_gram278_checked : box17503_12_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram277_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram278_run box17503_12_gram278_left_eq box17503_12_gram278_right_eq box17503_12_gram279_checked box17503_12_gram280_checked

private def box17503_12_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram277_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a14381a08184318031))).map Grid.toRows)
private def box17503_12_gram281_run0 : Option (Grid 11) := box17503_12_gram281_run0Rows.map Grid.ofRows
private theorem box17503_12_gram281_run0_eq : (box17503_12_gram277_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a14381a08184318031)) = box17503_12_gram281_run0 := by decide +kernel

private def box17503_12_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram281_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a8))).map Grid.toRows)
private def box17503_12_gram281_run8 : Option (Grid 11) := box17503_12_gram281_run8Rows.map Grid.ofRows
private theorem box17503_12_gram281_run8_eq : (box17503_12_gram281_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a8)) = box17503_12_gram281_run8 := by decide +kernel

private def box17503_12_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram281_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381))).map Grid.toRows)
private def box17503_12_gram281_run16 : Option (Grid 11) := box17503_12_gram281_run16Rows.map Grid.ofRows
private theorem box17503_12_gram281_run16_eq : (box17503_12_gram281_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381)) = box17503_12_gram281_run16 := by decide +kernel

private def box17503_12_gram281_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram281_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a03210))).map Grid.toRows)
private def box17503_12_gram281_run24 : Option (Grid 11) := box17503_12_gram281_run24Rows.map Grid.ofRows
private theorem box17503_12_gram281_run24_eq : (box17503_12_gram281_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a03210)) = box17503_12_gram281_run24 := by decide +kernel

private def box17503_12_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram281_run24.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_12_gram281_run32 : Option (Grid 11) := box17503_12_gram281_run32Rows.map Grid.ofRows
private theorem box17503_12_gram281_run32_eq : (box17503_12_gram281_run24.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_12_gram281_run32 := by decide +kernel

private theorem box17503_12_gram281_run : box17503_12_gram277_right.bind (run row17503Orientation.signs 35 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a14381a08184318031) = box17503_12_gram281_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a14381a08184318031 box17503_12_gram281_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a8 box17503_12_gram281_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381 box17503_12_gram281_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a285824392a142a1a271a25142a021a03210 box17503_12_gram281_run24_eq (box17503_12_gram281_run32_eq))))

def box17503_12_gram281 : Tree 11 := .close 35 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a14381a08184318031
private theorem box17503_12_gram281_checked : box17503_12_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram277_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram281_run (by decide +kernel)

def box17503_12_gram277 : Tree 11 := .split 0 0x0 1 8 (163608991697155) box17503_12_gram278 box17503_12_gram281
private theorem box17503_12_gram277_checked : box17503_12_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram275_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram277_run box17503_12_gram277_left_eq box17503_12_gram277_right_eq box17503_12_gram278_checked box17503_12_gram281_checked

def box17503_12_gram275 : Tree 11 := .split 6 0x90a1a0414031438184a1a941 8 10 (-162524551325044) box17503_12_gram276 box17503_12_gram277
private theorem box17503_12_gram275_checked : box17503_12_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram274_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram275_run box17503_12_gram275_left_eq box17503_12_gram275_right_eq box17503_12_gram276_checked box17503_12_gram277_checked

private def box17503_12_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram274_right.bind (run row17503Orientation.signs 8 0xa04140314381a371a94191a891a451a47483718387a184a1))).map Grid.toRows)
private def box17503_12_gram282_run0 : Option (Grid 11) := box17503_12_gram282_run0Rows.map Grid.ofRows
private theorem box17503_12_gram282_run0_eq : (box17503_12_gram274_right.bind (run row17503Orientation.signs 8 0xa04140314381a371a94191a891a451a47483718387a184a1)) = box17503_12_gram282_run0 := by decide +kernel

private def box17503_12_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram282_run0.bind (run row17503Orientation.signs 4 0xa04140314381a371))).map Grid.toRows)
private def box17503_12_gram282_run8 : Option (Grid 11) := box17503_12_gram282_run8Rows.map Grid.ofRows
private theorem box17503_12_gram282_run8_eq : (box17503_12_gram282_run0.bind (run row17503Orientation.signs 4 0xa04140314381a371)) = box17503_12_gram282_run8 := by decide +kernel

private theorem box17503_12_gram282_run : box17503_12_gram274_right.bind (run row17503Orientation.signs 12 0xa04140314381a371a94191a891a451a47483718387a184a1) = box17503_12_gram282_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa04140314381a371a94191a891a451a47483718387a184a1 box17503_12_gram282_run0_eq (box17503_12_gram282_run8_eq)

private def box17503_12_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram282_run8 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram282_left : Option (Grid 11) := box17503_12_gram282_leftRows.map Grid.ofRows
private theorem box17503_12_gram282_left_eq : splitChild? row17503Orientation.signs box17503_12_gram282_run8 0 0 8 10 (-162524551325044) false = box17503_12_gram282_left := by decide +kernel

private def box17503_12_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram282_run8 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram282_right : Option (Grid 11) := box17503_12_gram282_rightRows.map Grid.ofRows
private theorem box17503_12_gram282_right_eq : splitChild? row17503Orientation.signs box17503_12_gram282_run8 0 0 8 10 (-162524551325044) true = box17503_12_gram282_right := by decide +kernel

private def box17503_12_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram282_left.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a6977296619495a397a174a192a193814381a94121a064a995a875a853a891a851a8718387a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram283_run0 : Option (Grid 11) := box17503_12_gram283_run0Rows.map Grid.ofRows
private theorem box17503_12_gram283_run0_eq : (box17503_12_gram282_left.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a6977296619495a397a174a192a193814381a94121a064a995a875a853a891a851a8718387a184a1a381a081)) = box17503_12_gram283_run0 := by decide +kernel

private def box17503_12_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram283_run0.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a6977296619495a397a174a192a193814381a94121a064a995a875a8))).map Grid.toRows)
private def box17503_12_gram283_run8 : Option (Grid 11) := box17503_12_gram283_run8Rows.map Grid.ofRows
private theorem box17503_12_gram283_run8_eq : (box17503_12_gram283_run0.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a6977296619495a397a174a192a193814381a94121a064a995a875a8)) = box17503_12_gram283_run8 := by decide +kernel

private def box17503_12_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram283_run8.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a6977296619495a397a174a1))).map Grid.toRows)
private def box17503_12_gram283_run16 : Option (Grid 11) := box17503_12_gram283_run16Rows.map Grid.ofRows
private theorem box17503_12_gram283_run16_eq : (box17503_12_gram283_run8.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a6977296619495a397a174a1)) = box17503_12_gram283_run16 := by decide +kernel

private def box17503_12_gram283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram283_run16.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a9))).map Grid.toRows)
private def box17503_12_gram283_run24 : Option (Grid 11) := box17503_12_gram283_run24Rows.map Grid.ofRows
private theorem box17503_12_gram283_run24_eq : (box17503_12_gram283_run16.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a9)) = box17503_12_gram283_run24 := by decide +kernel

private def box17503_12_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram283_run24.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a9))).map Grid.toRows)
private def box17503_12_gram283_run32 : Option (Grid 11) := box17503_12_gram283_run32Rows.map Grid.ofRows
private theorem box17503_12_gram283_run32_eq : (box17503_12_gram283_run24.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a9)) = box17503_12_gram283_run32 := by decide +kernel

private def box17503_12_gram283_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram283_run32.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276))).map Grid.toRows)
private def box17503_12_gram283_run40 : Option (Grid 11) := box17503_12_gram283_run40Rows.map Grid.ofRows
private theorem box17503_12_gram283_run40_eq : (box17503_12_gram283_run32.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271726142a021a0321061a9a2964276)) = box17503_12_gram283_run40 := by decide +kernel

private def box17503_12_gram283_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram283_run40.bind (run row17503Orientation.signs 4 0x82a5a285824342a1))).map Grid.toRows)
private def box17503_12_gram283_run48 : Option (Grid 11) := box17503_12_gram283_run48Rows.map Grid.ofRows
private theorem box17503_12_gram283_run48_eq : (box17503_12_gram283_run40.bind (run row17503Orientation.signs 4 0x82a5a285824342a1)) = box17503_12_gram283_run48 := by decide +kernel

private theorem box17503_12_gram283_run : box17503_12_gram282_left.bind (run row17503Orientation.signs 52 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a6977296619495a397a174a192a193814381a94121a064a995a875a853a891a851a8718387a184a1a381a081) = box17503_12_gram283_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a6977296619495a397a174a192a193814381a94121a064a995a875a853a891a851a8718387a184a1a381a081 box17503_12_gram283_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a6977296619495a397a174a192a193814381a94121a064a995a875a8 box17503_12_gram283_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a6977296619495a397a174a1 box17503_12_gram283_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a9 box17503_12_gram283_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a9 box17503_12_gram283_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x82a5a285824342a1a271726142a021a0321061a9a2964276 box17503_12_gram283_run40_eq (box17503_12_gram283_run48_eq))))))

def box17503_12_gram283 : Tree 11 := .close 52 0x82a5a285824342a1a271726142a021a0321061a9a2964276a285824392a1a671725142a021a061a95198429695a1a671a0414031321064a961a95198a6977296619495a397a174a192a193814381a94121a064a995a875a853a891a851a8718387a184a1a381a081
private theorem box17503_12_gram283_checked : box17503_12_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram282_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram283_run (by decide +kernel)

private def box17503_12_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram282_right.bind (run row17503Orientation.signs 7 0x53a8a385a28554a195a853a851a8))).map Grid.toRows)
private def box17503_12_gram284_run0 : Option (Grid 11) := box17503_12_gram284_run0Rows.map Grid.ofRows
private theorem box17503_12_gram284_run0_eq : (box17503_12_gram282_right.bind (run row17503Orientation.signs 7 0x53a8a385a28554a195a853a851a8)) = box17503_12_gram284_run0 := by decide +kernel

private theorem box17503_12_gram284_run : box17503_12_gram282_right.bind (run row17503Orientation.signs 7 0x53a8a385a28554a195a853a851a8) = box17503_12_gram284_run0 :=
  box17503_12_gram284_run0_eq

private def box17503_12_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram284_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram284_left : Option (Grid 11) := box17503_12_gram284_leftRows.map Grid.ofRows
private theorem box17503_12_gram284_left_eq : splitChild? row17503Orientation.signs box17503_12_gram284_run0 0 0 1 8 (163608991697155) false = box17503_12_gram284_left := by decide +kernel

private def box17503_12_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram284_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram284_right : Option (Grid 11) := box17503_12_gram284_rightRows.map Grid.ofRows
private theorem box17503_12_gram284_right_eq : splitChild? row17503Orientation.signs box17503_12_gram284_run0 0 0 1 8 (163608991697155) true = box17503_12_gram284_right := by decide +kernel

private def box17503_12_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram284_left.bind (run row17503Orientation.signs 8 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341a041403121a0519864a7954397a174a154a14381a041403153a851a851987183954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram285_run0 : Option (Grid 11) := box17503_12_gram285_run0Rows.map Grid.ofRows
private theorem box17503_12_gram285_run0_eq : (box17503_12_gram284_left.bind (run row17503Orientation.signs 8 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341a041403121a0519864a7954397a174a154a14381a041403153a851a851987183954384a140a1a38193814381a0818031)) = box17503_12_gram285_run0 := by decide +kernel

private def box17503_12_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram285_run0.bind (run row17503Orientation.signs 8 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341a041403121a0519864a7954397a174a154a14381a041403153a851a851987183))).map Grid.toRows)
private def box17503_12_gram285_run8 : Option (Grid 11) := box17503_12_gram285_run8Rows.map Grid.ofRows
private theorem box17503_12_gram285_run8_eq : (box17503_12_gram285_run0.bind (run row17503Orientation.signs 8 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341a041403121a0519864a7954397a174a154a14381a041403153a851a851987183)) = box17503_12_gram285_run8 := by decide +kernel

private def box17503_12_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram285_run8.bind (run row17503Orientation.signs 8 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341a041403121a0519864a7954397a174a1))).map Grid.toRows)
private def box17503_12_gram285_run16 : Option (Grid 11) := box17503_12_gram285_run16Rows.map Grid.ofRows
private theorem box17503_12_gram285_run16_eq : (box17503_12_gram285_run8.bind (run row17503Orientation.signs 8 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341a041403121a0519864a7954397a174a1)) = box17503_12_gram285_run16 := by decide +kernel

private def box17503_12_gram285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram285_run16.bind (run row17503Orientation.signs 8 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341))).map Grid.toRows)
private def box17503_12_gram285_run24 : Option (Grid 11) := box17503_12_gram285_run24Rows.map Grid.ofRows
private theorem box17503_12_gram285_run24_eq : (box17503_12_gram285_run16.bind (run row17503Orientation.signs 8 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341)) = box17503_12_gram285_run24 := by decide +kernel

private def box17503_12_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram285_run24.bind (run row17503Orientation.signs 8 0x807687a58642823175214280218082404230321032a8427682a5a271725142a0))).map Grid.toRows)
private def box17503_12_gram285_run32 : Option (Grid 11) := box17503_12_gram285_run32Rows.map Grid.ofRows
private theorem box17503_12_gram285_run32_eq : (box17503_12_gram285_run24.bind (run row17503Orientation.signs 8 0x807687a58642823175214280218082404230321032a8427682a5a271725142a0)) = box17503_12_gram285_run32 := by decide +kernel

private def box17503_12_gram285_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram285_run32.bind (run row17503Orientation.signs 8 0x807687a5864282317521428021808240))).map Grid.toRows)
private def box17503_12_gram285_run40 : Option (Grid 11) := box17503_12_gram285_run40Rows.map Grid.ofRows
private theorem box17503_12_gram285_run40_eq : (box17503_12_gram285_run32.bind (run row17503Orientation.signs 8 0x807687a5864282317521428021808240)) = box17503_12_gram285_run40 := by decide +kernel

private theorem box17503_12_gram285_run : box17503_12_gram284_left.bind (run row17503Orientation.signs 48 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341a041403121a0519864a7954397a174a154a14381a041403153a851a851987183954384a140a1a38193814381a0818031) = box17503_12_gram285_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341a041403121a0519864a7954397a174a154a14381a041403153a851a851987183954384a140a1a38193814381a0818031 box17503_12_gram285_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341a041403121a0519864a7954397a174a154a14381a041403153a851a851987183 box17503_12_gram285_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341a041403121a0519864a7954397a174a1 box17503_12_gram285_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341 box17503_12_gram285_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x807687a58642823175214280218082404230321032a8427682a5a271725142a0 box17503_12_gram285_run32_eq (box17503_12_gram285_run40_eq)))))

def box17503_12_gram285 : Tree 11 := .close 48 0x807687a58642823175214280218082404230321032a8427682a5a271725142a021a051987296954375a154a192a1a341a041403121a0519864a7954397a174a154a14381a041403153a851a851987183954384a140a1a38193814381a0818031
private theorem box17503_12_gram285_checked : box17503_12_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram284_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram285_run (by decide +kernel)

private def box17503_12_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram284_right.bind (run row17503Orientation.signs 8 0x81322130321032a882a5a285a384824342a1438142a021a0a210421084a140a1a08184318031))).map Grid.toRows)
private def box17503_12_gram286_run0 : Option (Grid 11) := box17503_12_gram286_run0Rows.map Grid.ofRows
private theorem box17503_12_gram286_run0_eq : (box17503_12_gram284_right.bind (run row17503Orientation.signs 8 0x81322130321032a882a5a285a384824342a1438142a021a0a210421084a140a1a08184318031)) = box17503_12_gram286_run0 := by decide +kernel

private def box17503_12_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram286_run0.bind (run row17503Orientation.signs 8 0x81322130321032a882a5a285a384824342a1438142a0))).map Grid.toRows)
private def box17503_12_gram286_run8 : Option (Grid 11) := box17503_12_gram286_run8Rows.map Grid.ofRows
private theorem box17503_12_gram286_run8_eq : (box17503_12_gram286_run0.bind (run row17503Orientation.signs 8 0x81322130321032a882a5a285a384824342a1438142a0)) = box17503_12_gram286_run8 := by decide +kernel

private def box17503_12_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram286_run8.bind (run row17503Orientation.signs 3 0x813221303210))).map Grid.toRows)
private def box17503_12_gram286_run16 : Option (Grid 11) := box17503_12_gram286_run16Rows.map Grid.ofRows
private theorem box17503_12_gram286_run16_eq : (box17503_12_gram286_run8.bind (run row17503Orientation.signs 3 0x813221303210)) = box17503_12_gram286_run16 := by decide +kernel

private theorem box17503_12_gram286_run : box17503_12_gram284_right.bind (run row17503Orientation.signs 19 0x81322130321032a882a5a285a384824342a1438142a021a0a210421084a140a1a08184318031) = box17503_12_gram286_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x81322130321032a882a5a285a384824342a1438142a021a0a210421084a140a1a08184318031 box17503_12_gram286_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x81322130321032a882a5a285a384824342a1438142a0 box17503_12_gram286_run8_eq (box17503_12_gram286_run16_eq))

def box17503_12_gram286 : Tree 11 := .close 19 0x81322130321032a882a5a285a384824342a1438142a021a0a210421084a140a1a08184318031
private theorem box17503_12_gram286_checked : box17503_12_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram284_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram286_run (by decide +kernel)

def box17503_12_gram284 : Tree 11 := .split 7 0x53a8a385a28554a195a853a851a8 1 8 (163608991697155) box17503_12_gram285 box17503_12_gram286
private theorem box17503_12_gram284_checked : box17503_12_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram282_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram284_run box17503_12_gram284_left_eq box17503_12_gram284_right_eq box17503_12_gram285_checked box17503_12_gram286_checked

def box17503_12_gram282 : Tree 11 := .split 12 0xa04140314381a371a94191a891a451a47483718387a184a1 8 10 (-162524551325044) box17503_12_gram283 box17503_12_gram284
private theorem box17503_12_gram282_checked : box17503_12_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram274_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram282_run box17503_12_gram282_left_eq box17503_12_gram282_right_eq box17503_12_gram283_checked box17503_12_gram284_checked

def box17503_12_gram274 : Tree 11 := .split 5 0x438190839381a0818031 1 10 (87961694398547) box17503_12_gram275 box17503_12_gram282
private theorem box17503_12_gram274_checked : box17503_12_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram273_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram274_run box17503_12_gram274_left_eq box17503_12_gram274_right_eq box17503_12_gram275_checked box17503_12_gram282_checked

private def box17503_12_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram273_right.bind (run row17503Orientation.signs 8 0x21766194648286a172a18231a6212130a2853284824342803210429682a5619492a142a021a064a961a9a0844381a9414031a21091a884a140a14381a08184318031))).map Grid.toRows)
private def box17503_12_gram287_run0 : Option (Grid 11) := box17503_12_gram287_run0Rows.map Grid.ofRows
private theorem box17503_12_gram287_run0_eq : (box17503_12_gram273_right.bind (run row17503Orientation.signs 8 0x21766194648286a172a18231a6212130a2853284824342803210429682a5619492a142a021a064a961a9a0844381a9414031a21091a884a140a14381a08184318031)) = box17503_12_gram287_run0 := by decide +kernel

private def box17503_12_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram287_run0.bind (run row17503Orientation.signs 8 0x21766194648286a172a18231a6212130a2853284824342803210429682a5619492a142a021a064a961a9a0844381a9414031))).map Grid.toRows)
private def box17503_12_gram287_run8 : Option (Grid 11) := box17503_12_gram287_run8Rows.map Grid.ofRows
private theorem box17503_12_gram287_run8_eq : (box17503_12_gram287_run0.bind (run row17503Orientation.signs 8 0x21766194648286a172a18231a6212130a2853284824342803210429682a5619492a142a021a064a961a9a0844381a9414031)) = box17503_12_gram287_run8 := by decide +kernel

private def box17503_12_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram287_run8.bind (run row17503Orientation.signs 8 0x21766194648286a172a18231a6212130a2853284824342803210429682a5619492a1))).map Grid.toRows)
private def box17503_12_gram287_run16 : Option (Grid 11) := box17503_12_gram287_run16Rows.map Grid.ofRows
private theorem box17503_12_gram287_run16_eq : (box17503_12_gram287_run8.bind (run row17503Orientation.signs 8 0x21766194648286a172a18231a6212130a2853284824342803210429682a5619492a1)) = box17503_12_gram287_run16 := by decide +kernel

private def box17503_12_gram287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram287_run16.bind (run row17503Orientation.signs 8 0x21766194648286a172a18231a6212130a285))).map Grid.toRows)
private def box17503_12_gram287_run24 : Option (Grid 11) := box17503_12_gram287_run24Rows.map Grid.ofRows
private theorem box17503_12_gram287_run24_eq : (box17503_12_gram287_run16.bind (run row17503Orientation.signs 8 0x21766194648286a172a18231a6212130a285)) = box17503_12_gram287_run24 := by decide +kernel

private def box17503_12_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram287_run24.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_12_gram287_run32 : Option (Grid 11) := box17503_12_gram287_run32Rows.map Grid.ofRows
private theorem box17503_12_gram287_run32_eq : (box17503_12_gram287_run24.bind (run row17503Orientation.signs 1 0x2176)) = box17503_12_gram287_run32 := by decide +kernel

private theorem box17503_12_gram287_run : box17503_12_gram273_right.bind (run row17503Orientation.signs 33 0x21766194648286a172a18231a6212130a2853284824342803210429682a5619492a142a021a064a961a9a0844381a9414031a21091a884a140a14381a08184318031) = box17503_12_gram287_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21766194648286a172a18231a6212130a2853284824342803210429682a5619492a142a021a064a961a9a0844381a9414031a21091a884a140a14381a08184318031 box17503_12_gram287_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21766194648286a172a18231a6212130a2853284824342803210429682a5619492a142a021a064a961a9a0844381a9414031 box17503_12_gram287_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21766194648286a172a18231a6212130a2853284824342803210429682a5619492a1 box17503_12_gram287_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21766194648286a172a18231a6212130a285 box17503_12_gram287_run24_eq (box17503_12_gram287_run32_eq))))

def box17503_12_gram287 : Tree 11 := .close 33 0x21766194648286a172a18231a6212130a2853284824342803210429682a5619492a142a021a064a961a9a0844381a9414031a21091a884a140a14381a08184318031
private theorem box17503_12_gram287_checked : box17503_12_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram273_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram287_run (by decide +kernel)

def box17503_12_gram273 : Tree 11 := .split 0 0x0 1 8 (175674654394200) box17503_12_gram274 box17503_12_gram287
private theorem box17503_12_gram273_checked : box17503_12_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram271_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram273_run box17503_12_gram273_left_eq box17503_12_gram273_right_eq box17503_12_gram274_checked box17503_12_gram287_checked

def box17503_12_gram271 : Tree 11 := .split 3 0x91a887a184a1 8 10 (-174951694146126) box17503_12_gram272 box17503_12_gram273
private theorem box17503_12_gram271_checked : box17503_12_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram247_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram271_run box17503_12_gram271_left_eq box17503_12_gram271_right_eq box17503_12_gram272_checked box17503_12_gram273_checked

def box17503_12_gram247 : Tree 11 := .split 1 0x8431 1 10 (75534551577465) box17503_12_gram248 box17503_12_gram271
theorem box17503_12_gram247_checked : box17503_12_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram161_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram247_run box17503_12_gram247_left_eq box17503_12_gram247_right_eq box17503_12_gram248_checked box17503_12_gram271_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
