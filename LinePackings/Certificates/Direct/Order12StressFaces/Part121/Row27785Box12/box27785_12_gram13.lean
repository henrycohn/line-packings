module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.Bounds

/-! # Gram checks for row 27785 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram12_left.bind (run row27785Orientation.signs 13 0x954150314390b38453414031439054a391439043504354314031))).map Grid.toRows)
private def box27785_12_gram13_run0 : Option (Grid 12) := box27785_12_gram13_run0Rows.map Grid.ofRows
private theorem box27785_12_gram13_run0_eq : (box27785_12_gram12_left.bind (run row27785Orientation.signs 13 0x954150314390b38453414031439054a391439043504354314031)) = box27785_12_gram13_run0 := by decide +kernel

private theorem box27785_12_gram13_run : box27785_12_gram12_left.bind (run row27785Orientation.signs 13 0x954150314390b38453414031439054a391439043504354314031) = box27785_12_gram13_run0 :=
  box27785_12_gram13_run0_eq

private def box27785_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram13_run0 0 0 4 8 (-88342755530994) false).map Grid.toRows)
private def box27785_12_gram13_left : Option (Grid 12) := box27785_12_gram13_leftRows.map Grid.ofRows
private theorem box27785_12_gram13_left_eq : splitChild? row27785Orientation.signs box27785_12_gram13_run0 0 0 4 8 (-88342755530994) false = box27785_12_gram13_left := by decide +kernel

private def box27785_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram13_run0 0 0 4 8 (-88342755530994) true).map Grid.toRows)
private def box27785_12_gram13_right : Option (Grid 12) := box27785_12_gram13_rightRows.map Grid.ofRows
private theorem box27785_12_gram13_right_eq : splitChild? row27785Orientation.signs box27785_12_gram13_run0 0 0 4 8 (-88342755530994) true = box27785_12_gram13_right := by decide +kernel

private def box27785_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram13_left.bind (run row27785Orientation.signs 2 0xa095b083))).map Grid.toRows)
private def box27785_12_gram14_run0 : Option (Grid 12) := box27785_12_gram14_run0Rows.map Grid.ofRows
private theorem box27785_12_gram14_run0_eq : (box27785_12_gram13_left.bind (run row27785Orientation.signs 2 0xa095b083)) = box27785_12_gram14_run0 := by decide +kernel

private theorem box27785_12_gram14_run : box27785_12_gram13_left.bind (run row27785Orientation.signs 2 0xa095b083) = box27785_12_gram14_run0 :=
  box27785_12_gram14_run0_eq

private def box27785_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram14_run0 0 0 3 4 (71477941318049) false).map Grid.toRows)
private def box27785_12_gram14_left : Option (Grid 12) := box27785_12_gram14_leftRows.map Grid.ofRows
private theorem box27785_12_gram14_left_eq : splitChild? row27785Orientation.signs box27785_12_gram14_run0 0 0 3 4 (71477941318049) false = box27785_12_gram14_left := by decide +kernel

private def box27785_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram14_run0 0 0 3 4 (71477941318049) true).map Grid.toRows)
private def box27785_12_gram14_right : Option (Grid 12) := box27785_12_gram14_rightRows.map Grid.ofRows
private theorem box27785_12_gram14_right_eq : splitChild? row27785Orientation.signs box27785_12_gram14_run0 0 0 3 4 (71477941318049) true = box27785_12_gram14_right := by decide +kernel

private def box27785_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram14_left.bind (run row27785Orientation.signs 10 0x43a884a5a38585a453a4a384a35454a385435431))).map Grid.toRows)
private def box27785_12_gram15_run0 : Option (Grid 12) := box27785_12_gram15_run0Rows.map Grid.ofRows
private theorem box27785_12_gram15_run0_eq : (box27785_12_gram14_left.bind (run row27785Orientation.signs 10 0x43a884a5a38585a453a4a384a35454a385435431)) = box27785_12_gram15_run0 := by decide +kernel

private theorem box27785_12_gram15_run : box27785_12_gram14_left.bind (run row27785Orientation.signs 10 0x43a884a5a38585a453a4a384a35454a385435431) = box27785_12_gram15_run0 :=
  box27785_12_gram15_run0_eq

def box27785_12_gram15 : Tree 12 := .close 10 0x43a884a5a38585a453a4a384a35454a385435431
private theorem box27785_12_gram15_checked : box27785_12_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram15_run (by decide +kernel)

private def box27785_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram14_right.bind (run row27785Orientation.signs 11 0xa095a940a095b1939541b384a1939143a04390434031))).map Grid.toRows)
private def box27785_12_gram16_run0 : Option (Grid 12) := box27785_12_gram16_run0Rows.map Grid.ofRows
private theorem box27785_12_gram16_run0_eq : (box27785_12_gram14_right.bind (run row27785Orientation.signs 11 0xa095a940a095b1939541b384a1939143a04390434031)) = box27785_12_gram16_run0 := by decide +kernel

private theorem box27785_12_gram16_run : box27785_12_gram14_right.bind (run row27785Orientation.signs 11 0xa095a940a095b1939541b384a1939143a04390434031) = box27785_12_gram16_run0 :=
  box27785_12_gram16_run0_eq

private def box27785_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram16_run0 0 0 4 8 (-98635187872083) false).map Grid.toRows)
private def box27785_12_gram16_left : Option (Grid 12) := box27785_12_gram16_leftRows.map Grid.ofRows
private theorem box27785_12_gram16_left_eq : splitChild? row27785Orientation.signs box27785_12_gram16_run0 0 0 4 8 (-98635187872083) false = box27785_12_gram16_left := by decide +kernel

private def box27785_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram16_run0 0 0 4 8 (-98635187872083) true).map Grid.toRows)
private def box27785_12_gram16_right : Option (Grid 12) := box27785_12_gram16_rightRows.map Grid.ofRows
private theorem box27785_12_gram16_right_eq : splitChild? row27785Orientation.signs box27785_12_gram16_run0 0 0 4 8 (-98635187872083) true = box27785_12_gram16_right := by decide +kernel

private def box27785_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram16_left.bind (run row27785Orientation.signs 32 0x6043607264716341762176b064b021b0b49060b9b176648596756375617570a4b04370b2b072607286b176b18671b26164517621b490218063b9b7a8a095617580a470a4ba74b0438271762121808270ba40a940b7a8a09570a4a08480439541b490ba40a940617597b480b485a475a471a454a3b193a143b043a043b49061b7a784b384a3847384b184a184b084b0438043b481))).map Grid.toRows)
private def box27785_12_gram17_run0 : Option (Grid 12) := box27785_12_gram17_run0Rows.map Grid.ofRows
private theorem box27785_12_gram17_run0_eq : (box27785_12_gram16_left.bind (run row27785Orientation.signs 32 0x6043607264716341762176b064b021b0b49060b9b176648596756375617570a4b04370b2b072607286b176b18671b26164517621b490218063b9b7a8a095617580a470a4ba74b0438271762121808270ba40a940b7a8a09570a4a08480439541b490ba40a940617597b480b485a475a471a454a3b193a143b043a043b49061b7a784b384a3847384b184a184b084b0438043b481)) = box27785_12_gram17_run0 := by decide +kernel

private def box27785_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram17_run0.bind (run row27785Orientation.signs 32 0x6043607264716341762176b064b021b0b49060b9b176648596756375617570a4b04370b2b072607286b176b18671b26164517621b490218063b9b7a8a095617580a470a4ba74b0438271762121808270ba40a940))).map Grid.toRows)
private def box27785_12_gram17_run32 : Option (Grid 12) := box27785_12_gram17_run32Rows.map Grid.ofRows
private theorem box27785_12_gram17_run32_eq : (box27785_12_gram17_run0.bind (run row27785Orientation.signs 32 0x6043607264716341762176b064b021b0b49060b9b176648596756375617570a4b04370b2b072607286b176b18671b26164517621b490218063b9b7a8a095617580a470a4ba74b0438271762121808270ba40a940)) = box27785_12_gram17_run32 := by decide +kernel

private def box27785_12_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram17_run32.bind (run row27785Orientation.signs 10 0x6043607264716341762176b064b021b0b49060b9))).map Grid.toRows)
private def box27785_12_gram17_run64 : Option (Grid 12) := box27785_12_gram17_run64Rows.map Grid.ofRows
private theorem box27785_12_gram17_run64_eq : (box27785_12_gram17_run32.bind (run row27785Orientation.signs 10 0x6043607264716341762176b064b021b0b49060b9)) = box27785_12_gram17_run64 := by decide +kernel

private theorem box27785_12_gram17_run : box27785_12_gram16_left.bind (run row27785Orientation.signs 74 0x6043607264716341762176b064b021b0b49060b9b176648596756375617570a4b04370b2b072607286b176b18671b26164517621b490218063b9b7a8a095617580a470a4ba74b0438271762121808270ba40a940b7a8a09570a4a08480439541b490ba40a940617597b480b485a475a471a454a3b193a143b043a043b49061b7a784b384a3847384b184a184b084b0438043b481) = box27785_12_gram17_run64 :=
  run_from_eq row27785Orientation.signs 32 42 0x6043607264716341762176b064b021b0b49060b9b176648596756375617570a4b04370b2b072607286b176b18671b26164517621b490218063b9b7a8a095617580a470a4ba74b0438271762121808270ba40a940b7a8a09570a4a08480439541b490ba40a940617597b480b485a475a471a454a3b193a143b043a043b49061b7a784b384a3847384b184a184b084b0438043b481 box27785_12_gram17_run0_eq (run_from_eq row27785Orientation.signs 32 10 0x6043607264716341762176b064b021b0b49060b9b176648596756375617570a4b04370b2b072607286b176b18671b26164517621b490218063b9b7a8a095617580a470a4ba74b0438271762121808270ba40a940 box27785_12_gram17_run32_eq (box27785_12_gram17_run64_eq))

def box27785_12_gram17 : Tree 12 := .close 74 0x6043607264716341762176b064b021b0b49060b9b176648596756375617570a4b04370b2b072607286b176b18671b26164517621b490218063b9b7a8a095617580a470a4ba74b0438271762121808270ba40a940b7a8a09570a4a08480439541b490ba40a940617597b480b485a475a471a454a3b193a143b043a043b49061b7a784b384a3847384b184a184b084b0438043b481
private theorem box27785_12_gram17_checked : box27785_12_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram17_run (by decide +kernel)

private def box27785_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram16_right.bind (run row27785Orientation.signs 32 0xb187b1766175b765b593b562b781b28182715271954153417621218052b6617575a471a480a4a15454a3b593b2818271a05176212180827061a571a470a4a784a384b184a184a08481438043))).map Grid.toRows)
private def box27785_12_gram18_run0 : Option (Grid 12) := box27785_12_gram18_run0Rows.map Grid.ofRows
private theorem box27785_12_gram18_run0_eq : (box27785_12_gram16_right.bind (run row27785Orientation.signs 32 0xb187b1766175b765b593b562b781b28182715271954153417621218052b6617575a471a480a4a15454a3b593b2818271a05176212180827061a571a470a4a784a384b184a184a08481438043)) = box27785_12_gram18_run0 := by decide +kernel

private def box27785_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram18_run0.bind (run row27785Orientation.signs 6 0xb187b1766175b765b593b562))).map Grid.toRows)
private def box27785_12_gram18_run32 : Option (Grid 12) := box27785_12_gram18_run32Rows.map Grid.ofRows
private theorem box27785_12_gram18_run32_eq : (box27785_12_gram18_run0.bind (run row27785Orientation.signs 6 0xb187b1766175b765b593b562)) = box27785_12_gram18_run32 := by decide +kernel

private theorem box27785_12_gram18_run : box27785_12_gram16_right.bind (run row27785Orientation.signs 38 0xb187b1766175b765b593b562b781b28182715271954153417621218052b6617575a471a480a4a15454a3b593b2818271a05176212180827061a571a470a4a784a384b184a184a08481438043) = box27785_12_gram18_run32 :=
  run_from_eq row27785Orientation.signs 32 6 0xb187b1766175b765b593b562b781b28182715271954153417621218052b6617575a471a480a4a15454a3b593b2818271a05176212180827061a571a470a4a784a384b184a184a08481438043 box27785_12_gram18_run0_eq (box27785_12_gram18_run32_eq)

def box27785_12_gram18 : Tree 12 := .close 38 0xb187b1766175b765b593b562b781b28182715271954153417621218052b6617575a471a480a4a15454a3b593b2818271a05176212180827061a571a470a4a784a384b184a184a08481438043
private theorem box27785_12_gram18_checked : box27785_12_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram18_run (by decide +kernel)

def box27785_12_gram16 : Tree 12 := .split 11 0xa095a940a095b1939541b384a1939143a04390434031 4 8 (-98635187872083) box27785_12_gram17 box27785_12_gram18
private theorem box27785_12_gram16_checked : box27785_12_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram16_run box27785_12_gram16_left_eq box27785_12_gram16_right_eq box27785_12_gram17_checked box27785_12_gram18_checked

def box27785_12_gram14 : Tree 12 := .split 2 0xa095b083 3 4 (71477941318049) box27785_12_gram15 box27785_12_gram16
private theorem box27785_12_gram14_checked : box27785_12_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram14_run box27785_12_gram14_left_eq box27785_12_gram14_right_eq box27785_12_gram15_checked box27785_12_gram16_checked

private def box27785_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram13_right.bind (run row27785Orientation.signs 2 0xa095a784))).map Grid.toRows)
private def box27785_12_gram19_run0 : Option (Grid 12) := box27785_12_gram19_run0Rows.map Grid.ofRows
private theorem box27785_12_gram19_run0_eq : (box27785_12_gram13_right.bind (run row27785Orientation.signs 2 0xa095a784)) = box27785_12_gram19_run0 := by decide +kernel

private theorem box27785_12_gram19_run : box27785_12_gram13_right.bind (run row27785Orientation.signs 2 0xa095a784) = box27785_12_gram19_run0 :=
  box27785_12_gram19_run0_eq

private def box27785_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram19_run0 0 0 3 4 (71477941318049) false).map Grid.toRows)
private def box27785_12_gram19_left : Option (Grid 12) := box27785_12_gram19_leftRows.map Grid.ofRows
private theorem box27785_12_gram19_left_eq : splitChild? row27785Orientation.signs box27785_12_gram19_run0 0 0 3 4 (71477941318049) false = box27785_12_gram19_left := by decide +kernel

private def box27785_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram19_run0 0 0 3 4 (71477941318049) true).map Grid.toRows)
private def box27785_12_gram19_right : Option (Grid 12) := box27785_12_gram19_rightRows.map Grid.ofRows
private theorem box27785_12_gram19_right_eq : splitChild? row27785Orientation.signs box27785_12_gram19_run0 0 0 3 4 (71477941318049) true = box27785_12_gram19_right := by decide +kernel

private def box27785_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram19_left.bind (run row27785Orientation.signs 12 0x108585a480a450a4a05454a3409385438143a04380435431))).map Grid.toRows)
private def box27785_12_gram20_run0 : Option (Grid 12) := box27785_12_gram20_run0Rows.map Grid.ofRows
private theorem box27785_12_gram20_run0_eq : (box27785_12_gram19_left.bind (run row27785Orientation.signs 12 0x108585a480a450a4a05454a3409385438143a04380435431)) = box27785_12_gram20_run0 := by decide +kernel

private theorem box27785_12_gram20_run : box27785_12_gram19_left.bind (run row27785Orientation.signs 12 0x108585a480a450a4a05454a3409385438143a04380435431) = box27785_12_gram20_run0 :=
  box27785_12_gram20_run0_eq

def box27785_12_gram20 : Tree 12 := .close 12 0x108585a480a450a4a05454a3409385438143a04380435431
private theorem box27785_12_gram20_checked : box27785_12_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram20_run (by decide +kernel)

private def box27785_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram19_right.bind (run row27785Orientation.signs 22 0x8271218054a3b19381939843827121808270984071a470a4b384a384a184a084a19391438143a04380434031))).map Grid.toRows)
private def box27785_12_gram21_run0 : Option (Grid 12) := box27785_12_gram21_run0Rows.map Grid.ofRows
private theorem box27785_12_gram21_run0_eq : (box27785_12_gram19_right.bind (run row27785Orientation.signs 22 0x8271218054a3b19381939843827121808270984071a470a4b384a384a184a084a19391438143a04380434031)) = box27785_12_gram21_run0 := by decide +kernel

private theorem box27785_12_gram21_run : box27785_12_gram19_right.bind (run row27785Orientation.signs 22 0x8271218054a3b19381939843827121808270984071a470a4b384a384a184a084a19391438143a04380434031) = box27785_12_gram21_run0 :=
  box27785_12_gram21_run0_eq

private def box27785_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram21_run0 0 0 4 8 (-78050323189905) false).map Grid.toRows)
private def box27785_12_gram21_left : Option (Grid 12) := box27785_12_gram21_leftRows.map Grid.ofRows
private theorem box27785_12_gram21_left_eq : splitChild? row27785Orientation.signs box27785_12_gram21_run0 0 0 4 8 (-78050323189905) false = box27785_12_gram21_left := by decide +kernel

private def box27785_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram21_run0 0 0 4 8 (-78050323189905) true).map Grid.toRows)
private def box27785_12_gram21_right : Option (Grid 12) := box27785_12_gram21_rightRows.map Grid.ofRows
private theorem box27785_12_gram21_right_eq : splitChild? row27785Orientation.signs box27785_12_gram21_run0 0 0 4 8 (-78050323189905) true = box27785_12_gram21_right := by decide +kernel

private def box27785_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram21_left.bind (run row27785Orientation.signs 32 0xb187b1766175b76575a4b593819354839853b7819541534176212180617585a475a471a480a4a15454a3b1938271a0517621218061a571a4a784b384a384b184a184))).map Grid.toRows)
private def box27785_12_gram22_run0 : Option (Grid 12) := box27785_12_gram22_run0Rows.map Grid.ofRows
private theorem box27785_12_gram22_run0_eq : (box27785_12_gram21_left.bind (run row27785Orientation.signs 32 0xb187b1766175b76575a4b593819354839853b7819541534176212180617585a475a471a480a4a15454a3b1938271a0517621218061a571a4a784b384a384b184a184)) = box27785_12_gram22_run0 := by decide +kernel

private def box27785_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram22_run0.bind (run row27785Orientation.signs 1 0xb187))).map Grid.toRows)
private def box27785_12_gram22_run32 : Option (Grid 12) := box27785_12_gram22_run32Rows.map Grid.ofRows
private theorem box27785_12_gram22_run32_eq : (box27785_12_gram22_run0.bind (run row27785Orientation.signs 1 0xb187)) = box27785_12_gram22_run32 := by decide +kernel

private theorem box27785_12_gram22_run : box27785_12_gram21_left.bind (run row27785Orientation.signs 33 0xb187b1766175b76575a4b593819354839853b7819541534176212180617585a475a471a480a4a15454a3b1938271a0517621218061a571a4a784b384a384b184a184) = box27785_12_gram22_run32 :=
  run_from_eq row27785Orientation.signs 32 1 0xb187b1766175b76575a4b593819354839853b7819541534176212180617585a475a471a480a4a15454a3b1938271a0517621218061a571a4a784b384a384b184a184 box27785_12_gram22_run0_eq (box27785_12_gram22_run32_eq)

def box27785_12_gram22 : Tree 12 := .close 33 0xb187b1766175b76575a4b593819354839853b7819541534176212180617585a475a471a480a4a15454a3b1938271a0517621218061a571a4a784b384a384b184a184
private theorem box27785_12_gram22_checked : box27785_12_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram22_run (by decide +kernel)

private def box27785_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram21_right.bind (run row27785Orientation.signs 23 0x7152527152b675a454a3b593b281827195415341218054a8b398b19885a471a4a384b184a1848193984385438043))).map Grid.toRows)
private def box27785_12_gram23_run0 : Option (Grid 12) := box27785_12_gram23_run0Rows.map Grid.ofRows
private theorem box27785_12_gram23_run0_eq : (box27785_12_gram21_right.bind (run row27785Orientation.signs 23 0x7152527152b675a454a3b593b281827195415341218054a8b398b19885a471a4a384b184a1848193984385438043)) = box27785_12_gram23_run0 := by decide +kernel

private theorem box27785_12_gram23_run : box27785_12_gram21_right.bind (run row27785Orientation.signs 23 0x7152527152b675a454a3b593b281827195415341218054a8b398b19885a471a4a384b184a1848193984385438043) = box27785_12_gram23_run0 :=
  box27785_12_gram23_run0_eq

def box27785_12_gram23 : Tree 12 := .close 23 0x7152527152b675a454a3b593b281827195415341218054a8b398b19885a471a4a384b184a1848193984385438043
private theorem box27785_12_gram23_checked : box27785_12_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram23_run (by decide +kernel)

def box27785_12_gram21 : Tree 12 := .split 22 0x8271218054a3b19381939843827121808270984071a470a4b384a384a184a084a19391438143a04380434031 4 8 (-78050323189905) box27785_12_gram22 box27785_12_gram23
private theorem box27785_12_gram21_checked : box27785_12_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram21_run box27785_12_gram21_left_eq box27785_12_gram21_right_eq box27785_12_gram22_checked box27785_12_gram23_checked

def box27785_12_gram19 : Tree 12 := .split 2 0xa095a784 3 4 (71477941318049) box27785_12_gram20 box27785_12_gram21
private theorem box27785_12_gram19_checked : box27785_12_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram19_run box27785_12_gram19_left_eq box27785_12_gram19_right_eq box27785_12_gram20_checked box27785_12_gram21_checked

def box27785_12_gram13 : Tree 12 := .split 13 0x954150314390b38453414031439054a391439043504354314031 4 8 (-88342755530994) box27785_12_gram14 box27785_12_gram19
theorem box27785_12_gram13_checked : box27785_12_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram13_run box27785_12_gram13_left_eq box27785_12_gram13_right_eq box27785_12_gram14_checked box27785_12_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
