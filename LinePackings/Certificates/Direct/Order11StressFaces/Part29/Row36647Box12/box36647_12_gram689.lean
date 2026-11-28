module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram688_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_12_gram689_run0 : Option (Grid 11) := box36647_12_gram689_run0Rows.map Grid.ofRows
private theorem box36647_12_gram689_run0_eq : (box36647_12_gram688_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a261a5a265)) = box36647_12_gram689_run0 := by decide +kernel

private theorem box36647_12_gram689_run : box36647_12_gram688_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a261a5a265) = box36647_12_gram689_run0 :=
  box36647_12_gram689_run0_eq

private def box36647_12_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram689_run0 0 0 4 5 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram689_left : Option (Grid 11) := box36647_12_gram689_leftRows.map Grid.ofRows
private theorem box36647_12_gram689_left_eq : splitChild? row36647Orientation.signs box36647_12_gram689_run0 0 0 4 5 (125243122861795) false = box36647_12_gram689_left := by decide +kernel

private def box36647_12_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram689_run0 0 0 4 5 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram689_right : Option (Grid 11) := box36647_12_gram689_rightRows.map Grid.ofRows
private theorem box36647_12_gram689_right_eq : splitChild? row36647Orientation.signs box36647_12_gram689_run0 0 0 4 5 (125243122861795) true = box36647_12_gram689_right := by decide +kernel

private def box36647_12_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram689_left.bind (run row36647Orientation.signs 2 0xa26565a2))).map Grid.toRows)
private def box36647_12_gram690_run0 : Option (Grid 11) := box36647_12_gram690_run0Rows.map Grid.ofRows
private theorem box36647_12_gram690_run0_eq : (box36647_12_gram689_left.bind (run row36647Orientation.signs 2 0xa26565a2)) = box36647_12_gram690_run0 := by decide +kernel

private theorem box36647_12_gram690_run : box36647_12_gram689_left.bind (run row36647Orientation.signs 2 0xa26565a2) = box36647_12_gram690_run0 :=
  box36647_12_gram690_run0_eq

private def box36647_12_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram690_run0 0 0 4 6 (-174951694146126) false).map Grid.toRows)
private def box36647_12_gram690_left : Option (Grid 11) := box36647_12_gram690_leftRows.map Grid.ofRows
private theorem box36647_12_gram690_left_eq : splitChild? row36647Orientation.signs box36647_12_gram690_run0 0 0 4 6 (-174951694146126) false = box36647_12_gram690_left := by decide +kernel

private def box36647_12_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram690_run0 0 0 4 6 (-174951694146126) true).map Grid.toRows)
private def box36647_12_gram690_right : Option (Grid 11) := box36647_12_gram690_rightRows.map Grid.ofRows
private theorem box36647_12_gram690_right_eq : splitChild? row36647Orientation.signs box36647_12_gram690_run0 0 0 4 6 (-174951694146126) true = box36647_12_gram690_right := by decide +kernel

private def box36647_12_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram690_left.bind (run row36647Orientation.signs 8 0x9051502121a5a165a964615421a661949154a4969564))).map Grid.toRows)
private def box36647_12_gram691_run0 : Option (Grid 11) := box36647_12_gram691_run0Rows.map Grid.ofRows
private theorem box36647_12_gram691_run0_eq : (box36647_12_gram690_left.bind (run row36647Orientation.signs 8 0x9051502121a5a165a964615421a661949154a4969564)) = box36647_12_gram691_run0 := by decide +kernel

private def box36647_12_gram691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram691_run0.bind (run row36647Orientation.signs 3 0x9051502121a5))).map Grid.toRows)
private def box36647_12_gram691_run8 : Option (Grid 11) := box36647_12_gram691_run8Rows.map Grid.ofRows
private theorem box36647_12_gram691_run8_eq : (box36647_12_gram691_run0.bind (run row36647Orientation.signs 3 0x9051502121a5)) = box36647_12_gram691_run8 := by decide +kernel

private theorem box36647_12_gram691_run : box36647_12_gram690_left.bind (run row36647Orientation.signs 11 0x9051502121a5a165a964615421a661949154a4969564) = box36647_12_gram691_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x9051502121a5a165a964615421a661949154a4969564 box36647_12_gram691_run0_eq (box36647_12_gram691_run8_eq)

private def box36647_12_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram691_run8 0 0 4 5 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram691_left : Option (Grid 11) := box36647_12_gram691_leftRows.map Grid.ofRows
private theorem box36647_12_gram691_left_eq : splitChild? row36647Orientation.signs box36647_12_gram691_run8 0 0 4 5 (112815980040712) false = box36647_12_gram691_left := by decide +kernel

private def box36647_12_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram691_run8 0 0 4 5 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram691_right : Option (Grid 11) := box36647_12_gram691_rightRows.map Grid.ofRows
private theorem box36647_12_gram691_right_eq : splitChild? row36647Orientation.signs box36647_12_gram691_run8 0 0 4 5 (112815980040712) true = box36647_12_gram691_right := by decide +kernel

private def box36647_12_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram691_left.bind (run row36647Orientation.signs 8 0x50415021214040a880738742704282a980a992a67492984290a1a961405182a992a698a49154a06260525042a96140515021a4654265a16521659564915461544251))).map Grid.toRows)
private def box36647_12_gram692_run0 : Option (Grid 11) := box36647_12_gram692_run0Rows.map Grid.ofRows
private theorem box36647_12_gram692_run0_eq : (box36647_12_gram691_left.bind (run row36647Orientation.signs 8 0x50415021214040a880738742704282a980a992a67492984290a1a961405182a992a698a49154a06260525042a96140515021a4654265a16521659564915461544251)) = box36647_12_gram692_run0 := by decide +kernel

private def box36647_12_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram692_run0.bind (run row36647Orientation.signs 8 0x50415021214040a880738742704282a980a992a67492984290a1a961405182a992a698a49154a06260525042a96140515021))).map Grid.toRows)
private def box36647_12_gram692_run8 : Option (Grid 11) := box36647_12_gram692_run8Rows.map Grid.ofRows
private theorem box36647_12_gram692_run8_eq : (box36647_12_gram692_run0.bind (run row36647Orientation.signs 8 0x50415021214040a880738742704282a980a992a67492984290a1a961405182a992a698a49154a06260525042a96140515021)) = box36647_12_gram692_run8 := by decide +kernel

private def box36647_12_gram692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram692_run8.bind (run row36647Orientation.signs 8 0x50415021214040a880738742704282a980a992a67492984290a1a961405182a992a6))).map Grid.toRows)
private def box36647_12_gram692_run16 : Option (Grid 11) := box36647_12_gram692_run16Rows.map Grid.ofRows
private theorem box36647_12_gram692_run16_eq : (box36647_12_gram692_run8.bind (run row36647Orientation.signs 8 0x50415021214040a880738742704282a980a992a67492984290a1a961405182a992a6)) = box36647_12_gram692_run16 := by decide +kernel

private def box36647_12_gram692_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram692_run16.bind (run row36647Orientation.signs 8 0x50415021214040a880738742704282a980a9))).map Grid.toRows)
private def box36647_12_gram692_run24 : Option (Grid 11) := box36647_12_gram692_run24Rows.map Grid.ofRows
private theorem box36647_12_gram692_run24_eq : (box36647_12_gram692_run16.bind (run row36647Orientation.signs 8 0x50415021214040a880738742704282a980a9)) = box36647_12_gram692_run24 := by decide +kernel

private def box36647_12_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram692_run24.bind (run row36647Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36647_12_gram692_run32 : Option (Grid 11) := box36647_12_gram692_run32Rows.map Grid.ofRows
private theorem box36647_12_gram692_run32_eq : (box36647_12_gram692_run24.bind (run row36647Orientation.signs 1 0x5041)) = box36647_12_gram692_run32 := by decide +kernel

private theorem box36647_12_gram692_run : box36647_12_gram691_left.bind (run row36647Orientation.signs 33 0x50415021214040a880738742704282a980a992a67492984290a1a961405182a992a698a49154a06260525042a96140515021a4654265a16521659564915461544251) = box36647_12_gram692_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x50415021214040a880738742704282a980a992a67492984290a1a961405182a992a698a49154a06260525042a96140515021a4654265a16521659564915461544251 box36647_12_gram692_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x50415021214040a880738742704282a980a992a67492984290a1a961405182a992a698a49154a06260525042a96140515021 box36647_12_gram692_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x50415021214040a880738742704282a980a992a67492984290a1a961405182a992a6 box36647_12_gram692_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x50415021214040a880738742704282a980a9 box36647_12_gram692_run24_eq (box36647_12_gram692_run32_eq))))

def box36647_12_gram692 : Tree 11 := .close 33 0x50415021214040a880738742704282a980a992a67492984290a1a961405182a992a698a49154a06260525042a96140515021a4654265a16521659564915461544251
private theorem box36647_12_gram692_checked : box36647_12_gram692.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram691_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram692_run (by decide +kernel)

private def box36647_12_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram691_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742704282a97492405192a698a4a0425042a96140515021a4654265216591546154a05250424251))).map Grid.toRows)
private def box36647_12_gram693_run0 : Option (Grid 11) := box36647_12_gram693_run0Rows.map Grid.ofRows
private theorem box36647_12_gram693_run0_eq : (box36647_12_gram691_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742704282a97492405192a698a4a0425042a96140515021a4654265216591546154a05250424251)) = box36647_12_gram693_run0 := by decide +kernel

private def box36647_12_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram693_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742704282a97492405192a698a4a0425042a96140515021))).map Grid.toRows)
private def box36647_12_gram693_run8 : Option (Grid 11) := box36647_12_gram693_run8Rows.map Grid.ofRows
private theorem box36647_12_gram693_run8_eq : (box36647_12_gram693_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742704282a97492405192a698a4a0425042a96140515021)) = box36647_12_gram693_run8 := by decide +kernel

private def box36647_12_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram693_run8.bind (run row36647Orientation.signs 7 0x40a8a08480738742704282a97492))).map Grid.toRows)
private def box36647_12_gram693_run16 : Option (Grid 11) := box36647_12_gram693_run16Rows.map Grid.ofRows
private theorem box36647_12_gram693_run16_eq : (box36647_12_gram693_run8.bind (run row36647Orientation.signs 7 0x40a8a08480738742704282a97492)) = box36647_12_gram693_run16 := by decide +kernel

private theorem box36647_12_gram693_run : box36647_12_gram691_right.bind (run row36647Orientation.signs 23 0x40a8a08480738742704282a97492405192a698a4a0425042a96140515021a4654265216591546154a05250424251) = box36647_12_gram693_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x40a8a08480738742704282a97492405192a698a4a0425042a96140515021a4654265216591546154a05250424251 box36647_12_gram693_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a08480738742704282a97492405192a698a4a0425042a96140515021 box36647_12_gram693_run8_eq (box36647_12_gram693_run16_eq))

def box36647_12_gram693 : Tree 11 := .close 23 0x40a8a08480738742704282a97492405192a698a4a0425042a96140515021a4654265216591546154a05250424251
private theorem box36647_12_gram693_checked : box36647_12_gram693.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram691_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram693_run (by decide +kernel)

def box36647_12_gram691 : Tree 11 := .split 11 0x9051502121a5a165a964615421a661949154a4969564 4 5 (112815980040712) box36647_12_gram692 box36647_12_gram693
private theorem box36647_12_gram691_checked : box36647_12_gram691.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram690_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram691_run box36647_12_gram691_left_eq box36647_12_gram691_right_eq box36647_12_gram692_checked box36647_12_gram693_checked

private def box36647_12_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram690_right.bind (run row36647Orientation.signs 8 0x654254616451425121a642656194915442a69564))).map Grid.toRows)
private def box36647_12_gram694_run0 : Option (Grid 11) := box36647_12_gram694_run0Rows.map Grid.ofRows
private theorem box36647_12_gram694_run0_eq : (box36647_12_gram690_right.bind (run row36647Orientation.signs 8 0x654254616451425121a642656194915442a69564)) = box36647_12_gram694_run0 := by decide +kernel

private def box36647_12_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram694_run0.bind (run row36647Orientation.signs 2 0x65425461))).map Grid.toRows)
private def box36647_12_gram694_run8 : Option (Grid 11) := box36647_12_gram694_run8Rows.map Grid.ofRows
private theorem box36647_12_gram694_run8_eq : (box36647_12_gram694_run0.bind (run row36647Orientation.signs 2 0x65425461)) = box36647_12_gram694_run8 := by decide +kernel

private theorem box36647_12_gram694_run : box36647_12_gram690_right.bind (run row36647Orientation.signs 10 0x654254616451425121a642656194915442a69564) = box36647_12_gram694_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x654254616451425121a642656194915442a69564 box36647_12_gram694_run0_eq (box36647_12_gram694_run8_eq)

def box36647_12_gram694 : Tree 11 := .close 10 0x654254616451425121a642656194915442a69564
private theorem box36647_12_gram694_checked : box36647_12_gram694.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram690_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram694_run (by decide +kernel)

def box36647_12_gram690 : Tree 11 := .split 2 0xa26565a2 4 6 (-174951694146126) box36647_12_gram691 box36647_12_gram694
private theorem box36647_12_gram690_checked : box36647_12_gram690.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram689_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram690_run box36647_12_gram690_left_eq box36647_12_gram690_right_eq box36647_12_gram691_checked box36647_12_gram694_checked

private def box36647_12_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram689_right.bind (run row36647Orientation.signs 1 0x65a2))).map Grid.toRows)
private def box36647_12_gram695_run0 : Option (Grid 11) := box36647_12_gram695_run0Rows.map Grid.ofRows
private theorem box36647_12_gram695_run0_eq : (box36647_12_gram689_right.bind (run row36647Orientation.signs 1 0x65a2)) = box36647_12_gram695_run0 := by decide +kernel

private theorem box36647_12_gram695_run : box36647_12_gram689_right.bind (run row36647Orientation.signs 1 0x65a2) = box36647_12_gram695_run0 :=
  box36647_12_gram695_run0_eq

private def box36647_12_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram695_run0 0 0 4 6 (-174951694146126) false).map Grid.toRows)
private def box36647_12_gram695_left : Option (Grid 11) := box36647_12_gram695_leftRows.map Grid.ofRows
private theorem box36647_12_gram695_left_eq : splitChild? row36647Orientation.signs box36647_12_gram695_run0 0 0 4 6 (-174951694146126) false = box36647_12_gram695_left := by decide +kernel

private def box36647_12_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram695_run0 0 0 4 6 (-174951694146126) true).map Grid.toRows)
private def box36647_12_gram695_right : Option (Grid 11) := box36647_12_gram695_rightRows.map Grid.ofRows
private theorem box36647_12_gram695_right_eq : splitChild? row36647Orientation.signs box36647_12_gram695_run0 0 0 4 6 (-174951694146126) true = box36647_12_gram695_right := by decide +kernel

private def box36647_12_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram695_left.bind (run row36647Orientation.signs 8 0x92a6a961a16521656154618481a9a96121a66184986481a986a491a4a96442a6a496a46598648654))).map Grid.toRows)
private def box36647_12_gram696_run0 : Option (Grid 11) := box36647_12_gram696_run0Rows.map Grid.ofRows
private theorem box36647_12_gram696_run0_eq : (box36647_12_gram695_left.bind (run row36647Orientation.signs 8 0x92a6a961a16521656154618481a9a96121a66184986481a986a491a4a96442a6a496a46598648654)) = box36647_12_gram696_run0 := by decide +kernel

private def box36647_12_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram696_run0.bind (run row36647Orientation.signs 8 0x92a6a961a16521656154618481a9a96121a66184986481a9))).map Grid.toRows)
private def box36647_12_gram696_run8 : Option (Grid 11) := box36647_12_gram696_run8Rows.map Grid.ofRows
private theorem box36647_12_gram696_run8_eq : (box36647_12_gram696_run0.bind (run row36647Orientation.signs 8 0x92a6a961a16521656154618481a9a96121a66184986481a9)) = box36647_12_gram696_run8 := by decide +kernel

private def box36647_12_gram696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram696_run8.bind (run row36647Orientation.signs 4 0x92a6a961a1652165))).map Grid.toRows)
private def box36647_12_gram696_run16 : Option (Grid 11) := box36647_12_gram696_run16Rows.map Grid.ofRows
private theorem box36647_12_gram696_run16_eq : (box36647_12_gram696_run8.bind (run row36647Orientation.signs 4 0x92a6a961a1652165)) = box36647_12_gram696_run16 := by decide +kernel

private theorem box36647_12_gram696_run : box36647_12_gram695_left.bind (run row36647Orientation.signs 20 0x92a6a961a16521656154618481a9a96121a66184986481a986a491a4a96442a6a496a46598648654) = box36647_12_gram696_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x92a6a961a16521656154618481a9a96121a66184986481a986a491a4a96442a6a496a46598648654 box36647_12_gram696_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x92a6a961a16521656154618481a9a96121a66184986481a9 box36647_12_gram696_run8_eq (box36647_12_gram696_run16_eq))

private def box36647_12_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram696_run16 0 0 4 5 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram696_left : Option (Grid 11) := box36647_12_gram696_leftRows.map Grid.ofRows
private theorem box36647_12_gram696_left_eq : splitChild? row36647Orientation.signs box36647_12_gram696_run16 0 0 4 5 (137670265682877) false = box36647_12_gram696_left := by decide +kernel

private def box36647_12_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram696_run16 0 0 4 5 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram696_right : Option (Grid 11) := box36647_12_gram696_rightRows.map Grid.ofRows
private theorem box36647_12_gram696_right_eq : splitChild? row36647Orientation.signs box36647_12_gram696_run16 0 0 4 5 (137670265682877) true = box36647_12_gram696_right := by decide +kernel

private def box36647_12_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram696_left.bind (run row36647Orientation.signs 8 0x40a880738742a0427042405182a992a67492a06298425042a9614051502182a9a4654265216561544251))).map Grid.toRows)
private def box36647_12_gram697_run0 : Option (Grid 11) := box36647_12_gram697_run0Rows.map Grid.ofRows
private theorem box36647_12_gram697_run0_eq : (box36647_12_gram696_left.bind (run row36647Orientation.signs 8 0x40a880738742a0427042405182a992a67492a06298425042a9614051502182a9a4654265216561544251)) = box36647_12_gram697_run0 := by decide +kernel

private def box36647_12_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram697_run0.bind (run row36647Orientation.signs 8 0x40a880738742a0427042405182a992a67492a06298425042a961))).map Grid.toRows)
private def box36647_12_gram697_run8 : Option (Grid 11) := box36647_12_gram697_run8Rows.map Grid.ofRows
private theorem box36647_12_gram697_run8_eq : (box36647_12_gram697_run0.bind (run row36647Orientation.signs 8 0x40a880738742a0427042405182a992a67492a06298425042a961)) = box36647_12_gram697_run8 := by decide +kernel

private def box36647_12_gram697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram697_run8.bind (run row36647Orientation.signs 5 0x40a880738742a0427042))).map Grid.toRows)
private def box36647_12_gram697_run16 : Option (Grid 11) := box36647_12_gram697_run16Rows.map Grid.ofRows
private theorem box36647_12_gram697_run16_eq : (box36647_12_gram697_run8.bind (run row36647Orientation.signs 5 0x40a880738742a0427042)) = box36647_12_gram697_run16 := by decide +kernel

private theorem box36647_12_gram697_run : box36647_12_gram696_left.bind (run row36647Orientation.signs 21 0x40a880738742a0427042405182a992a67492a06298425042a9614051502182a9a4654265216561544251) = box36647_12_gram697_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x40a880738742a0427042405182a992a67492a06298425042a9614051502182a9a4654265216561544251 box36647_12_gram697_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x40a880738742a0427042405182a992a67492a06298425042a961 box36647_12_gram697_run8_eq (box36647_12_gram697_run16_eq))

def box36647_12_gram697 : Tree 11 := .close 21 0x40a880738742a0427042405182a992a67492a06298425042a9614051502182a9a4654265216561544251
private theorem box36647_12_gram697_checked : box36647_12_gram697.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram696_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram697_run (by decide +kernel)

private def box36647_12_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram696_right.bind (run row36647Orientation.signs 8 0x827072408730872082a940a870838073984287428042704282a97492984282a992a69842a042a961405182a992a692a491a45042a96142515021a465a165216591a46154a062a451))).map Grid.toRows)
private def box36647_12_gram698_run0 : Option (Grid 11) := box36647_12_gram698_run0Rows.map Grid.ofRows
private theorem box36647_12_gram698_run0_eq : (box36647_12_gram696_right.bind (run row36647Orientation.signs 8 0x827072408730872082a940a870838073984287428042704282a97492984282a992a69842a042a961405182a992a692a491a45042a96142515021a465a165216591a46154a062a451)) = box36647_12_gram698_run0 := by decide +kernel

private def box36647_12_gram698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram698_run0.bind (run row36647Orientation.signs 8 0x827072408730872082a940a870838073984287428042704282a97492984282a992a69842a042a961405182a992a692a491a45042a9614251))).map Grid.toRows)
private def box36647_12_gram698_run8 : Option (Grid 11) := box36647_12_gram698_run8Rows.map Grid.ofRows
private theorem box36647_12_gram698_run8_eq : (box36647_12_gram698_run0.bind (run row36647Orientation.signs 8 0x827072408730872082a940a870838073984287428042704282a97492984282a992a69842a042a961405182a992a692a491a45042a9614251)) = box36647_12_gram698_run8 := by decide +kernel

private def box36647_12_gram698_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram698_run8.bind (run row36647Orientation.signs 8 0x827072408730872082a940a870838073984287428042704282a97492984282a992a69842a042a961))).map Grid.toRows)
private def box36647_12_gram698_run16 : Option (Grid 11) := box36647_12_gram698_run16Rows.map Grid.ofRows
private theorem box36647_12_gram698_run16_eq : (box36647_12_gram698_run8.bind (run row36647Orientation.signs 8 0x827072408730872082a940a870838073984287428042704282a97492984282a992a69842a042a961)) = box36647_12_gram698_run16 := by decide +kernel

private def box36647_12_gram698_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram698_run16.bind (run row36647Orientation.signs 8 0x827072408730872082a940a8708380739842874280427042))).map Grid.toRows)
private def box36647_12_gram698_run24 : Option (Grid 11) := box36647_12_gram698_run24Rows.map Grid.ofRows
private theorem box36647_12_gram698_run24_eq : (box36647_12_gram698_run16.bind (run row36647Orientation.signs 8 0x827072408730872082a940a8708380739842874280427042)) = box36647_12_gram698_run24 := by decide +kernel

private def box36647_12_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram698_run24.bind (run row36647Orientation.signs 4 0x8270724087308720))).map Grid.toRows)
private def box36647_12_gram698_run32 : Option (Grid 11) := box36647_12_gram698_run32Rows.map Grid.ofRows
private theorem box36647_12_gram698_run32_eq : (box36647_12_gram698_run24.bind (run row36647Orientation.signs 4 0x8270724087308720)) = box36647_12_gram698_run32 := by decide +kernel

private theorem box36647_12_gram698_run : box36647_12_gram696_right.bind (run row36647Orientation.signs 36 0x827072408730872082a940a870838073984287428042704282a97492984282a992a69842a042a961405182a992a692a491a45042a96142515021a465a165216591a46154a062a451) = box36647_12_gram698_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x827072408730872082a940a870838073984287428042704282a97492984282a992a69842a042a961405182a992a692a491a45042a96142515021a465a165216591a46154a062a451 box36647_12_gram698_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x827072408730872082a940a870838073984287428042704282a97492984282a992a69842a042a961405182a992a692a491a45042a9614251 box36647_12_gram698_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x827072408730872082a940a870838073984287428042704282a97492984282a992a69842a042a961 box36647_12_gram698_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x827072408730872082a940a8708380739842874280427042 box36647_12_gram698_run24_eq (box36647_12_gram698_run32_eq))))

def box36647_12_gram698 : Tree 11 := .close 36 0x827072408730872082a940a870838073984287428042704282a97492984282a992a69842a042a961405182a992a692a491a45042a96142515021a465a165216591a46154a062a451
private theorem box36647_12_gram698_checked : box36647_12_gram698.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram696_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram698_run (by decide +kernel)

def box36647_12_gram696 : Tree 11 := .split 20 0x92a6a961a16521656154618481a9a96121a66184986481a986a491a4a96442a6a496a46598648654 4 5 (137670265682877) box36647_12_gram697 box36647_12_gram698
private theorem box36647_12_gram696_checked : box36647_12_gram696.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram695_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram696_run box36647_12_gram696_left_eq box36647_12_gram696_right_eq box36647_12_gram697_checked box36647_12_gram698_checked

private def box36647_12_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram695_right.bind (run row36647Orientation.signs 8 0xa054a462a45242512154425121a992a6426591a4a96442a6a465))).map Grid.toRows)
private def box36647_12_gram699_run0 : Option (Grid 11) := box36647_12_gram699_run0Rows.map Grid.ofRows
private theorem box36647_12_gram699_run0_eq : (box36647_12_gram695_right.bind (run row36647Orientation.signs 8 0xa054a462a45242512154425121a992a6426591a4a96442a6a465)) = box36647_12_gram699_run0 := by decide +kernel

private def box36647_12_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram699_run0.bind (run row36647Orientation.signs 5 0xa054a462a45242512154))).map Grid.toRows)
private def box36647_12_gram699_run8 : Option (Grid 11) := box36647_12_gram699_run8Rows.map Grid.ofRows
private theorem box36647_12_gram699_run8_eq : (box36647_12_gram699_run0.bind (run row36647Orientation.signs 5 0xa054a462a45242512154)) = box36647_12_gram699_run8 := by decide +kernel

private theorem box36647_12_gram699_run : box36647_12_gram695_right.bind (run row36647Orientation.signs 13 0xa054a462a45242512154425121a992a6426591a4a96442a6a465) = box36647_12_gram699_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa054a462a45242512154425121a992a6426591a4a96442a6a465 box36647_12_gram699_run0_eq (box36647_12_gram699_run8_eq)

def box36647_12_gram699 : Tree 11 := .close 13 0xa054a462a45242512154425121a992a6426591a4a96442a6a465
private theorem box36647_12_gram699_checked : box36647_12_gram699.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram695_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram699_run (by decide +kernel)

def box36647_12_gram695 : Tree 11 := .split 1 0x65a2 4 6 (-174951694146126) box36647_12_gram696 box36647_12_gram699
private theorem box36647_12_gram695_checked : box36647_12_gram695.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram689_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram695_run box36647_12_gram695_left_eq box36647_12_gram695_right_eq box36647_12_gram696_checked box36647_12_gram699_checked

def box36647_12_gram689 : Tree 11 := .split 8 0xa26565a2a26565a2a26565a261a5a265 4 5 (125243122861795) box36647_12_gram690 box36647_12_gram695
theorem box36647_12_gram689_checked : box36647_12_gram689.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram688_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram689_run box36647_12_gram689_left_eq box36647_12_gram689_right_eq box36647_12_gram690_checked box36647_12_gram695_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
