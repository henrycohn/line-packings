module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram353_left.bind (run row36647Orientation.signs 6 0x21a66194915443a8a465a265))).map Grid.toRows)
private def box36647_14_gram354_run0 : Option (Grid 11) := box36647_14_gram354_run0Rows.map Grid.ofRows
private theorem box36647_14_gram354_run0_eq : (box36647_14_gram353_left.bind (run row36647Orientation.signs 6 0x21a66194915443a8a465a265)) = box36647_14_gram354_run0 := by decide +kernel

private theorem box36647_14_gram354_run : box36647_14_gram353_left.bind (run row36647Orientation.signs 6 0x21a66194915443a8a465a265) = box36647_14_gram354_run0 :=
  box36647_14_gram354_run0_eq

private def box36647_14_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram354_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram354_left : Option (Grid 11) := box36647_14_gram354_leftRows.map Grid.ofRows
private theorem box36647_14_gram354_left_eq : splitChild? row36647Orientation.signs box36647_14_gram354_run0 0 0 4 5 (15741129565987) false = box36647_14_gram354_left := by decide +kernel

private def box36647_14_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram354_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram354_right : Option (Grid 11) := box36647_14_gram354_rightRows.map Grid.ofRows
private theorem box36647_14_gram354_right_eq : splitChild? row36647Orientation.signs box36647_14_gram354_run0 0 0 4 5 (15741129565987) true = box36647_14_gram354_right := by decide +kernel

private def box36647_14_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram354_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686a49154a46560525041))).map Grid.toRows)
private def box36647_14_gram355_run0 : Option (Grid 11) := box36647_14_gram355_run0Rows.map Grid.ofRows
private theorem box36647_14_gram355_run0_eq : (box36647_14_gram354_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686a49154a46560525041)) = box36647_14_gram355_run0 := by decide +kernel

private def box36647_14_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram355_run0.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_14_gram355_run8 : Option (Grid 11) := box36647_14_gram355_run8Rows.map Grid.ofRows
private theorem box36647_14_gram355_run8_eq : (box36647_14_gram355_run0.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_14_gram355_run8 := by decide +kernel

private theorem box36647_14_gram355_run : box36647_14_gram354_left.bind (run row36647Orientation.signs 10 0x85a6865485a6865485a686a49154a46560525041) = box36647_14_gram355_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a686a49154a46560525041 box36647_14_gram355_run0_eq (box36647_14_gram355_run8_eq)

private def box36647_14_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram355_run8 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram355_left : Option (Grid 11) := box36647_14_gram355_leftRows.map Grid.ofRows
private theorem box36647_14_gram355_left_eq : splitChild? row36647Orientation.signs box36647_14_gram355_run8 0 0 4 6 (-188337404563329) false = box36647_14_gram355_left := by decide +kernel

private def box36647_14_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram355_run8 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram355_right : Option (Grid 11) := box36647_14_gram355_rightRows.map Grid.ofRows
private theorem box36647_14_gram355_right_eq : splitChild? row36647Orientation.signs box36647_14_gram355_run8 0 0 4 6 (-188337404563329) true = box36647_14_gram355_right := by decide +kernel

private def box36647_14_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram355_left.bind (run row36647Orientation.signs 8 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a986958686549382821085a68165806598648654825485a681949864856486549254915485a682a642a6216586946194956486546154))).map Grid.toRows)
private def box36647_14_gram356_run0 : Option (Grid 11) := box36647_14_gram356_run0Rows.map Grid.ofRows
private theorem box36647_14_gram356_run0_eq : (box36647_14_gram355_left.bind (run row36647Orientation.signs 8 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a986958686549382821085a68165806598648654825485a681949864856486549254915485a682a642a6216586946194956486546154)) = box36647_14_gram356_run0 := by decide +kernel

private def box36647_14_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram356_run0.bind (run row36647Orientation.signs 8 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a986958686549382821085a68165806598648654825485a681949864856486549254915485a6))).map Grid.toRows)
private def box36647_14_gram356_run8 : Option (Grid 11) := box36647_14_gram356_run8Rows.map Grid.ofRows
private theorem box36647_14_gram356_run8_eq : (box36647_14_gram356_run0.bind (run row36647Orientation.signs 8 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a986958686549382821085a68165806598648654825485a681949864856486549254915485a6)) = box36647_14_gram356_run8 := by decide +kernel

private def box36647_14_gram356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram356_run8.bind (run row36647Orientation.signs 8 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a986958686549382821085a681658065986486548254))).map Grid.toRows)
private def box36647_14_gram356_run16 : Option (Grid 11) := box36647_14_gram356_run16Rows.map Grid.ofRows
private theorem box36647_14_gram356_run16_eq : (box36647_14_gram356_run8.bind (run row36647Orientation.signs 8 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a986958686549382821085a681658065986486548254)) = box36647_14_gram356_run16 := by decide +kernel

private def box36647_14_gram356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram356_run16.bind (run row36647Orientation.signs 8 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a98695868654))).map Grid.toRows)
private def box36647_14_gram356_run24 : Option (Grid 11) := box36647_14_gram356_run24Rows.map Grid.ofRows
private theorem box36647_14_gram356_run24_eq : (box36647_14_gram356_run16.bind (run row36647Orientation.signs 8 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a98695868654)) = box36647_14_gram356_run24 := by decide +kernel

private def box36647_14_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram356_run24.bind (run row36647Orientation.signs 8 0x8230825432548061539785a642a6958693854385816581949864))).map Grid.toRows)
private def box36647_14_gram356_run32 : Option (Grid 11) := box36647_14_gram356_run32Rows.map Grid.ofRows
private theorem box36647_14_gram356_run32_eq : (box36647_14_gram356_run24.bind (run row36647Orientation.signs 8 0x8230825432548061539785a642a6958693854385816581949864)) = box36647_14_gram356_run32 := by decide +kernel

private def box36647_14_gram356_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram356_run32.bind (run row36647Orientation.signs 5 0x82308254325480615397))).map Grid.toRows)
private def box36647_14_gram356_run40 : Option (Grid 11) := box36647_14_gram356_run40Rows.map Grid.ofRows
private theorem box36647_14_gram356_run40_eq : (box36647_14_gram356_run32.bind (run row36647Orientation.signs 5 0x82308254325480615397)) = box36647_14_gram356_run40 := by decide +kernel

private theorem box36647_14_gram356_run : box36647_14_gram355_left.bind (run row36647Orientation.signs 45 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a986958686549382821085a68165806598648654825485a681949864856486549254915485a682a642a6216586946194956486546154) = box36647_14_gram356_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a986958686549382821085a68165806598648654825485a681949864856486549254915485a682a642a6216586946194956486546154 box36647_14_gram356_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a986958686549382821085a68165806598648654825485a681949864856486549254915485a6 box36647_14_gram356_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a986958686549382821085a681658065986486548254 box36647_14_gram356_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a98695868654 box36647_14_gram356_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x8230825432548061539785a642a6958693854385816581949864 box36647_14_gram356_run32_eq (box36647_14_gram356_run40_eq)))))

def box36647_14_gram356 : Tree 11 := .close 45 0x8230825432548061539785a642a695869385438581658194986486549154a498539785a6a986958686549382821085a68165806598648654825485a681949864856486549254915485a682a642a6216586946194956486546154
private theorem box36647_14_gram356_checked : box36647_14_gram356.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram355_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram356_run (by decide +kernel)

private def box36647_14_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram355_right.bind (run row36647Orientation.signs 8 0xa28686a58652854282303254539743859354534280614385539793823270821082a68165986486547083806185a681658754865485a6865485a68065819486549254915485a642a674952165619498649564856486546154))).map Grid.toRows)
private def box36647_14_gram357_run0 : Option (Grid 11) := box36647_14_gram357_run0Rows.map Grid.ofRows
private theorem box36647_14_gram357_run0_eq : (box36647_14_gram355_right.bind (run row36647Orientation.signs 8 0xa28686a58652854282303254539743859354534280614385539793823270821082a68165986486547083806185a681658754865485a6865485a68065819486549254915485a642a674952165619498649564856486546154)) = box36647_14_gram357_run0 := by decide +kernel

private def box36647_14_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram357_run0.bind (run row36647Orientation.signs 8 0xa28686a58652854282303254539743859354534280614385539793823270821082a68165986486547083806185a681658754865485a6865485a68065819486549254915485a642a6))).map Grid.toRows)
private def box36647_14_gram357_run8 : Option (Grid 11) := box36647_14_gram357_run8Rows.map Grid.ofRows
private theorem box36647_14_gram357_run8_eq : (box36647_14_gram357_run0.bind (run row36647Orientation.signs 8 0xa28686a58652854282303254539743859354534280614385539793823270821082a68165986486547083806185a681658754865485a6865485a68065819486549254915485a642a6)) = box36647_14_gram357_run8 := by decide +kernel

private def box36647_14_gram357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram357_run8.bind (run row36647Orientation.signs 8 0xa28686a58652854282303254539743859354534280614385539793823270821082a68165986486547083806185a681658754865485a68654))).map Grid.toRows)
private def box36647_14_gram357_run16 : Option (Grid 11) := box36647_14_gram357_run16Rows.map Grid.ofRows
private theorem box36647_14_gram357_run16_eq : (box36647_14_gram357_run8.bind (run row36647Orientation.signs 8 0xa28686a58652854282303254539743859354534280614385539793823270821082a68165986486547083806185a681658754865485a68654)) = box36647_14_gram357_run16 := by decide +kernel

private def box36647_14_gram357_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram357_run16.bind (run row36647Orientation.signs 8 0xa28686a58652854282303254539743859354534280614385539793823270821082a6816598648654))).map Grid.toRows)
private def box36647_14_gram357_run24 : Option (Grid 11) := box36647_14_gram357_run24Rows.map Grid.ofRows
private theorem box36647_14_gram357_run24_eq : (box36647_14_gram357_run16.bind (run row36647Orientation.signs 8 0xa28686a58652854282303254539743859354534280614385539793823270821082a6816598648654)) = box36647_14_gram357_run24 := by decide +kernel

private def box36647_14_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram357_run24.bind (run row36647Orientation.signs 8 0xa28686a58652854282303254539743859354534280614385))).map Grid.toRows)
private def box36647_14_gram357_run32 : Option (Grid 11) := box36647_14_gram357_run32Rows.map Grid.ofRows
private theorem box36647_14_gram357_run32_eq : (box36647_14_gram357_run24.bind (run row36647Orientation.signs 8 0xa28686a58652854282303254539743859354534280614385)) = box36647_14_gram357_run32 := by decide +kernel

private def box36647_14_gram357_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram357_run32.bind (run row36647Orientation.signs 4 0xa28686a586528542))).map Grid.toRows)
private def box36647_14_gram357_run40 : Option (Grid 11) := box36647_14_gram357_run40Rows.map Grid.ofRows
private theorem box36647_14_gram357_run40_eq : (box36647_14_gram357_run32.bind (run row36647Orientation.signs 4 0xa28686a586528542)) = box36647_14_gram357_run40 := by decide +kernel

private theorem box36647_14_gram357_run : box36647_14_gram355_right.bind (run row36647Orientation.signs 44 0xa28686a58652854282303254539743859354534280614385539793823270821082a68165986486547083806185a681658754865485a6865485a68065819486549254915485a642a674952165619498649564856486546154) = box36647_14_gram357_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0xa28686a58652854282303254539743859354534280614385539793823270821082a68165986486547083806185a681658754865485a6865485a68065819486549254915485a642a674952165619498649564856486546154 box36647_14_gram357_run0_eq (run_from_eq row36647Orientation.signs 8 28 0xa28686a58652854282303254539743859354534280614385539793823270821082a68165986486547083806185a681658754865485a6865485a68065819486549254915485a642a6 box36647_14_gram357_run8_eq (run_from_eq row36647Orientation.signs 8 20 0xa28686a58652854282303254539743859354534280614385539793823270821082a68165986486547083806185a681658754865485a68654 box36647_14_gram357_run16_eq (run_from_eq row36647Orientation.signs 8 12 0xa28686a58652854282303254539743859354534280614385539793823270821082a6816598648654 box36647_14_gram357_run24_eq (run_from_eq row36647Orientation.signs 8 4 0xa28686a58652854282303254539743859354534280614385 box36647_14_gram357_run32_eq (box36647_14_gram357_run40_eq)))))

def box36647_14_gram357 : Tree 11 := .close 44 0xa28686a58652854282303254539743859354534280614385539793823270821082a68165986486547083806185a681658754865485a6865485a68065819486549254915485a642a674952165619498649564856486546154
private theorem box36647_14_gram357_checked : box36647_14_gram357.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram355_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram357_run (by decide +kernel)

def box36647_14_gram355 : Tree 11 := .split 10 0x85a6865485a6865485a686a49154a46560525041 4 6 (-188337404563329) box36647_14_gram356 box36647_14_gram357
private theorem box36647_14_gram355_checked : box36647_14_gram355.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram354_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram355_run box36647_14_gram355_left_eq box36647_14_gram355_right_eq box36647_14_gram356_checked box36647_14_gram357_checked

private def box36647_14_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram354_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_14_gram358_run0 : Option (Grid 11) := box36647_14_gram358_run0Rows.map Grid.ofRows
private theorem box36647_14_gram358_run0_eq : (box36647_14_gram354_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_14_gram358_run0 := by decide +kernel

private theorem box36647_14_gram358_run : box36647_14_gram354_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_14_gram358_run0 :=
  box36647_14_gram358_run0_eq

private def box36647_14_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram358_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram358_left : Option (Grid 11) := box36647_14_gram358_leftRows.map Grid.ofRows
private theorem box36647_14_gram358_left_eq : splitChild? row36647Orientation.signs box36647_14_gram358_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram358_left := by decide +kernel

private def box36647_14_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram358_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram358_right : Option (Grid 11) := box36647_14_gram358_rightRows.map Grid.ofRows
private theorem box36647_14_gram358_right_eq : splitChild? row36647Orientation.signs box36647_14_gram358_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram358_right := by decide +kernel

private def box36647_14_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram358_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6819461948564915486949564))).map Grid.toRows)
private def box36647_14_gram359_run0 : Option (Grid 11) := box36647_14_gram359_run0Rows.map Grid.ofRows
private theorem box36647_14_gram359_run0_eq : (box36647_14_gram358_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6819461948564915486949564)) = box36647_14_gram359_run0 := by decide +kernel

private def box36647_14_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram359_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_14_gram359_run8 : Option (Grid 11) := box36647_14_gram359_run8Rows.map Grid.ofRows
private theorem box36647_14_gram359_run8_eq : (box36647_14_gram359_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_14_gram359_run8 := by decide +kernel

private theorem box36647_14_gram359_run : box36647_14_gram358_left.bind (run row36647Orientation.signs 15 0x85a6865485a6865485a6865485a6865485a6819461948564915486949564) = box36647_14_gram359_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a6865485a6819461948564915486949564 box36647_14_gram359_run0_eq (box36647_14_gram359_run8_eq)

private def box36647_14_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram359_run8 0 0 5 6 (114367572421611) false).map Grid.toRows)
private def box36647_14_gram359_left : Option (Grid 11) := box36647_14_gram359_leftRows.map Grid.ofRows
private theorem box36647_14_gram359_left_eq : splitChild? row36647Orientation.signs box36647_14_gram359_run8 0 0 5 6 (114367572421611) false = box36647_14_gram359_left := by decide +kernel

private def box36647_14_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram359_run8 0 0 5 6 (114367572421611) true).map Grid.toRows)
private def box36647_14_gram359_right : Option (Grid 11) := box36647_14_gram359_rightRows.map Grid.ofRows
private theorem box36647_14_gram359_right_eq : splitChild? row36647Orientation.signs box36647_14_gram359_run8 0 0 5 6 (114367572421611) true = box36647_14_gram359_right := by decide +kernel

private def box36647_14_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram359_left.bind (run row36647Orientation.signs 8 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a642a6a986a48681658065819498648654925491546052704250614051502185a642a6a465a26521659564856486546154))).map Grid.toRows)
private def box36647_14_gram360_run0 : Option (Grid 11) := box36647_14_gram360_run0Rows.map Grid.ofRows
private theorem box36647_14_gram360_run0_eq : (box36647_14_gram359_left.bind (run row36647Orientation.signs 8 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a642a6a986a48681658065819498648654925491546052704250614051502185a642a6a465a26521659564856486546154)) = box36647_14_gram360_run0 := by decide +kernel

private def box36647_14_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram360_run0.bind (run row36647Orientation.signs 8 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a642a6a986a48681658065819498648654925491546052704250614051502185a6))).map Grid.toRows)
private def box36647_14_gram360_run8 : Option (Grid 11) := box36647_14_gram360_run8Rows.map Grid.ofRows
private theorem box36647_14_gram360_run8_eq : (box36647_14_gram360_run0.bind (run row36647Orientation.signs 8 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a642a6a986a48681658065819498648654925491546052704250614051502185a6)) = box36647_14_gram360_run8 := by decide +kernel

private def box36647_14_gram360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram360_run8.bind (run row36647Orientation.signs 8 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a642a6a986a48681658065819498648654))).map Grid.toRows)
private def box36647_14_gram360_run16 : Option (Grid 11) := box36647_14_gram360_run16Rows.map Grid.ofRows
private theorem box36647_14_gram360_run16_eq : (box36647_14_gram360_run8.bind (run row36647Orientation.signs 8 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a642a6a986a48681658065819498648654)) = box36647_14_gram360_run16 := by decide +kernel

private def box36647_14_gram360_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram360_run16.bind (run row36647Orientation.signs 8 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a6))).map Grid.toRows)
private def box36647_14_gram360_run24 : Option (Grid 11) := box36647_14_gram360_run24Rows.map Grid.ofRows
private theorem box36647_14_gram360_run24_eq : (box36647_14_gram360_run16.bind (run row36647Orientation.signs 8 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a6)) = box36647_14_gram360_run24 := by decide +kernel

private def box36647_14_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram360_run24.bind (run row36647Orientation.signs 8 0x82303254539782a642a6958686549382))).map Grid.toRows)
private def box36647_14_gram360_run32 : Option (Grid 11) := box36647_14_gram360_run32Rows.map Grid.ofRows
private theorem box36647_14_gram360_run32_eq : (box36647_14_gram360_run24.bind (run row36647Orientation.signs 8 0x82303254539782a642a6958686549382)) = box36647_14_gram360_run32 := by decide +kernel

private theorem box36647_14_gram360_run : box36647_14_gram359_left.bind (run row36647Orientation.signs 40 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a642a6a986a48681658065819498648654925491546052704250614051502185a642a6a465a26521659564856486546154) = box36647_14_gram360_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a642a6a986a48681658065819498648654925491546052704250614051502185a642a6a465a26521659564856486546154 box36647_14_gram360_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a642a6a986a48681658065819498648654925491546052704250614051502185a6 box36647_14_gram360_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a642a6a986a48681658065819498648654 box36647_14_gram360_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a6 box36647_14_gram360_run24_eq (box36647_14_gram360_run32_eq))))

def box36647_14_gram360 : Tree 11 := .close 40 0x82303254539782a642a695868654938243823270821043a8a49885a692a682a642a6a986a48681658065819498648654925491546052704250614051502185a642a6a465a26521659564856486546154
private theorem box36647_14_gram360_checked : box36647_14_gram360.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram359_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram360_run (by decide +kernel)

private def box36647_14_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram359_right.bind (run row36647Orientation.signs 8 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a6216561949184508486544081804181208210a49885a682a6a986816580659864865485a68654605250614051502185a6a465a265216586546154))).map Grid.toRows)
private def box36647_14_gram361_run0 : Option (Grid 11) := box36647_14_gram361_run0Rows.map Grid.ofRows
private theorem box36647_14_gram361_run0_eq : (box36647_14_gram359_right.bind (run row36647Orientation.signs 8 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a6216561949184508486544081804181208210a49885a682a6a986816580659864865485a68654605250614051502185a6a465a265216586546154)) = box36647_14_gram361_run0 := by decide +kernel

private def box36647_14_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram361_run0.bind (run row36647Orientation.signs 8 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a6216561949184508486544081804181208210a49885a682a6a986816580659864865485a6865460525061))).map Grid.toRows)
private def box36647_14_gram361_run8 : Option (Grid 11) := box36647_14_gram361_run8Rows.map Grid.ofRows
private theorem box36647_14_gram361_run8_eq : (box36647_14_gram361_run0.bind (run row36647Orientation.signs 8 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a6216561949184508486544081804181208210a49885a682a6a986816580659864865485a6865460525061)) = box36647_14_gram361_run8 := by decide +kernel

private def box36647_14_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram361_run8.bind (run row36647Orientation.signs 8 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a6216561949184508486544081804181208210a49885a682a6a986))).map Grid.toRows)
private def box36647_14_gram361_run16 : Option (Grid 11) := box36647_14_gram361_run16Rows.map Grid.ofRows
private theorem box36647_14_gram361_run16_eq : (box36647_14_gram361_run8.bind (run row36647Orientation.signs 8 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a6216561949184508486544081804181208210a49885a682a6a986)) = box36647_14_gram361_run16 := by decide +kernel

private def box36647_14_gram361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram361_run16.bind (run row36647Orientation.signs 8 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a621656194918450848654))).map Grid.toRows)
private def box36647_14_gram361_run24 : Option (Grid 11) := box36647_14_gram361_run24Rows.map Grid.ofRows
private theorem box36647_14_gram361_run24_eq : (box36647_14_gram361_run16.bind (run row36647Orientation.signs 8 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a621656194918450848654)) = box36647_14_gram361_run24 := by decide +kernel

private def box36647_14_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram361_run24.bind (run row36647Orientation.signs 8 0x42804250821040a8a498a9864085a06580654065a084508486548054605250424081405150218120))).map Grid.toRows)
private def box36647_14_gram361_run32 : Option (Grid 11) := box36647_14_gram361_run32Rows.map Grid.ofRows
private theorem box36647_14_gram361_run32_eq : (box36647_14_gram361_run24.bind (run row36647Orientation.signs 8 0x42804250821040a8a498a9864085a06580654065a084508486548054605250424081405150218120)) = box36647_14_gram361_run32 := by decide +kernel

private def box36647_14_gram361_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram361_run32.bind (run row36647Orientation.signs 8 0x42804250821040a8a498a9864085a06580654065a0845084))).map Grid.toRows)
private def box36647_14_gram361_run40 : Option (Grid 11) := box36647_14_gram361_run40Rows.map Grid.ofRows
private theorem box36647_14_gram361_run40_eq : (box36647_14_gram361_run32.bind (run row36647Orientation.signs 8 0x42804250821040a8a498a9864085a06580654065a0845084)) = box36647_14_gram361_run40 := by decide +kernel

private def box36647_14_gram361_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram361_run40.bind (run row36647Orientation.signs 4 0x42804250821040a8))).map Grid.toRows)
private def box36647_14_gram361_run48 : Option (Grid 11) := box36647_14_gram361_run48Rows.map Grid.ofRows
private theorem box36647_14_gram361_run48_eq : (box36647_14_gram361_run40.bind (run row36647Orientation.signs 4 0x42804250821040a8)) = box36647_14_gram361_run48 := by decide +kernel

private theorem box36647_14_gram361_run : box36647_14_gram359_right.bind (run row36647Orientation.signs 52 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a6216561949184508486544081804181208210a49885a682a6a986816580659864865485a68654605250614051502185a6a465a265216586546154) = box36647_14_gram361_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a6216561949184508486544081804181208210a49885a682a6a986816580659864865485a68654605250614051502185a6a465a265216586546154 box36647_14_gram361_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a6216561949184508486544081804181208210a49885a682a6a986816580659864865485a6865460525061 box36647_14_gram361_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a6216561949184508486544081804181208210a49885a682a6a986 box36647_14_gram361_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a621656194918450848654 box36647_14_gram361_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x42804250821040a8a498a9864085a06580654065a084508486548054605250424081405150218120 box36647_14_gram361_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x42804250821040a8a498a9864085a06580654065a0845084 box36647_14_gram361_run40_eq (box36647_14_gram361_run48_eq))))))

def box36647_14_gram361 : Tree 11 := .close 52 0x42804250821040a8a498a9864085a06580654065a08450848654805460525042408140515021812085a682a642a6216561949184508486544081804181208210a49885a682a6a986816580659864865485a68654605250614051502185a6a465a265216586546154
private theorem box36647_14_gram361_checked : box36647_14_gram361.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram359_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram361_run (by decide +kernel)

def box36647_14_gram359 : Tree 11 := .split 15 0x85a6865485a6865485a6865485a6865485a6819461948564915486949564 5 6 (114367572421611) box36647_14_gram360 box36647_14_gram361
private theorem box36647_14_gram359_checked : box36647_14_gram359.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram358_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram359_run box36647_14_gram359_left_eq box36647_14_gram359_right_eq box36647_14_gram360_checked box36647_14_gram361_checked

private def box36647_14_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram358_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654502185a68654215485a62165819486549154615485a642a686a4619495648564))).map Grid.toRows)
private def box36647_14_gram362_run0 : Option (Grid 11) := box36647_14_gram362_run0Rows.map Grid.ofRows
private theorem box36647_14_gram362_run0_eq : (box36647_14_gram358_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654502185a68654215485a62165819486549154615485a642a686a4619495648564)) = box36647_14_gram362_run0 := by decide +kernel

private def box36647_14_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram362_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654502185a68654215485a6216581948654))).map Grid.toRows)
private def box36647_14_gram362_run8 : Option (Grid 11) := box36647_14_gram362_run8Rows.map Grid.ofRows
private theorem box36647_14_gram362_run8_eq : (box36647_14_gram362_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654502185a68654215485a6216581948654)) = box36647_14_gram362_run8 := by decide +kernel

private def box36647_14_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram362_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_14_gram362_run16 : Option (Grid 11) := box36647_14_gram362_run16Rows.map Grid.ofRows
private theorem box36647_14_gram362_run16_eq : (box36647_14_gram362_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654)) = box36647_14_gram362_run16 := by decide +kernel

private def box36647_14_gram362_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram362_run16.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_14_gram362_run24 : Option (Grid 11) := box36647_14_gram362_run24Rows.map Grid.ofRows
private theorem box36647_14_gram362_run24_eq : (box36647_14_gram362_run16.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_14_gram362_run24 := by decide +kernel

private theorem box36647_14_gram362_run : box36647_14_gram358_right.bind (run row36647Orientation.signs 26 0x85a6865485a6865485a6865485a6865485a68654502185a68654215485a62165819486549154615485a642a686a4619495648564) = box36647_14_gram362_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x85a6865485a6865485a6865485a6865485a68654502185a68654215485a62165819486549154615485a642a686a4619495648564 box36647_14_gram362_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x85a6865485a6865485a6865485a6865485a68654502185a68654215485a6216581948654 box36647_14_gram362_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a6865485a68654 box36647_14_gram362_run16_eq (box36647_14_gram362_run24_eq)))

private def box36647_14_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram362_run24 0 0 5 6 (114367572421611) false).map Grid.toRows)
private def box36647_14_gram362_left : Option (Grid 11) := box36647_14_gram362_leftRows.map Grid.ofRows
private theorem box36647_14_gram362_left_eq : splitChild? row36647Orientation.signs box36647_14_gram362_run24 0 0 5 6 (114367572421611) false = box36647_14_gram362_left := by decide +kernel

private def box36647_14_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram362_run24 0 0 5 6 (114367572421611) true).map Grid.toRows)
private def box36647_14_gram362_right : Option (Grid 11) := box36647_14_gram362_rightRows.map Grid.ofRows
private theorem box36647_14_gram362_right_eq : splitChild? row36647Orientation.signs box36647_14_gram362_run24 0 0 5 6 (114367572421611) true = box36647_14_gram362_right := by decide +kernel

private def box36647_14_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram362_left.bind (run row36647Orientation.signs 8 0x85a2854282303254438282105397806586549382821085a682a6816580658194986486549254915460525061502185a6a26542652165956485648654615461526052))).map Grid.toRows)
private def box36647_14_gram363_run0 : Option (Grid 11) := box36647_14_gram363_run0Rows.map Grid.ofRows
private theorem box36647_14_gram363_run0_eq : (box36647_14_gram362_left.bind (run row36647Orientation.signs 8 0x85a2854282303254438282105397806586549382821085a682a6816580658194986486549254915460525061502185a6a26542652165956485648654615461526052)) = box36647_14_gram363_run0 := by decide +kernel

private def box36647_14_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram363_run0.bind (run row36647Orientation.signs 8 0x85a2854282303254438282105397806586549382821085a682a6816580658194986486549254915460525061502185a6a265))).map Grid.toRows)
private def box36647_14_gram363_run8 : Option (Grid 11) := box36647_14_gram363_run8Rows.map Grid.ofRows
private theorem box36647_14_gram363_run8_eq : (box36647_14_gram363_run0.bind (run row36647Orientation.signs 8 0x85a2854282303254438282105397806586549382821085a682a6816580658194986486549254915460525061502185a6a265)) = box36647_14_gram363_run8 := by decide +kernel

private def box36647_14_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram363_run8.bind (run row36647Orientation.signs 8 0x85a2854282303254438282105397806586549382821085a682a68165806581949864))).map Grid.toRows)
private def box36647_14_gram363_run16 : Option (Grid 11) := box36647_14_gram363_run16Rows.map Grid.ofRows
private theorem box36647_14_gram363_run16_eq : (box36647_14_gram363_run8.bind (run row36647Orientation.signs 8 0x85a2854282303254438282105397806586549382821085a682a68165806581949864)) = box36647_14_gram363_run16 := by decide +kernel

private def box36647_14_gram363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram363_run16.bind (run row36647Orientation.signs 8 0x85a285428230325443828210539780658654))).map Grid.toRows)
private def box36647_14_gram363_run24 : Option (Grid 11) := box36647_14_gram363_run24Rows.map Grid.ofRows
private theorem box36647_14_gram363_run24_eq : (box36647_14_gram363_run16.bind (run row36647Orientation.signs 8 0x85a285428230325443828210539780658654)) = box36647_14_gram363_run24 := by decide +kernel

private def box36647_14_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram363_run24.bind (run row36647Orientation.signs 1 0x85a2))).map Grid.toRows)
private def box36647_14_gram363_run32 : Option (Grid 11) := box36647_14_gram363_run32Rows.map Grid.ofRows
private theorem box36647_14_gram363_run32_eq : (box36647_14_gram363_run24.bind (run row36647Orientation.signs 1 0x85a2)) = box36647_14_gram363_run32 := by decide +kernel

private theorem box36647_14_gram363_run : box36647_14_gram362_left.bind (run row36647Orientation.signs 33 0x85a2854282303254438282105397806586549382821085a682a6816580658194986486549254915460525061502185a6a26542652165956485648654615461526052) = box36647_14_gram363_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x85a2854282303254438282105397806586549382821085a682a6816580658194986486549254915460525061502185a6a26542652165956485648654615461526052 box36647_14_gram363_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x85a2854282303254438282105397806586549382821085a682a6816580658194986486549254915460525061502185a6a265 box36647_14_gram363_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x85a2854282303254438282105397806586549382821085a682a68165806581949864 box36647_14_gram363_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x85a285428230325443828210539780658654 box36647_14_gram363_run24_eq (box36647_14_gram363_run32_eq))))

def box36647_14_gram363 : Tree 11 := .close 33 0x85a2854282303254438282105397806586549382821085a682a6816580658194986486549254915460525061502185a6a26542652165956485648654615461526052
private theorem box36647_14_gram363_checked : box36647_14_gram363.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram362_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram363_run (by decide +kernel)

private def box36647_14_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram362_right.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a680658654708393826052874250613270821085a692a682a681a68065a964986486549254706260525061502185a67495a465a2654265216595648654615461526052))).map Grid.toRows)
private def box36647_14_gram364_run0 : Option (Grid 11) := box36647_14_gram364_run0Rows.map Grid.ofRows
private theorem box36647_14_gram364_run0_eq : (box36647_14_gram362_right.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a680658654708393826052874250613270821085a692a682a681a68065a964986486549254706260525061502185a67495a465a2654265216595648654615461526052)) = box36647_14_gram364_run0 := by decide +kernel

private def box36647_14_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram364_run0.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a680658654708393826052874250613270821085a692a682a681a68065a964986486549254706260525061502185a67495a465))).map Grid.toRows)
private def box36647_14_gram364_run8 : Option (Grid 11) := box36647_14_gram364_run8Rows.map Grid.ofRows
private theorem box36647_14_gram364_run8_eq : (box36647_14_gram364_run0.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a680658654708393826052874250613270821085a692a682a681a68065a964986486549254706260525061502185a67495a465)) = box36647_14_gram364_run8 := by decide +kernel

private def box36647_14_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram364_run8.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a680658654708393826052874250613270821085a692a682a681a68065a96498648654))).map Grid.toRows)
private def box36647_14_gram364_run16 : Option (Grid 11) := box36647_14_gram364_run16Rows.map Grid.ofRows
private theorem box36647_14_gram364_run16_eq : (box36647_14_gram364_run8.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a680658654708393826052874250613270821085a692a682a681a68065a96498648654)) = box36647_14_gram364_run16 := by decide +kernel

private def box36647_14_gram364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram364_run16.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a6806586547083938260528742506132708210))).map Grid.toRows)
private def box36647_14_gram364_run24 : Option (Grid 11) := box36647_14_gram364_run24Rows.map Grid.ofRows
private theorem box36647_14_gram364_run24_eq : (box36647_14_gram364_run16.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a6806586547083938260528742506132708210)) = box36647_14_gram364_run24 := by decide +kernel

private def box36647_14_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram364_run24.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a68065))).map Grid.toRows)
private def box36647_14_gram364_run32 : Option (Grid 11) := box36647_14_gram364_run32Rows.map Grid.ofRows
private theorem box36647_14_gram364_run32_eq : (box36647_14_gram364_run24.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a68065)) = box36647_14_gram364_run32 := by decide +kernel

private def box36647_14_gram364_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram364_run32.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a6865432544382327082303120539785a68654935432547083))).map Grid.toRows)
private def box36647_14_gram364_run40 : Option (Grid 11) := box36647_14_gram364_run40Rows.map Grid.ofRows
private theorem box36647_14_gram364_run40_eq : (box36647_14_gram364_run32.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a6865432544382327082303120539785a68654935432547083)) = box36647_14_gram364_run40 := by decide +kernel

private def box36647_14_gram364_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram364_run40.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a68654325443823270))).map Grid.toRows)
private def box36647_14_gram364_run48 : Option (Grid 11) := box36647_14_gram364_run48Rows.map Grid.ofRows
private theorem box36647_14_gram364_run48_eq : (box36647_14_gram364_run40.bind (run row36647Orientation.signs 8 0xa68286528230321085a682a68654325443823270)) = box36647_14_gram364_run48 := by decide +kernel

private def box36647_14_gram364_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram364_run48.bind (run row36647Orientation.signs 2 0xa6828652))).map Grid.toRows)
private def box36647_14_gram364_run56 : Option (Grid 11) := box36647_14_gram364_run56Rows.map Grid.ofRows
private theorem box36647_14_gram364_run56_eq : (box36647_14_gram364_run48.bind (run row36647Orientation.signs 2 0xa6828652)) = box36647_14_gram364_run56 := by decide +kernel

private theorem box36647_14_gram364_run : box36647_14_gram362_right.bind (run row36647Orientation.signs 58 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a680658654708393826052874250613270821085a692a682a681a68065a964986486549254706260525061502185a67495a465a2654265216595648654615461526052) = box36647_14_gram364_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a680658654708393826052874250613270821085a692a682a681a68065a964986486549254706260525061502185a67495a465a2654265216595648654615461526052 box36647_14_gram364_run0_eq (run_from_eq row36647Orientation.signs 8 42 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a680658654708393826052874250613270821085a692a682a681a68065a964986486549254706260525061502185a67495a465 box36647_14_gram364_run8_eq (run_from_eq row36647Orientation.signs 8 34 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a680658654708393826052874250613270821085a692a682a681a68065a96498648654 box36647_14_gram364_run16_eq (run_from_eq row36647Orientation.signs 8 26 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a6806586547083938260528742506132708210 box36647_14_gram364_run24_eq (run_from_eq row36647Orientation.signs 8 18 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a68065 box36647_14_gram364_run32_eq (run_from_eq row36647Orientation.signs 8 10 0xa68286528230321085a682a6865432544382327082303120539785a68654935432547083 box36647_14_gram364_run40_eq (run_from_eq row36647Orientation.signs 8 2 0xa68286528230321085a682a68654325443823270 box36647_14_gram364_run48_eq (box36647_14_gram364_run56_eq)))))))

def box36647_14_gram364 : Tree 11 := .close 58 0xa68286528230321085a682a6865432544382327082303120539785a686549354325470834382874232708210539785a682a680658654708393826052874250613270821085a692a682a681a68065a964986486549254706260525061502185a67495a465a2654265216595648654615461526052
private theorem box36647_14_gram364_checked : box36647_14_gram364.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram362_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram364_run (by decide +kernel)

def box36647_14_gram362 : Tree 11 := .split 26 0x85a6865485a6865485a6865485a6865485a68654502185a68654215485a62165819486549154615485a642a686a4619495648564 5 6 (114367572421611) box36647_14_gram363 box36647_14_gram364
private theorem box36647_14_gram362_checked : box36647_14_gram362.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram358_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram362_run box36647_14_gram362_left_eq box36647_14_gram362_right_eq box36647_14_gram363_checked box36647_14_gram364_checked

def box36647_14_gram358 : Tree 11 := .split 1 0x4251 4 6 (-188337404563329) box36647_14_gram359 box36647_14_gram362
private theorem box36647_14_gram358_checked : box36647_14_gram358.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram354_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram358_run box36647_14_gram358_left_eq box36647_14_gram358_right_eq box36647_14_gram359_checked box36647_14_gram362_checked

def box36647_14_gram354 : Tree 11 := .split 6 0x21a66194915443a8a465a265 4 5 (15741129565987) box36647_14_gram355 box36647_14_gram358
theorem box36647_14_gram354_checked : box36647_14_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram353_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram354_run box36647_14_gram354_left_eq box36647_14_gram354_right_eq box36647_14_gram355_checked box36647_14_gram358_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
