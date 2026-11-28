module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram217_left.bind (run row36647Orientation.signs 3 0x42a69154a451))).map Grid.toRows)
private def box36647_9_gram218_run0 : Option (Grid 11) := box36647_9_gram218_run0Rows.map Grid.ofRows
private theorem box36647_9_gram218_run0_eq : (box36647_9_gram217_left.bind (run row36647Orientation.signs 3 0x42a69154a451)) = box36647_9_gram218_run0 := by decide +kernel

private theorem box36647_9_gram218_run : box36647_9_gram217_left.bind (run row36647Orientation.signs 3 0x42a69154a451) = box36647_9_gram218_run0 :=
  box36647_9_gram218_run0_eq

private def box36647_9_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram218_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram218_left : Option (Grid 11) := box36647_9_gram218_leftRows.map Grid.ofRows
private theorem box36647_9_gram218_left_eq : splitChild? row36647Orientation.signs box36647_9_gram218_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram218_left := by decide +kernel

private def box36647_9_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram218_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram218_right : Option (Grid 11) := box36647_9_gram218_rightRows.map Grid.ofRows
private theorem box36647_9_gram218_right_eq : splitChild? row36647Orientation.signs box36647_9_gram218_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram218_right := by decide +kernel

private def box36647_9_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram218_left.bind (run row36647Orientation.signs 2 0x86946194))).map Grid.toRows)
private def box36647_9_gram219_run0 : Option (Grid 11) := box36647_9_gram219_run0Rows.map Grid.ofRows
private theorem box36647_9_gram219_run0_eq : (box36647_9_gram218_left.bind (run row36647Orientation.signs 2 0x86946194)) = box36647_9_gram219_run0 := by decide +kernel

private theorem box36647_9_gram219_run : box36647_9_gram218_left.bind (run row36647Orientation.signs 2 0x86946194) = box36647_9_gram219_run0 :=
  box36647_9_gram219_run0_eq

private def box36647_9_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram219_run0 0 0 5 6 (135645544046627) false).map Grid.toRows)
private def box36647_9_gram219_left : Option (Grid 11) := box36647_9_gram219_leftRows.map Grid.ofRows
private theorem box36647_9_gram219_left_eq : splitChild? row36647Orientation.signs box36647_9_gram219_run0 0 0 5 6 (135645544046627) false = box36647_9_gram219_left := by decide +kernel

private def box36647_9_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram219_run0 0 0 5 6 (135645544046627) true).map Grid.toRows)
private def box36647_9_gram219_right : Option (Grid 11) := box36647_9_gram219_rightRows.map Grid.ofRows
private theorem box36647_9_gram219_right_eq : splitChild? row36647Orientation.signs box36647_9_gram219_run0 0 0 5 6 (135645544046627) true = box36647_9_gram219_right := by decide +kernel

private def box36647_9_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram219_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686546052506185a686a461949154615221a6a465a2659564))).map Grid.toRows)
private def box36647_9_gram220_run0 : Option (Grid 11) := box36647_9_gram220_run0Rows.map Grid.ofRows
private theorem box36647_9_gram220_run0_eq : (box36647_9_gram219_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686546052506185a686a461949154615221a6a465a2659564)) = box36647_9_gram220_run0 := by decide +kernel

private def box36647_9_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram220_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686546052506185a6))).map Grid.toRows)
private def box36647_9_gram220_run8 : Option (Grid 11) := box36647_9_gram220_run8Rows.map Grid.ofRows
private theorem box36647_9_gram220_run8_eq : (box36647_9_gram220_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686546052506185a6)) = box36647_9_gram220_run8 := by decide +kernel

private def box36647_9_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram220_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_9_gram220_run16 : Option (Grid 11) := box36647_9_gram220_run16Rows.map Grid.ofRows
private theorem box36647_9_gram220_run16_eq : (box36647_9_gram220_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_9_gram220_run16 := by decide +kernel

private theorem box36647_9_gram220_run : box36647_9_gram219_left.bind (run row36647Orientation.signs 23 0x85a6865485a6865485a6865485a6865485a6865485a686546052506185a686a461949154615221a6a465a2659564) = box36647_9_gram220_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a6865485a6865485a6865485a6865485a6865485a686546052506185a686a461949154615221a6a465a2659564 box36647_9_gram220_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a6865485a6865485a686546052506185a6 box36647_9_gram220_run8_eq (box36647_9_gram220_run16_eq))

private def box36647_9_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram220_run16 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram220_left : Option (Grid 11) := box36647_9_gram220_leftRows.map Grid.ofRows
private theorem box36647_9_gram220_left_eq : splitChild? row36647Orientation.signs box36647_9_gram220_run16 0 0 4 5 (9903862959273) false = box36647_9_gram220_left := by decide +kernel

private def box36647_9_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram220_run16 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram220_right : Option (Grid 11) := box36647_9_gram220_rightRows.map Grid.ofRows
private theorem box36647_9_gram220_right_eq : splitChild? row36647Orientation.signs box36647_9_gram220_run16 0 0 4 5 (9903862959273) true = box36647_9_gram220_right := by decide +kernel

private def box36647_9_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram220_left.bind (run row36647Orientation.signs 8 0x32a1a38132803180816082a680658654815460528542821085a682a6508642658065819486549154815460525041))).map Grid.toRows)
private def box36647_9_gram221_run0 : Option (Grid 11) := box36647_9_gram221_run0Rows.map Grid.ofRows
private theorem box36647_9_gram221_run0_eq : (box36647_9_gram220_left.bind (run row36647Orientation.signs 8 0x32a1a38132803180816082a680658654815460528542821085a682a6508642658065819486549154815460525041)) = box36647_9_gram221_run0 := by decide +kernel

private def box36647_9_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram221_run0.bind (run row36647Orientation.signs 8 0x32a1a38132803180816082a680658654815460528542821085a682a65086))).map Grid.toRows)
private def box36647_9_gram221_run8 : Option (Grid 11) := box36647_9_gram221_run8Rows.map Grid.ofRows
private theorem box36647_9_gram221_run8_eq : (box36647_9_gram221_run0.bind (run row36647Orientation.signs 8 0x32a1a38132803180816082a680658654815460528542821085a682a65086)) = box36647_9_gram221_run8 := by decide +kernel

private def box36647_9_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram221_run8.bind (run row36647Orientation.signs 7 0x32a1a38132803180816082a68065))).map Grid.toRows)
private def box36647_9_gram221_run16 : Option (Grid 11) := box36647_9_gram221_run16Rows.map Grid.ofRows
private theorem box36647_9_gram221_run16_eq : (box36647_9_gram221_run8.bind (run row36647Orientation.signs 7 0x32a1a38132803180816082a68065)) = box36647_9_gram221_run16 := by decide +kernel

private theorem box36647_9_gram221_run : box36647_9_gram220_left.bind (run row36647Orientation.signs 23 0x32a1a38132803180816082a680658654815460528542821085a682a6508642658065819486549154815460525041) = box36647_9_gram221_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x32a1a38132803180816082a680658654815460528542821085a682a6508642658065819486549154815460525041 box36647_9_gram221_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x32a1a38132803180816082a680658654815460528542821085a682a65086 box36647_9_gram221_run8_eq (box36647_9_gram221_run16_eq))

def box36647_9_gram221 : Tree 11 := .close 23 0x32a1a38132803180816082a680658654815460528542821085a682a6508642658065819486549154815460525041
private theorem box36647_9_gram221_checked : box36647_9_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram220_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram221_run (by decide +kernel)

private theorem box36647_9_gram222_run : box36647_9_gram220_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram220_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram220_right

private def box36647_9_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram220_right 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram222_left : Option (Grid 11) := box36647_9_gram222_leftRows.map Grid.ofRows
private theorem box36647_9_gram222_left_eq : splitChild? row36647Orientation.signs box36647_9_gram220_right 0 0 4 6 (-185942216481570) false = box36647_9_gram222_left := by decide +kernel

private def box36647_9_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram220_right 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram222_right : Option (Grid 11) := box36647_9_gram222_rightRows.map Grid.ofRows
private theorem box36647_9_gram222_right_eq : splitChild? row36647Orientation.signs box36647_9_gram220_right 0 0 4 6 (-185942216481570) true = box36647_9_gram222_right := by decide +kernel

private def box36647_9_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram222_left.bind (run row36647Orientation.signs 8 0x50424081812082a650868165216580658194865491546052506185a64265869461949564))).map Grid.toRows)
private def box36647_9_gram223_run0 : Option (Grid 11) := box36647_9_gram223_run0Rows.map Grid.ofRows
private theorem box36647_9_gram223_run0_eq : (box36647_9_gram222_left.bind (run row36647Orientation.signs 8 0x50424081812082a650868165216580658194865491546052506185a64265869461949564)) = box36647_9_gram223_run0 := by decide +kernel

private def box36647_9_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram223_run0.bind (run row36647Orientation.signs 8 0x50424081812082a6508681652165806581948654))).map Grid.toRows)
private def box36647_9_gram223_run8 : Option (Grid 11) := box36647_9_gram223_run8Rows.map Grid.ofRows
private theorem box36647_9_gram223_run8_eq : (box36647_9_gram223_run0.bind (run row36647Orientation.signs 8 0x50424081812082a6508681652165806581948654)) = box36647_9_gram223_run8 := by decide +kernel

private def box36647_9_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram223_run8.bind (run row36647Orientation.signs 2 0x50424081))).map Grid.toRows)
private def box36647_9_gram223_run16 : Option (Grid 11) := box36647_9_gram223_run16Rows.map Grid.ofRows
private theorem box36647_9_gram223_run16_eq : (box36647_9_gram223_run8.bind (run row36647Orientation.signs 2 0x50424081)) = box36647_9_gram223_run16 := by decide +kernel

private theorem box36647_9_gram223_run : box36647_9_gram222_left.bind (run row36647Orientation.signs 18 0x50424081812082a650868165216580658194865491546052506185a64265869461949564) = box36647_9_gram223_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x50424081812082a650868165216580658194865491546052506185a64265869461949564 box36647_9_gram223_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x50424081812082a6508681652165806581948654 box36647_9_gram223_run8_eq (box36647_9_gram223_run16_eq))

def box36647_9_gram223 : Tree 11 := .close 18 0x50424081812082a650868165216580658194865491546052506185a64265869461949564
private theorem box36647_9_gram223_checked : box36647_9_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram222_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram223_run (by decide +kernel)

private def box36647_9_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram222_right.bind (run row36647Orientation.signs 8 0x821082a681a6806586546154605250212180821085a682a65086a1658165216580658194619491648654))).map Grid.toRows)
private def box36647_9_gram224_run0 : Option (Grid 11) := box36647_9_gram224_run0Rows.map Grid.ofRows
private theorem box36647_9_gram224_run0_eq : (box36647_9_gram222_right.bind (run row36647Orientation.signs 8 0x821082a681a6806586546154605250212180821085a682a65086a1658165216580658194619491648654)) = box36647_9_gram224_run0 := by decide +kernel

private def box36647_9_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram224_run0.bind (run row36647Orientation.signs 8 0x821082a681a6806586546154605250212180821085a682a65086))).map Grid.toRows)
private def box36647_9_gram224_run8 : Option (Grid 11) := box36647_9_gram224_run8Rows.map Grid.ofRows
private theorem box36647_9_gram224_run8_eq : (box36647_9_gram224_run0.bind (run row36647Orientation.signs 8 0x821082a681a6806586546154605250212180821085a682a65086)) = box36647_9_gram224_run8 := by decide +kernel

private def box36647_9_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram224_run8.bind (run row36647Orientation.signs 5 0x821082a681a680658654))).map Grid.toRows)
private def box36647_9_gram224_run16 : Option (Grid 11) := box36647_9_gram224_run16Rows.map Grid.ofRows
private theorem box36647_9_gram224_run16_eq : (box36647_9_gram224_run8.bind (run row36647Orientation.signs 5 0x821082a681a680658654)) = box36647_9_gram224_run16 := by decide +kernel

private theorem box36647_9_gram224_run : box36647_9_gram222_right.bind (run row36647Orientation.signs 21 0x821082a681a6806586546154605250212180821085a682a65086a1658165216580658194619491648654) = box36647_9_gram224_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x821082a681a6806586546154605250212180821085a682a65086a1658165216580658194619491648654 box36647_9_gram224_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x821082a681a6806586546154605250212180821085a682a65086 box36647_9_gram224_run8_eq (box36647_9_gram224_run16_eq))

def box36647_9_gram224 : Tree 11 := .close 21 0x821082a681a6806586546154605250212180821085a682a65086a1658165216580658194619491648654
private theorem box36647_9_gram224_checked : box36647_9_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram222_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram224_run (by decide +kernel)

def box36647_9_gram222 : Tree 11 := .split 0 0x0 4 6 (-185942216481570) box36647_9_gram223 box36647_9_gram224
private theorem box36647_9_gram222_checked : box36647_9_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram220_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram222_run box36647_9_gram222_left_eq box36647_9_gram222_right_eq box36647_9_gram223_checked box36647_9_gram224_checked

def box36647_9_gram220 : Tree 11 := .split 23 0x85a6865485a6865485a6865485a6865485a6865485a686546052506185a686a461949154615221a6a465a2659564 4 5 (9903862959273) box36647_9_gram221 box36647_9_gram222
private theorem box36647_9_gram220_checked : box36647_9_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram219_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram220_run box36647_9_gram220_left_eq box36647_9_gram220_right_eq box36647_9_gram221_checked box36647_9_gram222_checked

private def box36647_9_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram219_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a4a465a2655062))).map Grid.toRows)
private def box36647_9_gram225_run0 : Option (Grid 11) := box36647_9_gram225_run0Rows.map Grid.ofRows
private theorem box36647_9_gram225_run0_eq : (box36647_9_gram219_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a4a465a2655062)) = box36647_9_gram225_run0 := by decide +kernel

private def box36647_9_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram225_run0.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6))).map Grid.toRows)
private def box36647_9_gram225_run8 : Option (Grid 11) := box36647_9_gram225_run8Rows.map Grid.ofRows
private theorem box36647_9_gram225_run8_eq : (box36647_9_gram225_run0.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6)) = box36647_9_gram225_run8 := by decide +kernel

private theorem box36647_9_gram225_run : box36647_9_gram219_right.bind (run row36647Orientation.signs 13 0x85a6865485a6865485a6865485a6865485a686a4a465a2655062) = box36647_9_gram225_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a6865485a6865485a6865485a6865485a686a4a465a2655062 box36647_9_gram225_run0_eq (box36647_9_gram225_run8_eq)

private def box36647_9_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram225_run8 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram225_left : Option (Grid 11) := box36647_9_gram225_leftRows.map Grid.ofRows
private theorem box36647_9_gram225_left_eq : splitChild? row36647Orientation.signs box36647_9_gram225_run8 0 0 4 5 (9903862959273) false = box36647_9_gram225_left := by decide +kernel

private def box36647_9_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram225_run8 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram225_right : Option (Grid 11) := box36647_9_gram225_rightRows.map Grid.ofRows
private theorem box36647_9_gram225_right_eq : splitChild? row36647Orientation.signs box36647_9_gram225_run8 0 0 4 5 (9903862959273) true = box36647_9_gram225_right := by decide +kernel

private def box36647_9_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram225_left.bind (run row36647Orientation.signs 8 0x86a586a285a286528542821085a62165806581948654825491548154615260528542821085a682a621a65086426580656194956486549154815460525041))).map Grid.toRows)
private def box36647_9_gram226_run0 : Option (Grid 11) := box36647_9_gram226_run0Rows.map Grid.ofRows
private theorem box36647_9_gram226_run0_eq : (box36647_9_gram225_left.bind (run row36647Orientation.signs 8 0x86a586a285a286528542821085a62165806581948654825491548154615260528542821085a682a621a65086426580656194956486549154815460525041)) = box36647_9_gram226_run0 := by decide +kernel

private def box36647_9_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram226_run0.bind (run row36647Orientation.signs 8 0x86a586a285a286528542821085a62165806581948654825491548154615260528542821085a682a621a650864265))).map Grid.toRows)
private def box36647_9_gram226_run8 : Option (Grid 11) := box36647_9_gram226_run8Rows.map Grid.ofRows
private theorem box36647_9_gram226_run8_eq : (box36647_9_gram226_run0.bind (run row36647Orientation.signs 8 0x86a586a285a286528542821085a62165806581948654825491548154615260528542821085a682a621a650864265)) = box36647_9_gram226_run8 := by decide +kernel

private def box36647_9_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram226_run8.bind (run row36647Orientation.signs 8 0x86a586a285a286528542821085a621658065819486548254915481546152))).map Grid.toRows)
private def box36647_9_gram226_run16 : Option (Grid 11) := box36647_9_gram226_run16Rows.map Grid.ofRows
private theorem box36647_9_gram226_run16_eq : (box36647_9_gram226_run8.bind (run row36647Orientation.signs 8 0x86a586a285a286528542821085a621658065819486548254915481546152)) = box36647_9_gram226_run16 := by decide +kernel

private def box36647_9_gram226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram226_run16.bind (run row36647Orientation.signs 7 0x86a586a285a286528542821085a6))).map Grid.toRows)
private def box36647_9_gram226_run24 : Option (Grid 11) := box36647_9_gram226_run24Rows.map Grid.ofRows
private theorem box36647_9_gram226_run24_eq : (box36647_9_gram226_run16.bind (run row36647Orientation.signs 7 0x86a586a285a286528542821085a6)) = box36647_9_gram226_run24 := by decide +kernel

private theorem box36647_9_gram226_run : box36647_9_gram225_left.bind (run row36647Orientation.signs 31 0x86a586a285a286528542821085a62165806581948654825491548154615260528542821085a682a621a65086426580656194956486549154815460525041) = box36647_9_gram226_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x86a586a285a286528542821085a62165806581948654825491548154615260528542821085a682a621a65086426580656194956486549154815460525041 box36647_9_gram226_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x86a586a285a286528542821085a62165806581948654825491548154615260528542821085a682a621a650864265 box36647_9_gram226_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x86a586a285a286528542821085a621658065819486548254915481546152 box36647_9_gram226_run16_eq (box36647_9_gram226_run24_eq)))

def box36647_9_gram226 : Tree 11 := .close 31 0x86a586a285a286528542821085a62165806581948654825491548154615260528542821085a682a621a65086426580656194956486549154815460525041
private theorem box36647_9_gram226_checked : box36647_9_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram225_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram226_run (by decide +kernel)

private def box36647_9_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram225_right.bind (run row36647Orientation.signs 5 0x615221a6619491549564))).map Grid.toRows)
private def box36647_9_gram227_run0 : Option (Grid 11) := box36647_9_gram227_run0Rows.map Grid.ofRows
private theorem box36647_9_gram227_run0_eq : (box36647_9_gram225_right.bind (run row36647Orientation.signs 5 0x615221a6619491549564)) = box36647_9_gram227_run0 := by decide +kernel

private theorem box36647_9_gram227_run : box36647_9_gram225_right.bind (run row36647Orientation.signs 5 0x615221a6619491549564) = box36647_9_gram227_run0 :=
  box36647_9_gram227_run0_eq

private def box36647_9_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram227_run0 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram227_left : Option (Grid 11) := box36647_9_gram227_leftRows.map Grid.ofRows
private theorem box36647_9_gram227_left_eq : splitChild? row36647Orientation.signs box36647_9_gram227_run0 0 0 4 6 (-185942216481570) false = box36647_9_gram227_left := by decide +kernel

private def box36647_9_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram227_run0 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram227_right : Option (Grid 11) := box36647_9_gram227_rightRows.map Grid.ofRows
private theorem box36647_9_gram227_right_eq : splitChild? row36647Orientation.signs box36647_9_gram227_run0 0 0 4 6 (-185942216481570) true = box36647_9_gram227_right := by decide +kernel

private def box36647_9_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram227_left.bind (run row36647Orientation.signs 8 0x105450424081812082108065865482546052506185a682a681a68194619486549154615285a642652165869461949564))).map Grid.toRows)
private def box36647_9_gram228_run0 : Option (Grid 11) := box36647_9_gram228_run0Rows.map Grid.ofRows
private theorem box36647_9_gram228_run0_eq : (box36647_9_gram227_left.bind (run row36647Orientation.signs 8 0x105450424081812082108065865482546052506185a682a681a68194619486549154615285a642652165869461949564)) = box36647_9_gram228_run0 := by decide +kernel

private def box36647_9_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram228_run0.bind (run row36647Orientation.signs 8 0x105450424081812082108065865482546052506185a682a681a6819461948654))).map Grid.toRows)
private def box36647_9_gram228_run8 : Option (Grid 11) := box36647_9_gram228_run8Rows.map Grid.ofRows
private theorem box36647_9_gram228_run8_eq : (box36647_9_gram228_run0.bind (run row36647Orientation.signs 8 0x105450424081812082108065865482546052506185a682a681a6819461948654)) = box36647_9_gram228_run8 := by decide +kernel

private def box36647_9_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram228_run8.bind (run row36647Orientation.signs 8 0x10545042408181208210806586548254))).map Grid.toRows)
private def box36647_9_gram228_run16 : Option (Grid 11) := box36647_9_gram228_run16Rows.map Grid.ofRows
private theorem box36647_9_gram228_run16_eq : (box36647_9_gram228_run8.bind (run row36647Orientation.signs 8 0x10545042408181208210806586548254)) = box36647_9_gram228_run16 := by decide +kernel

private theorem box36647_9_gram228_run : box36647_9_gram227_left.bind (run row36647Orientation.signs 24 0x105450424081812082108065865482546052506185a682a681a68194619486549154615285a642652165869461949564) = box36647_9_gram228_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x105450424081812082108065865482546052506185a682a681a68194619486549154615285a642652165869461949564 box36647_9_gram228_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x105450424081812082108065865482546052506185a682a681a6819461948654 box36647_9_gram228_run8_eq (box36647_9_gram228_run16_eq))

def box36647_9_gram228 : Tree 11 := .close 24 0x105450424081812082108065865482546052506185a682a681a68194619486549154615285a642652165869461949564
private theorem box36647_9_gram228_checked : box36647_9_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram227_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram228_run (by decide +kernel)

private def box36647_9_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram227_right.bind (run row36647Orientation.signs 8 0x8073874270424081806181208210816521658065819461948654825491546052506185a682a674954265619495648654))).map Grid.toRows)
private def box36647_9_gram229_run0 : Option (Grid 11) := box36647_9_gram229_run0Rows.map Grid.ofRows
private theorem box36647_9_gram229_run0_eq : (box36647_9_gram227_right.bind (run row36647Orientation.signs 8 0x8073874270424081806181208210816521658065819461948654825491546052506185a682a674954265619495648654)) = box36647_9_gram229_run0 := by decide +kernel

private def box36647_9_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram229_run0.bind (run row36647Orientation.signs 8 0x8073874270424081806181208210816521658065819461948654825491546052))).map Grid.toRows)
private def box36647_9_gram229_run8 : Option (Grid 11) := box36647_9_gram229_run8Rows.map Grid.ofRows
private theorem box36647_9_gram229_run8_eq : (box36647_9_gram229_run0.bind (run row36647Orientation.signs 8 0x8073874270424081806181208210816521658065819461948654825491546052)) = box36647_9_gram229_run8 := by decide +kernel

private def box36647_9_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram229_run8.bind (run row36647Orientation.signs 8 0x80738742704240818061812082108165))).map Grid.toRows)
private def box36647_9_gram229_run16 : Option (Grid 11) := box36647_9_gram229_run16Rows.map Grid.ofRows
private theorem box36647_9_gram229_run16_eq : (box36647_9_gram229_run8.bind (run row36647Orientation.signs 8 0x80738742704240818061812082108165)) = box36647_9_gram229_run16 := by decide +kernel

private theorem box36647_9_gram229_run : box36647_9_gram227_right.bind (run row36647Orientation.signs 24 0x8073874270424081806181208210816521658065819461948654825491546052506185a682a674954265619495648654) = box36647_9_gram229_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x8073874270424081806181208210816521658065819461948654825491546052506185a682a674954265619495648654 box36647_9_gram229_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x8073874270424081806181208210816521658065819461948654825491546052 box36647_9_gram229_run8_eq (box36647_9_gram229_run16_eq))

def box36647_9_gram229 : Tree 11 := .close 24 0x8073874270424081806181208210816521658065819461948654825491546052506185a682a674954265619495648654
private theorem box36647_9_gram229_checked : box36647_9_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram227_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram229_run (by decide +kernel)

def box36647_9_gram227 : Tree 11 := .split 5 0x615221a6619491549564 4 6 (-185942216481570) box36647_9_gram228 box36647_9_gram229
private theorem box36647_9_gram227_checked : box36647_9_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram225_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram227_run box36647_9_gram227_left_eq box36647_9_gram227_right_eq box36647_9_gram228_checked box36647_9_gram229_checked

def box36647_9_gram225 : Tree 11 := .split 13 0x85a6865485a6865485a6865485a6865485a686a4a465a2655062 4 5 (9903862959273) box36647_9_gram226 box36647_9_gram227
private theorem box36647_9_gram225_checked : box36647_9_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram219_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram225_run box36647_9_gram225_left_eq box36647_9_gram225_right_eq box36647_9_gram226_checked box36647_9_gram227_checked

def box36647_9_gram219 : Tree 11 := .split 2 0x86946194 5 6 (135645544046627) box36647_9_gram220 box36647_9_gram225
private theorem box36647_9_gram219_checked : box36647_9_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram218_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram219_run box36647_9_gram219_left_eq box36647_9_gram219_right_eq box36647_9_gram220_checked box36647_9_gram225_checked

private def box36647_9_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram218_right.bind (run row36647Orientation.signs 8 0x6152a05250612165615243a821a6a4656194))).map Grid.toRows)
private def box36647_9_gram230_run0 : Option (Grid 11) := box36647_9_gram230_run0Rows.map Grid.ofRows
private theorem box36647_9_gram230_run0_eq : (box36647_9_gram218_right.bind (run row36647Orientation.signs 8 0x6152a05250612165615243a821a6a4656194)) = box36647_9_gram230_run0 := by decide +kernel

private def box36647_9_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram230_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_9_gram230_run8 : Option (Grid 11) := box36647_9_gram230_run8Rows.map Grid.ofRows
private theorem box36647_9_gram230_run8_eq : (box36647_9_gram230_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_9_gram230_run8 := by decide +kernel

private theorem box36647_9_gram230_run : box36647_9_gram218_right.bind (run row36647Orientation.signs 9 0x6152a05250612165615243a821a6a4656194) = box36647_9_gram230_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6152a05250612165615243a821a6a4656194 box36647_9_gram230_run0_eq (box36647_9_gram230_run8_eq)

private def box36647_9_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram230_run8 0 0 4 6 (-160793880264100) false).map Grid.toRows)
private def box36647_9_gram230_left : Option (Grid 11) := box36647_9_gram230_leftRows.map Grid.ofRows
private theorem box36647_9_gram230_left_eq : splitChild? row36647Orientation.signs box36647_9_gram230_run8 0 0 4 6 (-160793880264100) false = box36647_9_gram230_left := by decide +kernel

private def box36647_9_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram230_run8 0 0 4 6 (-160793880264100) true).map Grid.toRows)
private def box36647_9_gram230_right : Option (Grid 11) := box36647_9_gram230_rightRows.map Grid.ofRows
private theorem box36647_9_gram230_right_eq : splitChild? row36647Orientation.signs box36647_9_gram230_run8 0 0 4 6 (-160793880264100) true = box36647_9_gram230_right := by decide +kernel

private def box36647_9_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram230_left.bind (run row36647Orientation.signs 6 0x85a686a4a465869461949164))).map Grid.toRows)
private def box36647_9_gram231_run0 : Option (Grid 11) := box36647_9_gram231_run0Rows.map Grid.ofRows
private theorem box36647_9_gram231_run0_eq : (box36647_9_gram230_left.bind (run row36647Orientation.signs 6 0x85a686a4a465869461949164)) = box36647_9_gram231_run0 := by decide +kernel

private theorem box36647_9_gram231_run : box36647_9_gram230_left.bind (run row36647Orientation.signs 6 0x85a686a4a465869461949164) = box36647_9_gram231_run0 :=
  box36647_9_gram231_run0_eq

private def box36647_9_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram231_run0 0 0 5 6 (135645544046627) false).map Grid.toRows)
private def box36647_9_gram231_left : Option (Grid 11) := box36647_9_gram231_leftRows.map Grid.ofRows
private theorem box36647_9_gram231_left_eq : splitChild? row36647Orientation.signs box36647_9_gram231_run0 0 0 5 6 (135645544046627) false = box36647_9_gram231_left := by decide +kernel

private def box36647_9_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram231_run0 0 0 5 6 (135645544046627) true).map Grid.toRows)
private def box36647_9_gram231_right : Option (Grid 11) := box36647_9_gram231_rightRows.map Grid.ofRows
private theorem box36647_9_gram231_right_eq : splitChild? row36647Orientation.signs box36647_9_gram231_run0 0 0 5 6 (135645544046627) true = box36647_9_gram231_right := by decide +kernel

private def box36647_9_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram231_left.bind (run row36647Orientation.signs 8 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a681a68065a98498648654605250615021312085a642a67495a465a2654265a16521658194986495648564916486546152))).map Grid.toRows)
private def box36647_9_gram232_run0 : Option (Grid 11) := box36647_9_gram232_run0Rows.map Grid.ofRows
private theorem box36647_9_gram232_run0_eq : (box36647_9_gram231_left.bind (run row36647Orientation.signs 8 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a681a68065a98498648654605250615021312085a642a67495a465a2654265a16521658194986495648564916486546152)) = box36647_9_gram232_run0 := by decide +kernel

private def box36647_9_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram232_run0.bind (run row36647Orientation.signs 8 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a681a68065a98498648654605250615021312085a642a67495a465a2654265a165))).map Grid.toRows)
private def box36647_9_gram232_run8 : Option (Grid 11) := box36647_9_gram232_run8Rows.map Grid.ofRows
private theorem box36647_9_gram232_run8_eq : (box36647_9_gram232_run0.bind (run row36647Orientation.signs 8 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a681a68065a98498648654605250615021312085a642a67495a465a2654265a165)) = box36647_9_gram232_run8 := by decide +kernel

private def box36647_9_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram232_run8.bind (run row36647Orientation.signs 8 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a681a68065a98498648654605250615021))).map Grid.toRows)
private def box36647_9_gram232_run16 : Option (Grid 11) := box36647_9_gram232_run16Rows.map Grid.ofRows
private theorem box36647_9_gram232_run16_eq : (box36647_9_gram232_run8.bind (run row36647Orientation.signs 8 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a681a68065a98498648654605250615021)) = box36647_9_gram232_run16 := by decide +kernel

private def box36647_9_gram232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram232_run16.bind (run row36647Orientation.signs 8 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a6))).map Grid.toRows)
private def box36647_9_gram232_run24 : Option (Grid 11) := box36647_9_gram232_run24Rows.map Grid.ofRows
private theorem box36647_9_gram232_run24_eq : (box36647_9_gram232_run16.bind (run row36647Orientation.signs 8 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a6)) = box36647_9_gram232_run24 := by decide +kernel

private def box36647_9_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram232_run24.bind (run row36647Orientation.signs 8 0x827572838573827387535342872082103210539785a682a686a5806586547083938243828742))).map Grid.toRows)
private def box36647_9_gram232_run32 : Option (Grid 11) := box36647_9_gram232_run32Rows.map Grid.ofRows
private theorem box36647_9_gram232_run32_eq : (box36647_9_gram232_run24.bind (run row36647Orientation.signs 8 0x827572838573827387535342872082103210539785a682a686a5806586547083938243828742)) = box36647_9_gram232_run32 := by decide +kernel

private def box36647_9_gram232_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram232_run32.bind (run row36647Orientation.signs 8 0x827572838573827387535342872082103210539785a6))).map Grid.toRows)
private def box36647_9_gram232_run40 : Option (Grid 11) := box36647_9_gram232_run40Rows.map Grid.ofRows
private theorem box36647_9_gram232_run40_eq : (box36647_9_gram232_run32.bind (run row36647Orientation.signs 8 0x827572838573827387535342872082103210539785a6)) = box36647_9_gram232_run40 := by decide +kernel

private def box36647_9_gram232_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram232_run40.bind (run row36647Orientation.signs 3 0x827572838573))).map Grid.toRows)
private def box36647_9_gram232_run48 : Option (Grid 11) := box36647_9_gram232_run48Rows.map Grid.ofRows
private theorem box36647_9_gram232_run48_eq : (box36647_9_gram232_run40.bind (run row36647Orientation.signs 3 0x827572838573)) = box36647_9_gram232_run48 := by decide +kernel

private theorem box36647_9_gram232_run : box36647_9_gram231_left.bind (run row36647Orientation.signs 51 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a681a68065a98498648654605250615021312085a642a67495a465a2654265a16521658194986495648564916486546152) = box36647_9_gram232_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a681a68065a98498648654605250615021312085a642a67495a465a2654265a16521658194986495648564916486546152 box36647_9_gram232_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a681a68065a98498648654605250615021312085a642a67495a465a2654265a165 box36647_9_gram232_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a681a68065a98498648654605250615021 box36647_9_gram232_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a6 box36647_9_gram232_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x827572838573827387535342872082103210539785a682a686a5806586547083938243828742 box36647_9_gram232_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x827572838573827387535342872082103210539785a6 box36647_9_gram232_run40_eq (box36647_9_gram232_run48_eq))))))

def box36647_9_gram232 : Tree 11 := .close 51 0x827572838573827387535342872082103210539785a682a686a58065865470839382438287428542806131208210321085a692a682a681a68065a98498648654605250615021312085a642a67495a465a2654265a16521658194986495648564916486546152
private theorem box36647_9_gram232_checked : box36647_9_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram231_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram232_run (by decide +kernel)

private def box36647_9_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram231_right.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065865485a68654506185a686546052506185a692a6a16586a48194a9649164925461527495a465a2654265216598649564))).map Grid.toRows)
private def box36647_9_gram233_run0 : Option (Grid 11) := box36647_9_gram233_run0Rows.map Grid.ofRows
private theorem box36647_9_gram233_run0_eq : (box36647_9_gram231_right.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065865485a68654506185a686546052506185a692a6a16586a48194a9649164925461527495a465a2654265216598649564)) = box36647_9_gram233_run0 := by decide +kernel

private def box36647_9_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram233_run0.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065865485a68654506185a686546052506185a692a6a16586a48194a96491649254))).map Grid.toRows)
private def box36647_9_gram233_run8 : Option (Grid 11) := box36647_9_gram233_run8Rows.map Grid.ofRows
private theorem box36647_9_gram233_run8_eq : (box36647_9_gram233_run0.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065865485a68654506185a686546052506185a692a6a16586a48194a96491649254)) = box36647_9_gram233_run8 := by decide +kernel

private def box36647_9_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram233_run8.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065865485a68654506185a6865460525061))).map Grid.toRows)
private def box36647_9_gram233_run16 : Option (Grid 11) := box36647_9_gram233_run16Rows.map Grid.ofRows
private theorem box36647_9_gram233_run16_eq : (box36647_9_gram233_run8.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065865485a68654506185a6865460525061)) = box36647_9_gram233_run16 := by decide +kernel

private def box36647_9_gram233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram233_run16.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065))).map Grid.toRows)
private def box36647_9_gram233_run24 : Option (Grid 11) := box36647_9_gram233_run24Rows.map Grid.ofRows
private theorem box36647_9_gram233_run24_eq : (box36647_9_gram233_run16.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065)) = box36647_9_gram233_run24 := by decide +kernel

private def box36647_9_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram233_run24.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654))).map Grid.toRows)
private def box36647_9_gram233_run32 : Option (Grid 11) := box36647_9_gram233_run32Rows.map Grid.ofRows
private theorem box36647_9_gram233_run32_eq : (box36647_9_gram233_run24.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654)) = box36647_9_gram233_run32 := by decide +kernel

private def box36647_9_gram233_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram233_run32.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a68065985486547083938243828742854232708210))).map Grid.toRows)
private def box36647_9_gram233_run40 : Option (Grid 11) := box36647_9_gram233_run40Rows.map Grid.ofRows
private theorem box36647_9_gram233_run40_eq : (box36647_9_gram233_run32.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a68065985486547083938243828742854232708210)) = box36647_9_gram233_run40 := by decide +kernel

private def box36647_9_gram233_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram233_run40.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a680659854))).map Grid.toRows)
private def box36647_9_gram233_run48 : Option (Grid 11) := box36647_9_gram233_run48Rows.map Grid.ofRows
private theorem box36647_9_gram233_run48_eq : (box36647_9_gram233_run40.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a680659854)) = box36647_9_gram233_run48 := by decide +kernel

private def box36647_9_gram233_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram233_run48.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a6438586549354854253428210539743858065938285425342))).map Grid.toRows)
private def box36647_9_gram233_run56 : Option (Grid 11) := box36647_9_gram233_run56Rows.map Grid.ofRows
private theorem box36647_9_gram233_run56_eq : (box36647_9_gram233_run48.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a6438586549354854253428210539743858065938285425342)) = box36647_9_gram233_run56 := by decide +kernel

private def box36647_9_gram233_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram233_run56.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a64385865493548542))).map Grid.toRows)
private def box36647_9_gram233_run64 : Option (Grid 11) := box36647_9_gram233_run64Rows.map Grid.ofRows
private theorem box36647_9_gram233_run64_eq : (box36647_9_gram233_run56.bind (run row36647Orientation.signs 8 0x539785a6438586549354539743859354854253428210539785a681a64385865493548542)) = box36647_9_gram233_run64 := by decide +kernel

private def box36647_9_gram233_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram233_run64.bind (run row36647Orientation.signs 8 0x539785a643858654935453974385935485425342))).map Grid.toRows)
private def box36647_9_gram233_run72 : Option (Grid 11) := box36647_9_gram233_run72Rows.map Grid.ofRows
private theorem box36647_9_gram233_run72_eq : (box36647_9_gram233_run64.bind (run row36647Orientation.signs 8 0x539785a643858654935453974385935485425342)) = box36647_9_gram233_run72 := by decide +kernel

private def box36647_9_gram233_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram233_run72.bind (run row36647Orientation.signs 2 0x539785a6))).map Grid.toRows)
private def box36647_9_gram233_run80 : Option (Grid 11) := box36647_9_gram233_run80Rows.map Grid.ofRows
private theorem box36647_9_gram233_run80_eq : (box36647_9_gram233_run72.bind (run row36647Orientation.signs 2 0x539785a6)) = box36647_9_gram233_run80 := by decide +kernel

private theorem box36647_9_gram233_run : box36647_9_gram231_right.bind (run row36647Orientation.signs 82 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065865485a68654506185a686546052506185a692a6a16586a48194a9649164925461527495a465a2654265216598649564) = box36647_9_gram233_run80 :=
  run_from_eq row36647Orientation.signs 8 74 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065865485a68654506185a686546052506185a692a6a16586a48194a9649164925461527495a465a2654265216598649564 box36647_9_gram233_run0_eq (run_from_eq row36647Orientation.signs 8 66 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065865485a68654506185a686546052506185a692a6a16586a48194a96491649254 box36647_9_gram233_run8_eq (run_from_eq row36647Orientation.signs 8 58 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065865485a68654506185a6865460525061 box36647_9_gram233_run16_eq (run_from_eq row36647Orientation.signs 8 50 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065 box36647_9_gram233_run24_eq (run_from_eq row36647Orientation.signs 8 42 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654 box36647_9_gram233_run32_eq (run_from_eq row36647Orientation.signs 8 34 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a68065985486547083938243828742854232708210 box36647_9_gram233_run40_eq (run_from_eq row36647Orientation.signs 8 26 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a680659854 box36647_9_gram233_run48_eq (run_from_eq row36647Orientation.signs 8 18 0x539785a6438586549354539743859354854253428210539785a681a6438586549354854253428210539743858065938285425342 box36647_9_gram233_run56_eq (run_from_eq row36647Orientation.signs 8 10 0x539785a6438586549354539743859354854253428210539785a681a64385865493548542 box36647_9_gram233_run64_eq (run_from_eq row36647Orientation.signs 8 2 0x539785a643858654935453974385935485425342 box36647_9_gram233_run72_eq (box36647_9_gram233_run80_eq))))))))))

private def box36647_9_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram233_run80 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram233_left : Option (Grid 11) := box36647_9_gram233_leftRows.map Grid.ofRows
private theorem box36647_9_gram233_left_eq : splitChild? row36647Orientation.signs box36647_9_gram233_run80 0 0 4 5 (9903862959273) false = box36647_9_gram233_left := by decide +kernel

private def box36647_9_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram233_run80 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram233_right : Option (Grid 11) := box36647_9_gram233_rightRows.map Grid.ofRows
private theorem box36647_9_gram233_right_eq : splitChild? row36647Orientation.signs box36647_9_gram233_run80 0 0 4 5 (9903862959273) true = box36647_9_gram233_right := by decide +kernel

private def box36647_9_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram233_left.bind (run row36647Orientation.signs 8 0x3082803232a1a381327081608230312082a6806585648654325481547083605285425041))).map Grid.toRows)
private def box36647_9_gram234_run0 : Option (Grid 11) := box36647_9_gram234_run0Rows.map Grid.ofRows
private theorem box36647_9_gram234_run0_eq : (box36647_9_gram233_left.bind (run row36647Orientation.signs 8 0x3082803232a1a381327081608230312082a6806585648654325481547083605285425041)) = box36647_9_gram234_run0 := by decide +kernel

private def box36647_9_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram234_run0.bind (run row36647Orientation.signs 8 0x3082803232a1a381327081608230312082a68065))).map Grid.toRows)
private def box36647_9_gram234_run8 : Option (Grid 11) := box36647_9_gram234_run8Rows.map Grid.ofRows
private theorem box36647_9_gram234_run8_eq : (box36647_9_gram234_run0.bind (run row36647Orientation.signs 8 0x3082803232a1a381327081608230312082a68065)) = box36647_9_gram234_run8 := by decide +kernel

private def box36647_9_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram234_run8.bind (run row36647Orientation.signs 2 0x30828032))).map Grid.toRows)
private def box36647_9_gram234_run16 : Option (Grid 11) := box36647_9_gram234_run16Rows.map Grid.ofRows
private theorem box36647_9_gram234_run16_eq : (box36647_9_gram234_run8.bind (run row36647Orientation.signs 2 0x30828032)) = box36647_9_gram234_run16 := by decide +kernel

private theorem box36647_9_gram234_run : box36647_9_gram233_left.bind (run row36647Orientation.signs 18 0x3082803232a1a381327081608230312082a6806585648654325481547083605285425041) = box36647_9_gram234_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x3082803232a1a381327081608230312082a6806585648654325481547083605285425041 box36647_9_gram234_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x3082803232a1a381327081608230312082a68065 box36647_9_gram234_run8_eq (box36647_9_gram234_run16_eq))

def box36647_9_gram234 : Tree 11 := .close 18 0x3082803232a1a381327081608230312082a6806585648654325481547083605285425041
private theorem box36647_9_gram234_checked : box36647_9_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram233_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram234_run (by decide +kernel)

private def box36647_9_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram233_right.bind (run row36647Orientation.signs 8 0x8041402181608120821081a64265a1658694619491542154645240524251))).map Grid.toRows)
private def box36647_9_gram235_run0 : Option (Grid 11) := box36647_9_gram235_run0Rows.map Grid.ofRows
private theorem box36647_9_gram235_run0_eq : (box36647_9_gram233_right.bind (run row36647Orientation.signs 8 0x8041402181608120821081a64265a1658694619491542154645240524251)) = box36647_9_gram235_run0 := by decide +kernel

private def box36647_9_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram235_run0.bind (run row36647Orientation.signs 7 0x8041402181608120821081a64265))).map Grid.toRows)
private def box36647_9_gram235_run8 : Option (Grid 11) := box36647_9_gram235_run8Rows.map Grid.ofRows
private theorem box36647_9_gram235_run8_eq : (box36647_9_gram235_run0.bind (run row36647Orientation.signs 7 0x8041402181608120821081a64265)) = box36647_9_gram235_run8 := by decide +kernel

private theorem box36647_9_gram235_run : box36647_9_gram233_right.bind (run row36647Orientation.signs 15 0x8041402181608120821081a64265a1658694619491542154645240524251) = box36647_9_gram235_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x8041402181608120821081a64265a1658694619491542154645240524251 box36647_9_gram235_run0_eq (box36647_9_gram235_run8_eq)

def box36647_9_gram235 : Tree 11 := .close 15 0x8041402181608120821081a64265a1658694619491542154645240524251
private theorem box36647_9_gram235_checked : box36647_9_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram233_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram235_run (by decide +kernel)

def box36647_9_gram233 : Tree 11 := .split 82 0x539785a6438586549354539743859354854253428210539785a681a643858654935485425342821053974385806593828542534232708210539785a682a681a6806598548654708393824382874285423270821085a682a681a680659854865485a68654708387428542821085a682a681a68065865485a68654506185a686546052506185a692a6a16586a48194a9649164925461527495a465a2654265216598649564 4 5 (9903862959273) box36647_9_gram234 box36647_9_gram235
private theorem box36647_9_gram233_checked : box36647_9_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram231_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram233_run box36647_9_gram233_left_eq box36647_9_gram233_right_eq box36647_9_gram234_checked box36647_9_gram235_checked

def box36647_9_gram231 : Tree 11 := .split 6 0x85a686a4a465869461949164 5 6 (135645544046627) box36647_9_gram232 box36647_9_gram233
private theorem box36647_9_gram231_checked : box36647_9_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram230_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram231_run box36647_9_gram231_left_eq box36647_9_gram231_right_eq box36647_9_gram232_checked box36647_9_gram233_checked

private def box36647_9_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram230_right.bind (run row36647Orientation.signs 3 0x216561949164))).map Grid.toRows)
private def box36647_9_gram236_run0 : Option (Grid 11) := box36647_9_gram236_run0Rows.map Grid.ofRows
private theorem box36647_9_gram236_run0_eq : (box36647_9_gram230_right.bind (run row36647Orientation.signs 3 0x216561949164)) = box36647_9_gram236_run0 := by decide +kernel

private theorem box36647_9_gram236_run : box36647_9_gram230_right.bind (run row36647Orientation.signs 3 0x216561949164) = box36647_9_gram236_run0 :=
  box36647_9_gram236_run0_eq

private def box36647_9_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram236_run0 0 0 5 6 (135645544046627) false).map Grid.toRows)
private def box36647_9_gram236_left : Option (Grid 11) := box36647_9_gram236_leftRows.map Grid.ofRows
private theorem box36647_9_gram236_left_eq : splitChild? row36647Orientation.signs box36647_9_gram236_run0 0 0 5 6 (135645544046627) false = box36647_9_gram236_left := by decide +kernel

private def box36647_9_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram236_run0 0 0 5 6 (135645544046627) true).map Grid.toRows)
private def box36647_9_gram236_right : Option (Grid 11) := box36647_9_gram236_rightRows.map Grid.ofRows
private theorem box36647_9_gram236_right_eq : splitChild? row36647Orientation.signs box36647_9_gram236_run0 0 0 5 6 (135645544046627) true = box36647_9_gram236_right := by decide +kernel

private def box36647_9_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram236_left.bind (run row36647Orientation.signs 8 0xa210a09880969864605286a1a0615061904160414021421040658194a964986460525061a465a2654265a16521659164615260525061))).map Grid.toRows)
private def box36647_9_gram237_run0 : Option (Grid 11) := box36647_9_gram237_run0Rows.map Grid.ofRows
private theorem box36647_9_gram237_run0_eq : (box36647_9_gram236_left.bind (run row36647Orientation.signs 8 0xa210a09880969864605286a1a0615061904160414021421040658194a964986460525061a465a2654265a16521659164615260525061)) = box36647_9_gram237_run0 := by decide +kernel

private def box36647_9_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram237_run0.bind (run row36647Orientation.signs 8 0xa210a09880969864605286a1a0615061904160414021421040658194a964986460525061a465))).map Grid.toRows)
private def box36647_9_gram237_run8 : Option (Grid 11) := box36647_9_gram237_run8Rows.map Grid.ofRows
private theorem box36647_9_gram237_run8_eq : (box36647_9_gram237_run0.bind (run row36647Orientation.signs 8 0xa210a09880969864605286a1a0615061904160414021421040658194a964986460525061a465)) = box36647_9_gram237_run8 := by decide +kernel

private def box36647_9_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram237_run8.bind (run row36647Orientation.signs 8 0xa210a09880969864605286a1a0615061904160414021))).map Grid.toRows)
private def box36647_9_gram237_run16 : Option (Grid 11) := box36647_9_gram237_run16Rows.map Grid.ofRows
private theorem box36647_9_gram237_run16_eq : (box36647_9_gram237_run8.bind (run row36647Orientation.signs 8 0xa210a09880969864605286a1a0615061904160414021)) = box36647_9_gram237_run16 := by decide +kernel

private def box36647_9_gram237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram237_run16.bind (run row36647Orientation.signs 3 0xa210a0988096))).map Grid.toRows)
private def box36647_9_gram237_run24 : Option (Grid 11) := box36647_9_gram237_run24Rows.map Grid.ofRows
private theorem box36647_9_gram237_run24_eq : (box36647_9_gram237_run16.bind (run row36647Orientation.signs 3 0xa210a0988096)) = box36647_9_gram237_run24 := by decide +kernel

private theorem box36647_9_gram237_run : box36647_9_gram236_left.bind (run row36647Orientation.signs 27 0xa210a09880969864605286a1a0615061904160414021421040658194a964986460525061a465a2654265a16521659164615260525061) = box36647_9_gram237_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0xa210a09880969864605286a1a0615061904160414021421040658194a964986460525061a465a2654265a16521659164615260525061 box36647_9_gram237_run0_eq (run_from_eq row36647Orientation.signs 8 11 0xa210a09880969864605286a1a0615061904160414021421040658194a964986460525061a465 box36647_9_gram237_run8_eq (run_from_eq row36647Orientation.signs 8 3 0xa210a09880969864605286a1a0615061904160414021 box36647_9_gram237_run16_eq (box36647_9_gram237_run24_eq)))

def box36647_9_gram237 : Tree 11 := .close 27 0xa210a09880969864605286a1a0615061904160414021421040658194a964986460525061a465a2654265a16521659164615260525061
private theorem box36647_9_gram237_checked : box36647_9_gram237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram236_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram237_run (by decide +kernel)

private def box36647_9_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram236_right.bind (run row36647Orientation.signs 8 0xa210a098a084986480614061904140214210a165406586a48194a96498646052a0615061a465a26542652165615260525061))).map Grid.toRows)
private def box36647_9_gram238_run0 : Option (Grid 11) := box36647_9_gram238_run0Rows.map Grid.ofRows
private theorem box36647_9_gram238_run0_eq : (box36647_9_gram236_right.bind (run row36647Orientation.signs 8 0xa210a098a084986480614061904140214210a165406586a48194a96498646052a0615061a465a26542652165615260525061)) = box36647_9_gram238_run0 := by decide +kernel

private def box36647_9_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram238_run0.bind (run row36647Orientation.signs 8 0xa210a098a084986480614061904140214210a165406586a48194a96498646052a061))).map Grid.toRows)
private def box36647_9_gram238_run8 : Option (Grid 11) := box36647_9_gram238_run8Rows.map Grid.ofRows
private theorem box36647_9_gram238_run8_eq : (box36647_9_gram238_run0.bind (run row36647Orientation.signs 8 0xa210a098a084986480614061904140214210a165406586a48194a96498646052a061)) = box36647_9_gram238_run8 := by decide +kernel

private def box36647_9_gram238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram238_run8.bind (run row36647Orientation.signs 8 0xa210a098a084986480614061904140214210))).map Grid.toRows)
private def box36647_9_gram238_run16 : Option (Grid 11) := box36647_9_gram238_run16Rows.map Grid.ofRows
private theorem box36647_9_gram238_run16_eq : (box36647_9_gram238_run8.bind (run row36647Orientation.signs 8 0xa210a098a084986480614061904140214210)) = box36647_9_gram238_run16 := by decide +kernel

private def box36647_9_gram238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram238_run16.bind (run row36647Orientation.signs 1 0xa210))).map Grid.toRows)
private def box36647_9_gram238_run24 : Option (Grid 11) := box36647_9_gram238_run24Rows.map Grid.ofRows
private theorem box36647_9_gram238_run24_eq : (box36647_9_gram238_run16.bind (run row36647Orientation.signs 1 0xa210)) = box36647_9_gram238_run24 := by decide +kernel

private theorem box36647_9_gram238_run : box36647_9_gram236_right.bind (run row36647Orientation.signs 25 0xa210a098a084986480614061904140214210a165406586a48194a96498646052a0615061a465a26542652165615260525061) = box36647_9_gram238_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0xa210a098a084986480614061904140214210a165406586a48194a96498646052a0615061a465a26542652165615260525061 box36647_9_gram238_run0_eq (run_from_eq row36647Orientation.signs 8 9 0xa210a098a084986480614061904140214210a165406586a48194a96498646052a061 box36647_9_gram238_run8_eq (run_from_eq row36647Orientation.signs 8 1 0xa210a098a084986480614061904140214210 box36647_9_gram238_run16_eq (box36647_9_gram238_run24_eq)))

def box36647_9_gram238 : Tree 11 := .close 25 0xa210a098a084986480614061904140214210a165406586a48194a96498646052a0615061a465a26542652165615260525061
private theorem box36647_9_gram238_checked : box36647_9_gram238.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram236_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram238_run (by decide +kernel)

def box36647_9_gram236 : Tree 11 := .split 3 0x216561949164 5 6 (135645544046627) box36647_9_gram237 box36647_9_gram238
private theorem box36647_9_gram236_checked : box36647_9_gram236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram230_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram236_run box36647_9_gram236_left_eq box36647_9_gram236_right_eq box36647_9_gram237_checked box36647_9_gram238_checked

def box36647_9_gram230 : Tree 11 := .split 9 0x6152a05250612165615243a821a6a4656194 4 6 (-160793880264100) box36647_9_gram231 box36647_9_gram236
private theorem box36647_9_gram230_checked : box36647_9_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram218_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram230_run box36647_9_gram230_left_eq box36647_9_gram230_right_eq box36647_9_gram231_checked box36647_9_gram236_checked

def box36647_9_gram218 : Tree 11 := .split 3 0x42a69154a451 4 6 (-173368048372835) box36647_9_gram219 box36647_9_gram230
theorem box36647_9_gram218_checked : box36647_9_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram217_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram218_run box36647_9_gram218_left_eq box36647_9_gram218_right_eq box36647_9_gram219_checked box36647_9_gram230_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
