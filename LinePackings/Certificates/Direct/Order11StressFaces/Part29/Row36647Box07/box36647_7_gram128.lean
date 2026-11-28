module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram127_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_7_gram128_run0 : Option (Grid 11) := box36647_7_gram128_run0Rows.map Grid.ofRows
private theorem box36647_7_gram128_run0_eq : (box36647_7_gram127_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_7_gram128_run0 := by decide +kernel

private theorem box36647_7_gram128_run : box36647_7_gram127_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_7_gram128_run0 :=
  box36647_7_gram128_run0_eq

private def box36647_7_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram128_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram128_left : Option (Grid 11) := box36647_7_gram128_leftRows.map Grid.ofRows
private theorem box36647_7_gram128_left_eq : splitChild? row36647Orientation.signs box36647_7_gram128_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram128_left := by decide +kernel

private def box36647_7_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram128_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram128_right : Option (Grid 11) := box36647_7_gram128_rightRows.map Grid.ofRows
private theorem box36647_7_gram128_right_eq : splitChild? row36647Orientation.signs box36647_7_gram128_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram128_right := by decide +kernel

private def box36647_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram128_left.bind (run row36647Orientation.signs 3 0x42a686946194))).map Grid.toRows)
private def box36647_7_gram129_run0 : Option (Grid 11) := box36647_7_gram129_run0Rows.map Grid.ofRows
private theorem box36647_7_gram129_run0_eq : (box36647_7_gram128_left.bind (run row36647Orientation.signs 3 0x42a686946194)) = box36647_7_gram129_run0 := by decide +kernel

private theorem box36647_7_gram129_run : box36647_7_gram128_left.bind (run row36647Orientation.signs 3 0x42a686946194) = box36647_7_gram129_run0 :=
  box36647_7_gram129_run0_eq

private def box36647_7_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram129_run0 0 0 5 6 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram129_left : Option (Grid 11) := box36647_7_gram129_leftRows.map Grid.ofRows
private theorem box36647_7_gram129_left_eq : splitChild? row36647Orientation.signs box36647_7_gram129_run0 0 0 5 6 (121628468289456) false = box36647_7_gram129_left := by decide +kernel

private def box36647_7_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram129_run0 0 0 5 6 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram129_right : Option (Grid 11) := box36647_7_gram129_rightRows.map Grid.ofRows
private theorem box36647_7_gram129_right_eq : splitChild? row36647Orientation.signs box36647_7_gram129_run0 0 0 5 6 (121628468289456) true = box36647_7_gram129_right := by decide +kernel

private def box36647_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram129_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a65021216586a461949154615243a842a621a6a465a2659564))).map Grid.toRows)
private def box36647_7_gram130_run0 : Option (Grid 11) := box36647_7_gram130_run0Rows.map Grid.ofRows
private theorem box36647_7_gram130_run0_eq : (box36647_7_gram129_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a65021216586a461949154615243a842a621a6a465a2659564)) = box36647_7_gram130_run0 := by decide +kernel

private def box36647_7_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram130_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a65021216586a46194))).map Grid.toRows)
private def box36647_7_gram130_run8 : Option (Grid 11) := box36647_7_gram130_run8Rows.map Grid.ofRows
private theorem box36647_7_gram130_run8_eq : (box36647_7_gram130_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a65021216586a46194)) = box36647_7_gram130_run8 := by decide +kernel

private def box36647_7_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram130_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_7_gram130_run16 : Option (Grid 11) := box36647_7_gram130_run16Rows.map Grid.ofRows
private theorem box36647_7_gram130_run16_eq : (box36647_7_gram130_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_7_gram130_run16 := by decide +kernel

private theorem box36647_7_gram130_run : box36647_7_gram129_left.bind (run row36647Orientation.signs 23 0x85a6865485a6865485a6865485a6865485a6865485a65021216586a461949154615243a842a621a6a465a2659564) = box36647_7_gram130_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a6865485a6865485a6865485a6865485a6865485a65021216586a461949154615243a842a621a6a465a2659564 box36647_7_gram130_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a6865485a6865485a65021216586a46194 box36647_7_gram130_run8_eq (box36647_7_gram130_run16_eq))

private def box36647_7_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram130_run16 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram130_left : Option (Grid 11) := box36647_7_gram130_leftRows.map Grid.ofRows
private theorem box36647_7_gram130_left_eq : splitChild? row36647Orientation.signs box36647_7_gram130_run16 0 0 4 5 (7586189036170) false = box36647_7_gram130_left := by decide +kernel

private def box36647_7_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram130_run16 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram130_right : Option (Grid 11) := box36647_7_gram130_rightRows.map Grid.ofRows
private theorem box36647_7_gram130_right_eq : splitChild? row36647Orientation.signs box36647_7_gram130_run16 0 0 4 5 (7586189036170) true = box36647_7_gram130_right := by decide +kernel

private def box36647_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram130_left.bind (run row36647Orientation.signs 8 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854865491547083874280615061821085a682a6958674954265816580658194986495648564865492549154605295415041))).map Grid.toRows)
private def box36647_7_gram131_run0 : Option (Grid 11) := box36647_7_gram131_run0Rows.map Grid.ofRows
private theorem box36647_7_gram131_run0_eq : (box36647_7_gram130_left.bind (run row36647Orientation.signs 8 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854865491547083874280615061821085a682a6958674954265816580658194986495648564865492549154605295415041)) = box36647_7_gram131_run0 := by decide +kernel

private def box36647_7_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram131_run0.bind (run row36647Orientation.signs 8 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854865491547083874280615061821085a682a69586749542658165806581949864))).map Grid.toRows)
private def box36647_7_gram131_run8 : Option (Grid 11) := box36647_7_gram131_run8Rows.map Grid.ofRows
private theorem box36647_7_gram131_run8_eq : (box36647_7_gram131_run0.bind (run row36647Orientation.signs 8 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854865491547083874280615061821085a682a69586749542658165806581949864)) = box36647_7_gram131_run8 := by decide +kernel

private def box36647_7_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram131_run8.bind (run row36647Orientation.signs 8 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854865491547083874280615061821085a6))).map Grid.toRows)
private def box36647_7_gram131_run16 : Option (Grid 11) := box36647_7_gram131_run16Rows.map Grid.ofRows
private theorem box36647_7_gram131_run16_eq : (box36647_7_gram131_run8.bind (run row36647Orientation.signs 8 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854865491547083874280615061821085a6)) = box36647_7_gram131_run16 := by decide +kernel

private def box36647_7_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram131_run16.bind (run row36647Orientation.signs 8 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854))).map Grid.toRows)
private def box36647_7_gram131_run24 : Option (Grid 11) := box36647_7_gram131_run24Rows.map Grid.ofRows
private theorem box36647_7_gram131_run24_eq : (box36647_7_gram131_run16.bind (run row36647Orientation.signs 8 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854)) = box36647_7_gram131_run24 := by decide +kernel

private def box36647_7_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram131_run24.bind (run row36647Orientation.signs 8 0x86a2865282303297a28692868654938280613270821085a692a6))).map Grid.toRows)
private def box36647_7_gram131_run32 : Option (Grid 11) := box36647_7_gram131_run32Rows.map Grid.ofRows
private theorem box36647_7_gram131_run32_eq : (box36647_7_gram131_run24.bind (run row36647Orientation.signs 8 0x86a2865282303297a28692868654938280613270821085a692a6)) = box36647_7_gram131_run32 := by decide +kernel

private def box36647_7_gram131_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram131_run32.bind (run row36647Orientation.signs 5 0x86a2865282303297a286))).map Grid.toRows)
private def box36647_7_gram131_run40 : Option (Grid 11) := box36647_7_gram131_run40Rows.map Grid.ofRows
private theorem box36647_7_gram131_run40_eq : (box36647_7_gram131_run32.bind (run row36647Orientation.signs 5 0x86a2865282303297a286)) = box36647_7_gram131_run40 := by decide +kernel

private theorem box36647_7_gram131_run : box36647_7_gram130_left.bind (run row36647Orientation.signs 45 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854865491547083874280615061821085a682a6958674954265816580658194986495648564865492549154605295415041) = box36647_7_gram131_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854865491547083874280615061821085a682a6958674954265816580658194986495648564865492549154605295415041 box36647_7_gram131_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854865491547083874280615061821085a682a69586749542658165806581949864 box36647_7_gram131_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854865491547083874280615061821085a6 box36647_7_gram131_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854 box36647_7_gram131_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x86a2865282303297a28692868654938280613270821085a692a6 box36647_7_gram131_run32_eq (box36647_7_gram131_run40_eq)))))

def box36647_7_gram131 : Tree 11 := .close 45 0x86a2865282303297a28692868654938280613270821085a692a682a6a986928681658065859481949854865491547083874280615061821085a682a6958674954265816580658194986495648564865492549154605295415041
private theorem box36647_7_gram131_checked : box36647_7_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram130_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram131_run (by decide +kernel)

private def box36647_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram130_right.bind (run row36647Orientation.signs 8 0x321040515021312032102154312021656154605242515041))).map Grid.toRows)
private def box36647_7_gram132_run0 : Option (Grid 11) := box36647_7_gram132_run0Rows.map Grid.ofRows
private theorem box36647_7_gram132_run0_eq : (box36647_7_gram130_right.bind (run row36647Orientation.signs 8 0x321040515021312032102154312021656154605242515041)) = box36647_7_gram132_run0 := by decide +kernel

private def box36647_7_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram132_run0.bind (run row36647Orientation.signs 4 0x3210405150213120))).map Grid.toRows)
private def box36647_7_gram132_run8 : Option (Grid 11) := box36647_7_gram132_run8Rows.map Grid.ofRows
private theorem box36647_7_gram132_run8_eq : (box36647_7_gram132_run0.bind (run row36647Orientation.signs 4 0x3210405150213120)) = box36647_7_gram132_run8 := by decide +kernel

private theorem box36647_7_gram132_run : box36647_7_gram130_right.bind (run row36647Orientation.signs 12 0x321040515021312032102154312021656154605242515041) = box36647_7_gram132_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x321040515021312032102154312021656154605242515041 box36647_7_gram132_run0_eq (box36647_7_gram132_run8_eq)

private def box36647_7_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram132_run8 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram132_left : Option (Grid 11) := box36647_7_gram132_leftRows.map Grid.ofRows
private theorem box36647_7_gram132_left_eq : splitChild? row36647Orientation.signs box36647_7_gram132_run8 0 0 4 6 (-184985290096839) false = box36647_7_gram132_left := by decide +kernel

private def box36647_7_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram132_run8 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram132_right : Option (Grid 11) := box36647_7_gram132_rightRows.map Grid.ofRows
private theorem box36647_7_gram132_right_eq : splitChild? row36647Orientation.signs box36647_7_gram132_run8 0 0 4 6 (-184985290096839) true = box36647_7_gram132_right := by decide +kernel

private def box36647_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram132_left.bind (run row36647Orientation.signs 8 0x80738742704240818041812082108194825491548054804185a682a642a681a6749586949564))).map Grid.toRows)
private def box36647_7_gram133_run0 : Option (Grid 11) := box36647_7_gram133_run0Rows.map Grid.ofRows
private theorem box36647_7_gram133_run0_eq : (box36647_7_gram132_left.bind (run row36647Orientation.signs 8 0x80738742704240818041812082108194825491548054804185a682a642a681a6749586949564)) = box36647_7_gram133_run0 := by decide +kernel

private def box36647_7_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram133_run0.bind (run row36647Orientation.signs 8 0x80738742704240818041812082108194825491548054))).map Grid.toRows)
private def box36647_7_gram133_run8 : Option (Grid 11) := box36647_7_gram133_run8Rows.map Grid.ofRows
private theorem box36647_7_gram133_run8_eq : (box36647_7_gram133_run0.bind (run row36647Orientation.signs 8 0x80738742704240818041812082108194825491548054)) = box36647_7_gram133_run8 := by decide +kernel

private def box36647_7_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram133_run8.bind (run row36647Orientation.signs 3 0x807387427042))).map Grid.toRows)
private def box36647_7_gram133_run16 : Option (Grid 11) := box36647_7_gram133_run16Rows.map Grid.ofRows
private theorem box36647_7_gram133_run16_eq : (box36647_7_gram133_run8.bind (run row36647Orientation.signs 3 0x807387427042)) = box36647_7_gram133_run16 := by decide +kernel

private theorem box36647_7_gram133_run : box36647_7_gram132_left.bind (run row36647Orientation.signs 19 0x80738742704240818041812082108194825491548054804185a682a642a681a6749586949564) = box36647_7_gram133_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x80738742704240818041812082108194825491548054804185a682a642a681a6749586949564 box36647_7_gram133_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x80738742704240818041812082108194825491548054 box36647_7_gram133_run8_eq (box36647_7_gram133_run16_eq))

def box36647_7_gram133 : Tree 11 := .close 19 0x80738742704240818041812082108194825491548054804185a682a642a681a6749586949564
private theorem box36647_7_gram133_checked : box36647_7_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram132_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram133_run (by decide +kernel)

private def box36647_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram132_right.bind (run row36647Orientation.signs 8 0x823032748254725480544382821085a682a642a681a674958065819498649564856491648654))).map Grid.toRows)
private def box36647_7_gram134_run0 : Option (Grid 11) := box36647_7_gram134_run0Rows.map Grid.ofRows
private theorem box36647_7_gram134_run0_eq : (box36647_7_gram132_right.bind (run row36647Orientation.signs 8 0x823032748254725480544382821085a682a642a681a674958065819498649564856491648654)) = box36647_7_gram134_run0 := by decide +kernel

private def box36647_7_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram134_run0.bind (run row36647Orientation.signs 8 0x823032748254725480544382821085a682a642a681a6))).map Grid.toRows)
private def box36647_7_gram134_run8 : Option (Grid 11) := box36647_7_gram134_run8Rows.map Grid.ofRows
private theorem box36647_7_gram134_run8_eq : (box36647_7_gram134_run0.bind (run row36647Orientation.signs 8 0x823032748254725480544382821085a682a642a681a6)) = box36647_7_gram134_run8 := by decide +kernel

private def box36647_7_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram134_run8.bind (run row36647Orientation.signs 3 0x823032748254))).map Grid.toRows)
private def box36647_7_gram134_run16 : Option (Grid 11) := box36647_7_gram134_run16Rows.map Grid.ofRows
private theorem box36647_7_gram134_run16_eq : (box36647_7_gram134_run8.bind (run row36647Orientation.signs 3 0x823032748254)) = box36647_7_gram134_run16 := by decide +kernel

private theorem box36647_7_gram134_run : box36647_7_gram132_right.bind (run row36647Orientation.signs 19 0x823032748254725480544382821085a682a642a681a674958065819498649564856491648654) = box36647_7_gram134_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x823032748254725480544382821085a682a642a681a674958065819498649564856491648654 box36647_7_gram134_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x823032748254725480544382821085a682a642a681a6 box36647_7_gram134_run8_eq (box36647_7_gram134_run16_eq))

def box36647_7_gram134 : Tree 11 := .close 19 0x823032748254725480544382821085a682a642a681a674958065819498649564856491648654
private theorem box36647_7_gram134_checked : box36647_7_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram132_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram134_run (by decide +kernel)

def box36647_7_gram132 : Tree 11 := .split 12 0x321040515021312032102154312021656154605242515041 4 6 (-184985290096839) box36647_7_gram133 box36647_7_gram134
private theorem box36647_7_gram132_checked : box36647_7_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram130_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram132_run box36647_7_gram132_left_eq box36647_7_gram132_right_eq box36647_7_gram133_checked box36647_7_gram134_checked

def box36647_7_gram130 : Tree 11 := .split 23 0x85a6865485a6865485a6865485a6865485a6865485a65021216586a461949154615243a842a621a6a465a2659564 4 5 (7586189036170) box36647_7_gram131 box36647_7_gram132
private theorem box36647_7_gram130_checked : box36647_7_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram129_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram130_run box36647_7_gram130_left_eq box36647_7_gram130_right_eq box36647_7_gram131_checked box36647_7_gram132_checked

private def box36647_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram129_right.bind (run row36647Orientation.signs 7 0x86a4a465a45221a6a26542655062))).map Grid.toRows)
private def box36647_7_gram135_run0 : Option (Grid 11) := box36647_7_gram135_run0Rows.map Grid.ofRows
private theorem box36647_7_gram135_run0_eq : (box36647_7_gram129_right.bind (run row36647Orientation.signs 7 0x86a4a465a45221a6a26542655062)) = box36647_7_gram135_run0 := by decide +kernel

private theorem box36647_7_gram135_run : box36647_7_gram129_right.bind (run row36647Orientation.signs 7 0x86a4a465a45221a6a26542655062) = box36647_7_gram135_run0 :=
  box36647_7_gram135_run0_eq

private def box36647_7_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram135_run0 0 0 5 6 (134299832650932) false).map Grid.toRows)
private def box36647_7_gram135_left : Option (Grid 11) := box36647_7_gram135_leftRows.map Grid.ofRows
private theorem box36647_7_gram135_left_eq : splitChild? row36647Orientation.signs box36647_7_gram135_run0 0 0 5 6 (134299832650932) false = box36647_7_gram135_left := by decide +kernel

private def box36647_7_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram135_run0 0 0 5 6 (134299832650932) true).map Grid.toRows)
private def box36647_7_gram135_right : Option (Grid 11) := box36647_7_gram135_rightRows.map Grid.ofRows
private theorem box36647_7_gram135_right_eq : splitChild? row36647Orientation.signs box36647_7_gram135_run0 0 0 5 6 (134299832650932) true = box36647_7_gram135_right := by decide +kernel

private def box36647_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram135_left.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6986486546052506185a6619486549154615285a6a265216595646152))).map Grid.toRows)
private def box36647_7_gram136_run0 : Option (Grid 11) := box36647_7_gram136_run0Rows.map Grid.ofRows
private theorem box36647_7_gram136_run0_eq : (box36647_7_gram135_left.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6986486546052506185a6619486549154615285a6a265216595646152)) = box36647_7_gram136_run0 := by decide +kernel

private def box36647_7_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram136_run0.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6986486546052506185a66194))).map Grid.toRows)
private def box36647_7_gram136_run8 : Option (Grid 11) := box36647_7_gram136_run8Rows.map Grid.ofRows
private theorem box36647_7_gram136_run8_eq : (box36647_7_gram136_run0.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6986486546052506185a66194)) = box36647_7_gram136_run8 := by decide +kernel

private def box36647_7_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram136_run8.bind (run row36647Orientation.signs 6 0x85a69586865485a6865485a6))).map Grid.toRows)
private def box36647_7_gram136_run16 : Option (Grid 11) := box36647_7_gram136_run16Rows.map Grid.ofRows
private theorem box36647_7_gram136_run16_eq : (box36647_7_gram136_run8.bind (run row36647Orientation.signs 6 0x85a69586865485a6865485a6)) = box36647_7_gram136_run16 := by decide +kernel

private theorem box36647_7_gram136_run : box36647_7_gram135_left.bind (run row36647Orientation.signs 22 0x85a69586865485a6865485a6865485a6986486546052506185a6619486549154615285a6a265216595646152) = box36647_7_gram136_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x85a69586865485a6865485a6865485a6986486546052506185a6619486549154615285a6a265216595646152 box36647_7_gram136_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x85a69586865485a6865485a6865485a6986486546052506185a66194 box36647_7_gram136_run8_eq (box36647_7_gram136_run16_eq))

private def box36647_7_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram136_run16 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram136_left : Option (Grid 11) := box36647_7_gram136_leftRows.map Grid.ofRows
private theorem box36647_7_gram136_left_eq : splitChild? row36647Orientation.signs box36647_7_gram136_run16 0 0 4 5 (7586189036170) false = box36647_7_gram136_left := by decide +kernel

private def box36647_7_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram136_run16 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram136_right : Option (Grid 11) := box36647_7_gram136_rightRows.map Grid.ofRows
private theorem box36647_7_gram136_right_eq : splitChild? row36647Orientation.signs box36647_7_gram136_run16 0 0 4 5 (7586189036170) true = box36647_7_gram136_right := by decide +kernel

private def box36647_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram136_left.bind (run row36647Orientation.signs 8 0x802121808120821082a68165806585948194956498548654915460525041))).map Grid.toRows)
private def box36647_7_gram137_run0 : Option (Grid 11) := box36647_7_gram137_run0Rows.map Grid.ofRows
private theorem box36647_7_gram137_run0_eq : (box36647_7_gram136_left.bind (run row36647Orientation.signs 8 0x802121808120821082a68165806585948194956498548654915460525041)) = box36647_7_gram137_run0 := by decide +kernel

private def box36647_7_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram137_run0.bind (run row36647Orientation.signs 7 0x802121808120821082a681658065))).map Grid.toRows)
private def box36647_7_gram137_run8 : Option (Grid 11) := box36647_7_gram137_run8Rows.map Grid.ofRows
private theorem box36647_7_gram137_run8_eq : (box36647_7_gram137_run0.bind (run row36647Orientation.signs 7 0x802121808120821082a681658065)) = box36647_7_gram137_run8 := by decide +kernel

private theorem box36647_7_gram137_run : box36647_7_gram136_left.bind (run row36647Orientation.signs 15 0x802121808120821082a68165806585948194956498548654915460525041) = box36647_7_gram137_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x802121808120821082a68165806585948194956498548654915460525041 box36647_7_gram137_run0_eq (box36647_7_gram137_run8_eq)

def box36647_7_gram137 : Tree 11 := .close 15 0x802121808120821082a68165806585948194956498548654915460525041
private theorem box36647_7_gram137_checked : box36647_7_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram136_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram137_run (by decide +kernel)

private def box36647_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram136_right.bind (run row36647Orientation.signs 1 0x4265))).map Grid.toRows)
private def box36647_7_gram138_run0 : Option (Grid 11) := box36647_7_gram138_run0Rows.map Grid.ofRows
private theorem box36647_7_gram138_run0_eq : (box36647_7_gram136_right.bind (run row36647Orientation.signs 1 0x4265)) = box36647_7_gram138_run0 := by decide +kernel

private theorem box36647_7_gram138_run : box36647_7_gram136_right.bind (run row36647Orientation.signs 1 0x4265) = box36647_7_gram138_run0 :=
  box36647_7_gram138_run0_eq

private def box36647_7_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram138_run0 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram138_left : Option (Grid 11) := box36647_7_gram138_leftRows.map Grid.ofRows
private theorem box36647_7_gram138_left_eq : splitChild? row36647Orientation.signs box36647_7_gram138_run0 0 0 4 6 (-184985290096839) false = box36647_7_gram138_left := by decide +kernel

private def box36647_7_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram138_run0 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram138_right : Option (Grid 11) := box36647_7_gram138_rightRows.map Grid.ofRows
private theorem box36647_7_gram138_right_eq : splitChild? row36647Orientation.signs box36647_7_gram138_run0 0 0 4 6 (-184985290096839) true = box36647_7_gram138_right := by decide +kernel

private def box36647_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram138_left.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a67495806586948194956491546154))).map Grid.toRows)
private def box36647_7_gram139_run0 : Option (Grid 11) := box36647_7_gram139_run0Rows.map Grid.ofRows
private theorem box36647_7_gram139_run0_eq : (box36647_7_gram138_left.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a67495806586948194956491546154)) = box36647_7_gram139_run0 := by decide +kernel

private def box36647_7_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram139_run0.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a6))).map Grid.toRows)
private def box36647_7_gram139_run8 : Option (Grid 11) := box36647_7_gram139_run8Rows.map Grid.ofRows
private theorem box36647_7_gram139_run8_eq : (box36647_7_gram139_run0.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a6)) = box36647_7_gram139_run8 := by decide +kernel

private theorem box36647_7_gram139_run : box36647_7_gram138_left.bind (run row36647Orientation.signs 16 0x807387427042408180618120821082a681a67495806586948194956491546154) = box36647_7_gram139_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x807387427042408180618120821082a681a67495806586948194956491546154 box36647_7_gram139_run0_eq (box36647_7_gram139_run8_eq)

def box36647_7_gram139 : Tree 11 := .close 16 0x807387427042408180618120821082a681a67495806586948194956491546154
private theorem box36647_7_gram139_checked : box36647_7_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram138_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram139_run (by decide +kernel)

private def box36647_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram138_right.bind (run row36647Orientation.signs 8 0x821082a68165806581946194856491648654))).map Grid.toRows)
private def box36647_7_gram140_run0 : Option (Grid 11) := box36647_7_gram140_run0Rows.map Grid.ofRows
private theorem box36647_7_gram140_run0_eq : (box36647_7_gram138_right.bind (run row36647Orientation.signs 8 0x821082a68165806581946194856491648654)) = box36647_7_gram140_run0 := by decide +kernel

private def box36647_7_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram140_run0.bind (run row36647Orientation.signs 1 0x8210))).map Grid.toRows)
private def box36647_7_gram140_run8 : Option (Grid 11) := box36647_7_gram140_run8Rows.map Grid.ofRows
private theorem box36647_7_gram140_run8_eq : (box36647_7_gram140_run0.bind (run row36647Orientation.signs 1 0x8210)) = box36647_7_gram140_run8 := by decide +kernel

private theorem box36647_7_gram140_run : box36647_7_gram138_right.bind (run row36647Orientation.signs 9 0x821082a68165806581946194856491648654) = box36647_7_gram140_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x821082a68165806581946194856491648654 box36647_7_gram140_run0_eq (box36647_7_gram140_run8_eq)

def box36647_7_gram140 : Tree 11 := .close 9 0x821082a68165806581946194856491648654
private theorem box36647_7_gram140_checked : box36647_7_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram138_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram140_run (by decide +kernel)

def box36647_7_gram138 : Tree 11 := .split 1 0x4265 4 6 (-184985290096839) box36647_7_gram139 box36647_7_gram140
private theorem box36647_7_gram138_checked : box36647_7_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram136_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram138_run box36647_7_gram138_left_eq box36647_7_gram138_right_eq box36647_7_gram139_checked box36647_7_gram140_checked

def box36647_7_gram136 : Tree 11 := .split 22 0x85a69586865485a6865485a6865485a6986486546052506185a6619486549154615285a6a265216595646152 4 5 (7586189036170) box36647_7_gram137 box36647_7_gram138
private theorem box36647_7_gram136_checked : box36647_7_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram135_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram136_run box36647_7_gram136_left_eq box36647_7_gram136_right_eq box36647_7_gram137_checked box36647_7_gram138_checked

private def box36647_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram135_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a621a6a265956450626152))).map Grid.toRows)
private def box36647_7_gram141_run0 : Option (Grid 11) := box36647_7_gram141_run0Rows.map Grid.ofRows
private theorem box36647_7_gram141_run0_eq : (box36647_7_gram135_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a621a6a265956450626152)) = box36647_7_gram141_run0 := by decide +kernel

private def box36647_7_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram141_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_7_gram141_run8 : Option (Grid 11) := box36647_7_gram141_run8Rows.map Grid.ofRows
private theorem box36647_7_gram141_run8_eq : (box36647_7_gram141_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654)) = box36647_7_gram141_run8 := by decide +kernel

private def box36647_7_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram141_run8.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_7_gram141_run16 : Option (Grid 11) := box36647_7_gram141_run16Rows.map Grid.ofRows
private theorem box36647_7_gram141_run16_eq : (box36647_7_gram141_run8.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_7_gram141_run16 := by decide +kernel

private theorem box36647_7_gram141_run : box36647_7_gram135_right.bind (run row36647Orientation.signs 18 0x85a6865485a6865485a6865485a6865485a6865485a6865485a621a6a265956450626152) = box36647_7_gram141_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x85a6865485a6865485a6865485a6865485a6865485a6865485a621a6a265956450626152 box36647_7_gram141_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a6865485a68654 box36647_7_gram141_run8_eq (box36647_7_gram141_run16_eq))

private def box36647_7_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram141_run16 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram141_left : Option (Grid 11) := box36647_7_gram141_leftRows.map Grid.ofRows
private theorem box36647_7_gram141_left_eq : splitChild? row36647Orientation.signs box36647_7_gram141_run16 0 0 4 5 (7586189036170) false = box36647_7_gram141_left := by decide +kernel

private def box36647_7_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram141_run16 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram141_right : Option (Grid 11) := box36647_7_gram141_rightRows.map Grid.ofRows
private theorem box36647_7_gram141_right_eq : splitChild? row36647Orientation.signs box36647_7_gram141_run16 0 0 4 5 (7586189036170) true = box36647_7_gram141_right := by decide +kernel

private def box36647_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram141_left.bind (run row36647Orientation.signs 8 0x865486a285a28652821082a6216580658194619486549154815460525041))).map Grid.toRows)
private def box36647_7_gram142_run0 : Option (Grid 11) := box36647_7_gram142_run0Rows.map Grid.ofRows
private theorem box36647_7_gram142_run0_eq : (box36647_7_gram141_left.bind (run row36647Orientation.signs 8 0x865486a285a28652821082a6216580658194619486549154815460525041)) = box36647_7_gram142_run0 := by decide +kernel

private def box36647_7_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram142_run0.bind (run row36647Orientation.signs 7 0x865486a285a28652821082a62165))).map Grid.toRows)
private def box36647_7_gram142_run8 : Option (Grid 11) := box36647_7_gram142_run8Rows.map Grid.ofRows
private theorem box36647_7_gram142_run8_eq : (box36647_7_gram142_run0.bind (run row36647Orientation.signs 7 0x865486a285a28652821082a62165)) = box36647_7_gram142_run8 := by decide +kernel

private theorem box36647_7_gram142_run : box36647_7_gram141_left.bind (run row36647Orientation.signs 15 0x865486a285a28652821082a6216580658194619486549154815460525041) = box36647_7_gram142_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x865486a285a28652821082a6216580658194619486549154815460525041 box36647_7_gram142_run0_eq (box36647_7_gram142_run8_eq)

def box36647_7_gram142 : Tree 11 := .close 15 0x865486a285a28652821082a6216580658194619486549154815460525041
private theorem box36647_7_gram142_checked : box36647_7_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram141_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram142_run (by decide +kernel)

private def box36647_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram141_right.bind (run row36647Orientation.signs 8 0x91546152426521656194956491544251))).map Grid.toRows)
private def box36647_7_gram143_run0 : Option (Grid 11) := box36647_7_gram143_run0Rows.map Grid.ofRows
private theorem box36647_7_gram143_run0_eq : (box36647_7_gram141_right.bind (run row36647Orientation.signs 8 0x91546152426521656194956491544251)) = box36647_7_gram143_run0 := by decide +kernel

private theorem box36647_7_gram143_run : box36647_7_gram141_right.bind (run row36647Orientation.signs 8 0x91546152426521656194956491544251) = box36647_7_gram143_run0 :=
  box36647_7_gram143_run0_eq

private def box36647_7_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram143_run0 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram143_left : Option (Grid 11) := box36647_7_gram143_leftRows.map Grid.ofRows
private theorem box36647_7_gram143_left_eq : splitChild? row36647Orientation.signs box36647_7_gram143_run0 0 0 4 6 (-184985290096839) false = box36647_7_gram143_left := by decide +kernel

private def box36647_7_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram143_run0 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram143_right : Option (Grid 11) := box36647_7_gram143_rightRows.map Grid.ofRows
private theorem box36647_7_gram143_right_eq : splitChild? row36647Orientation.signs box36647_7_gram143_run0 0 0 4 6 (-184985290096839) true = box36647_7_gram143_right := by decide +kernel

private def box36647_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram143_left.bind (run row36647Orientation.signs 8 0x408140515021218081208210806581948654825491546052506185a682a681a6869461949564))).map Grid.toRows)
private def box36647_7_gram144_run0 : Option (Grid 11) := box36647_7_gram144_run0Rows.map Grid.ofRows
private theorem box36647_7_gram144_run0_eq : (box36647_7_gram143_left.bind (run row36647Orientation.signs 8 0x408140515021218081208210806581948654825491546052506185a682a681a6869461949564)) = box36647_7_gram144_run0 := by decide +kernel

private def box36647_7_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram144_run0.bind (run row36647Orientation.signs 8 0x40814051502121808120821080658194865482549154))).map Grid.toRows)
private def box36647_7_gram144_run8 : Option (Grid 11) := box36647_7_gram144_run8Rows.map Grid.ofRows
private theorem box36647_7_gram144_run8_eq : (box36647_7_gram144_run0.bind (run row36647Orientation.signs 8 0x40814051502121808120821080658194865482549154)) = box36647_7_gram144_run8 := by decide +kernel

private def box36647_7_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram144_run8.bind (run row36647Orientation.signs 3 0x408140515021))).map Grid.toRows)
private def box36647_7_gram144_run16 : Option (Grid 11) := box36647_7_gram144_run16Rows.map Grid.ofRows
private theorem box36647_7_gram144_run16_eq : (box36647_7_gram144_run8.bind (run row36647Orientation.signs 3 0x408140515021)) = box36647_7_gram144_run16 := by decide +kernel

private theorem box36647_7_gram144_run : box36647_7_gram143_left.bind (run row36647Orientation.signs 19 0x408140515021218081208210806581948654825491546052506185a682a681a6869461949564) = box36647_7_gram144_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x408140515021218081208210806581948654825491546052506185a682a681a6869461949564 box36647_7_gram144_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40814051502121808120821080658194865482549154 box36647_7_gram144_run8_eq (box36647_7_gram144_run16_eq))

def box36647_7_gram144 : Tree 11 := .close 19 0x408140515021218081208210806581948654825491546052506185a682a681a6869461949564
private theorem box36647_7_gram144_checked : box36647_7_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram143_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram144_run (by decide +kernel)

private def box36647_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram143_right.bind (run row36647Orientation.signs 8 0x504240818120821082a681a6508642652165806561948564865460525061))).map Grid.toRows)
private def box36647_7_gram145_run0 : Option (Grid 11) := box36647_7_gram145_run0Rows.map Grid.ofRows
private theorem box36647_7_gram145_run0_eq : (box36647_7_gram143_right.bind (run row36647Orientation.signs 8 0x504240818120821082a681a6508642652165806561948564865460525061)) = box36647_7_gram145_run0 := by decide +kernel

private def box36647_7_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram145_run0.bind (run row36647Orientation.signs 7 0x504240818120821082a681a65086))).map Grid.toRows)
private def box36647_7_gram145_run8 : Option (Grid 11) := box36647_7_gram145_run8Rows.map Grid.ofRows
private theorem box36647_7_gram145_run8_eq : (box36647_7_gram145_run0.bind (run row36647Orientation.signs 7 0x504240818120821082a681a65086)) = box36647_7_gram145_run8 := by decide +kernel

private theorem box36647_7_gram145_run : box36647_7_gram143_right.bind (run row36647Orientation.signs 15 0x504240818120821082a681a6508642652165806561948564865460525061) = box36647_7_gram145_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x504240818120821082a681a6508642652165806561948564865460525061 box36647_7_gram145_run0_eq (box36647_7_gram145_run8_eq)

def box36647_7_gram145 : Tree 11 := .close 15 0x504240818120821082a681a6508642652165806561948564865460525061
private theorem box36647_7_gram145_checked : box36647_7_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram143_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram145_run (by decide +kernel)

def box36647_7_gram143 : Tree 11 := .split 8 0x91546152426521656194956491544251 4 6 (-184985290096839) box36647_7_gram144 box36647_7_gram145
private theorem box36647_7_gram143_checked : box36647_7_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram141_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram143_run box36647_7_gram143_left_eq box36647_7_gram143_right_eq box36647_7_gram144_checked box36647_7_gram145_checked

def box36647_7_gram141 : Tree 11 := .split 18 0x85a6865485a6865485a6865485a6865485a6865485a6865485a621a6a265956450626152 4 5 (7586189036170) box36647_7_gram142 box36647_7_gram143
private theorem box36647_7_gram141_checked : box36647_7_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram135_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram141_run box36647_7_gram141_left_eq box36647_7_gram141_right_eq box36647_7_gram142_checked box36647_7_gram143_checked

def box36647_7_gram135 : Tree 11 := .split 7 0x86a4a465a45221a6a26542655062 5 6 (134299832650932) box36647_7_gram136 box36647_7_gram141
private theorem box36647_7_gram135_checked : box36647_7_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram129_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram135_run box36647_7_gram135_left_eq box36647_7_gram135_right_eq box36647_7_gram136_checked box36647_7_gram141_checked

def box36647_7_gram129 : Tree 11 := .split 3 0x42a686946194 5 6 (121628468289456) box36647_7_gram130 box36647_7_gram135
private theorem box36647_7_gram129_checked : box36647_7_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram128_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram129_run box36647_7_gram129_left_eq box36647_7_gram129_right_eq box36647_7_gram130_checked box36647_7_gram135_checked

private def box36647_7_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram128_right.bind (run row36647Orientation.signs 8 0x2165615221a686a461949154615221a6a465619498649564))).map Grid.toRows)
private def box36647_7_gram146_run0 : Option (Grid 11) := box36647_7_gram146_run0Rows.map Grid.ofRows
private theorem box36647_7_gram146_run0_eq : (box36647_7_gram128_right.bind (run row36647Orientation.signs 8 0x2165615221a686a461949154615221a6a465619498649564)) = box36647_7_gram146_run0 := by decide +kernel

private def box36647_7_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram146_run0.bind (run row36647Orientation.signs 4 0x2165615221a686a4))).map Grid.toRows)
private def box36647_7_gram146_run8 : Option (Grid 11) := box36647_7_gram146_run8Rows.map Grid.ofRows
private theorem box36647_7_gram146_run8_eq : (box36647_7_gram146_run0.bind (run row36647Orientation.signs 4 0x2165615221a686a4)) = box36647_7_gram146_run8 := by decide +kernel

private theorem box36647_7_gram146_run : box36647_7_gram128_right.bind (run row36647Orientation.signs 12 0x2165615221a686a461949154615221a6a465619498649564) = box36647_7_gram146_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x2165615221a686a461949154615221a6a465619498649564 box36647_7_gram146_run0_eq (box36647_7_gram146_run8_eq)

private def box36647_7_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram146_run8 0 0 5 6 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram146_left : Option (Grid 11) := box36647_7_gram146_leftRows.map Grid.ofRows
private theorem box36647_7_gram146_left_eq : splitChild? row36647Orientation.signs box36647_7_gram146_run8 0 0 5 6 (121628468289456) false = box36647_7_gram146_left := by decide +kernel

private def box36647_7_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram146_run8 0 0 5 6 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram146_right : Option (Grid 11) := box36647_7_gram146_rightRows.map Grid.ofRows
private theorem box36647_7_gram146_right_eq : splitChild? row36647Orientation.signs box36647_7_gram146_run8 0 0 5 6 (121628468289456) true = box36647_7_gram146_right := by decide +kernel

private def box36647_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram146_left.bind (run row36647Orientation.signs 8 0x32103120321060525061a052605286a150615021312043a8a465a265a1652165819491646152))).map Grid.toRows)
private def box36647_7_gram147_run0 : Option (Grid 11) := box36647_7_gram147_run0Rows.map Grid.ofRows
private theorem box36647_7_gram147_run0_eq : (box36647_7_gram146_left.bind (run row36647Orientation.signs 8 0x32103120321060525061a052605286a150615021312043a8a465a265a1652165819491646152)) = box36647_7_gram147_run0 := by decide +kernel

private def box36647_7_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram147_run0.bind (run row36647Orientation.signs 8 0x32103120321060525061a052605286a1506150213120))).map Grid.toRows)
private def box36647_7_gram147_run8 : Option (Grid 11) := box36647_7_gram147_run8Rows.map Grid.ofRows
private theorem box36647_7_gram147_run8_eq : (box36647_7_gram147_run0.bind (run row36647Orientation.signs 8 0x32103120321060525061a052605286a1506150213120)) = box36647_7_gram147_run8 := by decide +kernel

private def box36647_7_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram147_run8.bind (run row36647Orientation.signs 3 0x321031203210))).map Grid.toRows)
private def box36647_7_gram147_run16 : Option (Grid 11) := box36647_7_gram147_run16Rows.map Grid.ofRows
private theorem box36647_7_gram147_run16_eq : (box36647_7_gram147_run8.bind (run row36647Orientation.signs 3 0x321031203210)) = box36647_7_gram147_run16 := by decide +kernel

private theorem box36647_7_gram147_run : box36647_7_gram146_left.bind (run row36647Orientation.signs 19 0x32103120321060525061a052605286a150615021312043a8a465a265a1652165819491646152) = box36647_7_gram147_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x32103120321060525061a052605286a150615021312043a8a465a265a1652165819491646152 box36647_7_gram147_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x32103120321060525061a052605286a1506150213120 box36647_7_gram147_run8_eq (box36647_7_gram147_run16_eq))

private def box36647_7_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram147_run16 0 0 4 6 (-159642561373887) false).map Grid.toRows)
private def box36647_7_gram147_left : Option (Grid 11) := box36647_7_gram147_leftRows.map Grid.ofRows
private theorem box36647_7_gram147_left_eq : splitChild? row36647Orientation.signs box36647_7_gram147_run16 0 0 4 6 (-159642561373887) false = box36647_7_gram147_left := by decide +kernel

private def box36647_7_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram147_run16 0 0 4 6 (-159642561373887) true).map Grid.toRows)
private def box36647_7_gram147_right : Option (Grid 11) := box36647_7_gram147_rightRows.map Grid.ofRows
private theorem box36647_7_gram147_right_eq : splitChild? row36647Orientation.signs box36647_7_gram147_run16 0 0 4 6 (-159642561373887) true = box36647_7_gram147_right := by decide +kernel

private def box36647_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram147_left.bind (run row36647Orientation.signs 8 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984a964986485649254605286a190a150614051a021502185a642a6a4654265a1652165869481946194a964986495649164))).map Grid.toRows)
private def box36647_7_gram148_run0 : Option (Grid 11) := box36647_7_gram148_run0Rows.map Grid.ofRows
private theorem box36647_7_gram148_run0_eq : (box36647_7_gram147_left.bind (run row36647Orientation.signs 8 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984a964986485649254605286a190a150614051a021502185a642a6a4654265a1652165869481946194a964986495649164)) = box36647_7_gram148_run0 := by decide +kernel

private def box36647_7_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram148_run0.bind (run row36647Orientation.signs 8 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984a964986485649254605286a190a150614051a021502185a642a6a4654265a165))).map Grid.toRows)
private def box36647_7_gram148_run8 : Option (Grid 11) := box36647_7_gram148_run8Rows.map Grid.ofRows
private theorem box36647_7_gram148_run8_eq : (box36647_7_gram148_run0.bind (run row36647Orientation.signs 8 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984a964986485649254605286a190a150614051a021502185a642a6a4654265a165)) = box36647_7_gram148_run8 := by decide +kernel

private def box36647_7_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram148_run8.bind (run row36647Orientation.signs 8 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984a964986485649254605286a190a15061))).map Grid.toRows)
private def box36647_7_gram148_run16 : Option (Grid 11) := box36647_7_gram148_run16Rows.map Grid.ofRows
private theorem box36647_7_gram148_run16_eq : (box36647_7_gram148_run8.bind (run row36647Orientation.signs 8 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984a964986485649254605286a190a15061)) = box36647_7_gram148_run16 := by decide +kernel

private def box36647_7_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram148_run16.bind (run row36647Orientation.signs 8 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984))).map Grid.toRows)
private def box36647_7_gram148_run24 : Option (Grid 11) := box36647_7_gram148_run24Rows.map Grid.ofRows
private theorem box36647_7_gram148_run24_eq : (box36647_7_gram148_run16.bind (run row36647Orientation.signs 8 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984)) = box36647_7_gram148_run24 := by decide +kernel

private def box36647_7_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram148_run24.bind (run row36647Orientation.signs 8 0x98a2a98282303254809243828210539782a69864865480929382))).map Grid.toRows)
private def box36647_7_gram148_run32 : Option (Grid 11) := box36647_7_gram148_run32Rows.map Grid.ofRows
private theorem box36647_7_gram148_run32_eq : (box36647_7_gram148_run24.bind (run row36647Orientation.signs 8 0x98a2a98282303254809243828210539782a69864865480929382)) = box36647_7_gram148_run32 := by decide +kernel

private def box36647_7_gram148_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram148_run32.bind (run row36647Orientation.signs 5 0x98a2a982823032548092))).map Grid.toRows)
private def box36647_7_gram148_run40 : Option (Grid 11) := box36647_7_gram148_run40Rows.map Grid.ofRows
private theorem box36647_7_gram148_run40_eq : (box36647_7_gram148_run32.bind (run row36647Orientation.signs 5 0x98a2a982823032548092)) = box36647_7_gram148_run40 := by decide +kernel

private theorem box36647_7_gram148_run : box36647_7_gram147_left.bind (run row36647Orientation.signs 45 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984a964986485649254605286a190a150614051a021502185a642a6a4654265a1652165869481946194a964986495649164) = box36647_7_gram148_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984a964986485649254605286a190a150614051a021502185a642a6a4654265a1652165869481946194a964986495649164 box36647_7_gram148_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984a964986485649254605286a190a150614051a021502185a642a6a4654265a165 box36647_7_gram148_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984a964986485649254605286a190a15061 box36647_7_gram148_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984 box36647_7_gram148_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x98a2a98282303254809243828210539782a69864865480929382 box36647_7_gram148_run32_eq (box36647_7_gram148_run40_eq)))))

def box36647_7_gram148 : Tree 11 := .close 45 0x98a2a98282303254809243828210539782a698648654809293829041821085a682a681a680658194a984a964986485649254605286a190a150614051a021502185a642a6a4654265a1652165869481946194a964986495649164
private theorem box36647_7_gram148_checked : box36647_7_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram147_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram148_run (by decide +kernel)

private def box36647_7_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram147_right.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a982a68194a96498648164925486a180614051502181a942a67495a4654265a165216586a481946194a964986495649164))).map Grid.toRows)
private def box36647_7_gram149_run0 : Option (Grid 11) := box36647_7_gram149_run0Rows.map Grid.ofRows
private theorem box36647_7_gram149_run0_eq : (box36647_7_gram147_right.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a982a68194a96498648164925486a180614051502181a942a67495a4654265a165216586a481946194a964986495649164)) = box36647_7_gram149_run0 := by decide +kernel

private def box36647_7_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram149_run0.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a982a68194a96498648164925486a180614051502181a942a67495a4654265a165))).map Grid.toRows)
private def box36647_7_gram149_run8 : Option (Grid 11) := box36647_7_gram149_run8Rows.map Grid.ofRows
private theorem box36647_7_gram149_run8_eq : (box36647_7_gram149_run0.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a982a68194a96498648164925486a180614051502181a942a67495a4654265a165)) = box36647_7_gram149_run8 := by decide +kernel

private def box36647_7_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram149_run8.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a982a68194a96498648164925486a18061))).map Grid.toRows)
private def box36647_7_gram149_run16 : Option (Grid 11) := box36647_7_gram149_run16Rows.map Grid.ofRows
private theorem box36647_7_gram149_run16_eq : (box36647_7_gram149_run8.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a982a68194a96498648164925486a18061)) = box36647_7_gram149_run16 := by decide +kernel

private def box36647_7_gram149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram149_run16.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a9))).map Grid.toRows)
private def box36647_7_gram149_run24 : Option (Grid 11) := box36647_7_gram149_run24Rows.map Grid.ofRows
private theorem box36647_7_gram149_run24_eq : (box36647_7_gram149_run16.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a9)) = box36647_7_gram149_run24 := by decide +kernel

private def box36647_7_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram149_run24.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a0847083874290418290823042103254a0628061406190414210539740659864816492549382))).map Grid.toRows)
private def box36647_7_gram149_run32 : Option (Grid 11) := box36647_7_gram149_run32Rows.map Grid.ofRows
private theorem box36647_7_gram149_run32_eq : (box36647_7_gram149_run24.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a0847083874290418290823042103254a0628061406190414210539740659864816492549382)) = box36647_7_gram149_run32 := by decide +kernel

private def box36647_7_gram149_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram149_run32.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061))).map Grid.toRows)
private def box36647_7_gram149_run40 : Option (Grid 11) := box36647_7_gram149_run40Rows.map Grid.ofRows
private theorem box36647_7_gram149_run40_eq : (box36647_7_gram149_run32.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061)) = box36647_7_gram149_run40 := by decide +kernel

private def box36647_7_gram149_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram149_run40.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a08470838742))).map Grid.toRows)
private def box36647_7_gram149_run48 : Option (Grid 11) := box36647_7_gram149_run48Rows.map Grid.ofRows
private theorem box36647_7_gram149_run48_eq : (box36647_7_gram149_run40.bind (run row36647Orientation.signs 8 0x605260a1a120a210a09850979075a08470838742)) = box36647_7_gram149_run48 := by decide +kernel

private def box36647_7_gram149_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram149_run48.bind (run row36647Orientation.signs 2 0x605260a1))).map Grid.toRows)
private def box36647_7_gram149_run56 : Option (Grid 11) := box36647_7_gram149_run56Rows.map Grid.ofRows
private theorem box36647_7_gram149_run56_eq : (box36647_7_gram149_run48.bind (run row36647Orientation.signs 2 0x605260a1)) = box36647_7_gram149_run56 := by decide +kernel

private theorem box36647_7_gram149_run : box36647_7_gram147_right.bind (run row36647Orientation.signs 58 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a982a68194a96498648164925486a180614051502181a942a67495a4654265a165216586a481946194a964986495649164) = box36647_7_gram149_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a982a68194a96498648164925486a180614051502181a942a67495a4654265a165216586a481946194a964986495649164 box36647_7_gram149_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a982a68194a96498648164925486a180614051502181a942a67495a4654265a165 box36647_7_gram149_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a982a68194a96498648164925486a18061 box36647_7_gram149_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a9 box36647_7_gram149_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x605260a1a120a210a09850979075a0847083874290418290823042103254a0628061406190414210539740659864816492549382 box36647_7_gram149_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061 box36647_7_gram149_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x605260a1a120a210a09850979075a08470838742 box36647_7_gram149_run48_eq (box36647_7_gram149_run56_eq)))))))

def box36647_7_gram149 : Tree 11 := .close 58 0x605260a1a120a210a09850979075a0847083874290418290823042103254a06280614061904142105397406598648164925493825062605286a1506160418210421082a982a68194a96498648164925486a180614051502181a942a67495a4654265a165216586a481946194a964986495649164
private theorem box36647_7_gram149_checked : box36647_7_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram147_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram149_run (by decide +kernel)

def box36647_7_gram147 : Tree 11 := .split 19 0x32103120321060525061a052605286a150615021312043a8a465a265a1652165819491646152 4 6 (-159642561373887) box36647_7_gram148 box36647_7_gram149
private theorem box36647_7_gram147_checked : box36647_7_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram146_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram147_run box36647_7_gram147_left_eq box36647_7_gram147_right_eq box36647_7_gram148_checked box36647_7_gram149_checked

private def box36647_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram146_right.bind (run row36647Orientation.signs 1 0xa465))).map Grid.toRows)
private def box36647_7_gram150_run0 : Option (Grid 11) := box36647_7_gram150_run0Rows.map Grid.ofRows
private theorem box36647_7_gram150_run0_eq : (box36647_7_gram146_right.bind (run row36647Orientation.signs 1 0xa465)) = box36647_7_gram150_run0 := by decide +kernel

private theorem box36647_7_gram150_run : box36647_7_gram146_right.bind (run row36647Orientation.signs 1 0xa465) = box36647_7_gram150_run0 :=
  box36647_7_gram150_run0_eq

private def box36647_7_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram150_run0 0 0 4 6 (-159642561373887) false).map Grid.toRows)
private def box36647_7_gram150_left : Option (Grid 11) := box36647_7_gram150_leftRows.map Grid.ofRows
private theorem box36647_7_gram150_left_eq : splitChild? row36647Orientation.signs box36647_7_gram150_run0 0 0 4 6 (-159642561373887) false = box36647_7_gram150_left := by decide +kernel

private def box36647_7_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram150_run0 0 0 4 6 (-159642561373887) true).map Grid.toRows)
private def box36647_7_gram150_right : Option (Grid 11) := box36647_7_gram150_rightRows.map Grid.ofRows
private theorem box36647_7_gram150_right_eq : splitChild? row36647Orientation.signs box36647_7_gram150_run0 0 0 4 6 (-159642561373887) true = box36647_7_gram150_right := by decide +kernel

private def box36647_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram150_left.bind (run row36647Orientation.signs 8 0x85a681a68654806185a681a6865485a6865485a6865485a686546052506185a680658194856491648654615260525061502185a642a6216586a486946194))).map Grid.toRows)
private def box36647_7_gram151_run0 : Option (Grid 11) := box36647_7_gram151_run0Rows.map Grid.ofRows
private theorem box36647_7_gram151_run0_eq : (box36647_7_gram150_left.bind (run row36647Orientation.signs 8 0x85a681a68654806185a681a6865485a6865485a6865485a686546052506185a680658194856491648654615260525061502185a642a6216586a486946194)) = box36647_7_gram151_run0 := by decide +kernel

private def box36647_7_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram151_run0.bind (run row36647Orientation.signs 8 0x85a681a68654806185a681a6865485a6865485a6865485a686546052506185a68065819485649164865461526052))).map Grid.toRows)
private def box36647_7_gram151_run8 : Option (Grid 11) := box36647_7_gram151_run8Rows.map Grid.ofRows
private theorem box36647_7_gram151_run8_eq : (box36647_7_gram151_run0.bind (run row36647Orientation.signs 8 0x85a681a68654806185a681a6865485a6865485a6865485a686546052506185a68065819485649164865461526052)) = box36647_7_gram151_run8 := by decide +kernel

private def box36647_7_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram151_run8.bind (run row36647Orientation.signs 8 0x85a681a68654806185a681a6865485a6865485a6865485a6865460525061))).map Grid.toRows)
private def box36647_7_gram151_run16 : Option (Grid 11) := box36647_7_gram151_run16Rows.map Grid.ofRows
private theorem box36647_7_gram151_run16_eq : (box36647_7_gram151_run8.bind (run row36647Orientation.signs 8 0x85a681a68654806185a681a6865485a6865485a6865485a6865460525061)) = box36647_7_gram151_run16 := by decide +kernel

private def box36647_7_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram151_run16.bind (run row36647Orientation.signs 7 0x85a681a68654806185a681a68654))).map Grid.toRows)
private def box36647_7_gram151_run24 : Option (Grid 11) := box36647_7_gram151_run24Rows.map Grid.ofRows
private theorem box36647_7_gram151_run24_eq : (box36647_7_gram151_run16.bind (run row36647Orientation.signs 7 0x85a681a68654806185a681a68654)) = box36647_7_gram151_run24 := by decide +kernel

private theorem box36647_7_gram151_run : box36647_7_gram150_left.bind (run row36647Orientation.signs 31 0x85a681a68654806185a681a6865485a6865485a6865485a686546052506185a680658194856491648654615260525061502185a642a6216586a486946194) = box36647_7_gram151_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x85a681a68654806185a681a6865485a6865485a6865485a686546052506185a680658194856491648654615260525061502185a642a6216586a486946194 box36647_7_gram151_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x85a681a68654806185a681a6865485a6865485a6865485a686546052506185a68065819485649164865461526052 box36647_7_gram151_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x85a681a68654806185a681a6865485a6865485a6865485a6865460525061 box36647_7_gram151_run16_eq (box36647_7_gram151_run24_eq)))

private def box36647_7_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram151_run24 0 0 5 6 (134299832650932) false).map Grid.toRows)
private def box36647_7_gram151_left : Option (Grid 11) := box36647_7_gram151_leftRows.map Grid.ofRows
private theorem box36647_7_gram151_left_eq : splitChild? row36647Orientation.signs box36647_7_gram151_run24 0 0 5 6 (134299832650932) false = box36647_7_gram151_left := by decide +kernel

private def box36647_7_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram151_run24 0 0 5 6 (134299832650932) true).map Grid.toRows)
private def box36647_7_gram151_right : Option (Grid 11) := box36647_7_gram151_rightRows.map Grid.ofRows
private theorem box36647_7_gram151_right_eq : splitChild? row36647Orientation.signs box36647_7_gram151_run24 0 0 5 6 (134299832650932) true = box36647_7_gram151_right := by decide +kernel

private def box36647_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram151_left.bind (run row36647Orientation.signs 8 0xa86586a285a28562865286a1821085a682a681a6a265a16581949864916486546152))).map Grid.toRows)
private def box36647_7_gram152_run0 : Option (Grid 11) := box36647_7_gram152_run0Rows.map Grid.ofRows
private theorem box36647_7_gram152_run0_eq : (box36647_7_gram151_left.bind (run row36647Orientation.signs 8 0xa86586a285a28562865286a1821085a682a681a6a265a16581949864916486546152)) = box36647_7_gram152_run0 := by decide +kernel

private def box36647_7_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram152_run0.bind (run row36647Orientation.signs 8 0xa86586a285a28562865286a1821085a682a6))).map Grid.toRows)
private def box36647_7_gram152_run8 : Option (Grid 11) := box36647_7_gram152_run8Rows.map Grid.ofRows
private theorem box36647_7_gram152_run8_eq : (box36647_7_gram152_run0.bind (run row36647Orientation.signs 8 0xa86586a285a28562865286a1821085a682a6)) = box36647_7_gram152_run8 := by decide +kernel

private def box36647_7_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram152_run8.bind (run row36647Orientation.signs 1 0xa865))).map Grid.toRows)
private def box36647_7_gram152_run16 : Option (Grid 11) := box36647_7_gram152_run16Rows.map Grid.ofRows
private theorem box36647_7_gram152_run16_eq : (box36647_7_gram152_run8.bind (run row36647Orientation.signs 1 0xa865)) = box36647_7_gram152_run16 := by decide +kernel

private theorem box36647_7_gram152_run : box36647_7_gram151_left.bind (run row36647Orientation.signs 17 0xa86586a285a28562865286a1821085a682a681a6a265a16581949864916486546152) = box36647_7_gram152_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0xa86586a285a28562865286a1821085a682a681a6a265a16581949864916486546152 box36647_7_gram152_run0_eq (run_from_eq row36647Orientation.signs 8 1 0xa86586a285a28562865286a1821085a682a6 box36647_7_gram152_run8_eq (box36647_7_gram152_run16_eq))

def box36647_7_gram152 : Tree 11 := .close 17 0xa86586a285a28562865286a1821085a682a681a6a265a16581949864916486546152
private theorem box36647_7_gram152_checked : box36647_7_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram151_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram152_run (by decide +kernel)

private def box36647_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram151_right.bind (run row36647Orientation.signs 8 0x92a892a6928686a5a984a9649854a48286528542821042a885a682a681a6a465a2654265a1658065819495649164865450626152605250618210))).map Grid.toRows)
private def box36647_7_gram153_run0 : Option (Grid 11) := box36647_7_gram153_run0Rows.map Grid.ofRows
private theorem box36647_7_gram153_run0_eq : (box36647_7_gram151_right.bind (run row36647Orientation.signs 8 0x92a892a6928686a5a984a9649854a48286528542821042a885a682a681a6a465a2654265a1658065819495649164865450626152605250618210)) = box36647_7_gram153_run0 := by decide +kernel

private def box36647_7_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram153_run0.bind (run row36647Orientation.signs 8 0x92a892a6928686a5a984a9649854a48286528542821042a885a682a681a6a465a2654265a16580658194))).map Grid.toRows)
private def box36647_7_gram153_run8 : Option (Grid 11) := box36647_7_gram153_run8Rows.map Grid.ofRows
private theorem box36647_7_gram153_run8_eq : (box36647_7_gram153_run0.bind (run row36647Orientation.signs 8 0x92a892a6928686a5a984a9649854a48286528542821042a885a682a681a6a465a2654265a16580658194)) = box36647_7_gram153_run8 := by decide +kernel

private def box36647_7_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram153_run8.bind (run row36647Orientation.signs 8 0x92a892a6928686a5a984a9649854a48286528542821042a885a6))).map Grid.toRows)
private def box36647_7_gram153_run16 : Option (Grid 11) := box36647_7_gram153_run16Rows.map Grid.ofRows
private theorem box36647_7_gram153_run16_eq : (box36647_7_gram153_run8.bind (run row36647Orientation.signs 8 0x92a892a6928686a5a984a9649854a48286528542821042a885a6)) = box36647_7_gram153_run16 := by decide +kernel

private def box36647_7_gram153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram153_run16.bind (run row36647Orientation.signs 5 0x92a892a6928686a5a984))).map Grid.toRows)
private def box36647_7_gram153_run24 : Option (Grid 11) := box36647_7_gram153_run24Rows.map Grid.ofRows
private theorem box36647_7_gram153_run24_eq : (box36647_7_gram153_run16.bind (run row36647Orientation.signs 5 0x92a892a6928686a5a984)) = box36647_7_gram153_run24 := by decide +kernel

private theorem box36647_7_gram153_run : box36647_7_gram151_right.bind (run row36647Orientation.signs 29 0x92a892a6928686a5a984a9649854a48286528542821042a885a682a681a6a465a2654265a1658065819495649164865450626152605250618210) = box36647_7_gram153_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x92a892a6928686a5a984a9649854a48286528542821042a885a682a681a6a465a2654265a1658065819495649164865450626152605250618210 box36647_7_gram153_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x92a892a6928686a5a984a9649854a48286528542821042a885a682a681a6a465a2654265a16580658194 box36647_7_gram153_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x92a892a6928686a5a984a9649854a48286528542821042a885a6 box36647_7_gram153_run16_eq (box36647_7_gram153_run24_eq)))

def box36647_7_gram153 : Tree 11 := .close 29 0x92a892a6928686a5a984a9649854a48286528542821042a885a682a681a6a465a2654265a1658065819495649164865450626152605250618210
private theorem box36647_7_gram153_checked : box36647_7_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram151_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram153_run (by decide +kernel)

def box36647_7_gram151 : Tree 11 := .split 31 0x85a681a68654806185a681a6865485a6865485a6865485a686546052506185a680658194856491648654615260525061502185a642a6216586a486946194 5 6 (134299832650932) box36647_7_gram152 box36647_7_gram153
private theorem box36647_7_gram151_checked : box36647_7_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram150_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram151_run box36647_7_gram151_left_eq box36647_7_gram151_right_eq box36647_7_gram152_checked box36647_7_gram153_checked

private def box36647_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram150_right.bind (run row36647Orientation.signs 8 0x86a1904140658194986460525061916461525021216586a46194))).map Grid.toRows)
private def box36647_7_gram154_run0 : Option (Grid 11) := box36647_7_gram154_run0Rows.map Grid.ofRows
private theorem box36647_7_gram154_run0_eq : (box36647_7_gram150_right.bind (run row36647Orientation.signs 8 0x86a1904140658194986460525061916461525021216586a46194)) = box36647_7_gram154_run0 := by decide +kernel

private def box36647_7_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram154_run0.bind (run row36647Orientation.signs 5 0x86a19041406581949864))).map Grid.toRows)
private def box36647_7_gram154_run8 : Option (Grid 11) := box36647_7_gram154_run8Rows.map Grid.ofRows
private theorem box36647_7_gram154_run8_eq : (box36647_7_gram154_run0.bind (run row36647Orientation.signs 5 0x86a19041406581949864)) = box36647_7_gram154_run8 := by decide +kernel

private theorem box36647_7_gram154_run : box36647_7_gram150_right.bind (run row36647Orientation.signs 13 0x86a1904140658194986460525061916461525021216586a46194) = box36647_7_gram154_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x86a1904140658194986460525061916461525021216586a46194 box36647_7_gram154_run0_eq (box36647_7_gram154_run8_eq)

private def box36647_7_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram154_run8 0 0 5 6 (134299832650932) false).map Grid.toRows)
private def box36647_7_gram154_left : Option (Grid 11) := box36647_7_gram154_leftRows.map Grid.ofRows
private theorem box36647_7_gram154_left_eq : splitChild? row36647Orientation.signs box36647_7_gram154_run8 0 0 5 6 (134299832650932) false = box36647_7_gram154_left := by decide +kernel

private def box36647_7_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram154_run8 0 0 5 6 (134299832650932) true).map Grid.toRows)
private def box36647_7_gram154_right : Option (Grid 11) := box36647_7_gram154_rightRows.map Grid.ofRows
private theorem box36647_7_gram154_right_eq : splitChild? row36647Orientation.signs box36647_7_gram154_run8 0 0 5 6 (134299832650932) true = box36647_7_gram154_right := by decide +kernel

private def box36647_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram154_left.bind (run row36647Orientation.signs 8 0x90a8a098a065a084a96498645062605280615061406190416041a4654065615260525061))).map Grid.toRows)
private def box36647_7_gram155_run0 : Option (Grid 11) := box36647_7_gram155_run0Rows.map Grid.ofRows
private theorem box36647_7_gram155_run0_eq : (box36647_7_gram154_left.bind (run row36647Orientation.signs 8 0x90a8a098a065a084a96498645062605280615061406190416041a4654065615260525061)) = box36647_7_gram155_run0 := by decide +kernel

private def box36647_7_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram155_run0.bind (run row36647Orientation.signs 8 0x90a8a098a065a084a96498645062605280615061))).map Grid.toRows)
private def box36647_7_gram155_run8 : Option (Grid 11) := box36647_7_gram155_run8Rows.map Grid.ofRows
private theorem box36647_7_gram155_run8_eq : (box36647_7_gram155_run0.bind (run row36647Orientation.signs 8 0x90a8a098a065a084a96498645062605280615061)) = box36647_7_gram155_run8 := by decide +kernel

private def box36647_7_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram155_run8.bind (run row36647Orientation.signs 2 0x90a8a098))).map Grid.toRows)
private def box36647_7_gram155_run16 : Option (Grid 11) := box36647_7_gram155_run16Rows.map Grid.ofRows
private theorem box36647_7_gram155_run16_eq : (box36647_7_gram155_run8.bind (run row36647Orientation.signs 2 0x90a8a098)) = box36647_7_gram155_run16 := by decide +kernel

private theorem box36647_7_gram155_run : box36647_7_gram154_left.bind (run row36647Orientation.signs 18 0x90a8a098a065a084a96498645062605280615061406190416041a4654065615260525061) = box36647_7_gram155_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x90a8a098a065a084a96498645062605280615061406190416041a4654065615260525061 box36647_7_gram155_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x90a8a098a065a084a96498645062605280615061 box36647_7_gram155_run8_eq (box36647_7_gram155_run16_eq))

def box36647_7_gram155 : Tree 11 := .close 18 0x90a8a098a065a084a96498645062605280615061406190416041a4654065615260525061
private theorem box36647_7_gram155_checked : box36647_7_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram154_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram155_run (by decide +kernel)

private def box36647_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram154_right.bind (run row36647Orientation.signs 8 0xa0989086a065a084a96498645062605286a1506140619041604181608096a465a165406581949164615260525061))).map Grid.toRows)
private def box36647_7_gram156_run0 : Option (Grid 11) := box36647_7_gram156_run0Rows.map Grid.ofRows
private theorem box36647_7_gram156_run0_eq : (box36647_7_gram154_right.bind (run row36647Orientation.signs 8 0xa0989086a065a084a96498645062605286a1506140619041604181608096a465a165406581949164615260525061)) = box36647_7_gram156_run0 := by decide +kernel

private def box36647_7_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram156_run0.bind (run row36647Orientation.signs 8 0xa0989086a065a084a96498645062605286a1506140619041604181608096))).map Grid.toRows)
private def box36647_7_gram156_run8 : Option (Grid 11) := box36647_7_gram156_run8Rows.map Grid.ofRows
private theorem box36647_7_gram156_run8_eq : (box36647_7_gram156_run0.bind (run row36647Orientation.signs 8 0xa0989086a065a084a96498645062605286a1506140619041604181608096)) = box36647_7_gram156_run8 := by decide +kernel

private def box36647_7_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram156_run8.bind (run row36647Orientation.signs 7 0xa0989086a065a084a96498645062))).map Grid.toRows)
private def box36647_7_gram156_run16 : Option (Grid 11) := box36647_7_gram156_run16Rows.map Grid.ofRows
private theorem box36647_7_gram156_run16_eq : (box36647_7_gram156_run8.bind (run row36647Orientation.signs 7 0xa0989086a065a084a96498645062)) = box36647_7_gram156_run16 := by decide +kernel

private theorem box36647_7_gram156_run : box36647_7_gram154_right.bind (run row36647Orientation.signs 23 0xa0989086a065a084a96498645062605286a1506140619041604181608096a465a165406581949164615260525061) = box36647_7_gram156_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa0989086a065a084a96498645062605286a1506140619041604181608096a465a165406581949164615260525061 box36647_7_gram156_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa0989086a065a084a96498645062605286a1506140619041604181608096 box36647_7_gram156_run8_eq (box36647_7_gram156_run16_eq))

def box36647_7_gram156 : Tree 11 := .close 23 0xa0989086a065a084a96498645062605286a1506140619041604181608096a465a165406581949164615260525061
private theorem box36647_7_gram156_checked : box36647_7_gram156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram154_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram156_run (by decide +kernel)

def box36647_7_gram154 : Tree 11 := .split 13 0x86a1904140658194986460525061916461525021216586a46194 5 6 (134299832650932) box36647_7_gram155 box36647_7_gram156
private theorem box36647_7_gram154_checked : box36647_7_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram150_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram154_run box36647_7_gram154_left_eq box36647_7_gram154_right_eq box36647_7_gram155_checked box36647_7_gram156_checked

def box36647_7_gram150 : Tree 11 := .split 1 0xa465 4 6 (-159642561373887) box36647_7_gram151 box36647_7_gram154
private theorem box36647_7_gram150_checked : box36647_7_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram146_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram150_run box36647_7_gram150_left_eq box36647_7_gram150_right_eq box36647_7_gram151_checked box36647_7_gram154_checked

def box36647_7_gram146 : Tree 11 := .split 12 0x2165615221a686a461949154615221a6a465619498649564 5 6 (121628468289456) box36647_7_gram147 box36647_7_gram150
private theorem box36647_7_gram146_checked : box36647_7_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram128_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram146_run box36647_7_gram146_left_eq box36647_7_gram146_right_eq box36647_7_gram147_checked box36647_7_gram150_checked

def box36647_7_gram128 : Tree 11 := .split 2 0x9154a451 4 6 (-172313925735363) box36647_7_gram129 box36647_7_gram146
theorem box36647_7_gram128_checked : box36647_7_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram127_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram128_run box36647_7_gram128_left_eq box36647_7_gram128_right_eq box36647_7_gram129_checked box36647_7_gram146_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
