module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_4_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram120_right.bind (run row36647Orientation.signs 5 0x927676a5a75221a5a265))).map Grid.toRows)
private def box36647_4_gram150_run0 : Option (Grid 11) := box36647_4_gram150_run0Rows.map Grid.ofRows
private theorem box36647_4_gram150_run0_eq : (box36647_4_gram120_right.bind (run row36647Orientation.signs 5 0x927676a5a75221a5a265)) = box36647_4_gram150_run0 := by decide +kernel

private theorem box36647_4_gram150_run : box36647_4_gram120_right.bind (run row36647Orientation.signs 5 0x927676a5a75221a5a265) = box36647_4_gram150_run0 :=
  box36647_4_gram150_run0_eq

private def box36647_4_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram150_run0 0 0 4 5 (16944069611682) false).map Grid.toRows)
private def box36647_4_gram150_left : Option (Grid 11) := box36647_4_gram150_leftRows.map Grid.ofRows
private theorem box36647_4_gram150_left_eq : splitChild? row36647Orientation.signs box36647_4_gram150_run0 0 0 4 5 (16944069611682) false = box36647_4_gram150_left := by decide +kernel

private def box36647_4_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram150_run0 0 0 4 5 (16944069611682) true).map Grid.toRows)
private def box36647_4_gram150_right : Option (Grid 11) := box36647_4_gram150_rightRows.map Grid.ofRows
private theorem box36647_4_gram150_right_eq : splitChild? row36647Orientation.signs box36647_4_gram150_run0 0 0 4 5 (16944069611682) true = box36647_4_gram150_right := by decide +kernel

private def box36647_4_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram150_left.bind (run row36647Orientation.signs 5 0x904140519154a4515041))).map Grid.toRows)
private def box36647_4_gram151_run0 : Option (Grid 11) := box36647_4_gram151_run0Rows.map Grid.ofRows
private theorem box36647_4_gram151_run0_eq : (box36647_4_gram150_left.bind (run row36647Orientation.signs 5 0x904140519154a4515041)) = box36647_4_gram151_run0 := by decide +kernel

private theorem box36647_4_gram151_run : box36647_4_gram150_left.bind (run row36647Orientation.signs 5 0x904140519154a4515041) = box36647_4_gram151_run0 :=
  box36647_4_gram151_run0_eq

private def box36647_4_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram151_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram151_left : Option (Grid 11) := box36647_4_gram151_leftRows.map Grid.ofRows
private theorem box36647_4_gram151_left_eq : splitChild? row36647Orientation.signs box36647_4_gram151_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram151_left := by decide +kernel

private def box36647_4_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram151_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram151_right : Option (Grid 11) := box36647_4_gram151_rightRows.map Grid.ofRows
private theorem box36647_4_gram151_right_eq : splitChild? row36647Orientation.signs box36647_4_gram151_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram151_right := by decide +kernel

private def box36647_4_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram151_left.bind (run row36647Orientation.signs 6 0x429692a6749686946194a964))).map Grid.toRows)
private def box36647_4_gram152_run0 : Option (Grid 11) := box36647_4_gram152_run0Rows.map Grid.ofRows
private theorem box36647_4_gram152_run0_eq : (box36647_4_gram151_left.bind (run row36647Orientation.signs 6 0x429692a6749686946194a964)) = box36647_4_gram152_run0 := by decide +kernel

private theorem box36647_4_gram152_run : box36647_4_gram151_left.bind (run row36647Orientation.signs 6 0x429692a6749686946194a964) = box36647_4_gram152_run0 :=
  box36647_4_gram152_run0_eq

private def box36647_4_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram152_run0 0 0 5 6 (183551131428281) false).map Grid.toRows)
private def box36647_4_gram152_left : Option (Grid 11) := box36647_4_gram152_leftRows.map Grid.ofRows
private theorem box36647_4_gram152_left_eq : splitChild? row36647Orientation.signs box36647_4_gram152_run0 0 0 5 6 (183551131428281) false = box36647_4_gram152_left := by decide +kernel

private def box36647_4_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram152_run0 0 0 5 6 (183551131428281) true).map Grid.toRows)
private def box36647_4_gram152_right : Option (Grid 11) := box36647_4_gram152_rightRows.map Grid.ofRows
private theorem box36647_4_gram152_right_eq : splitChild? row36647Orientation.signs box36647_4_gram152_run0 0 0 5 6 (183551131428281) true = box36647_4_gram152_right := by decide +kernel

private def box36647_4_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram152_left.bind (run row36647Orientation.signs 5 0x85a682a6427621a5a265))).map Grid.toRows)
private def box36647_4_gram153_run0 : Option (Grid 11) := box36647_4_gram153_run0Rows.map Grid.ofRows
private theorem box36647_4_gram153_run0_eq : (box36647_4_gram152_left.bind (run row36647Orientation.signs 5 0x85a682a6427621a5a265)) = box36647_4_gram153_run0 := by decide +kernel

private theorem box36647_4_gram153_run : box36647_4_gram152_left.bind (run row36647Orientation.signs 5 0x85a682a6427621a5a265) = box36647_4_gram153_run0 :=
  box36647_4_gram153_run0_eq

private def box36647_4_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram153_run0 0 0 4 5 (4128141779636) false).map Grid.toRows)
private def box36647_4_gram153_left : Option (Grid 11) := box36647_4_gram153_leftRows.map Grid.ofRows
private theorem box36647_4_gram153_left_eq : splitChild? row36647Orientation.signs box36647_4_gram153_run0 0 0 4 5 (4128141779636) false = box36647_4_gram153_left := by decide +kernel

private def box36647_4_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram153_run0 0 0 4 5 (4128141779636) true).map Grid.toRows)
private def box36647_4_gram153_right : Option (Grid 11) := box36647_4_gram153_rightRows.map Grid.ofRows
private theorem box36647_4_gram153_right_eq : splitChild? row36647Orientation.signs box36647_4_gram153_run0 0 0 4 5 (4128141779636) true = box36647_4_gram153_right := by decide +kernel

private def box36647_4_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram153_left.bind (run row36647Orientation.signs 8 0xa654a48242a88210421082a940a881a686a5a0848054a062506260528095a96498549054405185a686a5a465426561949564915481546154506260525041))).map Grid.toRows)
private def box36647_4_gram154_run0 : Option (Grid 11) := box36647_4_gram154_run0Rows.map Grid.ofRows
private theorem box36647_4_gram154_run0_eq : (box36647_4_gram153_left.bind (run row36647Orientation.signs 8 0xa654a48242a88210421082a940a881a686a5a0848054a062506260528095a96498549054405185a686a5a465426561949564915481546154506260525041)) = box36647_4_gram154_run0 := by decide +kernel

private def box36647_4_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram154_run0.bind (run row36647Orientation.signs 8 0xa654a48242a88210421082a940a881a686a5a0848054a062506260528095a96498549054405185a686a5a4654265))).map Grid.toRows)
private def box36647_4_gram154_run8 : Option (Grid 11) := box36647_4_gram154_run8Rows.map Grid.ofRows
private theorem box36647_4_gram154_run8_eq : (box36647_4_gram154_run0.bind (run row36647Orientation.signs 8 0xa654a48242a88210421082a940a881a686a5a0848054a062506260528095a96498549054405185a686a5a4654265)) = box36647_4_gram154_run8 := by decide +kernel

private def box36647_4_gram154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram154_run8.bind (run row36647Orientation.signs 8 0xa654a48242a88210421082a940a881a686a5a0848054a062506260528095))).map Grid.toRows)
private def box36647_4_gram154_run16 : Option (Grid 11) := box36647_4_gram154_run16Rows.map Grid.ofRows
private theorem box36647_4_gram154_run16_eq : (box36647_4_gram154_run8.bind (run row36647Orientation.signs 8 0xa654a48242a88210421082a940a881a686a5a0848054a062506260528095)) = box36647_4_gram154_run16 := by decide +kernel

private def box36647_4_gram154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram154_run16.bind (run row36647Orientation.signs 7 0xa654a48242a88210421082a940a8))).map Grid.toRows)
private def box36647_4_gram154_run24 : Option (Grid 11) := box36647_4_gram154_run24Rows.map Grid.ofRows
private theorem box36647_4_gram154_run24_eq : (box36647_4_gram154_run16.bind (run row36647Orientation.signs 7 0xa654a48242a88210421082a940a8)) = box36647_4_gram154_run24 := by decide +kernel

private theorem box36647_4_gram154_run : box36647_4_gram153_left.bind (run row36647Orientation.signs 31 0xa654a48242a88210421082a940a881a686a5a0848054a062506260528095a96498549054405185a686a5a465426561949564915481546154506260525041) = box36647_4_gram154_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa654a48242a88210421082a940a881a686a5a0848054a062506260528095a96498549054405185a686a5a465426561949564915481546154506260525041 box36647_4_gram154_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa654a48242a88210421082a940a881a686a5a0848054a062506260528095a96498549054405185a686a5a4654265 box36647_4_gram154_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa654a48242a88210421082a940a881a686a5a0848054a062506260528095 box36647_4_gram154_run16_eq (box36647_4_gram154_run24_eq)))

def box36647_4_gram154 : Tree 11 := .close 31 0xa654a48242a88210421082a940a881a686a5a0848054a062506260528095a96498549054405185a686a5a465426561949564915481546154506260525041
private theorem box36647_4_gram154_checked : box36647_4_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram153_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram154_run (by decide +kernel)

private def box36647_4_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram153_right.bind (run row36647Orientation.signs 8 0xa465a45240514296985492549154426595645062605242515041))).map Grid.toRows)
private def box36647_4_gram155_run0 : Option (Grid 11) := box36647_4_gram155_run0Rows.map Grid.ofRows
private theorem box36647_4_gram155_run0_eq : (box36647_4_gram153_right.bind (run row36647Orientation.signs 8 0xa465a45240514296985492549154426595645062605242515041)) = box36647_4_gram155_run0 := by decide +kernel

private def box36647_4_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram155_run0.bind (run row36647Orientation.signs 5 0xa465a452405142969854))).map Grid.toRows)
private def box36647_4_gram155_run8 : Option (Grid 11) := box36647_4_gram155_run8Rows.map Grid.ofRows
private theorem box36647_4_gram155_run8_eq : (box36647_4_gram155_run0.bind (run row36647Orientation.signs 5 0xa465a452405142969854)) = box36647_4_gram155_run8 := by decide +kernel

private theorem box36647_4_gram155_run : box36647_4_gram153_right.bind (run row36647Orientation.signs 13 0xa465a45240514296985492549154426595645062605242515041) = box36647_4_gram155_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa465a45240514296985492549154426595645062605242515041 box36647_4_gram155_run0_eq (box36647_4_gram155_run8_eq)

private def box36647_4_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram155_run8 0 0 4 6 (-183551131428282) false).map Grid.toRows)
private def box36647_4_gram155_left : Option (Grid 11) := box36647_4_gram155_leftRows.map Grid.ofRows
private theorem box36647_4_gram155_left_eq : splitChild? row36647Orientation.signs box36647_4_gram155_run8 0 0 4 6 (-183551131428282) false = box36647_4_gram155_left := by decide +kernel

private def box36647_4_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram155_run8 0 0 4 6 (-183551131428282) true).map Grid.toRows)
private def box36647_4_gram155_right : Option (Grid 11) := box36647_4_gram155_rightRows.map Grid.ofRows
private theorem box36647_4_gram155_right_eq : splitChild? row36647Orientation.signs box36647_4_gram155_run8 0 0 4 6 (-183551131428282) true = box36647_4_gram155_right := by decide +kernel

private def box36647_4_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram155_left.bind (run row36647Orientation.signs 8 0x1054504240818120821082a94296985492548054804185a981a686946194a9649564))).map Grid.toRows)
private def box36647_4_gram156_run0 : Option (Grid 11) := box36647_4_gram156_run0Rows.map Grid.ofRows
private theorem box36647_4_gram156_run0_eq : (box36647_4_gram155_left.bind (run row36647Orientation.signs 8 0x1054504240818120821082a94296985492548054804185a981a686946194a9649564)) = box36647_4_gram156_run0 := by decide +kernel

private def box36647_4_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram156_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a9429698549254))).map Grid.toRows)
private def box36647_4_gram156_run8 : Option (Grid 11) := box36647_4_gram156_run8Rows.map Grid.ofRows
private theorem box36647_4_gram156_run8_eq : (box36647_4_gram156_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a9429698549254)) = box36647_4_gram156_run8 := by decide +kernel

private def box36647_4_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram156_run8.bind (run row36647Orientation.signs 1 0x1054))).map Grid.toRows)
private def box36647_4_gram156_run16 : Option (Grid 11) := box36647_4_gram156_run16Rows.map Grid.ofRows
private theorem box36647_4_gram156_run16_eq : (box36647_4_gram156_run8.bind (run row36647Orientation.signs 1 0x1054)) = box36647_4_gram156_run16 := by decide +kernel

private theorem box36647_4_gram156_run : box36647_4_gram155_left.bind (run row36647Orientation.signs 17 0x1054504240818120821082a94296985492548054804185a981a686946194a9649564) = box36647_4_gram156_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x1054504240818120821082a94296985492548054804185a981a686946194a9649564 box36647_4_gram156_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x1054504240818120821082a9429698549254 box36647_4_gram156_run8_eq (box36647_4_gram156_run16_eq))

def box36647_4_gram156 : Tree 11 := .close 17 0x1054504240818120821082a94296985492548054804185a981a686946194a9649564
private theorem box36647_4_gram156_checked : box36647_4_gram156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram155_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram156_run (by decide +kernel)

private def box36647_4_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram155_right.bind (run row36647Orientation.signs 8 0x1054504240818120821082a94296985492548054804185a981a9a9649154a4659564))).map Grid.toRows)
private def box36647_4_gram157_run0 : Option (Grid 11) := box36647_4_gram157_run0Rows.map Grid.ofRows
private theorem box36647_4_gram157_run0_eq : (box36647_4_gram155_right.bind (run row36647Orientation.signs 8 0x1054504240818120821082a94296985492548054804185a981a9a9649154a4659564)) = box36647_4_gram157_run0 := by decide +kernel

private def box36647_4_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram157_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a9429698549254))).map Grid.toRows)
private def box36647_4_gram157_run8 : Option (Grid 11) := box36647_4_gram157_run8Rows.map Grid.ofRows
private theorem box36647_4_gram157_run8_eq : (box36647_4_gram157_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a9429698549254)) = box36647_4_gram157_run8 := by decide +kernel

private def box36647_4_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram157_run8.bind (run row36647Orientation.signs 1 0x1054))).map Grid.toRows)
private def box36647_4_gram157_run16 : Option (Grid 11) := box36647_4_gram157_run16Rows.map Grid.ofRows
private theorem box36647_4_gram157_run16_eq : (box36647_4_gram157_run8.bind (run row36647Orientation.signs 1 0x1054)) = box36647_4_gram157_run16 := by decide +kernel

private theorem box36647_4_gram157_run : box36647_4_gram155_right.bind (run row36647Orientation.signs 17 0x1054504240818120821082a94296985492548054804185a981a9a9649154a4659564) = box36647_4_gram157_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x1054504240818120821082a94296985492548054804185a981a9a9649154a4659564 box36647_4_gram157_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x1054504240818120821082a9429698549254 box36647_4_gram157_run8_eq (box36647_4_gram157_run16_eq))

def box36647_4_gram157 : Tree 11 := .close 17 0x1054504240818120821082a94296985492548054804185a981a9a9649154a4659564
private theorem box36647_4_gram157_checked : box36647_4_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram155_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram157_run (by decide +kernel)

def box36647_4_gram155 : Tree 11 := .split 13 0xa465a45240514296985492549154426595645062605242515041 4 6 (-183551131428282) box36647_4_gram156 box36647_4_gram157
private theorem box36647_4_gram155_checked : box36647_4_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram153_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram155_run box36647_4_gram155_left_eq box36647_4_gram155_right_eq box36647_4_gram156_checked box36647_4_gram157_checked

def box36647_4_gram153 : Tree 11 := .split 5 0x85a682a6427621a5a265 4 5 (4128141779636) box36647_4_gram154 box36647_4_gram155
private theorem box36647_4_gram153_checked : box36647_4_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram152_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram153_run box36647_4_gram153_left_eq box36647_4_gram153_right_eq box36647_4_gram154_checked box36647_4_gram155_checked

private def box36647_4_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram152_right.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a585a674969576427686a576a5a1755062a752605285a682a621a5a765a265716550626052))).map Grid.toRows)
private def box36647_4_gram158_run0 : Option (Grid 11) := box36647_4_gram158_run0Rows.map Grid.ofRows
private theorem box36647_4_gram158_run0_eq : (box36647_4_gram152_right.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a585a674969576427686a576a5a1755062a752605285a682a621a5a765a265716550626052)) = box36647_4_gram158_run0 := by decide +kernel

private def box36647_4_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram158_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a585a674969576427686a576a5a1755062a7526052))).map Grid.toRows)
private def box36647_4_gram158_run8 : Option (Grid 11) := box36647_4_gram158_run8Rows.map Grid.ofRows
private theorem box36647_4_gram158_run8_eq : (box36647_4_gram158_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a585a674969576427686a576a5a1755062a7526052)) = box36647_4_gram158_run8 := by decide +kernel

private def box36647_4_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram158_run8.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a585a67496))).map Grid.toRows)
private def box36647_4_gram158_run16 : Option (Grid 11) := box36647_4_gram158_run16Rows.map Grid.ofRows
private theorem box36647_4_gram158_run16_eq : (box36647_4_gram158_run8.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a585a67496)) = box36647_4_gram158_run16 := by decide +kernel

private def box36647_4_gram158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram158_run16.bind (run row36647Orientation.signs 4 0x85a686a585a686a5))).map Grid.toRows)
private def box36647_4_gram158_run24 : Option (Grid 11) := box36647_4_gram158_run24Rows.map Grid.ofRows
private theorem box36647_4_gram158_run24_eq : (box36647_4_gram158_run16.bind (run row36647Orientation.signs 4 0x85a686a585a686a5)) = box36647_4_gram158_run24 := by decide +kernel

private theorem box36647_4_gram158_run : box36647_4_gram152_right.bind (run row36647Orientation.signs 28 0x85a686a585a686a585a686a585a686a585a686a585a674969576427686a576a5a1755062a752605285a682a621a5a765a265716550626052) = box36647_4_gram158_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x85a686a585a686a585a686a585a686a585a686a585a674969576427686a576a5a1755062a752605285a682a621a5a765a265716550626052 box36647_4_gram158_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x85a686a585a686a585a686a585a686a585a686a585a674969576427686a576a5a1755062a7526052 box36647_4_gram158_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x85a686a585a686a585a686a585a686a585a686a585a67496 box36647_4_gram158_run16_eq (box36647_4_gram158_run24_eq)))

private def box36647_4_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram158_run24 0 0 4 5 (4128141779636) false).map Grid.toRows)
private def box36647_4_gram158_left : Option (Grid 11) := box36647_4_gram158_leftRows.map Grid.ofRows
private theorem box36647_4_gram158_left_eq : splitChild? row36647Orientation.signs box36647_4_gram158_run24 0 0 4 5 (4128141779636) false = box36647_4_gram158_left := by decide +kernel

private def box36647_4_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram158_run24 0 0 4 5 (4128141779636) true).map Grid.toRows)
private def box36647_4_gram158_right : Option (Grid 11) := box36647_4_gram158_rightRows.map Grid.ofRows
private theorem box36647_4_gram158_right_eq : splitChild? row36647Orientation.signs box36647_4_gram158_run24 0 0 4 5 (4128141779636) true = box36647_4_gram158_right := by decide +kernel

private def box36647_4_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram158_left.bind (run row36647Orientation.signs 8 0xa982821082a992a881a69254805440518210809542658194a96495649854915481546154905450626052a45140515041))).map Grid.toRows)
private def box36647_4_gram159_run0 : Option (Grid 11) := box36647_4_gram159_run0Rows.map Grid.ofRows
private theorem box36647_4_gram159_run0_eq : (box36647_4_gram158_left.bind (run row36647Orientation.signs 8 0xa982821082a992a881a69254805440518210809542658194a96495649854915481546154905450626052a45140515041)) = box36647_4_gram159_run0 := by decide +kernel

private def box36647_4_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram159_run0.bind (run row36647Orientation.signs 8 0xa982821082a992a881a69254805440518210809542658194a964956498549154))).map Grid.toRows)
private def box36647_4_gram159_run8 : Option (Grid 11) := box36647_4_gram159_run8Rows.map Grid.ofRows
private theorem box36647_4_gram159_run8_eq : (box36647_4_gram159_run0.bind (run row36647Orientation.signs 8 0xa982821082a992a881a69254805440518210809542658194a964956498549154)) = box36647_4_gram159_run8 := by decide +kernel

private def box36647_4_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram159_run8.bind (run row36647Orientation.signs 8 0xa982821082a992a881a6925480544051))).map Grid.toRows)
private def box36647_4_gram159_run16 : Option (Grid 11) := box36647_4_gram159_run16Rows.map Grid.ofRows
private theorem box36647_4_gram159_run16_eq : (box36647_4_gram159_run8.bind (run row36647Orientation.signs 8 0xa982821082a992a881a6925480544051)) = box36647_4_gram159_run16 := by decide +kernel

private theorem box36647_4_gram159_run : box36647_4_gram158_left.bind (run row36647Orientation.signs 24 0xa982821082a992a881a69254805440518210809542658194a96495649854915481546154905450626052a45140515041) = box36647_4_gram159_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0xa982821082a992a881a69254805440518210809542658194a96495649854915481546154905450626052a45140515041 box36647_4_gram159_run0_eq (run_from_eq row36647Orientation.signs 8 8 0xa982821082a992a881a69254805440518210809542658194a964956498549154 box36647_4_gram159_run8_eq (box36647_4_gram159_run16_eq))

def box36647_4_gram159 : Tree 11 := .close 24 0xa982821082a992a881a69254805440518210809542658194a96495649854915481546154905450626052a45140515041
private theorem box36647_4_gram159_checked : box36647_4_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram158_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram159_run (by decide +kernel)

private def box36647_4_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram158_right.bind (run row36647Orientation.signs 8 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6429686a5925495625062605292545062605285a6429686a5925442968095a47595649854925490545062605242515041))).map Grid.toRows)
private def box36647_4_gram160_run0 : Option (Grid 11) := box36647_4_gram160_run0Rows.map Grid.ofRows
private theorem box36647_4_gram160_run0_eq : (box36647_4_gram158_right.bind (run row36647Orientation.signs 8 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6429686a5925495625062605292545062605285a6429686a5925442968095a47595649854925490545062605242515041)) = box36647_4_gram160_run0 := by decide +kernel

private def box36647_4_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram160_run0.bind (run row36647Orientation.signs 8 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6429686a5925495625062605292545062605285a6429686a5925442968095a475))).map Grid.toRows)
private def box36647_4_gram160_run8 : Option (Grid 11) := box36647_4_gram160_run8Rows.map Grid.ofRows
private theorem box36647_4_gram160_run8_eq : (box36647_4_gram160_run0.bind (run row36647Orientation.signs 8 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6429686a5925495625062605292545062605285a6429686a5925442968095a475)) = box36647_4_gram160_run8 := by decide +kernel

private def box36647_4_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram160_run8.bind (run row36647Orientation.signs 8 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6429686a5925495625062605292545062))).map Grid.toRows)
private def box36647_4_gram160_run16 : Option (Grid 11) := box36647_4_gram160_run16Rows.map Grid.ofRows
private theorem box36647_4_gram160_run16_eq : (box36647_4_gram160_run8.bind (run row36647Orientation.signs 8 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6429686a5925495625062605292545062)) = box36647_4_gram160_run16 := by decide +kernel

private def box36647_4_gram160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram160_run16.bind (run row36647Orientation.signs 8 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6))).map Grid.toRows)
private def box36647_4_gram160_run24 : Option (Grid 11) := box36647_4_gram160_run24Rows.map Grid.ofRows
private theorem box36647_4_gram160_run24_eq : (box36647_4_gram160_run16.bind (run row36647Orientation.signs 8 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6)) = box36647_4_gram160_run24 := by decide +kernel

private def box36647_4_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram160_run24.bind (run row36647Orientation.signs 8 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5))).map Grid.toRows)
private def box36647_4_gram160_run32 : Option (Grid 11) := box36647_4_gram160_run32Rows.map Grid.ofRows
private theorem box36647_4_gram160_run32_eq : (box36647_4_gram160_run24.bind (run row36647Orientation.signs 8 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5)) = box36647_4_gram160_run32 := by decide +kernel

private def box36647_4_gram160_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram160_run32.bind (run row36647Orientation.signs 8 0x4296925495624296925480549562821085a6))).map Grid.toRows)
private def box36647_4_gram160_run40 : Option (Grid 11) := box36647_4_gram160_run40Rows.map Grid.ofRows
private theorem box36647_4_gram160_run40_eq : (box36647_4_gram160_run32.bind (run row36647Orientation.signs 8 0x4296925495624296925480549562821085a6)) = box36647_4_gram160_run40 := by decide +kernel

private def box36647_4_gram160_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram160_run40.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_4_gram160_run48 : Option (Grid 11) := box36647_4_gram160_run48Rows.map Grid.ofRows
private theorem box36647_4_gram160_run48_eq : (box36647_4_gram160_run40.bind (run row36647Orientation.signs 1 0x4296)) = box36647_4_gram160_run48 := by decide +kernel

private theorem box36647_4_gram160_run : box36647_4_gram158_right.bind (run row36647Orientation.signs 49 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6429686a5925495625062605292545062605285a6429686a5925442968095a47595649854925490545062605242515041) = box36647_4_gram160_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6429686a5925495625062605292545062605285a6429686a5925442968095a47595649854925490545062605242515041 box36647_4_gram160_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6429686a5925495625062605292545062605285a6429686a5925442968095a475 box36647_4_gram160_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6429686a5925495625062605292545062 box36647_4_gram160_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6 box36647_4_gram160_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5 box36647_4_gram160_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x4296925495624296925480549562821085a6 box36647_4_gram160_run40_eq (box36647_4_gram160_run48_eq))))))

private def box36647_4_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram160_run48 0 0 4 6 (-183551131428282) false).map Grid.toRows)
private def box36647_4_gram160_left : Option (Grid 11) := box36647_4_gram160_leftRows.map Grid.ofRows
private theorem box36647_4_gram160_left_eq : splitChild? row36647Orientation.signs box36647_4_gram160_run48 0 0 4 6 (-183551131428282) false = box36647_4_gram160_left := by decide +kernel

private def box36647_4_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram160_run48 0 0 4 6 (-183551131428282) true).map Grid.toRows)
private def box36647_4_gram160_right : Option (Grid 11) := box36647_4_gram160_rightRows.map Grid.ofRows
private theorem box36647_4_gram160_right_eq : splitChild? row36647Orientation.signs box36647_4_gram160_run48 0 0 4 6 (-183551131428282) true = box36647_4_gram160_right := by decide +kernel

private def box36647_4_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram160_left.bind (run row36647Orientation.signs 8 0x805450424081812085a982a98195a9649564))).map Grid.toRows)
private def box36647_4_gram161_run0 : Option (Grid 11) := box36647_4_gram161_run0Rows.map Grid.ofRows
private theorem box36647_4_gram161_run0_eq : (box36647_4_gram160_left.bind (run row36647Orientation.signs 8 0x805450424081812085a982a98195a9649564)) = box36647_4_gram161_run0 := by decide +kernel

private def box36647_4_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram161_run0.bind (run row36647Orientation.signs 1 0x8054))).map Grid.toRows)
private def box36647_4_gram161_run8 : Option (Grid 11) := box36647_4_gram161_run8Rows.map Grid.ofRows
private theorem box36647_4_gram161_run8_eq : (box36647_4_gram161_run0.bind (run row36647Orientation.signs 1 0x8054)) = box36647_4_gram161_run8 := by decide +kernel

private theorem box36647_4_gram161_run : box36647_4_gram160_left.bind (run row36647Orientation.signs 9 0x805450424081812085a982a98195a9649564) = box36647_4_gram161_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x805450424081812085a982a98195a9649564 box36647_4_gram161_run0_eq (box36647_4_gram161_run8_eq)

def box36647_4_gram161 : Tree 11 := .close 9 0x805450424081812085a982a98195a9649564
private theorem box36647_4_gram161_checked : box36647_4_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram160_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram161_run (by decide +kernel)

private def box36647_4_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram160_right.bind (run row36647Orientation.signs 8 0x105450424081812082a981a94296a964985492549562))).map Grid.toRows)
private def box36647_4_gram162_run0 : Option (Grid 11) := box36647_4_gram162_run0Rows.map Grid.ofRows
private theorem box36647_4_gram162_run0_eq : (box36647_4_gram160_right.bind (run row36647Orientation.signs 8 0x105450424081812082a981a94296a964985492549562)) = box36647_4_gram162_run0 := by decide +kernel

private def box36647_4_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram162_run0.bind (run row36647Orientation.signs 3 0x105450424081))).map Grid.toRows)
private def box36647_4_gram162_run8 : Option (Grid 11) := box36647_4_gram162_run8Rows.map Grid.ofRows
private theorem box36647_4_gram162_run8_eq : (box36647_4_gram162_run0.bind (run row36647Orientation.signs 3 0x105450424081)) = box36647_4_gram162_run8 := by decide +kernel

private theorem box36647_4_gram162_run : box36647_4_gram160_right.bind (run row36647Orientation.signs 11 0x105450424081812082a981a94296a964985492549562) = box36647_4_gram162_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x105450424081812082a981a94296a964985492549562 box36647_4_gram162_run0_eq (box36647_4_gram162_run8_eq)

def box36647_4_gram162 : Tree 11 := .close 11 0x105450424081812082a981a94296a964985492549562
private theorem box36647_4_gram162_checked : box36647_4_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram160_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram162_run (by decide +kernel)

def box36647_4_gram160 : Tree 11 := .split 49 0x4296925495624296925480549562821085a6429686a592548054956285a6429686a5819592549154956292549562405185a6429686a5925495625062605292545062605285a6429686a5925442968095a47595649854925490545062605242515041 4 6 (-183551131428282) box36647_4_gram161 box36647_4_gram162
private theorem box36647_4_gram160_checked : box36647_4_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram158_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram160_run box36647_4_gram160_left_eq box36647_4_gram160_right_eq box36647_4_gram161_checked box36647_4_gram162_checked

def box36647_4_gram158 : Tree 11 := .split 28 0x85a686a585a686a585a686a585a686a585a686a585a674969576427686a576a5a1755062a752605285a682a621a5a765a265716550626052 4 5 (4128141779636) box36647_4_gram159 box36647_4_gram160
private theorem box36647_4_gram158_checked : box36647_4_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram152_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram158_run box36647_4_gram158_left_eq box36647_4_gram158_right_eq box36647_4_gram159_checked box36647_4_gram160_checked

def box36647_4_gram152 : Tree 11 := .split 6 0x429692a6749686946194a964 5 6 (183551131428281) box36647_4_gram153 box36647_4_gram158
private theorem box36647_4_gram152_checked : box36647_4_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram151_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram152_run box36647_4_gram152_left_eq box36647_4_gram152_right_eq box36647_4_gram153_checked box36647_4_gram158_checked

private def box36647_4_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram151_right.bind (run row36647Orientation.signs 3 0x42a6a4659864))).map Grid.toRows)
private def box36647_4_gram163_run0 : Option (Grid 11) := box36647_4_gram163_run0Rows.map Grid.ofRows
private theorem box36647_4_gram163_run0_eq : (box36647_4_gram151_right.bind (run row36647Orientation.signs 3 0x42a6a4659864)) = box36647_4_gram163_run0 := by decide +kernel

private theorem box36647_4_gram163_run : box36647_4_gram151_right.bind (run row36647Orientation.signs 3 0x42a6a4659864) = box36647_4_gram163_run0 :=
  box36647_4_gram163_run0_eq

private def box36647_4_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram163_run0 0 0 5 6 (183551131428281) false).map Grid.toRows)
private def box36647_4_gram163_left : Option (Grid 11) := box36647_4_gram163_leftRows.map Grid.ofRows
private theorem box36647_4_gram163_left_eq : splitChild? row36647Orientation.signs box36647_4_gram163_run0 0 0 5 6 (183551131428281) false = box36647_4_gram163_left := by decide +kernel

private def box36647_4_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram163_run0 0 0 5 6 (183551131428281) true).map Grid.toRows)
private def box36647_4_gram163_right : Option (Grid 11) := box36647_4_gram163_rightRows.map Grid.ofRows
private theorem box36647_4_gram163_right_eq : splitChild? row36647Orientation.signs box36647_4_gram163_run0 0 0 5 6 (183551131428281) true = box36647_4_gram163_right := by decide +kernel

private def box36647_4_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram163_left.bind (run row36647Orientation.signs 6 0x85a682a686a4a465a2654265))).map Grid.toRows)
private def box36647_4_gram164_run0 : Option (Grid 11) := box36647_4_gram164_run0Rows.map Grid.ofRows
private theorem box36647_4_gram164_run0_eq : (box36647_4_gram163_left.bind (run row36647Orientation.signs 6 0x85a682a686a4a465a2654265)) = box36647_4_gram164_run0 := by decide +kernel

private theorem box36647_4_gram164_run : box36647_4_gram163_left.bind (run row36647Orientation.signs 6 0x85a682a686a4a465a2654265) = box36647_4_gram164_run0 :=
  box36647_4_gram164_run0_eq

private def box36647_4_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram164_run0 0 0 4 5 (4128141779636) false).map Grid.toRows)
private def box36647_4_gram164_left : Option (Grid 11) := box36647_4_gram164_leftRows.map Grid.ofRows
private theorem box36647_4_gram164_left_eq : splitChild? row36647Orientation.signs box36647_4_gram164_run0 0 0 4 5 (4128141779636) false = box36647_4_gram164_left := by decide +kernel

private def box36647_4_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram164_run0 0 0 4 5 (4128141779636) true).map Grid.toRows)
private def box36647_4_gram164_right : Option (Grid 11) := box36647_4_gram164_rightRows.map Grid.ofRows
private theorem box36647_4_gram164_right_eq : splitChild? row36647Orientation.signs box36647_4_gram164_run0 0 0 4 5 (4128141779636) true = box36647_4_gram164_right := by decide +kernel

private def box36647_4_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram164_left.bind (run row36647Orientation.signs 8 0xa120a098a08498542154905480545042421040a885a68096a06586a4a084a96498549054a0526052405250424210a465426580659564215450626052405242515041))).map Grid.toRows)
private def box36647_4_gram165_run0 : Option (Grid 11) := box36647_4_gram165_run0Rows.map Grid.ofRows
private theorem box36647_4_gram165_run0_eq : (box36647_4_gram164_left.bind (run row36647Orientation.signs 8 0xa120a098a08498542154905480545042421040a885a68096a06586a4a084a96498549054a0526052405250424210a465426580659564215450626052405242515041)) = box36647_4_gram165_run0 := by decide +kernel

private def box36647_4_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram165_run0.bind (run row36647Orientation.signs 8 0xa120a098a08498542154905480545042421040a885a68096a06586a4a084a96498549054a0526052405250424210a4654265))).map Grid.toRows)
private def box36647_4_gram165_run8 : Option (Grid 11) := box36647_4_gram165_run8Rows.map Grid.ofRows
private theorem box36647_4_gram165_run8_eq : (box36647_4_gram165_run0.bind (run row36647Orientation.signs 8 0xa120a098a08498542154905480545042421040a885a68096a06586a4a084a96498549054a0526052405250424210a4654265)) = box36647_4_gram165_run8 := by decide +kernel

private def box36647_4_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram165_run8.bind (run row36647Orientation.signs 8 0xa120a098a08498542154905480545042421040a885a68096a06586a4a084a9649854))).map Grid.toRows)
private def box36647_4_gram165_run16 : Option (Grid 11) := box36647_4_gram165_run16Rows.map Grid.ofRows
private theorem box36647_4_gram165_run16_eq : (box36647_4_gram165_run8.bind (run row36647Orientation.signs 8 0xa120a098a08498542154905480545042421040a885a68096a06586a4a084a9649854)) = box36647_4_gram165_run16 := by decide +kernel

private def box36647_4_gram165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram165_run16.bind (run row36647Orientation.signs 8 0xa120a098a084985421549054805450424210))).map Grid.toRows)
private def box36647_4_gram165_run24 : Option (Grid 11) := box36647_4_gram165_run24Rows.map Grid.ofRows
private theorem box36647_4_gram165_run24_eq : (box36647_4_gram165_run16.bind (run row36647Orientation.signs 8 0xa120a098a084985421549054805450424210)) = box36647_4_gram165_run24 := by decide +kernel

private def box36647_4_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram165_run24.bind (run row36647Orientation.signs 1 0xa120))).map Grid.toRows)
private def box36647_4_gram165_run32 : Option (Grid 11) := box36647_4_gram165_run32Rows.map Grid.ofRows
private theorem box36647_4_gram165_run32_eq : (box36647_4_gram165_run24.bind (run row36647Orientation.signs 1 0xa120)) = box36647_4_gram165_run32 := by decide +kernel

private theorem box36647_4_gram165_run : box36647_4_gram164_left.bind (run row36647Orientation.signs 33 0xa120a098a08498542154905480545042421040a885a68096a06586a4a084a96498549054a0526052405250424210a465426580659564215450626052405242515041) = box36647_4_gram165_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0xa120a098a08498542154905480545042421040a885a68096a06586a4a084a96498549054a0526052405250424210a465426580659564215450626052405242515041 box36647_4_gram165_run0_eq (run_from_eq row36647Orientation.signs 8 17 0xa120a098a08498542154905480545042421040a885a68096a06586a4a084a96498549054a0526052405250424210a4654265 box36647_4_gram165_run8_eq (run_from_eq row36647Orientation.signs 8 9 0xa120a098a08498542154905480545042421040a885a68096a06586a4a084a9649854 box36647_4_gram165_run16_eq (run_from_eq row36647Orientation.signs 8 1 0xa120a098a084985421549054805450424210 box36647_4_gram165_run24_eq (box36647_4_gram165_run32_eq))))

def box36647_4_gram165 : Tree 11 := .close 33 0xa120a098a08498542154905480545042421040a885a68096a06586a4a084a96498549054a0526052405250424210a465426580659564215450626052405242515041
private theorem box36647_4_gram165_checked : box36647_4_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram164_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram165_run (by decide +kernel)

private def box36647_4_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram164_right.bind (run row36647Orientation.signs 8 0x804140218120821082a981a921548054405185a9809521656194a9649564985491549054645261525042405185a6426586a48694956450626452605242515041))).map Grid.toRows)
private def box36647_4_gram166_run0 : Option (Grid 11) := box36647_4_gram166_run0Rows.map Grid.ofRows
private theorem box36647_4_gram166_run0_eq : (box36647_4_gram164_right.bind (run row36647Orientation.signs 8 0x804140218120821082a981a921548054405185a9809521656194a9649564985491549054645261525042405185a6426586a48694956450626452605242515041)) = box36647_4_gram166_run0 := by decide +kernel

private def box36647_4_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram166_run0.bind (run row36647Orientation.signs 8 0x804140218120821082a981a921548054405185a9809521656194a9649564985491549054645261525042405185a64265))).map Grid.toRows)
private def box36647_4_gram166_run8 : Option (Grid 11) := box36647_4_gram166_run8Rows.map Grid.ofRows
private theorem box36647_4_gram166_run8_eq : (box36647_4_gram166_run0.bind (run row36647Orientation.signs 8 0x804140218120821082a981a921548054405185a9809521656194a9649564985491549054645261525042405185a64265)) = box36647_4_gram166_run8 := by decide +kernel

private def box36647_4_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram166_run8.bind (run row36647Orientation.signs 8 0x804140218120821082a981a921548054405185a9809521656194a96495649854))).map Grid.toRows)
private def box36647_4_gram166_run16 : Option (Grid 11) := box36647_4_gram166_run16Rows.map Grid.ofRows
private theorem box36647_4_gram166_run16_eq : (box36647_4_gram166_run8.bind (run row36647Orientation.signs 8 0x804140218120821082a981a921548054405185a9809521656194a96495649854)) = box36647_4_gram166_run16 := by decide +kernel

private def box36647_4_gram166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram166_run16.bind (run row36647Orientation.signs 8 0x804140218120821082a981a921548054))).map Grid.toRows)
private def box36647_4_gram166_run24 : Option (Grid 11) := box36647_4_gram166_run24Rows.map Grid.ofRows
private theorem box36647_4_gram166_run24_eq : (box36647_4_gram166_run16.bind (run row36647Orientation.signs 8 0x804140218120821082a981a921548054)) = box36647_4_gram166_run24 := by decide +kernel

private theorem box36647_4_gram166_run : box36647_4_gram164_right.bind (run row36647Orientation.signs 32 0x804140218120821082a981a921548054405185a9809521656194a9649564985491549054645261525042405185a6426586a48694956450626452605242515041) = box36647_4_gram166_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x804140218120821082a981a921548054405185a9809521656194a9649564985491549054645261525042405185a6426586a48694956450626452605242515041 box36647_4_gram166_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x804140218120821082a981a921548054405185a9809521656194a9649564985491549054645261525042405185a64265 box36647_4_gram166_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x804140218120821082a981a921548054405185a9809521656194a96495649854 box36647_4_gram166_run16_eq (box36647_4_gram166_run24_eq)))

def box36647_4_gram166 : Tree 11 := .close 32 0x804140218120821082a981a921548054405185a9809521656194a9649564985491549054645261525042405185a6426586a48694956450626452605242515041
private theorem box36647_4_gram166_checked : box36647_4_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram164_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram166_run (by decide +kernel)

def box36647_4_gram164 : Tree 11 := .split 6 0x85a682a686a4a465a2654265 4 5 (4128141779636) box36647_4_gram165 box36647_4_gram166
private theorem box36647_4_gram164_checked : box36647_4_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram163_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram164_run box36647_4_gram164_left_eq box36647_4_gram164_right_eq box36647_4_gram165_checked box36647_4_gram166_checked

private def box36647_4_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram163_right.bind (run row36647Orientation.signs 8 0x85a682a621a586a4a964a465a2659564))).map Grid.toRows)
private def box36647_4_gram167_run0 : Option (Grid 11) := box36647_4_gram167_run0Rows.map Grid.ofRows
private theorem box36647_4_gram167_run0_eq : (box36647_4_gram163_right.bind (run row36647Orientation.signs 8 0x85a682a621a586a4a964a465a2659564)) = box36647_4_gram167_run0 := by decide +kernel

private theorem box36647_4_gram167_run : box36647_4_gram163_right.bind (run row36647Orientation.signs 8 0x85a682a621a586a4a964a465a2659564) = box36647_4_gram167_run0 :=
  box36647_4_gram167_run0_eq

private def box36647_4_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram167_run0 0 0 4 5 (4128141779636) false).map Grid.toRows)
private def box36647_4_gram167_left : Option (Grid 11) := box36647_4_gram167_leftRows.map Grid.ofRows
private theorem box36647_4_gram167_left_eq : splitChild? row36647Orientation.signs box36647_4_gram167_run0 0 0 4 5 (4128141779636) false = box36647_4_gram167_left := by decide +kernel

private def box36647_4_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram167_run0 0 0 4 5 (4128141779636) true).map Grid.toRows)
private def box36647_4_gram167_right : Option (Grid 11) := box36647_4_gram167_rightRows.map Grid.ofRows
private theorem box36647_4_gram167_right_eq : splitChild? row36647Orientation.signs box36647_4_gram167_run0 0 0 4 5 (4128141779636) true = box36647_4_gram167_right := by decide +kernel

private def box36647_4_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram167_left.bind (run row36647Orientation.signs 8 0xa210a098a0849854805450626052904185a940a8a08498548054405185a985a6809686a4a964985491549054a062506260524051a4659564506260525041))).map Grid.toRows)
private def box36647_4_gram168_run0 : Option (Grid 11) := box36647_4_gram168_run0Rows.map Grid.ofRows
private theorem box36647_4_gram168_run0_eq : (box36647_4_gram167_left.bind (run row36647Orientation.signs 8 0xa210a098a0849854805450626052904185a940a8a08498548054405185a985a6809686a4a964985491549054a062506260524051a4659564506260525041)) = box36647_4_gram168_run0 := by decide +kernel

private def box36647_4_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram168_run0.bind (run row36647Orientation.signs 8 0xa210a098a0849854805450626052904185a940a8a08498548054405185a985a6809686a4a964985491549054a062))).map Grid.toRows)
private def box36647_4_gram168_run8 : Option (Grid 11) := box36647_4_gram168_run8Rows.map Grid.ofRows
private theorem box36647_4_gram168_run8_eq : (box36647_4_gram168_run0.bind (run row36647Orientation.signs 8 0xa210a098a0849854805450626052904185a940a8a08498548054405185a985a6809686a4a964985491549054a062)) = box36647_4_gram168_run8 := by decide +kernel

private def box36647_4_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram168_run8.bind (run row36647Orientation.signs 8 0xa210a098a0849854805450626052904185a940a8a08498548054405185a9))).map Grid.toRows)
private def box36647_4_gram168_run16 : Option (Grid 11) := box36647_4_gram168_run16Rows.map Grid.ofRows
private theorem box36647_4_gram168_run16_eq : (box36647_4_gram168_run8.bind (run row36647Orientation.signs 8 0xa210a098a0849854805450626052904185a940a8a08498548054405185a9)) = box36647_4_gram168_run16 := by decide +kernel

private def box36647_4_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram168_run16.bind (run row36647Orientation.signs 7 0xa210a098a0849854805450626052))).map Grid.toRows)
private def box36647_4_gram168_run24 : Option (Grid 11) := box36647_4_gram168_run24Rows.map Grid.ofRows
private theorem box36647_4_gram168_run24_eq : (box36647_4_gram168_run16.bind (run row36647Orientation.signs 7 0xa210a098a0849854805450626052)) = box36647_4_gram168_run24 := by decide +kernel

private theorem box36647_4_gram168_run : box36647_4_gram167_left.bind (run row36647Orientation.signs 31 0xa210a098a0849854805450626052904185a940a8a08498548054405185a985a6809686a4a964985491549054a062506260524051a4659564506260525041) = box36647_4_gram168_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa210a098a0849854805450626052904185a940a8a08498548054405185a985a6809686a4a964985491549054a062506260524051a4659564506260525041 box36647_4_gram168_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa210a098a0849854805450626052904185a940a8a08498548054405185a985a6809686a4a964985491549054a062 box36647_4_gram168_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa210a098a0849854805450626052904185a940a8a08498548054405185a9 box36647_4_gram168_run16_eq (box36647_4_gram168_run24_eq)))

def box36647_4_gram168 : Tree 11 := .close 31 0xa210a098a0849854805450626052904185a940a8a08498548054405185a985a6809686a4a964985491549054a062506260524051a4659564506260525041
private theorem box36647_4_gram168_checked : box36647_4_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram167_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram168_run (by decide +kernel)

private def box36647_4_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram167_right.bind (run row36647Orientation.signs 8 0x50626052854282a9a4654265985442515041))).map Grid.toRows)
private def box36647_4_gram169_run0 : Option (Grid 11) := box36647_4_gram169_run0Rows.map Grid.ofRows
private theorem box36647_4_gram169_run0_eq : (box36647_4_gram167_right.bind (run row36647Orientation.signs 8 0x50626052854282a9a4654265985442515041)) = box36647_4_gram169_run0 := by decide +kernel

private def box36647_4_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram169_run0.bind (run row36647Orientation.signs 1 0x5062))).map Grid.toRows)
private def box36647_4_gram169_run8 : Option (Grid 11) := box36647_4_gram169_run8Rows.map Grid.ofRows
private theorem box36647_4_gram169_run8_eq : (box36647_4_gram169_run0.bind (run row36647Orientation.signs 1 0x5062)) = box36647_4_gram169_run8 := by decide +kernel

private theorem box36647_4_gram169_run : box36647_4_gram167_right.bind (run row36647Orientation.signs 9 0x50626052854282a9a4654265985442515041) = box36647_4_gram169_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x50626052854282a9a4654265985442515041 box36647_4_gram169_run0_eq (box36647_4_gram169_run8_eq)

private def box36647_4_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram169_run8 0 0 4 6 (-158757487118965) false).map Grid.toRows)
private def box36647_4_gram169_left : Option (Grid 11) := box36647_4_gram169_leftRows.map Grid.ofRows
private theorem box36647_4_gram169_left_eq : splitChild? row36647Orientation.signs box36647_4_gram169_run8 0 0 4 6 (-158757487118965) false = box36647_4_gram169_left := by decide +kernel

private def box36647_4_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram169_run8 0 0 4 6 (-158757487118965) true).map Grid.toRows)
private def box36647_4_gram169_right : Option (Grid 11) := box36647_4_gram169_rightRows.map Grid.ofRows
private theorem box36647_4_gram169_right_eq : splitChild? row36647Orientation.signs box36647_4_gram169_run8 0 0 4 6 (-158757487118965) true = box36647_4_gram169_right := by decide +kernel

private def box36647_4_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram169_left.bind (run row36647Orientation.signs 8 0x504240818120821082a9509842968195809598549254905185a9a964956498549154))).map Grid.toRows)
private def box36647_4_gram170_run0 : Option (Grid 11) := box36647_4_gram170_run0Rows.map Grid.ofRows
private theorem box36647_4_gram170_run0_eq : (box36647_4_gram169_left.bind (run row36647Orientation.signs 8 0x504240818120821082a9509842968195809598549254905185a9a964956498549154)) = box36647_4_gram170_run0 := by decide +kernel

private def box36647_4_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram170_run0.bind (run row36647Orientation.signs 8 0x504240818120821082a95098429681958095))).map Grid.toRows)
private def box36647_4_gram170_run8 : Option (Grid 11) := box36647_4_gram170_run8Rows.map Grid.ofRows
private theorem box36647_4_gram170_run8_eq : (box36647_4_gram170_run0.bind (run row36647Orientation.signs 8 0x504240818120821082a95098429681958095)) = box36647_4_gram170_run8 := by decide +kernel

private def box36647_4_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram170_run8.bind (run row36647Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36647_4_gram170_run16 : Option (Grid 11) := box36647_4_gram170_run16Rows.map Grid.ofRows
private theorem box36647_4_gram170_run16_eq : (box36647_4_gram170_run8.bind (run row36647Orientation.signs 1 0x5042)) = box36647_4_gram170_run16 := by decide +kernel

private theorem box36647_4_gram170_run : box36647_4_gram169_left.bind (run row36647Orientation.signs 17 0x504240818120821082a9509842968195809598549254905185a9a964956498549154) = box36647_4_gram170_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x504240818120821082a9509842968195809598549254905185a9a964956498549154 box36647_4_gram170_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x504240818120821082a95098429681958095 box36647_4_gram170_run8_eq (box36647_4_gram170_run16_eq))

def box36647_4_gram170 : Tree 11 := .close 17 0x504240818120821082a9509842968195809598549254905185a9a964956498549154
private theorem box36647_4_gram170_checked : box36647_4_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram169_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram170_run (by decide +kernel)

private def box36647_4_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram169_right.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_4_gram171_run0 : Option (Grid 11) := box36647_4_gram171_run0Rows.map Grid.ofRows
private theorem box36647_4_gram171_run0_eq : (box36647_4_gram169_right.bind (run row36647Orientation.signs 1 0x5264)) = box36647_4_gram171_run0 := by decide +kernel

private theorem box36647_4_gram171_run : box36647_4_gram169_right.bind (run row36647Orientation.signs 1 0x5264) = box36647_4_gram171_run0 :=
  box36647_4_gram171_run0_eq

def box36647_4_gram171 : Tree 11 := .close 1 0x5264
private theorem box36647_4_gram171_checked : box36647_4_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram169_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram171_run (by decide +kernel)

def box36647_4_gram169 : Tree 11 := .split 9 0x50626052854282a9a4654265985442515041 4 6 (-158757487118965) box36647_4_gram170 box36647_4_gram171
private theorem box36647_4_gram169_checked : box36647_4_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram167_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram169_run box36647_4_gram169_left_eq box36647_4_gram169_right_eq box36647_4_gram170_checked box36647_4_gram171_checked

def box36647_4_gram167 : Tree 11 := .split 8 0x85a682a621a586a4a964a465a2659564 4 5 (4128141779636) box36647_4_gram168 box36647_4_gram169
private theorem box36647_4_gram167_checked : box36647_4_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram163_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram167_run box36647_4_gram167_left_eq box36647_4_gram167_right_eq box36647_4_gram168_checked box36647_4_gram169_checked

def box36647_4_gram163 : Tree 11 := .split 3 0x42a6a4659864 5 6 (183551131428281) box36647_4_gram164 box36647_4_gram167
private theorem box36647_4_gram163_checked : box36647_4_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram151_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram163_run box36647_4_gram163_left_eq box36647_4_gram163_right_eq box36647_4_gram164_checked box36647_4_gram167_checked

def box36647_4_gram151 : Tree 11 := .split 5 0x904140519154a4515041 4 6 (-170735203596236) box36647_4_gram152 box36647_4_gram163
private theorem box36647_4_gram151_checked : box36647_4_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram150_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram151_run box36647_4_gram151_left_eq box36647_4_gram151_right_eq box36647_4_gram152_checked box36647_4_gram163_checked

private def box36647_4_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram150_right.bind (run row36647Orientation.signs 2 0x42514051))).map Grid.toRows)
private def box36647_4_gram172_run0 : Option (Grid 11) := box36647_4_gram172_run0Rows.map Grid.ofRows
private theorem box36647_4_gram172_run0_eq : (box36647_4_gram150_right.bind (run row36647Orientation.signs 2 0x42514051)) = box36647_4_gram172_run0 := by decide +kernel

private theorem box36647_4_gram172_run : box36647_4_gram150_right.bind (run row36647Orientation.signs 2 0x42514051) = box36647_4_gram172_run0 :=
  box36647_4_gram172_run0_eq

private def box36647_4_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram172_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram172_left : Option (Grid 11) := box36647_4_gram172_leftRows.map Grid.ofRows
private theorem box36647_4_gram172_left_eq : splitChild? row36647Orientation.signs box36647_4_gram172_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram172_left := by decide +kernel

private def box36647_4_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram172_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram172_right : Option (Grid 11) := box36647_4_gram172_rightRows.map Grid.ofRows
private theorem box36647_4_gram172_right_eq : splitChild? row36647Orientation.signs box36647_4_gram172_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram172_right := by decide +kernel

private def box36647_4_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram172_left.bind (run row36647Orientation.signs 8 0x429692549562429692549562925495629254956242969254429692544296925442969254429692a1a9649154a496986495648654))).map Grid.toRows)
private def box36647_4_gram173_run0 : Option (Grid 11) := box36647_4_gram173_run0Rows.map Grid.ofRows
private theorem box36647_4_gram173_run0_eq : (box36647_4_gram172_left.bind (run row36647Orientation.signs 8 0x429692549562429692549562925495629254956242969254429692544296925442969254429692a1a9649154a496986495648654)) = box36647_4_gram173_run0 := by decide +kernel

private def box36647_4_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram173_run0.bind (run row36647Orientation.signs 8 0x429692549562429692549562925495629254956242969254429692544296925442969254))).map Grid.toRows)
private def box36647_4_gram173_run8 : Option (Grid 11) := box36647_4_gram173_run8Rows.map Grid.ofRows
private theorem box36647_4_gram173_run8_eq : (box36647_4_gram173_run0.bind (run row36647Orientation.signs 8 0x429692549562429692549562925495629254956242969254429692544296925442969254)) = box36647_4_gram173_run8 := by decide +kernel

private def box36647_4_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram173_run8.bind (run row36647Orientation.signs 8 0x4296925495624296925495629254956292549562))).map Grid.toRows)
private def box36647_4_gram173_run16 : Option (Grid 11) := box36647_4_gram173_run16Rows.map Grid.ofRows
private theorem box36647_4_gram173_run16_eq : (box36647_4_gram173_run8.bind (run row36647Orientation.signs 8 0x4296925495624296925495629254956292549562)) = box36647_4_gram173_run16 := by decide +kernel

private def box36647_4_gram173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram173_run16.bind (run row36647Orientation.signs 2 0x42969254))).map Grid.toRows)
private def box36647_4_gram173_run24 : Option (Grid 11) := box36647_4_gram173_run24Rows.map Grid.ofRows
private theorem box36647_4_gram173_run24_eq : (box36647_4_gram173_run16.bind (run row36647Orientation.signs 2 0x42969254)) = box36647_4_gram173_run24 := by decide +kernel

private theorem box36647_4_gram173_run : box36647_4_gram172_left.bind (run row36647Orientation.signs 26 0x429692549562429692549562925495629254956242969254429692544296925442969254429692a1a9649154a496986495648654) = box36647_4_gram173_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x429692549562429692549562925495629254956242969254429692544296925442969254429692a1a9649154a496986495648654 box36647_4_gram173_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x429692549562429692549562925495629254956242969254429692544296925442969254 box36647_4_gram173_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x4296925495624296925495629254956292549562 box36647_4_gram173_run16_eq (box36647_4_gram173_run24_eq)))

private def box36647_4_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram173_run24 0 0 5 6 (183551131428281) false).map Grid.toRows)
private def box36647_4_gram173_left : Option (Grid 11) := box36647_4_gram173_leftRows.map Grid.ofRows
private theorem box36647_4_gram173_left_eq : splitChild? row36647Orientation.signs box36647_4_gram173_run24 0 0 5 6 (183551131428281) false = box36647_4_gram173_left := by decide +kernel

private def box36647_4_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram173_run24 0 0 5 6 (183551131428281) true).map Grid.toRows)
private def box36647_4_gram173_right : Option (Grid 11) := box36647_4_gram173_rightRows.map Grid.ofRows
private theorem box36647_4_gram173_right_eq : splitChild? row36647Orientation.signs box36647_4_gram173_run24 0 0 5 6 (183551131428281) true = box36647_4_gram173_right := by decide +kernel

private def box36647_4_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram173_left.bind (run row36647Orientation.signs 8 0x82a921a942966194925491549562a452429692549562a96142966194925491549562429692549562429692549562429692549562429692549562925495624296925495624296927676a592549562a7526152425182a6429621a5a26592549562))).map Grid.toRows)
private def box36647_4_gram174_run0 : Option (Grid 11) := box36647_4_gram174_run0Rows.map Grid.ofRows
private theorem box36647_4_gram174_run0_eq : (box36647_4_gram173_left.bind (run row36647Orientation.signs 8 0x82a921a942966194925491549562a452429692549562a96142966194925491549562429692549562429692549562429692549562429692549562925495624296925495624296927676a592549562a7526152425182a6429621a5a26592549562)) = box36647_4_gram174_run0 := by decide +kernel

private def box36647_4_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram174_run0.bind (run row36647Orientation.signs 8 0x82a921a942966194925491549562a452429692549562a96142966194925491549562429692549562429692549562429692549562429692549562925495624296925495624296927676a592549562a752))).map Grid.toRows)
private def box36647_4_gram174_run8 : Option (Grid 11) := box36647_4_gram174_run8Rows.map Grid.ofRows
private theorem box36647_4_gram174_run8_eq : (box36647_4_gram174_run0.bind (run row36647Orientation.signs 8 0x82a921a942966194925491549562a452429692549562a96142966194925491549562429692549562429692549562429692549562429692549562925495624296925495624296927676a592549562a752)) = box36647_4_gram174_run8 := by decide +kernel

private def box36647_4_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram174_run8.bind (run row36647Orientation.signs 8 0x82a921a942966194925491549562a452429692549562a96142966194925491549562429692549562429692549562429692549562429692549562925495624296))).map Grid.toRows)
private def box36647_4_gram174_run16 : Option (Grid 11) := box36647_4_gram174_run16Rows.map Grid.ofRows
private theorem box36647_4_gram174_run16_eq : (box36647_4_gram174_run8.bind (run row36647Orientation.signs 8 0x82a921a942966194925491549562a452429692549562a96142966194925491549562429692549562429692549562429692549562429692549562925495624296)) = box36647_4_gram174_run16 := by decide +kernel

private def box36647_4_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram174_run16.bind (run row36647Orientation.signs 8 0x82a921a942966194925491549562a452429692549562a961429661949254915495624296925495624296925495624296))).map Grid.toRows)
private def box36647_4_gram174_run24 : Option (Grid 11) := box36647_4_gram174_run24Rows.map Grid.ofRows
private theorem box36647_4_gram174_run24_eq : (box36647_4_gram174_run16.bind (run row36647Orientation.signs 8 0x82a921a942966194925491549562a452429692549562a961429661949254915495624296925495624296925495624296)) = box36647_4_gram174_run24 := by decide +kernel

private def box36647_4_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram174_run24.bind (run row36647Orientation.signs 8 0x82a921a942966194925491549562a452429692549562a9614296619492549154))).map Grid.toRows)
private def box36647_4_gram174_run32 : Option (Grid 11) := box36647_4_gram174_run32Rows.map Grid.ofRows
private theorem box36647_4_gram174_run32_eq : (box36647_4_gram174_run24.bind (run row36647Orientation.signs 8 0x82a921a942966194925491549562a452429692549562a9614296619492549154)) = box36647_4_gram174_run32 := by decide +kernel

private def box36647_4_gram174_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram174_run32.bind (run row36647Orientation.signs 8 0x82a921a942966194925491549562a452))).map Grid.toRows)
private def box36647_4_gram174_run40 : Option (Grid 11) := box36647_4_gram174_run40Rows.map Grid.ofRows
private theorem box36647_4_gram174_run40_eq : (box36647_4_gram174_run32.bind (run row36647Orientation.signs 8 0x82a921a942966194925491549562a452)) = box36647_4_gram174_run40 := by decide +kernel

private theorem box36647_4_gram174_run : box36647_4_gram173_left.bind (run row36647Orientation.signs 48 0x82a921a942966194925491549562a452429692549562a96142966194925491549562429692549562429692549562429692549562429692549562925495624296925495624296927676a592549562a7526152425182a6429621a5a26592549562) = box36647_4_gram174_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x82a921a942966194925491549562a452429692549562a96142966194925491549562429692549562429692549562429692549562429692549562925495624296925495624296927676a592549562a7526152425182a6429621a5a26592549562 box36647_4_gram174_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x82a921a942966194925491549562a452429692549562a96142966194925491549562429692549562429692549562429692549562429692549562925495624296925495624296927676a592549562a752 box36647_4_gram174_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x82a921a942966194925491549562a452429692549562a96142966194925491549562429692549562429692549562429692549562429692549562925495624296 box36647_4_gram174_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x82a921a942966194925491549562a452429692549562a961429661949254915495624296925495624296925495624296 box36647_4_gram174_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x82a921a942966194925491549562a452429692549562a9614296619492549154 box36647_4_gram174_run32_eq (box36647_4_gram174_run40_eq)))))

private def box36647_4_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram174_run40 0 0 4 5 (29759997443728) false).map Grid.toRows)
private def box36647_4_gram174_left : Option (Grid 11) := box36647_4_gram174_leftRows.map Grid.ofRows
private theorem box36647_4_gram174_left_eq : splitChild? row36647Orientation.signs box36647_4_gram174_run40 0 0 4 5 (29759997443728) false = box36647_4_gram174_left := by decide +kernel

private def box36647_4_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram174_run40 0 0 4 5 (29759997443728) true).map Grid.toRows)
private def box36647_4_gram174_right : Option (Grid 11) := box36647_4_gram174_rightRows.map Grid.ofRows
private theorem box36647_4_gram174_right_eq : splitChild? row36647Orientation.signs box36647_4_gram174_run40 0 0 4 5 (29759997443728) true = box36647_4_gram174_right := by decide +kernel

private def box36647_4_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram174_left.bind (run row36647Orientation.signs 8 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154215495626152a96185a921a985a6429661949254915495626152a96121a9429661949254915495626152a96142514051))).map Grid.toRows)
private def box36647_4_gram175_run0 : Option (Grid 11) := box36647_4_gram175_run0Rows.map Grid.ofRows
private theorem box36647_4_gram175_run0_eq : (box36647_4_gram174_left.bind (run row36647Orientation.signs 8 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154215495626152a96185a921a985a6429661949254915495626152a96121a9429661949254915495626152a96142514051)) = box36647_4_gram175_run0 := by decide +kernel

private def box36647_4_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram175_run0.bind (run row36647Orientation.signs 8 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154215495626152a96185a921a985a6429661949254915495626152a96121a94296))).map Grid.toRows)
private def box36647_4_gram175_run8 : Option (Grid 11) := box36647_4_gram175_run8Rows.map Grid.ofRows
private theorem box36647_4_gram175_run8_eq : (box36647_4_gram175_run0.bind (run row36647Orientation.signs 8 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154215495626152a96185a921a985a6429661949254915495626152a96121a94296)) = box36647_4_gram175_run8 := by decide +kernel

private def box36647_4_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram175_run8.bind (run row36647Orientation.signs 8 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154215495626152a96185a921a985a64296))).map Grid.toRows)
private def box36647_4_gram175_run16 : Option (Grid 11) := box36647_4_gram175_run16Rows.map Grid.ofRows
private theorem box36647_4_gram175_run16_eq : (box36647_4_gram175_run8.bind (run row36647Orientation.signs 8 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154215495626152a96185a921a985a64296)) = box36647_4_gram175_run16 := by decide +kernel

private def box36647_4_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram175_run16.bind (run row36647Orientation.signs 8 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154))).map Grid.toRows)
private def box36647_4_gram175_run24 : Option (Grid 11) := box36647_4_gram175_run24Rows.map Grid.ofRows
private theorem box36647_4_gram175_run24_eq : (box36647_4_gram175_run16.bind (run row36647Orientation.signs 8 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154)) = box36647_4_gram175_run24 := by decide +kernel

private def box36647_4_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram175_run24.bind (run row36647Orientation.signs 8 0x108280418120821082a99854215480549562a96140518041))).map Grid.toRows)
private def box36647_4_gram175_run32 : Option (Grid 11) := box36647_4_gram175_run32Rows.map Grid.ofRows
private theorem box36647_4_gram175_run32_eq : (box36647_4_gram175_run24.bind (run row36647Orientation.signs 8 0x108280418120821082a99854215480549562a96140518041)) = box36647_4_gram175_run32 := by decide +kernel

private def box36647_4_gram175_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram175_run32.bind (run row36647Orientation.signs 4 0x1082804181208210))).map Grid.toRows)
private def box36647_4_gram175_run40 : Option (Grid 11) := box36647_4_gram175_run40Rows.map Grid.ofRows
private theorem box36647_4_gram175_run40_eq : (box36647_4_gram175_run32.bind (run row36647Orientation.signs 4 0x1082804181208210)) = box36647_4_gram175_run40 := by decide +kernel

private theorem box36647_4_gram175_run : box36647_4_gram174_left.bind (run row36647Orientation.signs 44 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154215495626152a96185a921a985a6429661949254915495626152a96121a9429661949254915495626152a96142514051) = box36647_4_gram175_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154215495626152a96185a921a985a6429661949254915495626152a96121a9429661949254915495626152a96142514051 box36647_4_gram175_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154215495626152a96185a921a985a6429661949254915495626152a96121a94296 box36647_4_gram175_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154215495626152a96185a921a985a64296 box36647_4_gram175_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154 box36647_4_gram175_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x108280418120821082a99854215480549562a96140518041 box36647_4_gram175_run32_eq (box36647_4_gram175_run40_eq)))))

def box36647_4_gram175 : Tree 11 := .close 44 0x108280418120821082a99854215480549562a96140518041502185a981a942966194985492549154215495626152a96185a921a985a6429661949254915495626152a96121a9429661949254915495626152a96142514051
private theorem box36647_4_gram175_checked : box36647_4_gram175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram174_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram175_run (by decide +kernel)

private def box36647_4_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram174_right.bind (run row36647Orientation.signs 8 0x50848054508240814051804150218120821085a982a981a9809598549154215490549562a94295424051502185a9429695649854925421549562a452a94285424251))).map Grid.toRows)
private def box36647_4_gram176_run0 : Option (Grid 11) := box36647_4_gram176_run0Rows.map Grid.ofRows
private theorem box36647_4_gram176_run0_eq : (box36647_4_gram174_right.bind (run row36647Orientation.signs 8 0x50848054508240814051804150218120821085a982a981a9809598549154215490549562a94295424051502185a9429695649854925421549562a452a94285424251)) = box36647_4_gram176_run0 := by decide +kernel

private def box36647_4_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram176_run0.bind (run row36647Orientation.signs 8 0x50848054508240814051804150218120821085a982a981a9809598549154215490549562a94295424051502185a942969564))).map Grid.toRows)
private def box36647_4_gram176_run8 : Option (Grid 11) := box36647_4_gram176_run8Rows.map Grid.ofRows
private theorem box36647_4_gram176_run8_eq : (box36647_4_gram176_run0.bind (run row36647Orientation.signs 8 0x50848054508240814051804150218120821085a982a981a9809598549154215490549562a94295424051502185a942969564)) = box36647_4_gram176_run8 := by decide +kernel

private def box36647_4_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram176_run8.bind (run row36647Orientation.signs 8 0x50848054508240814051804150218120821085a982a981a980959854915421549054))).map Grid.toRows)
private def box36647_4_gram176_run16 : Option (Grid 11) := box36647_4_gram176_run16Rows.map Grid.ofRows
private theorem box36647_4_gram176_run16_eq : (box36647_4_gram176_run8.bind (run row36647Orientation.signs 8 0x50848054508240814051804150218120821085a982a981a980959854915421549054)) = box36647_4_gram176_run16 := by decide +kernel

private def box36647_4_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram176_run16.bind (run row36647Orientation.signs 8 0x508480545082408140518041502181208210))).map Grid.toRows)
private def box36647_4_gram176_run24 : Option (Grid 11) := box36647_4_gram176_run24Rows.map Grid.ofRows
private theorem box36647_4_gram176_run24_eq : (box36647_4_gram176_run16.bind (run row36647Orientation.signs 8 0x508480545082408140518041502181208210)) = box36647_4_gram176_run24 := by decide +kernel

private def box36647_4_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram176_run24.bind (run row36647Orientation.signs 1 0x5084))).map Grid.toRows)
private def box36647_4_gram176_run32 : Option (Grid 11) := box36647_4_gram176_run32Rows.map Grid.ofRows
private theorem box36647_4_gram176_run32_eq : (box36647_4_gram176_run24.bind (run row36647Orientation.signs 1 0x5084)) = box36647_4_gram176_run32 := by decide +kernel

private theorem box36647_4_gram176_run : box36647_4_gram174_right.bind (run row36647Orientation.signs 33 0x50848054508240814051804150218120821085a982a981a9809598549154215490549562a94295424051502185a9429695649854925421549562a452a94285424251) = box36647_4_gram176_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x50848054508240814051804150218120821085a982a981a9809598549154215490549562a94295424051502185a9429695649854925421549562a452a94285424251 box36647_4_gram176_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x50848054508240814051804150218120821085a982a981a9809598549154215490549562a94295424051502185a942969564 box36647_4_gram176_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x50848054508240814051804150218120821085a982a981a980959854915421549054 box36647_4_gram176_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x508480545082408140518041502181208210 box36647_4_gram176_run24_eq (box36647_4_gram176_run32_eq))))

def box36647_4_gram176 : Tree 11 := .close 33 0x50848054508240814051804150218120821085a982a981a9809598549154215490549562a94295424051502185a9429695649854925421549562a452a94285424251
private theorem box36647_4_gram176_checked : box36647_4_gram176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram174_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram176_run (by decide +kernel)

def box36647_4_gram174 : Tree 11 := .split 48 0x82a921a942966194925491549562a452429692549562a96142966194925491549562429692549562429692549562429692549562429692549562925495624296925495624296927676a592549562a7526152425182a6429621a5a26592549562 4 5 (29759997443728) box36647_4_gram175 box36647_4_gram176
private theorem box36647_4_gram174_checked : box36647_4_gram174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram173_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram174_run box36647_4_gram174_left_eq box36647_4_gram174_right_eq box36647_4_gram175_checked box36647_4_gram176_checked

private def box36647_4_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram173_right.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a961704174964296927676a5a47561759254915471a2a752a4526152a052425174964296927676a521a5a7657465a265956492549562))).map Grid.toRows)
private def box36647_4_gram177_run0 : Option (Grid 11) := box36647_4_gram177_run0Rows.map Grid.ofRows
private theorem box36647_4_gram177_run0_eq : (box36647_4_gram173_right.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a961704174964296927676a5a47561759254915471a2a752a4526152a052425174964296927676a521a5a7657465a265956492549562)) = box36647_4_gram177_run0 := by decide +kernel

private def box36647_4_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram177_run0.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a961704174964296927676a5a47561759254915471a2a752a4526152a0524251749642969276))).map Grid.toRows)
private def box36647_4_gram177_run8 : Option (Grid 11) := box36647_4_gram177_run8Rows.map Grid.ofRows
private theorem box36647_4_gram177_run8_eq : (box36647_4_gram177_run0.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a961704174964296927676a5a47561759254915471a2a752a4526152a0524251749642969276)) = box36647_4_gram177_run8 := by decide +kernel

private def box36647_4_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram177_run8.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a961704174964296927676a5a47561759254915471a2))).map Grid.toRows)
private def box36647_4_gram177_run16 : Option (Grid 11) := box36647_4_gram177_run16Rows.map Grid.ofRows
private theorem box36647_4_gram177_run16_eq : (box36647_4_gram177_run8.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a961704174964296927676a5a47561759254915471a2)) = box36647_4_gram177_run16 := by decide +kernel

private def box36647_4_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram177_run16.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a96170417496))).map Grid.toRows)
private def box36647_4_gram177_run24 : Option (Grid 11) := box36647_4_gram177_run24Rows.map Grid.ofRows
private theorem box36647_4_gram177_run24_eq : (box36647_4_gram177_run16.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a96170417496)) = box36647_4_gram177_run24 := by decide +kernel

private def box36647_4_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram177_run24.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254))).map Grid.toRows)
private def box36647_4_gram177_run32 : Option (Grid 11) := box36647_4_gram177_run32Rows.map Grid.ofRows
private theorem box36647_4_gram177_run32_eq : (box36647_4_gram177_run24.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254)) = box36647_4_gram177_run32 := by decide +kernel

private def box36647_4_gram177_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram177_run32.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942))).map Grid.toRows)
private def box36647_4_gram177_run40 : Option (Grid 11) := box36647_4_gram177_run40Rows.map Grid.ofRows
private theorem box36647_4_gram177_run40_eq : (box36647_4_gram177_run32.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942)) = box36647_4_gram177_run40 := by decide +kernel

private def box36647_4_gram177_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram177_run40.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a94296317698549254))).map Grid.toRows)
private def box36647_4_gram177_run48 : Option (Grid 11) := box36647_4_gram177_run48Rows.map Grid.ofRows
private theorem box36647_4_gram177_run48_eq : (box36647_4_gram177_run40.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321a0213120321081a94296317698549254)) = box36647_4_gram177_run48 := by decide +kernel

private def box36647_4_gram177_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram177_run48.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321))).map Grid.toRows)
private def box36647_4_gram177_run56 : Option (Grid 11) := box36647_4_gram177_run56Rows.map Grid.ofRows
private theorem box36647_4_gram177_run56_eq : (box36647_4_gram177_run48.bind (run row36647Orientation.signs 8 0xa210a17571652154a0836152a3428041a321)) = box36647_4_gram177_run56 := by decide +kernel

private def box36647_4_gram177_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram177_run56.bind (run row36647Orientation.signs 1 0xa210))).map Grid.toRows)
private def box36647_4_gram177_run64 : Option (Grid 11) := box36647_4_gram177_run64Rows.map Grid.ofRows
private theorem box36647_4_gram177_run64_eq : (box36647_4_gram177_run56.bind (run row36647Orientation.signs 1 0xa210)) = box36647_4_gram177_run64 := by decide +kernel

private theorem box36647_4_gram177_run : box36647_4_gram173_right.bind (run row36647Orientation.signs 65 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a961704174964296927676a5a47561759254915471a2a752a4526152a052425174964296927676a521a5a7657465a265956492549562) = box36647_4_gram177_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a961704174964296927676a5a47561759254915471a2a752a4526152a052425174964296927676a521a5a7657465a265956492549562 box36647_4_gram177_run0_eq (run_from_eq row36647Orientation.signs 8 49 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a961704174964296927676a5a47561759254915471a2a752a4526152a0524251749642969276 box36647_4_gram177_run8_eq (run_from_eq row36647Orientation.signs 8 41 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a961704174964296927676a5a47561759254915471a2 box36647_4_gram177_run16_eq (run_from_eq row36647Orientation.signs 8 33 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a96170417496 box36647_4_gram177_run24_eq (run_from_eq row36647Orientation.signs 8 25 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254 box36647_4_gram177_run32_eq (run_from_eq row36647Orientation.signs 8 17 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942 box36647_4_gram177_run40_eq (run_from_eq row36647Orientation.signs 8 9 0xa210a17571652154a0836152a3428041a321a0213120321081a94296317698549254 box36647_4_gram177_run48_eq (run_from_eq row36647Orientation.signs 8 1 0xa210a17571652154a0836152a3428041a321 box36647_4_gram177_run56_eq (box36647_4_gram177_run64_eq))))))))

def box36647_4_gram177 : Tree 11 := .close 65 0xa210a17571652154a0836152a3428041a321a0213120321081a9429631769854925491542154637243729562a4526152a942327085a921a985a64296a17561759254915471549562a452a942a961704174964296927676a5a47561759254915471a2a752a4526152a052425174964296927676a521a5a7657465a265956492549562
private theorem box36647_4_gram177_checked : box36647_4_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram173_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram177_run (by decide +kernel)

def box36647_4_gram173 : Tree 11 := .split 26 0x429692549562429692549562925495629254956242969254429692544296925442969254429692a1a9649154a496986495648654 5 6 (183551131428281) box36647_4_gram174 box36647_4_gram177
private theorem box36647_4_gram173_checked : box36647_4_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram172_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram173_run box36647_4_gram173_left_eq box36647_4_gram173_right_eq box36647_4_gram174_checked box36647_4_gram177_checked

private def box36647_4_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram172_right.bind (run row36647Orientation.signs 3 0x749642969564))).map Grid.toRows)
private def box36647_4_gram178_run0 : Option (Grid 11) := box36647_4_gram178_run0Rows.map Grid.ofRows
private theorem box36647_4_gram178_run0_eq : (box36647_4_gram172_right.bind (run row36647Orientation.signs 3 0x749642969564)) = box36647_4_gram178_run0 := by decide +kernel

private theorem box36647_4_gram178_run : box36647_4_gram172_right.bind (run row36647Orientation.signs 3 0x749642969564) = box36647_4_gram178_run0 :=
  box36647_4_gram178_run0_eq

private def box36647_4_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram178_run0 0 0 5 6 (183551131428281) false).map Grid.toRows)
private def box36647_4_gram178_left : Option (Grid 11) := box36647_4_gram178_leftRows.map Grid.ofRows
private theorem box36647_4_gram178_left_eq : splitChild? row36647Orientation.signs box36647_4_gram178_run0 0 0 5 6 (183551131428281) false = box36647_4_gram178_left := by decide +kernel

private def box36647_4_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram178_run0 0 0 5 6 (183551131428281) true).map Grid.toRows)
private def box36647_4_gram178_right : Option (Grid 11) := box36647_4_gram178_rightRows.map Grid.ofRows
private theorem box36647_4_gram178_right_eq : splitChild? row36647Orientation.signs box36647_4_gram178_run0 0 0 5 6 (183551131428281) true = box36647_4_gram178_right := by decide +kernel

private def box36647_4_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram178_left.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a4526452a961429661949254915495624296925495624296a96492549276427676a5a7526152425182a642a621a57465a265))).map Grid.toRows)
private def box36647_4_gram179_run0 : Option (Grid 11) := box36647_4_gram179_run0Rows.map Grid.ofRows
private theorem box36647_4_gram179_run0_eq : (box36647_4_gram178_left.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a4526452a961429661949254915495624296925495624296a96492549276427676a5a7526152425182a642a621a57465a265)) = box36647_4_gram179_run0 := by decide +kernel

private def box36647_4_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram179_run0.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a4526452a961429661949254915495624296925495624296a96492549276427676a5))).map Grid.toRows)
private def box36647_4_gram179_run8 : Option (Grid 11) := box36647_4_gram179_run8Rows.map Grid.ofRows
private theorem box36647_4_gram179_run8_eq : (box36647_4_gram179_run0.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a4526452a961429661949254915495624296925495624296a96492549276427676a5)) = box36647_4_gram179_run8 := by decide +kernel

private def box36647_4_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram179_run8.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a4526452a961429661949254915495624296))).map Grid.toRows)
private def box36647_4_gram179_run16 : Option (Grid 11) := box36647_4_gram179_run16Rows.map Grid.ofRows
private theorem box36647_4_gram179_run16_eq : (box36647_4_gram179_run8.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a4526452a961429661949254915495624296)) = box36647_4_gram179_run16 := by decide +kernel

private def box36647_4_gram179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram179_run16.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a452))).map Grid.toRows)
private def box36647_4_gram179_run24 : Option (Grid 11) := box36647_4_gram179_run24Rows.map Grid.ofRows
private theorem box36647_4_gram179_run24_eq : (box36647_4_gram179_run16.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a452)) = box36647_4_gram179_run24 := by decide +kernel

private def box36647_4_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram179_run24.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a46264528542))).map Grid.toRows)
private def box36647_4_gram179_run32 : Option (Grid 11) := box36647_4_gram179_run32Rows.map Grid.ofRows
private theorem box36647_4_gram179_run32_eq : (box36647_4_gram179_run24.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a46264528542)) = box36647_4_gram179_run32 := by decide +kernel

private def box36647_4_gram179_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram179_run32.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a9))).map Grid.toRows)
private def box36647_4_gram179_run40 : Option (Grid 11) := box36647_4_gram179_run40Rows.map Grid.ofRows
private theorem box36647_4_gram179_run40_eq : (box36647_4_gram179_run32.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a9)) = box36647_4_gram179_run40 := by decide +kernel

private def box36647_4_gram179_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram179_run40.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a962))).map Grid.toRows)
private def box36647_4_gram179_run48 : Option (Grid 11) := box36647_4_gram179_run48Rows.map Grid.ofRows
private theorem box36647_4_gram179_run48_eq : (box36647_4_gram179_run40.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a962)) = box36647_4_gram179_run48 := by decide +kernel

private def box36647_4_gram179_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram179_run48.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a94296))).map Grid.toRows)
private def box36647_4_gram179_run56 : Option (Grid 11) := box36647_4_gram179_run56Rows.map Grid.ofRows
private theorem box36647_4_gram179_run56_eq : (box36647_4_gram179_run48.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a94296)) = box36647_4_gram179_run56 := by decide +kernel

private def box36647_4_gram179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram179_run56.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a94296809592649854815421549562))).map Grid.toRows)
private def box36647_4_gram179_run64 : Option (Grid 11) := box36647_4_gram179_run64Rows.map Grid.ofRows
private theorem box36647_4_gram179_run64_eq : (box36647_4_gram179_run56.bind (run row36647Orientation.signs 8 0x804240814051824150218120821082a94296809592649854815421549562)) = box36647_4_gram179_run64 := by decide +kernel

private def box36647_4_gram179_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram179_run64.bind (run row36647Orientation.signs 7 0x8042408140518241502181208210))).map Grid.toRows)
private def box36647_4_gram179_run72 : Option (Grid 11) := box36647_4_gram179_run72Rows.map Grid.ofRows
private theorem box36647_4_gram179_run72_eq : (box36647_4_gram179_run64.bind (run row36647Orientation.signs 7 0x8042408140518241502181208210)) = box36647_4_gram179_run72 := by decide +kernel

private theorem box36647_4_gram179_run : box36647_4_gram178_left.bind (run row36647Orientation.signs 79 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a4526452a961429661949254915495624296925495624296a96492549276427676a5a7526152425182a642a621a57465a265) = box36647_4_gram179_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a4526452a961429661949254915495624296925495624296a96492549276427676a5a7526152425182a642a621a57465a265 box36647_4_gram179_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a4526452a961429661949254915495624296925495624296a96492549276427676a5 box36647_4_gram179_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a4526452a961429661949254915495624296 box36647_4_gram179_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a452 box36647_4_gram179_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a46264528542 box36647_4_gram179_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a9 box36647_4_gram179_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a962 box36647_4_gram179_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a94296 box36647_4_gram179_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x804240814051824150218120821082a94296809592649854815421549562 box36647_4_gram179_run64_eq (box36647_4_gram179_run72_eq)))))))))

def box36647_4_gram179 : Tree 11 := .close 79 0x804240814051824150218120821082a942968095926498548154215495626452504290a1a961a02185a981a9429621656194a96492649854915491a2a9629562a462a45264526152a05285a921a94296a964926498549562a4626452854282a94296a4659864925491549562a4526452a961429661949254915495624296925495624296a96492549276427676a5a7526152425182a642a621a57465a265
private theorem box36647_4_gram179_checked : box36647_4_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram178_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram179_run (by decide +kernel)

private def box36647_4_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram178_right.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a295626452a052a94242966194a9649264925491549562a45261524296927676a59254a7524251427676a521a57465a2659564))).map Grid.toRows)
private def box36647_4_gram180_run0 : Option (Grid 11) := box36647_4_gram180_run0Rows.map Grid.ofRows
private theorem box36647_4_gram180_run0_eq : (box36647_4_gram178_right.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a295626452a052a94242966194a9649264925491549562a45261524296927676a59254a7524251427676a521a57465a2659564)) = box36647_4_gram180_run0 := by decide +kernel

private def box36647_4_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram180_run0.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a295626452a052a94242966194a9649264925491549562a45261524296927676a59254))).map Grid.toRows)
private def box36647_4_gram180_run8 : Option (Grid 11) := box36647_4_gram180_run8Rows.map Grid.ofRows
private theorem box36647_4_gram180_run8_eq : (box36647_4_gram180_run0.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a295626452a052a94242966194a9649264925491549562a45261524296927676a59254)) = box36647_4_gram180_run8 := by decide +kernel

private def box36647_4_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram180_run8.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a295626452a052a94242966194a96492649254))).map Grid.toRows)
private def box36647_4_gram180_run16 : Option (Grid 11) := box36647_4_gram180_run16Rows.map Grid.ofRows
private theorem box36647_4_gram180_run16_eq : (box36647_4_gram180_run8.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a295626452a052a94242966194a96492649254)) = box36647_4_gram180_run16 := by decide +kernel

private def box36647_4_gram180_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram180_run16.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a29562))).map Grid.toRows)
private def box36647_4_gram180_run24 : Option (Grid 11) := box36647_4_gram180_run24Rows.map Grid.ofRows
private theorem box36647_4_gram180_run24_eq : (box36647_4_gram180_run16.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a29562)) = box36647_4_gram180_run24 := by decide +kernel

private def box36647_4_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram180_run24.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a6))).map Grid.toRows)
private def box36647_4_gram180_run32 : Option (Grid 11) := box36647_4_gram180_run32Rows.map Grid.ofRows
private theorem box36647_4_gram180_run32_eq : (box36647_4_gram180_run24.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a6)) = box36647_4_gram180_run32 := by decide +kernel

private def box36647_4_gram180_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram180_run32.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821085a982a9429681958095985492549154))).map Grid.toRows)
private def box36647_4_gram180_run40 : Option (Grid 11) := box36647_4_gram180_run40Rows.map Grid.ofRows
private theorem box36647_4_gram180_run40_eq : (box36647_4_gram180_run32.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821085a982a9429681958095985492549154)) = box36647_4_gram180_run40 := by decide +kernel

private def box36647_4_gram180_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram180_run40.bind (run row36647Orientation.signs 8 0x50848054504240814051502181208210))).map Grid.toRows)
private def box36647_4_gram180_run48 : Option (Grid 11) := box36647_4_gram180_run48Rows.map Grid.ofRows
private theorem box36647_4_gram180_run48_eq : (box36647_4_gram180_run40.bind (run row36647Orientation.signs 8 0x50848054504240814051502181208210)) = box36647_4_gram180_run48 := by decide +kernel

private theorem box36647_4_gram180_run : box36647_4_gram178_right.bind (run row36647Orientation.signs 56 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a295626452a052a94242966194a9649264925491549562a45261524296927676a59254a7524251427676a521a57465a2659564) = box36647_4_gram180_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a295626452a052a94242966194a9649264925491549562a45261524296927676a59254a7524251427676a521a57465a2659564 box36647_4_gram180_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a295626452a052a94242966194a9649264925491549562a45261524296927676a59254 box36647_4_gram180_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a295626452a052a94242966194a96492649254 box36647_4_gram180_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a29562 box36647_4_gram180_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a6 box36647_4_gram180_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x5084805450424081405150218120821085a982a9429681958095985492549154 box36647_4_gram180_run40_eq (box36647_4_gram180_run48_eq))))))

def box36647_4_gram180 : Tree 11 := .close 56 0x5084805450424081405150218120821085a982a942968195809598549254915421549562504290a1a961a02185a985a682a64296219598649254915491a295626452a052a94242966194a9649264925491549562a45261524296927676a59254a7524251427676a521a57465a2659564
private theorem box36647_4_gram180_checked : box36647_4_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram178_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram180_run (by decide +kernel)

def box36647_4_gram178 : Tree 11 := .split 3 0x749642969564 5 6 (183551131428281) box36647_4_gram179 box36647_4_gram180
private theorem box36647_4_gram178_checked : box36647_4_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram172_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram178_run box36647_4_gram178_left_eq box36647_4_gram178_right_eq box36647_4_gram179_checked box36647_4_gram180_checked

def box36647_4_gram172 : Tree 11 := .split 2 0x42514051 4 6 (-170735203596236) box36647_4_gram173 box36647_4_gram178
private theorem box36647_4_gram172_checked : box36647_4_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram150_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram172_run box36647_4_gram172_left_eq box36647_4_gram172_right_eq box36647_4_gram173_checked box36647_4_gram178_checked

def box36647_4_gram150 : Tree 11 := .split 5 0x927676a5a75221a5a265 4 5 (16944069611682) box36647_4_gram151 box36647_4_gram172
theorem box36647_4_gram150_checked : box36647_4_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram120_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram150_run box36647_4_gram150_left_eq box36647_4_gram150_right_eq box36647_4_gram151_checked box36647_4_gram172_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
