module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_3_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram152_right.bind (run row36647Orientation.signs 6 0x927676a5a752615221a5a265))).map Grid.toRows)
private def box36647_3_gram184_run0 : Option (Grid 11) := box36647_3_gram184_run0Rows.map Grid.ofRows
private theorem box36647_3_gram184_run0_eq : (box36647_3_gram152_right.bind (run row36647Orientation.signs 6 0x927676a5a752615221a5a265)) = box36647_3_gram184_run0 := by decide +kernel

private theorem box36647_3_gram184_run : box36647_3_gram152_right.bind (run row36647Orientation.signs 6 0x927676a5a752615221a5a265) = box36647_3_gram184_run0 :=
  box36647_3_gram184_run0_eq

private def box36647_3_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram184_run0 0 0 4 5 (15844170408247) false).map Grid.toRows)
private def box36647_3_gram184_left : Option (Grid 11) := box36647_3_gram184_leftRows.map Grid.ofRows
private theorem box36647_3_gram184_left_eq : splitChild? row36647Orientation.signs box36647_3_gram184_run0 0 0 4 5 (15844170408247) false = box36647_3_gram184_left := by decide +kernel

private def box36647_3_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram184_run0 0 0 4 5 (15844170408247) true).map Grid.toRows)
private def box36647_3_gram184_right : Option (Grid 11) := box36647_3_gram184_rightRows.map Grid.ofRows
private theorem box36647_3_gram184_right_eq : splitChild? row36647Orientation.signs box36647_3_gram184_run0 0 0 4 5 (15844170408247) true = box36647_3_gram184_right := by decide +kernel

private def box36647_3_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram184_left.bind (run row36647Orientation.signs 5 0x904140519154a4515041))).map Grid.toRows)
private def box36647_3_gram185_run0 : Option (Grid 11) := box36647_3_gram185_run0Rows.map Grid.ofRows
private theorem box36647_3_gram185_run0_eq : (box36647_3_gram184_left.bind (run row36647Orientation.signs 5 0x904140519154a4515041)) = box36647_3_gram185_run0 := by decide +kernel

private theorem box36647_3_gram185_run : box36647_3_gram184_left.bind (run row36647Orientation.signs 5 0x904140519154a4515041) = box36647_3_gram185_run0 :=
  box36647_3_gram185_run0_eq

private def box36647_3_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram185_run0 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram185_left : Option (Grid 11) := box36647_3_gram185_leftRows.map Grid.ofRows
private theorem box36647_3_gram185_left_eq : splitChild? row36647Orientation.signs box36647_3_gram185_run0 0 0 4 6 (-170209619367750) false = box36647_3_gram185_left := by decide +kernel

private def box36647_3_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram185_run0 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram185_right : Option (Grid 11) := box36647_3_gram185_rightRows.map Grid.ofRows
private theorem box36647_3_gram185_right_eq : splitChild? row36647Orientation.signs box36647_3_gram185_run0 0 0 4 6 (-170209619367750) true = box36647_3_gram185_right := by decide +kernel

private def box36647_3_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram185_left.bind (run row36647Orientation.signs 6 0x4276429692a674968694a964))).map Grid.toRows)
private def box36647_3_gram186_run0 : Option (Grid 11) := box36647_3_gram186_run0Rows.map Grid.ofRows
private theorem box36647_3_gram186_run0_eq : (box36647_3_gram185_left.bind (run row36647Orientation.signs 6 0x4276429692a674968694a964)) = box36647_3_gram186_run0 := by decide +kernel

private theorem box36647_3_gram186_run : box36647_3_gram185_left.bind (run row36647Orientation.signs 6 0x4276429692a674968694a964) = box36647_3_gram186_run0 :=
  box36647_3_gram186_run0_eq

private def box36647_3_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram186_run0 0 0 5 6 (183073406781041) false).map Grid.toRows)
private def box36647_3_gram186_left : Option (Grid 11) := box36647_3_gram186_leftRows.map Grid.ofRows
private theorem box36647_3_gram186_left_eq : splitChild? row36647Orientation.signs box36647_3_gram186_run0 0 0 5 6 (183073406781041) false = box36647_3_gram186_left := by decide +kernel

private def box36647_3_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram186_run0 0 0 5 6 (183073406781041) true).map Grid.toRows)
private def box36647_3_gram186_right : Option (Grid 11) := box36647_3_gram186_rightRows.map Grid.ofRows
private theorem box36647_3_gram186_right_eq : splitChild? row36647Orientation.signs box36647_3_gram186_run0 0 0 5 6 (183073406781041) true = box36647_3_gram186_right := by decide +kernel

private def box36647_3_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram186_left.bind (run row36647Orientation.signs 5 0x85a682a621a5a2654265))).map Grid.toRows)
private def box36647_3_gram187_run0 : Option (Grid 11) := box36647_3_gram187_run0Rows.map Grid.ofRows
private theorem box36647_3_gram187_run0_eq : (box36647_3_gram186_left.bind (run row36647Orientation.signs 5 0x85a682a621a5a2654265)) = box36647_3_gram187_run0 := by decide +kernel

private theorem box36647_3_gram187_run : box36647_3_gram186_left.bind (run row36647Orientation.signs 5 0x85a682a621a5a2654265) = box36647_3_gram187_run0 :=
  box36647_3_gram187_run0_eq

private def box36647_3_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram187_run0 0 0 4 5 (2980382994955) false).map Grid.toRows)
private def box36647_3_gram187_left : Option (Grid 11) := box36647_3_gram187_leftRows.map Grid.ofRows
private theorem box36647_3_gram187_left_eq : splitChild? row36647Orientation.signs box36647_3_gram187_run0 0 0 4 5 (2980382994955) false = box36647_3_gram187_left := by decide +kernel

private def box36647_3_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram187_run0 0 0 4 5 (2980382994955) true).map Grid.toRows)
private def box36647_3_gram187_right : Option (Grid 11) := box36647_3_gram187_rightRows.map Grid.ofRows
private theorem box36647_3_gram187_right_eq : splitChild? row36647Orientation.signs box36647_3_gram187_run0 0 0 4 5 (2980382994955) true = box36647_3_gram187_right := by decide +kernel

private def box36647_3_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram187_left.bind (run row36647Orientation.signs 8 0xa984a96498a2a482821082a9805485a692a681a6809586a4a96498549054405185a686a5a465426581946194956491546154506260525041))).map Grid.toRows)
private def box36647_3_gram188_run0 : Option (Grid 11) := box36647_3_gram188_run0Rows.map Grid.ofRows
private theorem box36647_3_gram188_run0_eq : (box36647_3_gram187_left.bind (run row36647Orientation.signs 8 0xa984a96498a2a482821082a9805485a692a681a6809586a4a96498549054405185a686a5a465426581946194956491546154506260525041)) = box36647_3_gram188_run0 := by decide +kernel

private def box36647_3_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram188_run0.bind (run row36647Orientation.signs 8 0xa984a96498a2a482821082a9805485a692a681a6809586a4a96498549054405185a686a5a4654265))).map Grid.toRows)
private def box36647_3_gram188_run8 : Option (Grid 11) := box36647_3_gram188_run8Rows.map Grid.ofRows
private theorem box36647_3_gram188_run8_eq : (box36647_3_gram188_run0.bind (run row36647Orientation.signs 8 0xa984a96498a2a482821082a9805485a692a681a6809586a4a96498549054405185a686a5a4654265)) = box36647_3_gram188_run8 := by decide +kernel

private def box36647_3_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram188_run8.bind (run row36647Orientation.signs 8 0xa984a96498a2a482821082a9805485a692a681a6809586a4))).map Grid.toRows)
private def box36647_3_gram188_run16 : Option (Grid 11) := box36647_3_gram188_run16Rows.map Grid.ofRows
private theorem box36647_3_gram188_run16_eq : (box36647_3_gram188_run8.bind (run row36647Orientation.signs 8 0xa984a96498a2a482821082a9805485a692a681a6809586a4)) = box36647_3_gram188_run16 := by decide +kernel

private def box36647_3_gram188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram188_run16.bind (run row36647Orientation.signs 4 0xa984a96498a2a482))).map Grid.toRows)
private def box36647_3_gram188_run24 : Option (Grid 11) := box36647_3_gram188_run24Rows.map Grid.ofRows
private theorem box36647_3_gram188_run24_eq : (box36647_3_gram188_run16.bind (run row36647Orientation.signs 4 0xa984a96498a2a482)) = box36647_3_gram188_run24 := by decide +kernel

private theorem box36647_3_gram188_run : box36647_3_gram187_left.bind (run row36647Orientation.signs 28 0xa984a96498a2a482821082a9805485a692a681a6809586a4a96498549054405185a686a5a465426581946194956491546154506260525041) = box36647_3_gram188_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa984a96498a2a482821082a9805485a692a681a6809586a4a96498549054405185a686a5a465426581946194956491546154506260525041 box36647_3_gram188_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa984a96498a2a482821082a9805485a692a681a6809586a4a96498549054405185a686a5a4654265 box36647_3_gram188_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa984a96498a2a482821082a9805485a692a681a6809586a4 box36647_3_gram188_run16_eq (box36647_3_gram188_run24_eq)))

def box36647_3_gram188 : Tree 11 := .close 28 0xa984a96498a2a482821082a9805485a692a681a6809586a4a96498549054405185a686a5a465426581946194956491546154506260525041
private theorem box36647_3_gram188_checked : box36647_3_gram188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram187_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram188_run (by decide +kernel)

private def box36647_3_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram187_right.bind (run row36647Orientation.signs 8 0x915450626052405186a595645062a452605242515041))).map Grid.toRows)
private def box36647_3_gram189_run0 : Option (Grid 11) := box36647_3_gram189_run0Rows.map Grid.ofRows
private theorem box36647_3_gram189_run0_eq : (box36647_3_gram187_right.bind (run row36647Orientation.signs 8 0x915450626052405186a595645062a452605242515041)) = box36647_3_gram189_run0 := by decide +kernel

private def box36647_3_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram189_run0.bind (run row36647Orientation.signs 3 0x915450626052))).map Grid.toRows)
private def box36647_3_gram189_run8 : Option (Grid 11) := box36647_3_gram189_run8Rows.map Grid.ofRows
private theorem box36647_3_gram189_run8_eq : (box36647_3_gram189_run0.bind (run row36647Orientation.signs 3 0x915450626052)) = box36647_3_gram189_run8 := by decide +kernel

private theorem box36647_3_gram189_run : box36647_3_gram187_right.bind (run row36647Orientation.signs 11 0x915450626052405186a595645062a452605242515041) = box36647_3_gram189_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x915450626052405186a595645062a452605242515041 box36647_3_gram189_run0_eq (box36647_3_gram189_run8_eq)

private def box36647_3_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram189_run8 0 0 4 6 (-183073406781042) false).map Grid.toRows)
private def box36647_3_gram189_left : Option (Grid 11) := box36647_3_gram189_leftRows.map Grid.ofRows
private theorem box36647_3_gram189_left_eq : splitChild? row36647Orientation.signs box36647_3_gram189_run8 0 0 4 6 (-183073406781042) false = box36647_3_gram189_left := by decide +kernel

private def box36647_3_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram189_run8 0 0 4 6 (-183073406781042) true).map Grid.toRows)
private def box36647_3_gram189_right : Option (Grid 11) := box36647_3_gram189_rightRows.map Grid.ofRows
private theorem box36647_3_gram189_right_eq : splitChild? row36647Orientation.signs box36647_3_gram189_run8 0 0 4 6 (-183073406781042) true = box36647_3_gram189_right := by decide +kernel

private def box36647_3_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram189_left.bind (run row36647Orientation.signs 8 0x1054504240818120821082a94296a964985492548054804185a681a6a465869461949564))).map Grid.toRows)
private def box36647_3_gram190_run0 : Option (Grid 11) := box36647_3_gram190_run0Rows.map Grid.ofRows
private theorem box36647_3_gram190_run0_eq : (box36647_3_gram189_left.bind (run row36647Orientation.signs 8 0x1054504240818120821082a94296a964985492548054804185a681a6a465869461949564)) = box36647_3_gram190_run0 := by decide +kernel

private def box36647_3_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram190_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a94296a96498549254))).map Grid.toRows)
private def box36647_3_gram190_run8 : Option (Grid 11) := box36647_3_gram190_run8Rows.map Grid.ofRows
private theorem box36647_3_gram190_run8_eq : (box36647_3_gram190_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a94296a96498549254)) = box36647_3_gram190_run8 := by decide +kernel

private def box36647_3_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram190_run8.bind (run row36647Orientation.signs 2 0x10545042))).map Grid.toRows)
private def box36647_3_gram190_run16 : Option (Grid 11) := box36647_3_gram190_run16Rows.map Grid.ofRows
private theorem box36647_3_gram190_run16_eq : (box36647_3_gram190_run8.bind (run row36647Orientation.signs 2 0x10545042)) = box36647_3_gram190_run16 := by decide +kernel

private theorem box36647_3_gram190_run : box36647_3_gram189_left.bind (run row36647Orientation.signs 18 0x1054504240818120821082a94296a964985492548054804185a681a6a465869461949564) = box36647_3_gram190_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x1054504240818120821082a94296a964985492548054804185a681a6a465869461949564 box36647_3_gram190_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x1054504240818120821082a94296a96498549254 box36647_3_gram190_run8_eq (box36647_3_gram190_run16_eq))

def box36647_3_gram190 : Tree 11 := .close 18 0x1054504240818120821082a94296a964985492548054804185a681a6a465869461949564
private theorem box36647_3_gram190_checked : box36647_3_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram189_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram190_run (by decide +kernel)

private def box36647_3_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram189_right.bind (run row36647Orientation.signs 8 0x1054504240818120821082a94296985492548054804185a981a9a9649854a4659564))).map Grid.toRows)
private def box36647_3_gram191_run0 : Option (Grid 11) := box36647_3_gram191_run0Rows.map Grid.ofRows
private theorem box36647_3_gram191_run0_eq : (box36647_3_gram189_right.bind (run row36647Orientation.signs 8 0x1054504240818120821082a94296985492548054804185a981a9a9649854a4659564)) = box36647_3_gram191_run0 := by decide +kernel

private def box36647_3_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram191_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a9429698549254))).map Grid.toRows)
private def box36647_3_gram191_run8 : Option (Grid 11) := box36647_3_gram191_run8Rows.map Grid.ofRows
private theorem box36647_3_gram191_run8_eq : (box36647_3_gram191_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a9429698549254)) = box36647_3_gram191_run8 := by decide +kernel

private def box36647_3_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram191_run8.bind (run row36647Orientation.signs 1 0x1054))).map Grid.toRows)
private def box36647_3_gram191_run16 : Option (Grid 11) := box36647_3_gram191_run16Rows.map Grid.ofRows
private theorem box36647_3_gram191_run16_eq : (box36647_3_gram191_run8.bind (run row36647Orientation.signs 1 0x1054)) = box36647_3_gram191_run16 := by decide +kernel

private theorem box36647_3_gram191_run : box36647_3_gram189_right.bind (run row36647Orientation.signs 17 0x1054504240818120821082a94296985492548054804185a981a9a9649854a4659564) = box36647_3_gram191_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x1054504240818120821082a94296985492548054804185a981a9a9649854a4659564 box36647_3_gram191_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x1054504240818120821082a9429698549254 box36647_3_gram191_run8_eq (box36647_3_gram191_run16_eq))

def box36647_3_gram191 : Tree 11 := .close 17 0x1054504240818120821082a94296985492548054804185a981a9a9649854a4659564
private theorem box36647_3_gram191_checked : box36647_3_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram189_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram191_run (by decide +kernel)

def box36647_3_gram189 : Tree 11 := .split 11 0x915450626052405186a595645062a452605242515041 4 6 (-183073406781042) box36647_3_gram190 box36647_3_gram191
private theorem box36647_3_gram189_checked : box36647_3_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram187_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram189_run box36647_3_gram189_left_eq box36647_3_gram189_right_eq box36647_3_gram190_checked box36647_3_gram191_checked

def box36647_3_gram187 : Tree 11 := .split 5 0x85a682a621a5a2654265 4 5 (2980382994955) box36647_3_gram188 box36647_3_gram189
private theorem box36647_3_gram187_checked : box36647_3_gram187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram186_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram187_run box36647_3_gram187_left_eq box36647_3_gram187_right_eq box36647_3_gram188_checked box36647_3_gram189_checked

private def box36647_3_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram186_right.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a550626052405185a67496957686a576a521a55062a752605285a682a6a265))).map Grid.toRows)
private def box36647_3_gram192_run0 : Option (Grid 11) := box36647_3_gram192_run0Rows.map Grid.ofRows
private theorem box36647_3_gram192_run0_eq : (box36647_3_gram186_right.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a550626052405185a67496957686a576a521a55062a752605285a682a6a265)) = box36647_3_gram192_run0 := by decide +kernel

private def box36647_3_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram192_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a550626052405185a67496957686a5))).map Grid.toRows)
private def box36647_3_gram192_run8 : Option (Grid 11) := box36647_3_gram192_run8Rows.map Grid.ofRows
private theorem box36647_3_gram192_run8_eq : (box36647_3_gram192_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a550626052405185a67496957686a5)) = box36647_3_gram192_run8 := by decide +kernel

private def box36647_3_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram192_run8.bind (run row36647Orientation.signs 5 0x85a686a585a686a585a6))).map Grid.toRows)
private def box36647_3_gram192_run16 : Option (Grid 11) := box36647_3_gram192_run16Rows.map Grid.ofRows
private theorem box36647_3_gram192_run16_eq : (box36647_3_gram192_run8.bind (run row36647Orientation.signs 5 0x85a686a585a686a585a6)) = box36647_3_gram192_run16 := by decide +kernel

private theorem box36647_3_gram192_run : box36647_3_gram186_right.bind (run row36647Orientation.signs 21 0x85a686a585a686a585a686a550626052405185a67496957686a576a521a55062a752605285a682a6a265) = box36647_3_gram192_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x85a686a585a686a585a686a550626052405185a67496957686a576a521a55062a752605285a682a6a265 box36647_3_gram192_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x85a686a585a686a585a686a550626052405185a67496957686a5 box36647_3_gram192_run8_eq (box36647_3_gram192_run16_eq))

private def box36647_3_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram192_run16 0 0 4 5 (2980382994955) false).map Grid.toRows)
private def box36647_3_gram192_left : Option (Grid 11) := box36647_3_gram192_leftRows.map Grid.ofRows
private theorem box36647_3_gram192_left_eq : splitChild? row36647Orientation.signs box36647_3_gram192_run16 0 0 4 5 (2980382994955) false = box36647_3_gram192_left := by decide +kernel

private def box36647_3_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram192_run16 0 0 4 5 (2980382994955) true).map Grid.toRows)
private def box36647_3_gram192_right : Option (Grid 11) := box36647_3_gram192_rightRows.map Grid.ofRows
private theorem box36647_3_gram192_right_eq : splitChild? row36647Orientation.signs box36647_3_gram192_run16 0 0 4 5 (2980382994955) true = box36647_3_gram192_right := by decide +kernel

private def box36647_3_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram192_left.bind (run row36647Orientation.signs 8 0xa982821082a992a892a6a96498548054405182108095a46581949564985491548154905450626052a45140515041))).map Grid.toRows)
private def box36647_3_gram193_run0 : Option (Grid 11) := box36647_3_gram193_run0Rows.map Grid.ofRows
private theorem box36647_3_gram193_run0_eq : (box36647_3_gram192_left.bind (run row36647Orientation.signs 8 0xa982821082a992a892a6a96498548054405182108095a46581949564985491548154905450626052a45140515041)) = box36647_3_gram193_run0 := by decide +kernel

private def box36647_3_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram193_run0.bind (run row36647Orientation.signs 8 0xa982821082a992a892a6a96498548054405182108095a465819495649854))).map Grid.toRows)
private def box36647_3_gram193_run8 : Option (Grid 11) := box36647_3_gram193_run8Rows.map Grid.ofRows
private theorem box36647_3_gram193_run8_eq : (box36647_3_gram193_run0.bind (run row36647Orientation.signs 8 0xa982821082a992a892a6a96498548054405182108095a465819495649854)) = box36647_3_gram193_run8 := by decide +kernel

private def box36647_3_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram193_run8.bind (run row36647Orientation.signs 7 0xa982821082a992a892a6a9649854))).map Grid.toRows)
private def box36647_3_gram193_run16 : Option (Grid 11) := box36647_3_gram193_run16Rows.map Grid.ofRows
private theorem box36647_3_gram193_run16_eq : (box36647_3_gram193_run8.bind (run row36647Orientation.signs 7 0xa982821082a992a892a6a9649854)) = box36647_3_gram193_run16 := by decide +kernel

private theorem box36647_3_gram193_run : box36647_3_gram192_left.bind (run row36647Orientation.signs 23 0xa982821082a992a892a6a96498548054405182108095a46581949564985491548154905450626052a45140515041) = box36647_3_gram193_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa982821082a992a892a6a96498548054405182108095a46581949564985491548154905450626052a45140515041 box36647_3_gram193_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa982821082a992a892a6a96498548054405182108095a465819495649854 box36647_3_gram193_run8_eq (box36647_3_gram193_run16_eq))

def box36647_3_gram193 : Tree 11 := .close 23 0xa982821082a992a892a6a96498548054405182108095a46581949564985491548154905450626052a45140515041
private theorem box36647_3_gram193_checked : box36647_3_gram193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram192_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram193_run (by decide +kernel)

private def box36647_3_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram192_right.bind (run row36647Orientation.signs 8 0x925480549562821085a6429686a581959254915480549562405185a6429686a5925495625062605285a6429686a592545062605285a642969254429686a58095a47595649854925490545062605242515041))).map Grid.toRows)
private def box36647_3_gram194_run0 : Option (Grid 11) := box36647_3_gram194_run0Rows.map Grid.ofRows
private theorem box36647_3_gram194_run0_eq : (box36647_3_gram192_right.bind (run row36647Orientation.signs 8 0x925480549562821085a6429686a581959254915480549562405185a6429686a5925495625062605285a6429686a592545062605285a642969254429686a58095a47595649854925490545062605242515041)) = box36647_3_gram194_run0 := by decide +kernel

private def box36647_3_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram194_run0.bind (run row36647Orientation.signs 8 0x925480549562821085a6429686a581959254915480549562405185a6429686a5925495625062605285a6429686a592545062605285a642969254429686a58095a475))).map Grid.toRows)
private def box36647_3_gram194_run8 : Option (Grid 11) := box36647_3_gram194_run8Rows.map Grid.ofRows
private theorem box36647_3_gram194_run8_eq : (box36647_3_gram194_run0.bind (run row36647Orientation.signs 8 0x925480549562821085a6429686a581959254915480549562405185a6429686a5925495625062605285a6429686a592545062605285a642969254429686a58095a475)) = box36647_3_gram194_run8 := by decide +kernel

private def box36647_3_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram194_run8.bind (run row36647Orientation.signs 8 0x925480549562821085a6429686a581959254915480549562405185a6429686a5925495625062605285a6429686a592545062))).map Grid.toRows)
private def box36647_3_gram194_run16 : Option (Grid 11) := box36647_3_gram194_run16Rows.map Grid.ofRows
private theorem box36647_3_gram194_run16_eq : (box36647_3_gram194_run8.bind (run row36647Orientation.signs 8 0x925480549562821085a6429686a581959254915480549562405185a6429686a5925495625062605285a6429686a592545062)) = box36647_3_gram194_run16 := by decide +kernel

private def box36647_3_gram194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram194_run16.bind (run row36647Orientation.signs 8 0x925480549562821085a6429686a581959254915480549562405185a6429686a59254))).map Grid.toRows)
private def box36647_3_gram194_run24 : Option (Grid 11) := box36647_3_gram194_run24Rows.map Grid.ofRows
private theorem box36647_3_gram194_run24_eq : (box36647_3_gram194_run16.bind (run row36647Orientation.signs 8 0x925480549562821085a6429686a581959254915480549562405185a6429686a59254)) = box36647_3_gram194_run24 := by decide +kernel

private def box36647_3_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram194_run24.bind (run row36647Orientation.signs 8 0x925480549562821085a6429686a581959254))).map Grid.toRows)
private def box36647_3_gram194_run32 : Option (Grid 11) := box36647_3_gram194_run32Rows.map Grid.ofRows
private theorem box36647_3_gram194_run32_eq : (box36647_3_gram194_run24.bind (run row36647Orientation.signs 8 0x925480549562821085a6429686a581959254)) = box36647_3_gram194_run32 := by decide +kernel

private def box36647_3_gram194_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram194_run32.bind (run row36647Orientation.signs 1 0x9254))).map Grid.toRows)
private def box36647_3_gram194_run40 : Option (Grid 11) := box36647_3_gram194_run40Rows.map Grid.ofRows
private theorem box36647_3_gram194_run40_eq : (box36647_3_gram194_run32.bind (run row36647Orientation.signs 1 0x9254)) = box36647_3_gram194_run40 := by decide +kernel

private theorem box36647_3_gram194_run : box36647_3_gram192_right.bind (run row36647Orientation.signs 41 0x925480549562821085a6429686a581959254915480549562405185a6429686a5925495625062605285a6429686a592545062605285a642969254429686a58095a47595649854925490545062605242515041) = box36647_3_gram194_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x925480549562821085a6429686a581959254915480549562405185a6429686a5925495625062605285a6429686a592545062605285a642969254429686a58095a47595649854925490545062605242515041 box36647_3_gram194_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x925480549562821085a6429686a581959254915480549562405185a6429686a5925495625062605285a6429686a592545062605285a642969254429686a58095a475 box36647_3_gram194_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x925480549562821085a6429686a581959254915480549562405185a6429686a5925495625062605285a6429686a592545062 box36647_3_gram194_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x925480549562821085a6429686a581959254915480549562405185a6429686a59254 box36647_3_gram194_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x925480549562821085a6429686a581959254 box36647_3_gram194_run32_eq (box36647_3_gram194_run40_eq)))))

private def box36647_3_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram194_run40 0 0 4 6 (-183073406781042) false).map Grid.toRows)
private def box36647_3_gram194_left : Option (Grid 11) := box36647_3_gram194_leftRows.map Grid.ofRows
private theorem box36647_3_gram194_left_eq : splitChild? row36647Orientation.signs box36647_3_gram194_run40 0 0 4 6 (-183073406781042) false = box36647_3_gram194_left := by decide +kernel

private def box36647_3_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram194_run40 0 0 4 6 (-183073406781042) true).map Grid.toRows)
private def box36647_3_gram194_right : Option (Grid 11) := box36647_3_gram194_rightRows.map Grid.ofRows
private theorem box36647_3_gram194_right_eq : splitChild? row36647Orientation.signs box36647_3_gram194_run40 0 0 4 6 (-183073406781042) true = box36647_3_gram194_right := by decide +kernel

private def box36647_3_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram194_left.bind (run row36647Orientation.signs 8 0x80738742704240818041812082a9749642968195a96495649854))).map Grid.toRows)
private def box36647_3_gram195_run0 : Option (Grid 11) := box36647_3_gram195_run0Rows.map Grid.ofRows
private theorem box36647_3_gram195_run0_eq : (box36647_3_gram194_left.bind (run row36647Orientation.signs 8 0x80738742704240818041812082a9749642968195a96495649854)) = box36647_3_gram195_run0 := by decide +kernel

private def box36647_3_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram195_run0.bind (run row36647Orientation.signs 5 0x80738742704240818041))).map Grid.toRows)
private def box36647_3_gram195_run8 : Option (Grid 11) := box36647_3_gram195_run8Rows.map Grid.ofRows
private theorem box36647_3_gram195_run8_eq : (box36647_3_gram195_run0.bind (run row36647Orientation.signs 5 0x80738742704240818041)) = box36647_3_gram195_run8 := by decide +kernel

private theorem box36647_3_gram195_run : box36647_3_gram194_left.bind (run row36647Orientation.signs 13 0x80738742704240818041812082a9749642968195a96495649854) = box36647_3_gram195_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x80738742704240818041812082a9749642968195a96495649854 box36647_3_gram195_run0_eq (box36647_3_gram195_run8_eq)

def box36647_3_gram195 : Tree 11 := .close 13 0x80738742704240818041812082a9749642968195a96495649854
private theorem box36647_3_gram195_checked : box36647_3_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram194_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram195_run (by decide +kernel)

private def box36647_3_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram194_right.bind (run row36647Orientation.signs 8 0x80738742704240818041812082a981a974964296a964985492549562))).map Grid.toRows)
private def box36647_3_gram196_run0 : Option (Grid 11) := box36647_3_gram196_run0Rows.map Grid.ofRows
private theorem box36647_3_gram196_run0_eq : (box36647_3_gram194_right.bind (run row36647Orientation.signs 8 0x80738742704240818041812082a981a974964296a964985492549562)) = box36647_3_gram196_run0 := by decide +kernel

private def box36647_3_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram196_run0.bind (run row36647Orientation.signs 6 0x807387427042408180418120))).map Grid.toRows)
private def box36647_3_gram196_run8 : Option (Grid 11) := box36647_3_gram196_run8Rows.map Grid.ofRows
private theorem box36647_3_gram196_run8_eq : (box36647_3_gram196_run0.bind (run row36647Orientation.signs 6 0x807387427042408180418120)) = box36647_3_gram196_run8 := by decide +kernel

private theorem box36647_3_gram196_run : box36647_3_gram194_right.bind (run row36647Orientation.signs 14 0x80738742704240818041812082a981a974964296a964985492549562) = box36647_3_gram196_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x80738742704240818041812082a981a974964296a964985492549562 box36647_3_gram196_run0_eq (box36647_3_gram196_run8_eq)

def box36647_3_gram196 : Tree 11 := .close 14 0x80738742704240818041812082a981a974964296a964985492549562
private theorem box36647_3_gram196_checked : box36647_3_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram194_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram196_run (by decide +kernel)

def box36647_3_gram194 : Tree 11 := .split 41 0x925480549562821085a6429686a581959254915480549562405185a6429686a5925495625062605285a6429686a592545062605285a642969254429686a58095a47595649854925490545062605242515041 4 6 (-183073406781042) box36647_3_gram195 box36647_3_gram196
private theorem box36647_3_gram194_checked : box36647_3_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram192_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram194_run box36647_3_gram194_left_eq box36647_3_gram194_right_eq box36647_3_gram195_checked box36647_3_gram196_checked

def box36647_3_gram192 : Tree 11 := .split 21 0x85a686a585a686a585a686a550626052405185a67496957686a576a521a55062a752605285a682a6a265 4 5 (2980382994955) box36647_3_gram193 box36647_3_gram194
private theorem box36647_3_gram192_checked : box36647_3_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram186_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram192_run box36647_3_gram192_left_eq box36647_3_gram192_right_eq box36647_3_gram193_checked box36647_3_gram194_checked

def box36647_3_gram186 : Tree 11 := .split 6 0x4276429692a674968694a964 5 6 (183073406781041) box36647_3_gram187 box36647_3_gram192
private theorem box36647_3_gram186_checked : box36647_3_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram185_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram186_run box36647_3_gram186_left_eq box36647_3_gram186_right_eq box36647_3_gram187_checked box36647_3_gram192_checked

private def box36647_3_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram185_right.bind (run row36647Orientation.signs 2 0x42a6a465))).map Grid.toRows)
private def box36647_3_gram197_run0 : Option (Grid 11) := box36647_3_gram197_run0Rows.map Grid.ofRows
private theorem box36647_3_gram197_run0_eq : (box36647_3_gram185_right.bind (run row36647Orientation.signs 2 0x42a6a465)) = box36647_3_gram197_run0 := by decide +kernel

private theorem box36647_3_gram197_run : box36647_3_gram185_right.bind (run row36647Orientation.signs 2 0x42a6a465) = box36647_3_gram197_run0 :=
  box36647_3_gram197_run0_eq

private def box36647_3_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram197_run0 0 0 4 6 (-157345831954458) false).map Grid.toRows)
private def box36647_3_gram197_left : Option (Grid 11) := box36647_3_gram197_leftRows.map Grid.ofRows
private theorem box36647_3_gram197_left_eq : splitChild? row36647Orientation.signs box36647_3_gram197_run0 0 0 4 6 (-157345831954458) false = box36647_3_gram197_left := by decide +kernel

private def box36647_3_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram197_run0 0 0 4 6 (-157345831954458) true).map Grid.toRows)
private def box36647_3_gram197_right : Option (Grid 11) := box36647_3_gram197_rightRows.map Grid.ofRows
private theorem box36647_3_gram197_right_eq : splitChild? row36647Orientation.signs box36647_3_gram197_run0 0 0 4 6 (-157345831954458) true = box36647_3_gram197_right := by decide +kernel

private def box36647_3_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram197_left.bind (run row36647Orientation.signs 6 0x85a682a68694a96498649564))).map Grid.toRows)
private def box36647_3_gram198_run0 : Option (Grid 11) := box36647_3_gram198_run0Rows.map Grid.ofRows
private theorem box36647_3_gram198_run0_eq : (box36647_3_gram197_left.bind (run row36647Orientation.signs 6 0x85a682a68694a96498649564)) = box36647_3_gram198_run0 := by decide +kernel

private theorem box36647_3_gram198_run : box36647_3_gram197_left.bind (run row36647Orientation.signs 6 0x85a682a68694a96498649564) = box36647_3_gram198_run0 :=
  box36647_3_gram198_run0_eq

private def box36647_3_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram198_run0 0 0 5 6 (183073406781041) false).map Grid.toRows)
private def box36647_3_gram198_left : Option (Grid 11) := box36647_3_gram198_leftRows.map Grid.ofRows
private theorem box36647_3_gram198_left_eq : splitChild? row36647Orientation.signs box36647_3_gram198_run0 0 0 5 6 (183073406781041) false = box36647_3_gram198_left := by decide +kernel

private def box36647_3_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram198_run0 0 0 5 6 (183073406781041) true).map Grid.toRows)
private def box36647_3_gram198_right : Option (Grid 11) := box36647_3_gram198_rightRows.map Grid.ofRows
private theorem box36647_3_gram198_right_eq : splitChild? row36647Orientation.signs box36647_3_gram198_run0 0 0 5 6 (183073406781041) true = box36647_3_gram198_right := by decide +kernel

private def box36647_3_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram198_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654637285a676a586a4a964a752615243a821a5a465a2654265))).map Grid.toRows)
private def box36647_3_gram199_run0 : Option (Grid 11) := box36647_3_gram199_run0Rows.map Grid.ofRows
private theorem box36647_3_gram199_run0_eq : (box36647_3_gram198_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654637285a676a586a4a964a752615243a821a5a465a2654265)) = box36647_3_gram199_run0 := by decide +kernel

private def box36647_3_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram199_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654637285a676a586a4))).map Grid.toRows)
private def box36647_3_gram199_run8 : Option (Grid 11) := box36647_3_gram199_run8Rows.map Grid.ofRows
private theorem box36647_3_gram199_run8_eq : (box36647_3_gram199_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654637285a676a586a4)) = box36647_3_gram199_run8 := by decide +kernel

private def box36647_3_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram199_run8.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_3_gram199_run16 : Option (Grid 11) := box36647_3_gram199_run16Rows.map Grid.ofRows
private theorem box36647_3_gram199_run16_eq : (box36647_3_gram199_run8.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_3_gram199_run16 := by decide +kernel

private theorem box36647_3_gram199_run : box36647_3_gram198_left.bind (run row36647Orientation.signs 22 0x85a6865485a6865485a6865485a6865485a68654637285a676a586a4a964a752615243a821a5a465a2654265) = box36647_3_gram199_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x85a6865485a6865485a6865485a6865485a68654637285a676a586a4a964a752615243a821a5a465a2654265 box36647_3_gram199_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a6865485a6865485a68654637285a676a586a4 box36647_3_gram199_run8_eq (box36647_3_gram199_run16_eq))

private def box36647_3_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram199_run16 0 0 4 5 (2980382994955) false).map Grid.toRows)
private def box36647_3_gram199_left : Option (Grid 11) := box36647_3_gram199_leftRows.map Grid.ofRows
private theorem box36647_3_gram199_left_eq : splitChild? row36647Orientation.signs box36647_3_gram199_run16 0 0 4 5 (2980382994955) false = box36647_3_gram199_left := by decide +kernel

private def box36647_3_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram199_run16 0 0 4 5 (2980382994955) true).map Grid.toRows)
private def box36647_3_gram199_right : Option (Grid 11) := box36647_3_gram199_rightRows.map Grid.ofRows
private theorem box36647_3_gram199_right_eq : splitChild? row36647Orientation.signs box36647_3_gram199_run16 0 0 4 5 (2980382994955) true = box36647_3_gram199_right := by decide +kernel

private def box36647_3_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram199_left.bind (run row36647Orientation.signs 8 0xa4828210421082a98065819498548654915481545062605240525041))).map Grid.toRows)
private def box36647_3_gram200_run0 : Option (Grid 11) := box36647_3_gram200_run0Rows.map Grid.ofRows
private theorem box36647_3_gram200_run0_eq : (box36647_3_gram199_left.bind (run row36647Orientation.signs 8 0xa4828210421082a98065819498548654915481545062605240525041)) = box36647_3_gram200_run0 := by decide +kernel

private def box36647_3_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram200_run0.bind (run row36647Orientation.signs 6 0xa4828210421082a980658194))).map Grid.toRows)
private def box36647_3_gram200_run8 : Option (Grid 11) := box36647_3_gram200_run8Rows.map Grid.ofRows
private theorem box36647_3_gram200_run8_eq : (box36647_3_gram200_run0.bind (run row36647Orientation.signs 6 0xa4828210421082a980658194)) = box36647_3_gram200_run8 := by decide +kernel

private theorem box36647_3_gram200_run : box36647_3_gram199_left.bind (run row36647Orientation.signs 14 0xa4828210421082a98065819498548654915481545062605240525041) = box36647_3_gram200_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa4828210421082a98065819498548654915481545062605240525041 box36647_3_gram200_run0_eq (box36647_3_gram200_run8_eq)

def box36647_3_gram200 : Tree 11 := .close 14 0xa4828210421082a98065819498548654915481545062605240525041
private theorem box36647_3_gram200_checked : box36647_3_gram200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram199_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram200_run (by decide +kernel)

private def box36647_3_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram199_right.bind (run row36647Orientation.signs 8 0x81408120821082a981a940a8a06550848054a08360525042a36140513160312085a9426521658065619463849564985486549154a0526052504242515041))).map Grid.toRows)
private def box36647_3_gram201_run0 : Option (Grid 11) := box36647_3_gram201_run0Rows.map Grid.ofRows
private theorem box36647_3_gram201_run0_eq : (box36647_3_gram199_right.bind (run row36647Orientation.signs 8 0x81408120821082a981a940a8a06550848054a08360525042a36140513160312085a9426521658065619463849564985486549154a0526052504242515041)) = box36647_3_gram201_run0 := by decide +kernel

private def box36647_3_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram201_run0.bind (run row36647Orientation.signs 8 0x81408120821082a981a940a8a06550848054a08360525042a36140513160312085a9426521658065619463849564))).map Grid.toRows)
private def box36647_3_gram201_run8 : Option (Grid 11) := box36647_3_gram201_run8Rows.map Grid.ofRows
private theorem box36647_3_gram201_run8_eq : (box36647_3_gram201_run0.bind (run row36647Orientation.signs 8 0x81408120821082a981a940a8a06550848054a08360525042a36140513160312085a9426521658065619463849564)) = box36647_3_gram201_run8 := by decide +kernel

private def box36647_3_gram201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram201_run8.bind (run row36647Orientation.signs 8 0x81408120821082a981a940a8a06550848054a08360525042a36140513160))).map Grid.toRows)
private def box36647_3_gram201_run16 : Option (Grid 11) := box36647_3_gram201_run16Rows.map Grid.ofRows
private theorem box36647_3_gram201_run16_eq : (box36647_3_gram201_run8.bind (run row36647Orientation.signs 8 0x81408120821082a981a940a8a06550848054a08360525042a36140513160)) = box36647_3_gram201_run16 := by decide +kernel

private def box36647_3_gram201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram201_run16.bind (run row36647Orientation.signs 7 0x81408120821082a981a940a8a065))).map Grid.toRows)
private def box36647_3_gram201_run24 : Option (Grid 11) := box36647_3_gram201_run24Rows.map Grid.ofRows
private theorem box36647_3_gram201_run24_eq : (box36647_3_gram201_run16.bind (run row36647Orientation.signs 7 0x81408120821082a981a940a8a065)) = box36647_3_gram201_run24 := by decide +kernel

private theorem box36647_3_gram201_run : box36647_3_gram199_right.bind (run row36647Orientation.signs 31 0x81408120821082a981a940a8a06550848054a08360525042a36140513160312085a9426521658065619463849564985486549154a0526052504242515041) = box36647_3_gram201_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x81408120821082a981a940a8a06550848054a08360525042a36140513160312085a9426521658065619463849564985486549154a0526052504242515041 box36647_3_gram201_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x81408120821082a981a940a8a06550848054a08360525042a36140513160312085a9426521658065619463849564 box36647_3_gram201_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x81408120821082a981a940a8a06550848054a08360525042a36140513160 box36647_3_gram201_run16_eq (box36647_3_gram201_run24_eq)))

def box36647_3_gram201 : Tree 11 := .close 31 0x81408120821082a981a940a8a06550848054a08360525042a36140513160312085a9426521658065619463849564985486549154a0526052504242515041
private theorem box36647_3_gram201_checked : box36647_3_gram201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram199_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram201_run (by decide +kernel)

def box36647_3_gram199 : Tree 11 := .split 22 0x85a6865485a6865485a6865485a6865485a68654637285a676a586a4a964a752615243a821a5a465a2654265 4 5 (2980382994955) box36647_3_gram200 box36647_3_gram201
private theorem box36647_3_gram199_checked : box36647_3_gram199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram198_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram199_run box36647_3_gram199_left_eq box36647_3_gram199_right_eq box36647_3_gram200_checked box36647_3_gram201_checked

private def box36647_3_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram198_right.bind (run row36647Orientation.signs 8 0x704185a921a580958694a9649854905471a2637250626052405185a943a87495a765a465a265956450626052))).map Grid.toRows)
private def box36647_3_gram202_run0 : Option (Grid 11) := box36647_3_gram202_run0Rows.map Grid.ofRows
private theorem box36647_3_gram202_run0_eq : (box36647_3_gram198_right.bind (run row36647Orientation.signs 8 0x704185a921a580958694a9649854905471a2637250626052405185a943a87495a765a465a265956450626052)) = box36647_3_gram202_run0 := by decide +kernel

private def box36647_3_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram202_run0.bind (run row36647Orientation.signs 8 0x704185a921a580958694a9649854905471a2637250626052405185a9))).map Grid.toRows)
private def box36647_3_gram202_run8 : Option (Grid 11) := box36647_3_gram202_run8Rows.map Grid.ofRows
private theorem box36647_3_gram202_run8_eq : (box36647_3_gram202_run0.bind (run row36647Orientation.signs 8 0x704185a921a580958694a9649854905471a2637250626052405185a9)) = box36647_3_gram202_run8 := by decide +kernel

private def box36647_3_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram202_run8.bind (run row36647Orientation.signs 6 0x704185a921a580958694a964))).map Grid.toRows)
private def box36647_3_gram202_run16 : Option (Grid 11) := box36647_3_gram202_run16Rows.map Grid.ofRows
private theorem box36647_3_gram202_run16_eq : (box36647_3_gram202_run8.bind (run row36647Orientation.signs 6 0x704185a921a580958694a964)) = box36647_3_gram202_run16 := by decide +kernel

private theorem box36647_3_gram202_run : box36647_3_gram198_right.bind (run row36647Orientation.signs 22 0x704185a921a580958694a9649854905471a2637250626052405185a943a87495a765a465a265956450626052) = box36647_3_gram202_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x704185a921a580958694a9649854905471a2637250626052405185a943a87495a765a465a265956450626052 box36647_3_gram202_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x704185a921a580958694a9649854905471a2637250626052405185a9 box36647_3_gram202_run8_eq (box36647_3_gram202_run16_eq))

private def box36647_3_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram202_run16 0 0 4 5 (2980382994955) false).map Grid.toRows)
private def box36647_3_gram202_left : Option (Grid 11) := box36647_3_gram202_leftRows.map Grid.ofRows
private theorem box36647_3_gram202_left_eq : splitChild? row36647Orientation.signs box36647_3_gram202_run16 0 0 4 5 (2980382994955) false = box36647_3_gram202_left := by decide +kernel

private def box36647_3_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram202_run16 0 0 4 5 (2980382994955) true).map Grid.toRows)
private def box36647_3_gram202_right : Option (Grid 11) := box36647_3_gram202_rightRows.map Grid.ofRows
private theorem box36647_3_gram202_right_eq : splitChild? row36647Orientation.signs box36647_3_gram202_run16 0 0 4 5 (2980382994955) true = box36647_3_gram202_right := by decide +kernel

private def box36647_3_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram202_left.bind (run row36647Orientation.signs 8 0x803232a13280327031603140821082a940a880954095908561946384a0849564985486549154815490548054a0625062605240515041))).map Grid.toRows)
private def box36647_3_gram203_run0 : Option (Grid 11) := box36647_3_gram203_run0Rows.map Grid.ofRows
private theorem box36647_3_gram203_run0_eq : (box36647_3_gram202_left.bind (run row36647Orientation.signs 8 0x803232a13280327031603140821082a940a880954095908561946384a0849564985486549154815490548054a0625062605240515041)) = box36647_3_gram203_run0 := by decide +kernel

private def box36647_3_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram203_run0.bind (run row36647Orientation.signs 8 0x803232a13280327031603140821082a940a880954095908561946384a0849564985486549154))).map Grid.toRows)
private def box36647_3_gram203_run8 : Option (Grid 11) := box36647_3_gram203_run8Rows.map Grid.ofRows
private theorem box36647_3_gram203_run8_eq : (box36647_3_gram203_run0.bind (run row36647Orientation.signs 8 0x803232a13280327031603140821082a940a880954095908561946384a0849564985486549154)) = box36647_3_gram203_run8 := by decide +kernel

private def box36647_3_gram203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram203_run8.bind (run row36647Orientation.signs 8 0x803232a13280327031603140821082a940a880954095))).map Grid.toRows)
private def box36647_3_gram203_run16 : Option (Grid 11) := box36647_3_gram203_run16Rows.map Grid.ofRows
private theorem box36647_3_gram203_run16_eq : (box36647_3_gram203_run8.bind (run row36647Orientation.signs 8 0x803232a13280327031603140821082a940a880954095)) = box36647_3_gram203_run16 := by decide +kernel

private def box36647_3_gram203_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram203_run16.bind (run row36647Orientation.signs 3 0x803232a13280))).map Grid.toRows)
private def box36647_3_gram203_run24 : Option (Grid 11) := box36647_3_gram203_run24Rows.map Grid.ofRows
private theorem box36647_3_gram203_run24_eq : (box36647_3_gram203_run16.bind (run row36647Orientation.signs 3 0x803232a13280)) = box36647_3_gram203_run24 := by decide +kernel

private theorem box36647_3_gram203_run : box36647_3_gram202_left.bind (run row36647Orientation.signs 27 0x803232a13280327031603140821082a940a880954095908561946384a0849564985486549154815490548054a0625062605240515041) = box36647_3_gram203_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x803232a13280327031603140821082a940a880954095908561946384a0849564985486549154815490548054a0625062605240515041 box36647_3_gram203_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x803232a13280327031603140821082a940a880954095908561946384a0849564985486549154 box36647_3_gram203_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x803232a13280327031603140821082a940a880954095 box36647_3_gram203_run16_eq (box36647_3_gram203_run24_eq)))

def box36647_3_gram203 : Tree 11 := .close 27 0x803232a13280327031603140821082a940a880954095908561946384a0849564985486549154815490548054a0625062605240515041
private theorem box36647_3_gram203_checked : box36647_3_gram203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram202_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram203_run (by decide +kernel)

private def box36647_3_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram202_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a981a94265915480545062605242515041))).map Grid.toRows)
private def box36647_3_gram204_run0 : Option (Grid 11) := box36647_3_gram204_run0Rows.map Grid.ofRows
private theorem box36647_3_gram204_run0_eq : (box36647_3_gram202_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a981a94265915480545062605242515041)) = box36647_3_gram204_run0 := by decide +kernel

private def box36647_3_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram204_run0.bind (run row36647Orientation.signs 6 0x1052504240818120821082a9))).map Grid.toRows)
private def box36647_3_gram204_run8 : Option (Grid 11) := box36647_3_gram204_run8Rows.map Grid.ofRows
private theorem box36647_3_gram204_run8_eq : (box36647_3_gram204_run0.bind (run row36647Orientation.signs 6 0x1052504240818120821082a9)) = box36647_3_gram204_run8 := by decide +kernel

private theorem box36647_3_gram204_run : box36647_3_gram202_right.bind (run row36647Orientation.signs 14 0x1052504240818120821082a981a94265915480545062605242515041) = box36647_3_gram204_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x1052504240818120821082a981a94265915480545062605242515041 box36647_3_gram204_run0_eq (box36647_3_gram204_run8_eq)

def box36647_3_gram204 : Tree 11 := .close 14 0x1052504240818120821082a981a94265915480545062605242515041
private theorem box36647_3_gram204_checked : box36647_3_gram204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram202_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram204_run (by decide +kernel)

def box36647_3_gram202 : Tree 11 := .split 22 0x704185a921a580958694a9649854905471a2637250626052405185a943a87495a765a465a265956450626052 4 5 (2980382994955) box36647_3_gram203 box36647_3_gram204
private theorem box36647_3_gram202_checked : box36647_3_gram202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram198_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram202_run box36647_3_gram202_left_eq box36647_3_gram202_right_eq box36647_3_gram203_checked box36647_3_gram204_checked

def box36647_3_gram198 : Tree 11 := .split 6 0x85a682a68694a96498649564 5 6 (183073406781041) box36647_3_gram199 box36647_3_gram202
private theorem box36647_3_gram198_checked : box36647_3_gram198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram197_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram198_run box36647_3_gram198_left_eq box36647_3_gram198_right_eq box36647_3_gram199_checked box36647_3_gram202_checked

private def box36647_3_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram197_right.bind (run row36647Orientation.signs 5 0x85a682a686a4a4659864))).map Grid.toRows)
private def box36647_3_gram205_run0 : Option (Grid 11) := box36647_3_gram205_run0Rows.map Grid.ofRows
private theorem box36647_3_gram205_run0_eq : (box36647_3_gram197_right.bind (run row36647Orientation.signs 5 0x85a682a686a4a4659864)) = box36647_3_gram205_run0 := by decide +kernel

private theorem box36647_3_gram205_run : box36647_3_gram197_right.bind (run row36647Orientation.signs 5 0x85a682a686a4a4659864) = box36647_3_gram205_run0 :=
  box36647_3_gram205_run0_eq

private def box36647_3_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram205_run0 0 0 5 6 (183073406781041) false).map Grid.toRows)
private def box36647_3_gram205_left : Option (Grid 11) := box36647_3_gram205_leftRows.map Grid.ofRows
private theorem box36647_3_gram205_left_eq : splitChild? row36647Orientation.signs box36647_3_gram205_run0 0 0 5 6 (183073406781041) false = box36647_3_gram205_left := by decide +kernel

private def box36647_3_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram205_run0 0 0 5 6 (183073406781041) true).map Grid.toRows)
private def box36647_3_gram205_right : Option (Grid 11) := box36647_3_gram205_rightRows.map Grid.ofRows
private theorem box36647_3_gram205_right_eq : splitChild? row36647Orientation.signs box36647_3_gram205_run0 0 0 5 6 (183073406781041) true = box36647_3_gram205_right := by decide +kernel

private def box36647_3_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram205_left.bind (run row36647Orientation.signs 7 0x85a9a9649854a465a26542659564))).map Grid.toRows)
private def box36647_3_gram206_run0 : Option (Grid 11) := box36647_3_gram206_run0Rows.map Grid.ofRows
private theorem box36647_3_gram206_run0_eq : (box36647_3_gram205_left.bind (run row36647Orientation.signs 7 0x85a9a9649854a465a26542659564)) = box36647_3_gram206_run0 := by decide +kernel

private theorem box36647_3_gram206_run : box36647_3_gram205_left.bind (run row36647Orientation.signs 7 0x85a9a9649854a465a26542659564) = box36647_3_gram206_run0 :=
  box36647_3_gram206_run0_eq

private def box36647_3_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram206_run0 0 0 4 5 (2980382994955) false).map Grid.toRows)
private def box36647_3_gram206_left : Option (Grid 11) := box36647_3_gram206_leftRows.map Grid.ofRows
private theorem box36647_3_gram206_left_eq : splitChild? row36647Orientation.signs box36647_3_gram206_run0 0 0 4 5 (2980382994955) false = box36647_3_gram206_left := by decide +kernel

private def box36647_3_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram206_run0 0 0 4 5 (2980382994955) true).map Grid.toRows)
private def box36647_3_gram206_right : Option (Grid 11) := box36647_3_gram206_rightRows.map Grid.ofRows
private theorem box36647_3_gram206_right_eq : splitChild? row36647Orientation.signs box36647_3_gram206_run0 0 0 4 5 (2980382994955) true = box36647_3_gram206_right := by decide +kernel

private def box36647_3_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram206_left.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a980968654925481542154905450626052405242515041))).map Grid.toRows)
private def box36647_3_gram207_run0 : Option (Grid 11) := box36647_3_gram207_run0Rows.map Grid.ofRows
private theorem box36647_3_gram207_run0_eq : (box36647_3_gram206_left.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a980968654925481542154905450626052405242515041)) = box36647_3_gram207_run0 := by decide +kernel

private def box36647_3_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram207_run0.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a9809686549254))).map Grid.toRows)
private def box36647_3_gram207_run8 : Option (Grid 11) := box36647_3_gram207_run8Rows.map Grid.ofRows
private theorem box36647_3_gram207_run8_eq : (box36647_3_gram207_run0.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a9809686549254)) = box36647_3_gram207_run8 := by decide +kernel

private theorem box36647_3_gram207_run : box36647_3_gram206_left.bind (run row36647Orientation.signs 16 0x84a2a4828210421082a980968654925481542154905450626052405242515041) = box36647_3_gram207_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x84a2a4828210421082a980968654925481542154905450626052405242515041 box36647_3_gram207_run0_eq (box36647_3_gram207_run8_eq)

def box36647_3_gram207 : Tree 11 := .close 16 0x84a2a4828210421082a980968654925481542154905450626052405242515041
private theorem box36647_3_gram207_checked : box36647_3_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram206_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram207_run (by decide +kernel)

private def box36647_3_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram206_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_3_gram208_run0 : Option (Grid 11) := box36647_3_gram208_run0Rows.map Grid.ofRows
private theorem box36647_3_gram208_run0_eq : (box36647_3_gram206_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_3_gram208_run0 := by decide +kernel

private theorem box36647_3_gram208_run : box36647_3_gram206_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_3_gram208_run0 :=
  box36647_3_gram208_run0_eq

def box36647_3_gram208 : Tree 11 := .close 2 0x65424251
private theorem box36647_3_gram208_checked : box36647_3_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram206_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram208_run (by decide +kernel)

def box36647_3_gram206 : Tree 11 := .split 7 0x85a9a9649854a465a26542659564 4 5 (2980382994955) box36647_3_gram207 box36647_3_gram208
private theorem box36647_3_gram206_checked : box36647_3_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram205_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram206_run box36647_3_gram206_left_eq box36647_3_gram206_right_eq box36647_3_gram207_checked box36647_3_gram208_checked

private def box36647_3_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram205_right.bind (run row36647Orientation.signs 8 0x8095985490545062605285a9a9649854a465a26542659564))).map Grid.toRows)
private def box36647_3_gram209_run0 : Option (Grid 11) := box36647_3_gram209_run0Rows.map Grid.ofRows
private theorem box36647_3_gram209_run0_eq : (box36647_3_gram205_right.bind (run row36647Orientation.signs 8 0x8095985490545062605285a9a9649854a465a26542659564)) = box36647_3_gram209_run0 := by decide +kernel

private def box36647_3_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram209_run0.bind (run row36647Orientation.signs 4 0x8095985490545062))).map Grid.toRows)
private def box36647_3_gram209_run8 : Option (Grid 11) := box36647_3_gram209_run8Rows.map Grid.ofRows
private theorem box36647_3_gram209_run8_eq : (box36647_3_gram209_run0.bind (run row36647Orientation.signs 4 0x8095985490545062)) = box36647_3_gram209_run8 := by decide +kernel

private theorem box36647_3_gram209_run : box36647_3_gram205_right.bind (run row36647Orientation.signs 12 0x8095985490545062605285a9a9649854a465a26542659564) = box36647_3_gram209_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x8095985490545062605285a9a9649854a465a26542659564 box36647_3_gram209_run0_eq (box36647_3_gram209_run8_eq)

private def box36647_3_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram209_run8 0 0 4 5 (2980382994955) false).map Grid.toRows)
private def box36647_3_gram209_left : Option (Grid 11) := box36647_3_gram209_leftRows.map Grid.ofRows
private theorem box36647_3_gram209_left_eq : splitChild? row36647Orientation.signs box36647_3_gram209_run8 0 0 4 5 (2980382994955) false = box36647_3_gram209_left := by decide +kernel

private def box36647_3_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram209_run8 0 0 4 5 (2980382994955) true).map Grid.toRows)
private def box36647_3_gram209_right : Option (Grid 11) := box36647_3_gram209_rightRows.map Grid.ofRows
private theorem box36647_3_gram209_right_eq : splitChild? row36647Orientation.signs box36647_3_gram209_run8 0 0 4 5 (2980382994955) true = box36647_3_gram209_right := by decide +kernel

private def box36647_3_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram209_left.bind (run row36647Orientation.signs 8 0xa210a0988095a08495649854215490548054a06250626052405242515041))).map Grid.toRows)
private def box36647_3_gram210_run0 : Option (Grid 11) := box36647_3_gram210_run0Rows.map Grid.ofRows
private theorem box36647_3_gram210_run0_eq : (box36647_3_gram209_left.bind (run row36647Orientation.signs 8 0xa210a0988095a08495649854215490548054a06250626052405242515041)) = box36647_3_gram210_run0 := by decide +kernel

private def box36647_3_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram210_run0.bind (run row36647Orientation.signs 7 0xa210a0988095a084956498542154))).map Grid.toRows)
private def box36647_3_gram210_run8 : Option (Grid 11) := box36647_3_gram210_run8Rows.map Grid.ofRows
private theorem box36647_3_gram210_run8_eq : (box36647_3_gram210_run0.bind (run row36647Orientation.signs 7 0xa210a0988095a084956498542154)) = box36647_3_gram210_run8 := by decide +kernel

private theorem box36647_3_gram210_run : box36647_3_gram209_left.bind (run row36647Orientation.signs 15 0xa210a0988095a08495649854215490548054a06250626052405242515041) = box36647_3_gram210_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa210a0988095a08495649854215490548054a06250626052405242515041 box36647_3_gram210_run0_eq (box36647_3_gram210_run8_eq)

def box36647_3_gram210 : Tree 11 := .close 15 0xa210a0988095a08495649854215490548054a06250626052405242515041
private theorem box36647_3_gram210_checked : box36647_3_gram210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram209_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram210_run (by decide +kernel)

private def box36647_3_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram209_right.bind (run row36647Orientation.signs 2 0x52644251))).map Grid.toRows)
private def box36647_3_gram211_run0 : Option (Grid 11) := box36647_3_gram211_run0Rows.map Grid.ofRows
private theorem box36647_3_gram211_run0_eq : (box36647_3_gram209_right.bind (run row36647Orientation.signs 2 0x52644251)) = box36647_3_gram211_run0 := by decide +kernel

private theorem box36647_3_gram211_run : box36647_3_gram209_right.bind (run row36647Orientation.signs 2 0x52644251) = box36647_3_gram211_run0 :=
  box36647_3_gram211_run0_eq

def box36647_3_gram211 : Tree 11 := .close 2 0x52644251
private theorem box36647_3_gram211_checked : box36647_3_gram211.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram209_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram211_run (by decide +kernel)

def box36647_3_gram209 : Tree 11 := .split 12 0x8095985490545062605285a9a9649854a465a26542659564 4 5 (2980382994955) box36647_3_gram210 box36647_3_gram211
private theorem box36647_3_gram209_checked : box36647_3_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram205_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram209_run box36647_3_gram209_left_eq box36647_3_gram209_right_eq box36647_3_gram210_checked box36647_3_gram211_checked

def box36647_3_gram205 : Tree 11 := .split 5 0x85a682a686a4a4659864 5 6 (183073406781041) box36647_3_gram206 box36647_3_gram209
private theorem box36647_3_gram205_checked : box36647_3_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram197_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram205_run box36647_3_gram205_left_eq box36647_3_gram205_right_eq box36647_3_gram206_checked box36647_3_gram209_checked

def box36647_3_gram197 : Tree 11 := .split 2 0x42a6a465 4 6 (-157345831954458) box36647_3_gram198 box36647_3_gram205
private theorem box36647_3_gram197_checked : box36647_3_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram185_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram197_run box36647_3_gram197_left_eq box36647_3_gram197_right_eq box36647_3_gram198_checked box36647_3_gram205_checked

def box36647_3_gram185 : Tree 11 := .split 5 0x904140519154a4515041 4 6 (-170209619367750) box36647_3_gram186 box36647_3_gram197
private theorem box36647_3_gram185_checked : box36647_3_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram184_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram185_run box36647_3_gram185_left_eq box36647_3_gram185_right_eq box36647_3_gram186_checked box36647_3_gram197_checked

private def box36647_3_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram184_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_3_gram212_run0 : Option (Grid 11) := box36647_3_gram212_run0Rows.map Grid.ofRows
private theorem box36647_3_gram212_run0_eq : (box36647_3_gram184_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_3_gram212_run0 := by decide +kernel

private theorem box36647_3_gram212_run : box36647_3_gram184_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_3_gram212_run0 :=
  box36647_3_gram212_run0_eq

private def box36647_3_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram212_run0 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram212_left : Option (Grid 11) := box36647_3_gram212_leftRows.map Grid.ofRows
private theorem box36647_3_gram212_left_eq : splitChild? row36647Orientation.signs box36647_3_gram212_run0 0 0 4 6 (-170209619367750) false = box36647_3_gram212_left := by decide +kernel

private def box36647_3_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram212_run0 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram212_right : Option (Grid 11) := box36647_3_gram212_rightRows.map Grid.ofRows
private theorem box36647_3_gram212_right_eq : splitChild? row36647Orientation.signs box36647_3_gram212_run0 0 0 4 6 (-170209619367750) true = box36647_3_gram212_right := by decide +kernel

private def box36647_3_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram212_left.bind (run row36647Orientation.signs 8 0x42969254956242969254429692549562429692544296925442969254429692a1a964915485a682a6a4967496869498649564))).map Grid.toRows)
private def box36647_3_gram213_run0 : Option (Grid 11) := box36647_3_gram213_run0Rows.map Grid.ofRows
private theorem box36647_3_gram213_run0_eq : (box36647_3_gram212_left.bind (run row36647Orientation.signs 8 0x42969254956242969254429692549562429692544296925442969254429692a1a964915485a682a6a4967496869498649564)) = box36647_3_gram213_run0 := by decide +kernel

private def box36647_3_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram213_run0.bind (run row36647Orientation.signs 8 0x42969254956242969254429692549562429692544296925442969254429692a1a964))).map Grid.toRows)
private def box36647_3_gram213_run8 : Option (Grid 11) := box36647_3_gram213_run8Rows.map Grid.ofRows
private theorem box36647_3_gram213_run8_eq : (box36647_3_gram213_run0.bind (run row36647Orientation.signs 8 0x42969254956242969254429692549562429692544296925442969254429692a1a964)) = box36647_3_gram213_run8 := by decide +kernel

private def box36647_3_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram213_run8.bind (run row36647Orientation.signs 8 0x429692549562429692544296925495624296))).map Grid.toRows)
private def box36647_3_gram213_run16 : Option (Grid 11) := box36647_3_gram213_run16Rows.map Grid.ofRows
private theorem box36647_3_gram213_run16_eq : (box36647_3_gram213_run8.bind (run row36647Orientation.signs 8 0x429692549562429692544296925495624296)) = box36647_3_gram213_run16 := by decide +kernel

private def box36647_3_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram213_run16.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_3_gram213_run24 : Option (Grid 11) := box36647_3_gram213_run24Rows.map Grid.ofRows
private theorem box36647_3_gram213_run24_eq : (box36647_3_gram213_run16.bind (run row36647Orientation.signs 1 0x4296)) = box36647_3_gram213_run24 := by decide +kernel

private theorem box36647_3_gram213_run : box36647_3_gram212_left.bind (run row36647Orientation.signs 25 0x42969254956242969254429692549562429692544296925442969254429692a1a964915485a682a6a4967496869498649564) = box36647_3_gram213_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x42969254956242969254429692549562429692544296925442969254429692a1a964915485a682a6a4967496869498649564 box36647_3_gram213_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x42969254956242969254429692549562429692544296925442969254429692a1a964 box36647_3_gram213_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x429692549562429692544296925495624296 box36647_3_gram213_run16_eq (box36647_3_gram213_run24_eq)))

private def box36647_3_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram213_run24 0 0 4 5 (28707957821539) false).map Grid.toRows)
private def box36647_3_gram213_left : Option (Grid 11) := box36647_3_gram213_leftRows.map Grid.ofRows
private theorem box36647_3_gram213_left_eq : splitChild? row36647Orientation.signs box36647_3_gram213_run24 0 0 4 5 (28707957821539) false = box36647_3_gram213_left := by decide +kernel

private def box36647_3_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram213_run24 0 0 4 5 (28707957821539) true).map Grid.toRows)
private def box36647_3_gram213_right : Option (Grid 11) := box36647_3_gram213_rightRows.map Grid.ofRows
private theorem box36647_3_gram213_right_eq : splitChild? row36647Orientation.signs box36647_3_gram213_run24 0 0 4 5 (28707957821539) true = box36647_3_gram213_right := by decide +kernel

private def box36647_3_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram213_left.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a96192549154956242969254956242966194925495624296925495624251429621949254956242514296219492549154956242514296219492549154956242969254956242969254956242514051))).map Grid.toRows)
private def box36647_3_gram214_run0 : Option (Grid 11) := box36647_3_gram214_run0Rows.map Grid.ofRows
private theorem box36647_3_gram214_run0_eq : (box36647_3_gram213_left.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a96192549154956242969254956242966194925495624296925495624251429621949254956242514296219492549154956242514296219492549154956242969254956242969254956242514051)) = box36647_3_gram214_run0 := by decide +kernel

private def box36647_3_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram214_run0.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a961925491549562429692549562429661949254956242969254956242514296219492549562425142962194925491549562425142962194925491549562))).map Grid.toRows)
private def box36647_3_gram214_run8 : Option (Grid 11) := box36647_3_gram214_run8Rows.map Grid.ofRows
private theorem box36647_3_gram214_run8_eq : (box36647_3_gram214_run0.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a961925491549562429692549562429661949254956242969254956242514296219492549562425142962194925491549562425142962194925491549562)) = box36647_3_gram214_run8 := by decide +kernel

private def box36647_3_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram214_run8.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a9619254915495624296925495624296619492549562429692549562425142962194925495624251429621949254))).map Grid.toRows)
private def box36647_3_gram214_run16 : Option (Grid 11) := box36647_3_gram214_run16Rows.map Grid.ofRows
private theorem box36647_3_gram214_run16_eq : (box36647_3_gram214_run8.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a9619254915495624296925495624296619492549562429692549562425142962194925495624251429621949254)) = box36647_3_gram214_run16 := by decide +kernel

private def box36647_3_gram214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram214_run16.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a96192549154956242969254956242966194925495624296925495624251))).map Grid.toRows)
private def box36647_3_gram214_run24 : Option (Grid 11) := box36647_3_gram214_run24Rows.map Grid.ofRows
private theorem box36647_3_gram214_run24_eq : (box36647_3_gram214_run16.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a96192549154956242969254956242966194925495624296925495624251)) = box36647_3_gram214_run24 := by decide +kernel

private def box36647_3_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram214_run24.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a961925491549562429692549562))).map Grid.toRows)
private def box36647_3_gram214_run32 : Option (Grid 11) := box36647_3_gram214_run32Rows.map Grid.ofRows
private theorem box36647_3_gram214_run32_eq : (box36647_3_gram214_run24.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a961925491549562429692549562)) = box36647_3_gram214_run32 := by decide +kernel

private def box36647_3_gram214_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram214_run32.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a9429681956194925491549562a96185a942966194985492549154))).map Grid.toRows)
private def box36647_3_gram214_run40 : Option (Grid 11) := box36647_3_gram214_run40Rows.map Grid.ofRows
private theorem box36647_3_gram214_run40_eq : (box36647_3_gram214_run32.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a9429681956194925491549562a96185a942966194985492549154)) = box36647_3_gram214_run40 := by decide +kernel

private def box36647_3_gram214_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram214_run40.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a942968195619492549154))).map Grid.toRows)
private def box36647_3_gram214_run48 : Option (Grid 11) := box36647_3_gram214_run48Rows.map Grid.ofRows
private theorem box36647_3_gram214_run48_eq : (box36647_3_gram214_run40.bind (run row36647Orientation.signs 8 0x85a99154215495626152a96121a942968195619492549154)) = box36647_3_gram214_run48 := by decide +kernel

private def box36647_3_gram214_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram214_run48.bind (run row36647Orientation.signs 4 0x85a9915421549562))).map Grid.toRows)
private def box36647_3_gram214_run56 : Option (Grid 11) := box36647_3_gram214_run56Rows.map Grid.ofRows
private theorem box36647_3_gram214_run56_eq : (box36647_3_gram214_run48.bind (run row36647Orientation.signs 4 0x85a9915421549562)) = box36647_3_gram214_run56 := by decide +kernel

private theorem box36647_3_gram214_run : box36647_3_gram213_left.bind (run row36647Orientation.signs 60 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a96192549154956242969254956242966194925495624296925495624251429621949254956242514296219492549154956242514296219492549154956242969254956242969254956242514051) = box36647_3_gram214_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a96192549154956242969254956242966194925495624296925495624251429621949254956242514296219492549154956242514296219492549154956242969254956242969254956242514051 box36647_3_gram214_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a961925491549562429692549562429661949254956242969254956242514296219492549562425142962194925491549562425142962194925491549562 box36647_3_gram214_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a9619254915495624296925495624296619492549562429692549562425142962194925495624251429621949254 box36647_3_gram214_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a96192549154956242969254956242966194925495624296925495624251 box36647_3_gram214_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a961925491549562429692549562 box36647_3_gram214_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x85a99154215495626152a96121a9429681956194925491549562a96185a942966194985492549154 box36647_3_gram214_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x85a99154215495626152a96121a942968195619492549154 box36647_3_gram214_run48_eq (box36647_3_gram214_run56_eq)))))))

private def box36647_3_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram214_run56 0 0 5 6 (183073406781041) false).map Grid.toRows)
private def box36647_3_gram214_left : Option (Grid 11) := box36647_3_gram214_leftRows.map Grid.ofRows
private theorem box36647_3_gram214_left_eq : splitChild? row36647Orientation.signs box36647_3_gram214_run56 0 0 5 6 (183073406781041) false = box36647_3_gram214_left := by decide +kernel

private def box36647_3_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram214_run56 0 0 5 6 (183073406781041) true).map Grid.toRows)
private def box36647_3_gram214_right : Option (Grid 11) := box36647_3_gram214_rightRows.map Grid.ofRows
private theorem box36647_3_gram214_right_eq : splitChild? row36647Orientation.signs box36647_3_gram214_run56 0 0 5 6 (183073406781041) true = box36647_3_gram214_right := by decide +kernel

private def box36647_3_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram214_left.bind (run row36647Orientation.signs 8 0x1052504240818120821082a94296a265985492548054a961405180415021))).map Grid.toRows)
private def box36647_3_gram215_run0 : Option (Grid 11) := box36647_3_gram215_run0Rows.map Grid.ofRows
private theorem box36647_3_gram215_run0_eq : (box36647_3_gram214_left.bind (run row36647Orientation.signs 8 0x1052504240818120821082a94296a265985492548054a961405180415021)) = box36647_3_gram215_run0 := by decide +kernel

private def box36647_3_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram215_run0.bind (run row36647Orientation.signs 7 0x1052504240818120821082a94296))).map Grid.toRows)
private def box36647_3_gram215_run8 : Option (Grid 11) := box36647_3_gram215_run8Rows.map Grid.ofRows
private theorem box36647_3_gram215_run8_eq : (box36647_3_gram215_run0.bind (run row36647Orientation.signs 7 0x1052504240818120821082a94296)) = box36647_3_gram215_run8 := by decide +kernel

private theorem box36647_3_gram215_run : box36647_3_gram214_left.bind (run row36647Orientation.signs 15 0x1052504240818120821082a94296a265985492548054a961405180415021) = box36647_3_gram215_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x1052504240818120821082a94296a265985492548054a961405180415021 box36647_3_gram215_run0_eq (box36647_3_gram215_run8_eq)

def box36647_3_gram215 : Tree 11 := .close 15 0x1052504240818120821082a94296a265985492548054a961405180415021
private theorem box36647_3_gram215_checked : box36647_3_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram214_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram215_run (by decide +kernel)

private def box36647_3_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram214_right.bind (run row36647Orientation.signs 8 0x80418120821082a9a26598548054405180415021))).map Grid.toRows)
private def box36647_3_gram216_run0 : Option (Grid 11) := box36647_3_gram216_run0Rows.map Grid.ofRows
private theorem box36647_3_gram216_run0_eq : (box36647_3_gram214_right.bind (run row36647Orientation.signs 8 0x80418120821082a9a26598548054405180415021)) = box36647_3_gram216_run0 := by decide +kernel

private def box36647_3_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram216_run0.bind (run row36647Orientation.signs 2 0x80418120))).map Grid.toRows)
private def box36647_3_gram216_run8 : Option (Grid 11) := box36647_3_gram216_run8Rows.map Grid.ofRows
private theorem box36647_3_gram216_run8_eq : (box36647_3_gram216_run0.bind (run row36647Orientation.signs 2 0x80418120)) = box36647_3_gram216_run8 := by decide +kernel

private theorem box36647_3_gram216_run : box36647_3_gram214_right.bind (run row36647Orientation.signs 10 0x80418120821082a9a26598548054405180415021) = box36647_3_gram216_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x80418120821082a9a26598548054405180415021 box36647_3_gram216_run0_eq (box36647_3_gram216_run8_eq)

def box36647_3_gram216 : Tree 11 := .close 10 0x80418120821082a9a26598548054405180415021
private theorem box36647_3_gram216_checked : box36647_3_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram214_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram216_run (by decide +kernel)

def box36647_3_gram214 : Tree 11 := .split 60 0x85a99154215495626152a96121a9429681956194925491549562a96185a9429661949854925491549562a96192549154956242969254956242966194925495624296925495624251429621949254956242514296219492549154956242514296219492549154956242969254956242969254956242514051 5 6 (183073406781041) box36647_3_gram215 box36647_3_gram216
private theorem box36647_3_gram214_checked : box36647_3_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram213_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram214_run box36647_3_gram214_left_eq box36647_3_gram214_right_eq box36647_3_gram215_checked box36647_3_gram216_checked

private def box36647_3_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram213_right.bind (run row36647Orientation.signs 8 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a94296619498549254915421549562a4526152a9429542a961425185a921a942969854925491549562a452a96142966194925491546154956242514051))).map Grid.toRows)
private def box36647_3_gram217_run0 : Option (Grid 11) := box36647_3_gram217_run0Rows.map Grid.ofRows
private theorem box36647_3_gram217_run0_eq : (box36647_3_gram213_right.bind (run row36647Orientation.signs 8 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a94296619498549254915421549562a4526152a9429542a961425185a921a942969854925491549562a452a96142966194925491546154956242514051)) = box36647_3_gram217_run0 := by decide +kernel

private def box36647_3_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram217_run0.bind (run row36647Orientation.signs 8 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a94296619498549254915421549562a4526152a9429542a961425185a921a942969854925491549562a452a961))).map Grid.toRows)
private def box36647_3_gram217_run8 : Option (Grid 11) := box36647_3_gram217_run8Rows.map Grid.ofRows
private theorem box36647_3_gram217_run8_eq : (box36647_3_gram217_run0.bind (run row36647Orientation.signs 8 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a94296619498549254915421549562a4526152a9429542a961425185a921a942969854925491549562a452a961)) = box36647_3_gram217_run8 := by decide +kernel

private def box36647_3_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram217_run8.bind (run row36647Orientation.signs 8 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a94296619498549254915421549562a4526152a9429542a961425185a9))).map Grid.toRows)
private def box36647_3_gram217_run16 : Option (Grid 11) := box36647_3_gram217_run16Rows.map Grid.ofRows
private theorem box36647_3_gram217_run16_eq : (box36647_3_gram217_run8.bind (run row36647Orientation.signs 8 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a94296619498549254915421549562a4526152a9429542a961425185a9)) = box36647_3_gram217_run16 := by decide +kernel

private def box36647_3_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram217_run16.bind (run row36647Orientation.signs 8 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a9429661949854925491542154))).map Grid.toRows)
private def box36647_3_gram217_run24 : Option (Grid 11) := box36647_3_gram217_run24Rows.map Grid.ofRows
private theorem box36647_3_gram217_run24_eq : (box36647_3_gram217_run16.bind (run row36647Orientation.signs 8 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a9429661949854925491542154)) = box36647_3_gram217_run24 := by decide +kernel

private def box36647_3_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram217_run24.bind (run row36647Orientation.signs 8 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a961405180415021))).map Grid.toRows)
private def box36647_3_gram217_run32 : Option (Grid 11) := box36647_3_gram217_run32Rows.map Grid.ofRows
private theorem box36647_3_gram217_run32_eq : (box36647_3_gram217_run24.bind (run row36647Orientation.signs 8 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a961405180415021)) = box36647_3_gram217_run32 := by decide +kernel

private def box36647_3_gram217_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram217_run32.bind (run row36647Orientation.signs 8 0x1082804240818120821082a9927676a5a26565949854815421548054))).map Grid.toRows)
private def box36647_3_gram217_run40 : Option (Grid 11) := box36647_3_gram217_run40Rows.map Grid.ofRows
private theorem box36647_3_gram217_run40_eq : (box36647_3_gram217_run32.bind (run row36647Orientation.signs 8 0x1082804240818120821082a9927676a5a26565949854815421548054)) = box36647_3_gram217_run40 := by decide +kernel

private def box36647_3_gram217_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram217_run40.bind (run row36647Orientation.signs 6 0x1082804240818120821082a9))).map Grid.toRows)
private def box36647_3_gram217_run48 : Option (Grid 11) := box36647_3_gram217_run48Rows.map Grid.ofRows
private theorem box36647_3_gram217_run48_eq : (box36647_3_gram217_run40.bind (run row36647Orientation.signs 6 0x1082804240818120821082a9)) = box36647_3_gram217_run48 := by decide +kernel

private theorem box36647_3_gram217_run : box36647_3_gram213_right.bind (run row36647Orientation.signs 54 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a94296619498549254915421549562a4526152a9429542a961425185a921a942969854925491549562a452a96142966194925491546154956242514051) = box36647_3_gram217_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a94296619498549254915421549562a4526152a9429542a961425185a921a942969854925491549562a452a96142966194925491546154956242514051 box36647_3_gram217_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a94296619498549254915421549562a4526152a9429542a961425185a921a942969854925491549562a452a961 box36647_3_gram217_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a94296619498549254915421549562a4526152a9429542a961425185a9 box36647_3_gram217_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a9429661949854925491542154 box36647_3_gram217_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a961405180415021 box36647_3_gram217_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x1082804240818120821082a9927676a5a26565949854815421548054 box36647_3_gram217_run40_eq (box36647_3_gram217_run48_eq))))))

def box36647_3_gram217 : Tree 11 := .close 54 0x1082804240818120821082a9927676a5a2656594985481542154805495624052a7429542a96140518041502185a981a94296619498549254915421549562a4526152a9429542a961425185a921a942969854925491549562a452a96142966194925491546154956242514051
private theorem box36647_3_gram217_checked : box36647_3_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram213_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram217_run (by decide +kernel)

def box36647_3_gram213 : Tree 11 := .split 25 0x42969254956242969254429692549562429692544296925442969254429692a1a964915485a682a6a4967496869498649564 4 5 (28707957821539) box36647_3_gram214 box36647_3_gram217
private theorem box36647_3_gram213_checked : box36647_3_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram212_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram213_run box36647_3_gram213_left_eq box36647_3_gram213_right_eq box36647_3_gram214_checked box36647_3_gram217_checked

private def box36647_3_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram212_right.bind (run row36647Orientation.signs 2 0xa9649564))).map Grid.toRows)
private def box36647_3_gram218_run0 : Option (Grid 11) := box36647_3_gram218_run0Rows.map Grid.ofRows
private theorem box36647_3_gram218_run0_eq : (box36647_3_gram212_right.bind (run row36647Orientation.signs 2 0xa9649564)) = box36647_3_gram218_run0 := by decide +kernel

private theorem box36647_3_gram218_run : box36647_3_gram212_right.bind (run row36647Orientation.signs 2 0xa9649564) = box36647_3_gram218_run0 :=
  box36647_3_gram218_run0_eq

private def box36647_3_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram218_run0 0 0 4 5 (28707957821539) false).map Grid.toRows)
private def box36647_3_gram218_left : Option (Grid 11) := box36647_3_gram218_leftRows.map Grid.ofRows
private theorem box36647_3_gram218_left_eq : splitChild? row36647Orientation.signs box36647_3_gram218_run0 0 0 4 5 (28707957821539) false = box36647_3_gram218_left := by decide +kernel

private def box36647_3_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram218_run0 0 0 4 5 (28707957821539) true).map Grid.toRows)
private def box36647_3_gram218_right : Option (Grid 11) := box36647_3_gram218_rightRows.map Grid.ofRows
private theorem box36647_3_gram218_right_eq : splitChild? row36647Orientation.signs box36647_3_gram218_run0 0 0 4 5 (28707957821539) true = box36647_3_gram218_right := by decide +kernel

private def box36647_3_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram218_left.bind (run row36647Orientation.signs 8 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a05265425042425185a642962194926492546452425142962176925461524251429621766194915492a1a96495649154a4514051))).map Grid.toRows)
private def box36647_3_gram219_run0 : Option (Grid 11) := box36647_3_gram219_run0Rows.map Grid.ofRows
private theorem box36647_3_gram219_run0_eq : (box36647_3_gram218_left.bind (run row36647Orientation.signs 8 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a05265425042425185a642962194926492546452425142962176925461524251429621766194915492a1a96495649154a4514051)) = box36647_3_gram219_run0 := by decide +kernel

private def box36647_3_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram219_run0.bind (run row36647Orientation.signs 8 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a05265425042425185a64296219492649254645242514296217692546152425142962176))).map Grid.toRows)
private def box36647_3_gram219_run8 : Option (Grid 11) := box36647_3_gram219_run8Rows.map Grid.ofRows
private theorem box36647_3_gram219_run8_eq : (box36647_3_gram219_run0.bind (run row36647Orientation.signs 8 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a05265425042425185a64296219492649254645242514296217692546152425142962176)) = box36647_3_gram219_run8 := by decide +kernel

private def box36647_3_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram219_run8.bind (run row36647Orientation.signs 8 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a05265425042425185a642962194926492546452))).map Grid.toRows)
private def box36647_3_gram219_run16 : Option (Grid 11) := box36647_3_gram219_run16Rows.map Grid.ofRows
private theorem box36647_3_gram219_run16_eq : (box36647_3_gram219_run8.bind (run row36647Orientation.signs 8 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a05265425042425185a642962194926492546452)) = box36647_3_gram219_run16 := by decide +kernel

private def box36647_3_gram219_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram219_run16.bind (run row36647Orientation.signs 8 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a0526542))).map Grid.toRows)
private def box36647_3_gram219_run24 : Option (Grid 11) := box36647_3_gram219_run24Rows.map Grid.ofRows
private theorem box36647_3_gram219_run24_eq : (box36647_3_gram219_run16.bind (run row36647Orientation.signs 8 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a0526542)) = box36647_3_gram219_run24 := by decide +kernel

private def box36647_3_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram219_run24.bind (run row36647Orientation.signs 8 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154))).map Grid.toRows)
private def box36647_3_gram219_run32 : Option (Grid 11) := box36647_3_gram219_run32Rows.map Grid.ofRows
private theorem box36647_3_gram219_run32_eq : (box36647_3_gram219_run24.bind (run row36647Orientation.signs 8 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154)) = box36647_3_gram219_run32 := by decide +kernel

private def box36647_3_gram219_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram219_run32.bind (run row36647Orientation.signs 8 0x40a8a49580954095908598549054a0929562a452a9619051))).map Grid.toRows)
private def box36647_3_gram219_run40 : Option (Grid 11) := box36647_3_gram219_run40Rows.map Grid.ofRows
private theorem box36647_3_gram219_run40_eq : (box36647_3_gram219_run32.bind (run row36647Orientation.signs 8 0x40a8a49580954095908598549054a0929562a452a9619051)) = box36647_3_gram219_run40 := by decide +kernel

private def box36647_3_gram219_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram219_run40.bind (run row36647Orientation.signs 4 0x40a8a49580954095))).map Grid.toRows)
private def box36647_3_gram219_run48 : Option (Grid 11) := box36647_3_gram219_run48Rows.map Grid.ofRows
private theorem box36647_3_gram219_run48_eq : (box36647_3_gram219_run40.bind (run row36647Orientation.signs 4 0x40a8a49580954095)) = box36647_3_gram219_run48 := by decide +kernel

private theorem box36647_3_gram219_run : box36647_3_gram218_left.bind (run row36647Orientation.signs 52 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a05265425042425185a642962194926492546452425142962176925461524251429621766194915492a1a96495649154a4514051) = box36647_3_gram219_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a05265425042425185a642962194926492546452425142962176925461524251429621766194915492a1a96495649154a4514051 box36647_3_gram219_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a05265425042425185a64296219492649254645242514296217692546152425142962176 box36647_3_gram219_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a05265425042425185a642962194926492546452 box36647_3_gram219_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a0526542 box36647_3_gram219_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154 box36647_3_gram219_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a49580954095908598549054a0929562a452a9619051 box36647_3_gram219_run40_eq (box36647_3_gram219_run48_eq))))))

def box36647_3_gram219 : Tree 11 := .close 52 0x40a8a49580954095908598549054a0929562a452a9619051405185a9a265a9649864926486549154905495629062a45264526152a05265425042425185a642962194926492546452425142962176925461524251429621766194915492a1a96495649154a4514051
private theorem box36647_3_gram219_checked : box36647_3_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram218_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram219_run (by decide +kernel)

private def box36647_3_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram218_right.bind (run row36647Orientation.signs 8 0x429692646452425142962176925461524251429621766194915492a195649154))).map Grid.toRows)
private def box36647_3_gram220_run0 : Option (Grid 11) := box36647_3_gram220_run0Rows.map Grid.ofRows
private theorem box36647_3_gram220_run0_eq : (box36647_3_gram218_right.bind (run row36647Orientation.signs 8 0x429692646452425142962176925461524251429621766194915492a195649154)) = box36647_3_gram220_run0 := by decide +kernel

private def box36647_3_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram220_run0.bind (run row36647Orientation.signs 8 0x42969264645242514296217692546152))).map Grid.toRows)
private def box36647_3_gram220_run8 : Option (Grid 11) := box36647_3_gram220_run8Rows.map Grid.ofRows
private theorem box36647_3_gram220_run8_eq : (box36647_3_gram220_run0.bind (run row36647Orientation.signs 8 0x42969264645242514296217692546152)) = box36647_3_gram220_run8 := by decide +kernel

private theorem box36647_3_gram220_run : box36647_3_gram218_right.bind (run row36647Orientation.signs 16 0x429692646452425142962176925461524251429621766194915492a195649154) = box36647_3_gram220_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x429692646452425142962176925461524251429621766194915492a195649154 box36647_3_gram220_run0_eq (box36647_3_gram220_run8_eq)

def box36647_3_gram220 : Tree 11 := .close 16 0x429692646452425142962176925461524251429621766194915492a195649154
private theorem box36647_3_gram220_checked : box36647_3_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram218_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram220_run (by decide +kernel)

def box36647_3_gram218 : Tree 11 := .split 2 0xa9649564 4 5 (28707957821539) box36647_3_gram219 box36647_3_gram220
private theorem box36647_3_gram218_checked : box36647_3_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram212_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram218_run box36647_3_gram218_left_eq box36647_3_gram218_right_eq box36647_3_gram219_checked box36647_3_gram220_checked

def box36647_3_gram212 : Tree 11 := .split 1 0x4251 4 6 (-170209619367750) box36647_3_gram213 box36647_3_gram218
private theorem box36647_3_gram212_checked : box36647_3_gram212.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram184_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram212_run box36647_3_gram212_left_eq box36647_3_gram212_right_eq box36647_3_gram213_checked box36647_3_gram218_checked

def box36647_3_gram184 : Tree 11 := .split 6 0x927676a5a752615221a5a265 4 5 (15844170408247) box36647_3_gram185 box36647_3_gram212
theorem box36647_3_gram184_checked : box36647_3_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram152_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram184_run box36647_3_gram184_left_eq box36647_3_gram184_right_eq box36647_3_gram185_checked box36647_3_gram212_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
