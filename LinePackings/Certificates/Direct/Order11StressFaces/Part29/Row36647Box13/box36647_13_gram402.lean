module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_13_gram402_run : box36647_13_gram386_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram386_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram386_right

private def box36647_13_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram386_right 0 0 5 6 (138346814106349) false).map Grid.toRows)
private def box36647_13_gram402_left : Option (Grid 11) := box36647_13_gram402_leftRows.map Grid.ofRows
private theorem box36647_13_gram402_left_eq : splitChild? row36647Orientation.signs box36647_13_gram386_right 0 0 5 6 (138346814106349) false = box36647_13_gram402_left := by decide +kernel

private def box36647_13_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram386_right 0 0 5 6 (138346814106349) true).map Grid.toRows)
private def box36647_13_gram402_right : Option (Grid 11) := box36647_13_gram402_rightRows.map Grid.ofRows
private theorem box36647_13_gram402_right_eq : splitChild? row36647Orientation.signs box36647_13_gram386_right 0 0 5 6 (138346814106349) true = box36647_13_gram402_right := by decide +kernel

private def box36647_13_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram402_left.bind (run row36647Orientation.signs 7 0x615221a66194915442a6a2659564))).map Grid.toRows)
private def box36647_13_gram403_run0 : Option (Grid 11) := box36647_13_gram403_run0Rows.map Grid.ofRows
private theorem box36647_13_gram403_run0_eq : (box36647_13_gram402_left.bind (run row36647Orientation.signs 7 0x615221a66194915442a6a2659564)) = box36647_13_gram403_run0 := by decide +kernel

private theorem box36647_13_gram403_run : box36647_13_gram402_left.bind (run row36647Orientation.signs 7 0x615221a66194915442a6a2659564) = box36647_13_gram403_run0 :=
  box36647_13_gram403_run0_eq

private def box36647_13_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram403_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram403_left : Option (Grid 11) := box36647_13_gram403_leftRows.map Grid.ofRows
private theorem box36647_13_gram403_left_eq : splitChild? row36647Orientation.signs box36647_13_gram403_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram403_left := by decide +kernel

private def box36647_13_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram403_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram403_right : Option (Grid 11) := box36647_13_gram403_rightRows.map Grid.ofRows
private theorem box36647_13_gram403_right_eq : splitChild? row36647Orientation.signs box36647_13_gram403_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram403_right := by decide +kernel

private def box36647_13_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram403_left.bind (run row36647Orientation.signs 8 0x81a6a165615461522165619491549072a052506185a686949564))).map Grid.toRows)
private def box36647_13_gram404_run0 : Option (Grid 11) := box36647_13_gram404_run0Rows.map Grid.ofRows
private theorem box36647_13_gram404_run0_eq : (box36647_13_gram403_left.bind (run row36647Orientation.signs 8 0x81a6a165615461522165619491549072a052506185a686949564)) = box36647_13_gram404_run0 := by decide +kernel

private def box36647_13_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram404_run0.bind (run row36647Orientation.signs 5 0x81a6a165615461522165))).map Grid.toRows)
private def box36647_13_gram404_run8 : Option (Grid 11) := box36647_13_gram404_run8Rows.map Grid.ofRows
private theorem box36647_13_gram404_run8_eq : (box36647_13_gram404_run0.bind (run row36647Orientation.signs 5 0x81a6a165615461522165)) = box36647_13_gram404_run8 := by decide +kernel

private theorem box36647_13_gram404_run : box36647_13_gram403_left.bind (run row36647Orientation.signs 13 0x81a6a165615461522165619491549072a052506185a686949564) = box36647_13_gram404_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x81a6a165615461522165619491549072a052506185a686949564 box36647_13_gram404_run0_eq (box36647_13_gram404_run8_eq)

private def box36647_13_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram404_run8 0 0 4 5 (45513267984445) false).map Grid.toRows)
private def box36647_13_gram404_left : Option (Grid 11) := box36647_13_gram404_leftRows.map Grid.ofRows
private theorem box36647_13_gram404_left_eq : splitChild? row36647Orientation.signs box36647_13_gram404_run8 0 0 4 5 (45513267984445) false = box36647_13_gram404_left := by decide +kernel

private def box36647_13_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram404_run8 0 0 4 5 (45513267984445) true).map Grid.toRows)
private def box36647_13_gram404_right : Option (Grid 11) := box36647_13_gram404_rightRows.map Grid.ofRows
private theorem box36647_13_gram404_right_eq : splitChild? row36647Orientation.signs box36647_13_gram404_run8 0 0 4 5 (45513267984445) true = box36647_13_gram404_right := by decide +kernel

private def box36647_13_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram404_left.bind (run row36647Orientation.signs 8 0x408180419854815485a99854a96185a991549054a96140515021a16521659564985461545061))).map Grid.toRows)
private def box36647_13_gram405_run0 : Option (Grid 11) := box36647_13_gram405_run0Rows.map Grid.ofRows
private theorem box36647_13_gram405_run0_eq : (box36647_13_gram404_left.bind (run row36647Orientation.signs 8 0x408180419854815485a99854a96185a991549054a96140515021a16521659564985461545061)) = box36647_13_gram405_run0 := by decide +kernel

private def box36647_13_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram405_run0.bind (run row36647Orientation.signs 8 0x408180419854815485a99854a96185a991549054a961))).map Grid.toRows)
private def box36647_13_gram405_run8 : Option (Grid 11) := box36647_13_gram405_run8Rows.map Grid.ofRows
private theorem box36647_13_gram405_run8_eq : (box36647_13_gram405_run0.bind (run row36647Orientation.signs 8 0x408180419854815485a99854a96185a991549054a961)) = box36647_13_gram405_run8 := by decide +kernel

private def box36647_13_gram405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram405_run8.bind (run row36647Orientation.signs 3 0x408180419854))).map Grid.toRows)
private def box36647_13_gram405_run16 : Option (Grid 11) := box36647_13_gram405_run16Rows.map Grid.ofRows
private theorem box36647_13_gram405_run16_eq : (box36647_13_gram405_run8.bind (run row36647Orientation.signs 3 0x408180419854)) = box36647_13_gram405_run16 := by decide +kernel

private theorem box36647_13_gram405_run : box36647_13_gram404_left.bind (run row36647Orientation.signs 19 0x408180419854815485a99854a96185a991549054a96140515021a16521659564985461545061) = box36647_13_gram405_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x408180419854815485a99854a96185a991549054a96140515021a16521659564985461545061 box36647_13_gram405_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x408180419854815485a99854a96185a991549054a961 box36647_13_gram405_run8_eq (box36647_13_gram405_run16_eq))

private def box36647_13_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram405_run16 0 0 4 6 (-194046941779494) false).map Grid.toRows)
private def box36647_13_gram405_left : Option (Grid 11) := box36647_13_gram405_leftRows.map Grid.ofRows
private theorem box36647_13_gram405_left_eq : splitChild? row36647Orientation.signs box36647_13_gram405_run16 0 0 4 6 (-194046941779494) false = box36647_13_gram405_left := by decide +kernel

private def box36647_13_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram405_run16 0 0 4 6 (-194046941779494) true).map Grid.toRows)
private def box36647_13_gram405_right : Option (Grid 11) := box36647_13_gram405_rightRows.map Grid.ofRows
private theorem box36647_13_gram405_right_eq : splitChild? row36647Orientation.signs box36647_13_gram405_run16 0 0 4 6 (-194046941779494) true = box36647_13_gram405_right := by decide +kernel

private def box36647_13_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram405_left.bind (run row36647Orientation.signs 8 0xa120a210a098807390a1a961a06170618041a084985487547654915481547154605285a97495a4659564))).map Grid.toRows)
private def box36647_13_gram406_run0 : Option (Grid 11) := box36647_13_gram406_run0Rows.map Grid.ofRows
private theorem box36647_13_gram406_run0_eq : (box36647_13_gram405_left.bind (run row36647Orientation.signs 8 0xa120a210a098807390a1a961a06170618041a084985487547654915481547154605285a97495a4659564)) = box36647_13_gram406_run0 := by decide +kernel

private def box36647_13_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram406_run0.bind (run row36647Orientation.signs 8 0xa120a210a098807390a1a961a06170618041a084985487547654))).map Grid.toRows)
private def box36647_13_gram406_run8 : Option (Grid 11) := box36647_13_gram406_run8Rows.map Grid.ofRows
private theorem box36647_13_gram406_run8_eq : (box36647_13_gram406_run0.bind (run row36647Orientation.signs 8 0xa120a210a098807390a1a961a06170618041a084985487547654)) = box36647_13_gram406_run8 := by decide +kernel

private def box36647_13_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram406_run8.bind (run row36647Orientation.signs 5 0xa120a210a098807390a1))).map Grid.toRows)
private def box36647_13_gram406_run16 : Option (Grid 11) := box36647_13_gram406_run16Rows.map Grid.ofRows
private theorem box36647_13_gram406_run16_eq : (box36647_13_gram406_run8.bind (run row36647Orientation.signs 5 0xa120a210a098807390a1)) = box36647_13_gram406_run16 := by decide +kernel

private theorem box36647_13_gram406_run : box36647_13_gram405_left.bind (run row36647Orientation.signs 21 0xa120a210a098807390a1a961a06170618041a084985487547654915481547154605285a97495a4659564) = box36647_13_gram406_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa120a210a098807390a1a961a06170618041a084985487547654915481547154605285a97495a4659564 box36647_13_gram406_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa120a210a098807390a1a961a06170618041a084985487547654 box36647_13_gram406_run8_eq (box36647_13_gram406_run16_eq))

def box36647_13_gram406 : Tree 11 := .close 21 0xa120a210a098807390a1a961a06170618041a084985487547654915481547154605285a97495a4659564
private theorem box36647_13_gram406_checked : box36647_13_gram406.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram405_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram406_run (by decide +kernel)

private def box36647_13_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram405_right.bind (run row36647Orientation.signs 8 0xa251a120a098a0849854805490a1a961a06150614051502185a9a465a16521659564615460525061))).map Grid.toRows)
private def box36647_13_gram407_run0 : Option (Grid 11) := box36647_13_gram407_run0Rows.map Grid.ofRows
private theorem box36647_13_gram407_run0_eq : (box36647_13_gram405_right.bind (run row36647Orientation.signs 8 0xa251a120a098a0849854805490a1a961a06150614051502185a9a465a16521659564615460525061)) = box36647_13_gram407_run0 := by decide +kernel

private def box36647_13_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram407_run0.bind (run row36647Orientation.signs 8 0xa251a120a098a0849854805490a1a961a061506140515021))).map Grid.toRows)
private def box36647_13_gram407_run8 : Option (Grid 11) := box36647_13_gram407_run8Rows.map Grid.ofRows
private theorem box36647_13_gram407_run8_eq : (box36647_13_gram407_run0.bind (run row36647Orientation.signs 8 0xa251a120a098a0849854805490a1a961a061506140515021)) = box36647_13_gram407_run8 := by decide +kernel

private def box36647_13_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram407_run8.bind (run row36647Orientation.signs 4 0xa251a120a098a084))).map Grid.toRows)
private def box36647_13_gram407_run16 : Option (Grid 11) := box36647_13_gram407_run16Rows.map Grid.ofRows
private theorem box36647_13_gram407_run16_eq : (box36647_13_gram407_run8.bind (run row36647Orientation.signs 4 0xa251a120a098a084)) = box36647_13_gram407_run16 := by decide +kernel

private theorem box36647_13_gram407_run : box36647_13_gram405_right.bind (run row36647Orientation.signs 20 0xa251a120a098a0849854805490a1a961a06150614051502185a9a465a16521659564615460525061) = box36647_13_gram407_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0xa251a120a098a0849854805490a1a961a06150614051502185a9a465a16521659564615460525061 box36647_13_gram407_run0_eq (run_from_eq row36647Orientation.signs 8 4 0xa251a120a098a0849854805490a1a961a061506140515021 box36647_13_gram407_run8_eq (box36647_13_gram407_run16_eq))

def box36647_13_gram407 : Tree 11 := .close 20 0xa251a120a098a0849854805490a1a961a06150614051502185a9a465a16521659564615460525061
private theorem box36647_13_gram407_checked : box36647_13_gram407.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram405_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram407_run (by decide +kernel)

def box36647_13_gram405 : Tree 11 := .split 19 0x408180419854815485a99854a96185a991549054a96140515021a16521659564985461545061 4 6 (-194046941779494) box36647_13_gram406 box36647_13_gram407
private theorem box36647_13_gram405_checked : box36647_13_gram405.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram404_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram405_run box36647_13_gram405_left_eq box36647_13_gram405_right_eq box36647_13_gram406_checked box36647_13_gram407_checked

private def box36647_13_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram404_right.bind (run row36647Orientation.signs 8 0xa482823082a9325443a85397a342821093a843a89854a342804185a943a89276a961a361405150213120a4654265a16521659564985463549154815461544251))).map Grid.toRows)
private def box36647_13_gram408_run0 : Option (Grid 11) := box36647_13_gram408_run0Rows.map Grid.ofRows
private theorem box36647_13_gram408_run0_eq : (box36647_13_gram404_right.bind (run row36647Orientation.signs 8 0xa482823082a9325443a85397a342821093a843a89854a342804185a943a89276a961a361405150213120a4654265a16521659564985463549154815461544251)) = box36647_13_gram408_run0 := by decide +kernel

private def box36647_13_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram408_run0.bind (run row36647Orientation.signs 8 0xa482823082a9325443a85397a342821093a843a89854a342804185a943a89276a961a361405150213120a4654265a165))).map Grid.toRows)
private def box36647_13_gram408_run8 : Option (Grid 11) := box36647_13_gram408_run8Rows.map Grid.ofRows
private theorem box36647_13_gram408_run8_eq : (box36647_13_gram408_run0.bind (run row36647Orientation.signs 8 0xa482823082a9325443a85397a342821093a843a89854a342804185a943a89276a961a361405150213120a4654265a165)) = box36647_13_gram408_run8 := by decide +kernel

private def box36647_13_gram408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram408_run8.bind (run row36647Orientation.signs 8 0xa482823082a9325443a85397a342821093a843a89854a342804185a943a89276))).map Grid.toRows)
private def box36647_13_gram408_run16 : Option (Grid 11) := box36647_13_gram408_run16Rows.map Grid.ofRows
private theorem box36647_13_gram408_run16_eq : (box36647_13_gram408_run8.bind (run row36647Orientation.signs 8 0xa482823082a9325443a85397a342821093a843a89854a342804185a943a89276)) = box36647_13_gram408_run16 := by decide +kernel

private def box36647_13_gram408_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram408_run16.bind (run row36647Orientation.signs 8 0xa482823082a9325443a85397a3428210))).map Grid.toRows)
private def box36647_13_gram408_run24 : Option (Grid 11) := box36647_13_gram408_run24Rows.map Grid.ofRows
private theorem box36647_13_gram408_run24_eq : (box36647_13_gram408_run16.bind (run row36647Orientation.signs 8 0xa482823082a9325443a85397a3428210)) = box36647_13_gram408_run24 := by decide +kernel

private theorem box36647_13_gram408_run : box36647_13_gram404_right.bind (run row36647Orientation.signs 32 0xa482823082a9325443a85397a342821093a843a89854a342804185a943a89276a961a361405150213120a4654265a16521659564985463549154815461544251) = box36647_13_gram408_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa482823082a9325443a85397a342821093a843a89854a342804185a943a89276a961a361405150213120a4654265a16521659564985463549154815461544251 box36647_13_gram408_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa482823082a9325443a85397a342821093a843a89854a342804185a943a89276a961a361405150213120a4654265a165 box36647_13_gram408_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa482823082a9325443a85397a342821093a843a89854a342804185a943a89276 box36647_13_gram408_run16_eq (box36647_13_gram408_run24_eq)))

def box36647_13_gram408 : Tree 11 := .close 32 0xa482823082a9325443a85397a342821093a843a89854a342804185a943a89276a961a361405150213120a4654265a16521659564985463549154815461544251
private theorem box36647_13_gram408_checked : box36647_13_gram408.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram404_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram408_run (by decide +kernel)

def box36647_13_gram404 : Tree 11 := .split 13 0x81a6a165615461522165619491549072a052506185a686949564 4 5 (45513267984445) box36647_13_gram405 box36647_13_gram408
private theorem box36647_13_gram404_checked : box36647_13_gram404.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram403_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram404_run box36647_13_gram404_left_eq box36647_13_gram404_right_eq box36647_13_gram405_checked box36647_13_gram408_checked

private def box36647_13_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram403_right.bind (run row36647Orientation.signs 8 0x60525061605250614051605285a9a961506181a6a165985461546052502185a661949154215490726152a052506142514265216561949564))).map Grid.toRows)
private def box36647_13_gram409_run0 : Option (Grid 11) := box36647_13_gram409_run0Rows.map Grid.ofRows
private theorem box36647_13_gram409_run0_eq : (box36647_13_gram403_right.bind (run row36647Orientation.signs 8 0x60525061605250614051605285a9a961506181a6a165985461546052502185a661949154215490726152a052506142514265216561949564)) = box36647_13_gram409_run0 := by decide +kernel

private def box36647_13_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram409_run0.bind (run row36647Orientation.signs 8 0x60525061605250614051605285a9a961506181a6a165985461546052502185a66194915421549072))).map Grid.toRows)
private def box36647_13_gram409_run8 : Option (Grid 11) := box36647_13_gram409_run8Rows.map Grid.ofRows
private theorem box36647_13_gram409_run8_eq : (box36647_13_gram409_run0.bind (run row36647Orientation.signs 8 0x60525061605250614051605285a9a961506181a6a165985461546052502185a66194915421549072)) = box36647_13_gram409_run8 := by decide +kernel

private def box36647_13_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram409_run8.bind (run row36647Orientation.signs 8 0x60525061605250614051605285a9a961506181a6a1659854))).map Grid.toRows)
private def box36647_13_gram409_run16 : Option (Grid 11) := box36647_13_gram409_run16Rows.map Grid.ofRows
private theorem box36647_13_gram409_run16_eq : (box36647_13_gram409_run8.bind (run row36647Orientation.signs 8 0x60525061605250614051605285a9a961506181a6a1659854)) = box36647_13_gram409_run16 := by decide +kernel

private def box36647_13_gram409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram409_run16.bind (run row36647Orientation.signs 4 0x6052506160525061))).map Grid.toRows)
private def box36647_13_gram409_run24 : Option (Grid 11) := box36647_13_gram409_run24Rows.map Grid.ofRows
private theorem box36647_13_gram409_run24_eq : (box36647_13_gram409_run16.bind (run row36647Orientation.signs 4 0x6052506160525061)) = box36647_13_gram409_run24 := by decide +kernel

private theorem box36647_13_gram409_run : box36647_13_gram403_right.bind (run row36647Orientation.signs 28 0x60525061605250614051605285a9a961506181a6a165985461546052502185a661949154215490726152a052506142514265216561949564) = box36647_13_gram409_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x60525061605250614051605285a9a961506181a6a165985461546052502185a661949154215490726152a052506142514265216561949564 box36647_13_gram409_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x60525061605250614051605285a9a961506181a6a165985461546052502185a66194915421549072 box36647_13_gram409_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x60525061605250614051605285a9a961506181a6a1659854 box36647_13_gram409_run16_eq (box36647_13_gram409_run24_eq)))

private def box36647_13_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram409_run24 0 0 4 5 (45513267984445) false).map Grid.toRows)
private def box36647_13_gram409_left : Option (Grid 11) := box36647_13_gram409_leftRows.map Grid.ofRows
private theorem box36647_13_gram409_left_eq : splitChild? row36647Orientation.signs box36647_13_gram409_run24 0 0 4 5 (45513267984445) false = box36647_13_gram409_left := by decide +kernel

private def box36647_13_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram409_run24 0 0 4 5 (45513267984445) true).map Grid.toRows)
private def box36647_13_gram409_right : Option (Grid 11) := box36647_13_gram409_rightRows.map Grid.ofRows
private theorem box36647_13_gram409_right_eq : splitChild? row36647Orientation.signs box36647_13_gram409_run24 0 0 4 5 (45513267984445) true = box36647_13_gram409_right := by decide +kernel

private def box36647_13_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram409_left.bind (run row36647Orientation.signs 8 0x8041814040a8a46581548054a452a061425140518041))).map Grid.toRows)
private def box36647_13_gram410_run0 : Option (Grid 11) := box36647_13_gram410_run0Rows.map Grid.ofRows
private theorem box36647_13_gram410_run0_eq : (box36647_13_gram409_left.bind (run row36647Orientation.signs 8 0x8041814040a8a46581548054a452a061425140518041)) = box36647_13_gram410_run0 := by decide +kernel

private def box36647_13_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram410_run0.bind (run row36647Orientation.signs 3 0x8041814040a8))).map Grid.toRows)
private def box36647_13_gram410_run8 : Option (Grid 11) := box36647_13_gram410_run8Rows.map Grid.ofRows
private theorem box36647_13_gram410_run8_eq : (box36647_13_gram410_run0.bind (run row36647Orientation.signs 3 0x8041814040a8)) = box36647_13_gram410_run8 := by decide +kernel

private theorem box36647_13_gram410_run : box36647_13_gram409_left.bind (run row36647Orientation.signs 11 0x8041814040a8a46581548054a452a061425140518041) = box36647_13_gram410_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x8041814040a8a46581548054a452a061425140518041 box36647_13_gram410_run0_eq (box36647_13_gram410_run8_eq)

def box36647_13_gram410 : Tree 11 := .close 11 0x8041814040a8a46581548054a452a061425140518041
private theorem box36647_13_gram410_checked : box36647_13_gram410.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram409_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram410_run (by decide +kernel)

private def box36647_13_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram409_right.bind (run row36647Orientation.signs 8 0x9420421090a840a89276a46598548054a45290a1a961a061506140518041502185a9a16595649854915461542154))).map Grid.toRows)
private def box36647_13_gram411_run0 : Option (Grid 11) := box36647_13_gram411_run0Rows.map Grid.ofRows
private theorem box36647_13_gram411_run0_eq : (box36647_13_gram409_right.bind (run row36647Orientation.signs 8 0x9420421090a840a89276a46598548054a45290a1a961a061506140518041502185a9a16595649854915461542154)) = box36647_13_gram411_run0 := by decide +kernel

private def box36647_13_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram411_run0.bind (run row36647Orientation.signs 8 0x9420421090a840a89276a46598548054a45290a1a961a061506140518041))).map Grid.toRows)
private def box36647_13_gram411_run8 : Option (Grid 11) := box36647_13_gram411_run8Rows.map Grid.ofRows
private theorem box36647_13_gram411_run8_eq : (box36647_13_gram411_run0.bind (run row36647Orientation.signs 8 0x9420421090a840a89276a46598548054a45290a1a961a061506140518041)) = box36647_13_gram411_run8 := by decide +kernel

private def box36647_13_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram411_run8.bind (run row36647Orientation.signs 7 0x9420421090a840a89276a4659854))).map Grid.toRows)
private def box36647_13_gram411_run16 : Option (Grid 11) := box36647_13_gram411_run16Rows.map Grid.ofRows
private theorem box36647_13_gram411_run16_eq : (box36647_13_gram411_run8.bind (run row36647Orientation.signs 7 0x9420421090a840a89276a4659854)) = box36647_13_gram411_run16 := by decide +kernel

private theorem box36647_13_gram411_run : box36647_13_gram409_right.bind (run row36647Orientation.signs 23 0x9420421090a840a89276a46598548054a45290a1a961a061506140518041502185a9a16595649854915461542154) = box36647_13_gram411_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x9420421090a840a89276a46598548054a45290a1a961a061506140518041502185a9a16595649854915461542154 box36647_13_gram411_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x9420421090a840a89276a46598548054a45290a1a961a061506140518041 box36647_13_gram411_run8_eq (box36647_13_gram411_run16_eq))

def box36647_13_gram411 : Tree 11 := .close 23 0x9420421090a840a89276a46598548054a45290a1a961a061506140518041502185a9a16595649854915461542154
private theorem box36647_13_gram411_checked : box36647_13_gram411.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram409_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram411_run (by decide +kernel)

def box36647_13_gram409 : Tree 11 := .split 28 0x60525061605250614051605285a9a961506181a6a165985461546052502185a661949154215490726152a052506142514265216561949564 4 5 (45513267984445) box36647_13_gram410 box36647_13_gram411
private theorem box36647_13_gram409_checked : box36647_13_gram409.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram403_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram409_run box36647_13_gram409_left_eq box36647_13_gram409_right_eq box36647_13_gram410_checked box36647_13_gram411_checked

def box36647_13_gram403 : Tree 11 := .split 7 0x615221a66194915442a6a2659564 4 6 (-187858038704700) box36647_13_gram404 box36647_13_gram409
private theorem box36647_13_gram403_checked : box36647_13_gram403.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram402_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram403_run box36647_13_gram403_left_eq box36647_13_gram403_right_eq box36647_13_gram404_checked box36647_13_gram409_checked

private def box36647_13_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram402_right.bind (run row36647Orientation.signs 8 0x915482a642a69276a265956463547652))).map Grid.toRows)
private def box36647_13_gram412_run0 : Option (Grid 11) := box36647_13_gram412_run0Rows.map Grid.ofRows
private theorem box36647_13_gram412_run0_eq : (box36647_13_gram402_right.bind (run row36647Orientation.signs 8 0x915482a642a69276a265956463547652)) = box36647_13_gram412_run0 := by decide +kernel

private theorem box36647_13_gram412_run : box36647_13_gram402_right.bind (run row36647Orientation.signs 8 0x915482a642a69276a265956463547652) = box36647_13_gram412_run0 :=
  box36647_13_gram412_run0_eq

private def box36647_13_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram412_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram412_left : Option (Grid 11) := box36647_13_gram412_leftRows.map Grid.ofRows
private theorem box36647_13_gram412_left_eq : splitChild? row36647Orientation.signs box36647_13_gram412_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram412_left := by decide +kernel

private def box36647_13_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram412_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram412_right : Option (Grid 11) := box36647_13_gram412_rightRows.map Grid.ofRows
private theorem box36647_13_gram412_right_eq : splitChild? row36647Orientation.signs box36647_13_gram412_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram412_right := by decide +kernel

private def box36647_13_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram412_left.bind (run row36647Orientation.signs 8 0x85a9429692546152a9614296925421544296925481a942969254a06261526052a961425121a942656194a9649854915485a642a6a4967496a46586949564))).map Grid.toRows)
private def box36647_13_gram413_run0 : Option (Grid 11) := box36647_13_gram413_run0Rows.map Grid.ofRows
private theorem box36647_13_gram413_run0_eq : (box36647_13_gram412_left.bind (run row36647Orientation.signs 8 0x85a9429692546152a9614296925421544296925481a942969254a06261526052a961425121a942656194a9649854915485a642a6a4967496a46586949564)) = box36647_13_gram413_run0 := by decide +kernel

private def box36647_13_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram413_run0.bind (run row36647Orientation.signs 8 0x85a9429692546152a9614296925421544296925481a942969254a06261526052a961425121a942656194a9649854))).map Grid.toRows)
private def box36647_13_gram413_run8 : Option (Grid 11) := box36647_13_gram413_run8Rows.map Grid.ofRows
private theorem box36647_13_gram413_run8_eq : (box36647_13_gram413_run0.bind (run row36647Orientation.signs 8 0x85a9429692546152a9614296925421544296925481a942969254a06261526052a961425121a942656194a9649854)) = box36647_13_gram413_run8 := by decide +kernel

private def box36647_13_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram413_run8.bind (run row36647Orientation.signs 8 0x85a9429692546152a9614296925421544296925481a942969254a0626152))).map Grid.toRows)
private def box36647_13_gram413_run16 : Option (Grid 11) := box36647_13_gram413_run16Rows.map Grid.ofRows
private theorem box36647_13_gram413_run16_eq : (box36647_13_gram413_run8.bind (run row36647Orientation.signs 8 0x85a9429692546152a9614296925421544296925481a942969254a0626152)) = box36647_13_gram413_run16 := by decide +kernel

private def box36647_13_gram413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram413_run16.bind (run row36647Orientation.signs 7 0x85a9429692546152a96142969254))).map Grid.toRows)
private def box36647_13_gram413_run24 : Option (Grid 11) := box36647_13_gram413_run24Rows.map Grid.ofRows
private theorem box36647_13_gram413_run24_eq : (box36647_13_gram413_run16.bind (run row36647Orientation.signs 7 0x85a9429692546152a96142969254)) = box36647_13_gram413_run24 := by decide +kernel

private theorem box36647_13_gram413_run : box36647_13_gram412_left.bind (run row36647Orientation.signs 31 0x85a9429692546152a9614296925421544296925481a942969254a06261526052a961425121a942656194a9649854915485a642a6a4967496a46586949564) = box36647_13_gram413_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x85a9429692546152a9614296925421544296925481a942969254a06261526052a961425121a942656194a9649854915485a642a6a4967496a46586949564 box36647_13_gram413_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x85a9429692546152a9614296925421544296925481a942969254a06261526052a961425121a942656194a9649854 box36647_13_gram413_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x85a9429692546152a9614296925421544296925481a942969254a0626152 box36647_13_gram413_run16_eq (box36647_13_gram413_run24_eq)))

private def box36647_13_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram413_run24 0 0 4 5 (45513267984445) false).map Grid.toRows)
private def box36647_13_gram413_left : Option (Grid 11) := box36647_13_gram413_leftRows.map Grid.ofRows
private theorem box36647_13_gram413_left_eq : splitChild? row36647Orientation.signs box36647_13_gram413_run24 0 0 4 5 (45513267984445) false = box36647_13_gram413_left := by decide +kernel

private def box36647_13_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram413_run24 0 0 4 5 (45513267984445) true).map Grid.toRows)
private def box36647_13_gram413_right : Option (Grid 11) := box36647_13_gram413_rightRows.map Grid.ofRows
private theorem box36647_13_gram413_right_eq : splitChild? row36647Orientation.signs box36647_13_gram413_run24 0 0 4 5 (45513267984445) true = box36647_13_gram413_right := by decide +kernel

private def box36647_13_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram413_left.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854956261526052a96150614051502185a9a1659854925491546154215485a982a9a46542656194956463549154a9614251))).map Grid.toRows)
private def box36647_13_gram414_run0 : Option (Grid 11) := box36647_13_gram414_run0Rows.map Grid.ofRows
private theorem box36647_13_gram414_run0_eq : (box36647_13_gram413_left.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854956261526052a96150614051502185a9a1659854925491546154215485a982a9a46542656194956463549154a9614251)) = box36647_13_gram414_run0 := by decide +kernel

private def box36647_13_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram414_run0.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854956261526052a96150614051502185a9a1659854925491546154215485a982a9))).map Grid.toRows)
private def box36647_13_gram414_run8 : Option (Grid 11) := box36647_13_gram414_run8Rows.map Grid.ofRows
private theorem box36647_13_gram414_run8_eq : (box36647_13_gram414_run0.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854956261526052a96150614051502185a9a1659854925491546154215485a982a9)) = box36647_13_gram414_run8 := by decide +kernel

private def box36647_13_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram414_run8.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854956261526052a96150614051502185a9))).map Grid.toRows)
private def box36647_13_gram414_run16 : Option (Grid 11) := box36647_13_gram414_run16Rows.map Grid.ofRows
private theorem box36647_13_gram414_run16_eq : (box36647_13_gram414_run8.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854956261526052a96150614051502185a9)) = box36647_13_gram414_run16 := by decide +kernel

private def box36647_13_gram414_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram414_run16.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854))).map Grid.toRows)
private def box36647_13_gram414_run24 : Option (Grid 11) := box36647_13_gram414_run24Rows.map Grid.ofRows
private theorem box36647_13_gram414_run24_eq : (box36647_13_gram414_run16.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854)) = box36647_13_gram414_run24 := by decide +kernel

private def box36647_13_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram414_run24.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361))).map Grid.toRows)
private def box36647_13_gram414_run32 : Option (Grid 11) := box36647_13_gram414_run32Rows.map Grid.ofRows
private theorem box36647_13_gram414_run32_eq : (box36647_13_gram414_run24.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361)) = box36647_13_gram414_run32 := by decide +kernel

private def box36647_13_gram414_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram414_run32.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854))).map Grid.toRows)
private def box36647_13_gram414_run40 : Option (Grid 11) := box36647_13_gram414_run40Rows.map Grid.ofRows
private theorem box36647_13_gram414_run40_eq : (box36647_13_gram414_run32.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854)) = box36647_13_gram414_run40 := by decide +kernel

private def box36647_13_gram414_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram414_run40.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051))).map Grid.toRows)
private def box36647_13_gram414_run48 : Option (Grid 11) := box36647_13_gram414_run48Rows.map Grid.ofRows
private theorem box36647_13_gram414_run48_eq : (box36647_13_gram414_run40.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a840858054438250424081a0614051)) = box36647_13_gram414_run48 := by decide +kernel

private def box36647_13_gram414_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram414_run48.bind (run row36647Orientation.signs 7 0x60a5a0836052a342504250413240))).map Grid.toRows)
private def box36647_13_gram414_run56 : Option (Grid 11) := box36647_13_gram414_run56Rows.map Grid.ofRows
private theorem box36647_13_gram414_run56_eq : (box36647_13_gram414_run48.bind (run row36647Orientation.signs 7 0x60a5a0836052a342504250413240)) = box36647_13_gram414_run56 := by decide +kernel

private theorem box36647_13_gram414_run : box36647_13_gram413_left.bind (run row36647Orientation.signs 63 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854956261526052a96150614051502185a9a1659854925491546154215485a982a9a46542656194956463549154a9614251) = box36647_13_gram414_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854956261526052a96150614051502185a9a1659854925491546154215485a982a9a46542656194956463549154a9614251 box36647_13_gram414_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854956261526052a96150614051502185a9a1659854925491546154215485a982a9 box36647_13_gram414_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854956261526052a96150614051502185a9 box36647_13_gram414_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854 box36647_13_gram414_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361 box36647_13_gram414_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854 box36647_13_gram414_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x60a5a0836052a34250425041324040a840858054438250424081a0614051 box36647_13_gram414_run48_eq (box36647_13_gram414_run56_eq)))))))

def box36647_13_gram414 : Tree 11 := .close 63 0x60a5a0836052a34250425041324040a840858054438250424081a0614051821085a982a943a84296927676859854865492548154805486726052a961a361506140518041312085a94296a1659854956261526052a96150614051502185a9a1659854925491546154215485a982a9a46542656194956463549154a9614251
private theorem box36647_13_gram414_checked : box36647_13_gram414.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram413_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram414_run (by decide +kernel)

private def box36647_13_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram413_right.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854765492549154815421546152a9614051502185a9749642969276a46574656194956498547654925491542154a9614251))).map Grid.toRows)
private def box36647_13_gram415_run0 : Option (Grid 11) := box36647_13_gram415_run0Rows.map Grid.ofRows
private theorem box36647_13_gram415_run0_eq : (box36647_13_gram413_right.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854765492549154815421546152a9614051502185a9749642969276a46574656194956498547654925491542154a9614251)) = box36647_13_gram415_run0 := by decide +kernel

private def box36647_13_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram415_run0.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854765492549154815421546152a9614051502185a9749642969276a46574656194))).map Grid.toRows)
private def box36647_13_gram415_run8 : Option (Grid 11) := box36647_13_gram415_run8Rows.map Grid.ofRows
private theorem box36647_13_gram415_run8_eq : (box36647_13_gram415_run0.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854765492549154815421546152a9614051502185a9749642969276a46574656194)) = box36647_13_gram415_run8 := by decide +kernel

private def box36647_13_gram415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram415_run8.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854765492549154815421546152a9614051))).map Grid.toRows)
private def box36647_13_gram415_run16 : Option (Grid 11) := box36647_13_gram415_run16Rows.map Grid.ofRows
private theorem box36647_13_gram415_run16_eq : (box36647_13_gram415_run8.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854765492549154815421546152a9614051)) = box36647_13_gram415_run16 := by decide +kernel

private def box36647_13_gram415_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram415_run16.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854))).map Grid.toRows)
private def box36647_13_gram415_run24 : Option (Grid 11) := box36647_13_gram415_run24Rows.map Grid.ofRows
private theorem box36647_13_gram415_run24_eq : (box36647_13_gram415_run16.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854)) = box36647_13_gram415_run24 := by decide +kernel

private def box36647_13_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram415_run24.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a9615061))).map Grid.toRows)
private def box36647_13_gram415_run32 : Option (Grid 11) := box36647_13_gram415_run32Rows.map Grid.ofRows
private theorem box36647_13_gram415_run32_eq : (box36647_13_gram415_run24.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a9615061)) = box36647_13_gram415_run32 := by decide +kernel

private def box36647_13_gram415_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram415_run32.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154))).map Grid.toRows)
private def box36647_13_gram415_run40 : Option (Grid 11) := box36647_13_gram415_run40Rows.map Grid.ofRows
private theorem box36647_13_gram415_run40_eq : (box36647_13_gram415_run32.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154)) = box36647_13_gram415_run40 := by decide +kernel

private def box36647_13_gram415_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram415_run40.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276))).map Grid.toRows)
private def box36647_13_gram415_run48 : Option (Grid 11) := box36647_13_gram415_run48Rows.map Grid.ofRows
private theorem box36647_13_gram415_run48_eq : (box36647_13_gram415_run40.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276)) = box36647_13_gram415_run48 := by decide +kernel

private def box36647_13_gram415_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram415_run48.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a9614051))).map Grid.toRows)
private def box36647_13_gram415_run56 : Option (Grid 11) := box36647_13_gram415_run56Rows.map Grid.ofRows
private theorem box36647_13_gram415_run56_eq : (box36647_13_gram415_run48.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a9614051)) = box36647_13_gram415_run56 := by decide +kernel

private def box36647_13_gram415_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram415_run56.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a8429692764085985476549254))).map Grid.toRows)
private def box36647_13_gram415_run64 : Option (Grid 11) := box36647_13_gram415_run64Rows.map Grid.ofRows
private theorem box36647_13_gram415_run64_eq : (box36647_13_gram415_run56.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a8429692764085985476549254)) = box36647_13_gram415_run64 := by decide +kernel

private def box36647_13_gram415_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram415_run64.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a9))).map Grid.toRows)
private def box36647_13_gram415_run72 : Option (Grid 11) := box36647_13_gram415_run72Rows.map Grid.ofRows
private theorem box36647_13_gram415_run72_eq : (box36647_13_gram415_run64.bind (run row36647Orientation.signs 8 0x542050a640a660a54085a08350826052a3425042504132803240821085a9)) = box36647_13_gram415_run72 := by decide +kernel

private def box36647_13_gram415_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram415_run72.bind (run row36647Orientation.signs 7 0x542050a640a660a54085a0835082))).map Grid.toRows)
private def box36647_13_gram415_run80 : Option (Grid 11) := box36647_13_gram415_run80Rows.map Grid.ofRows
private theorem box36647_13_gram415_run80_eq : (box36647_13_gram415_run72.bind (run row36647Orientation.signs 7 0x542050a640a660a54085a0835082)) = box36647_13_gram415_run80 := by decide +kernel

private theorem box36647_13_gram415_run : box36647_13_gram413_right.bind (run row36647Orientation.signs 87 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854765492549154815421546152a9614051502185a9749642969276a46574656194956498547654925491542154a9614251) = box36647_13_gram415_run80 :=
  run_from_eq row36647Orientation.signs 8 79 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854765492549154815421546152a9614051502185a9749642969276a46574656194956498547654925491542154a9614251 box36647_13_gram415_run0_eq (run_from_eq row36647Orientation.signs 8 71 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854765492549154815421546152a9614051502185a9749642969276a46574656194 box36647_13_gram415_run8_eq (run_from_eq row36647Orientation.signs 8 63 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854765492549154815421546152a9614051 box36647_13_gram415_run16_eq (run_from_eq row36647Orientation.signs 8 55 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854 box36647_13_gram415_run24_eq (run_from_eq row36647Orientation.signs 8 47 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a9615061 box36647_13_gram415_run32_eq (run_from_eq row36647Orientation.signs 8 39 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154 box36647_13_gram415_run40_eq (run_from_eq row36647Orientation.signs 8 31 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276 box36647_13_gram415_run48_eq (run_from_eq row36647Orientation.signs 8 23 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a9614051 box36647_13_gram415_run56_eq (run_from_eq row36647Orientation.signs 8 15 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a8429692764085985476549254 box36647_13_gram415_run64_eq (run_from_eq row36647Orientation.signs 8 7 0x542050a640a660a54085a08350826052a3425042504132803240821085a9 box36647_13_gram415_run72_eq (box36647_13_gram415_run80_eq))))))))))

def box36647_13_gram415 : Tree 11 := .close 87 0x542050a640a660a54085a08350826052a3425042504132803240821085a982a943a842969276408598547654925481548054a392938295624081a961405150213270821085a982a9749642969276a1659854765492549154815461542154805495627062615260524081a961506140518041502185a97496429692769854765492549154815421546152a9614051502185a9749642969276a46574656194956498547654925491542154a9614251
private theorem box36647_13_gram415_checked : box36647_13_gram415.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram413_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram415_run (by decide +kernel)

def box36647_13_gram413 : Tree 11 := .split 31 0x85a9429692546152a9614296925421544296925481a942969254a06261526052a961425121a942656194a9649854915485a642a6a4967496a46586949564 4 5 (45513267984445) box36647_13_gram414 box36647_13_gram415
private theorem box36647_13_gram413_checked : box36647_13_gram413.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram412_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram413_run box36647_13_gram413_left_eq box36647_13_gram413_right_eq box36647_13_gram414_checked box36647_13_gram415_checked

private def box36647_13_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram412_right.bind (run row36647Orientation.signs 8 0x21a0a120a083a342804143a8a342a361a0614051312043a8a36150613270312081a9a165706261526052a961506121656154615291542154a062a4526052425121a6a4654265619498649564))).map Grid.toRows)
private def box36647_13_gram416_run0 : Option (Grid 11) := box36647_13_gram416_run0Rows.map Grid.ofRows
private theorem box36647_13_gram416_run0_eq : (box36647_13_gram412_right.bind (run row36647Orientation.signs 8 0x21a0a120a083a342804143a8a342a361a0614051312043a8a36150613270312081a9a165706261526052a961506121656154615291542154a062a4526052425121a6a4654265619498649564)) = box36647_13_gram416_run0 := by decide +kernel

private def box36647_13_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram416_run0.bind (run row36647Orientation.signs 8 0x21a0a120a083a342804143a8a342a361a0614051312043a8a36150613270312081a9a165706261526052a961506121656154615291542154a062a452))).map Grid.toRows)
private def box36647_13_gram416_run8 : Option (Grid 11) := box36647_13_gram416_run8Rows.map Grid.ofRows
private theorem box36647_13_gram416_run8_eq : (box36647_13_gram416_run0.bind (run row36647Orientation.signs 8 0x21a0a120a083a342804143a8a342a361a0614051312043a8a36150613270312081a9a165706261526052a961506121656154615291542154a062a452)) = box36647_13_gram416_run8 := by decide +kernel

private def box36647_13_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram416_run8.bind (run row36647Orientation.signs 8 0x21a0a120a083a342804143a8a342a361a0614051312043a8a36150613270312081a9a165706261526052a961))).map Grid.toRows)
private def box36647_13_gram416_run16 : Option (Grid 11) := box36647_13_gram416_run16Rows.map Grid.ofRows
private theorem box36647_13_gram416_run16_eq : (box36647_13_gram416_run8.bind (run row36647Orientation.signs 8 0x21a0a120a083a342804143a8a342a361a0614051312043a8a36150613270312081a9a165706261526052a961)) = box36647_13_gram416_run16 := by decide +kernel

private def box36647_13_gram416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram416_run16.bind (run row36647Orientation.signs 8 0x21a0a120a083a342804143a8a342a361a0614051312043a8a3615061))).map Grid.toRows)
private def box36647_13_gram416_run24 : Option (Grid 11) := box36647_13_gram416_run24Rows.map Grid.ofRows
private theorem box36647_13_gram416_run24_eq : (box36647_13_gram416_run16.bind (run row36647Orientation.signs 8 0x21a0a120a083a342804143a8a342a361a0614051312043a8a3615061)) = box36647_13_gram416_run24 := by decide +kernel

private def box36647_13_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram416_run24.bind (run row36647Orientation.signs 6 0x21a0a120a083a342804143a8))).map Grid.toRows)
private def box36647_13_gram416_run32 : Option (Grid 11) := box36647_13_gram416_run32Rows.map Grid.ofRows
private theorem box36647_13_gram416_run32_eq : (box36647_13_gram416_run24.bind (run row36647Orientation.signs 6 0x21a0a120a083a342804143a8)) = box36647_13_gram416_run32 := by decide +kernel

private theorem box36647_13_gram416_run : box36647_13_gram412_right.bind (run row36647Orientation.signs 38 0x21a0a120a083a342804143a8a342a361a0614051312043a8a36150613270312081a9a165706261526052a961506121656154615291542154a062a4526052425121a6a4654265619498649564) = box36647_13_gram416_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x21a0a120a083a342804143a8a342a361a0614051312043a8a36150613270312081a9a165706261526052a961506121656154615291542154a062a4526052425121a6a4654265619498649564 box36647_13_gram416_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x21a0a120a083a342804143a8a342a361a0614051312043a8a36150613270312081a9a165706261526052a961506121656154615291542154a062a452 box36647_13_gram416_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x21a0a120a083a342804143a8a342a361a0614051312043a8a36150613270312081a9a165706261526052a961 box36647_13_gram416_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x21a0a120a083a342804143a8a342a361a0614051312043a8a3615061 box36647_13_gram416_run24_eq (box36647_13_gram416_run32_eq))))

def box36647_13_gram416 : Tree 11 := .close 38 0x21a0a120a083a342804143a8a342a361a0614051312043a8a36150613270312081a9a165706261526052a961506121656154615291542154a062a4526052425121a6a4654265619498649564
private theorem box36647_13_gram416_checked : box36647_13_gram416.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram412_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram416_run (by decide +kernel)

def box36647_13_gram412 : Tree 11 := .split 8 0x915482a642a69276a265956463547652 4 6 (-187858038704700) box36647_13_gram413 box36647_13_gram416
private theorem box36647_13_gram412_checked : box36647_13_gram412.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram402_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram412_run box36647_13_gram412_left_eq box36647_13_gram412_right_eq box36647_13_gram413_checked box36647_13_gram416_checked

def box36647_13_gram402 : Tree 11 := .split 0 0x0 5 6 (138346814106349) box36647_13_gram403 box36647_13_gram412
theorem box36647_13_gram402_checked : box36647_13_gram402.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram386_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram402_run box36647_13_gram402_left_eq box36647_13_gram402_right_eq box36647_13_gram403_checked box36647_13_gram412_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
