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
private def box17503_12_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1582_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_12_gram1612_run0 : Option (Grid 11) := box17503_12_gram1612_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1612_run0_eq : (box17503_12_gram1582_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_12_gram1612_run0 := by decide +kernel

private theorem box17503_12_gram1612_run : box17503_12_gram1582_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_12_gram1612_run0 :=
  box17503_12_gram1612_run0_eq

private def box17503_12_gram1612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1612_run0 0 0 1 10 (125243122861795) false).map Grid.toRows)
private def box17503_12_gram1612_left : Option (Grid 11) := box17503_12_gram1612_leftRows.map Grid.ofRows
private theorem box17503_12_gram1612_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1612_run0 0 0 1 10 (125243122861795) false = box17503_12_gram1612_left := by decide +kernel

private def box17503_12_gram1612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1612_run0 0 0 1 10 (125243122861795) true).map Grid.toRows)
private def box17503_12_gram1612_right : Option (Grid 11) := box17503_12_gram1612_rightRows.map Grid.ofRows
private theorem box17503_12_gram1612_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1612_run0 0 0 1 10 (125243122861795) true = box17503_12_gram1612_right := by decide +kernel

private theorem box17503_12_gram1613_run : box17503_12_gram1612_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1612_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1612_left

private def box17503_12_gram1613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1612_left 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1613_left : Option (Grid 11) := box17503_12_gram1613_leftRows.map Grid.ofRows
private theorem box17503_12_gram1613_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1612_left 0 0 1 8 (127412003606019) false = box17503_12_gram1613_left := by decide +kernel

private def box17503_12_gram1613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1612_left 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1613_right : Option (Grid 11) := box17503_12_gram1613_rightRows.map Grid.ofRows
private theorem box17503_12_gram1613_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1612_left 0 0 1 8 (127412003606019) true = box17503_12_gram1613_right := by decide +kernel

private def box17503_12_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1613_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_12_gram1614_run0 : Option (Grid 11) := box17503_12_gram1614_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1614_run0_eq : (box17503_12_gram1613_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_12_gram1614_run0 := by decide +kernel

private theorem box17503_12_gram1614_run : box17503_12_gram1613_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_12_gram1614_run0 :=
  box17503_12_gram1614_run0_eq

def box17503_12_gram1614 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_12_gram1614_checked : box17503_12_gram1614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1613_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1614_run (by decide +kernel)

private def box17503_12_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1613_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_12_gram1615_run0 : Option (Grid 11) := box17503_12_gram1615_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1615_run0_eq : (box17503_12_gram1613_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_12_gram1615_run0 := by decide +kernel

private theorem box17503_12_gram1615_run : box17503_12_gram1613_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_12_gram1615_run0 :=
  box17503_12_gram1615_run0_eq

private def box17503_12_gram1615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1615_run0 0 0 8 10 (-13398837472053) false).map Grid.toRows)
private def box17503_12_gram1615_left : Option (Grid 11) := box17503_12_gram1615_leftRows.map Grid.ofRows
private theorem box17503_12_gram1615_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1615_run0 0 0 8 10 (-13398837472053) false = box17503_12_gram1615_left := by decide +kernel

private def box17503_12_gram1615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1615_run0 0 0 8 10 (-13398837472053) true).map Grid.toRows)
private def box17503_12_gram1615_right : Option (Grid 11) := box17503_12_gram1615_rightRows.map Grid.ofRows
private theorem box17503_12_gram1615_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1615_run0 0 0 8 10 (-13398837472053) true = box17503_12_gram1615_right := by decide +kernel

private def box17503_12_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1615_left.bind (run row17503Orientation.signs 2 0x87a3a381))).map Grid.toRows)
private def box17503_12_gram1616_run0 : Option (Grid 11) := box17503_12_gram1616_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1616_run0_eq : (box17503_12_gram1615_left.bind (run row17503Orientation.signs 2 0x87a3a381)) = box17503_12_gram1616_run0 := by decide +kernel

private theorem box17503_12_gram1616_run : box17503_12_gram1615_left.bind (run row17503Orientation.signs 2 0x87a3a381) = box17503_12_gram1616_run0 :=
  box17503_12_gram1616_run0_eq

private def box17503_12_gram1616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1616_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1616_left : Option (Grid 11) := box17503_12_gram1616_leftRows.map Grid.ofRows
private theorem box17503_12_gram1616_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1616_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1616_left := by decide +kernel

private def box17503_12_gram1616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1616_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1616_right : Option (Grid 11) := box17503_12_gram1616_rightRows.map Grid.ofRows
private theorem box17503_12_gram1616_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1616_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1616_right := by decide +kernel

private def box17503_12_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1616_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_12_gram1617_run0 : Option (Grid 11) := box17503_12_gram1617_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1617_run0_eq : (box17503_12_gram1616_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_12_gram1617_run0 := by decide +kernel

private theorem box17503_12_gram1617_run : box17503_12_gram1616_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_12_gram1617_run0 :=
  box17503_12_gram1617_run0_eq

def box17503_12_gram1617 : Tree 11 := .close 1 0x87a1
private theorem box17503_12_gram1617_checked : box17503_12_gram1617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1616_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1617_run (by decide +kernel)

private def box17503_12_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1616_right.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_12_gram1618_run0 : Option (Grid 11) := box17503_12_gram1618_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1618_run0_eq : (box17503_12_gram1616_right.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_12_gram1618_run0 := by decide +kernel

private theorem box17503_12_gram1618_run : box17503_12_gram1616_right.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_12_gram1618_run0 :=
  box17503_12_gram1618_run0_eq

def box17503_12_gram1618 : Tree 11 := .close 2 0x817387a1
private theorem box17503_12_gram1618_checked : box17503_12_gram1618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1616_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1618_run (by decide +kernel)

def box17503_12_gram1616 : Tree 11 := .split 2 0x87a3a381 1 10 (112815980040712) box17503_12_gram1617 box17503_12_gram1618
private theorem box17503_12_gram1616_checked : box17503_12_gram1616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1615_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1616_run box17503_12_gram1616_left_eq box17503_12_gram1616_right_eq box17503_12_gram1617_checked box17503_12_gram1618_checked

private def box17503_12_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1615_right.bind (run row17503Orientation.signs 5 0x807387a187a3a381a380))).map Grid.toRows)
private def box17503_12_gram1619_run0 : Option (Grid 11) := box17503_12_gram1619_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1619_run0_eq : (box17503_12_gram1615_right.bind (run row17503Orientation.signs 5 0x807387a187a3a381a380)) = box17503_12_gram1619_run0 := by decide +kernel

private theorem box17503_12_gram1619_run : box17503_12_gram1615_right.bind (run row17503Orientation.signs 5 0x807387a187a3a381a380) = box17503_12_gram1619_run0 :=
  box17503_12_gram1619_run0_eq

def box17503_12_gram1619 : Tree 11 := .close 5 0x807387a187a3a381a380
private theorem box17503_12_gram1619_checked : box17503_12_gram1619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1615_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1619_run (by decide +kernel)

def box17503_12_gram1615 : Tree 11 := .split 2 0xa0818031 8 10 (-13398837472053) box17503_12_gram1616 box17503_12_gram1619
private theorem box17503_12_gram1615_checked : box17503_12_gram1615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1613_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1615_run box17503_12_gram1615_left_eq box17503_12_gram1615_right_eq box17503_12_gram1616_checked box17503_12_gram1619_checked

def box17503_12_gram1613 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram1614 box17503_12_gram1615
private theorem box17503_12_gram1613_checked : box17503_12_gram1613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1612_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1613_run box17503_12_gram1613_left_eq box17503_12_gram1613_right_eq box17503_12_gram1614_checked box17503_12_gram1615_checked

private def box17503_12_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1612_right.bind (run row17503Orientation.signs 4 0x918484a140a1a041))).map Grid.toRows)
private def box17503_12_gram1620_run0 : Option (Grid 11) := box17503_12_gram1620_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1620_run0_eq : (box17503_12_gram1612_right.bind (run row17503Orientation.signs 4 0x918484a140a1a041)) = box17503_12_gram1620_run0 := by decide +kernel

private theorem box17503_12_gram1620_run : box17503_12_gram1612_right.bind (run row17503Orientation.signs 4 0x918484a140a1a041) = box17503_12_gram1620_run0 :=
  box17503_12_gram1620_run0_eq

private def box17503_12_gram1620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1620_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1620_left : Option (Grid 11) := box17503_12_gram1620_leftRows.map Grid.ofRows
private theorem box17503_12_gram1620_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1620_run0 0 0 1 8 (127412003606019) false = box17503_12_gram1620_left := by decide +kernel

private def box17503_12_gram1620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1620_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1620_right : Option (Grid 11) := box17503_12_gram1620_rightRows.map Grid.ofRows
private theorem box17503_12_gram1620_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1620_run0 0 0 1 8 (127412003606019) true = box17503_12_gram1620_right := by decide +kernel

private def box17503_12_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1620_left.bind (run row17503Orientation.signs 8 0x90626032923190313210219321303210938121a091a4a981a081))).map Grid.toRows)
private def box17503_12_gram1621_run0 : Option (Grid 11) := box17503_12_gram1621_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1621_run0_eq : (box17503_12_gram1620_left.bind (run row17503Orientation.signs 8 0x90626032923190313210219321303210938121a091a4a981a081)) = box17503_12_gram1621_run0 := by decide +kernel

private def box17503_12_gram1621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1621_run0.bind (run row17503Orientation.signs 5 0x90626032923190313210))).map Grid.toRows)
private def box17503_12_gram1621_run8 : Option (Grid 11) := box17503_12_gram1621_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1621_run8_eq : (box17503_12_gram1621_run0.bind (run row17503Orientation.signs 5 0x90626032923190313210)) = box17503_12_gram1621_run8 := by decide +kernel

private theorem box17503_12_gram1621_run : box17503_12_gram1620_left.bind (run row17503Orientation.signs 13 0x90626032923190313210219321303210938121a091a4a981a081) = box17503_12_gram1621_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90626032923190313210219321303210938121a091a4a981a081 box17503_12_gram1621_run0_eq (box17503_12_gram1621_run8_eq)

def box17503_12_gram1621 : Tree 11 := .close 13 0x90626032923190313210219321303210938121a091a4a981a081
private theorem box17503_12_gram1621_checked : box17503_12_gram1621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1620_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1621_run (by decide +kernel)

private def box17503_12_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1620_right.bind (run row17503Orientation.signs 8 0x9381918484a0408184a0a08140818031))).map Grid.toRows)
private def box17503_12_gram1622_run0 : Option (Grid 11) := box17503_12_gram1622_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1622_run0_eq : (box17503_12_gram1620_right.bind (run row17503Orientation.signs 8 0x9381918484a0408184a0a08140818031)) = box17503_12_gram1622_run0 := by decide +kernel

private theorem box17503_12_gram1622_run : box17503_12_gram1620_right.bind (run row17503Orientation.signs 8 0x9381918484a0408184a0a08140818031) = box17503_12_gram1622_run0 :=
  box17503_12_gram1622_run0_eq

private def box17503_12_gram1622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1622_run0 0 0 8 10 (-13398837472053) false).map Grid.toRows)
private def box17503_12_gram1622_left : Option (Grid 11) := box17503_12_gram1622_leftRows.map Grid.ofRows
private theorem box17503_12_gram1622_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1622_run0 0 0 8 10 (-13398837472053) false = box17503_12_gram1622_left := by decide +kernel

private def box17503_12_gram1622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1622_run0 0 0 8 10 (-13398837472053) true).map Grid.toRows)
private def box17503_12_gram1622_right : Option (Grid 11) := box17503_12_gram1622_rightRows.map Grid.ofRows
private theorem box17503_12_gram1622_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1622_run0 0 0 8 10 (-13398837472053) true = box17503_12_gram1622_right := by decide +kernel

private def box17503_12_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1622_left.bind (run row17503Orientation.signs 2 0xa285a380))).map Grid.toRows)
private def box17503_12_gram1623_run0 : Option (Grid 11) := box17503_12_gram1623_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1623_run0_eq : (box17503_12_gram1622_left.bind (run row17503Orientation.signs 2 0xa285a380)) = box17503_12_gram1623_run0 := by decide +kernel

private theorem box17503_12_gram1623_run : box17503_12_gram1622_left.bind (run row17503Orientation.signs 2 0xa285a380) = box17503_12_gram1623_run0 :=
  box17503_12_gram1623_run0_eq

private def box17503_12_gram1623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1623_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1623_left : Option (Grid 11) := box17503_12_gram1623_leftRows.map Grid.ofRows
private theorem box17503_12_gram1623_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1623_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1623_left := by decide +kernel

private def box17503_12_gram1623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1623_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1623_right : Option (Grid 11) := box17503_12_gram1623_rightRows.map Grid.ofRows
private theorem box17503_12_gram1623_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1623_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1623_right := by decide +kernel

private def box17503_12_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1623_left.bind (run row17503Orientation.signs 8 0x976272919231972121303210219772969276918497819381923184a072302130321070a8a0879184718387a184a021a087a340a1a381a081))).map Grid.toRows)
private def box17503_12_gram1624_run0 : Option (Grid 11) := box17503_12_gram1624_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1624_run0_eq : (box17503_12_gram1623_left.bind (run row17503Orientation.signs 8 0x976272919231972121303210219772969276918497819381923184a072302130321070a8a0879184718387a184a021a087a340a1a381a081)) = box17503_12_gram1624_run0 := by decide +kernel

private def box17503_12_gram1624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1624_run0.bind (run row17503Orientation.signs 8 0x976272919231972121303210219772969276918497819381923184a072302130321070a8a0879184))).map Grid.toRows)
private def box17503_12_gram1624_run8 : Option (Grid 11) := box17503_12_gram1624_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1624_run8_eq : (box17503_12_gram1624_run0.bind (run row17503Orientation.signs 8 0x976272919231972121303210219772969276918497819381923184a072302130321070a8a0879184)) = box17503_12_gram1624_run8 := by decide +kernel

private def box17503_12_gram1624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1624_run8.bind (run row17503Orientation.signs 8 0x976272919231972121303210219772969276918497819381))).map Grid.toRows)
private def box17503_12_gram1624_run16 : Option (Grid 11) := box17503_12_gram1624_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1624_run16_eq : (box17503_12_gram1624_run8.bind (run row17503Orientation.signs 8 0x976272919231972121303210219772969276918497819381)) = box17503_12_gram1624_run16 := by decide +kernel

private def box17503_12_gram1624_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1624_run16.bind (run row17503Orientation.signs 4 0x9762729192319721))).map Grid.toRows)
private def box17503_12_gram1624_run24 : Option (Grid 11) := box17503_12_gram1624_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1624_run24_eq : (box17503_12_gram1624_run16.bind (run row17503Orientation.signs 4 0x9762729192319721)) = box17503_12_gram1624_run24 := by decide +kernel

private theorem box17503_12_gram1624_run : box17503_12_gram1623_left.bind (run row17503Orientation.signs 28 0x976272919231972121303210219772969276918497819381923184a072302130321070a8a0879184718387a184a021a087a340a1a381a081) = box17503_12_gram1624_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x976272919231972121303210219772969276918497819381923184a072302130321070a8a0879184718387a184a021a087a340a1a381a081 box17503_12_gram1624_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x976272919231972121303210219772969276918497819381923184a072302130321070a8a0879184 box17503_12_gram1624_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x976272919231972121303210219772969276918497819381 box17503_12_gram1624_run16_eq (box17503_12_gram1624_run24_eq)))

def box17503_12_gram1624 : Tree 11 := .close 28 0x976272919231972121303210219772969276918497819381923184a072302130321070a8a0879184718387a184a021a087a340a1a381a081
private theorem box17503_12_gram1624_checked : box17503_12_gram1624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1623_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1624_run (by decide +kernel)

private def box17503_12_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1623_right.bind (run row17503Orientation.signs 8 0x4298a285923182a0a28582a042a0a28582a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091844381a25184a051a851a440a1a041))).map Grid.toRows)
private def box17503_12_gram1625_run0 : Option (Grid 11) := box17503_12_gram1625_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1625_run0_eq : (box17503_12_gram1623_right.bind (run row17503Orientation.signs 8 0x4298a285923182a0a28582a042a0a28582a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091844381a25184a051a851a440a1a041)) = box17503_12_gram1625_run0 := by decide +kernel

private def box17503_12_gram1625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1625_run0.bind (run row17503Orientation.signs 8 0x4298a285923182a0a28582a042a0a28582a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1625_run8 : Option (Grid 11) := box17503_12_gram1625_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1625_run8_eq : (box17503_12_gram1625_run0.bind (run row17503Orientation.signs 8 0x4298a285923182a0a28582a042a0a28582a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_12_gram1625_run8 := by decide +kernel

private def box17503_12_gram1625_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1625_run8.bind (run row17503Orientation.signs 8 0x4298a285923182a0a28582a042a0a28582a032a8a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1625_run16 : Option (Grid 11) := box17503_12_gram1625_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1625_run16_eq : (box17503_12_gram1625_run8.bind (run row17503Orientation.signs 8 0x4298a285923182a0a28582a042a0a28582a032a8a28582a0a28582a0)) = box17503_12_gram1625_run16 := by decide +kernel

private def box17503_12_gram1625_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1625_run16.bind (run row17503Orientation.signs 6 0x4298a285923182a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1625_run24 : Option (Grid 11) := box17503_12_gram1625_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1625_run24_eq : (box17503_12_gram1625_run16.bind (run row17503Orientation.signs 6 0x4298a285923182a0a28582a0)) = box17503_12_gram1625_run24 := by decide +kernel

private theorem box17503_12_gram1625_run : box17503_12_gram1623_right.bind (run row17503Orientation.signs 30 0x4298a285923182a0a28582a042a0a28582a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091844381a25184a051a851a440a1a041) = box17503_12_gram1625_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x4298a285923182a0a28582a042a0a28582a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091844381a25184a051a851a440a1a041 box17503_12_gram1625_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x4298a285923182a0a28582a042a0a28582a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_12_gram1625_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x4298a285923182a0a28582a042a0a28582a032a8a28582a0a28582a0 box17503_12_gram1625_run16_eq (box17503_12_gram1625_run24_eq)))

private def box17503_12_gram1625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1625_run24 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1625_left : Option (Grid 11) := box17503_12_gram1625_leftRows.map Grid.ofRows
private theorem box17503_12_gram1625_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1625_run24 0 0 1 8 (139477666303064) false = box17503_12_gram1625_left := by decide +kernel

private def box17503_12_gram1625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1625_run24 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1625_right : Option (Grid 11) := box17503_12_gram1625_rightRows.map Grid.ofRows
private theorem box17503_12_gram1625_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1625_run24 0 0 1 8 (139477666303064) true = box17503_12_gram1625_right := by decide +kernel

private def box17503_12_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1625_left.bind (run row17503Orientation.signs 8 0x80949062603292319031403184a032a0a3804381a0818031))).map Grid.toRows)
private def box17503_12_gram1626_run0 : Option (Grid 11) := box17503_12_gram1626_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1626_run0_eq : (box17503_12_gram1625_left.bind (run row17503Orientation.signs 8 0x80949062603292319031403184a032a0a3804381a0818031)) = box17503_12_gram1626_run0 := by decide +kernel

private def box17503_12_gram1626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1626_run0.bind (run row17503Orientation.signs 4 0x8094906260329231))).map Grid.toRows)
private def box17503_12_gram1626_run8 : Option (Grid 11) := box17503_12_gram1626_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1626_run8_eq : (box17503_12_gram1626_run0.bind (run row17503Orientation.signs 4 0x8094906260329231)) = box17503_12_gram1626_run8 := by decide +kernel

private theorem box17503_12_gram1626_run : box17503_12_gram1625_left.bind (run row17503Orientation.signs 12 0x80949062603292319031403184a032a0a3804381a0818031) = box17503_12_gram1626_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x80949062603292319031403184a032a0a3804381a0818031 box17503_12_gram1626_run0_eq (box17503_12_gram1626_run8_eq)

def box17503_12_gram1626 : Tree 11 := .close 12 0x80949062603292319031403184a032a0a3804381a0818031
private theorem box17503_12_gram1626_checked : box17503_12_gram1626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1625_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1626_run (by decide +kernel)

private def box17503_12_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1625_right.bind (run row17503Orientation.signs 8 0x90626032903193212130321021a4918442934381923184a0324021304298a28593814381a0814081803182a042a03240))).map Grid.toRows)
private def box17503_12_gram1627_run0 : Option (Grid 11) := box17503_12_gram1627_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1627_run0_eq : (box17503_12_gram1625_right.bind (run row17503Orientation.signs 8 0x90626032903193212130321021a4918442934381923184a0324021304298a28593814381a0814081803182a042a03240)) = box17503_12_gram1627_run0 := by decide +kernel

private def box17503_12_gram1627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1627_run0.bind (run row17503Orientation.signs 8 0x90626032903193212130321021a4918442934381923184a0324021304298a285))).map Grid.toRows)
private def box17503_12_gram1627_run8 : Option (Grid 11) := box17503_12_gram1627_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1627_run8_eq : (box17503_12_gram1627_run0.bind (run row17503Orientation.signs 8 0x90626032903193212130321021a4918442934381923184a0324021304298a285)) = box17503_12_gram1627_run8 := by decide +kernel

private def box17503_12_gram1627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1627_run8.bind (run row17503Orientation.signs 8 0x90626032903193212130321021a49184))).map Grid.toRows)
private def box17503_12_gram1627_run16 : Option (Grid 11) := box17503_12_gram1627_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1627_run16_eq : (box17503_12_gram1627_run8.bind (run row17503Orientation.signs 8 0x90626032903193212130321021a49184)) = box17503_12_gram1627_run16 := by decide +kernel

private theorem box17503_12_gram1627_run : box17503_12_gram1625_right.bind (run row17503Orientation.signs 24 0x90626032903193212130321021a4918442934381923184a0324021304298a28593814381a0814081803182a042a03240) = box17503_12_gram1627_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90626032903193212130321021a4918442934381923184a0324021304298a28593814381a0814081803182a042a03240 box17503_12_gram1627_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90626032903193212130321021a4918442934381923184a0324021304298a285 box17503_12_gram1627_run8_eq (box17503_12_gram1627_run16_eq))

def box17503_12_gram1627 : Tree 11 := .close 24 0x90626032903193212130321021a4918442934381923184a0324021304298a28593814381a0814081803182a042a03240
private theorem box17503_12_gram1627_checked : box17503_12_gram1627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1625_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1627_run (by decide +kernel)

def box17503_12_gram1625 : Tree 11 := .split 30 0x4298a285923182a0a28582a042a0a28582a032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091844381a25184a051a851a440a1a041 1 8 (139477666303064) box17503_12_gram1626 box17503_12_gram1627
private theorem box17503_12_gram1625_checked : box17503_12_gram1625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1623_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1625_run box17503_12_gram1625_left_eq box17503_12_gram1625_right_eq box17503_12_gram1626_checked box17503_12_gram1627_checked

def box17503_12_gram1623 : Tree 11 := .split 2 0xa285a380 1 10 (137670265682877) box17503_12_gram1624 box17503_12_gram1625
private theorem box17503_12_gram1623_checked : box17503_12_gram1623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1622_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1623_run box17503_12_gram1623_left_eq box17503_12_gram1623_right_eq box17503_12_gram1624_checked box17503_12_gram1625_checked

private def box17503_12_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1622_right.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104031213043103210438184a040312130431032104381403184a021a050a8a2854381a081408184a0a380))).map Grid.toRows)
private def box17503_12_gram1628_run0 : Option (Grid 11) := box17503_12_gram1628_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1628_run0_eq : (box17503_12_gram1622_right.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104031213043103210438184a040312130431032104381403184a021a050a8a2854381a081408184a0a380)) = box17503_12_gram1628_run0 := by decide +kernel

private def box17503_12_gram1628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1628_run0.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104031213043103210438184a040312130431032104381403184a0))).map Grid.toRows)
private def box17503_12_gram1628_run8 : Option (Grid 11) := box17503_12_gram1628_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1628_run8_eq : (box17503_12_gram1628_run0.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104031213043103210438184a040312130431032104381403184a0)) = box17503_12_gram1628_run8 := by decide +kernel

private def box17503_12_gram1628_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1628_run8.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a021304310321040312130431032104381))).map Grid.toRows)
private def box17503_12_gram1628_run16 : Option (Grid 11) := box17503_12_gram1628_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1628_run16_eq : (box17503_12_gram1628_run8.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a021304310321040312130431032104381)) = box17503_12_gram1628_run16 := by decide +kernel

private def box17503_12_gram1628_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1628_run16.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a0))).map Grid.toRows)
private def box17503_12_gram1628_run24 : Option (Grid 11) := box17503_12_gram1628_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1628_run24_eq : (box17503_12_gram1628_run16.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a0)) = box17503_12_gram1628_run24 := by decide +kernel

private def box17503_12_gram1628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1628_run24.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381))).map Grid.toRows)
private def box17503_12_gram1628_run32 : Option (Grid 11) := box17503_12_gram1628_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1628_run32_eq : (box17503_12_gram1628_run24.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381)) = box17503_12_gram1628_run32 := by decide +kernel

private def box17503_12_gram1628_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1628_run32.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a021304310))).map Grid.toRows)
private def box17503_12_gram1628_run40 : Option (Grid 11) := box17503_12_gram1628_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1628_run40_eq : (box17503_12_gram1628_run32.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a021304310)) = box17503_12_gram1628_run40 := by decide +kernel

private def box17503_12_gram1628_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1628_run40.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a0))).map Grid.toRows)
private def box17503_12_gram1628_run48 : Option (Grid 11) := box17503_12_gram1628_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1628_run48_eq : (box17503_12_gram1628_run40.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0612043104381403184a0)) = box17503_12_gram1628_run48 := by decide +kernel

private def box17503_12_gram1628_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1628_run48.bind (run row17503Orientation.signs 4 0x4381403184a04310))).map Grid.toRows)
private def box17503_12_gram1628_run56 : Option (Grid 11) := box17503_12_gram1628_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1628_run56_eq : (box17503_12_gram1628_run48.bind (run row17503Orientation.signs 4 0x4381403184a04310)) = box17503_12_gram1628_run56 := by decide +kernel

private theorem box17503_12_gram1628_run : box17503_12_gram1622_right.bind (run row17503Orientation.signs 60 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104031213043103210438184a040312130431032104381403184a021a050a8a2854381a081408184a0a380) = box17503_12_gram1628_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104031213043103210438184a040312130431032104381403184a021a050a8a2854381a081408184a0a380 box17503_12_gram1628_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104031213043103210438184a040312130431032104381403184a0 box17503_12_gram1628_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a021304310321040312130431032104381 box17503_12_gram1628_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a0 box17503_12_gram1628_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381 box17503_12_gram1628_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a021304310 box17503_12_gram1628_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x4381403184a043104381403184a0612043104381403184a0 box17503_12_gram1628_run48_eq (box17503_12_gram1628_run56_eq)))))))

private def box17503_12_gram1628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1628_run56 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1628_left : Option (Grid 11) := box17503_12_gram1628_leftRows.map Grid.ofRows
private theorem box17503_12_gram1628_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1628_run56 0 0 1 10 (137670265682877) false = box17503_12_gram1628_left := by decide +kernel

private def box17503_12_gram1628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1628_run56 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1628_right : Option (Grid 11) := box17503_12_gram1628_rightRows.map Grid.ofRows
private theorem box17503_12_gram1628_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1628_run56 0 0 1 10 (137670265682877) true = box17503_12_gram1628_right := by decide +kernel

private def box17503_12_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1628_left.bind (run row17503Orientation.signs 8 0x9762978192317230213032107296918497837183708387a19381923184a021a0918487a3a381a081))).map Grid.toRows)
private def box17503_12_gram1629_run0 : Option (Grid 11) := box17503_12_gram1629_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1629_run0_eq : (box17503_12_gram1628_left.bind (run row17503Orientation.signs 8 0x9762978192317230213032107296918497837183708387a19381923184a021a0918487a3a381a081)) = box17503_12_gram1629_run0 := by decide +kernel

private def box17503_12_gram1629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1629_run0.bind (run row17503Orientation.signs 8 0x9762978192317230213032107296918497837183708387a1))).map Grid.toRows)
private def box17503_12_gram1629_run8 : Option (Grid 11) := box17503_12_gram1629_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1629_run8_eq : (box17503_12_gram1629_run0.bind (run row17503Orientation.signs 8 0x9762978192317230213032107296918497837183708387a1)) = box17503_12_gram1629_run8 := by decide +kernel

private def box17503_12_gram1629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1629_run8.bind (run row17503Orientation.signs 4 0x9762978192317230))).map Grid.toRows)
private def box17503_12_gram1629_run16 : Option (Grid 11) := box17503_12_gram1629_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1629_run16_eq : (box17503_12_gram1629_run8.bind (run row17503Orientation.signs 4 0x9762978192317230)) = box17503_12_gram1629_run16 := by decide +kernel

private theorem box17503_12_gram1629_run : box17503_12_gram1628_left.bind (run row17503Orientation.signs 20 0x9762978192317230213032107296918497837183708387a19381923184a021a0918487a3a381a081) = box17503_12_gram1629_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9762978192317230213032107296918497837183708387a19381923184a021a0918487a3a381a081 box17503_12_gram1629_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9762978192317230213032107296918497837183708387a1 box17503_12_gram1629_run8_eq (box17503_12_gram1629_run16_eq))

def box17503_12_gram1629 : Tree 11 := .close 20 0x9762978192317230213032107296918497837183708387a19381923184a021a0918487a3a381a081
private theorem box17503_12_gram1629_checked : box17503_12_gram1629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1628_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1629_run (by decide +kernel)

private def box17503_12_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1628_right.bind (run row17503Orientation.signs 8 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a064502130431032109184938143816571a251403184a054a021a021304310321075a851a851a4918487a3a3814381a041403184a021a04310))).map Grid.toRows)
private def box17503_12_gram1630_run0 : Option (Grid 11) := box17503_12_gram1630_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1630_run0_eq : (box17503_12_gram1628_right.bind (run row17503Orientation.signs 8 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a064502130431032109184938143816571a251403184a054a021a021304310321075a851a851a4918487a3a3814381a041403184a021a04310)) = box17503_12_gram1630_run0 := by decide +kernel

private def box17503_12_gram1630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1630_run0.bind (run row17503Orientation.signs 8 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a064502130431032109184938143816571a251403184a054a021a021304310321075a851a851a49184))).map Grid.toRows)
private def box17503_12_gram1630_run8 : Option (Grid 11) := box17503_12_gram1630_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1630_run8_eq : (box17503_12_gram1630_run0.bind (run row17503Orientation.signs 8 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a064502130431032109184938143816571a251403184a054a021a021304310321075a851a851a49184)) = box17503_12_gram1630_run8 := by decide +kernel

private def box17503_12_gram1630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1630_run8.bind (run row17503Orientation.signs 8 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a064502130431032109184938143816571a251403184a054a0))).map Grid.toRows)
private def box17503_12_gram1630_run16 : Option (Grid 11) := box17503_12_gram1630_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1630_run16_eq : (box17503_12_gram1630_run8.bind (run row17503Orientation.signs 8 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a064502130431032109184938143816571a251403184a054a0)) = box17503_12_gram1630_run16 := by decide +kernel

private def box17503_12_gram1630_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1630_run16.bind (run row17503Orientation.signs 8 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a06450213043103210))).map Grid.toRows)
private def box17503_12_gram1630_run24 : Option (Grid 11) := box17503_12_gram1630_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1630_run24_eq : (box17503_12_gram1630_run16.bind (run row17503Orientation.signs 8 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a06450213043103210)) = box17503_12_gram1630_run24 := by decide +kernel

private def box17503_12_gram1630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1630_run24.bind (run row17503Orientation.signs 8 0x809490629231403184a0324021304310321060a84298869491849381438142519231))).map Grid.toRows)
private def box17503_12_gram1630_run32 : Option (Grid 11) := box17503_12_gram1630_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1630_run32_eq : (box17503_12_gram1630_run24.bind (run row17503Orientation.signs 8 0x809490629231403184a0324021304310321060a84298869491849381438142519231)) = box17503_12_gram1630_run32 := by decide +kernel

private def box17503_12_gram1630_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1630_run32.bind (run row17503Orientation.signs 8 0x809490629231403184a03240213043103210))).map Grid.toRows)
private def box17503_12_gram1630_run40 : Option (Grid 11) := box17503_12_gram1630_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1630_run40_eq : (box17503_12_gram1630_run32.bind (run row17503Orientation.signs 8 0x809490629231403184a03240213043103210)) = box17503_12_gram1630_run40 := by decide +kernel

private def box17503_12_gram1630_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1630_run40.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_12_gram1630_run48 : Option (Grid 11) := box17503_12_gram1630_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1630_run48_eq : (box17503_12_gram1630_run40.bind (run row17503Orientation.signs 1 0x8094)) = box17503_12_gram1630_run48 := by decide +kernel

private theorem box17503_12_gram1630_run : box17503_12_gram1628_right.bind (run row17503Orientation.signs 49 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a064502130431032109184938143816571a251403184a054a021a021304310321075a851a851a4918487a3a3814381a041403184a021a04310) = box17503_12_gram1630_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a064502130431032109184938143816571a251403184a054a021a021304310321075a851a851a4918487a3a3814381a041403184a021a04310 box17503_12_gram1630_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a064502130431032109184938143816571a251403184a054a021a021304310321075a851a851a49184 box17503_12_gram1630_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a064502130431032109184938143816571a251403184a054a0 box17503_12_gram1630_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a06450213043103210 box17503_12_gram1630_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x809490629231403184a0324021304310321060a84298869491849381438142519231 box17503_12_gram1630_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x809490629231403184a03240213043103210 box17503_12_gram1630_run40_eq (box17503_12_gram1630_run48_eq))))))

def box17503_12_gram1630 : Tree 11 := .close 49 0x809490629231403184a0324021304310321060a84298869491849381438142519231403184a054a082a064502130431032109184938143816571a251403184a054a021a021304310321075a851a851a4918487a3a3814381a041403184a021a04310
private theorem box17503_12_gram1630_checked : box17503_12_gram1630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1628_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1630_run (by decide +kernel)

def box17503_12_gram1628 : Tree 11 := .split 60 0x4381403184a043104381403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104031213043103210438184a040312130431032104381403184a021a050a8a2854381a081408184a0a380 1 10 (137670265682877) box17503_12_gram1629 box17503_12_gram1630
private theorem box17503_12_gram1628_checked : box17503_12_gram1628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1622_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1628_run box17503_12_gram1628_left_eq box17503_12_gram1628_right_eq box17503_12_gram1629_checked box17503_12_gram1630_checked

def box17503_12_gram1622 : Tree 11 := .split 8 0x9381918484a0408184a0a08140818031 8 10 (-13398837472053) box17503_12_gram1623 box17503_12_gram1628
private theorem box17503_12_gram1622_checked : box17503_12_gram1622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1620_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1622_run box17503_12_gram1622_left_eq box17503_12_gram1622_right_eq box17503_12_gram1623_checked box17503_12_gram1628_checked

def box17503_12_gram1620 : Tree 11 := .split 4 0x918484a140a1a041 1 8 (127412003606019) box17503_12_gram1621 box17503_12_gram1622
private theorem box17503_12_gram1620_checked : box17503_12_gram1620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1612_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1620_run box17503_12_gram1620_left_eq box17503_12_gram1620_right_eq box17503_12_gram1621_checked box17503_12_gram1622_checked

def box17503_12_gram1612 : Tree 11 := .split 1 0xa083 1 10 (125243122861795) box17503_12_gram1613 box17503_12_gram1620
theorem box17503_12_gram1612_checked : box17503_12_gram1612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1582_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1612_run box17503_12_gram1612_left_eq box17503_12_gram1612_right_eq box17503_12_gram1613_checked box17503_12_gram1620_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
