module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1562_left.bind (run row27686Orientation.signs 15 0x3210a94197419541543121309173507375a1547163714371327175317031))).map Grid.toRows)
private def box27686_24_gram1563_run0 : Option (Grid 12) := box27686_24_gram1563_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1563_run0_eq : (box27686_24_gram1562_left.bind (run row27686Orientation.signs 15 0x3210a94197419541543121309173507375a1547163714371327175317031)) = box27686_24_gram1563_run0 := by decide +kernel

private theorem box27686_24_gram1563_run : box27686_24_gram1562_left.bind (run row27686Orientation.signs 15 0x3210a94197419541543121309173507375a1547163714371327175317031) = box27686_24_gram1563_run0 :=
  box27686_24_gram1563_run0_eq

private def box27686_24_gram1563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1563_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
private def box27686_24_gram1563_left : Option (Grid 12) := box27686_24_gram1563_leftRows.map Grid.ofRows
private theorem box27686_24_gram1563_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1563_run0 0 0 1 10 (140224205541154) false = box27686_24_gram1563_left := by decide +kernel

private def box27686_24_gram1563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1563_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
private def box27686_24_gram1563_right : Option (Grid 12) := box27686_24_gram1563_rightRows.map Grid.ofRows
private theorem box27686_24_gram1563_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1563_run0 0 0 1 10 (140224205541154) true = box27686_24_gram1563_right := by decide +kernel

private def box27686_24_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1563_left.bind (run row27686Orientation.signs 2 0x75a1a051))).map Grid.toRows)
private def box27686_24_gram1564_run0 : Option (Grid 12) := box27686_24_gram1564_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1564_run0_eq : (box27686_24_gram1563_left.bind (run row27686Orientation.signs 2 0x75a1a051)) = box27686_24_gram1564_run0 := by decide +kernel

private theorem box27686_24_gram1564_run : box27686_24_gram1563_left.bind (run row27686Orientation.signs 2 0x75a1a051) = box27686_24_gram1564_run0 :=
  box27686_24_gram1564_run0_eq

private def box27686_24_gram1564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1564_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
private def box27686_24_gram1564_left : Option (Grid 12) := box27686_24_gram1564_leftRows.map Grid.ofRows
private theorem box27686_24_gram1564_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1564_run0 0 0 3 7 (54727129396237) false = box27686_24_gram1564_left := by decide +kernel

private def box27686_24_gram1564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1564_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
private def box27686_24_gram1564_right : Option (Grid 12) := box27686_24_gram1564_rightRows.map Grid.ofRows
private theorem box27686_24_gram1564_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1564_run0 0 0 3 7 (54727129396237) true = box27686_24_gram1564_right := by decide +kernel

private theorem box27686_24_gram1565_run : box27686_24_gram1564_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1564_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1564_left

private def box27686_24_gram1565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1564_left 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram1565_left : Option (Grid 12) := box27686_24_gram1565_leftRows.map Grid.ofRows
private theorem box27686_24_gram1565_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1564_left 0 0 1 7 (-106133392324147) false = box27686_24_gram1565_left := by decide +kernel

private def box27686_24_gram1565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1564_left 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram1565_right : Option (Grid 12) := box27686_24_gram1565_rightRows.map Grid.ofRows
private theorem box27686_24_gram1565_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1564_left 0 0 1 7 (-106133392324147) true = box27686_24_gram1565_right := by decide +kernel

private def box27686_24_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1565_left.bind (run row27686Orientation.signs 24 0x93a898a3a9839873a341a490a940a983907398a0a9409840974084a787a380a38493a983a073a3414031a47143717031))).map Grid.toRows)
private def box27686_24_gram1566_run0 : Option (Grid 12) := box27686_24_gram1566_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1566_run0_eq : (box27686_24_gram1565_left.bind (run row27686Orientation.signs 24 0x93a898a3a9839873a341a490a940a983907398a0a9409840974084a787a380a38493a983a073a3414031a47143717031)) = box27686_24_gram1566_run0 := by decide +kernel

private theorem box27686_24_gram1566_run : box27686_24_gram1565_left.bind (run row27686Orientation.signs 24 0x93a898a3a9839873a341a490a940a983907398a0a9409840974084a787a380a38493a983a073a3414031a47143717031) = box27686_24_gram1566_run0 :=
  box27686_24_gram1566_run0_eq

def box27686_24_gram1566 : Tree 12 := .close 24 0x93a898a3a9839873a341a490a940a983907398a0a9409840974084a787a380a38493a983a073a3414031a47143717031
private theorem box27686_24_gram1566_checked : box27686_24_gram1566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1565_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1566_run (by decide +kernel)

private def box27686_24_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1565_right.bind (run row27686Orientation.signs 32 0x9174978387a18193987391739174978387a18193987391739174978387a3a341a490a98398a0a9409840974084a787a380a38493a073a3414031a47143717031))).map Grid.toRows)
private def box27686_24_gram1567_run0 : Option (Grid 12) := box27686_24_gram1567_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1567_run0_eq : (box27686_24_gram1565_right.bind (run row27686Orientation.signs 32 0x9174978387a18193987391739174978387a18193987391739174978387a3a341a490a98398a0a9409840974084a787a380a38493a073a3414031a47143717031)) = box27686_24_gram1567_run0 := by decide +kernel

private theorem box27686_24_gram1567_run : box27686_24_gram1565_right.bind (run row27686Orientation.signs 32 0x9174978387a18193987391739174978387a18193987391739174978387a3a341a490a98398a0a9409840974084a787a380a38493a073a3414031a47143717031) = box27686_24_gram1567_run0 :=
  box27686_24_gram1567_run0_eq

def box27686_24_gram1567 : Tree 12 := .close 32 0x9174978387a18193987391739174978387a18193987391739174978387a3a341a490a98398a0a9409840974084a787a380a38493a073a3414031a47143717031
private theorem box27686_24_gram1567_checked : box27686_24_gram1567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1565_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1567_run (by decide +kernel)

def box27686_24_gram1565 : Tree 12 := .split 0 0x0 1 7 (-106133392324147) box27686_24_gram1566 box27686_24_gram1567
private theorem box27686_24_gram1565_checked : box27686_24_gram1565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1564_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1565_run box27686_24_gram1565_left_eq box27686_24_gram1565_right_eq box27686_24_gram1566_checked box27686_24_gram1567_checked

private def box27686_24_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1564_right.bind (run row27686Orientation.signs 5 0x40314351917354714371))).map Grid.toRows)
private def box27686_24_gram1568_run0 : Option (Grid 12) := box27686_24_gram1568_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1568_run0_eq : (box27686_24_gram1564_right.bind (run row27686Orientation.signs 5 0x40314351917354714371)) = box27686_24_gram1568_run0 := by decide +kernel

private theorem box27686_24_gram1568_run : box27686_24_gram1564_right.bind (run row27686Orientation.signs 5 0x40314351917354714371) = box27686_24_gram1568_run0 :=
  box27686_24_gram1568_run0_eq

private def box27686_24_gram1568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1568_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram1568_left : Option (Grid 12) := box27686_24_gram1568_leftRows.map Grid.ofRows
private theorem box27686_24_gram1568_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1568_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram1568_left := by decide +kernel

private def box27686_24_gram1568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1568_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram1568_right : Option (Grid 12) := box27686_24_gram1568_rightRows.map Grid.ofRows
private theorem box27686_24_gram1568_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1568_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram1568_right := by decide +kernel

private def box27686_24_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1568_left.bind (run row27686Orientation.signs 32 0xa9809870a94040a990a8987590a487a385a380a3a983a073907398719571a471a051a34187a0a9409740a375a1759173a0738073914375a1a471a37153714371705175317031))).map Grid.toRows)
private def box27686_24_gram1569_run0 : Option (Grid 12) := box27686_24_gram1569_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1569_run0_eq : (box27686_24_gram1568_left.bind (run row27686Orientation.signs 32 0xa9809870a94040a990a8987590a487a385a380a3a983a073907398719571a471a051a34187a0a9409740a375a1759173a0738073914375a1a471a37153714371705175317031)) = box27686_24_gram1569_run0 := by decide +kernel

private def box27686_24_gram1569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1569_run0.bind (run row27686Orientation.signs 3 0xa9809870a940))).map Grid.toRows)
private def box27686_24_gram1569_run32 : Option (Grid 12) := box27686_24_gram1569_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1569_run32_eq : (box27686_24_gram1569_run0.bind (run row27686Orientation.signs 3 0xa9809870a940)) = box27686_24_gram1569_run32 := by decide +kernel

private theorem box27686_24_gram1569_run : box27686_24_gram1568_left.bind (run row27686Orientation.signs 35 0xa9809870a94040a990a8987590a487a385a380a3a983a073907398719571a471a051a34187a0a9409740a375a1759173a0738073914375a1a471a37153714371705175317031) = box27686_24_gram1569_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa9809870a94040a990a8987590a487a385a380a3a983a073907398719571a471a051a34187a0a9409740a375a1759173a0738073914375a1a471a37153714371705175317031 box27686_24_gram1569_run0_eq (box27686_24_gram1569_run32_eq)

def box27686_24_gram1569 : Tree 12 := .close 35 0xa9809870a94040a990a8987590a487a385a380a3a983a073907398719571a471a051a34187a0a9409740a375a1759173a0738073914375a1a471a37153714371705175317031
private theorem box27686_24_gram1569_checked : box27686_24_gram1569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1568_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1569_run (by decide +kernel)

private def box27686_24_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1568_right.bind (run row27686Orientation.signs 17 0x98a0a94098408493a9838073984084a787a38493a0738073a3414031a47143717031))).map Grid.toRows)
private def box27686_24_gram1570_run0 : Option (Grid 12) := box27686_24_gram1570_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1570_run0_eq : (box27686_24_gram1568_right.bind (run row27686Orientation.signs 17 0x98a0a94098408493a9838073984084a787a38493a0738073a3414031a47143717031)) = box27686_24_gram1570_run0 := by decide +kernel

private theorem box27686_24_gram1570_run : box27686_24_gram1568_right.bind (run row27686Orientation.signs 17 0x98a0a94098408493a9838073984084a787a38493a0738073a3414031a47143717031) = box27686_24_gram1570_run0 :=
  box27686_24_gram1570_run0_eq

private def box27686_24_gram1570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1570_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1570_left : Option (Grid 12) := box27686_24_gram1570_leftRows.map Grid.ofRows
private theorem box27686_24_gram1570_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1570_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1570_left := by decide +kernel

private def box27686_24_gram1570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1570_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1570_right : Option (Grid 12) := box27686_24_gram1570_rightRows.map Grid.ofRows
private theorem box27686_24_gram1570_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1570_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1570_right := by decide +kernel

private def box27686_24_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1570_left.bind (run row27686Orientation.signs 9 0x931091a490a4917497a3a983a471a051a341))).map Grid.toRows)
private def box27686_24_gram1571_run0 : Option (Grid 12) := box27686_24_gram1571_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1571_run0_eq : (box27686_24_gram1570_left.bind (run row27686Orientation.signs 9 0x931091a490a4917497a3a983a471a051a341)) = box27686_24_gram1571_run0 := by decide +kernel

private theorem box27686_24_gram1571_run : box27686_24_gram1570_left.bind (run row27686Orientation.signs 9 0x931091a490a4917497a3a983a471a051a341) = box27686_24_gram1571_run0 :=
  box27686_24_gram1571_run0_eq

def box27686_24_gram1571 : Tree 12 := .close 9 0x931091a490a4917497a3a983a471a051a341
private theorem box27686_24_gram1571_checked : box27686_24_gram1571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1570_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1571_run (by decide +kernel)

private def box27686_24_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1570_right.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a490a940974087a390a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_24_gram1572_run0 : Option (Grid 12) := box27686_24_gram1572_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1572_run0_eq : (box27686_24_gram1570_right.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a490a940974087a390a3a983a073a471a051a341)) = box27686_24_gram1572_run0 := by decide +kernel

private theorem box27686_24_gram1572_run : box27686_24_gram1570_right.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a490a940974087a390a3a983a073a471a051a341) = box27686_24_gram1572_run0 :=
  box27686_24_gram1572_run0_eq

def box27686_24_gram1572 : Tree 12 := .close 15 0x93a898a3a9839873a341a490a940974087a390a3a983a073a471a051a341
private theorem box27686_24_gram1572_checked : box27686_24_gram1572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1570_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1572_run (by decide +kernel)

def box27686_24_gram1570 : Tree 12 := .split 17 0x98a0a94098408493a9838073984084a787a38493a0738073a3414031a47143717031 1 10 (128860601135484) box27686_24_gram1571 box27686_24_gram1572
private theorem box27686_24_gram1570_checked : box27686_24_gram1570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1568_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1570_run box27686_24_gram1570_left_eq box27686_24_gram1570_right_eq box27686_24_gram1571_checked box27686_24_gram1572_checked

def box27686_24_gram1568 : Tree 12 := .split 5 0x40314351917354714371 1 7 (-106133392324147) box27686_24_gram1569 box27686_24_gram1570
private theorem box27686_24_gram1568_checked : box27686_24_gram1568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1564_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1568_run box27686_24_gram1568_left_eq box27686_24_gram1568_right_eq box27686_24_gram1569_checked box27686_24_gram1570_checked

def box27686_24_gram1564 : Tree 12 := .split 2 0x75a1a051 3 7 (54727129396237) box27686_24_gram1565 box27686_24_gram1568
private theorem box27686_24_gram1564_checked : box27686_24_gram1564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1563_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1564_run box27686_24_gram1564_left_eq box27686_24_gram1564_right_eq box27686_24_gram1565_checked box27686_24_gram1568_checked

private def box27686_24_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1563_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a051))).map Grid.toRows)
private def box27686_24_gram1573_run0 : Option (Grid 12) := box27686_24_gram1573_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1573_run0_eq : (box27686_24_gram1563_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a051)) = box27686_24_gram1573_run0 := by decide +kernel

private theorem box27686_24_gram1573_run : box27686_24_gram1563_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a051) = box27686_24_gram1573_run0 :=
  box27686_24_gram1573_run0_eq

private def box27686_24_gram1573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1573_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
private def box27686_24_gram1573_left : Option (Grid 12) := box27686_24_gram1573_leftRows.map Grid.ofRows
private theorem box27686_24_gram1573_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1573_run0 0 0 3 7 (54727129396237) false = box27686_24_gram1573_left := by decide +kernel

private def box27686_24_gram1573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1573_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
private def box27686_24_gram1573_right : Option (Grid 12) := box27686_24_gram1573_rightRows.map Grid.ofRows
private theorem box27686_24_gram1573_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1573_run0 0 0 3 7 (54727129396237) true = box27686_24_gram1573_right := by decide +kernel

private def box27686_24_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1573_left.bind (run row27686Orientation.signs 23 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a2739173a073a341403143717031))).map Grid.toRows)
private def box27686_24_gram1574_run0 : Option (Grid 12) := box27686_24_gram1574_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1574_run0_eq : (box27686_24_gram1573_left.bind (run row27686Orientation.signs 23 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a2739173a073a341403143717031)) = box27686_24_gram1574_run0 := by decide +kernel

private theorem box27686_24_gram1574_run : box27686_24_gram1573_left.bind (run row27686Orientation.signs 23 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a2739173a073a341403143717031) = box27686_24_gram1574_run0 :=
  box27686_24_gram1574_run0_eq

private def box27686_24_gram1574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1574_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1574_left : Option (Grid 12) := box27686_24_gram1574_leftRows.map Grid.ofRows
private theorem box27686_24_gram1574_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1574_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1574_left := by decide +kernel

private def box27686_24_gram1574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1574_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1574_right : Option (Grid 12) := box27686_24_gram1574_rightRows.map Grid.ofRows
private theorem box27686_24_gram1574_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1574_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1574_right := by decide +kernel

private def box27686_24_gram1575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1574_left.bind (run row27686Orientation.signs 16 0x84939840974084a78073a341403187a370a384934351a34175a154a1a471a051))).map Grid.toRows)
private def box27686_24_gram1575_run0 : Option (Grid 12) := box27686_24_gram1575_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1575_run0_eq : (box27686_24_gram1574_left.bind (run row27686Orientation.signs 16 0x84939840974084a78073a341403187a370a384934351a34175a154a1a471a051)) = box27686_24_gram1575_run0 := by decide +kernel

private theorem box27686_24_gram1575_run : box27686_24_gram1574_left.bind (run row27686Orientation.signs 16 0x84939840974084a78073a341403187a370a384934351a34175a154a1a471a051) = box27686_24_gram1575_run0 :=
  box27686_24_gram1575_run0_eq

private def box27686_24_gram1575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1575_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram1575_left : Option (Grid 12) := box27686_24_gram1575_leftRows.map Grid.ofRows
private theorem box27686_24_gram1575_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1575_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram1575_left := by decide +kernel

private def box27686_24_gram1575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1575_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram1575_right : Option (Grid 12) := box27686_24_gram1575_rightRows.map Grid.ofRows
private theorem box27686_24_gram1575_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1575_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram1575_right := by decide +kernel

private def box27686_24_gram1576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1575_left.bind (run row27686Orientation.signs 17 0xa174a493a983a341a940984084a771a5a375a073807375a1a4715371437170517531))).map Grid.toRows)
private def box27686_24_gram1576_run0 : Option (Grid 12) := box27686_24_gram1576_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1576_run0_eq : (box27686_24_gram1575_left.bind (run row27686Orientation.signs 17 0xa174a493a983a341a940984084a771a5a375a073807375a1a4715371437170517531)) = box27686_24_gram1576_run0 := by decide +kernel

private theorem box27686_24_gram1576_run : box27686_24_gram1575_left.bind (run row27686Orientation.signs 17 0xa174a493a983a341a940984084a771a5a375a073807375a1a4715371437170517531) = box27686_24_gram1576_run0 :=
  box27686_24_gram1576_run0_eq

def box27686_24_gram1576 : Tree 12 := .close 17 0xa174a493a983a341a940984084a771a5a375a073807375a1a4715371437170517531
private theorem box27686_24_gram1576_checked : box27686_24_gram1576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1575_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1576_run (by decide +kernel)

private def box27686_24_gram1577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1575_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573a273ba81b78132a0b7a8b398b19898a387938193ba83b183a2735273917332a0a940b39898a397a390a38193a9839873a2739173a073a341a4903270a940974087a390a3a9837051a34150314031a940984084a787938493a073807375a1a4715371437170319840))).map Grid.toRows)
private def box27686_24_gram1577_run0 : Option (Grid 12) := box27686_24_gram1577_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1577_run0_eq : (box27686_24_gram1575_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573a273ba81b78132a0b7a8b398b19898a387938193ba83b183a2735273917332a0a940b39898a397a390a38193a9839873a2739173a073a341a4903270a940974087a390a3a9837051a34150314031a940984084a787938493a073807375a1a4715371437170319840)) = box27686_24_gram1577_run0 := by decide +kernel

private def box27686_24_gram1577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1577_run0.bind (run row27686Orientation.signs 24 0xa15252b6b2a3b573a273ba81b78132a0b7a8b398b19898a387938193ba83b183a2735273917332a0a940b39898a397a3))).map Grid.toRows)
private def box27686_24_gram1577_run32 : Option (Grid 12) := box27686_24_gram1577_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1577_run32_eq : (box27686_24_gram1577_run0.bind (run row27686Orientation.signs 24 0xa15252b6b2a3b573a273ba81b78132a0b7a8b398b19898a387938193ba83b183a2735273917332a0a940b39898a397a3)) = box27686_24_gram1577_run32 := by decide +kernel

private theorem box27686_24_gram1577_run : box27686_24_gram1575_right.bind (run row27686Orientation.signs 56 0xa15252b6b2a3b573a273ba81b78132a0b7a8b398b19898a387938193ba83b183a2735273917332a0a940b39898a397a390a38193a9839873a2739173a073a341a4903270a940974087a390a3a9837051a34150314031a940984084a787938493a073807375a1a4715371437170319840) = box27686_24_gram1577_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa15252b6b2a3b573a273ba81b78132a0b7a8b398b19898a387938193ba83b183a2735273917332a0a940b39898a397a390a38193a9839873a2739173a073a341a4903270a940974087a390a3a9837051a34150314031a940984084a787938493a073807375a1a4715371437170319840 box27686_24_gram1577_run0_eq (box27686_24_gram1577_run32_eq)

def box27686_24_gram1577 : Tree 12 := .close 56 0xa15252b6b2a3b573a273ba81b78132a0b7a8b398b19898a387938193ba83b183a2735273917332a0a940b39898a397a390a38193a9839873a2739173a073a341a4903270a940974087a390a3a9837051a34150314031a940984084a787938493a073807375a1a4715371437170319840
private theorem box27686_24_gram1577_checked : box27686_24_gram1577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1575_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1577_run (by decide +kernel)

def box27686_24_gram1575 : Tree 12 := .split 16 0x84939840974084a78073a341403187a370a384934351a34175a154a1a471a051 1 7 (-106133392324147) box27686_24_gram1576 box27686_24_gram1577
private theorem box27686_24_gram1575_checked : box27686_24_gram1575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1574_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1575_run box27686_24_gram1575_left_eq box27686_24_gram1575_right_eq box27686_24_gram1576_checked box27686_24_gram1577_checked

private def box27686_24_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1574_right.bind (run row27686Orientation.signs 32 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a27382732173a62186217621632132a0a940974086b961a596a375a390a381939873a2738273217396715371a621632132a0a940974091a561a575a390a3a273217376a25371a62132a0a94061a5a67575a390a39573a27321735371a62132a0a94061a5a27321736372a62132a0a2732173403132a0974043a787a375a390a370a3a273a073a34132a0a940984084a761a5a67587a375a38493a273a073807353714351a341403132a0984084a743a787a375a380a3a27354a180a1a471a051a34132a0))).map Grid.toRows)
private def box27686_24_gram1578_run0 : Option (Grid 12) := box27686_24_gram1578_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1578_run0_eq : (box27686_24_gram1574_right.bind (run row27686Orientation.signs 32 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a27382732173a62186217621632132a0a940974086b961a596a375a390a381939873a2738273217396715371a621632132a0a940974091a561a575a390a3a273217376a25371a62132a0a94061a5a67575a390a39573a27321735371a62132a0a94061a5a27321736372a62132a0a2732173403132a0974043a787a375a390a370a3a273a073a34132a0a940984084a761a5a67587a375a38493a273a073807353714351a341403132a0984084a743a787a375a380a3a27354a180a1a471a051a34132a0)) = box27686_24_gram1578_run0 := by decide +kernel

private def box27686_24_gram1578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1578_run0.bind (run row27686Orientation.signs 32 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a27382732173a62186217621632132a0a940974086b961a596a375a390a381939873a2738273217396715371a621632132a0a940974091a561a575a390a3a273217376a25371a62132a0a94061a5a67575a390a39573a27321735371a62132a0a94061a5a27321736372a62132a0a2732173403132a0974043a787a375a390a370a3a273))).map Grid.toRows)
private def box27686_24_gram1578_run32 : Option (Grid 12) := box27686_24_gram1578_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1578_run32_eq : (box27686_24_gram1578_run0.bind (run row27686Orientation.signs 32 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a27382732173a62186217621632132a0a940974086b961a596a375a390a381939873a2738273217396715371a621632132a0a940974091a561a575a390a3a273217376a25371a62132a0a94061a5a67575a390a39573a27321735371a62132a0a94061a5a27321736372a62132a0a2732173403132a0974043a787a375a390a370a3a273)) = box27686_24_gram1578_run32 := by decide +kernel

private def box27686_24_gram1578_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1578_run32.bind (run row27686Orientation.signs 32 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a27382732173a62186217621632132a0a940974086b961a596a375a390a381939873a2738273217396715371a621632132a0a940974091a561a575a390a3a273217376a2))).map Grid.toRows)
private def box27686_24_gram1578_run64 : Option (Grid 12) := box27686_24_gram1578_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1578_run64_eq : (box27686_24_gram1578_run32.bind (run row27686Orientation.signs 32 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a27382732173a62186217621632132a0a940974086b961a596a375a390a381939873a2738273217396715371a621632132a0a940974091a561a575a390a3a273217376a2)) = box27686_24_gram1578_run64 := by decide +kernel

private def box27686_24_gram1578_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1578_run64.bind (run row27686Orientation.signs 32 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a2738273))).map Grid.toRows)
private def box27686_24_gram1578_run96 : Option (Grid 12) := box27686_24_gram1578_run96Rows.map Grid.ofRows
private theorem box27686_24_gram1578_run96_eq : (box27686_24_gram1578_run64.bind (run row27686Orientation.signs 32 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a2738273)) = box27686_24_gram1578_run96 := by decide +kernel

private def box27686_24_gram1578_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1578_run96.bind (run row27686Orientation.signs 13 0x63a996b898b661a596a3a983a6218621632186b996b898b661a5))).map Grid.toRows)
private def box27686_24_gram1578_run128 : Option (Grid 12) := box27686_24_gram1578_run128Rows.map Grid.ofRows
private theorem box27686_24_gram1578_run128_eq : (box27686_24_gram1578_run96.bind (run row27686Orientation.signs 13 0x63a996b898b661a596a3a983a6218621632186b996b898b661a5)) = box27686_24_gram1578_run128 := by decide +kernel

private theorem box27686_24_gram1578_run : box27686_24_gram1574_right.bind (run row27686Orientation.signs 141 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a27382732173a62186217621632132a0a940974086b961a596a375a390a381939873a2738273217396715371a621632132a0a940974091a561a575a390a3a273217376a25371a62132a0a94061a5a67575a390a39573a27321735371a62132a0a94061a5a27321736372a62132a0a2732173403132a0974043a787a375a390a370a3a273a073a34132a0a940984084a761a5a67587a375a38493a273a073807353714351a341403132a0984084a743a787a375a380a3a27354a180a1a471a051a34132a0) = box27686_24_gram1578_run128 :=
  run_from_eq row27686Orientation.signs 32 109 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a27382732173a62186217621632132a0a940974086b961a596a375a390a381939873a2738273217396715371a621632132a0a940974091a561a575a390a3a273217376a25371a62132a0a94061a5a67575a390a39573a27321735371a62132a0a94061a5a27321736372a62132a0a2732173403132a0974043a787a375a390a370a3a273a073a34132a0a940984084a761a5a67587a375a38493a273a073807353714351a341403132a0984084a743a787a375a380a3a27354a180a1a471a051a34132a0 box27686_24_gram1578_run0_eq (run_from_eq row27686Orientation.signs 32 77 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a27382732173a62186217621632132a0a940974086b961a596a375a390a381939873a2738273217396715371a621632132a0a940974091a561a575a390a3a273217376a25371a62132a0a94061a5a67575a390a39573a27321735371a62132a0a94061a5a27321736372a62132a0a2732173403132a0974043a787a375a390a370a3a273 box27686_24_gram1578_run32_eq (run_from_eq row27686Orientation.signs 32 45 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a27382732173a62186217621632132a0a940974086b961a596a375a390a381939873a2738273217396715371a621632132a0a940974091a561a575a390a3a273217376a2 box27686_24_gram1578_run64_eq (run_from_eq row27686Orientation.signs 32 13 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a2738273 box27686_24_gram1578_run96_eq (box27686_24_gram1578_run128_eq))))

private def box27686_24_gram1578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1578_run128 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram1578_left : Option (Grid 12) := box27686_24_gram1578_leftRows.map Grid.ofRows
private theorem box27686_24_gram1578_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1578_run128 0 0 1 7 (-106133392324147) false = box27686_24_gram1578_left := by decide +kernel

private def box27686_24_gram1578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1578_run128 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram1578_right : Option (Grid 12) := box27686_24_gram1578_rightRows.map Grid.ofRows
private theorem box27686_24_gram1578_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1578_run128 0 0 1 7 (-106133392324147) true = box27686_24_gram1578_right := by decide +kernel

private def box27686_24_gram1579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1578_left.bind (run row27686Orientation.signs 6 0x9163914343717351632132a0))).map Grid.toRows)
private def box27686_24_gram1579_run0 : Option (Grid 12) := box27686_24_gram1579_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1579_run0_eq : (box27686_24_gram1578_left.bind (run row27686Orientation.signs 6 0x9163914343717351632132a0)) = box27686_24_gram1579_run0 := by decide +kernel

private theorem box27686_24_gram1579_run : box27686_24_gram1578_left.bind (run row27686Orientation.signs 6 0x9163914343717351632132a0) = box27686_24_gram1579_run0 :=
  box27686_24_gram1579_run0_eq

def box27686_24_gram1579 : Tree 12 := .close 6 0x9163914343717351632132a0
private theorem box27686_24_gram1579_checked : box27686_24_gram1579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1578_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1579_run (by decide +kernel)

private def box27686_24_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1578_right.bind (run row27686Orientation.signs 2 0xa963a653))).map Grid.toRows)
private def box27686_24_gram1580_run0 : Option (Grid 12) := box27686_24_gram1580_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1580_run0_eq : (box27686_24_gram1578_right.bind (run row27686Orientation.signs 2 0xa963a653)) = box27686_24_gram1580_run0 := by decide +kernel

private theorem box27686_24_gram1580_run : box27686_24_gram1578_right.bind (run row27686Orientation.signs 2 0xa963a653) = box27686_24_gram1580_run0 :=
  box27686_24_gram1580_run0_eq

def box27686_24_gram1580 : Tree 12 := .close 2 0xa963a653
private theorem box27686_24_gram1580_checked : box27686_24_gram1580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1578_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1580_run (by decide +kernel)

def box27686_24_gram1578 : Tree 12 := .split 141 0x63a996b898b661a596a3a983a6218621632186b996b898b661a59673a273a62186217621632132a0a94086b996b861a5819398739673a27382732173a62186217621632132a0974086b996b861a590a3819398739673a27382732173a62186217621632132a0a940974086b961a596a375a390a381939873a2738273217396715371a621632132a0a940974091a561a575a390a3a273217376a25371a62132a0a94061a5a67575a390a39573a27321735371a62132a0a94061a5a27321736372a62132a0a2732173403132a0974043a787a375a390a370a3a273a073a34132a0a940984084a761a5a67587a375a38493a273a073807353714351a341403132a0984084a743a787a375a380a3a27354a180a1a471a051a34132a0 1 7 (-106133392324147) box27686_24_gram1579 box27686_24_gram1580
private theorem box27686_24_gram1578_checked : box27686_24_gram1578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1574_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1578_run box27686_24_gram1578_left_eq box27686_24_gram1578_right_eq box27686_24_gram1579_checked box27686_24_gram1580_checked

def box27686_24_gram1574 : Tree 12 := .split 23 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a2739173a073a341403143717031 1 10 (151587809946824) box27686_24_gram1575 box27686_24_gram1578
private theorem box27686_24_gram1574_checked : box27686_24_gram1574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1573_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1574_run box27686_24_gram1574_left_eq box27686_24_gram1574_right_eq box27686_24_gram1575_checked box27686_24_gram1578_checked

private def box27686_24_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1573_right.bind (run row27686Orientation.signs 13 0xa273a073a3413210435121305471637153714371327175317031))).map Grid.toRows)
private def box27686_24_gram1581_run0 : Option (Grid 12) := box27686_24_gram1581_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1581_run0_eq : (box27686_24_gram1573_right.bind (run row27686Orientation.signs 13 0xa273a073a3413210435121305471637153714371327175317031)) = box27686_24_gram1581_run0 := by decide +kernel

private theorem box27686_24_gram1581_run : box27686_24_gram1573_right.bind (run row27686Orientation.signs 13 0xa273a073a3413210435121305471637153714371327175317031) = box27686_24_gram1581_run0 :=
  box27686_24_gram1581_run0_eq

private def box27686_24_gram1581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1581_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1581_left : Option (Grid 12) := box27686_24_gram1581_leftRows.map Grid.ofRows
private theorem box27686_24_gram1581_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1581_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1581_left := by decide +kernel

private def box27686_24_gram1581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1581_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1581_right : Option (Grid 12) := box27686_24_gram1581_rightRows.map Grid.ofRows
private theorem box27686_24_gram1581_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1581_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1581_right := by decide +kernel

private def box27686_24_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1581_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a598a395a3a98395735371a621862182a0a940213086b961a5a37597a396a375a390a38193a9839873a273827391738073a653635253714031a62132a0a490a9409740213043a791a5a675a37597a387a395a375a390a370a38793a9839573a273527363726152537132a0a490a94097402130a37575a390a3a983a2735273a073a341403198a032a0a940984084a7a37587a380a370a38493a27353714351a34132a0a37575a154a1a471a051))).map Grid.toRows)
private def box27686_24_gram1582_run0 : Option (Grid 12) := box27686_24_gram1582_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1582_run0_eq : (box27686_24_gram1581_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a598a395a3a98395735371a621862182a0a940213086b961a5a37597a396a375a390a38193a9839873a273827391738073a653635253714031a62132a0a490a9409740213043a791a5a675a37597a387a395a375a390a370a38793a9839573a273527363726152537132a0a490a94097402130a37575a390a3a983a2735273a073a341403198a032a0a940984084a7a37587a380a370a38493a27353714351a34132a0a37575a154a1a471a051)) = box27686_24_gram1582_run0 := by decide +kernel

private def box27686_24_gram1582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1582_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696a598a395a3a98395735371a621862182a0a940213086b961a5a37597a396a375a390a38193a9839873a273827391738073a653635253714031a62132a0a490a9409740213043a791a5a675a37597a387a395a375a390a370a38793a9839573a273527363726152537132a0a490))).map Grid.toRows)
private def box27686_24_gram1582_run32 : Option (Grid 12) := box27686_24_gram1582_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1582_run32_eq : (box27686_24_gram1582_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696a598a395a3a98395735371a621862182a0a940213086b961a5a37597a396a375a390a38193a9839873a273827391738073a653635253714031a62132a0a490a9409740213043a791a5a675a37597a387a395a375a390a370a38793a9839573a273527363726152537132a0a490)) = box27686_24_gram1582_run32 := by decide +kernel

private def box27686_24_gram1582_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1582_run32.bind (run row27686Orientation.signs 26 0x86b996b898b696a598a395a3a98395735371a621862182a0a940213086b961a5a37597a396a375a390a38193a9839873a2738273))).map Grid.toRows)
private def box27686_24_gram1582_run64 : Option (Grid 12) := box27686_24_gram1582_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1582_run64_eq : (box27686_24_gram1582_run32.bind (run row27686Orientation.signs 26 0x86b996b898b696a598a395a3a98395735371a621862182a0a940213086b961a5a37597a396a375a390a38193a9839873a2738273)) = box27686_24_gram1582_run64 := by decide +kernel

private theorem box27686_24_gram1582_run : box27686_24_gram1581_left.bind (run row27686Orientation.signs 90 0x86b996b898b696a598a395a3a98395735371a621862182a0a940213086b961a5a37597a396a375a390a38193a9839873a273827391738073a653635253714031a62132a0a490a9409740213043a791a5a675a37597a387a395a375a390a370a38793a9839573a273527363726152537132a0a490a94097402130a37575a390a3a983a2735273a073a341403198a032a0a940984084a7a37587a380a370a38493a27353714351a34132a0a37575a154a1a471a051) = box27686_24_gram1582_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x86b996b898b696a598a395a3a98395735371a621862182a0a940213086b961a5a37597a396a375a390a38193a9839873a273827391738073a653635253714031a62132a0a490a9409740213043a791a5a675a37597a387a395a375a390a370a38793a9839573a273527363726152537132a0a490a94097402130a37575a390a3a983a2735273a073a341403198a032a0a940984084a7a37587a380a370a38493a27353714351a34132a0a37575a154a1a471a051 box27686_24_gram1582_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x86b996b898b696a598a395a3a98395735371a621862182a0a940213086b961a5a37597a396a375a390a38193a9839873a273827391738073a653635253714031a62132a0a490a9409740213043a791a5a675a37597a387a395a375a390a370a38793a9839573a273527363726152537132a0a490 box27686_24_gram1582_run32_eq (box27686_24_gram1582_run64_eq))

def box27686_24_gram1582 : Tree 12 := .close 90 0x86b996b898b696a598a395a3a98395735371a621862182a0a940213086b961a5a37597a396a375a390a38193a9839873a273827391738073a653635253714031a62132a0a490a9409740213043a791a5a675a37597a387a395a375a390a370a38793a9839573a273527363726152537132a0a490a94097402130a37575a390a3a983a2735273a073a341403198a032a0a940984084a7a37587a380a370a38493a27353714351a34132a0a37575a154a1a471a051
private theorem box27686_24_gram1582_checked : box27686_24_gram1582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1581_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1582_run (by decide +kernel)

private def box27686_24_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1581_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_24_gram1583_run0 : Option (Grid 12) := box27686_24_gram1583_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1583_run0_eq : (box27686_24_gram1581_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_24_gram1583_run0 := by decide +kernel

private theorem box27686_24_gram1583_run : box27686_24_gram1581_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_24_gram1583_run0 :=
  box27686_24_gram1583_run0_eq

def box27686_24_gram1583 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_24_gram1583_checked : box27686_24_gram1583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1581_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1583_run (by decide +kernel)

def box27686_24_gram1581 : Tree 12 := .split 13 0xa273a073a3413210435121305471637153714371327175317031 1 10 (151587809946824) box27686_24_gram1582 box27686_24_gram1583
private theorem box27686_24_gram1581_checked : box27686_24_gram1581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1573_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1581_run box27686_24_gram1581_left_eq box27686_24_gram1581_right_eq box27686_24_gram1582_checked box27686_24_gram1583_checked

def box27686_24_gram1573 : Tree 12 := .split 5 0x435175a154a1a471a051 3 7 (54727129396237) box27686_24_gram1574 box27686_24_gram1581
private theorem box27686_24_gram1573_checked : box27686_24_gram1573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1563_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1573_run box27686_24_gram1573_left_eq box27686_24_gram1573_right_eq box27686_24_gram1574_checked box27686_24_gram1581_checked

def box27686_24_gram1563 : Tree 12 := .split 15 0x3210a94197419541543121309173507375a1547163714371327175317031 1 10 (140224205541154) box27686_24_gram1564 box27686_24_gram1573
theorem box27686_24_gram1563_checked : box27686_24_gram1563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1562_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1563_run box27686_24_gram1563_left_eq box27686_24_gram1563_right_eq box27686_24_gram1564_checked box27686_24_gram1573_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
