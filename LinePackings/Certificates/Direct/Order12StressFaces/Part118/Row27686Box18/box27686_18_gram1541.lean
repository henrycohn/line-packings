module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1405_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_18_gram1541_run0 : Option (Grid 12) := box27686_18_gram1541_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1541_run0_eq : (box27686_18_gram1405_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_18_gram1541_run0 := by decide +kernel

private theorem box27686_18_gram1541_run : box27686_18_gram1405_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_18_gram1541_run0 :=
  box27686_18_gram1541_run0_eq

private def box27686_18_gram1541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1541_run0 0 0 3 7 (88208937866328) false).map Grid.toRows)
private def box27686_18_gram1541_left : Option (Grid 12) := box27686_18_gram1541_leftRows.map Grid.ofRows
private theorem box27686_18_gram1541_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1541_run0 0 0 3 7 (88208937866328) false = box27686_18_gram1541_left := by decide +kernel

private def box27686_18_gram1541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1541_run0 0 0 3 7 (88208937866328) true).map Grid.toRows)
private def box27686_18_gram1541_right : Option (Grid 12) := box27686_18_gram1541_rightRows.map Grid.ofRows
private theorem box27686_18_gram1541_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1541_run0 0 0 3 7 (88208937866328) true = box27686_18_gram1541_right := by decide +kernel

private def box27686_18_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1541_left.bind (run row27686Orientation.signs 8 0x2130327070a2a0317031a17575a3a273))).map Grid.toRows)
private def box27686_18_gram1542_run0 : Option (Grid 12) := box27686_18_gram1542_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1542_run0_eq : (box27686_18_gram1541_left.bind (run row27686Orientation.signs 8 0x2130327070a2a0317031a17575a3a273)) = box27686_18_gram1542_run0 := by decide +kernel

private theorem box27686_18_gram1542_run : box27686_18_gram1541_left.bind (run row27686Orientation.signs 8 0x2130327070a2a0317031a17575a3a273) = box27686_18_gram1542_run0 :=
  box27686_18_gram1542_run0_eq

private def box27686_18_gram1542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1542_run0 0 0 1 7 (-48263157657870) false).map Grid.toRows)
private def box27686_18_gram1542_left : Option (Grid 12) := box27686_18_gram1542_leftRows.map Grid.ofRows
private theorem box27686_18_gram1542_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1542_run0 0 0 1 7 (-48263157657870) false = box27686_18_gram1542_left := by decide +kernel

private def box27686_18_gram1542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1542_run0 0 0 1 7 (-48263157657870) true).map Grid.toRows)
private def box27686_18_gram1542_right : Option (Grid 12) := box27686_18_gram1542_rightRows.map Grid.ofRows
private theorem box27686_18_gram1542_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1542_run0 0 0 1 7 (-48263157657870) true = box27686_18_gram1542_right := by decide +kernel

private theorem box27686_18_gram1543_run : box27686_18_gram1542_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1542_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1542_left

private def box27686_18_gram1543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1542_left 0 0 1 10 (175933560200727) false).map Grid.toRows)
private def box27686_18_gram1543_left : Option (Grid 12) := box27686_18_gram1543_leftRows.map Grid.ofRows
private theorem box27686_18_gram1543_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1542_left 0 0 1 10 (175933560200727) false = box27686_18_gram1543_left := by decide +kernel

private def box27686_18_gram1543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1542_left 0 0 1 10 (175933560200727) true).map Grid.toRows)
private def box27686_18_gram1543_right : Option (Grid 12) := box27686_18_gram1543_rightRows.map Grid.ofRows
private theorem box27686_18_gram1543_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1542_left 0 0 1 10 (175933560200727) true = box27686_18_gram1543_right := by decide +kernel

private def box27686_18_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1543_left.bind (run row27686Orientation.signs 14 0x70a22130a273327070a2a03132a7a273a351327053717051507375a1))).map Grid.toRows)
private def box27686_18_gram1544_run0 : Option (Grid 12) := box27686_18_gram1544_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1544_run0_eq : (box27686_18_gram1543_left.bind (run row27686Orientation.signs 14 0x70a22130a273327070a2a03132a7a273a351327053717051507375a1)) = box27686_18_gram1544_run0 := by decide +kernel

private theorem box27686_18_gram1544_run : box27686_18_gram1543_left.bind (run row27686Orientation.signs 14 0x70a22130a273327070a2a03132a7a273a351327053717051507375a1) = box27686_18_gram1544_run0 :=
  box27686_18_gram1544_run0_eq

private def box27686_18_gram1544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1544_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram1544_left : Option (Grid 12) := box27686_18_gram1544_leftRows.map Grid.ofRows
private theorem box27686_18_gram1544_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1544_run0 0 0 3 7 (76300079227523) false = box27686_18_gram1544_left := by decide +kernel

private def box27686_18_gram1544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1544_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram1544_right : Option (Grid 12) := box27686_18_gram1544_rightRows.map Grid.ofRows
private theorem box27686_18_gram1544_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1544_run0 0 0 3 7 (76300079227523) true = box27686_18_gram1544_right := by decide +kernel

private def box27686_18_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1544_left.bind (run row27686Orientation.signs 25 0x21a721a3a273a372a3212130321032a721a7a273a3212130321021a7a27332a02130321032a721a7a273a072a37170313270))).map Grid.toRows)
private def box27686_18_gram1545_run0 : Option (Grid 12) := box27686_18_gram1545_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1545_run0_eq : (box27686_18_gram1544_left.bind (run row27686Orientation.signs 25 0x21a721a3a273a372a3212130321032a721a7a273a3212130321021a7a27332a02130321032a721a7a273a072a37170313270)) = box27686_18_gram1545_run0 := by decide +kernel

private theorem box27686_18_gram1545_run : box27686_18_gram1544_left.bind (run row27686Orientation.signs 25 0x21a721a3a273a372a3212130321032a721a7a273a3212130321021a7a27332a02130321032a721a7a273a072a37170313270) = box27686_18_gram1545_run0 :=
  box27686_18_gram1545_run0_eq

def box27686_18_gram1545 : Tree 12 := .close 25 0x21a721a3a273a372a3212130321032a721a7a273a3212130321021a7a27332a02130321032a721a7a273a072a37170313270
private theorem box27686_18_gram1545_checked : box27686_18_gram1545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1544_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1545_run (by decide +kernel)

private def box27686_18_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1544_right.bind (run row27686Orientation.signs 13 0x21a7a273a372a3212130321021a7a2733271213032a7a3713270))).map Grid.toRows)
private def box27686_18_gram1546_run0 : Option (Grid 12) := box27686_18_gram1546_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1546_run0_eq : (box27686_18_gram1544_right.bind (run row27686Orientation.signs 13 0x21a7a273a372a3212130321021a7a2733271213032a7a3713270)) = box27686_18_gram1546_run0 := by decide +kernel

private theorem box27686_18_gram1546_run : box27686_18_gram1544_right.bind (run row27686Orientation.signs 13 0x21a7a273a372a3212130321021a7a2733271213032a7a3713270) = box27686_18_gram1546_run0 :=
  box27686_18_gram1546_run0_eq

def box27686_18_gram1546 : Tree 12 := .close 13 0x21a7a273a372a3212130321021a7a2733271213032a7a3713270
private theorem box27686_18_gram1546_checked : box27686_18_gram1546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1544_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1546_run (by decide +kernel)

def box27686_18_gram1544 : Tree 12 := .split 14 0x70a22130a273327070a2a03132a7a273a351327053717051507375a1 3 7 (76300079227523) box27686_18_gram1545 box27686_18_gram1546
private theorem box27686_18_gram1544_checked : box27686_18_gram1544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1543_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1544_run box27686_18_gram1544_left_eq box27686_18_gram1544_right_eq box27686_18_gram1545_checked box27686_18_gram1546_checked

private def box27686_18_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1543_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_18_gram1547_run0 : Option (Grid 12) := box27686_18_gram1547_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1547_run0_eq : (box27686_18_gram1543_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_18_gram1547_run0 := by decide +kernel

private theorem box27686_18_gram1547_run : box27686_18_gram1543_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_18_gram1547_run0 :=
  box27686_18_gram1547_run0_eq

def box27686_18_gram1547 : Tree 12 := .close 1 0xa031
private theorem box27686_18_gram1547_checked : box27686_18_gram1547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1543_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1547_run (by decide +kernel)

def box27686_18_gram1543 : Tree 12 := .split 0 0x0 1 10 (175933560200727) box27686_18_gram1544 box27686_18_gram1547
private theorem box27686_18_gram1543_checked : box27686_18_gram1543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1542_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1543_run box27686_18_gram1543_left_eq box27686_18_gram1543_right_eq box27686_18_gram1544_checked box27686_18_gram1547_checked

private def box27686_18_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1542_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031))).map Grid.toRows)
private def box27686_18_gram1548_run0 : Option (Grid 12) := box27686_18_gram1548_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1548_run0_eq : (box27686_18_gram1542_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031)) = box27686_18_gram1548_run0 := by decide +kernel

private theorem box27686_18_gram1548_run : box27686_18_gram1542_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031) = box27686_18_gram1548_run0 :=
  box27686_18_gram1548_run0_eq

def box27686_18_gram1548 : Tree 12 := .close 12 0x321021a7a27332a02130321032a721a7a273a072a3717031
private theorem box27686_18_gram1548_checked : box27686_18_gram1548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1542_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1548_run (by decide +kernel)

def box27686_18_gram1542 : Tree 12 := .split 8 0x2130327070a2a0317031a17575a3a273 1 7 (-48263157657870) box27686_18_gram1543 box27686_18_gram1548
private theorem box27686_18_gram1542_checked : box27686_18_gram1542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1541_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1542_run box27686_18_gram1542_left_eq box27686_18_gram1542_right_eq box27686_18_gram1543_checked box27686_18_gram1548_checked

private def box27686_18_gram1549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1541_right.bind (run row27686Orientation.signs 32 0x43a732a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a3515321213032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321052732130321032a775a3a35153412130321054a1a471213043a732a7a17575a3a273))).map Grid.toRows)
private def box27686_18_gram1549_run0 : Option (Grid 12) := box27686_18_gram1549_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1549_run0_eq : (box27686_18_gram1541_right.bind (run row27686Orientation.signs 32 0x43a732a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a3515321213032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321052732130321032a775a3a35153412130321054a1a471213043a732a7a17575a3a273)) = box27686_18_gram1549_run0 := by decide +kernel

private def box27686_18_gram1549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1549_run0.bind (run row27686Orientation.signs 32 0x43a732a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a3515321213032a775a35273a35153212130))).map Grid.toRows)
private def box27686_18_gram1549_run32 : Option (Grid 12) := box27686_18_gram1549_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1549_run32_eq : (box27686_18_gram1549_run0.bind (run row27686Orientation.signs 32 0x43a732a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a3515321213032a775a35273a35153212130)) = box27686_18_gram1549_run32 := by decide +kernel

private def box27686_18_gram1549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1549_run32.bind (run row27686Orientation.signs 10 0x43a732a775a3a2735273a35153212130321032a7))).map Grid.toRows)
private def box27686_18_gram1549_run64 : Option (Grid 12) := box27686_18_gram1549_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1549_run64_eq : (box27686_18_gram1549_run32.bind (run row27686Orientation.signs 10 0x43a732a775a3a2735273a35153212130321032a7)) = box27686_18_gram1549_run64 := by decide +kernel

private theorem box27686_18_gram1549_run : box27686_18_gram1541_right.bind (run row27686Orientation.signs 74 0x43a732a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a3515321213032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321052732130321032a775a3a35153412130321054a1a471213043a732a7a17575a3a273) = box27686_18_gram1549_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x43a732a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a3515321213032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321052732130321032a775a3a35153412130321054a1a471213043a732a7a17575a3a273 box27686_18_gram1549_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x43a732a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a3515321213032a775a35273a35153212130 box27686_18_gram1549_run32_eq (box27686_18_gram1549_run64_eq))

private def box27686_18_gram1549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1549_run64 0 0 1 7 (-48377774047113) false).map Grid.toRows)
private def box27686_18_gram1549_left : Option (Grid 12) := box27686_18_gram1549_leftRows.map Grid.ofRows
private theorem box27686_18_gram1549_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1549_run64 0 0 1 7 (-48377774047113) false = box27686_18_gram1549_left := by decide +kernel

private def box27686_18_gram1549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1549_run64 0 0 1 7 (-48377774047113) true).map Grid.toRows)
private def box27686_18_gram1549_right : Option (Grid 12) := box27686_18_gram1549_rightRows.map Grid.ofRows
private theorem box27686_18_gram1549_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1549_run64 0 0 1 7 (-48377774047113) true = box27686_18_gram1549_right := by decide +kernel

private def box27686_18_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1549_left.bind (run row27686Orientation.signs 32 0xa372a351a2515341523143212130321042a732a721a7a17575a3a273a4715471a35153212130321032a721a775a3a27352714271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a3514231532121303210))).map Grid.toRows)
private def box27686_18_gram1550_run0 : Option (Grid 12) := box27686_18_gram1550_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1550_run0_eq : (box27686_18_gram1549_left.bind (run row27686Orientation.signs 32 0xa372a351a2515341523143212130321042a732a721a7a17575a3a273a4715471a35153212130321032a721a775a3a27352714271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a3514231532121303210)) = box27686_18_gram1550_run0 := by decide +kernel

private def box27686_18_gram1550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1550_run0.bind (run row27686Orientation.signs 15 0xa372a351a2515341523143212130321042a732a721a7a17575a3a273a471))).map Grid.toRows)
private def box27686_18_gram1550_run32 : Option (Grid 12) := box27686_18_gram1550_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1550_run32_eq : (box27686_18_gram1550_run0.bind (run row27686Orientation.signs 15 0xa372a351a2515341523143212130321042a732a721a7a17575a3a273a471)) = box27686_18_gram1550_run32 := by decide +kernel

private theorem box27686_18_gram1550_run : box27686_18_gram1549_left.bind (run row27686Orientation.signs 47 0xa372a351a2515341523143212130321042a732a721a7a17575a3a273a4715471a35153212130321032a721a775a3a27352714271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a3514231532121303210) = box27686_18_gram1550_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa372a351a2515341523143212130321042a732a721a7a17575a3a273a4715471a35153212130321032a721a775a3a27352714271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a3514231532121303210 box27686_18_gram1550_run0_eq (box27686_18_gram1550_run32_eq)

def box27686_18_gram1550 : Tree 12 := .close 47 0xa372a351a2515341523143212130321042a732a721a7a17575a3a273a4715471a35153212130321032a721a775a3a27352714271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a3514231532121303210
private theorem box27686_18_gram1550_checked : box27686_18_gram1550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1549_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1550_run (by decide +kernel)

private def box27686_18_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1549_right.bind (run row27686Orientation.signs 3 0x10a3a3723271))).map Grid.toRows)
private def box27686_18_gram1551_run0 : Option (Grid 12) := box27686_18_gram1551_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1551_run0_eq : (box27686_18_gram1549_right.bind (run row27686Orientation.signs 3 0x10a3a3723271)) = box27686_18_gram1551_run0 := by decide +kernel

private theorem box27686_18_gram1551_run : box27686_18_gram1549_right.bind (run row27686Orientation.signs 3 0x10a3a3723271) = box27686_18_gram1551_run0 :=
  box27686_18_gram1551_run0_eq

def box27686_18_gram1551 : Tree 12 := .close 3 0x10a3a3723271
private theorem box27686_18_gram1551_checked : box27686_18_gram1551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1549_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1551_run (by decide +kernel)

def box27686_18_gram1549 : Tree 12 := .split 74 0x43a732a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a3515321213032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321052732130321032a775a3a35153412130321054a1a471213043a732a7a17575a3a273 1 7 (-48377774047113) box27686_18_gram1550 box27686_18_gram1551
private theorem box27686_18_gram1549_checked : box27686_18_gram1549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1541_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1549_run box27686_18_gram1549_left_eq box27686_18_gram1549_right_eq box27686_18_gram1550_checked box27686_18_gram1551_checked

def box27686_18_gram1541 : Tree 12 := .split 2 0x75a1a351 3 7 (88208937866328) box27686_18_gram1542 box27686_18_gram1549
theorem box27686_18_gram1541_checked : box27686_18_gram1541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1405_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1541_run box27686_18_gram1541_left_eq box27686_18_gram1541_right_eq box27686_18_gram1542_checked box27686_18_gram1549_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
