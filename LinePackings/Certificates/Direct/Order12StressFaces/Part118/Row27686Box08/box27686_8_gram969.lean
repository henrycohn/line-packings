module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram893_right.bind (run row27686Orientation.signs 6 0x54a1a17575a375a1a471a351))).map Grid.toRows)
private def box27686_8_gram969_run0 : Option (Grid 12) := box27686_8_gram969_run0Rows.map Grid.ofRows
private theorem box27686_8_gram969_run0_eq : (box27686_8_gram893_right.bind (run row27686Orientation.signs 6 0x54a1a17575a375a1a471a351)) = box27686_8_gram969_run0 := by decide +kernel

private theorem box27686_8_gram969_run : box27686_8_gram893_right.bind (run row27686Orientation.signs 6 0x54a1a17575a375a1a471a351) = box27686_8_gram969_run0 :=
  box27686_8_gram969_run0_eq

private def box27686_8_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram969_run0 0 0 3 7 (84958179441322) false).map Grid.toRows)
private def box27686_8_gram969_left : Option (Grid 12) := box27686_8_gram969_leftRows.map Grid.ofRows
private theorem box27686_8_gram969_left_eq : splitChild? row27686Orientation.signs box27686_8_gram969_run0 0 0 3 7 (84958179441322) false = box27686_8_gram969_left := by decide +kernel

private def box27686_8_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram969_run0 0 0 3 7 (84958179441322) true).map Grid.toRows)
private def box27686_8_gram969_right : Option (Grid 12) := box27686_8_gram969_rightRows.map Grid.ofRows
private theorem box27686_8_gram969_right_eq : splitChild? row27686Orientation.signs box27686_8_gram969_run0 0 0 3 7 (84958179441322) true = box27686_8_gram969_right := by decide +kernel

private def box27686_8_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram969_left.bind (run row27686Orientation.signs 11 0xa27332a0a273327070a2a072a031703171a575a3a273))).map Grid.toRows)
private def box27686_8_gram970_run0 : Option (Grid 12) := box27686_8_gram970_run0Rows.map Grid.ofRows
private theorem box27686_8_gram970_run0_eq : (box27686_8_gram969_left.bind (run row27686Orientation.signs 11 0xa27332a0a273327070a2a072a031703171a575a3a273)) = box27686_8_gram970_run0 := by decide +kernel

private theorem box27686_8_gram970_run : box27686_8_gram969_left.bind (run row27686Orientation.signs 11 0xa27332a0a273327070a2a072a031703171a575a3a273) = box27686_8_gram970_run0 :=
  box27686_8_gram970_run0_eq

private def box27686_8_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram970_run0 0 0 1 7 (-43808320136721) false).map Grid.toRows)
private def box27686_8_gram970_left : Option (Grid 12) := box27686_8_gram970_leftRows.map Grid.ofRows
private theorem box27686_8_gram970_left_eq : splitChild? row27686Orientation.signs box27686_8_gram970_run0 0 0 1 7 (-43808320136721) false = box27686_8_gram970_left := by decide +kernel

private def box27686_8_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram970_run0 0 0 1 7 (-43808320136721) true).map Grid.toRows)
private def box27686_8_gram970_right : Option (Grid 12) := box27686_8_gram970_rightRows.map Grid.ofRows
private theorem box27686_8_gram970_right_eq : splitChild? row27686Orientation.signs box27686_8_gram970_run0 0 0 1 7 (-43808320136721) true = box27686_8_gram970_right := by decide +kernel

private def box27686_8_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram970_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_8_gram971_run0 : Option (Grid 12) := box27686_8_gram971_run0Rows.map Grid.ofRows
private theorem box27686_8_gram971_run0_eq : (box27686_8_gram970_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_8_gram971_run0 := by decide +kernel

private theorem box27686_8_gram971_run : box27686_8_gram970_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_8_gram971_run0 :=
  box27686_8_gram971_run0_eq

private def box27686_8_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram971_run0 0 0 1 10 (173135527871782) false).map Grid.toRows)
private def box27686_8_gram971_left : Option (Grid 12) := box27686_8_gram971_leftRows.map Grid.ofRows
private theorem box27686_8_gram971_left_eq : splitChild? row27686Orientation.signs box27686_8_gram971_run0 0 0 1 10 (173135527871782) false = box27686_8_gram971_left := by decide +kernel

private def box27686_8_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram971_run0 0 0 1 10 (173135527871782) true).map Grid.toRows)
private def box27686_8_gram971_right : Option (Grid 12) := box27686_8_gram971_rightRows.map Grid.ofRows
private theorem box27686_8_gram971_right_eq : splitChild? row27686Orientation.signs box27686_8_gram971_run0 0 0 1 10 (173135527871782) true = box27686_8_gram971_right := by decide +kernel

private def box27686_8_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram971_left.bind (run row27686Orientation.signs 3 0x32a0a273a072))).map Grid.toRows)
private def box27686_8_gram972_run0 : Option (Grid 12) := box27686_8_gram972_run0Rows.map Grid.ofRows
private theorem box27686_8_gram972_run0_eq : (box27686_8_gram971_left.bind (run row27686Orientation.signs 3 0x32a0a273a072)) = box27686_8_gram972_run0 := by decide +kernel

private theorem box27686_8_gram972_run : box27686_8_gram971_left.bind (run row27686Orientation.signs 3 0x32a0a273a072) = box27686_8_gram972_run0 :=
  box27686_8_gram972_run0_eq

private def box27686_8_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram972_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram972_left : Option (Grid 12) := box27686_8_gram972_leftRows.map Grid.ofRows
private theorem box27686_8_gram972_left_eq : splitChild? row27686Orientation.signs box27686_8_gram972_run0 0 0 3 7 (72908962913483) false = box27686_8_gram972_left := by decide +kernel

private def box27686_8_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram972_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram972_right : Option (Grid 12) := box27686_8_gram972_rightRows.map Grid.ofRows
private theorem box27686_8_gram972_right_eq : splitChild? row27686Orientation.signs box27686_8_gram972_run0 0 0 3 7 (72908962913483) true = box27686_8_gram972_right := by decide +kernel

private def box27686_8_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram972_left.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031))).map Grid.toRows)
private def box27686_8_gram973_run0 : Option (Grid 12) := box27686_8_gram973_run0Rows.map Grid.ofRows
private theorem box27686_8_gram973_run0_eq : (box27686_8_gram972_left.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031)) = box27686_8_gram973_run0 := by decide +kernel

private theorem box27686_8_gram973_run : box27686_8_gram972_left.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031) = box27686_8_gram973_run0 :=
  box27686_8_gram973_run0_eq

def box27686_8_gram973 : Tree 12 := .close 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031
private theorem box27686_8_gram973_checked : box27686_8_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram972_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram973_run (by decide +kernel)

private def box27686_8_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram972_right.bind (run row27686Orientation.signs 12 0x321021a7a273a37232712130321032a721a7a2732173a371))).map Grid.toRows)
private def box27686_8_gram974_run0 : Option (Grid 12) := box27686_8_gram974_run0Rows.map Grid.ofRows
private theorem box27686_8_gram974_run0_eq : (box27686_8_gram972_right.bind (run row27686Orientation.signs 12 0x321021a7a273a37232712130321032a721a7a2732173a371)) = box27686_8_gram974_run0 := by decide +kernel

private theorem box27686_8_gram974_run : box27686_8_gram972_right.bind (run row27686Orientation.signs 12 0x321021a7a273a37232712130321032a721a7a2732173a371) = box27686_8_gram974_run0 :=
  box27686_8_gram974_run0_eq

def box27686_8_gram974 : Tree 12 := .close 12 0x321021a7a273a37232712130321032a721a7a2732173a371
private theorem box27686_8_gram974_checked : box27686_8_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram972_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram974_run (by decide +kernel)

def box27686_8_gram972 : Tree 12 := .split 3 0x32a0a273a072 3 7 (72908962913483) box27686_8_gram973 box27686_8_gram974
private theorem box27686_8_gram972_checked : box27686_8_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram971_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram972_run box27686_8_gram972_left_eq box27686_8_gram972_right_eq box27686_8_gram973_checked box27686_8_gram974_checked

private def box27686_8_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram971_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_8_gram975_run0 : Option (Grid 12) := box27686_8_gram975_run0Rows.map Grid.ofRows
private theorem box27686_8_gram975_run0_eq : (box27686_8_gram971_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_8_gram975_run0 := by decide +kernel

private theorem box27686_8_gram975_run : box27686_8_gram971_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_8_gram975_run0 :=
  box27686_8_gram975_run0_eq

def box27686_8_gram975 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_8_gram975_checked : box27686_8_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram971_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram975_run (by decide +kernel)

def box27686_8_gram971 : Tree 12 := .split 2 0x32707031 1 10 (173135527871782) box27686_8_gram972 box27686_8_gram975
private theorem box27686_8_gram971_checked : box27686_8_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram970_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram971_run box27686_8_gram971_left_eq box27686_8_gram971_right_eq box27686_8_gram972_checked box27686_8_gram975_checked

private def box27686_8_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram970_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a37132a0))).map Grid.toRows)
private def box27686_8_gram976_run0 : Option (Grid 12) := box27686_8_gram976_run0Rows.map Grid.ofRows
private theorem box27686_8_gram976_run0_eq : (box27686_8_gram970_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a37132a0)) = box27686_8_gram976_run0 := by decide +kernel

private theorem box27686_8_gram976_run : box27686_8_gram970_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a37132a0) = box27686_8_gram976_run0 :=
  box27686_8_gram976_run0_eq

def box27686_8_gram976 : Tree 12 := .close 6 0x312032a721a7a273a37132a0
private theorem box27686_8_gram976_checked : box27686_8_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram970_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram976_run (by decide +kernel)

def box27686_8_gram970 : Tree 12 := .split 11 0xa27332a0a273327070a2a072a031703171a575a3a273 1 7 (-43808320136721) box27686_8_gram971 box27686_8_gram976
private theorem box27686_8_gram970_checked : box27686_8_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram969_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram970_run box27686_8_gram970_left_eq box27686_8_gram970_right_eq box27686_8_gram971_checked box27686_8_gram976_checked

private def box27686_8_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram969_right.bind (run row27686Orientation.signs 22 0x321021a7a273a372a3212130321021a7a273321021a7a27332712130321032a7a3515341213043a732a7a273))).map Grid.toRows)
private def box27686_8_gram977_run0 : Option (Grid 12) := box27686_8_gram977_run0Rows.map Grid.ofRows
private theorem box27686_8_gram977_run0_eq : (box27686_8_gram969_right.bind (run row27686Orientation.signs 22 0x321021a7a273a372a3212130321021a7a273321021a7a27332712130321032a7a3515341213043a732a7a273)) = box27686_8_gram977_run0 := by decide +kernel

private theorem box27686_8_gram977_run : box27686_8_gram969_right.bind (run row27686Orientation.signs 22 0x321021a7a273a372a3212130321021a7a273321021a7a27332712130321032a7a3515341213043a732a7a273) = box27686_8_gram977_run0 :=
  box27686_8_gram977_run0_eq

def box27686_8_gram977 : Tree 12 := .close 22 0x321021a7a273a372a3212130321021a7a273321021a7a27332712130321032a7a3515341213043a732a7a273
private theorem box27686_8_gram977_checked : box27686_8_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram969_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram977_run (by decide +kernel)

def box27686_8_gram969 : Tree 12 := .split 6 0x54a1a17575a375a1a471a351 3 7 (84958179441322) box27686_8_gram970 box27686_8_gram977
theorem box27686_8_gram969_checked : box27686_8_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram893_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram969_run box27686_8_gram969_left_eq box27686_8_gram969_right_eq box27686_8_gram970_checked box27686_8_gram977_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
