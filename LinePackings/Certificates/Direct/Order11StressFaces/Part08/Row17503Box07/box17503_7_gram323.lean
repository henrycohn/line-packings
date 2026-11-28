module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram323_run : box17503_7_gram322_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram322_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram322_left

private def box17503_7_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram322_left 0 0 1 8 (148537777264360) false).map Grid.toRows)
private def box17503_7_gram323_left : Option (Grid 11) := box17503_7_gram323_leftRows.map Grid.ofRows
private theorem box17503_7_gram323_left_eq : splitChild? row17503Orientation.signs box17503_7_gram322_left 0 0 1 8 (148537777264360) false = box17503_7_gram323_left := by decide +kernel

private def box17503_7_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram322_left 0 0 1 8 (148537777264360) true).map Grid.toRows)
private def box17503_7_gram323_right : Option (Grid 11) := box17503_7_gram323_rightRows.map Grid.ofRows
private theorem box17503_7_gram323_right_eq : splitChild? row17503Orientation.signs box17503_7_gram322_left 0 0 1 8 (148537777264360) true = box17503_7_gram323_right := by decide +kernel

private def box17503_7_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram323_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_7_gram324_run0 : Option (Grid 11) := box17503_7_gram324_run0Rows.map Grid.ofRows
private theorem box17503_7_gram324_run0_eq : (box17503_7_gram323_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_7_gram324_run0 := by decide +kernel

private theorem box17503_7_gram324_run : box17503_7_gram323_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_7_gram324_run0 :=
  box17503_7_gram324_run0_eq

def box17503_7_gram324 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_7_gram324_checked : box17503_7_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram323_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram324_run (by decide +kernel)

private theorem box17503_7_gram325_run : box17503_7_gram323_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram323_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram323_right

private def box17503_7_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram323_right 0 0 1 10 (20257553397646) false).map Grid.toRows)
private def box17503_7_gram325_left : Option (Grid 11) := box17503_7_gram325_leftRows.map Grid.ofRows
private theorem box17503_7_gram325_left_eq : splitChild? row17503Orientation.signs box17503_7_gram323_right 0 0 1 10 (20257553397646) false = box17503_7_gram325_left := by decide +kernel

private def box17503_7_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram323_right 0 0 1 10 (20257553397646) true).map Grid.toRows)
private def box17503_7_gram325_right : Option (Grid 11) := box17503_7_gram325_rightRows.map Grid.ofRows
private theorem box17503_7_gram325_right_eq : splitChild? row17503Orientation.signs box17503_7_gram323_right 0 0 1 10 (20257553397646) true = box17503_7_gram325_right := by decide +kernel

private def box17503_7_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram325_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_7_gram326_run0 : Option (Grid 11) := box17503_7_gram326_run0Rows.map Grid.ofRows
private theorem box17503_7_gram326_run0_eq : (box17503_7_gram325_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_7_gram326_run0 := by decide +kernel

private theorem box17503_7_gram326_run : box17503_7_gram325_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_7_gram326_run0 :=
  box17503_7_gram326_run0_eq

def box17503_7_gram326 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_7_gram326_checked : box17503_7_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram325_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram326_run (by decide +kernel)

private theorem box17503_7_gram327_run : box17503_7_gram325_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram325_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram325_right

private def box17503_7_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram325_right 0 0 8 10 (-70943010843553) false).map Grid.toRows)
private def box17503_7_gram327_left : Option (Grid 11) := box17503_7_gram327_leftRows.map Grid.ofRows
private theorem box17503_7_gram327_left_eq : splitChild? row17503Orientation.signs box17503_7_gram325_right 0 0 8 10 (-70943010843553) false = box17503_7_gram327_left := by decide +kernel

private def box17503_7_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram325_right 0 0 8 10 (-70943010843553) true).map Grid.toRows)
private def box17503_7_gram327_right : Option (Grid 11) := box17503_7_gram327_rightRows.map Grid.ofRows
private theorem box17503_7_gram327_right_eq : splitChild? row17503Orientation.signs box17503_7_gram325_right 0 0 8 10 (-70943010843553) true = box17503_7_gram327_right := by decide +kernel

private def box17503_7_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram327_left.bind (run row17503Orientation.signs 8 0xa291a25121a021a99276a97474a172a197817451a25121a071a8a1875187a087918375a154a1a071a25181a75187708387a171a887a575a1518353a851a8a381))).map Grid.toRows)
private def box17503_7_gram328_run0 : Option (Grid 11) := box17503_7_gram328_run0Rows.map Grid.ofRows
private theorem box17503_7_gram328_run0_eq : (box17503_7_gram327_left.bind (run row17503Orientation.signs 8 0xa291a25121a021a99276a97474a172a197817451a25121a071a8a1875187a087918375a154a1a071a25181a75187708387a171a887a575a1518353a851a8a381)) = box17503_7_gram328_run0 := by decide +kernel

private def box17503_7_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram328_run0.bind (run row17503Orientation.signs 8 0xa291a25121a021a99276a97474a172a197817451a25121a071a8a1875187a087918375a154a1a071a25181a751877083))).map Grid.toRows)
private def box17503_7_gram328_run8 : Option (Grid 11) := box17503_7_gram328_run8Rows.map Grid.ofRows
private theorem box17503_7_gram328_run8_eq : (box17503_7_gram328_run0.bind (run row17503Orientation.signs 8 0xa291a25121a021a99276a97474a172a197817451a25121a071a8a1875187a087918375a154a1a071a25181a751877083)) = box17503_7_gram328_run8 := by decide +kernel

private def box17503_7_gram328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram328_run8.bind (run row17503Orientation.signs 8 0xa291a25121a021a99276a97474a172a197817451a25121a071a8a1875187a087))).map Grid.toRows)
private def box17503_7_gram328_run16 : Option (Grid 11) := box17503_7_gram328_run16Rows.map Grid.ofRows
private theorem box17503_7_gram328_run16_eq : (box17503_7_gram328_run8.bind (run row17503Orientation.signs 8 0xa291a25121a021a99276a97474a172a197817451a25121a071a8a1875187a087)) = box17503_7_gram328_run16 := by decide +kernel

private def box17503_7_gram328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram328_run16.bind (run row17503Orientation.signs 8 0xa291a25121a021a99276a97474a172a1))).map Grid.toRows)
private def box17503_7_gram328_run24 : Option (Grid 11) := box17503_7_gram328_run24Rows.map Grid.ofRows
private theorem box17503_7_gram328_run24_eq : (box17503_7_gram328_run16.bind (run row17503Orientation.signs 8 0xa291a25121a021a99276a97474a172a1)) = box17503_7_gram328_run24 := by decide +kernel

private theorem box17503_7_gram328_run : box17503_7_gram327_left.bind (run row17503Orientation.signs 32 0xa291a25121a021a99276a97474a172a197817451a25121a071a8a1875187a087918375a154a1a071a25181a75187708387a171a887a575a1518353a851a8a381) = box17503_7_gram328_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa291a25121a021a99276a97474a172a197817451a25121a071a8a1875187a087918375a154a1a071a25181a75187708387a171a887a575a1518353a851a8a381 box17503_7_gram328_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa291a25121a021a99276a97474a172a197817451a25121a071a8a1875187a087918375a154a1a071a25181a751877083 box17503_7_gram328_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa291a25121a021a99276a97474a172a197817451a25121a071a8a1875187a087 box17503_7_gram328_run16_eq (box17503_7_gram328_run24_eq)))

def box17503_7_gram328 : Tree 11 := .close 32 0xa291a25121a021a99276a97474a172a197817451a25121a071a8a1875187a087918375a154a1a071a25181a75187708387a171a887a575a1518353a851a8a381
private theorem box17503_7_gram328_checked : box17503_7_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram327_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram328_run (by decide +kernel)

private def box17503_7_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram327_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_7_gram329_run0 : Option (Grid 11) := box17503_7_gram329_run0Rows.map Grid.ofRows
private theorem box17503_7_gram329_run0_eq : (box17503_7_gram327_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_7_gram329_run0 := by decide +kernel

private theorem box17503_7_gram329_run : box17503_7_gram327_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_7_gram329_run0 :=
  box17503_7_gram329_run0_eq

def box17503_7_gram329 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_7_gram329_checked : box17503_7_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram327_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram329_run (by decide +kernel)

def box17503_7_gram327 : Tree 11 := .split 0 0x0 8 10 (-70943010843553) box17503_7_gram328 box17503_7_gram329
private theorem box17503_7_gram327_checked : box17503_7_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram325_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram327_run box17503_7_gram327_left_eq box17503_7_gram327_right_eq box17503_7_gram328_checked box17503_7_gram329_checked

def box17503_7_gram325 : Tree 11 := .split 0 0x0 1 10 (20257553397646) box17503_7_gram326 box17503_7_gram327
private theorem box17503_7_gram325_checked : box17503_7_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram323_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram325_run box17503_7_gram325_left_eq box17503_7_gram325_right_eq box17503_7_gram326_checked box17503_7_gram327_checked

def box17503_7_gram323 : Tree 11 := .split 0 0x0 1 8 (148537777264360) box17503_7_gram324 box17503_7_gram325
theorem box17503_7_gram323_checked : box17503_7_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram322_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram323_run box17503_7_gram323_left_eq box17503_7_gram323_right_eq box17503_7_gram324_checked box17503_7_gram325_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
