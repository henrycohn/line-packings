module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

/-! # Gram checks for row 5674 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram71_left.bind (run row5674Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5674_7_gram72_run0 : Option (Grid 12) := box5674_7_gram72_run0Rows.map Grid.ofRows
private theorem box5674_7_gram72_run0_eq : (box5674_7_gram71_left.bind (run row5674Orientation.signs 1 0x9073)) = box5674_7_gram72_run0 := by decide +kernel

private theorem box5674_7_gram72_run : box5674_7_gram71_left.bind (run row5674Orientation.signs 1 0x9073) = box5674_7_gram72_run0 :=
  box5674_7_gram72_run0_eq

private def box5674_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram72_run0 0 0 7 9 (-67545793703079) false).map Grid.toRows)
private def box5674_7_gram72_left : Option (Grid 12) := box5674_7_gram72_leftRows.map Grid.ofRows
private theorem box5674_7_gram72_left_eq : splitChild? row5674Orientation.signs box5674_7_gram72_run0 0 0 7 9 (-67545793703079) false = box5674_7_gram72_left := by decide +kernel

private def box5674_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram72_run0 0 0 7 9 (-67545793703079) true).map Grid.toRows)
private def box5674_7_gram72_right : Option (Grid 12) := box5674_7_gram72_rightRows.map Grid.ofRows
private theorem box5674_7_gram72_right_eq : splitChild? row5674Orientation.signs box5674_7_gram72_run0 0 0 7 9 (-67545793703079) true = box5674_7_gram72_right := by decide +kernel

private theorem box5674_7_gram73_run : box5674_7_gram72_left.bind (run row5674Orientation.signs 0 0x0) = box5674_7_gram72_left :=
  run_from_zero row5674Orientation.signs 0 box5674_7_gram72_left

private def box5674_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram72_left 0 0 1 9 (63942655578427) false).map Grid.toRows)
private def box5674_7_gram73_left : Option (Grid 12) := box5674_7_gram73_leftRows.map Grid.ofRows
private theorem box5674_7_gram73_left_eq : splitChild? row5674Orientation.signs box5674_7_gram72_left 0 0 1 9 (63942655578427) false = box5674_7_gram73_left := by decide +kernel

private def box5674_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram72_left 0 0 1 9 (63942655578427) true).map Grid.toRows)
private def box5674_7_gram73_right : Option (Grid 12) := box5674_7_gram73_rightRows.map Grid.ofRows
private theorem box5674_7_gram73_right_eq : splitChild? row5674Orientation.signs box5674_7_gram72_left 0 0 1 9 (63942655578427) true = box5674_7_gram73_right := by decide +kernel

private theorem box5674_7_gram74_run : box5674_7_gram73_left.bind (run row5674Orientation.signs 0 0x0) = box5674_7_gram73_left :=
  run_from_zero row5674Orientation.signs 0 box5674_7_gram73_left

private def box5674_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram73_left 0 0 3 9 (-167382825374790) false).map Grid.toRows)
private def box5674_7_gram74_left : Option (Grid 12) := box5674_7_gram74_leftRows.map Grid.ofRows
private theorem box5674_7_gram74_left_eq : splitChild? row5674Orientation.signs box5674_7_gram73_left 0 0 3 9 (-167382825374790) false = box5674_7_gram74_left := by decide +kernel

private def box5674_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram73_left 0 0 3 9 (-167382825374790) true).map Grid.toRows)
private def box5674_7_gram74_right : Option (Grid 12) := box5674_7_gram74_rightRows.map Grid.ofRows
private theorem box5674_7_gram74_right_eq : splitChild? row5674Orientation.signs box5674_7_gram73_left 0 0 3 9 (-167382825374790) true = box5674_7_gram74_right := by decide +kernel

private def box5674_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram74_left.bind (run row5674Orientation.signs 4 0x6097769390739063))).map Grid.toRows)
private def box5674_7_gram75_run0 : Option (Grid 12) := box5674_7_gram75_run0Rows.map Grid.ofRows
private theorem box5674_7_gram75_run0_eq : (box5674_7_gram74_left.bind (run row5674Orientation.signs 4 0x6097769390739063)) = box5674_7_gram75_run0 := by decide +kernel

private theorem box5674_7_gram75_run : box5674_7_gram74_left.bind (run row5674Orientation.signs 4 0x6097769390739063) = box5674_7_gram75_run0 :=
  box5674_7_gram75_run0_eq

private def box5674_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram75_run0 0 0 7 9 (-90745389818229) false).map Grid.toRows)
private def box5674_7_gram75_left : Option (Grid 12) := box5674_7_gram75_leftRows.map Grid.ofRows
private theorem box5674_7_gram75_left_eq : splitChild? row5674Orientation.signs box5674_7_gram75_run0 0 0 7 9 (-90745389818229) false = box5674_7_gram75_left := by decide +kernel

private def box5674_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram75_run0 0 0 7 9 (-90745389818229) true).map Grid.toRows)
private def box5674_7_gram75_right : Option (Grid 12) := box5674_7_gram75_rightRows.map Grid.ofRows
private theorem box5674_7_gram75_right_eq : splitChild? row5674Orientation.signs box5674_7_gram75_run0 0 0 7 9 (-90745389818229) true = box5674_7_gram75_right := by decide +kernel

private def box5674_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram75_left.bind (run row5674Orientation.signs 5 0xa173a063a697a3977196))).map Grid.toRows)
private def box5674_7_gram76_run0 : Option (Grid 12) := box5674_7_gram76_run0Rows.map Grid.ofRows
private theorem box5674_7_gram76_run0_eq : (box5674_7_gram75_left.bind (run row5674Orientation.signs 5 0xa173a063a697a3977196)) = box5674_7_gram76_run0 := by decide +kernel

private theorem box5674_7_gram76_run : box5674_7_gram75_left.bind (run row5674Orientation.signs 5 0xa173a063a697a3977196) = box5674_7_gram76_run0 :=
  box5674_7_gram76_run0_eq

private def box5674_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram76_run0 0 0 3 9 (-187063097884383) false).map Grid.toRows)
private def box5674_7_gram76_left : Option (Grid 12) := box5674_7_gram76_leftRows.map Grid.ofRows
private theorem box5674_7_gram76_left_eq : splitChild? row5674Orientation.signs box5674_7_gram76_run0 0 0 3 9 (-187063097884383) false = box5674_7_gram76_left := by decide +kernel

private def box5674_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram76_run0 0 0 3 9 (-187063097884383) true).map Grid.toRows)
private def box5674_7_gram76_right : Option (Grid 12) := box5674_7_gram76_rightRows.map Grid.ofRows
private theorem box5674_7_gram76_right_eq : splitChild? row5674Orientation.signs box5674_7_gram76_run0 0 0 3 9 (-187063097884383) true = box5674_7_gram76_right := by decide +kernel

private def box5674_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram76_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_7_gram77_run0 : Option (Grid 12) := box5674_7_gram77_run0Rows.map Grid.ofRows
private theorem box5674_7_gram77_run0_eq : (box5674_7_gram76_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_7_gram77_run0 := by decide +kernel

private theorem box5674_7_gram77_run : box5674_7_gram76_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_7_gram77_run0 :=
  box5674_7_gram77_run0_eq

def box5674_7_gram77 : Tree 12 := .close 1 0x9031
private theorem box5674_7_gram77_checked : box5674_7_gram77.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram76_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram77_run (by decide +kernel)

private def box5674_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram76_right.bind (run row5674Orientation.signs 8 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a29192612190a697a097a176769391739063))).map Grid.toRows)
private def box5674_7_gram78_run0 : Option (Grid 12) := box5674_7_gram78_run0Rows.map Grid.ofRows
private theorem box5674_7_gram78_run0_eq : (box5674_7_gram76_right.bind (run row5674Orientation.signs 8 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a29192612190a697a097a176769391739063)) = box5674_7_gram78_run0 := by decide +kernel

private def box5674_7_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram78_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a291))).map Grid.toRows)
private def box5674_7_gram78_run8 : Option (Grid 12) := box5674_7_gram78_run8Rows.map Grid.ofRows
private theorem box5674_7_gram78_run8_eq : (box5674_7_gram78_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a291)) = box5674_7_gram78_run8 := by decide +kernel

private def box5674_7_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram78_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a275907290a29595a250a2a092))).map Grid.toRows)
private def box5674_7_gram78_run16 : Option (Grid 12) := box5674_7_gram78_run16Rows.map Grid.ofRows
private theorem box5674_7_gram78_run16_eq : (box5674_7_gram78_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a275907290a29595a250a2a092)) = box5674_7_gram78_run16 := by decide +kernel

private def box5674_7_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram78_run16.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_7_gram78_run24 : Option (Grid 12) := box5674_7_gram78_run24Rows.map Grid.ofRows
private theorem box5674_7_gram78_run24_eq : (box5674_7_gram78_run16.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_7_gram78_run24 := by decide +kernel

private theorem box5674_7_gram78_run : box5674_7_gram76_right.bind (run row5674Orientation.signs 25 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a29192612190a697a097a176769391739063) = box5674_7_gram78_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a29192612190a697a097a176769391739063 box5674_7_gram78_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a291 box5674_7_gram78_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a29595a275907290a29595a250a2a092 box5674_7_gram78_run16_eq (box5674_7_gram78_run24_eq)))

def box5674_7_gram78 : Tree 12 := .close 25 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a29192612190a697a097a176769391739063
private theorem box5674_7_gram78_checked : box5674_7_gram78.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram76_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram78_run (by decide +kernel)

def box5674_7_gram76 : Tree 12 := .split 5 0xa173a063a697a3977196 3 9 (-187063097884383) box5674_7_gram77 box5674_7_gram78
private theorem box5674_7_gram76_checked : box5674_7_gram76.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram75_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram76_run box5674_7_gram76_left_eq box5674_7_gram76_right_eq box5674_7_gram77_checked box5674_7_gram78_checked

private def box5674_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram75_right.bind (run row5674Orientation.signs 8 0x72a5a29575907290a2979076769395a2509292617290219061309310a297609790767693976391639261729021909130613093106097907676939073))).map Grid.toRows)
private def box5674_7_gram79_run0 : Option (Grid 12) := box5674_7_gram79_run0Rows.map Grid.ofRows
private theorem box5674_7_gram79_run0_eq : (box5674_7_gram75_right.bind (run row5674Orientation.signs 8 0x72a5a29575907290a2979076769395a2509292617290219061309310a297609790767693976391639261729021909130613093106097907676939073)) = box5674_7_gram79_run0 := by decide +kernel

private def box5674_7_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram79_run0.bind (run row5674Orientation.signs 8 0x72a5a29575907290a2979076769395a2509292617290219061309310a2976097907676939763916392617290))).map Grid.toRows)
private def box5674_7_gram79_run8 : Option (Grid 12) := box5674_7_gram79_run8Rows.map Grid.ofRows
private theorem box5674_7_gram79_run8_eq : (box5674_7_gram79_run0.bind (run row5674Orientation.signs 8 0x72a5a29575907290a2979076769395a2509292617290219061309310a2976097907676939763916392617290)) = box5674_7_gram79_run8 := by decide +kernel

private def box5674_7_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram79_run8.bind (run row5674Orientation.signs 8 0x72a5a29575907290a2979076769395a2509292617290219061309310))).map Grid.toRows)
private def box5674_7_gram79_run16 : Option (Grid 12) := box5674_7_gram79_run16Rows.map Grid.ofRows
private theorem box5674_7_gram79_run16_eq : (box5674_7_gram79_run8.bind (run row5674Orientation.signs 8 0x72a5a29575907290a2979076769395a2509292617290219061309310)) = box5674_7_gram79_run16 := by decide +kernel

private def box5674_7_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram79_run16.bind (run row5674Orientation.signs 6 0x72a5a29575907290a2979076))).map Grid.toRows)
private def box5674_7_gram79_run24 : Option (Grid 12) := box5674_7_gram79_run24Rows.map Grid.ofRows
private theorem box5674_7_gram79_run24_eq : (box5674_7_gram79_run16.bind (run row5674Orientation.signs 6 0x72a5a29575907290a2979076)) = box5674_7_gram79_run24 := by decide +kernel

private theorem box5674_7_gram79_run : box5674_7_gram75_right.bind (run row5674Orientation.signs 30 0x72a5a29575907290a2979076769395a2509292617290219061309310a297609790767693976391639261729021909130613093106097907676939073) = box5674_7_gram79_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0x72a5a29575907290a2979076769395a2509292617290219061309310a297609790767693976391639261729021909130613093106097907676939073 box5674_7_gram79_run0_eq (run_from_eq row5674Orientation.signs 8 14 0x72a5a29575907290a2979076769395a2509292617290219061309310a2976097907676939763916392617290 box5674_7_gram79_run8_eq (run_from_eq row5674Orientation.signs 8 6 0x72a5a29575907290a2979076769395a2509292617290219061309310 box5674_7_gram79_run16_eq (box5674_7_gram79_run24_eq)))

def box5674_7_gram79 : Tree 12 := .close 30 0x72a5a29575907290a2979076769395a2509292617290219061309310a297609790767693976391639261729021909130613093106097907676939073
private theorem box5674_7_gram79_checked : box5674_7_gram79.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram75_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram79_run (by decide +kernel)

def box5674_7_gram75 : Tree 12 := .split 4 0x6097769390739063 7 9 (-90745389818229) box5674_7_gram76 box5674_7_gram79
private theorem box5674_7_gram75_checked : box5674_7_gram75.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram74_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram75_run box5674_7_gram75_left_eq box5674_7_gram75_right_eq box5674_7_gram76_checked box5674_7_gram79_checked

private def box5674_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram74_right.bind (run row5674Orientation.signs 3 0x719676939063))).map Grid.toRows)
private def box5674_7_gram80_run0 : Option (Grid 12) := box5674_7_gram80_run0Rows.map Grid.ofRows
private theorem box5674_7_gram80_run0_eq : (box5674_7_gram74_right.bind (run row5674Orientation.signs 3 0x719676939063)) = box5674_7_gram80_run0 := by decide +kernel

private theorem box5674_7_gram80_run : box5674_7_gram74_right.bind (run row5674Orientation.signs 3 0x719676939063) = box5674_7_gram80_run0 :=
  box5674_7_gram80_run0_eq

private def box5674_7_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram80_run0 0 0 7 9 (-90745389818229) false).map Grid.toRows)
private def box5674_7_gram80_left : Option (Grid 12) := box5674_7_gram80_leftRows.map Grid.ofRows
private theorem box5674_7_gram80_left_eq : splitChild? row5674Orientation.signs box5674_7_gram80_run0 0 0 7 9 (-90745389818229) false = box5674_7_gram80_left := by decide +kernel

private def box5674_7_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram80_run0 0 0 7 9 (-90745389818229) true).map Grid.toRows)
private def box5674_7_gram80_right : Option (Grid 12) := box5674_7_gram80_rightRows.map Grid.ofRows
private theorem box5674_7_gram80_right_eq : splitChild? row5674Orientation.signs box5674_7_gram80_run0 0 0 7 9 (-90745389818229) true = box5674_7_gram80_right := by decide +kernel

private def box5674_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram80_left.bind (run row5674Orientation.signs 2 0xa173a397))).map Grid.toRows)
private def box5674_7_gram81_run0 : Option (Grid 12) := box5674_7_gram81_run0Rows.map Grid.ofRows
private theorem box5674_7_gram81_run0_eq : (box5674_7_gram80_left.bind (run row5674Orientation.signs 2 0xa173a397)) = box5674_7_gram81_run0 := by decide +kernel

private theorem box5674_7_gram81_run : box5674_7_gram80_left.bind (run row5674Orientation.signs 2 0xa173a397) = box5674_7_gram81_run0 :=
  box5674_7_gram81_run0_eq

private def box5674_7_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram81_run0 0 0 1 9 (42544628525603) false).map Grid.toRows)
private def box5674_7_gram81_left : Option (Grid 12) := box5674_7_gram81_leftRows.map Grid.ofRows
private theorem box5674_7_gram81_left_eq : splitChild? row5674Orientation.signs box5674_7_gram81_run0 0 0 1 9 (42544628525603) false = box5674_7_gram81_left := by decide +kernel

private def box5674_7_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram81_run0 0 0 1 9 (42544628525603) true).map Grid.toRows)
private def box5674_7_gram81_right : Option (Grid 12) := box5674_7_gram81_rightRows.map Grid.ofRows
private theorem box5674_7_gram81_right_eq : splitChild? row5674Orientation.signs box5674_7_gram81_run0 0 0 1 9 (42544628525603) true = box5674_7_gram81_right := by decide +kernel

private def box5674_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram81_left.bind (run row5674Orientation.signs 8 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a29192612190a295a17395a2a29192617190))).map Grid.toRows)
private def box5674_7_gram82_run0 : Option (Grid 12) := box5674_7_gram82_run0Rows.map Grid.ofRows
private theorem box5674_7_gram82_run0_eq : (box5674_7_gram81_left.bind (run row5674Orientation.signs 8 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a29192612190a295a17395a2a29192617190)) = box5674_7_gram82_run0 := by decide +kernel

private def box5674_7_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram82_run0.bind (run row5674Orientation.signs 8 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a291))).map Grid.toRows)
private def box5674_7_gram82_run8 : Option (Grid 12) := box5674_7_gram82_run8Rows.map Grid.ofRows
private theorem box5674_7_gram82_run8_eq : (box5674_7_gram82_run0.bind (run row5674Orientation.signs 8 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a291)) = box5674_7_gram82_run8 := by decide +kernel

private def box5674_7_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram82_run8.bind (run row5674Orientation.signs 8 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032))).map Grid.toRows)
private def box5674_7_gram82_run16 : Option (Grid 12) := box5674_7_gram82_run16Rows.map Grid.ofRows
private theorem box5674_7_gram82_run16_eq : (box5674_7_gram82_run8.bind (run row5674Orientation.signs 8 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032)) = box5674_7_gram82_run16 := by decide +kernel

private def box5674_7_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram82_run16.bind (run row5674Orientation.signs 8 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210))).map Grid.toRows)
private def box5674_7_gram82_run24 : Option (Grid 12) := box5674_7_gram82_run24Rows.map Grid.ofRows
private theorem box5674_7_gram82_run24_eq : (box5674_7_gram82_run16.bind (run row5674Orientation.signs 8 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210)) = box5674_7_gram82_run24 := by decide +kernel

private def box5674_7_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram82_run24.bind (run row5674Orientation.signs 8 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a2))).map Grid.toRows)
private def box5674_7_gram82_run32 : Option (Grid 12) := box5674_7_gram82_run32Rows.map Grid.ofRows
private theorem box5674_7_gram82_run32_eq : (box5674_7_gram82_run24.bind (run row5674Orientation.signs 8 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a2)) = box5674_7_gram82_run32 := by decide +kernel

private def box5674_7_gram82_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram82_run32.bind (run row5674Orientation.signs 8 0x71327291926121303210329772a5a295))).map Grid.toRows)
private def box5674_7_gram82_run40 : Option (Grid 12) := box5674_7_gram82_run40Rows.map Grid.ofRows
private theorem box5674_7_gram82_run40_eq : (box5674_7_gram82_run32.bind (run row5674Orientation.signs 8 0x71327291926121303210329772a5a295)) = box5674_7_gram82_run40 := by decide +kernel

private theorem box5674_7_gram82_run : box5674_7_gram81_left.bind (run row5674Orientation.signs 48 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a29192612190a295a17395a2a29192617190) = box5674_7_gram82_run40 :=
  run_from_eq row5674Orientation.signs 8 40 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a29192612190a295a17395a2a29192617190 box5674_7_gram82_run0_eq (run_from_eq row5674Orientation.signs 8 32 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a291 box5674_7_gram82_run8_eq (run_from_eq row5674Orientation.signs 8 24 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032 box5674_7_gram82_run16_eq (run_from_eq row5674Orientation.signs 8 16 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210 box5674_7_gram82_run24_eq (run_from_eq row5674Orientation.signs 8 8 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a2 box5674_7_gram82_run32_eq (box5674_7_gram82_run40_eq)))))

def box5674_7_gram82 : Tree 12 := .close 48 0x71327291926121303210329772a5a29595a2a2919261759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a29192612190a295a17395a2a29192617190
private theorem box5674_7_gram82_checked : box5674_7_gram82.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram81_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram82_run (by decide +kernel)

private theorem box5674_7_gram83_run : box5674_7_gram81_right.bind (run row5674Orientation.signs 0 0x0) = box5674_7_gram81_right :=
  run_from_zero row5674Orientation.signs 0 box5674_7_gram81_right

private def box5674_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram81_right 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5674_7_gram83_left : Option (Grid 12) := box5674_7_gram83_leftRows.map Grid.ofRows
private theorem box5674_7_gram83_left_eq : splitChild? row5674Orientation.signs box5674_7_gram81_right 0 0 3 9 (-147702552865197) false = box5674_7_gram83_left := by decide +kernel

private def box5674_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram81_right 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5674_7_gram83_right : Option (Grid 12) := box5674_7_gram83_rightRows.map Grid.ofRows
private theorem box5674_7_gram83_right_eq : splitChild? row5674Orientation.signs box5674_7_gram81_right 0 0 3 9 (-147702552865197) true = box5674_7_gram83_right := by decide +kernel

private def box5674_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram83_left.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796b396b073b263b062b932b796b396b243b93242903210b39660737163b93242914091326121907693b293907390634391))).map Grid.toRows)
private def box5674_7_gram84_run0 : Option (Grid 12) := box5674_7_gram84_run0Rows.map Grid.ofRows
private theorem box5674_7_gram84_run0_eq : (box5674_7_gram83_left.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796b396b073b263b062b932b796b396b243b93242903210b39660737163b93242914091326121907693b293907390634391)) = box5674_7_gram84_run0 := by decide +kernel

private def box5674_7_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram84_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796b396b073b263b062b932b796b396b243b93242903210b39660737163b9324291))).map Grid.toRows)
private def box5674_7_gram84_run8 : Option (Grid 12) := box5674_7_gram84_run8Rows.map Grid.ofRows
private theorem box5674_7_gram84_run8_eq : (box5674_7_gram84_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796b396b073b263b062b932b796b396b243b93242903210b39660737163b9324291)) = box5674_7_gram84_run8 := by decide +kernel

private def box5674_7_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram84_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796b396b073b263b062b932b796b396b243))).map Grid.toRows)
private def box5674_7_gram84_run16 : Option (Grid 12) := box5674_7_gram84_run16Rows.map Grid.ofRows
private theorem box5674_7_gram84_run16_eq : (box5674_7_gram84_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796b396b073b263b062b932b796b396b243)) = box5674_7_gram84_run16 := by decide +kernel

private def box5674_7_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram84_run16.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796))).map Grid.toRows)
private def box5674_7_gram84_run24 : Option (Grid 12) := box5674_7_gram84_run24Rows.map Grid.ofRows
private theorem box5674_7_gram84_run24_eq : (box5674_7_gram84_run16.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796)) = box5674_7_gram84_run24 := by decide +kernel

private def box5674_7_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram84_run24.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8))).map Grid.toRows)
private def box5674_7_gram84_run32 : Option (Grid 12) := box5674_7_gram84_run32Rows.map Grid.ofRows
private theorem box5674_7_gram84_run32_eq : (box5674_7_gram84_run24.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8)) = box5674_7_gram84_run32 := by decide +kernel

private def box5674_7_gram84_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram84_run32.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8))).map Grid.toRows)
private def box5674_7_gram84_run40 : Option (Grid 12) := box5674_7_gram84_run40Rows.map Grid.ofRows
private theorem box5674_7_gram84_run40_eq : (box5674_7_gram84_run32.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8)) = box5674_7_gram84_run40 := by decide +kernel

private def box5674_7_gram84_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram84_run40.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8))).map Grid.toRows)
private def box5674_7_gram84_run48 : Option (Grid 12) := box5674_7_gram84_run48Rows.map Grid.ofRows
private theorem box5674_7_gram84_run48_eq : (box5674_7_gram84_run40.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8)) = box5674_7_gram84_run48 := by decide +kernel

private def box5674_7_gram84_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram84_run48.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396))).map Grid.toRows)
private def box5674_7_gram84_run56 : Option (Grid 12) := box5674_7_gram84_run56Rows.map Grid.ofRows
private theorem box5674_7_gram84_run56_eq : (box5674_7_gram84_run48.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b430b796b396)) = box5674_7_gram84_run56 := by decide +kernel

private def box5674_7_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram84_run56.bind (run row5674Orientation.signs 4 0x321021b6b1848174))).map Grid.toRows)
private def box5674_7_gram84_run64 : Option (Grid 12) := box5674_7_gram84_run64Rows.map Grid.ofRows
private theorem box5674_7_gram84_run64_eq : (box5674_7_gram84_run56.bind (run row5674Orientation.signs 4 0x321021b6b1848174)) = box5674_7_gram84_run64 := by decide +kernel

private theorem box5674_7_gram84_run : box5674_7_gram83_left.bind (run row5674Orientation.signs 68 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796b396b073b263b062b932b796b396b243b93242903210b39660737163b93242914091326121907693b293907390634391) = box5674_7_gram84_run64 :=
  run_from_eq row5674Orientation.signs 8 60 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796b396b073b263b062b932b796b396b243b93242903210b39660737163b93242914091326121907693b293907390634391 box5674_7_gram84_run0_eq (run_from_eq row5674Orientation.signs 8 52 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796b396b073b263b062b932b796b396b243b93242903210b39660737163b9324291 box5674_7_gram84_run8_eq (run_from_eq row5674Orientation.signs 8 44 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796b396b073b263b062b932b796b396b243 box5674_7_gram84_run16_eq (run_from_eq row5674Orientation.signs 8 36 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796 box5674_7_gram84_run24_eq (run_from_eq row5674Orientation.signs 8 28 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8 box5674_7_gram84_run32_eq (run_from_eq row5674Orientation.signs 8 20 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8 box5674_7_gram84_run40_eq (run_from_eq row5674Orientation.signs 8 12 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8 box5674_7_gram84_run48_eq (run_from_eq row5674Orientation.signs 8 4 0x321021b6b1848174b43074b8b062b291b031b430b796b396 box5674_7_gram84_run56_eq (box5674_7_gram84_run64_eq))))))))

def box5674_7_gram84 : Tree 12 := .close 68 0x321021b6b1848174b43074b8b062b291b031b430b796b396b1848174b162b062b932b291b43074b8b796b1848174b062b932b291b43074b8b796b1848174b073b062b932b43074b8b796b396b073b263b062b932b430b796b396b073b263b062b932b796b396b243b93242903210b39660737163b93242914091326121907693b293907390634391
private theorem box5674_7_gram84_checked : box5674_7_gram84.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram83_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram84_run (by decide +kernel)

private def box5674_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram83_right.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2603275903210a295a293906395a25062603221303210a295a29395a221303210a295a29395a22130a397a29732967293))).map Grid.toRows)
private def box5674_7_gram85_run0 : Option (Grid 12) := box5674_7_gram85_run0Rows.map Grid.ofRows
private theorem box5674_7_gram85_run0_eq : (box5674_7_gram83_right.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2603275903210a295a293906395a25062603221303210a295a29395a221303210a295a29395a22130a397a29732967293)) = box5674_7_gram85_run0 := by decide +kernel

private def box5674_7_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram85_run0.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2603275903210a295a293906395a25062603221303210a295a29395a221303210))).map Grid.toRows)
private def box5674_7_gram85_run8 : Option (Grid 12) := box5674_7_gram85_run8Rows.map Grid.ofRows
private theorem box5674_7_gram85_run8_eq : (box5674_7_gram85_run0.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2603275903210a295a293906395a25062603221303210a295a29395a221303210)) = box5674_7_gram85_run8 := by decide +kernel

private def box5674_7_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram85_run8.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2603275903210a295a293906395a25062))).map Grid.toRows)
private def box5674_7_gram85_run16 : Option (Grid 12) := box5674_7_gram85_run16Rows.map Grid.ofRows
private theorem box5674_7_gram85_run16_eq : (box5674_7_gram85_run8.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2603275903210a295a293906395a25062)) = box5674_7_gram85_run16 := by decide +kernel

private def box5674_7_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram85_run16.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2))).map Grid.toRows)
private def box5674_7_gram85_run24 : Option (Grid 12) := box5674_7_gram85_run24Rows.map Grid.ofRows
private theorem box5674_7_gram85_run24_eq : (box5674_7_gram85_run16.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2)) = box5674_7_gram85_run24 := by decide +kernel

private def box5674_7_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram85_run24.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a27590))).map Grid.toRows)
private def box5674_7_gram85_run32 : Option (Grid 12) := box5674_7_gram85_run32Rows.map Grid.ofRows
private theorem box5674_7_gram85_run32_eq : (box5674_7_gram85_run24.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a27590)) = box5674_7_gram85_run32 := by decide +kernel

private def box5674_7_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram85_run32.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2))).map Grid.toRows)
private def box5674_7_gram85_run40 : Option (Grid 12) := box5674_7_gram85_run40Rows.map Grid.ofRows
private theorem box5674_7_gram85_run40_eq : (box5674_7_gram85_run32.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2)) = box5674_7_gram85_run40 := by decide +kernel

private def box5674_7_gram85_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram85_run40.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a26032))).map Grid.toRows)
private def box5674_7_gram85_run48 : Option (Grid 12) := box5674_7_gram85_run48Rows.map Grid.ofRows
private theorem box5674_7_gram85_run48_eq : (box5674_7_gram85_run40.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a26032)) = box5674_7_gram85_run48 := by decide +kernel

private def box5674_7_gram85_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram85_run48.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297))).map Grid.toRows)
private def box5674_7_gram85_run56 : Option (Grid 12) := box5674_7_gram85_run56Rows.map Grid.ofRows
private theorem box5674_7_gram85_run56_eq : (box5674_7_gram85_run48.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297)) = box5674_7_gram85_run56 := by decide +kernel

private def box5674_7_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram85_run56.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293))).map Grid.toRows)
private def box5674_7_gram85_run64 : Option (Grid 12) := box5674_7_gram85_run64Rows.map Grid.ofRows
private theorem box5674_7_gram85_run64_eq : (box5674_7_gram85_run56.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293)) = box5674_7_gram85_run64 := by decide +kernel

private def box5674_7_gram85_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram85_run64.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b93292617590213053203210))).map Grid.toRows)
private def box5674_7_gram85_run72 : Option (Grid 12) := box5674_7_gram85_run72Rows.map Grid.ofRows
private theorem box5674_7_gram85_run72_eq : (box5674_7_gram85_run64.bind (run row5674Orientation.signs 8 0x713221303210329772a5a29595b372937192b93292617590213053203210)) = box5674_7_gram85_run72 := by decide +kernel

private def box5674_7_gram85_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram85_run72.bind (run row5674Orientation.signs 7 0x713221303210329772a5a29595b3))).map Grid.toRows)
private def box5674_7_gram85_run80 : Option (Grid 12) := box5674_7_gram85_run80Rows.map Grid.ofRows
private theorem box5674_7_gram85_run80_eq : (box5674_7_gram85_run72.bind (run row5674Orientation.signs 7 0x713221303210329772a5a29595b3)) = box5674_7_gram85_run80 := by decide +kernel

private theorem box5674_7_gram85_run : box5674_7_gram83_right.bind (run row5674Orientation.signs 87 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2603275903210a295a293906395a25062603221303210a295a29395a221303210a295a29395a22130a397a29732967293) = box5674_7_gram85_run80 :=
  run_from_eq row5674Orientation.signs 8 79 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2603275903210a295a293906395a25062603221303210a295a29395a221303210a295a29395a22130a397a29732967293 box5674_7_gram85_run0_eq (run_from_eq row5674Orientation.signs 8 71 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2603275903210a295a293906395a25062603221303210a295a29395a221303210 box5674_7_gram85_run8_eq (run_from_eq row5674Orientation.signs 8 63 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2603275903210a295a293906395a25062 box5674_7_gram85_run16_eq (run_from_eq row5674Orientation.signs 8 55 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2 box5674_7_gram85_run24_eq (run_from_eq row5674Orientation.signs 8 47 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a27590 box5674_7_gram85_run32_eq (run_from_eq row5674Orientation.signs 8 39 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2 box5674_7_gram85_run40_eq (run_from_eq row5674Orientation.signs 8 31 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a26032 box5674_7_gram85_run48_eq (run_from_eq row5674Orientation.signs 8 23 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297 box5674_7_gram85_run56_eq (run_from_eq row5674Orientation.signs 8 15 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293 box5674_7_gram85_run64_eq (run_from_eq row5674Orientation.signs 8 7 0x713221303210329772a5a29595b372937192b93292617590213053203210 box5674_7_gram85_run72_eq (box5674_7_gram85_run80_eq))))))))))

def box5674_7_gram85 : Tree 12 := .close 87 0x713221303210329772a5a29595b372937192b9329261759021305320321053a7a2973297b39672a5a295b2937293906395a2b9326032759021303210a297329772a5a295b2937293906395a2603275902130a297329772a5a295906395a2603275903210a29772a5a29595a275902130a29772a5a295a2937293906395a2603275903210a295a293906395a25062603221303210a295a29395a221303210a295a29395a22130a397a29732967293
private theorem box5674_7_gram85_checked : box5674_7_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram83_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram85_run (by decide +kernel)

def box5674_7_gram83 : Tree 12 := .split 0 0x0 3 9 (-147702552865197) box5674_7_gram84 box5674_7_gram85
private theorem box5674_7_gram83_checked : box5674_7_gram83.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram81_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram83_run box5674_7_gram83_left_eq box5674_7_gram83_right_eq box5674_7_gram84_checked box5674_7_gram85_checked

def box5674_7_gram81 : Tree 12 := .split 2 0xa173a397 1 9 (42544628525603) box5674_7_gram82 box5674_7_gram83
private theorem box5674_7_gram81_checked : box5674_7_gram81.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram80_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram81_run box5674_7_gram81_left_eq box5674_7_gram81_right_eq box5674_7_gram82_checked box5674_7_gram83_checked

private def box5674_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram80_right.bind (run row5674Orientation.signs 8 0xb073b263b796b396b932a295b26395a2b396a295b932a297b26395a2a2913210b396a1735062b93272902190a3976097719676939073))).map Grid.toRows)
private def box5674_7_gram86_run0 : Option (Grid 12) := box5674_7_gram86_run0Rows.map Grid.ofRows
private theorem box5674_7_gram86_run0_eq : (box5674_7_gram80_right.bind (run row5674Orientation.signs 8 0xb073b263b796b396b932a295b26395a2b396a295b932a297b26395a2a2913210b396a1735062b93272902190a3976097719676939073)) = box5674_7_gram86_run0 := by decide +kernel

private def box5674_7_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram86_run0.bind (run row5674Orientation.signs 8 0xb073b263b796b396b932a295b26395a2b396a295b932a297b26395a2a2913210b396a1735062))).map Grid.toRows)
private def box5674_7_gram86_run8 : Option (Grid 12) := box5674_7_gram86_run8Rows.map Grid.ofRows
private theorem box5674_7_gram86_run8_eq : (box5674_7_gram86_run0.bind (run row5674Orientation.signs 8 0xb073b263b796b396b932a295b26395a2b396a295b932a297b26395a2a2913210b396a1735062)) = box5674_7_gram86_run8 := by decide +kernel

private def box5674_7_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram86_run8.bind (run row5674Orientation.signs 8 0xb073b263b796b396b932a295b26395a2b396a295b932))).map Grid.toRows)
private def box5674_7_gram86_run16 : Option (Grid 12) := box5674_7_gram86_run16Rows.map Grid.ofRows
private theorem box5674_7_gram86_run16_eq : (box5674_7_gram86_run8.bind (run row5674Orientation.signs 8 0xb073b263b796b396b932a295b26395a2b396a295b932)) = box5674_7_gram86_run16 := by decide +kernel

private def box5674_7_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram86_run16.bind (run row5674Orientation.signs 3 0xb073b263b796))).map Grid.toRows)
private def box5674_7_gram86_run24 : Option (Grid 12) := box5674_7_gram86_run24Rows.map Grid.ofRows
private theorem box5674_7_gram86_run24_eq : (box5674_7_gram86_run16.bind (run row5674Orientation.signs 3 0xb073b263b796)) = box5674_7_gram86_run24 := by decide +kernel

private theorem box5674_7_gram86_run : box5674_7_gram80_right.bind (run row5674Orientation.signs 27 0xb073b263b796b396b932a295b26395a2b396a295b932a297b26395a2a2913210b396a1735062b93272902190a3976097719676939073) = box5674_7_gram86_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0xb073b263b796b396b932a295b26395a2b396a295b932a297b26395a2a2913210b396a1735062b93272902190a3976097719676939073 box5674_7_gram86_run0_eq (run_from_eq row5674Orientation.signs 8 11 0xb073b263b796b396b932a295b26395a2b396a295b932a297b26395a2a2913210b396a1735062 box5674_7_gram86_run8_eq (run_from_eq row5674Orientation.signs 8 3 0xb073b263b796b396b932a295b26395a2b396a295b932 box5674_7_gram86_run16_eq (box5674_7_gram86_run24_eq)))

private def box5674_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram86_run24 0 0 1 9 (42544628525603) false).map Grid.toRows)
private def box5674_7_gram86_left : Option (Grid 12) := box5674_7_gram86_leftRows.map Grid.ofRows
private theorem box5674_7_gram86_left_eq : splitChild? row5674Orientation.signs box5674_7_gram86_run24 0 0 1 9 (42544628525603) false = box5674_7_gram86_left := by decide +kernel

private def box5674_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram86_run24 0 0 1 9 (42544628525603) true).map Grid.toRows)
private def box5674_7_gram86_right : Option (Grid 12) := box5674_7_gram86_rightRows.map Grid.ofRows
private theorem box5674_7_gram86_right_eq : splitChild? row5674Orientation.signs box5674_7_gram86_run24 0 0 1 9 (42544628525603) true = box5674_7_gram86_right := by decide +kernel

private def box5674_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram86_left.bind (run row5674Orientation.signs 8 0x31203297219772a5a29595a2a291926175902190a1976197719695a2a29192612190))).map Grid.toRows)
private def box5674_7_gram87_run0 : Option (Grid 12) := box5674_7_gram87_run0Rows.map Grid.ofRows
private theorem box5674_7_gram87_run0_eq : (box5674_7_gram86_left.bind (run row5674Orientation.signs 8 0x31203297219772a5a29595a2a291926175902190a1976197719695a2a29192612190)) = box5674_7_gram87_run0 := by decide +kernel

private def box5674_7_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram87_run0.bind (run row5674Orientation.signs 8 0x31203297219772a5a29595a2a29192617590))).map Grid.toRows)
private def box5674_7_gram87_run8 : Option (Grid 12) := box5674_7_gram87_run8Rows.map Grid.ofRows
private theorem box5674_7_gram87_run8_eq : (box5674_7_gram87_run0.bind (run row5674Orientation.signs 8 0x31203297219772a5a29595a2a29192617590)) = box5674_7_gram87_run8 := by decide +kernel

private def box5674_7_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram87_run8.bind (run row5674Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5674_7_gram87_run16 : Option (Grid 12) := box5674_7_gram87_run16Rows.map Grid.ofRows
private theorem box5674_7_gram87_run16_eq : (box5674_7_gram87_run8.bind (run row5674Orientation.signs 1 0x3120)) = box5674_7_gram87_run16 := by decide +kernel

private theorem box5674_7_gram87_run : box5674_7_gram86_left.bind (run row5674Orientation.signs 17 0x31203297219772a5a29595a2a291926175902190a1976197719695a2a29192612190) = box5674_7_gram87_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x31203297219772a5a29595a2a291926175902190a1976197719695a2a29192612190 box5674_7_gram87_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x31203297219772a5a29595a2a29192617590 box5674_7_gram87_run8_eq (box5674_7_gram87_run16_eq))

def box5674_7_gram87 : Tree 12 := .close 17 0x31203297219772a5a29595a2a291926175902190a1976197719695a2a29192612190
private theorem box5674_7_gram87_checked : box5674_7_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram86_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram87_run (by decide +kernel)

private def box5674_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram86_right.bind (run row5674Orientation.signs 2 0xb0624391))).map Grid.toRows)
private def box5674_7_gram88_run0 : Option (Grid 12) := box5674_7_gram88_run0Rows.map Grid.ofRows
private theorem box5674_7_gram88_run0_eq : (box5674_7_gram86_right.bind (run row5674Orientation.signs 2 0xb0624391)) = box5674_7_gram88_run0 := by decide +kernel

private theorem box5674_7_gram88_run : box5674_7_gram86_right.bind (run row5674Orientation.signs 2 0xb0624391) = box5674_7_gram88_run0 :=
  box5674_7_gram88_run0_eq

private def box5674_7_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram88_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5674_7_gram88_left : Option (Grid 12) := box5674_7_gram88_leftRows.map Grid.ofRows
private theorem box5674_7_gram88_left_eq : splitChild? row5674Orientation.signs box5674_7_gram88_run0 0 0 3 9 (-147702552865197) false = box5674_7_gram88_left := by decide +kernel

private def box5674_7_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram88_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5674_7_gram88_right : Option (Grid 12) := box5674_7_gram88_rightRows.map Grid.ofRows
private theorem box5674_7_gram88_right_eq : splitChild? row5674Orientation.signs box5674_7_gram88_run0 0 0 3 9 (-147702552865197) true = box5674_7_gram88_right := by decide +kernel

private def box5674_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram88_left.bind (run row5674Orientation.signs 8 0x6032326121306120321021b6b1848174b243429174904290b43074b8b796b396b073b062b932409132612190b430b796b3967693b29390739063439140919031))).map Grid.toRows)
private def box5674_7_gram89_run0 : Option (Grid 12) := box5674_7_gram89_run0Rows.map Grid.ofRows
private theorem box5674_7_gram89_run0_eq : (box5674_7_gram88_left.bind (run row5674Orientation.signs 8 0x6032326121306120321021b6b1848174b243429174904290b43074b8b796b396b073b062b932409132612190b430b796b3967693b29390739063439140919031)) = box5674_7_gram89_run0 := by decide +kernel

private def box5674_7_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram89_run0.bind (run row5674Orientation.signs 8 0x6032326121306120321021b6b1848174b243429174904290b43074b8b796b396b073b062b932409132612190b430b796))).map Grid.toRows)
private def box5674_7_gram89_run8 : Option (Grid 12) := box5674_7_gram89_run8Rows.map Grid.ofRows
private theorem box5674_7_gram89_run8_eq : (box5674_7_gram89_run0.bind (run row5674Orientation.signs 8 0x6032326121306120321021b6b1848174b243429174904290b43074b8b796b396b073b062b932409132612190b430b796)) = box5674_7_gram89_run8 := by decide +kernel

private def box5674_7_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram89_run8.bind (run row5674Orientation.signs 8 0x6032326121306120321021b6b1848174b243429174904290b43074b8b796b396))).map Grid.toRows)
private def box5674_7_gram89_run16 : Option (Grid 12) := box5674_7_gram89_run16Rows.map Grid.ofRows
private theorem box5674_7_gram89_run16_eq : (box5674_7_gram89_run8.bind (run row5674Orientation.signs 8 0x6032326121306120321021b6b1848174b243429174904290b43074b8b796b396)) = box5674_7_gram89_run16 := by decide +kernel

private def box5674_7_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram89_run16.bind (run row5674Orientation.signs 8 0x6032326121306120321021b6b1848174))).map Grid.toRows)
private def box5674_7_gram89_run24 : Option (Grid 12) := box5674_7_gram89_run24Rows.map Grid.ofRows
private theorem box5674_7_gram89_run24_eq : (box5674_7_gram89_run16.bind (run row5674Orientation.signs 8 0x6032326121306120321021b6b1848174)) = box5674_7_gram89_run24 := by decide +kernel

private theorem box5674_7_gram89_run : box5674_7_gram88_left.bind (run row5674Orientation.signs 32 0x6032326121306120321021b6b1848174b243429174904290b43074b8b796b396b073b062b932409132612190b430b796b3967693b29390739063439140919031) = box5674_7_gram89_run24 :=
  run_from_eq row5674Orientation.signs 8 24 0x6032326121306120321021b6b1848174b243429174904290b43074b8b796b396b073b062b932409132612190b430b796b3967693b29390739063439140919031 box5674_7_gram89_run0_eq (run_from_eq row5674Orientation.signs 8 16 0x6032326121306120321021b6b1848174b243429174904290b43074b8b796b396b073b062b932409132612190b430b796 box5674_7_gram89_run8_eq (run_from_eq row5674Orientation.signs 8 8 0x6032326121306120321021b6b1848174b243429174904290b43074b8b796b396 box5674_7_gram89_run16_eq (box5674_7_gram89_run24_eq)))

def box5674_7_gram89 : Tree 12 := .close 32 0x6032326121306120321021b6b1848174b243429174904290b43074b8b796b396b073b062b932409132612190b430b796b3967693b29390739063439140919031
private theorem box5674_7_gram89_checked : box5674_7_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram88_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram89_run (by decide +kernel)

private def box5674_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram88_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b396b293b073b932b4303210b796b073b062b93240912190b796b39632967693b2939063b932))).map Grid.toRows)
private def box5674_7_gram90_run0 : Option (Grid 12) := box5674_7_gram90_run0Rows.map Grid.ofRows
private theorem box5674_7_gram90_run0_eq : (box5674_7_gram88_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b396b293b073b932b4303210b796b073b062b93240912190b796b39632967693b2939063b932)) = box5674_7_gram90_run0 := by decide +kernel

private def box5674_7_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram90_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b396b293b073b932b4303210b796b073b062b9324091))).map Grid.toRows)
private def box5674_7_gram90_run8 : Option (Grid 12) := box5674_7_gram90_run8Rows.map Grid.ofRows
private theorem box5674_7_gram90_run8_eq : (box5674_7_gram90_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b396b293b073b932b4303210b796b073b062b9324091)) = box5674_7_gram90_run8 := by decide +kernel

private def box5674_7_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram90_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b396b293b073))).map Grid.toRows)
private def box5674_7_gram90_run16 : Option (Grid 12) := box5674_7_gram90_run16Rows.map Grid.ofRows
private theorem box5674_7_gram90_run16_eq : (box5674_7_gram90_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b396b293b073)) = box5674_7_gram90_run16 := by decide +kernel

private def box5674_7_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram90_run16.bind (run row5674Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5674_7_gram90_run24 : Option (Grid 12) := box5674_7_gram90_run24Rows.map Grid.ofRows
private theorem box5674_7_gram90_run24_eq : (box5674_7_gram90_run16.bind (run row5674Orientation.signs 1 0x3210)) = box5674_7_gram90_run24 := by decide +kernel

private theorem box5674_7_gram90_run : box5674_7_gram88_right.bind (run row5674Orientation.signs 25 0x321021b6b1848174b43074b8b396b293b073b932b4303210b796b073b062b93240912190b796b39632967693b2939063b932) = box5674_7_gram90_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x321021b6b1848174b43074b8b396b293b073b932b4303210b796b073b062b93240912190b796b39632967693b2939063b932 box5674_7_gram90_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x321021b6b1848174b43074b8b396b293b073b932b4303210b796b073b062b9324091 box5674_7_gram90_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x321021b6b1848174b43074b8b396b293b073 box5674_7_gram90_run16_eq (box5674_7_gram90_run24_eq)))

def box5674_7_gram90 : Tree 12 := .close 25 0x321021b6b1848174b43074b8b396b293b073b932b4303210b796b073b062b93240912190b796b39632967693b2939063b932
private theorem box5674_7_gram90_checked : box5674_7_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram88_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram90_run (by decide +kernel)

def box5674_7_gram88 : Tree 12 := .split 2 0xb0624391 3 9 (-147702552865197) box5674_7_gram89 box5674_7_gram90
private theorem box5674_7_gram88_checked : box5674_7_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram86_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram88_run box5674_7_gram88_left_eq box5674_7_gram88_right_eq box5674_7_gram89_checked box5674_7_gram90_checked

def box5674_7_gram86 : Tree 12 := .split 27 0xb073b263b796b396b932a295b26395a2b396a295b932a297b26395a2a2913210b396a1735062b93272902190a3976097719676939073 1 9 (42544628525603) box5674_7_gram87 box5674_7_gram88
private theorem box5674_7_gram86_checked : box5674_7_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram80_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram86_run box5674_7_gram86_left_eq box5674_7_gram86_right_eq box5674_7_gram87_checked box5674_7_gram88_checked

def box5674_7_gram80 : Tree 12 := .split 3 0x719676939063 7 9 (-90745389818229) box5674_7_gram81 box5674_7_gram86
private theorem box5674_7_gram80_checked : box5674_7_gram80.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram74_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram80_run box5674_7_gram80_left_eq box5674_7_gram80_right_eq box5674_7_gram81_checked box5674_7_gram86_checked

def box5674_7_gram74 : Tree 12 := .split 0 0x0 3 9 (-167382825374790) box5674_7_gram75 box5674_7_gram80
private theorem box5674_7_gram74_checked : box5674_7_gram74.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram73_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram74_run box5674_7_gram74_left_eq box5674_7_gram74_right_eq box5674_7_gram75_checked box5674_7_gram80_checked

private theorem box5674_7_gram91_run : box5674_7_gram73_right.bind (run row5674Orientation.signs 0 0x0) = box5674_7_gram73_right :=
  run_from_zero row5674Orientation.signs 0 box5674_7_gram73_right

private def box5674_7_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram73_right 0 0 3 9 (-157746075917059) false).map Grid.toRows)
private def box5674_7_gram91_left : Option (Grid 12) := box5674_7_gram91_leftRows.map Grid.ofRows
private theorem box5674_7_gram91_left_eq : splitChild? row5674Orientation.signs box5674_7_gram73_right 0 0 3 9 (-157746075917059) false = box5674_7_gram91_left := by decide +kernel

private def box5674_7_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram73_right 0 0 3 9 (-157746075917059) true).map Grid.toRows)
private def box5674_7_gram91_right : Option (Grid 12) := box5674_7_gram91_rightRows.map Grid.ofRows
private theorem box5674_7_gram91_right_eq : splitChild? row5674Orientation.signs box5674_7_gram73_right 0 0 3 9 (-157746075917059) true = box5674_7_gram91_right := by decide +kernel

private def box5674_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram91_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_7_gram92_run0 : Option (Grid 12) := box5674_7_gram92_run0Rows.map Grid.ofRows
private theorem box5674_7_gram92_run0_eq : (box5674_7_gram91_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_7_gram92_run0 := by decide +kernel

private theorem box5674_7_gram92_run : box5674_7_gram91_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_7_gram92_run0 :=
  box5674_7_gram92_run0_eq

def box5674_7_gram92 : Tree 12 := .close 1 0x9031
private theorem box5674_7_gram92_checked : box5674_7_gram92.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram91_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram92_run (by decide +kernel)

private def box5674_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram91_right.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063))).map Grid.toRows)
private def box5674_7_gram93_run0 : Option (Grid 12) := box5674_7_gram93_run0Rows.map Grid.ofRows
private theorem box5674_7_gram93_run0_eq : (box5674_7_gram91_right.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063)) = box5674_7_gram93_run0 := by decide +kernel

private theorem box5674_7_gram93_run : box5674_7_gram91_right.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063) = box5674_7_gram93_run0 :=
  box5674_7_gram93_run0_eq

private def box5674_7_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram93_run0 0 0 7 9 (-90745389818229) false).map Grid.toRows)
private def box5674_7_gram93_left : Option (Grid 12) := box5674_7_gram93_leftRows.map Grid.ofRows
private theorem box5674_7_gram93_left_eq : splitChild? row5674Orientation.signs box5674_7_gram93_run0 0 0 7 9 (-90745389818229) false = box5674_7_gram93_left := by decide +kernel

private def box5674_7_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram93_run0 0 0 7 9 (-90745389818229) true).map Grid.toRows)
private def box5674_7_gram93_right : Option (Grid 12) := box5674_7_gram93_rightRows.map Grid.ofRows
private theorem box5674_7_gram93_right_eq : splitChild? row5674Orientation.signs box5674_7_gram93_run0 0 0 7 9 (-90745389818229) true = box5674_7_gram93_right := by decide +kernel

private def box5674_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram93_left.bind (run row5674Orientation.signs 6 0x429071634091a39776939173))).map Grid.toRows)
private def box5674_7_gram94_run0 : Option (Grid 12) := box5674_7_gram94_run0Rows.map Grid.ofRows
private theorem box5674_7_gram94_run0_eq : (box5674_7_gram93_left.bind (run row5674Orientation.signs 6 0x429071634091a39776939173)) = box5674_7_gram94_run0 := by decide +kernel

private theorem box5674_7_gram94_run : box5674_7_gram93_left.bind (run row5674Orientation.signs 6 0x429071634091a39776939173) = box5674_7_gram94_run0 :=
  box5674_7_gram94_run0_eq

private def box5674_7_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram94_run0 0 0 3 9 (-142884178136332) false).map Grid.toRows)
private def box5674_7_gram94_left : Option (Grid 12) := box5674_7_gram94_leftRows.map Grid.ofRows
private theorem box5674_7_gram94_left_eq : splitChild? row5674Orientation.signs box5674_7_gram94_run0 0 0 3 9 (-142884178136332) false = box5674_7_gram94_left := by decide +kernel

private def box5674_7_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram94_run0 0 0 3 9 (-142884178136332) true).map Grid.toRows)
private def box5674_7_gram94_right : Option (Grid 12) := box5674_7_gram94_rightRows.map Grid.ofRows
private theorem box5674_7_gram94_right_eq : splitChild? row5674Orientation.signs box5674_7_gram94_run0 0 0 3 9 (-142884178136332) true = box5674_7_gram94_right := by decide +kernel

private def box5674_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram94_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_7_gram95_run0 : Option (Grid 12) := box5674_7_gram95_run0Rows.map Grid.ofRows
private theorem box5674_7_gram95_run0_eq : (box5674_7_gram94_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_7_gram95_run0 := by decide +kernel

private theorem box5674_7_gram95_run : box5674_7_gram94_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_7_gram95_run0 :=
  box5674_7_gram95_run0_eq

def box5674_7_gram95 : Tree 12 := .close 1 0x9031
private theorem box5674_7_gram95_checked : box5674_7_gram95.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram94_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram95_run (by decide +kernel)

private def box5674_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram94_right.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397b79632967693b293a29391739063b932))).map Grid.toRows)
private def box5674_7_gram96_run0 : Option (Grid 12) := box5674_7_gram96_run0Rows.map Grid.ofRows
private theorem box5674_7_gram96_run0_eq : (box5674_7_gram94_right.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397b79632967693b293a29391739063b932)) = box5674_7_gram96_run0 := by decide +kernel

private def box5674_7_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram96_run0.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397))).map Grid.toRows)
private def box5674_7_gram96_run8 : Option (Grid 12) := box5674_7_gram96_run8Rows.map Grid.ofRows
private theorem box5674_7_gram96_run8_eq : (box5674_7_gram96_run0.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397)) = box5674_7_gram96_run8 := by decide +kernel

private def box5674_7_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram96_run8.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b43021303210b396a295b293a2939173b0737163))).map Grid.toRows)
private def box5674_7_gram96_run16 : Option (Grid 12) := box5674_7_gram96_run16Rows.map Grid.ofRows
private theorem box5674_7_gram96_run16_eq : (box5674_7_gram96_run8.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b43021303210b396a295b293a2939173b0737163)) = box5674_7_gram96_run16 := by decide +kernel

private def box5674_7_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram96_run16.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b4302130))).map Grid.toRows)
private def box5674_7_gram96_run24 : Option (Grid 12) := box5674_7_gram96_run24Rows.map Grid.ofRows
private theorem box5674_7_gram96_run24_eq : (box5674_7_gram96_run16.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b4302130)) = box5674_7_gram96_run24 := by decide +kernel

private def box5674_7_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram96_run24.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2))).map Grid.toRows)
private def box5674_7_gram96_run32 : Option (Grid 12) := box5674_7_gram96_run32Rows.map Grid.ofRows
private theorem box5674_7_gram96_run32_eq : (box5674_7_gram96_run24.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2)) = box5674_7_gram96_run32 := by decide +kernel

private def box5674_7_gram96_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram96_run32.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b430))).map Grid.toRows)
private def box5674_7_gram96_run40 : Option (Grid 12) := box5674_7_gram96_run40Rows.map Grid.ofRows
private theorem box5674_7_gram96_run40_eq : (box5674_7_gram96_run32.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b430)) = box5674_7_gram96_run40 := by decide +kernel

private def box5674_7_gram96_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram96_run40.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b184))).map Grid.toRows)
private def box5674_7_gram96_run48 : Option (Grid 12) := box5674_7_gram96_run48Rows.map Grid.ofRows
private theorem box5674_7_gram96_run48_eq : (box5674_7_gram96_run40.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b184)) = box5674_7_gram96_run48 := by decide +kernel

private def box5674_7_gram96_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram96_run48.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b231))).map Grid.toRows)
private def box5674_7_gram96_run56 : Option (Grid 12) := box5674_7_gram96_run56Rows.map Grid.ofRows
private theorem box5674_7_gram96_run56_eq : (box5674_7_gram96_run48.bind (run row5674Orientation.signs 8 0xb18481747192b162b4324291b261b231)) = box5674_7_gram96_run56 := by decide +kernel

private theorem box5674_7_gram96_run : box5674_7_gram94_right.bind (run row5674Orientation.signs 64 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397b79632967693b293a29391739063b932) = box5674_7_gram96_run56 :=
  run_from_eq row5674Orientation.signs 8 56 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397b79632967693b293a29391739063b932 box5674_7_gram96_run0_eq (run_from_eq row5674Orientation.signs 8 48 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397 box5674_7_gram96_run8_eq (run_from_eq row5674Orientation.signs 8 40 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b43021303210b396a295b293a2939173b0737163 box5674_7_gram96_run16_eq (run_from_eq row5674Orientation.signs 8 32 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b4302130 box5674_7_gram96_run24_eq (run_from_eq row5674Orientation.signs 8 24 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2 box5674_7_gram96_run32_eq (run_from_eq row5674Orientation.signs 8 16 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b430 box5674_7_gram96_run40_eq (run_from_eq row5674Orientation.signs 8 8 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b184 box5674_7_gram96_run48_eq (box5674_7_gram96_run56_eq)))))))

def box5674_7_gram96 : Tree 12 := .close 64 0xb18481747192b162b4324291b261b2312130321074b83297b39672a5a295b1848174a293729395a2b162b9327590b4302130321074b8b396a295b293a29395a2b0625062b932603243914091b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397b79632967693b293a29391739063b932
private theorem box5674_7_gram96_checked : box5674_7_gram96.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram94_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram96_run (by decide +kernel)

def box5674_7_gram94 : Tree 12 := .split 6 0x429071634091a39776939173 3 9 (-142884178136332) box5674_7_gram95 box5674_7_gram96
private theorem box5674_7_gram94_checked : box5674_7_gram94.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram93_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram94_run box5674_7_gram94_left_eq box5674_7_gram94_right_eq box5674_7_gram95_checked box5674_7_gram96_checked

private def box5674_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram93_right.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073))).map Grid.toRows)
private def box5674_7_gram97_run0 : Option (Grid 12) := box5674_7_gram97_run0Rows.map Grid.ofRows
private theorem box5674_7_gram97_run0_eq : (box5674_7_gram93_right.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073)) = box5674_7_gram97_run0 := by decide +kernel

private def box5674_7_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram97_run0.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430))).map Grid.toRows)
private def box5674_7_gram97_run8 : Option (Grid 12) := box5674_7_gram97_run8Rows.map Grid.ofRows
private theorem box5674_7_gram97_run8_eq : (box5674_7_gram97_run0.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430)) = box5674_7_gram97_run8 := by decide +kernel

private def box5674_7_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram97_run8.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396))).map Grid.toRows)
private def box5674_7_gram97_run16 : Option (Grid 12) := box5674_7_gram97_run16Rows.map Grid.ofRows
private theorem box5674_7_gram97_run16_eq : (box5674_7_gram97_run8.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396)) = box5674_7_gram97_run16 := by decide +kernel

private def box5674_7_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram97_run16.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b430))).map Grid.toRows)
private def box5674_7_gram97_run24 : Option (Grid 12) := box5674_7_gram97_run24Rows.map Grid.ofRows
private theorem box5674_7_gram97_run24_eq : (box5674_7_gram97_run16.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b430)) = box5674_7_gram97_run24 := by decide +kernel

private def box5674_7_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram97_run24.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b430))).map Grid.toRows)
private def box5674_7_gram97_run32 : Option (Grid 12) := box5674_7_gram97_run32Rows.map Grid.ofRows
private theorem box5674_7_gram97_run32_eq : (box5674_7_gram97_run24.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b430)) = box5674_7_gram97_run32 := by decide +kernel

private def box5674_7_gram97_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram97_run32.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430))).map Grid.toRows)
private def box5674_7_gram97_run40 : Option (Grid 12) := box5674_7_gram97_run40Rows.map Grid.ofRows
private theorem box5674_7_gram97_run40_eq : (box5674_7_gram97_run32.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430)) = box5674_7_gram97_run40 := by decide +kernel

private def box5674_7_gram97_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram97_run40.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174))).map Grid.toRows)
private def box5674_7_gram97_run48 : Option (Grid 12) := box5674_7_gram97_run48Rows.map Grid.ofRows
private theorem box5674_7_gram97_run48_eq : (box5674_7_gram97_run40.bind (run row5674Orientation.signs 8 0x21b6b1848174b291b43074b8b031b4304097b396b1848174)) = box5674_7_gram97_run48 := by decide +kernel

private def box5674_7_gram97_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram97_run48.bind (run row5674Orientation.signs 4 0x21b6b1848174b291))).map Grid.toRows)
private def box5674_7_gram97_run56 : Option (Grid 12) := box5674_7_gram97_run56Rows.map Grid.ofRows
private theorem box5674_7_gram97_run56_eq : (box5674_7_gram97_run48.bind (run row5674Orientation.signs 4 0x21b6b1848174b291)) = box5674_7_gram97_run56 := by decide +kernel

private theorem box5674_7_gram97_run : box5674_7_gram93_right.bind (run row5674Orientation.signs 60 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073) = box5674_7_gram97_run56 :=
  run_from_eq row5674Orientation.signs 8 52 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073 box5674_7_gram97_run0_eq (run_from_eq row5674Orientation.signs 8 44 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430 box5674_7_gram97_run8_eq (run_from_eq row5674Orientation.signs 8 36 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396 box5674_7_gram97_run16_eq (run_from_eq row5674Orientation.signs 8 28 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b430 box5674_7_gram97_run24_eq (run_from_eq row5674Orientation.signs 8 20 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b430 box5674_7_gram97_run32_eq (run_from_eq row5674Orientation.signs 8 12 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430 box5674_7_gram97_run40_eq (run_from_eq row5674Orientation.signs 8 4 0x21b6b1848174b291b43074b8b031b4304097b396b1848174 box5674_7_gram97_run48_eq (box5674_7_gram97_run56_eq)))))))

private def box5674_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram97_run56 0 0 1 9 (80946233232433) false).map Grid.toRows)
private def box5674_7_gram97_left : Option (Grid 12) := box5674_7_gram97_leftRows.map Grid.ofRows
private theorem box5674_7_gram97_left_eq : splitChild? row5674Orientation.signs box5674_7_gram97_run56 0 0 1 9 (80946233232433) false = box5674_7_gram97_left := by decide +kernel

private def box5674_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram97_run56 0 0 1 9 (80946233232433) true).map Grid.toRows)
private def box5674_7_gram97_right : Option (Grid 12) := box5674_7_gram97_rightRows.map Grid.ofRows
private theorem box5674_7_gram97_right_eq : splitChild? row5674Orientation.signs box5674_7_gram97_run56 0 0 1 9 (80946233232433) true = box5674_7_gram97_right := by decide +kernel

private def box5674_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram97_left.bind (run row5674Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5674_7_gram98_run0 : Option (Grid 12) := box5674_7_gram98_run0Rows.map Grid.ofRows
private theorem box5674_7_gram98_run0_eq : (box5674_7_gram97_left.bind (run row5674Orientation.signs 1 0x3120)) = box5674_7_gram98_run0 := by decide +kernel

private theorem box5674_7_gram98_run : box5674_7_gram97_left.bind (run row5674Orientation.signs 1 0x3120) = box5674_7_gram98_run0 :=
  box5674_7_gram98_run0_eq

def box5674_7_gram98 : Tree 12 := .close 1 0x3120
private theorem box5674_7_gram98_checked : box5674_7_gram98.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram97_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram98_run (by decide +kernel)

private def box5674_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram97_right.bind (run row5674Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5674_7_gram99_run0 : Option (Grid 12) := box5674_7_gram99_run0Rows.map Grid.ofRows
private theorem box5674_7_gram99_run0_eq : (box5674_7_gram97_right.bind (run row5674Orientation.signs 1 0x3120)) = box5674_7_gram99_run0 := by decide +kernel

private theorem box5674_7_gram99_run : box5674_7_gram97_right.bind (run row5674Orientation.signs 1 0x3120) = box5674_7_gram99_run0 :=
  box5674_7_gram99_run0_eq

def box5674_7_gram99 : Tree 12 := .close 1 0x3120
private theorem box5674_7_gram99_checked : box5674_7_gram99.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram97_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram99_run (by decide +kernel)

def box5674_7_gram97 : Tree 12 := .split 60 0x21b6b1848174b291b43074b8b031b4304097b396b1848174b073b162b06274b8b796b932b291b430b396b1848174b073b062b932b291b43074b8b796b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073 1 9 (80946233232433) box5674_7_gram98 box5674_7_gram99
private theorem box5674_7_gram97_checked : box5674_7_gram97.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram93_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram97_run box5674_7_gram97_left_eq box5674_7_gram97_right_eq box5674_7_gram98_checked box5674_7_gram99_checked

def box5674_7_gram93 : Tree 12 := .split 5 0xb396b062b932b2939063 7 9 (-90745389818229) box5674_7_gram94 box5674_7_gram97
private theorem box5674_7_gram93_checked : box5674_7_gram93.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram91_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram93_run box5674_7_gram93_left_eq box5674_7_gram93_right_eq box5674_7_gram94_checked box5674_7_gram97_checked

def box5674_7_gram91 : Tree 12 := .split 0 0x0 3 9 (-157746075917059) box5674_7_gram92 box5674_7_gram93
private theorem box5674_7_gram91_checked : box5674_7_gram91.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram73_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram91_run box5674_7_gram91_left_eq box5674_7_gram91_right_eq box5674_7_gram92_checked box5674_7_gram93_checked

def box5674_7_gram73 : Tree 12 := .split 0 0x0 1 9 (63942655578427) box5674_7_gram74 box5674_7_gram91
private theorem box5674_7_gram73_checked : box5674_7_gram73.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram72_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram73_run box5674_7_gram73_left_eq box5674_7_gram73_right_eq box5674_7_gram74_checked box5674_7_gram91_checked

private def box5674_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram72_right.bind (run row5674Orientation.signs 8 0x9376907676939063a397937676939073))).map Grid.toRows)
private def box5674_7_gram100_run0 : Option (Grid 12) := box5674_7_gram100_run0Rows.map Grid.ofRows
private theorem box5674_7_gram100_run0_eq : (box5674_7_gram72_right.bind (run row5674Orientation.signs 8 0x9376907676939063a397937676939073)) = box5674_7_gram100_run0 := by decide +kernel

private theorem box5674_7_gram100_run : box5674_7_gram72_right.bind (run row5674Orientation.signs 8 0x9376907676939063a397937676939073) = box5674_7_gram100_run0 :=
  box5674_7_gram100_run0_eq

private def box5674_7_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram100_run0 0 0 1 9 (63942655578427) false).map Grid.toRows)
private def box5674_7_gram100_left : Option (Grid 12) := box5674_7_gram100_leftRows.map Grid.ofRows
private theorem box5674_7_gram100_left_eq : splitChild? row5674Orientation.signs box5674_7_gram100_run0 0 0 1 9 (63942655578427) false = box5674_7_gram100_left := by decide +kernel

private def box5674_7_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram100_run0 0 0 1 9 (63942655578427) true).map Grid.toRows)
private def box5674_7_gram100_right : Option (Grid 12) := box5674_7_gram100_rightRows.map Grid.ofRows
private theorem box5674_7_gram100_right_eq : splitChild? row5674Orientation.signs box5674_7_gram100_run0 0 0 1 9 (63942655578427) true = box5674_7_gram100_right := by decide +kernel

private def box5674_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram100_left.bind (run row5674Orientation.signs 3 0xa091a1737192))).map Grid.toRows)
private def box5674_7_gram101_run0 : Option (Grid 12) := box5674_7_gram101_run0Rows.map Grid.ofRows
private theorem box5674_7_gram101_run0_eq : (box5674_7_gram100_left.bind (run row5674Orientation.signs 3 0xa091a1737192)) = box5674_7_gram101_run0 := by decide +kernel

private theorem box5674_7_gram101_run : box5674_7_gram100_left.bind (run row5674Orientation.signs 3 0xa091a1737192) = box5674_7_gram101_run0 :=
  box5674_7_gram101_run0_eq

private def box5674_7_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram101_run0 0 0 3 9 (-159630316025092) false).map Grid.toRows)
private def box5674_7_gram101_left : Option (Grid 12) := box5674_7_gram101_leftRows.map Grid.ofRows
private theorem box5674_7_gram101_left_eq : splitChild? row5674Orientation.signs box5674_7_gram101_run0 0 0 3 9 (-159630316025092) false = box5674_7_gram101_left := by decide +kernel

private def box5674_7_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram101_run0 0 0 3 9 (-159630316025092) true).map Grid.toRows)
private def box5674_7_gram101_right : Option (Grid 12) := box5674_7_gram101_rightRows.map Grid.ofRows
private theorem box5674_7_gram101_right_eq : splitChild? row5674Orientation.signs box5674_7_gram101_run0 0 0 3 9 (-159630316025092) true = box5674_7_gram101_right := by decide +kernel

private def box5674_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram101_left.bind (run row5674Orientation.signs 8 0x9052926195a0219091306130509770969176907650a295a07690a290a0976097709690767693609390739763))).map Grid.toRows)
private def box5674_7_gram102_run0 : Option (Grid 12) := box5674_7_gram102_run0Rows.map Grid.ofRows
private theorem box5674_7_gram102_run0_eq : (box5674_7_gram101_left.bind (run row5674Orientation.signs 8 0x9052926195a0219091306130509770969176907650a295a07690a290a0976097709690767693609390739763)) = box5674_7_gram102_run0 := by decide +kernel

private def box5674_7_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram102_run0.bind (run row5674Orientation.signs 8 0x9052926195a0219091306130509770969176907650a295a07690a290))).map Grid.toRows)
private def box5674_7_gram102_run8 : Option (Grid 12) := box5674_7_gram102_run8Rows.map Grid.ofRows
private theorem box5674_7_gram102_run8_eq : (box5674_7_gram102_run0.bind (run row5674Orientation.signs 8 0x9052926195a0219091306130509770969176907650a295a07690a290)) = box5674_7_gram102_run8 := by decide +kernel

private def box5674_7_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram102_run8.bind (run row5674Orientation.signs 6 0x9052926195a0219091306130))).map Grid.toRows)
private def box5674_7_gram102_run16 : Option (Grid 12) := box5674_7_gram102_run16Rows.map Grid.ofRows
private theorem box5674_7_gram102_run16_eq : (box5674_7_gram102_run8.bind (run row5674Orientation.signs 6 0x9052926195a0219091306130)) = box5674_7_gram102_run16 := by decide +kernel

private theorem box5674_7_gram102_run : box5674_7_gram101_left.bind (run row5674Orientation.signs 22 0x9052926195a0219091306130509770969176907650a295a07690a290a0976097709690767693609390739763) = box5674_7_gram102_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x9052926195a0219091306130509770969176907650a295a07690a290a0976097709690767693609390739763 box5674_7_gram102_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x9052926195a0219091306130509770969176907650a295a07690a290 box5674_7_gram102_run8_eq (box5674_7_gram102_run16_eq))

def box5674_7_gram102 : Tree 12 := .close 22 0x9052926195a0219091306130509770969176907650a295a07690a290a0976097709690767693609390739763
private theorem box5674_7_gram102_checked : box5674_7_gram102.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram101_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram102_run (by decide +kernel)

private def box5674_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram101_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196b27691769076b93243919761326172902190321061976097b796719691769076b93276919761326121907693b2939063))).map Grid.toRows)
private def box5674_7_gram103_run0 : Option (Grid 12) := box5674_7_gram103_run0Rows.map Grid.ofRows
private theorem box5674_7_gram103_run0_eq : (box5674_7_gram101_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196b27691769076b93243919761326172902190321061976097b796719691769076b93276919761326121907693b2939063)) = box5674_7_gram103_run0 := by decide +kernel

private def box5674_7_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram103_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196b27691769076b93243919761326172902190321061976097b796719691769076))).map Grid.toRows)
private def box5674_7_gram103_run8 : Option (Grid 12) := box5674_7_gram103_run8Rows.map Grid.ofRows
private theorem box5674_7_gram103_run8_eq : (box5674_7_gram103_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196b27691769076b93243919761326172902190321061976097b796719691769076)) = box5674_7_gram103_run8 := by decide +kernel

private def box5674_7_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram103_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196b27691769076b9324391976132617290))).map Grid.toRows)
private def box5674_7_gram103_run16 : Option (Grid 12) := box5674_7_gram103_run16Rows.map Grid.ofRows
private theorem box5674_7_gram103_run16_eq : (box5674_7_gram103_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196b27691769076b9324391976132617290)) = box5674_7_gram103_run16 := by decide +kernel

private def box5674_7_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram103_run16.bind (run row5674Orientation.signs 8 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196))).map Grid.toRows)
private def box5674_7_gram103_run24 : Option (Grid 12) := box5674_7_gram103_run24Rows.map Grid.ofRows
private theorem box5674_7_gram103_run24_eq : (box5674_7_gram103_run16.bind (run row5674Orientation.signs 8 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196)) = box5674_7_gram103_run24 := by decide +kernel

private def box5674_7_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram103_run24.bind (run row5674Orientation.signs 8 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396))).map Grid.toRows)
private def box5674_7_gram103_run32 : Option (Grid 12) := box5674_7_gram103_run32Rows.map Grid.ofRows
private theorem box5674_7_gram103_run32_eq : (box5674_7_gram103_run24.bind (run row5674Orientation.signs 8 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396)) = box5674_7_gram103_run32 := by decide +kernel

private def box5674_7_gram103_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram103_run32.bind (run row5674Orientation.signs 8 0x321021b6b1848174326174312190b430))).map Grid.toRows)
private def box5674_7_gram103_run40 : Option (Grid 12) := box5674_7_gram103_run40Rows.map Grid.ofRows
private theorem box5674_7_gram103_run40_eq : (box5674_7_gram103_run32.bind (run row5674Orientation.signs 8 0x321021b6b1848174326174312190b430)) = box5674_7_gram103_run40 := by decide +kernel

private theorem box5674_7_gram103_run : box5674_7_gram101_right.bind (run row5674Orientation.signs 48 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196b27691769076b93243919761326172902190321061976097b796719691769076b93276919761326121907693b2939063) = box5674_7_gram103_run40 :=
  run_from_eq row5674Orientation.signs 8 40 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196b27691769076b93243919761326172902190321061976097b796719691769076b93276919761326121907693b2939063 box5674_7_gram103_run0_eq (run_from_eq row5674Orientation.signs 8 32 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196b27691769076b93243919761326172902190321061976097b796719691769076 box5674_7_gram103_run8_eq (run_from_eq row5674Orientation.signs 8 24 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196b27691769076b9324391976132617290 box5674_7_gram103_run16_eq (run_from_eq row5674Orientation.signs 8 16 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196 box5674_7_gram103_run24_eq (run_from_eq row5674Orientation.signs 8 8 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396 box5674_7_gram103_run32_eq (box5674_7_gram103_run40_eq)))))

def box5674_7_gram103 : Tree 12 := .close 48 0x321021b6b1848174326174312190b4304310409774b86197b276b430b796b396b073b062b932439140313210b7967196b27691769076b93243919761326172902190321061976097b796719691769076b93276919761326121907693b2939063
private theorem box5674_7_gram103_checked : box5674_7_gram103.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram101_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram103_run (by decide +kernel)

def box5674_7_gram101 : Tree 12 := .split 3 0xa091a1737192 3 9 (-159630316025092) box5674_7_gram102 box5674_7_gram103
private theorem box5674_7_gram101_checked : box5674_7_gram101.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram100_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram101_run box5674_7_gram101_left_eq box5674_7_gram101_right_eq box5674_7_gram102_checked box5674_7_gram103_checked

private def box5674_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram100_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_7_gram104_run0 : Option (Grid 12) := box5674_7_gram104_run0Rows.map Grid.ofRows
private theorem box5674_7_gram104_run0_eq : (box5674_7_gram100_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_7_gram104_run0 := by decide +kernel

private theorem box5674_7_gram104_run : box5674_7_gram100_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_7_gram104_run0 :=
  box5674_7_gram104_run0_eq

private def box5674_7_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram104_run0 0 0 3 9 (-157746075917059) false).map Grid.toRows)
private def box5674_7_gram104_left : Option (Grid 12) := box5674_7_gram104_leftRows.map Grid.ofRows
private theorem box5674_7_gram104_left_eq : splitChild? row5674Orientation.signs box5674_7_gram104_run0 0 0 3 9 (-157746075917059) false = box5674_7_gram104_left := by decide +kernel

private def box5674_7_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram104_run0 0 0 3 9 (-157746075917059) true).map Grid.toRows)
private def box5674_7_gram104_right : Option (Grid 12) := box5674_7_gram104_rightRows.map Grid.ofRows
private theorem box5674_7_gram104_right_eq : splitChild? row5674Orientation.signs box5674_7_gram104_run0 0 0 3 9 (-157746075917059) true = box5674_7_gram104_right := by decide +kernel

private def box5674_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram104_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_7_gram105_run0 : Option (Grid 12) := box5674_7_gram105_run0Rows.map Grid.ofRows
private theorem box5674_7_gram105_run0_eq : (box5674_7_gram104_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_7_gram105_run0 := by decide +kernel

private theorem box5674_7_gram105_run : box5674_7_gram104_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_7_gram105_run0 :=
  box5674_7_gram105_run0_eq

def box5674_7_gram105 : Tree 12 := .close 1 0x9031
private theorem box5674_7_gram105_checked : box5674_7_gram105.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram104_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram105_run (by decide +kernel)

private def box5674_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram104_right.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b796b396b073b062b9324091b7967693b2939063b932))).map Grid.toRows)
private def box5674_7_gram106_run0 : Option (Grid 12) := box5674_7_gram106_run0Rows.map Grid.ofRows
private theorem box5674_7_gram106_run0_eq : (box5674_7_gram104_right.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b796b396b073b062b9324091b7967693b2939063b932)) = box5674_7_gram106_run0 := by decide +kernel

private def box5674_7_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram106_run0.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b796b396b073))).map Grid.toRows)
private def box5674_7_gram106_run8 : Option (Grid 12) := box5674_7_gram106_run8Rows.map Grid.ofRows
private theorem box5674_7_gram106_run8_eq : (box5674_7_gram106_run0.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b796b396b073)) = box5674_7_gram106_run8 := by decide +kernel

private theorem box5674_7_gram106_run : box5674_7_gram104_right.bind (run row5674Orientation.signs 16 0x90414097907474b8b430b796b396b073b062b9324091b7967693b2939063b932) = box5674_7_gram106_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x90414097907474b8b430b796b396b073b062b9324091b7967693b2939063b932 box5674_7_gram106_run0_eq (box5674_7_gram106_run8_eq)

def box5674_7_gram106 : Tree 12 := .close 16 0x90414097907474b8b430b796b396b073b062b9324091b7967693b2939063b932
private theorem box5674_7_gram106_checked : box5674_7_gram106.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram104_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram106_run (by decide +kernel)

def box5674_7_gram104 : Tree 12 := .split 1 0x4391 3 9 (-157746075917059) box5674_7_gram105 box5674_7_gram106
private theorem box5674_7_gram104_checked : box5674_7_gram104.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram100_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram104_run box5674_7_gram104_left_eq box5674_7_gram104_right_eq box5674_7_gram105_checked box5674_7_gram106_checked

def box5674_7_gram100 : Tree 12 := .split 8 0x9376907676939063a397937676939073 1 9 (63942655578427) box5674_7_gram101 box5674_7_gram104
private theorem box5674_7_gram100_checked : box5674_7_gram100.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram72_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram100_run box5674_7_gram100_left_eq box5674_7_gram100_right_eq box5674_7_gram101_checked box5674_7_gram104_checked

def box5674_7_gram72 : Tree 12 := .split 1 0x9073 7 9 (-67545793703079) box5674_7_gram73 box5674_7_gram100
theorem box5674_7_gram72_checked : box5674_7_gram72.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram71_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram72_run box5674_7_gram72_left_eq box5674_7_gram72_right_eq box5674_7_gram73_checked box5674_7_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
