module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.Bounds

/-! # Gram checks for row 5674 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_6_gram67_run : box5674_6_gram66_left.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram66_left :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram66_left

private def box5674_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram66_left 0 0 3 9 (-127742550074850) false).map Grid.toRows)
private def box5674_6_gram67_left : Option (Grid 12) := box5674_6_gram67_leftRows.map Grid.ofRows
private theorem box5674_6_gram67_left_eq : splitChild? row5674Orientation.signs box5674_6_gram66_left 0 0 3 9 (-127742550074850) false = box5674_6_gram67_left := by decide +kernel

private def box5674_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram66_left 0 0 3 9 (-127742550074850) true).map Grid.toRows)
private def box5674_6_gram67_right : Option (Grid 12) := box5674_6_gram67_rightRows.map Grid.ofRows
private theorem box5674_6_gram67_right_eq : splitChild? row5674Orientation.signs box5674_6_gram66_left 0 0 3 9 (-127742550074850) true = box5674_6_gram67_right := by decide +kernel

private def box5674_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram67_left.bind (run row5674Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5674_6_gram68_run0 : Option (Grid 12) := box5674_6_gram68_run0Rows.map Grid.ofRows
private theorem box5674_6_gram68_run0_eq : (box5674_6_gram67_left.bind (run row5674Orientation.signs 1 0x9073)) = box5674_6_gram68_run0 := by decide +kernel

private theorem box5674_6_gram68_run : box5674_6_gram67_left.bind (run row5674Orientation.signs 1 0x9073) = box5674_6_gram68_run0 :=
  box5674_6_gram68_run0_eq

private def box5674_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram68_run0 0 0 7 9 (-66641564686245) false).map Grid.toRows)
private def box5674_6_gram68_left : Option (Grid 12) := box5674_6_gram68_leftRows.map Grid.ofRows
private theorem box5674_6_gram68_left_eq : splitChild? row5674Orientation.signs box5674_6_gram68_run0 0 0 7 9 (-66641564686245) false = box5674_6_gram68_left := by decide +kernel

private def box5674_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram68_run0 0 0 7 9 (-66641564686245) true).map Grid.toRows)
private def box5674_6_gram68_right : Option (Grid 12) := box5674_6_gram68_rightRows.map Grid.ofRows
private theorem box5674_6_gram68_right_eq : splitChild? row5674Orientation.signs box5674_6_gram68_run0 0 0 7 9 (-66641564686245) true = box5674_6_gram68_right := by decide +kernel

private theorem box5674_6_gram69_run : box5674_6_gram68_left.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram68_left :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram68_left

private def box5674_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram68_left 0 0 1 9 (63219753662580) false).map Grid.toRows)
private def box5674_6_gram69_left : Option (Grid 12) := box5674_6_gram69_leftRows.map Grid.ofRows
private theorem box5674_6_gram69_left_eq : splitChild? row5674Orientation.signs box5674_6_gram68_left 0 0 1 9 (63219753662580) false = box5674_6_gram69_left := by decide +kernel

private def box5674_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram68_left 0 0 1 9 (63219753662580) true).map Grid.toRows)
private def box5674_6_gram69_right : Option (Grid 12) := box5674_6_gram69_rightRows.map Grid.ofRows
private theorem box5674_6_gram69_right_eq : splitChild? row5674Orientation.signs box5674_6_gram68_left 0 0 1 9 (63219753662580) true = box5674_6_gram69_right := by decide +kernel

private theorem box5674_6_gram70_run : box5674_6_gram69_left.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram69_left :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram69_left

private def box5674_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram69_left 0 0 3 9 (-167058242280947) false).map Grid.toRows)
private def box5674_6_gram70_left : Option (Grid 12) := box5674_6_gram70_leftRows.map Grid.ofRows
private theorem box5674_6_gram70_left_eq : splitChild? row5674Orientation.signs box5674_6_gram69_left 0 0 3 9 (-167058242280947) false = box5674_6_gram70_left := by decide +kernel

private def box5674_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram69_left 0 0 3 9 (-167058242280947) true).map Grid.toRows)
private def box5674_6_gram70_right : Option (Grid 12) := box5674_6_gram70_rightRows.map Grid.ofRows
private theorem box5674_6_gram70_right_eq : splitChild? row5674Orientation.signs box5674_6_gram69_left 0 0 3 9 (-167058242280947) true = box5674_6_gram70_right := by decide +kernel

private def box5674_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram70_left.bind (run row5674Orientation.signs 5 0x50626097769390739063))).map Grid.toRows)
private def box5674_6_gram71_run0 : Option (Grid 12) := box5674_6_gram71_run0Rows.map Grid.ofRows
private theorem box5674_6_gram71_run0_eq : (box5674_6_gram70_left.bind (run row5674Orientation.signs 5 0x50626097769390739063)) = box5674_6_gram71_run0 := by decide +kernel

private theorem box5674_6_gram71_run : box5674_6_gram70_left.bind (run row5674Orientation.signs 5 0x50626097769390739063) = box5674_6_gram71_run0 :=
  box5674_6_gram71_run0_eq

private def box5674_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram71_run0 0 0 7 9 (-90090105340507) false).map Grid.toRows)
private def box5674_6_gram71_left : Option (Grid 12) := box5674_6_gram71_leftRows.map Grid.ofRows
private theorem box5674_6_gram71_left_eq : splitChild? row5674Orientation.signs box5674_6_gram71_run0 0 0 7 9 (-90090105340507) false = box5674_6_gram71_left := by decide +kernel

private def box5674_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram71_run0 0 0 7 9 (-90090105340507) true).map Grid.toRows)
private def box5674_6_gram71_right : Option (Grid 12) := box5674_6_gram71_rightRows.map Grid.ofRows
private theorem box5674_6_gram71_right_eq : splitChild? row5674Orientation.signs box5674_6_gram71_run0 0 0 7 9 (-90090105340507) true = box5674_6_gram71_right := by decide +kernel

private def box5674_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram71_left.bind (run row5674Orientation.signs 8 0xa295a173a06395a2a697a397a297719676937290))).map Grid.toRows)
private def box5674_6_gram72_run0 : Option (Grid 12) := box5674_6_gram72_run0Rows.map Grid.ofRows
private theorem box5674_6_gram72_run0_eq : (box5674_6_gram71_left.bind (run row5674Orientation.signs 8 0xa295a173a06395a2a697a397a297719676937290)) = box5674_6_gram72_run0 := by decide +kernel

private def box5674_6_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram72_run0.bind (run row5674Orientation.signs 2 0xa295a173))).map Grid.toRows)
private def box5674_6_gram72_run8 : Option (Grid 12) := box5674_6_gram72_run8Rows.map Grid.ofRows
private theorem box5674_6_gram72_run8_eq : (box5674_6_gram72_run0.bind (run row5674Orientation.signs 2 0xa295a173)) = box5674_6_gram72_run8 := by decide +kernel

private theorem box5674_6_gram72_run : box5674_6_gram71_left.bind (run row5674Orientation.signs 10 0xa295a173a06395a2a697a397a297719676937290) = box5674_6_gram72_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xa295a173a06395a2a697a397a297719676937290 box5674_6_gram72_run0_eq (box5674_6_gram72_run8_eq)

private def box5674_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram72_run8 0 0 3 9 (-186716088383995) false).map Grid.toRows)
private def box5674_6_gram72_left : Option (Grid 12) := box5674_6_gram72_leftRows.map Grid.ofRows
private theorem box5674_6_gram72_left_eq : splitChild? row5674Orientation.signs box5674_6_gram72_run8 0 0 3 9 (-186716088383995) false = box5674_6_gram72_left := by decide +kernel

private def box5674_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram72_run8 0 0 3 9 (-186716088383995) true).map Grid.toRows)
private def box5674_6_gram72_right : Option (Grid 12) := box5674_6_gram72_rightRows.map Grid.ofRows
private theorem box5674_6_gram72_right_eq : splitChild? row5674Orientation.signs box5674_6_gram72_run8 0 0 3 9 (-186716088383995) true = box5674_6_gram72_right := by decide +kernel

private def box5674_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram72_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_6_gram73_run0 : Option (Grid 12) := box5674_6_gram73_run0Rows.map Grid.ofRows
private theorem box5674_6_gram73_run0_eq : (box5674_6_gram72_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_6_gram73_run0 := by decide +kernel

private theorem box5674_6_gram73_run : box5674_6_gram72_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_6_gram73_run0 :=
  box5674_6_gram73_run0_eq

def box5674_6_gram73 : Tree 12 := .close 1 0x9031
private theorem box5674_6_gram73_checked : box5674_6_gram73.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram72_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram73_run (by decide +kernel)

private def box5674_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram72_right.bind (run row5674Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a29192612190a697a397a097a176769391739063))).map Grid.toRows)
private def box5674_6_gram74_run0 : Option (Grid 12) := box5674_6_gram74_run0Rows.map Grid.ofRows
private theorem box5674_6_gram74_run0_eq : (box5674_6_gram72_right.bind (run row5674Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a29192612190a697a397a097a176769391739063)) = box5674_6_gram74_run0 := by decide +kernel

private def box5674_6_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram74_run0.bind (run row5674Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a2919261))).map Grid.toRows)
private def box5674_6_gram74_run8 : Option (Grid 12) := box5674_6_gram74_run8Rows.map Grid.ofRows
private theorem box5674_6_gram74_run8_eq : (box5674_6_gram74_run0.bind (run row5674Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a2919261)) = box5674_6_gram74_run8 := by decide +kernel

private def box5674_6_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram74_run8.bind (run row5674Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261))).map Grid.toRows)
private def box5674_6_gram74_run16 : Option (Grid 12) := box5674_6_gram74_run16Rows.map Grid.ofRows
private theorem box5674_6_gram74_run16_eq : (box5674_6_gram74_run8.bind (run row5674Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261)) = box5674_6_gram74_run16 := by decide +kernel

private def box5674_6_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram74_run16.bind (run row5674Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7))).map Grid.toRows)
private def box5674_6_gram74_run24 : Option (Grid 12) := box5674_6_gram74_run24Rows.map Grid.ofRows
private theorem box5674_6_gram74_run24_eq : (box5674_6_gram74_run16.bind (run row5674Orientation.signs 8 0x90a550a2a0929572a0729261759072909270213032a7)) = box5674_6_gram74_run24 := by decide +kernel

private def box5674_6_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram74_run24.bind (run row5674Orientation.signs 3 0x90a550a2a092))).map Grid.toRows)
private def box5674_6_gram74_run32 : Option (Grid 12) := box5674_6_gram74_run32Rows.map Grid.ofRows
private theorem box5674_6_gram74_run32_eq : (box5674_6_gram74_run24.bind (run row5674Orientation.signs 3 0x90a550a2a092)) = box5674_6_gram74_run32 := by decide +kernel

private theorem box5674_6_gram74_run : box5674_6_gram72_right.bind (run row5674Orientation.signs 35 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a29192612190a697a397a097a176769391739063) = box5674_6_gram74_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a29192612190a697a397a097a176769391739063 box5674_6_gram74_run0_eq (run_from_eq row5674Orientation.signs 8 19 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a2919261 box5674_6_gram74_run8_eq (run_from_eq row5674Orientation.signs 8 11 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261 box5674_6_gram74_run16_eq (run_from_eq row5674Orientation.signs 8 3 0x90a550a2a0929572a0729261759072909270213032a7 box5674_6_gram74_run24_eq (box5674_6_gram74_run32_eq))))

def box5674_6_gram74 : Tree 12 := .close 35 0x90a550a2a0929572a0729261759072909270213032a7a29772a5a29595a250a2a092a2919261759072902190a176a29595a2a29192612190a697a397a097a176769391739063
private theorem box5674_6_gram74_checked : box5674_6_gram74.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram72_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram74_run (by decide +kernel)

def box5674_6_gram72 : Tree 12 := .split 10 0xa295a173a06395a2a697a397a297719676937290 3 9 (-186716088383995) box5674_6_gram73 box5674_6_gram74
private theorem box5674_6_gram72_checked : box5674_6_gram72.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram71_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram72_run box5674_6_gram72_left_eq box5674_6_gram72_right_eq box5674_6_gram73_checked box5674_6_gram74_checked

private def box5674_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram71_right.bind (run row5674Orientation.signs 8 0x72a5759072909076a295769395a250929261219061309310a2976097976372909130907676939073))).map Grid.toRows)
private def box5674_6_gram75_run0 : Option (Grid 12) := box5674_6_gram75_run0Rows.map Grid.ofRows
private theorem box5674_6_gram75_run0_eq : (box5674_6_gram71_right.bind (run row5674Orientation.signs 8 0x72a5759072909076a295769395a250929261219061309310a2976097976372909130907676939073)) = box5674_6_gram75_run0 := by decide +kernel

private def box5674_6_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram75_run0.bind (run row5674Orientation.signs 8 0x72a5759072909076a295769395a250929261219061309310))).map Grid.toRows)
private def box5674_6_gram75_run8 : Option (Grid 12) := box5674_6_gram75_run8Rows.map Grid.ofRows
private theorem box5674_6_gram75_run8_eq : (box5674_6_gram75_run0.bind (run row5674Orientation.signs 8 0x72a5759072909076a295769395a250929261219061309310)) = box5674_6_gram75_run8 := by decide +kernel

private def box5674_6_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram75_run8.bind (run row5674Orientation.signs 4 0x72a5759072909076))).map Grid.toRows)
private def box5674_6_gram75_run16 : Option (Grid 12) := box5674_6_gram75_run16Rows.map Grid.ofRows
private theorem box5674_6_gram75_run16_eq : (box5674_6_gram75_run8.bind (run row5674Orientation.signs 4 0x72a5759072909076)) = box5674_6_gram75_run16 := by decide +kernel

private theorem box5674_6_gram75_run : box5674_6_gram71_right.bind (run row5674Orientation.signs 20 0x72a5759072909076a295769395a250929261219061309310a2976097976372909130907676939073) = box5674_6_gram75_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x72a5759072909076a295769395a250929261219061309310a2976097976372909130907676939073 box5674_6_gram75_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x72a5759072909076a295769395a250929261219061309310 box5674_6_gram75_run8_eq (box5674_6_gram75_run16_eq))

def box5674_6_gram75 : Tree 12 := .close 20 0x72a5759072909076a295769395a250929261219061309310a2976097976372909130907676939073
private theorem box5674_6_gram75_checked : box5674_6_gram75.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram71_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram75_run (by decide +kernel)

def box5674_6_gram71 : Tree 12 := .split 5 0x50626097769390739063 7 9 (-90090105340507) box5674_6_gram72 box5674_6_gram75
private theorem box5674_6_gram71_checked : box5674_6_gram71.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram70_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram71_run box5674_6_gram71_left_eq box5674_6_gram71_right_eq box5674_6_gram72_checked box5674_6_gram75_checked

private def box5674_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram70_right.bind (run row5674Orientation.signs 4 0x71967693b2939063))).map Grid.toRows)
private def box5674_6_gram76_run0 : Option (Grid 12) := box5674_6_gram76_run0Rows.map Grid.ofRows
private theorem box5674_6_gram76_run0_eq : (box5674_6_gram70_right.bind (run row5674Orientation.signs 4 0x71967693b2939063)) = box5674_6_gram76_run0 := by decide +kernel

private theorem box5674_6_gram76_run : box5674_6_gram70_right.bind (run row5674Orientation.signs 4 0x71967693b2939063) = box5674_6_gram76_run0 :=
  box5674_6_gram76_run0_eq

private def box5674_6_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram76_run0 0 0 7 9 (-89930292986378) false).map Grid.toRows)
private def box5674_6_gram76_left : Option (Grid 12) := box5674_6_gram76_leftRows.map Grid.ofRows
private theorem box5674_6_gram76_left_eq : splitChild? row5674Orientation.signs box5674_6_gram76_run0 0 0 7 9 (-89930292986378) false = box5674_6_gram76_left := by decide +kernel

private def box5674_6_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram76_run0 0 0 7 9 (-89930292986378) true).map Grid.toRows)
private def box5674_6_gram76_right : Option (Grid 12) := box5674_6_gram76_rightRows.map Grid.ofRows
private theorem box5674_6_gram76_right_eq : splitChild? row5674Orientation.signs box5674_6_gram76_run0 0 0 7 9 (-89930292986378) true = box5674_6_gram76_right := by decide +kernel

private def box5674_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram76_left.bind (run row5674Orientation.signs 5 0xa173a063a697a397b932))).map Grid.toRows)
private def box5674_6_gram77_run0 : Option (Grid 12) := box5674_6_gram77_run0Rows.map Grid.ofRows
private theorem box5674_6_gram77_run0_eq : (box5674_6_gram76_left.bind (run row5674Orientation.signs 5 0xa173a063a697a397b932)) = box5674_6_gram77_run0 := by decide +kernel

private theorem box5674_6_gram77_run : box5674_6_gram76_left.bind (run row5674Orientation.signs 5 0xa173a063a697a397b932) = box5674_6_gram77_run0 :=
  box5674_6_gram77_run0_eq

private def box5674_6_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram77_run0 0 0 1 9 (41641930874279) false).map Grid.toRows)
private def box5674_6_gram77_left : Option (Grid 12) := box5674_6_gram77_leftRows.map Grid.ofRows
private theorem box5674_6_gram77_left_eq : splitChild? row5674Orientation.signs box5674_6_gram77_run0 0 0 1 9 (41641930874279) false = box5674_6_gram77_left := by decide +kernel

private def box5674_6_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram77_run0 0 0 1 9 (41641930874279) true).map Grid.toRows)
private def box5674_6_gram77_right : Option (Grid 12) := box5674_6_gram77_rightRows.map Grid.ofRows
private theorem box5674_6_gram77_right_eq : splitChild? row5674Orientation.signs box5674_6_gram77_run0 0 0 1 9 (41641930874279) true = box5674_6_gram77_right := by decide +kernel

private def box5674_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram77_left.bind (run row5674Orientation.signs 8 0x32103297219772a5a2957293759095a250a2a29192612190a1977196a29595a2a2919261))).map Grid.toRows)
private def box5674_6_gram78_run0 : Option (Grid 12) := box5674_6_gram78_run0Rows.map Grid.ofRows
private theorem box5674_6_gram78_run0_eq : (box5674_6_gram77_left.bind (run row5674Orientation.signs 8 0x32103297219772a5a2957293759095a250a2a29192612190a1977196a29595a2a2919261)) = box5674_6_gram78_run0 := by decide +kernel

private def box5674_6_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram78_run0.bind (run row5674Orientation.signs 8 0x32103297219772a5a2957293759095a250a2a291))).map Grid.toRows)
private def box5674_6_gram78_run8 : Option (Grid 12) := box5674_6_gram78_run8Rows.map Grid.ofRows
private theorem box5674_6_gram78_run8_eq : (box5674_6_gram78_run0.bind (run row5674Orientation.signs 8 0x32103297219772a5a2957293759095a250a2a291)) = box5674_6_gram78_run8 := by decide +kernel

private def box5674_6_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram78_run8.bind (run row5674Orientation.signs 2 0x32103297))).map Grid.toRows)
private def box5674_6_gram78_run16 : Option (Grid 12) := box5674_6_gram78_run16Rows.map Grid.ofRows
private theorem box5674_6_gram78_run16_eq : (box5674_6_gram78_run8.bind (run row5674Orientation.signs 2 0x32103297)) = box5674_6_gram78_run16 := by decide +kernel

private theorem box5674_6_gram78_run : box5674_6_gram77_left.bind (run row5674Orientation.signs 18 0x32103297219772a5a2957293759095a250a2a29192612190a1977196a29595a2a2919261) = box5674_6_gram78_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x32103297219772a5a2957293759095a250a2a29192612190a1977196a29595a2a2919261 box5674_6_gram78_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x32103297219772a5a2957293759095a250a2a291 box5674_6_gram78_run8_eq (box5674_6_gram78_run16_eq))

def box5674_6_gram78 : Tree 12 := .close 18 0x32103297219772a5a2957293759095a250a2a29192612190a1977196a29595a2a2919261
private theorem box5674_6_gram78_checked : box5674_6_gram78.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram77_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram78_run (by decide +kernel)

private theorem box5674_6_gram79_run : box5674_6_gram77_right.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram77_right :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram77_right

private def box5674_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram77_right 0 0 3 9 (-147400396177899) false).map Grid.toRows)
private def box5674_6_gram79_left : Option (Grid 12) := box5674_6_gram79_leftRows.map Grid.ofRows
private theorem box5674_6_gram79_left_eq : splitChild? row5674Orientation.signs box5674_6_gram77_right 0 0 3 9 (-147400396177899) false = box5674_6_gram79_left := by decide +kernel

private def box5674_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram77_right 0 0 3 9 (-147400396177899) true).map Grid.toRows)
private def box5674_6_gram79_right : Option (Grid 12) := box5674_6_gram79_rightRows.map Grid.ofRows
private theorem box5674_6_gram79_right_eq : splitChild? row5674Orientation.signs box5674_6_gram77_right 0 0 3 9 (-147400396177899) true = box5674_6_gram79_right := by decide +kernel

private def box5674_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram79_left.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263b062b932b430b796b396b073b243b062b932429032106073b26371634291409132612190b796b3967693907390634391))).map Grid.toRows)
private def box5674_6_gram80_run0 : Option (Grid 12) := box5674_6_gram80_run0Rows.map Grid.ofRows
private theorem box5674_6_gram80_run0_eq : (box5674_6_gram79_left.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263b062b932b430b796b396b073b243b062b932429032106073b26371634291409132612190b796b3967693907390634391)) = box5674_6_gram80_run0 := by decide +kernel

private def box5674_6_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram80_run0.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263b062b932b430b796b396b073b243b062b932429032106073b263716342914091))).map Grid.toRows)
private def box5674_6_gram80_run8 : Option (Grid 12) := box5674_6_gram80_run8Rows.map Grid.ofRows
private theorem box5674_6_gram80_run8_eq : (box5674_6_gram80_run0.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263b062b932b430b796b396b073b243b062b932429032106073b263716342914091)) = box5674_6_gram80_run8 := by decide +kernel

private def box5674_6_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram80_run8.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263b062b932b430b796b396b073b243b062))).map Grid.toRows)
private def box5674_6_gram80_run16 : Option (Grid 12) := box5674_6_gram80_run16Rows.map Grid.ofRows
private theorem box5674_6_gram80_run16_eq : (box5674_6_gram80_run8.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263b062b932b430b796b396b073b243b062)) = box5674_6_gram80_run16 := by decide +kernel

private def box5674_6_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram80_run16.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263))).map Grid.toRows)
private def box5674_6_gram80_run24 : Option (Grid 12) := box5674_6_gram80_run24Rows.map Grid.ofRows
private theorem box5674_6_gram80_run24_eq : (box5674_6_gram80_run16.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263)) = box5674_6_gram80_run24 := by decide +kernel

private def box5674_6_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram80_run24.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174))).map Grid.toRows)
private def box5674_6_gram80_run32 : Option (Grid 12) := box5674_6_gram80_run32Rows.map Grid.ofRows
private theorem box5674_6_gram80_run32_eq : (box5674_6_gram80_run24.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174)) = box5674_6_gram80_run32 := by decide +kernel

private def box5674_6_gram80_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram80_run32.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162))).map Grid.toRows)
private def box5674_6_gram80_run40 : Option (Grid 12) := box5674_6_gram80_run40Rows.map Grid.ofRows
private theorem box5674_6_gram80_run40_eq : (box5674_6_gram80_run32.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162)) = box5674_6_gram80_run40 := by decide +kernel

private def box5674_6_gram80_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram80_run40.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031))).map Grid.toRows)
private def box5674_6_gram80_run48 : Option (Grid 12) := box5674_6_gram80_run48Rows.map Grid.ofRows
private theorem box5674_6_gram80_run48_eq : (box5674_6_gram80_run40.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031)) = box5674_6_gram80_run48 := by decide +kernel

private def box5674_6_gram80_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram80_run48.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b43021303210))).map Grid.toRows)
private def box5674_6_gram80_run56 : Option (Grid 12) := box5674_6_gram80_run56Rows.map Grid.ofRows
private theorem box5674_6_gram80_run56_eq : (box5674_6_gram80_run48.bind (run row5674Orientation.signs 8 0xb1848174b1626132b261b43021303210)) = box5674_6_gram80_run56 := by decide +kernel

private theorem box5674_6_gram80_run : box5674_6_gram79_left.bind (run row5674Orientation.signs 64 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263b062b932b430b796b396b073b243b062b932429032106073b26371634291409132612190b796b3967693907390634391) = box5674_6_gram80_run56 :=
  run_from_eq row5674Orientation.signs 8 56 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263b062b932b430b796b396b073b243b062b932429032106073b26371634291409132612190b796b3967693907390634391 box5674_6_gram80_run0_eq (run_from_eq row5674Orientation.signs 8 48 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263b062b932b430b796b396b073b243b062b932429032106073b263716342914091 box5674_6_gram80_run8_eq (run_from_eq row5674Orientation.signs 8 40 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263b062b932b430b796b396b073b243b062 box5674_6_gram80_run16_eq (run_from_eq row5674Orientation.signs 8 32 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263 box5674_6_gram80_run24_eq (run_from_eq row5674Orientation.signs 8 24 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174 box5674_6_gram80_run32_eq (run_from_eq row5674Orientation.signs 8 16 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162 box5674_6_gram80_run40_eq (run_from_eq row5674Orientation.signs 8 8 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031 box5674_6_gram80_run48_eq (box5674_6_gram80_run56_eq)))))))

def box5674_6_gram80 : Tree 12 := .close 64 0xb1848174b1626132b261b4302130321074b821b6b796b1848174b062b291b031b921b43074b8b796b396b1848174b162b062b932b291b43074b8b396b1848174b073b062b932b43074b8b796b073b263b062b932b430b796b396b073b243b062b932429032106073b26371634291409132612190b796b3967693907390634391
private theorem box5674_6_gram80_checked : box5674_6_gram80.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram79_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram80_run (by decide +kernel)

private def box5674_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram79_right.bind (run row5674Orientation.signs 8 0x9732926121303210329772a575902130a297329772a5a2957293906395a26032a297329772a57590a2937293906395a2506260323210a295a29395a221303210a295a29395a22130a3973296a293))).map Grid.toRows)
private def box5674_6_gram81_run0 : Option (Grid 12) := box5674_6_gram81_run0Rows.map Grid.ofRows
private theorem box5674_6_gram81_run0_eq : (box5674_6_gram79_right.bind (run row5674Orientation.signs 8 0x9732926121303210329772a575902130a297329772a5a2957293906395a26032a297329772a57590a2937293906395a2506260323210a295a29395a221303210a295a29395a22130a3973296a293)) = box5674_6_gram81_run0 := by decide +kernel

private def box5674_6_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram81_run0.bind (run row5674Orientation.signs 8 0x9732926121303210329772a575902130a297329772a5a2957293906395a26032a297329772a57590a2937293906395a2506260323210a295a29395a22130))).map Grid.toRows)
private def box5674_6_gram81_run8 : Option (Grid 12) := box5674_6_gram81_run8Rows.map Grid.ofRows
private theorem box5674_6_gram81_run8_eq : (box5674_6_gram81_run0.bind (run row5674Orientation.signs 8 0x9732926121303210329772a575902130a297329772a5a2957293906395a26032a297329772a57590a2937293906395a2506260323210a295a29395a22130)) = box5674_6_gram81_run8 := by decide +kernel

private def box5674_6_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram81_run8.bind (run row5674Orientation.signs 8 0x9732926121303210329772a575902130a297329772a5a2957293906395a26032a297329772a57590a29372939063))).map Grid.toRows)
private def box5674_6_gram81_run16 : Option (Grid 12) := box5674_6_gram81_run16Rows.map Grid.ofRows
private theorem box5674_6_gram81_run16_eq : (box5674_6_gram81_run8.bind (run row5674Orientation.signs 8 0x9732926121303210329772a575902130a297329772a5a2957293906395a26032a297329772a57590a29372939063)) = box5674_6_gram81_run16 := by decide +kernel

private def box5674_6_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram81_run16.bind (run row5674Orientation.signs 8 0x9732926121303210329772a575902130a297329772a5a2957293906395a2))).map Grid.toRows)
private def box5674_6_gram81_run24 : Option (Grid 12) := box5674_6_gram81_run24Rows.map Grid.ofRows
private theorem box5674_6_gram81_run24_eq : (box5674_6_gram81_run16.bind (run row5674Orientation.signs 8 0x9732926121303210329772a575902130a297329772a5a2957293906395a2)) = box5674_6_gram81_run24 := by decide +kernel

private def box5674_6_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram81_run24.bind (run row5674Orientation.signs 7 0x9732926121303210329772a57590))).map Grid.toRows)
private def box5674_6_gram81_run32 : Option (Grid 12) := box5674_6_gram81_run32Rows.map Grid.ofRows
private theorem box5674_6_gram81_run32_eq : (box5674_6_gram81_run24.bind (run row5674Orientation.signs 7 0x9732926121303210329772a57590)) = box5674_6_gram81_run32 := by decide +kernel

private theorem box5674_6_gram81_run : box5674_6_gram79_right.bind (run row5674Orientation.signs 39 0x9732926121303210329772a575902130a297329772a5a2957293906395a26032a297329772a57590a2937293906395a2506260323210a295a29395a221303210a295a29395a22130a3973296a293) = box5674_6_gram81_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0x9732926121303210329772a575902130a297329772a5a2957293906395a26032a297329772a57590a2937293906395a2506260323210a295a29395a221303210a295a29395a22130a3973296a293 box5674_6_gram81_run0_eq (run_from_eq row5674Orientation.signs 8 23 0x9732926121303210329772a575902130a297329772a5a2957293906395a26032a297329772a57590a2937293906395a2506260323210a295a29395a22130 box5674_6_gram81_run8_eq (run_from_eq row5674Orientation.signs 8 15 0x9732926121303210329772a575902130a297329772a5a2957293906395a26032a297329772a57590a29372939063 box5674_6_gram81_run16_eq (run_from_eq row5674Orientation.signs 8 7 0x9732926121303210329772a575902130a297329772a5a2957293906395a2 box5674_6_gram81_run24_eq (box5674_6_gram81_run32_eq))))

def box5674_6_gram81 : Tree 12 := .close 39 0x9732926121303210329772a575902130a297329772a5a2957293906395a26032a297329772a57590a2937293906395a2506260323210a295a29395a221303210a295a29395a22130a3973296a293
private theorem box5674_6_gram81_checked : box5674_6_gram81.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram79_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram81_run (by decide +kernel)

def box5674_6_gram79 : Tree 12 := .split 0 0x0 3 9 (-147400396177899) box5674_6_gram80 box5674_6_gram81
private theorem box5674_6_gram79_checked : box5674_6_gram79.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram77_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram79_run box5674_6_gram79_left_eq box5674_6_gram79_right_eq box5674_6_gram80_checked box5674_6_gram81_checked

def box5674_6_gram77 : Tree 12 := .split 5 0xa173a063a697a397b932 1 9 (41641930874279) box5674_6_gram78 box5674_6_gram79
private theorem box5674_6_gram77_checked : box5674_6_gram77.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram76_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram77_run box5674_6_gram77_left_eq box5674_6_gram77_right_eq box5674_6_gram78_checked box5674_6_gram79_checked

private def box5674_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram76_right.bind (run row5674Orientation.signs 8 0xb263a29595a2a291b396a173a397719676939073b932))).map Grid.toRows)
private def box5674_6_gram82_run0 : Option (Grid 12) := box5674_6_gram82_run0Rows.map Grid.ofRows
private theorem box5674_6_gram82_run0_eq : (box5674_6_gram76_right.bind (run row5674Orientation.signs 8 0xb263a29595a2a291b396a173a397719676939073b932)) = box5674_6_gram82_run0 := by decide +kernel

private def box5674_6_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram82_run0.bind (run row5674Orientation.signs 3 0xb263a29595a2))).map Grid.toRows)
private def box5674_6_gram82_run8 : Option (Grid 12) := box5674_6_gram82_run8Rows.map Grid.ofRows
private theorem box5674_6_gram82_run8_eq : (box5674_6_gram82_run0.bind (run row5674Orientation.signs 3 0xb263a29595a2)) = box5674_6_gram82_run8 := by decide +kernel

private theorem box5674_6_gram82_run : box5674_6_gram76_right.bind (run row5674Orientation.signs 11 0xb263a29595a2a291b396a173a397719676939073b932) = box5674_6_gram82_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0xb263a29595a2a291b396a173a397719676939073b932 box5674_6_gram82_run0_eq (box5674_6_gram82_run8_eq)

private def box5674_6_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram82_run8 0 0 1 9 (41641930874279) false).map Grid.toRows)
private def box5674_6_gram82_left : Option (Grid 12) := box5674_6_gram82_leftRows.map Grid.ofRows
private theorem box5674_6_gram82_left_eq : splitChild? row5674Orientation.signs box5674_6_gram82_run8 0 0 1 9 (41641930874279) false = box5674_6_gram82_left := by decide +kernel

private def box5674_6_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram82_run8 0 0 1 9 (41641930874279) true).map Grid.toRows)
private def box5674_6_gram82_right : Option (Grid 12) := box5674_6_gram82_rightRows.map Grid.ofRows
private theorem box5674_6_gram82_right_eq : splitChild? row5674Orientation.signs box5674_6_gram82_run8 0 0 1 9 (41641930874279) true = box5674_6_gram82_right := by decide +kernel

private def box5674_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram82_left.bind (run row5674Orientation.signs 8 0x72a5a29595a2a2917291926175902190a17695a2a6917691a29192612190))).map Grid.toRows)
private def box5674_6_gram83_run0 : Option (Grid 12) := box5674_6_gram83_run0Rows.map Grid.ofRows
private theorem box5674_6_gram83_run0_eq : (box5674_6_gram82_left.bind (run row5674Orientation.signs 8 0x72a5a29595a2a2917291926175902190a17695a2a6917691a29192612190)) = box5674_6_gram83_run0 := by decide +kernel

private def box5674_6_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram83_run0.bind (run row5674Orientation.signs 7 0x72a5a29595a2a291729192617590))).map Grid.toRows)
private def box5674_6_gram83_run8 : Option (Grid 12) := box5674_6_gram83_run8Rows.map Grid.ofRows
private theorem box5674_6_gram83_run8_eq : (box5674_6_gram83_run0.bind (run row5674Orientation.signs 7 0x72a5a29595a2a291729192617590)) = box5674_6_gram83_run8 := by decide +kernel

private theorem box5674_6_gram83_run : box5674_6_gram82_left.bind (run row5674Orientation.signs 15 0x72a5a29595a2a2917291926175902190a17695a2a6917691a29192612190) = box5674_6_gram83_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x72a5a29595a2a2917291926175902190a17695a2a6917691a29192612190 box5674_6_gram83_run0_eq (box5674_6_gram83_run8_eq)

def box5674_6_gram83 : Tree 12 := .close 15 0x72a5a29595a2a2917291926175902190a17695a2a6917691a29192612190
private theorem box5674_6_gram83_checked : box5674_6_gram83.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram82_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram83_run (by decide +kernel)

private def box5674_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram82_right.bind (run row5674Orientation.signs 5 0xb073b796b062b9324391))).map Grid.toRows)
private def box5674_6_gram84_run0 : Option (Grid 12) := box5674_6_gram84_run0Rows.map Grid.ofRows
private theorem box5674_6_gram84_run0_eq : (box5674_6_gram82_right.bind (run row5674Orientation.signs 5 0xb073b796b062b9324391)) = box5674_6_gram84_run0 := by decide +kernel

private theorem box5674_6_gram84_run : box5674_6_gram82_right.bind (run row5674Orientation.signs 5 0xb073b796b062b9324391) = box5674_6_gram84_run0 :=
  box5674_6_gram84_run0_eq

private def box5674_6_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram84_run0 0 0 3 9 (-147400396177899) false).map Grid.toRows)
private def box5674_6_gram84_left : Option (Grid 12) := box5674_6_gram84_leftRows.map Grid.ofRows
private theorem box5674_6_gram84_left_eq : splitChild? row5674Orientation.signs box5674_6_gram84_run0 0 0 3 9 (-147400396177899) false = box5674_6_gram84_left := by decide +kernel

private def box5674_6_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram84_run0 0 0 3 9 (-147400396177899) true).map Grid.toRows)
private def box5674_6_gram84_right : Option (Grid 12) := box5674_6_gram84_rightRows.map Grid.ofRows
private theorem box5674_6_gram84_right_eq : splitChild? row5674Orientation.signs box5674_6_gram84_run0 0 0 3 9 (-147400396177899) true = box5674_6_gram84_right := by decide +kernel

private def box5674_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram84_left.bind (run row5674Orientation.signs 8 0x321021b6b1848174b24342913261749042902190b43074b8b0734091b430b796b396769390739063439140919031))).map Grid.toRows)
private def box5674_6_gram85_run0 : Option (Grid 12) := box5674_6_gram85_run0Rows.map Grid.ofRows
private theorem box5674_6_gram85_run0_eq : (box5674_6_gram84_left.bind (run row5674Orientation.signs 8 0x321021b6b1848174b24342913261749042902190b43074b8b0734091b430b796b396769390739063439140919031)) = box5674_6_gram85_run0 := by decide +kernel

private def box5674_6_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram85_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b24342913261749042902190b43074b8b0734091b430))).map Grid.toRows)
private def box5674_6_gram85_run8 : Option (Grid 12) := box5674_6_gram85_run8Rows.map Grid.ofRows
private theorem box5674_6_gram85_run8_eq : (box5674_6_gram85_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b24342913261749042902190b43074b8b0734091b430)) = box5674_6_gram85_run8 := by decide +kernel

private def box5674_6_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram85_run8.bind (run row5674Orientation.signs 7 0x321021b6b1848174b24342913261))).map Grid.toRows)
private def box5674_6_gram85_run16 : Option (Grid 12) := box5674_6_gram85_run16Rows.map Grid.ofRows
private theorem box5674_6_gram85_run16_eq : (box5674_6_gram85_run8.bind (run row5674Orientation.signs 7 0x321021b6b1848174b24342913261)) = box5674_6_gram85_run16 := by decide +kernel

private theorem box5674_6_gram85_run : box5674_6_gram84_left.bind (run row5674Orientation.signs 23 0x321021b6b1848174b24342913261749042902190b43074b8b0734091b430b796b396769390739063439140919031) = box5674_6_gram85_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x321021b6b1848174b24342913261749042902190b43074b8b0734091b430b796b396769390739063439140919031 box5674_6_gram85_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x321021b6b1848174b24342913261749042902190b43074b8b0734091b430 box5674_6_gram85_run8_eq (box5674_6_gram85_run16_eq))

def box5674_6_gram85 : Tree 12 := .close 23 0x321021b6b1848174b24342913261749042902190b43074b8b0734091b430b796b396769390739063439140919031
private theorem box5674_6_gram85_checked : box5674_6_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram84_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram85_run (by decide +kernel)

private def box5674_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram84_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b396b430b073b062b9324091b796b39632967693b2939063b932))).map Grid.toRows)
private def box5674_6_gram86_run0 : Option (Grid 12) := box5674_6_gram86_run0Rows.map Grid.ofRows
private theorem box5674_6_gram86_run0_eq : (box5674_6_gram84_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b396b430b073b062b9324091b796b39632967693b2939063b932)) = box5674_6_gram86_run0 := by decide +kernel

private def box5674_6_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram86_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b396b430b073b062b932))).map Grid.toRows)
private def box5674_6_gram86_run8 : Option (Grid 12) := box5674_6_gram86_run8Rows.map Grid.ofRows
private theorem box5674_6_gram86_run8_eq : (box5674_6_gram86_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b396b430b073b062b932)) = box5674_6_gram86_run8 := by decide +kernel

private def box5674_6_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram86_run8.bind (run row5674Orientation.signs 3 0x321021b6b184))).map Grid.toRows)
private def box5674_6_gram86_run16 : Option (Grid 12) := box5674_6_gram86_run16Rows.map Grid.ofRows
private theorem box5674_6_gram86_run16_eq : (box5674_6_gram86_run8.bind (run row5674Orientation.signs 3 0x321021b6b184)) = box5674_6_gram86_run16 := by decide +kernel

private theorem box5674_6_gram86_run : box5674_6_gram84_right.bind (run row5674Orientation.signs 19 0x321021b6b1848174b43074b8b396b430b073b062b9324091b796b39632967693b2939063b932) = box5674_6_gram86_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x321021b6b1848174b43074b8b396b430b073b062b9324091b796b39632967693b2939063b932 box5674_6_gram86_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x321021b6b1848174b43074b8b396b430b073b062b932 box5674_6_gram86_run8_eq (box5674_6_gram86_run16_eq))

def box5674_6_gram86 : Tree 12 := .close 19 0x321021b6b1848174b43074b8b396b430b073b062b9324091b796b39632967693b2939063b932
private theorem box5674_6_gram86_checked : box5674_6_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram84_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram86_run (by decide +kernel)

def box5674_6_gram84 : Tree 12 := .split 5 0xb073b796b062b9324391 3 9 (-147400396177899) box5674_6_gram85 box5674_6_gram86
private theorem box5674_6_gram84_checked : box5674_6_gram84.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram82_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram84_run box5674_6_gram84_left_eq box5674_6_gram84_right_eq box5674_6_gram85_checked box5674_6_gram86_checked

def box5674_6_gram82 : Tree 12 := .split 11 0xb263a29595a2a291b396a173a397719676939073b932 1 9 (41641930874279) box5674_6_gram83 box5674_6_gram84
private theorem box5674_6_gram82_checked : box5674_6_gram82.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram76_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram82_run box5674_6_gram82_left_eq box5674_6_gram82_right_eq box5674_6_gram83_checked box5674_6_gram84_checked

def box5674_6_gram76 : Tree 12 := .split 4 0x71967693b2939063 7 9 (-89930292986378) box5674_6_gram77 box5674_6_gram82
private theorem box5674_6_gram76_checked : box5674_6_gram76.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram70_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram76_run box5674_6_gram76_left_eq box5674_6_gram76_right_eq box5674_6_gram77_checked box5674_6_gram82_checked

def box5674_6_gram70 : Tree 12 := .split 0 0x0 3 9 (-167058242280947) box5674_6_gram71 box5674_6_gram76
private theorem box5674_6_gram70_checked : box5674_6_gram70.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram69_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram70_run box5674_6_gram70_left_eq box5674_6_gram70_right_eq box5674_6_gram71_checked box5674_6_gram76_checked

private theorem box5674_6_gram87_run : box5674_6_gram69_right.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram69_right :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram69_right

private def box5674_6_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram69_right 0 0 3 9 (-157686829824198) false).map Grid.toRows)
private def box5674_6_gram87_left : Option (Grid 12) := box5674_6_gram87_leftRows.map Grid.ofRows
private theorem box5674_6_gram87_left_eq : splitChild? row5674Orientation.signs box5674_6_gram69_right 0 0 3 9 (-157686829824198) false = box5674_6_gram87_left := by decide +kernel

private def box5674_6_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram69_right 0 0 3 9 (-157686829824198) true).map Grid.toRows)
private def box5674_6_gram87_right : Option (Grid 12) := box5674_6_gram87_rightRows.map Grid.ofRows
private theorem box5674_6_gram87_right_eq : splitChild? row5674Orientation.signs box5674_6_gram69_right 0 0 3 9 (-157686829824198) true = box5674_6_gram87_right := by decide +kernel

private def box5674_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram87_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_6_gram88_run0 : Option (Grid 12) := box5674_6_gram88_run0Rows.map Grid.ofRows
private theorem box5674_6_gram88_run0_eq : (box5674_6_gram87_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_6_gram88_run0 := by decide +kernel

private theorem box5674_6_gram88_run : box5674_6_gram87_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_6_gram88_run0 :=
  box5674_6_gram88_run0_eq

def box5674_6_gram88 : Tree 12 := .close 1 0x9031
private theorem box5674_6_gram88_checked : box5674_6_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram87_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram88_run (by decide +kernel)

private def box5674_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram87_right.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063))).map Grid.toRows)
private def box5674_6_gram89_run0 : Option (Grid 12) := box5674_6_gram89_run0Rows.map Grid.ofRows
private theorem box5674_6_gram89_run0_eq : (box5674_6_gram87_right.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063)) = box5674_6_gram89_run0 := by decide +kernel

private theorem box5674_6_gram89_run : box5674_6_gram87_right.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063) = box5674_6_gram89_run0 :=
  box5674_6_gram89_run0_eq

private def box5674_6_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram89_run0 0 0 7 9 (-89930292986378) false).map Grid.toRows)
private def box5674_6_gram89_left : Option (Grid 12) := box5674_6_gram89_leftRows.map Grid.ofRows
private theorem box5674_6_gram89_left_eq : splitChild? row5674Orientation.signs box5674_6_gram89_run0 0 0 7 9 (-89930292986378) false = box5674_6_gram89_left := by decide +kernel

private def box5674_6_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram89_run0 0 0 7 9 (-89930292986378) true).map Grid.toRows)
private def box5674_6_gram89_right : Option (Grid 12) := box5674_6_gram89_rightRows.map Grid.ofRows
private theorem box5674_6_gram89_right_eq : splitChild? row5674Orientation.signs box5674_6_gram89_run0 0 0 7 9 (-89930292986378) true = box5674_6_gram89_right := by decide +kernel

private def box5674_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram89_left.bind (run row5674Orientation.signs 4 0xa29595a2a293a397))).map Grid.toRows)
private def box5674_6_gram90_run0 : Option (Grid 12) := box5674_6_gram90_run0Rows.map Grid.ofRows
private theorem box5674_6_gram90_run0_eq : (box5674_6_gram89_left.bind (run row5674Orientation.signs 4 0xa29595a2a293a397)) = box5674_6_gram90_run0 := by decide +kernel

private theorem box5674_6_gram90_run : box5674_6_gram89_left.bind (run row5674Orientation.signs 4 0xa29595a2a293a397) = box5674_6_gram90_run0 :=
  box5674_6_gram90_run0_eq

private def box5674_6_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram90_run0 0 0 3 9 (-142714689949524) false).map Grid.toRows)
private def box5674_6_gram90_left : Option (Grid 12) := box5674_6_gram90_leftRows.map Grid.ofRows
private theorem box5674_6_gram90_left_eq : splitChild? row5674Orientation.signs box5674_6_gram90_run0 0 0 3 9 (-142714689949524) false = box5674_6_gram90_left := by decide +kernel

private def box5674_6_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram90_run0 0 0 3 9 (-142714689949524) true).map Grid.toRows)
private def box5674_6_gram90_right : Option (Grid 12) := box5674_6_gram90_rightRows.map Grid.ofRows
private theorem box5674_6_gram90_right_eq : splitChild? row5674Orientation.signs box5674_6_gram90_run0 0 0 3 9 (-142714689949524) true = box5674_6_gram90_right := by decide +kernel

private def box5674_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram90_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_6_gram91_run0 : Option (Grid 12) := box5674_6_gram91_run0Rows.map Grid.ofRows
private theorem box5674_6_gram91_run0_eq : (box5674_6_gram90_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_6_gram91_run0 := by decide +kernel

private theorem box5674_6_gram91_run : box5674_6_gram90_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_6_gram91_run0 :=
  box5674_6_gram91_run0_eq

def box5674_6_gram91 : Tree 12 := .close 1 0x9031
private theorem box5674_6_gram91_checked : box5674_6_gram91.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram90_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram91_run (by decide +kernel)

private def box5674_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram90_right.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295a293729395a2759021303210a295a29395a250626032903121303210a295a2939173716395a22130a39732967693a2939063))).map Grid.toRows)
private def box5674_6_gram92_run0 : Option (Grid 12) := box5674_6_gram92_run0Rows.map Grid.ofRows
private theorem box5674_6_gram92_run0_eq : (box5674_6_gram90_right.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295a293729395a2759021303210a295a29395a250626032903121303210a295a2939173716395a22130a39732967693a2939063)) = box5674_6_gram92_run0 := by decide +kernel

private def box5674_6_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram92_run0.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295a293729395a2759021303210a295a29395a250626032903121303210a295a2939173))).map Grid.toRows)
private def box5674_6_gram92_run8 : Option (Grid 12) := box5674_6_gram92_run8Rows.map Grid.ofRows
private theorem box5674_6_gram92_run8_eq : (box5674_6_gram92_run0.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295a293729395a2759021303210a295a29395a250626032903121303210a295a2939173)) = box5674_6_gram92_run8 := by decide +kernel

private def box5674_6_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram92_run8.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295a293729395a2759021303210a295a29395a2))).map Grid.toRows)
private def box5674_6_gram92_run16 : Option (Grid 12) := box5674_6_gram92_run16Rows.map Grid.ofRows
private theorem box5674_6_gram92_run16_eq : (box5674_6_gram92_run8.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295a293729395a2759021303210a295a29395a2)) = box5674_6_gram92_run16 := by decide +kernel

private def box5674_6_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram92_run16.bind (run row5674Orientation.signs 7 0x937297323210329772a5a295a293))).map Grid.toRows)
private def box5674_6_gram92_run24 : Option (Grid 12) := box5674_6_gram92_run24Rows.map Grid.ofRows
private theorem box5674_6_gram92_run24_eq : (box5674_6_gram92_run16.bind (run row5674Orientation.signs 7 0x937297323210329772a5a295a293)) = box5674_6_gram92_run24 := by decide +kernel

private theorem box5674_6_gram92_run : box5674_6_gram90_right.bind (run row5674Orientation.signs 31 0x937297323210329772a5a295a293729395a2759021303210a295a29395a250626032903121303210a295a2939173716395a22130a39732967693a2939063) = box5674_6_gram92_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x937297323210329772a5a295a293729395a2759021303210a295a29395a250626032903121303210a295a2939173716395a22130a39732967693a2939063 box5674_6_gram92_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x937297323210329772a5a295a293729395a2759021303210a295a29395a250626032903121303210a295a2939173 box5674_6_gram92_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x937297323210329772a5a295a293729395a2759021303210a295a29395a2 box5674_6_gram92_run16_eq (box5674_6_gram92_run24_eq)))

def box5674_6_gram92 : Tree 12 := .close 31 0x937297323210329772a5a295a293729395a2759021303210a295a29395a250626032903121303210a295a2939173716395a22130a39732967693a2939063
private theorem box5674_6_gram92_checked : box5674_6_gram92.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram90_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram92_run (by decide +kernel)

def box5674_6_gram90 : Tree 12 := .split 4 0xa29595a2a293a397 3 9 (-142714689949524) box5674_6_gram91 box5674_6_gram92
private theorem box5674_6_gram90_checked : box5674_6_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram89_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram90_run box5674_6_gram90_left_eq box5674_6_gram90_right_eq box5674_6_gram91_checked box5674_6_gram92_checked

private def box5674_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram89_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932b291b43074b8b184b073b430b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073))).map Grid.toRows)
private def box5674_6_gram93_run0 : Option (Grid 12) := box5674_6_gram93_run0Rows.map Grid.ofRows
private theorem box5674_6_gram93_run0_eq : (box5674_6_gram89_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932b291b43074b8b184b073b430b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073)) = box5674_6_gram93_run0 := by decide +kernel

private def box5674_6_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram93_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932b291b43074b8b184b073b430b796b396b062b932b291b184817474b87490b430))).map Grid.toRows)
private def box5674_6_gram93_run8 : Option (Grid 12) := box5674_6_gram93_run8Rows.map Grid.ofRows
private theorem box5674_6_gram93_run8_eq : (box5674_6_gram93_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932b291b43074b8b184b073b430b796b396b062b932b291b184817474b87490b430)) = box5674_6_gram93_run8 := by decide +kernel

private def box5674_6_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram93_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932b291b43074b8b184b073b430b796b396))).map Grid.toRows)
private def box5674_6_gram93_run16 : Option (Grid 12) := box5674_6_gram93_run16Rows.map Grid.ofRows
private theorem box5674_6_gram93_run16_eq : (box5674_6_gram93_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932b291b43074b8b184b073b430b796b396)) = box5674_6_gram93_run16 := by decide +kernel

private def box5674_6_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram93_run16.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932))).map Grid.toRows)
private def box5674_6_gram93_run24 : Option (Grid 12) := box5674_6_gram93_run24Rows.map Grid.ofRows
private theorem box5674_6_gram93_run24_eq : (box5674_6_gram93_run16.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932)) = box5674_6_gram93_run24 := by decide +kernel

private def box5674_6_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram93_run24.bind (run row5674Orientation.signs 7 0x321021b6b1848174b43074b8b031))).map Grid.toRows)
private def box5674_6_gram93_run32 : Option (Grid 12) := box5674_6_gram93_run32Rows.map Grid.ofRows
private theorem box5674_6_gram93_run32_eq : (box5674_6_gram93_run24.bind (run row5674Orientation.signs 7 0x321021b6b1848174b43074b8b031)) = box5674_6_gram93_run32 := by decide +kernel

private theorem box5674_6_gram93_run : box5674_6_gram89_right.bind (run row5674Orientation.signs 39 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932b291b43074b8b184b073b430b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073) = box5674_6_gram93_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932b291b43074b8b184b073b430b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073 box5674_6_gram93_run0_eq (run_from_eq row5674Orientation.signs 8 23 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932b291b43074b8b184b073b430b796b396b062b932b291b184817474b87490b430 box5674_6_gram93_run8_eq (run_from_eq row5674Orientation.signs 8 15 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932b291b43074b8b184b073b430b796b396 box5674_6_gram93_run16_eq (run_from_eq row5674Orientation.signs 8 7 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932 box5674_6_gram93_run24_eq (box5674_6_gram93_run32_eq))))

def box5674_6_gram93 : Tree 12 := .close 39 0x321021b6b1848174b43074b8b031b4304097b396b1848174b162b062b932b291b43074b8b184b073b430b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073
private theorem box5674_6_gram93_checked : box5674_6_gram93.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram89_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram93_run (by decide +kernel)

def box5674_6_gram89 : Tree 12 := .split 5 0xb396b062b932b2939063 7 9 (-89930292986378) box5674_6_gram90 box5674_6_gram93
private theorem box5674_6_gram89_checked : box5674_6_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram87_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram89_run box5674_6_gram89_left_eq box5674_6_gram89_right_eq box5674_6_gram90_checked box5674_6_gram93_checked

def box5674_6_gram87 : Tree 12 := .split 0 0x0 3 9 (-157686829824198) box5674_6_gram88 box5674_6_gram89
private theorem box5674_6_gram87_checked : box5674_6_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram69_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram87_run box5674_6_gram87_left_eq box5674_6_gram87_right_eq box5674_6_gram88_checked box5674_6_gram89_checked

def box5674_6_gram69 : Tree 12 := .split 0 0x0 1 9 (63219753662580) box5674_6_gram70 box5674_6_gram87
private theorem box5674_6_gram69_checked : box5674_6_gram69.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram68_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram69_run box5674_6_gram69_left_eq box5674_6_gram69_right_eq box5674_6_gram70_checked box5674_6_gram87_checked

private def box5674_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram68_right.bind (run row5674Orientation.signs 7 0x937676939063a397937676939073))).map Grid.toRows)
private def box5674_6_gram94_run0 : Option (Grid 12) := box5674_6_gram94_run0Rows.map Grid.ofRows
private theorem box5674_6_gram94_run0_eq : (box5674_6_gram68_right.bind (run row5674Orientation.signs 7 0x937676939063a397937676939073)) = box5674_6_gram94_run0 := by decide +kernel

private theorem box5674_6_gram94_run : box5674_6_gram68_right.bind (run row5674Orientation.signs 7 0x937676939063a397937676939073) = box5674_6_gram94_run0 :=
  box5674_6_gram94_run0_eq

private def box5674_6_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram94_run0 0 0 1 9 (63219753662580) false).map Grid.toRows)
private def box5674_6_gram94_left : Option (Grid 12) := box5674_6_gram94_leftRows.map Grid.ofRows
private theorem box5674_6_gram94_left_eq : splitChild? row5674Orientation.signs box5674_6_gram94_run0 0 0 1 9 (63219753662580) false = box5674_6_gram94_left := by decide +kernel

private def box5674_6_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram94_run0 0 0 1 9 (63219753662580) true).map Grid.toRows)
private def box5674_6_gram94_right : Option (Grid 12) := box5674_6_gram94_rightRows.map Grid.ofRows
private theorem box5674_6_gram94_right_eq : splitChild? row5674Orientation.signs box5674_6_gram94_run0 0 0 1 9 (63219753662580) true = box5674_6_gram94_right := by decide +kernel

private def box5674_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram94_left.bind (run row5674Orientation.signs 3 0xa091a1737192))).map Grid.toRows)
private def box5674_6_gram95_run0 : Option (Grid 12) := box5674_6_gram95_run0Rows.map Grid.ofRows
private theorem box5674_6_gram95_run0_eq : (box5674_6_gram94_left.bind (run row5674Orientation.signs 3 0xa091a1737192)) = box5674_6_gram95_run0 := by decide +kernel

private theorem box5674_6_gram95_run : box5674_6_gram94_left.bind (run row5674Orientation.signs 3 0xa091a1737192) = box5674_6_gram95_run0 :=
  box5674_6_gram95_run0_eq

private def box5674_6_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram95_run0 0 0 3 9 (-159104090424832) false).map Grid.toRows)
private def box5674_6_gram95_left : Option (Grid 12) := box5674_6_gram95_leftRows.map Grid.ofRows
private theorem box5674_6_gram95_left_eq : splitChild? row5674Orientation.signs box5674_6_gram95_run0 0 0 3 9 (-159104090424832) false = box5674_6_gram95_left := by decide +kernel

private def box5674_6_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram95_run0 0 0 3 9 (-159104090424832) true).map Grid.toRows)
private def box5674_6_gram95_right : Option (Grid 12) := box5674_6_gram95_rightRows.map Grid.ofRows
private theorem box5674_6_gram95_right_eq : splitChild? row5674Orientation.signs box5674_6_gram95_run0 0 0 3 9 (-159104090424832) true = box5674_6_gram95_right := by decide +kernel

private def box5674_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram95_left.bind (run row5674Orientation.signs 8 0xa590957075606520a09760975097709690765092926195a0769091306130a09760977096917690767693609390739763))).map Grid.toRows)
private def box5674_6_gram96_run0 : Option (Grid 12) := box5674_6_gram96_run0Rows.map Grid.ofRows
private theorem box5674_6_gram96_run0_eq : (box5674_6_gram95_left.bind (run row5674Orientation.signs 8 0xa590957075606520a09760975097709690765092926195a0769091306130a09760977096917690767693609390739763)) = box5674_6_gram96_run0 := by decide +kernel

private def box5674_6_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram96_run0.bind (run row5674Orientation.signs 8 0xa590957075606520a09760975097709690765092926195a0769091306130a097))).map Grid.toRows)
private def box5674_6_gram96_run8 : Option (Grid 12) := box5674_6_gram96_run8Rows.map Grid.ofRows
private theorem box5674_6_gram96_run8_eq : (box5674_6_gram96_run0.bind (run row5674Orientation.signs 8 0xa590957075606520a09760975097709690765092926195a0769091306130a097)) = box5674_6_gram96_run8 := by decide +kernel

private def box5674_6_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram96_run8.bind (run row5674Orientation.signs 8 0xa590957075606520a097609750977096))).map Grid.toRows)
private def box5674_6_gram96_run16 : Option (Grid 12) := box5674_6_gram96_run16Rows.map Grid.ofRows
private theorem box5674_6_gram96_run16_eq : (box5674_6_gram96_run8.bind (run row5674Orientation.signs 8 0xa590957075606520a097609750977096)) = box5674_6_gram96_run16 := by decide +kernel

private theorem box5674_6_gram96_run : box5674_6_gram95_left.bind (run row5674Orientation.signs 24 0xa590957075606520a09760975097709690765092926195a0769091306130a09760977096917690767693609390739763) = box5674_6_gram96_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0xa590957075606520a09760975097709690765092926195a0769091306130a09760977096917690767693609390739763 box5674_6_gram96_run0_eq (run_from_eq row5674Orientation.signs 8 8 0xa590957075606520a09760975097709690765092926195a0769091306130a097 box5674_6_gram96_run8_eq (box5674_6_gram96_run16_eq))

def box5674_6_gram96 : Tree 12 := .close 24 0xa590957075606520a09760975097709690765092926195a0769091306130a09760977096917690767693609390739763
private theorem box5674_6_gram96_checked : box5674_6_gram96.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram95_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram96_run (by decide +kernel)

private def box5674_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram95_right.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b27691769076b073b062b932439140919761926132617290219061976097b796719691769076b9327691976171967693b293))).map Grid.toRows)
private def box5674_6_gram97_run0 : Option (Grid 12) := box5674_6_gram97_run0Rows.map Grid.ofRows
private theorem box5674_6_gram97_run0_eq : (box5674_6_gram95_right.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b27691769076b073b062b932439140919761926132617290219061976097b796719691769076b9327691976171967693b293)) = box5674_6_gram97_run0 := by decide +kernel

private def box5674_6_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram97_run0.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b27691769076b073b062b932439140919761926132617290219061976097b7967196))).map Grid.toRows)
private def box5674_6_gram97_run8 : Option (Grid 12) := box5674_6_gram97_run8Rows.map Grid.ofRows
private theorem box5674_6_gram97_run8_eq : (box5674_6_gram97_run0.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b27691769076b073b062b932439140919761926132617290219061976097b7967196)) = box5674_6_gram97_run8 := by decide +kernel

private def box5674_6_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram97_run8.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b27691769076b073b062b932439140919761))).map Grid.toRows)
private def box5674_6_gram97_run16 : Option (Grid 12) := box5674_6_gram97_run16Rows.map Grid.ofRows
private theorem box5674_6_gram97_run16_eq : (box5674_6_gram97_run8.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b27691769076b073b062b932439140919761)) = box5674_6_gram97_run16 := by decide +kernel

private def box5674_6_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram97_run16.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b276))).map Grid.toRows)
private def box5674_6_gram97_run24 : Option (Grid 12) := box5674_6_gram97_run24Rows.map Grid.ofRows
private theorem box5674_6_gram97_run24_eq : (box5674_6_gram97_run16.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b276)) = box5674_6_gram97_run24 := by decide +kernel

private def box5674_6_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram97_run24.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b93240919761926174317031))).map Grid.toRows)
private def box5674_6_gram97_run32 : Option (Grid 12) := box5674_6_gram97_run32Rows.map Grid.ofRows
private theorem box5674_6_gram97_run32_eq : (box5674_6_gram97_run24.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b93240919761926174317031)) = box5674_6_gram97_run32 := by decide +kernel

private def box5674_6_gram97_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram97_run32.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396))).map Grid.toRows)
private def box5674_6_gram97_run40 : Option (Grid 12) := box5674_6_gram97_run40Rows.map Grid.ofRows
private theorem box5674_6_gram97_run40_eq : (box5674_6_gram97_run32.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396)) = box5674_6_gram97_run40 := by decide +kernel

private def box5674_6_gram97_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram97_run40.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197))).map Grid.toRows)
private def box5674_6_gram97_run48 : Option (Grid 12) := box5674_6_gram97_run48Rows.map Grid.ofRows
private theorem box5674_6_gram97_run48_eq : (box5674_6_gram97_run40.bind (run row5674Orientation.signs 8 0x21b6b18481742190b430431074b86197)) = box5674_6_gram97_run48 := by decide +kernel

private theorem box5674_6_gram97_run : box5674_6_gram95_right.bind (run row5674Orientation.signs 56 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b27691769076b073b062b932439140919761926132617290219061976097b796719691769076b9327691976171967693b293) = box5674_6_gram97_run48 :=
  run_from_eq row5674Orientation.signs 8 48 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b27691769076b073b062b932439140919761926132617290219061976097b796719691769076b9327691976171967693b293 box5674_6_gram97_run0_eq (run_from_eq row5674Orientation.signs 8 40 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b27691769076b073b062b932439140919761926132617290219061976097b7967196 box5674_6_gram97_run8_eq (run_from_eq row5674Orientation.signs 8 32 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b27691769076b073b062b932439140919761 box5674_6_gram97_run16_eq (run_from_eq row5674Orientation.signs 8 24 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b276 box5674_6_gram97_run24_eq (run_from_eq row5674Orientation.signs 8 16 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b93240919761926174317031 box5674_6_gram97_run32_eq (run_from_eq row5674Orientation.signs 8 8 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396 box5674_6_gram97_run40_eq (box5674_6_gram97_run48_eq))))))

def box5674_6_gram97 : Tree 12 := .close 56 0x21b6b18481742190b430431074b86197409771969076b43074b86097b796b396b073b062b932409197619261743170312190b43032106197b796b3967196b27691769076b073b062b932439140919761926132617290219061976097b796719691769076b9327691976171967693b293
private theorem box5674_6_gram97_checked : box5674_6_gram97.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram95_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram97_run (by decide +kernel)

def box5674_6_gram95 : Tree 12 := .split 3 0xa091a1737192 3 9 (-159104090424832) box5674_6_gram96 box5674_6_gram97
private theorem box5674_6_gram95_checked : box5674_6_gram95.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram94_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram95_run box5674_6_gram95_left_eq box5674_6_gram95_right_eq box5674_6_gram96_checked box5674_6_gram97_checked

private def box5674_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram94_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_6_gram98_run0 : Option (Grid 12) := box5674_6_gram98_run0Rows.map Grid.ofRows
private theorem box5674_6_gram98_run0_eq : (box5674_6_gram94_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_6_gram98_run0 := by decide +kernel

private theorem box5674_6_gram98_run : box5674_6_gram94_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_6_gram98_run0 :=
  box5674_6_gram98_run0_eq

private def box5674_6_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram98_run0 0 0 3 9 (-157686829824198) false).map Grid.toRows)
private def box5674_6_gram98_left : Option (Grid 12) := box5674_6_gram98_leftRows.map Grid.ofRows
private theorem box5674_6_gram98_left_eq : splitChild? row5674Orientation.signs box5674_6_gram98_run0 0 0 3 9 (-157686829824198) false = box5674_6_gram98_left := by decide +kernel

private def box5674_6_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram98_run0 0 0 3 9 (-157686829824198) true).map Grid.toRows)
private def box5674_6_gram98_right : Option (Grid 12) := box5674_6_gram98_rightRows.map Grid.ofRows
private theorem box5674_6_gram98_right_eq : splitChild? row5674Orientation.signs box5674_6_gram98_run0 0 0 3 9 (-157686829824198) true = box5674_6_gram98_right := by decide +kernel

private def box5674_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram98_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_6_gram99_run0 : Option (Grid 12) := box5674_6_gram99_run0Rows.map Grid.ofRows
private theorem box5674_6_gram99_run0_eq : (box5674_6_gram98_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_6_gram99_run0 := by decide +kernel

private theorem box5674_6_gram99_run : box5674_6_gram98_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_6_gram99_run0 :=
  box5674_6_gram99_run0_eq

def box5674_6_gram99 : Tree 12 := .close 1 0x9031
private theorem box5674_6_gram99_checked : box5674_6_gram99.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram98_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram99_run (by decide +kernel)

private def box5674_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram98_right.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b396b073b062b9324091b7967693b2939063b932))).map Grid.toRows)
private def box5674_6_gram100_run0 : Option (Grid 12) := box5674_6_gram100_run0Rows.map Grid.ofRows
private theorem box5674_6_gram100_run0_eq : (box5674_6_gram98_right.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b396b073b062b9324091b7967693b2939063b932)) = box5674_6_gram100_run0 := by decide +kernel

private def box5674_6_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram100_run0.bind (run row5674Orientation.signs 7 0x90414097907474b8b430b396b073))).map Grid.toRows)
private def box5674_6_gram100_run8 : Option (Grid 12) := box5674_6_gram100_run8Rows.map Grid.ofRows
private theorem box5674_6_gram100_run8_eq : (box5674_6_gram100_run0.bind (run row5674Orientation.signs 7 0x90414097907474b8b430b396b073)) = box5674_6_gram100_run8 := by decide +kernel

private theorem box5674_6_gram100_run : box5674_6_gram98_right.bind (run row5674Orientation.signs 15 0x90414097907474b8b430b396b073b062b9324091b7967693b2939063b932) = box5674_6_gram100_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x90414097907474b8b430b396b073b062b9324091b7967693b2939063b932 box5674_6_gram100_run0_eq (box5674_6_gram100_run8_eq)

def box5674_6_gram100 : Tree 12 := .close 15 0x90414097907474b8b430b396b073b062b9324091b7967693b2939063b932
private theorem box5674_6_gram100_checked : box5674_6_gram100.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram98_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram100_run (by decide +kernel)

def box5674_6_gram98 : Tree 12 := .split 1 0x4391 3 9 (-157686829824198) box5674_6_gram99 box5674_6_gram100
private theorem box5674_6_gram98_checked : box5674_6_gram98.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram94_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram98_run box5674_6_gram98_left_eq box5674_6_gram98_right_eq box5674_6_gram99_checked box5674_6_gram100_checked

def box5674_6_gram94 : Tree 12 := .split 7 0x937676939063a397937676939073 1 9 (63219753662580) box5674_6_gram95 box5674_6_gram98
private theorem box5674_6_gram94_checked : box5674_6_gram94.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram68_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram94_run box5674_6_gram94_left_eq box5674_6_gram94_right_eq box5674_6_gram95_checked box5674_6_gram98_checked

def box5674_6_gram68 : Tree 12 := .split 1 0x9073 7 9 (-66641564686245) box5674_6_gram69 box5674_6_gram94
private theorem box5674_6_gram68_checked : box5674_6_gram68.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram67_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram68_run box5674_6_gram68_left_eq box5674_6_gram68_right_eq box5674_6_gram69_checked box5674_6_gram94_checked

private def box5674_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram67_right.bind (run row5674Orientation.signs 8 0x3210b29390636032213053203210213032105062603293212130321021303296))).map Grid.toRows)
private def box5674_6_gram101_run0 : Option (Grid 12) := box5674_6_gram101_run0Rows.map Grid.ofRows
private theorem box5674_6_gram101_run0_eq : (box5674_6_gram67_right.bind (run row5674Orientation.signs 8 0x3210b29390636032213053203210213032105062603293212130321021303296)) = box5674_6_gram101_run0 := by decide +kernel

private def box5674_6_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram101_run0.bind (run row5674Orientation.signs 8 0x3210b293906360322130532032102130))).map Grid.toRows)
private def box5674_6_gram101_run8 : Option (Grid 12) := box5674_6_gram101_run8Rows.map Grid.ofRows
private theorem box5674_6_gram101_run8_eq : (box5674_6_gram101_run0.bind (run row5674Orientation.signs 8 0x3210b293906360322130532032102130)) = box5674_6_gram101_run8 := by decide +kernel

private theorem box5674_6_gram101_run : box5674_6_gram67_right.bind (run row5674Orientation.signs 16 0x3210b29390636032213053203210213032105062603293212130321021303296) = box5674_6_gram101_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x3210b29390636032213053203210213032105062603293212130321021303296 box5674_6_gram101_run0_eq (box5674_6_gram101_run8_eq)

private def box5674_6_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram101_run8 0 0 7 9 (-66641564686245) false).map Grid.toRows)
private def box5674_6_gram101_left : Option (Grid 12) := box5674_6_gram101_leftRows.map Grid.ofRows
private theorem box5674_6_gram101_left_eq : splitChild? row5674Orientation.signs box5674_6_gram101_run8 0 0 7 9 (-66641564686245) false = box5674_6_gram101_left := by decide +kernel

private def box5674_6_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram101_run8 0 0 7 9 (-66641564686245) true).map Grid.toRows)
private def box5674_6_gram101_right : Option (Grid 12) := box5674_6_gram101_rightRows.map Grid.ofRows
private theorem box5674_6_gram101_right_eq : splitChild? row5674Orientation.signs box5674_6_gram101_run8 0 0 7 9 (-66641564686245) true = box5674_6_gram101_right := by decide +kernel

private theorem box5674_6_gram102_run : box5674_6_gram101_left.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram101_left :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram101_left

private def box5674_6_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram101_left 0 0 1 9 (72205235382694) false).map Grid.toRows)
private def box5674_6_gram102_left : Option (Grid 12) := box5674_6_gram102_leftRows.map Grid.ofRows
private theorem box5674_6_gram102_left_eq : splitChild? row5674Orientation.signs box5674_6_gram101_left 0 0 1 9 (72205235382694) false = box5674_6_gram102_left := by decide +kernel

private def box5674_6_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram101_left 0 0 1 9 (72205235382694) true).map Grid.toRows)
private def box5674_6_gram102_right : Option (Grid 12) := box5674_6_gram102_rightRows.map Grid.ofRows
private theorem box5674_6_gram102_right_eq : splitChild? row5674Orientation.signs box5674_6_gram101_left 0 0 1 9 (72205235382694) true = box5674_6_gram102_right := by decide +kernel

private def box5674_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram102_left.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3a2b39072759053a7a39795b6b39672a5a295a2b3ba9372939063b93293217590a39795b6b396b2939063b93291329321))).map Grid.toRows)
private def box5674_6_gram103_run0 : Option (Grid 12) := box5674_6_gram103_run0Rows.map Grid.ofRows
private theorem box5674_6_gram103_run0_eq : (box5674_6_gram102_left.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3a2b39072759053a7a39795b6b39672a5a295a2b3ba9372939063b93293217590a39795b6b396b2939063b93291329321)) = box5674_6_gram103_run0 := by decide +kernel

private def box5674_6_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram103_run0.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3a2b39072759053a7a39795b6b39672a5a295a2b3ba9372939063b93293217590))).map Grid.toRows)
private def box5674_6_gram103_run8 : Option (Grid 12) := box5674_6_gram103_run8Rows.map Grid.ofRows
private theorem box5674_6_gram103_run8_eq : (box5674_6_gram103_run0.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3a2b39072759053a7a39795b6b39672a5a295a2b3ba9372939063b93293217590)) = box5674_6_gram103_run8 := by decide +kernel

private def box5674_6_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram103_run8.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3a2b39072759053a7a39795b6b39672a5))).map Grid.toRows)
private def box5674_6_gram103_run16 : Option (Grid 12) := box5674_6_gram103_run16Rows.map Grid.ofRows
private theorem box5674_6_gram103_run16_eq : (box5674_6_gram103_run8.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3a2b39072759053a7a39795b6b39672a5)) = box5674_6_gram103_run16 := by decide +kernel

private def box5674_6_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram103_run16.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3))).map Grid.toRows)
private def box5674_6_gram103_run24 : Option (Grid 12) := box5674_6_gram103_run24Rows.map Grid.ofRows
private theorem box5674_6_gram103_run24_eq : (box5674_6_gram103_run16.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3)) = box5674_6_gram103_run24 := by decide +kernel

private def box5674_6_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram103_run24.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b3903175905320))).map Grid.toRows)
private def box5674_6_gram103_run32 : Option (Grid 12) := box5674_6_gram103_run32Rows.map Grid.ofRows
private theorem box5674_6_gram103_run32_eq : (box5674_6_gram103_run24.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b3903175905320)) = box5674_6_gram103_run32 := by decide +kernel

private def box5674_6_gram103_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram103_run32.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b395727590532053a7))).map Grid.toRows)
private def box5674_6_gram103_run40 : Option (Grid 12) := box5674_6_gram103_run40Rows.map Grid.ofRows
private theorem box5674_6_gram103_run40_eq : (box5674_6_gram103_run32.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b395727590532053a7)) = box5674_6_gram103_run40 := by decide +kernel

private def box5674_6_gram103_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram103_run40.bind (run row5674Orientation.signs 3 0x973293212130))).map Grid.toRows)
private def box5674_6_gram103_run48 : Option (Grid 12) := box5674_6_gram103_run48Rows.map Grid.ofRows
private theorem box5674_6_gram103_run48_eq : (box5674_6_gram103_run40.bind (run row5674Orientation.signs 3 0x973293212130)) = box5674_6_gram103_run48 := by decide +kernel

private theorem box5674_6_gram103_run : box5674_6_gram102_left.bind (run row5674Orientation.signs 51 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3a2b39072759053a7a39795b6b39672a5a295a2b3ba9372939063b93293217590a39795b6b396b2939063b93291329321) = box5674_6_gram103_run48 :=
  run_from_eq row5674Orientation.signs 8 43 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3a2b39072759053a7a39795b6b39672a5a295a2b3ba9372939063b93293217590a39795b6b396b2939063b93291329321 box5674_6_gram103_run0_eq (run_from_eq row5674Orientation.signs 8 35 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3a2b39072759053a7a39795b6b39672a5a295a2b3ba9372939063b93293217590 box5674_6_gram103_run8_eq (run_from_eq row5674Orientation.signs 8 27 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3a2b39072759053a7a39795b6b39672a5 box5674_6_gram103_run16_eq (run_from_eq row5674Orientation.signs 8 19 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3 box5674_6_gram103_run24_eq (run_from_eq row5674Orientation.signs 8 11 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b3903175905320 box5674_6_gram103_run32_eq (run_from_eq row5674Orientation.signs 8 3 0x973293212130329772a5a29595b395727590532053a7 box5674_6_gram103_run40_eq (box5674_6_gram103_run48_eq))))))

def box5674_6_gram103 : Tree 12 := .close 51 0x973293212130329772a5a29595b395727590532053a7a297509772a5a29595b390317590532053a795b39072759053a772a5a29595b3a2b39072759053a7a39795b6b39672a5a295a2b3ba9372939063b93293217590a39795b6b396b2939063b93291329321
private theorem box5674_6_gram103_checked : box5674_6_gram103.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram102_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram103_run (by decide +kernel)

private theorem box5674_6_gram104_run : box5674_6_gram102_right.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram102_right :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram102_right

private def box5674_6_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram102_right 0 0 3 9 (-97913483961702) false).map Grid.toRows)
private def box5674_6_gram104_left : Option (Grid 12) := box5674_6_gram104_leftRows.map Grid.ofRows
private theorem box5674_6_gram104_left_eq : splitChild? row5674Orientation.signs box5674_6_gram102_right 0 0 3 9 (-97913483961702) false = box5674_6_gram104_left := by decide +kernel

private def box5674_6_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram102_right 0 0 3 9 (-97913483961702) true).map Grid.toRows)
private def box5674_6_gram104_right : Option (Grid 12) := box5674_6_gram104_rightRows.map Grid.ofRows
private theorem box5674_6_gram104_right_eq : splitChild? row5674Orientation.signs box5674_6_gram102_right 0 0 3 9 (-97913483961702) true = box5674_6_gram104_right := by decide +kernel

private def box5674_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram104_left.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3ba93759353b2b261b231b92153a7b194b430b162b06240917590a39795b6b396b29372939063b9324391))).map Grid.toRows)
private def box5674_6_gram105_run0 : Option (Grid 12) := box5674_6_gram105_run0Rows.map Grid.ofRows
private theorem box5674_6_gram105_run0_eq : (box5674_6_gram104_left.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3ba93759353b2b261b231b92153a7b194b430b162b06240917590a39795b6b396b29372939063b9324391)) = box5674_6_gram105_run0 := by decide +kernel

private def box5674_6_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram105_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3ba93759353b2b261b231b92153a7b194b430b162b06240917590))).map Grid.toRows)
private def box5674_6_gram105_run8 : Option (Grid 12) := box5674_6_gram105_run8Rows.map Grid.ofRows
private theorem box5674_6_gram105_run8_eq : (box5674_6_gram105_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3ba93759353b2b261b231b92153a7b194b430b162b06240917590)) = box5674_6_gram105_run8 := by decide +kernel

private def box5674_6_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram105_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3ba93759353b2b261b231))).map Grid.toRows)
private def box5674_6_gram105_run16 : Option (Grid 12) := box5674_6_gram105_run16Rows.map Grid.ofRows
private theorem box5674_6_gram105_run16_eq : (box5674_6_gram105_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3ba93759353b2b261b231)) = box5674_6_gram105_run16 := by decide +kernel

private def box5674_6_gram105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram105_run16.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_6_gram105_run24 : Option (Grid 12) := box5674_6_gram105_run24Rows.map Grid.ofRows
private theorem box5674_6_gram105_run24_eq : (box5674_6_gram105_run16.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_6_gram105_run24 := by decide +kernel

private theorem box5674_6_gram105_run : box5674_6_gram104_left.bind (run row5674Orientation.signs 25 0x72a5a29595b3a2b3ba93759353b2b261b231b92153a7b194b430b162b06240917590a39795b6b396b29372939063b9324391) = box5674_6_gram105_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x72a5a29595b3a2b3ba93759353b2b261b231b92153a7b194b430b162b06240917590a39795b6b396b29372939063b9324391 box5674_6_gram105_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a29595b3a2b3ba93759353b2b261b231b92153a7b194b430b162b06240917590 box5674_6_gram105_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a29595b3a2b3ba93759353b2b261b231 box5674_6_gram105_run16_eq (box5674_6_gram105_run24_eq)))

def box5674_6_gram105 : Tree 12 := .close 25 0x72a5a29595b3a2b3ba93759353b2b261b231b92153a7b194b430b162b06240917590a39795b6b396b29372939063b9324391
private theorem box5674_6_gram105_checked : box5674_6_gram105.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram104_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram105_run (by decide +kernel)

private def box5674_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram104_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3759353b2759053a7a39795b63296ba93b2937293b9329032))).map Grid.toRows)
private def box5674_6_gram106_run0 : Option (Grid 12) := box5674_6_gram106_run0Rows.map Grid.ofRows
private theorem box5674_6_gram106_run0_eq : (box5674_6_gram104_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3759353b2759053a7a39795b63296ba93b2937293b9329032)) = box5674_6_gram106_run0 := by decide +kernel

private def box5674_6_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram106_run0.bind (run row5674Orientation.signs 7 0x72a5a295a2b3759353b2759053a7))).map Grid.toRows)
private def box5674_6_gram106_run8 : Option (Grid 12) := box5674_6_gram106_run8Rows.map Grid.ofRows
private theorem box5674_6_gram106_run8_eq : (box5674_6_gram106_run0.bind (run row5674Orientation.signs 7 0x72a5a295a2b3759353b2759053a7)) = box5674_6_gram106_run8 := by decide +kernel

private theorem box5674_6_gram106_run : box5674_6_gram104_right.bind (run row5674Orientation.signs 15 0x72a5a295a2b3759353b2759053a7a39795b63296ba93b2937293b9329032) = box5674_6_gram106_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x72a5a295a2b3759353b2759053a7a39795b63296ba93b2937293b9329032 box5674_6_gram106_run0_eq (box5674_6_gram106_run8_eq)

def box5674_6_gram106 : Tree 12 := .close 15 0x72a5a295a2b3759353b2759053a7a39795b63296ba93b2937293b9329032
private theorem box5674_6_gram106_checked : box5674_6_gram106.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram104_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram106_run (by decide +kernel)

def box5674_6_gram104 : Tree 12 := .split 0 0x0 3 9 (-97913483961702) box5674_6_gram105 box5674_6_gram106
private theorem box5674_6_gram104_checked : box5674_6_gram104.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram102_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram104_run box5674_6_gram104_left_eq box5674_6_gram104_right_eq box5674_6_gram105_checked box5674_6_gram106_checked

def box5674_6_gram102 : Tree 12 := .split 0 0x0 1 9 (72205235382694) box5674_6_gram103 box5674_6_gram104
private theorem box5674_6_gram102_checked : box5674_6_gram102.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram101_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram102_run box5674_6_gram102_left_eq box5674_6_gram102_right_eq box5674_6_gram103_checked box5674_6_gram104_checked

private theorem box5674_6_gram107_run : box5674_6_gram101_right.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram101_right :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram101_right

private def box5674_6_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram101_right 0 0 1 9 (72205235382694) false).map Grid.toRows)
private def box5674_6_gram107_left : Option (Grid 12) := box5674_6_gram107_leftRows.map Grid.ofRows
private theorem box5674_6_gram107_left_eq : splitChild? row5674Orientation.signs box5674_6_gram101_right 0 0 1 9 (72205235382694) false = box5674_6_gram107_left := by decide +kernel

private def box5674_6_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram101_right 0 0 1 9 (72205235382694) true).map Grid.toRows)
private def box5674_6_gram107_right : Option (Grid 12) := box5674_6_gram107_rightRows.map Grid.ofRows
private theorem box5674_6_gram107_right_eq : splitChild? row5674Orientation.signs box5674_6_gram101_right 0 0 1 9 (72205235382694) true = box5674_6_gram107_right := by decide +kernel

private def box5674_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram107_left.bind (run row5674Orientation.signs 8 0xb43095b6b396b062b932439140919321917390739063719676917693b2939321))).map Grid.toRows)
private def box5674_6_gram108_run0 : Option (Grid 12) := box5674_6_gram108_run0Rows.map Grid.ofRows
private theorem box5674_6_gram108_run0_eq : (box5674_6_gram107_left.bind (run row5674Orientation.signs 8 0xb43095b6b396b062b932439140919321917390739063719676917693b2939321)) = box5674_6_gram108_run0 := by decide +kernel

private def box5674_6_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram108_run0.bind (run row5674Orientation.signs 8 0xb43095b6b396b062b932439140919321))).map Grid.toRows)
private def box5674_6_gram108_run8 : Option (Grid 12) := box5674_6_gram108_run8Rows.map Grid.ofRows
private theorem box5674_6_gram108_run8_eq : (box5674_6_gram108_run0.bind (run row5674Orientation.signs 8 0xb43095b6b396b062b932439140919321)) = box5674_6_gram108_run8 := by decide +kernel

private theorem box5674_6_gram108_run : box5674_6_gram107_left.bind (run row5674Orientation.signs 16 0xb43095b6b396b062b932439140919321917390739063719676917693b2939321) = box5674_6_gram108_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0xb43095b6b396b062b932439140919321917390739063719676917693b2939321 box5674_6_gram108_run0_eq (box5674_6_gram108_run8_eq)

private def box5674_6_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram108_run8 0 0 7 9 (-43352836386112) false).map Grid.toRows)
private def box5674_6_gram108_left : Option (Grid 12) := box5674_6_gram108_leftRows.map Grid.ofRows
private theorem box5674_6_gram108_left_eq : splitChild? row5674Orientation.signs box5674_6_gram108_run8 0 0 7 9 (-43352836386112) false = box5674_6_gram108_left := by decide +kernel

private def box5674_6_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram108_run8 0 0 7 9 (-43352836386112) true).map Grid.toRows)
private def box5674_6_gram108_right : Option (Grid 12) := box5674_6_gram108_rightRows.map Grid.ofRows
private theorem box5674_6_gram108_right_eq : splitChild? row5674Orientation.signs box5674_6_gram108_run8 0 0 7 9 (-43352836386112) true = box5674_6_gram108_right := by decide +kernel

private def box5674_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram108_left.bind (run row5674Orientation.signs 8 0x32103297219772a5a295a2917590a173506265a7a697a397))).map Grid.toRows)
private def box5674_6_gram109_run0 : Option (Grid 12) := box5674_6_gram109_run0Rows.map Grid.ofRows
private theorem box5674_6_gram109_run0_eq : (box5674_6_gram108_left.bind (run row5674Orientation.signs 8 0x32103297219772a5a295a2917590a173506265a7a697a397)) = box5674_6_gram109_run0 := by decide +kernel

private def box5674_6_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram109_run0.bind (run row5674Orientation.signs 4 0x32103297219772a5))).map Grid.toRows)
private def box5674_6_gram109_run8 : Option (Grid 12) := box5674_6_gram109_run8Rows.map Grid.ofRows
private theorem box5674_6_gram109_run8_eq : (box5674_6_gram109_run0.bind (run row5674Orientation.signs 4 0x32103297219772a5)) = box5674_6_gram109_run8 := by decide +kernel

private theorem box5674_6_gram109_run : box5674_6_gram108_left.bind (run row5674Orientation.signs 12 0x32103297219772a5a295a2917590a173506265a7a697a397) = box5674_6_gram109_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x32103297219772a5a295a2917590a173506265a7a697a397 box5674_6_gram109_run0_eq (box5674_6_gram109_run8_eq)

def box5674_6_gram109 : Tree 12 := .close 12 0x32103297219772a5a295a2917590a173506265a7a697a397
private theorem box5674_6_gram109_checked : box5674_6_gram109.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram108_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram109_run (by decide +kernel)

private def box5674_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram108_right.bind (run row5674Orientation.signs 8 0xa1b8a8b7a197b187ba9681747193a173b162b93293619261743174b8a697a3976197b796719691767691))).map Grid.toRows)
private def box5674_6_gram110_run0 : Option (Grid 12) := box5674_6_gram110_run0Rows.map Grid.ofRows
private theorem box5674_6_gram110_run0_eq : (box5674_6_gram108_right.bind (run row5674Orientation.signs 8 0xa1b8a8b7a197b187ba9681747193a173b162b93293619261743174b8a697a3976197b796719691767691)) = box5674_6_gram110_run0 := by decide +kernel

private def box5674_6_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram110_run0.bind (run row5674Orientation.signs 8 0xa1b8a8b7a197b187ba9681747193a173b162b932936192617431))).map Grid.toRows)
private def box5674_6_gram110_run8 : Option (Grid 12) := box5674_6_gram110_run8Rows.map Grid.ofRows
private theorem box5674_6_gram110_run8_eq : (box5674_6_gram110_run0.bind (run row5674Orientation.signs 8 0xa1b8a8b7a197b187ba9681747193a173b162b932936192617431)) = box5674_6_gram110_run8 := by decide +kernel

private def box5674_6_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram110_run8.bind (run row5674Orientation.signs 5 0xa1b8a8b7a197b187ba96))).map Grid.toRows)
private def box5674_6_gram110_run16 : Option (Grid 12) := box5674_6_gram110_run16Rows.map Grid.ofRows
private theorem box5674_6_gram110_run16_eq : (box5674_6_gram110_run8.bind (run row5674Orientation.signs 5 0xa1b8a8b7a197b187ba96)) = box5674_6_gram110_run16 := by decide +kernel

private theorem box5674_6_gram110_run : box5674_6_gram108_right.bind (run row5674Orientation.signs 21 0xa1b8a8b7a197b187ba9681747193a173b162b93293619261743174b8a697a3976197b796719691767691) = box5674_6_gram110_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0xa1b8a8b7a197b187ba9681747193a173b162b93293619261743174b8a697a3976197b796719691767691 box5674_6_gram110_run0_eq (run_from_eq row5674Orientation.signs 8 5 0xa1b8a8b7a197b187ba9681747193a173b162b932936192617431 box5674_6_gram110_run8_eq (box5674_6_gram110_run16_eq))

def box5674_6_gram110 : Tree 12 := .close 21 0xa1b8a8b7a197b187ba9681747193a173b162b93293619261743174b8a697a3976197b796719691767691
private theorem box5674_6_gram110_checked : box5674_6_gram110.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram108_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram110_run (by decide +kernel)

def box5674_6_gram108 : Tree 12 := .split 16 0xb43095b6b396b062b932439140919321917390739063719676917693b2939321 7 9 (-43352836386112) box5674_6_gram109 box5674_6_gram110
private theorem box5674_6_gram108_checked : box5674_6_gram108.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram107_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram108_run box5674_6_gram108_left_eq box5674_6_gram108_right_eq box5674_6_gram109_checked box5674_6_gram110_checked

private def box5674_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram107_right.bind (run row5674Orientation.signs 4 0x4091906390329321))).map Grid.toRows)
private def box5674_6_gram111_run0 : Option (Grid 12) := box5674_6_gram111_run0Rows.map Grid.ofRows
private theorem box5674_6_gram111_run0_eq : (box5674_6_gram107_right.bind (run row5674Orientation.signs 4 0x4091906390329321)) = box5674_6_gram111_run0 := by decide +kernel

private theorem box5674_6_gram111_run : box5674_6_gram107_right.bind (run row5674Orientation.signs 4 0x4091906390329321) = box5674_6_gram111_run0 :=
  box5674_6_gram111_run0_eq

private def box5674_6_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram111_run0 0 0 3 9 (-97913483961702) false).map Grid.toRows)
private def box5674_6_gram111_left : Option (Grid 12) := box5674_6_gram111_leftRows.map Grid.ofRows
private theorem box5674_6_gram111_left_eq : splitChild? row5674Orientation.signs box5674_6_gram111_run0 0 0 3 9 (-97913483961702) false = box5674_6_gram111_left := by decide +kernel

private def box5674_6_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram111_run0 0 0 3 9 (-97913483961702) true).map Grid.toRows)
private def box5674_6_gram111_right : Option (Grid 12) := box5674_6_gram111_rightRows.map Grid.ofRows
private theorem box5674_6_gram111_right_eq : splitChild? row5674Orientation.signs box5674_6_gram111_run0 0 0 3 9 (-97913483961702) true = box5674_6_gram111_right := by decide +kernel

private def box5674_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram111_left.bind (run row5674Orientation.signs 8 0x321021b6b1848174719274b8b49664924291429042104091b79676939063b932))).map Grid.toRows)
private def box5674_6_gram112_run0 : Option (Grid 12) := box5674_6_gram112_run0Rows.map Grid.ofRows
private theorem box5674_6_gram112_run0_eq : (box5674_6_gram111_left.bind (run row5674Orientation.signs 8 0x321021b6b1848174719274b8b49664924291429042104091b79676939063b932)) = box5674_6_gram112_run0 := by decide +kernel

private def box5674_6_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram112_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174719274b8b4966492))).map Grid.toRows)
private def box5674_6_gram112_run8 : Option (Grid 12) := box5674_6_gram112_run8Rows.map Grid.ofRows
private theorem box5674_6_gram112_run8_eq : (box5674_6_gram112_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174719274b8b4966492)) = box5674_6_gram112_run8 := by decide +kernel

private theorem box5674_6_gram112_run : box5674_6_gram111_left.bind (run row5674Orientation.signs 16 0x321021b6b1848174719274b8b49664924291429042104091b79676939063b932) = box5674_6_gram112_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x321021b6b1848174719274b8b49664924291429042104091b79676939063b932 box5674_6_gram112_run0_eq (box5674_6_gram112_run8_eq)

def box5674_6_gram112 : Tree 12 := .close 16 0x321021b6b1848174719274b8b49664924291429042104091b79676939063b932
private theorem box5674_6_gram112_checked : box5674_6_gram112.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram111_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram112_run (by decide +kernel)

private def box5674_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram111_right.bind (run row5674Orientation.signs 8 0xb491b941b496b1946492b162b9329132613242919321429021303296b293926390639032))).map Grid.toRows)
private def box5674_6_gram113_run0 : Option (Grid 12) := box5674_6_gram113_run0Rows.map Grid.ofRows
private theorem box5674_6_gram113_run0_eq : (box5674_6_gram111_right.bind (run row5674Orientation.signs 8 0xb491b941b496b1946492b162b9329132613242919321429021303296b293926390639032)) = box5674_6_gram113_run0 := by decide +kernel

private def box5674_6_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram113_run0.bind (run row5674Orientation.signs 8 0xb491b941b496b1946492b162b932913261324291))).map Grid.toRows)
private def box5674_6_gram113_run8 : Option (Grid 12) := box5674_6_gram113_run8Rows.map Grid.ofRows
private theorem box5674_6_gram113_run8_eq : (box5674_6_gram113_run0.bind (run row5674Orientation.signs 8 0xb491b941b496b1946492b162b932913261324291)) = box5674_6_gram113_run8 := by decide +kernel

private def box5674_6_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram113_run8.bind (run row5674Orientation.signs 2 0xb491b941))).map Grid.toRows)
private def box5674_6_gram113_run16 : Option (Grid 12) := box5674_6_gram113_run16Rows.map Grid.ofRows
private theorem box5674_6_gram113_run16_eq : (box5674_6_gram113_run8.bind (run row5674Orientation.signs 2 0xb491b941)) = box5674_6_gram113_run16 := by decide +kernel

private theorem box5674_6_gram113_run : box5674_6_gram111_right.bind (run row5674Orientation.signs 18 0xb491b941b496b1946492b162b9329132613242919321429021303296b293926390639032) = box5674_6_gram113_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0xb491b941b496b1946492b162b9329132613242919321429021303296b293926390639032 box5674_6_gram113_run0_eq (run_from_eq row5674Orientation.signs 8 2 0xb491b941b496b1946492b162b932913261324291 box5674_6_gram113_run8_eq (box5674_6_gram113_run16_eq))

def box5674_6_gram113 : Tree 12 := .close 18 0xb491b941b496b1946492b162b9329132613242919321429021303296b293926390639032
private theorem box5674_6_gram113_checked : box5674_6_gram113.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram111_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram113_run (by decide +kernel)

def box5674_6_gram111 : Tree 12 := .split 4 0x4091906390329321 3 9 (-97913483961702) box5674_6_gram112 box5674_6_gram113
private theorem box5674_6_gram111_checked : box5674_6_gram111.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram107_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram111_run box5674_6_gram111_left_eq box5674_6_gram111_right_eq box5674_6_gram112_checked box5674_6_gram113_checked

def box5674_6_gram107 : Tree 12 := .split 0 0x0 1 9 (72205235382694) box5674_6_gram108 box5674_6_gram111
private theorem box5674_6_gram107_checked : box5674_6_gram107.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram101_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram107_run box5674_6_gram107_left_eq box5674_6_gram107_right_eq box5674_6_gram108_checked box5674_6_gram111_checked

def box5674_6_gram101 : Tree 12 := .split 16 0x3210b29390636032213053203210213032105062603293212130321021303296 7 9 (-66641564686245) box5674_6_gram102 box5674_6_gram107
private theorem box5674_6_gram101_checked : box5674_6_gram101.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram67_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram101_run box5674_6_gram101_left_eq box5674_6_gram101_right_eq box5674_6_gram102_checked box5674_6_gram107_checked

def box5674_6_gram67 : Tree 12 := .split 0 0x0 3 9 (-127742550074850) box5674_6_gram68 box5674_6_gram101
theorem box5674_6_gram67_checked : box5674_6_gram67.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram66_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram67_run box5674_6_gram67_left_eq box5674_6_gram67_right_eq box5674_6_gram68_checked box5674_6_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
