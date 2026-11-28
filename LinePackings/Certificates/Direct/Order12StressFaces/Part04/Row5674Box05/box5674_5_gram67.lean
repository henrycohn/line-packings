module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.Bounds

/-! # Gram checks for row 5674 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_5_gram67_run : box5674_5_gram66_left.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram66_left :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram66_left

private def box5674_5_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram66_left 0 0 3 9 (-128408576941585) false).map Grid.toRows)
private def box5674_5_gram67_left : Option (Grid 12) := box5674_5_gram67_leftRows.map Grid.ofRows
private theorem box5674_5_gram67_left_eq : splitChild? row5674Orientation.signs box5674_5_gram66_left 0 0 3 9 (-128408576941585) false = box5674_5_gram67_left := by decide +kernel

private def box5674_5_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram66_left 0 0 3 9 (-128408576941585) true).map Grid.toRows)
private def box5674_5_gram67_right : Option (Grid 12) := box5674_5_gram67_rightRows.map Grid.ofRows
private theorem box5674_5_gram67_right_eq : splitChild? row5674Orientation.signs box5674_5_gram66_left 0 0 3 9 (-128408576941585) true = box5674_5_gram67_right := by decide +kernel

private def box5674_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram67_left.bind (run row5674Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5674_5_gram68_run0 : Option (Grid 12) := box5674_5_gram68_run0Rows.map Grid.ofRows
private theorem box5674_5_gram68_run0_eq : (box5674_5_gram67_left.bind (run row5674Orientation.signs 1 0x9073)) = box5674_5_gram68_run0 := by decide +kernel

private theorem box5674_5_gram68_run : box5674_5_gram67_left.bind (run row5674Orientation.signs 1 0x9073) = box5674_5_gram68_run0 :=
  box5674_5_gram68_run0_eq

private def box5674_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram68_run0 0 0 7 9 (-65738790323292) false).map Grid.toRows)
private def box5674_5_gram68_left : Option (Grid 12) := box5674_5_gram68_leftRows.map Grid.ofRows
private theorem box5674_5_gram68_left_eq : splitChild? row5674Orientation.signs box5674_5_gram68_run0 0 0 7 9 (-65738790323292) false = box5674_5_gram68_left := by decide +kernel

private def box5674_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram68_run0 0 0 7 9 (-65738790323292) true).map Grid.toRows)
private def box5674_5_gram68_right : Option (Grid 12) := box5674_5_gram68_rightRows.map Grid.ofRows
private theorem box5674_5_gram68_right_eq : splitChild? row5674Orientation.signs box5674_5_gram68_run0 0 0 7 9 (-65738790323292) true = box5674_5_gram68_right := by decide +kernel

private theorem box5674_5_gram69_run : box5674_5_gram68_left.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram68_left :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram68_left

private def box5674_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram68_left 0 0 1 9 (62497395918159) false).map Grid.toRows)
private def box5674_5_gram69_left : Option (Grid 12) := box5674_5_gram69_leftRows.map Grid.ofRows
private theorem box5674_5_gram69_left_eq : splitChild? row5674Orientation.signs box5674_5_gram68_left 0 0 1 9 (62497395918159) false = box5674_5_gram69_left := by decide +kernel

private def box5674_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram68_left 0 0 1 9 (62497395918159) true).map Grid.toRows)
private def box5674_5_gram69_right : Option (Grid 12) := box5674_5_gram69_rightRows.map Grid.ofRows
private theorem box5674_5_gram69_right_eq : splitChild? row5674Orientation.signs box5674_5_gram68_left 0 0 1 9 (62497395918159) true = box5674_5_gram69_right := by decide +kernel

private theorem box5674_5_gram70_run : box5674_5_gram69_left.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram69_left :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram69_left

private def box5674_5_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram69_left 0 0 3 9 (-167206537760848) false).map Grid.toRows)
private def box5674_5_gram70_left : Option (Grid 12) := box5674_5_gram70_leftRows.map Grid.ofRows
private theorem box5674_5_gram70_left_eq : splitChild? row5674Orientation.signs box5674_5_gram69_left 0 0 3 9 (-167206537760848) false = box5674_5_gram70_left := by decide +kernel

private def box5674_5_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram69_left 0 0 3 9 (-167206537760848) true).map Grid.toRows)
private def box5674_5_gram70_right : Option (Grid 12) := box5674_5_gram70_rightRows.map Grid.ofRows
private theorem box5674_5_gram70_right_eq : splitChild? row5674Orientation.signs box5674_5_gram69_left 0 0 3 9 (-167206537760848) true = box5674_5_gram70_right := by decide +kernel

private def box5674_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram70_left.bind (run row5674Orientation.signs 2 0x90739063))).map Grid.toRows)
private def box5674_5_gram71_run0 : Option (Grid 12) := box5674_5_gram71_run0Rows.map Grid.ofRows
private theorem box5674_5_gram71_run0_eq : (box5674_5_gram70_left.bind (run row5674Orientation.signs 2 0x90739063)) = box5674_5_gram71_run0 := by decide +kernel

private theorem box5674_5_gram71_run : box5674_5_gram70_left.bind (run row5674Orientation.signs 2 0x90739063) = box5674_5_gram71_run0 :=
  box5674_5_gram71_run0_eq

private def box5674_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram71_run0 0 0 7 9 (-89982520902080) false).map Grid.toRows)
private def box5674_5_gram71_left : Option (Grid 12) := box5674_5_gram71_leftRows.map Grid.ofRows
private theorem box5674_5_gram71_left_eq : splitChild? row5674Orientation.signs box5674_5_gram71_run0 0 0 7 9 (-89982520902080) false = box5674_5_gram71_left := by decide +kernel

private def box5674_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram71_run0 0 0 7 9 (-89982520902080) true).map Grid.toRows)
private def box5674_5_gram71_right : Option (Grid 12) := box5674_5_gram71_rightRows.map Grid.ofRows
private theorem box5674_5_gram71_right_eq : splitChild? row5674Orientation.signs box5674_5_gram71_run0 0 0 7 9 (-89982520902080) true = box5674_5_gram71_right := by decide +kernel

private def box5674_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram71_left.bind (run row5674Orientation.signs 8 0xa097a295a173a06395a2a697a397a2977196907676937290))).map Grid.toRows)
private def box5674_5_gram72_run0 : Option (Grid 12) := box5674_5_gram72_run0Rows.map Grid.ofRows
private theorem box5674_5_gram72_run0_eq : (box5674_5_gram71_left.bind (run row5674Orientation.signs 8 0xa097a295a173a06395a2a697a397a2977196907676937290)) = box5674_5_gram72_run0 := by decide +kernel

private def box5674_5_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram72_run0.bind (run row5674Orientation.signs 4 0xa097a295a173a063))).map Grid.toRows)
private def box5674_5_gram72_run8 : Option (Grid 12) := box5674_5_gram72_run8Rows.map Grid.ofRows
private theorem box5674_5_gram72_run8_eq : (box5674_5_gram72_run0.bind (run row5674Orientation.signs 4 0xa097a295a173a063)) = box5674_5_gram72_run8 := by decide +kernel

private theorem box5674_5_gram72_run : box5674_5_gram71_left.bind (run row5674Orientation.signs 12 0xa097a295a173a06395a2a697a397a2977196907676937290) = box5674_5_gram72_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0xa097a295a173a06395a2a697a397a2977196907676937290 box5674_5_gram72_run0_eq (box5674_5_gram72_run8_eq)

private def box5674_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram72_run8 0 0 1 9 (38859984728412) false).map Grid.toRows)
private def box5674_5_gram72_left : Option (Grid 12) := box5674_5_gram72_leftRows.map Grid.ofRows
private theorem box5674_5_gram72_left_eq : splitChild? row5674Orientation.signs box5674_5_gram72_run8 0 0 1 9 (38859984728412) false = box5674_5_gram72_left := by decide +kernel

private def box5674_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram72_run8 0 0 1 9 (38859984728412) true).map Grid.toRows)
private def box5674_5_gram72_right : Option (Grid 12) := box5674_5_gram72_rightRows.map Grid.ofRows
private theorem box5674_5_gram72_right_eq : splitChild? row5674Orientation.signs box5674_5_gram72_run8 0 0 1 9 (38859984728412) true = box5674_5_gram72_right := by decide +kernel

private def box5674_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram72_left.bind (run row5674Orientation.signs 8 0x907595a275a250a27592a0929572a2917590729072a9a1977196a29595a250a2a092a29192612190))).map Grid.toRows)
private def box5674_5_gram73_run0 : Option (Grid 12) := box5674_5_gram73_run0Rows.map Grid.ofRows
private theorem box5674_5_gram73_run0_eq : (box5674_5_gram72_left.bind (run row5674Orientation.signs 8 0x907595a275a250a27592a0929572a2917590729072a9a1977196a29595a250a2a092a29192612190)) = box5674_5_gram73_run0 := by decide +kernel

private def box5674_5_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram73_run0.bind (run row5674Orientation.signs 8 0x907595a275a250a27592a0929572a2917590729072a9a197))).map Grid.toRows)
private def box5674_5_gram73_run8 : Option (Grid 12) := box5674_5_gram73_run8Rows.map Grid.ofRows
private theorem box5674_5_gram73_run8_eq : (box5674_5_gram73_run0.bind (run row5674Orientation.signs 8 0x907595a275a250a27592a0929572a2917590729072a9a197)) = box5674_5_gram73_run8 := by decide +kernel

private def box5674_5_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram73_run8.bind (run row5674Orientation.signs 4 0x907595a275a250a2))).map Grid.toRows)
private def box5674_5_gram73_run16 : Option (Grid 12) := box5674_5_gram73_run16Rows.map Grid.ofRows
private theorem box5674_5_gram73_run16_eq : (box5674_5_gram73_run8.bind (run row5674Orientation.signs 4 0x907595a275a250a2)) = box5674_5_gram73_run16 := by decide +kernel

private theorem box5674_5_gram73_run : box5674_5_gram72_left.bind (run row5674Orientation.signs 20 0x907595a275a250a27592a0929572a2917590729072a9a1977196a29595a250a2a092a29192612190) = box5674_5_gram73_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x907595a275a250a27592a0929572a2917590729072a9a1977196a29595a250a2a092a29192612190 box5674_5_gram73_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x907595a275a250a27592a0929572a2917590729072a9a197 box5674_5_gram73_run8_eq (box5674_5_gram73_run16_eq))

def box5674_5_gram73 : Tree 12 := .close 20 0x907595a275a250a27592a0929572a2917590729072a9a1977196a29595a250a2a092a29192612190
private theorem box5674_5_gram73_checked : box5674_5_gram73.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram72_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram73_run (by decide +kernel)

private def box5674_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram72_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_5_gram74_run0 : Option (Grid 12) := box5674_5_gram74_run0Rows.map Grid.ofRows
private theorem box5674_5_gram74_run0_eq : (box5674_5_gram72_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_5_gram74_run0 := by decide +kernel

private theorem box5674_5_gram74_run : box5674_5_gram72_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_5_gram74_run0 :=
  box5674_5_gram74_run0_eq

def box5674_5_gram74 : Tree 12 := .close 1 0x9031
private theorem box5674_5_gram74_checked : box5674_5_gram74.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram72_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram74_run (by decide +kernel)

def box5674_5_gram72 : Tree 12 := .split 12 0xa097a295a173a06395a2a697a397a2977196907676937290 1 9 (38859984728412) box5674_5_gram73 box5674_5_gram74
private theorem box5674_5_gram72_checked : box5674_5_gram72.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram71_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram72_run box5674_5_gram72_left_eq box5674_5_gram72_right_eq box5674_5_gram73_checked box5674_5_gram74_checked

private def box5674_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram71_right.bind (run row5674Orientation.signs 8 0x72a5759095a25092a29797637290907676939073))).map Grid.toRows)
private def box5674_5_gram75_run0 : Option (Grid 12) := box5674_5_gram75_run0Rows.map Grid.ofRows
private theorem box5674_5_gram75_run0_eq : (box5674_5_gram71_right.bind (run row5674Orientation.signs 8 0x72a5759095a25092a29797637290907676939073)) = box5674_5_gram75_run0 := by decide +kernel

private def box5674_5_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram75_run0.bind (run row5674Orientation.signs 2 0x72a57590))).map Grid.toRows)
private def box5674_5_gram75_run8 : Option (Grid 12) := box5674_5_gram75_run8Rows.map Grid.ofRows
private theorem box5674_5_gram75_run8_eq : (box5674_5_gram75_run0.bind (run row5674Orientation.signs 2 0x72a57590)) = box5674_5_gram75_run8 := by decide +kernel

private theorem box5674_5_gram75_run : box5674_5_gram71_right.bind (run row5674Orientation.signs 10 0x72a5759095a25092a29797637290907676939073) = box5674_5_gram75_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x72a5759095a25092a29797637290907676939073 box5674_5_gram75_run0_eq (box5674_5_gram75_run8_eq)

def box5674_5_gram75 : Tree 12 := .close 10 0x72a5759095a25092a29797637290907676939073
private theorem box5674_5_gram75_checked : box5674_5_gram75.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram71_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram75_run (by decide +kernel)

def box5674_5_gram71 : Tree 12 := .split 2 0x90739063 7 9 (-89982520902080) box5674_5_gram72 box5674_5_gram75
private theorem box5674_5_gram71_checked : box5674_5_gram71.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram70_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram71_run box5674_5_gram71_left_eq box5674_5_gram71_right_eq box5674_5_gram72_checked box5674_5_gram75_checked

private def box5674_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram70_right.bind (run row5674Orientation.signs 3 0x719676939063))).map Grid.toRows)
private def box5674_5_gram76_run0 : Option (Grid 12) := box5674_5_gram76_run0Rows.map Grid.ofRows
private theorem box5674_5_gram76_run0_eq : (box5674_5_gram70_right.bind (run row5674Orientation.signs 3 0x719676939063)) = box5674_5_gram76_run0 := by decide +kernel

private theorem box5674_5_gram76_run : box5674_5_gram70_right.bind (run row5674Orientation.signs 3 0x719676939063) = box5674_5_gram76_run0 :=
  box5674_5_gram76_run0_eq

private def box5674_5_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram76_run0 0 0 7 9 (-89116408366095) false).map Grid.toRows)
private def box5674_5_gram76_left : Option (Grid 12) := box5674_5_gram76_leftRows.map Grid.ofRows
private theorem box5674_5_gram76_left_eq : splitChild? row5674Orientation.signs box5674_5_gram76_run0 0 0 7 9 (-89116408366095) false = box5674_5_gram76_left := by decide +kernel

private def box5674_5_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram76_run0 0 0 7 9 (-89116408366095) true).map Grid.toRows)
private def box5674_5_gram76_right : Option (Grid 12) := box5674_5_gram76_rightRows.map Grid.ofRows
private theorem box5674_5_gram76_right_eq : splitChild? row5674Orientation.signs box5674_5_gram76_run0 0 0 7 9 (-89116408366095) true = box5674_5_gram76_right := by decide +kernel

private def box5674_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram76_left.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a2a29595a2b062a291a173b263a397b396b932))).map Grid.toRows)
private def box5674_5_gram77_run0 : Option (Grid 12) := box5674_5_gram77_run0Rows.map Grid.ofRows
private theorem box5674_5_gram77_run0_eq : (box5674_5_gram76_left.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a2a29595a2b062a291a173b263a397b396b932)) = box5674_5_gram77_run0 := by decide +kernel

private def box5674_5_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram77_run0.bind (run row5674Orientation.signs 7 0xa29595a2a29595a2a29595a2a295))).map Grid.toRows)
private def box5674_5_gram77_run8 : Option (Grid 12) := box5674_5_gram77_run8Rows.map Grid.ofRows
private theorem box5674_5_gram77_run8_eq : (box5674_5_gram77_run0.bind (run row5674Orientation.signs 7 0xa29595a2a29595a2a29595a2a295)) = box5674_5_gram77_run8 := by decide +kernel

private theorem box5674_5_gram77_run : box5674_5_gram76_left.bind (run row5674Orientation.signs 15 0xa29595a2a29595a2a29595a2a29595a2b062a291a173b263a397b396b932) = box5674_5_gram77_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0xa29595a2a29595a2a29595a2a29595a2b062a291a173b263a397b396b932 box5674_5_gram77_run0_eq (box5674_5_gram77_run8_eq)

private def box5674_5_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram77_run8 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5674_5_gram77_left : Option (Grid 12) := box5674_5_gram77_leftRows.map Grid.ofRows
private theorem box5674_5_gram77_left_eq : splitChild? row5674Orientation.signs box5674_5_gram77_run8 0 0 1 9 (40740475077922) false = box5674_5_gram77_left := by decide +kernel

private def box5674_5_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram77_run8 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5674_5_gram77_right : Option (Grid 12) := box5674_5_gram77_rightRows.map Grid.ofRows
private theorem box5674_5_gram77_right_eq : splitChild? row5674Orientation.signs box5674_5_gram77_run8 0 0 1 9 (40740475077922) true = box5674_5_gram77_right := by decide +kernel

private def box5674_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram77_left.bind (run row5674Orientation.signs 8 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196a29595a250626032a291926132612190))).map Grid.toRows)
private def box5674_5_gram78_run0 : Option (Grid 12) := box5674_5_gram78_run0Rows.map Grid.ofRows
private theorem box5674_5_gram78_run0_eq : (box5674_5_gram77_left.bind (run row5674Orientation.signs 8 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196a29595a250626032a291926132612190)) = box5674_5_gram78_run0 := by decide +kernel

private def box5674_5_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram78_run0.bind (run row5674Orientation.signs 8 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196))).map Grid.toRows)
private def box5674_5_gram78_run8 : Option (Grid 12) := box5674_5_gram78_run8Rows.map Grid.ofRows
private theorem box5674_5_gram78_run8_eq : (box5674_5_gram78_run0.bind (run row5674Orientation.signs 8 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196)) = box5674_5_gram78_run8 := by decide +kernel

private def box5674_5_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram78_run8.bind (run row5674Orientation.signs 8 0x973272919261972121303210329772a5a2957293))).map Grid.toRows)
private def box5674_5_gram78_run16 : Option (Grid 12) := box5674_5_gram78_run16Rows.map Grid.ofRows
private theorem box5674_5_gram78_run16_eq : (box5674_5_gram78_run8.bind (run row5674Orientation.signs 8 0x973272919261972121303210329772a5a2957293)) = box5674_5_gram78_run16 := by decide +kernel

private def box5674_5_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram78_run16.bind (run row5674Orientation.signs 2 0x97327291))).map Grid.toRows)
private def box5674_5_gram78_run24 : Option (Grid 12) := box5674_5_gram78_run24Rows.map Grid.ofRows
private theorem box5674_5_gram78_run24_eq : (box5674_5_gram78_run16.bind (run row5674Orientation.signs 2 0x97327291)) = box5674_5_gram78_run24 := by decide +kernel

private theorem box5674_5_gram78_run : box5674_5_gram77_left.bind (run row5674Orientation.signs 26 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196a29595a250626032a291926132612190) = box5674_5_gram78_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196a29595a250626032a291926132612190 box5674_5_gram78_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196 box5674_5_gram78_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x973272919261972121303210329772a5a2957293 box5674_5_gram78_run16_eq (box5674_5_gram78_run24_eq)))

def box5674_5_gram78 : Tree 12 := .close 26 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196a29595a250626032a291926132612190
private theorem box5674_5_gram78_checked : box5674_5_gram78.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram77_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram78_run (by decide +kernel)

private theorem box5674_5_gram79_run : box5674_5_gram77_right.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram77_right :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram77_right

private def box5674_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram77_right 0 0 3 9 (-147807557351217) false).map Grid.toRows)
private def box5674_5_gram79_left : Option (Grid 12) := box5674_5_gram79_leftRows.map Grid.ofRows
private theorem box5674_5_gram79_left_eq : splitChild? row5674Orientation.signs box5674_5_gram77_right 0 0 3 9 (-147807557351217) false = box5674_5_gram79_left := by decide +kernel

private def box5674_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram77_right 0 0 3 9 (-147807557351217) true).map Grid.toRows)
private def box5674_5_gram79_right : Option (Grid 12) := box5674_5_gram79_rightRows.map Grid.ofRows
private theorem box5674_5_gram79_right_eq : splitChild? row5674Orientation.signs box5674_5_gram77_right 0 0 3 9 (-147807557351217) true = box5674_5_gram79_right := by decide +kernel

private def box5674_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram79_left.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a2914291926132614290b4303210b396a176a2956073b263716395a2b932a29140912190a697a397b396a176a6937693907390634391))).map Grid.toRows)
private def box5674_5_gram80_run0 : Option (Grid 12) := box5674_5_gram80_run0Rows.map Grid.ofRows
private theorem box5674_5_gram80_run0_eq : (box5674_5_gram79_left.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a2914291926132614290b4303210b396a176a2956073b263716395a2b932a29140912190a697a397b396a176a6937693907390634391)) = box5674_5_gram80_run0 := by decide +kernel

private def box5674_5_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram80_run0.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a2914291926132614290b4303210b396a176a2956073b263716395a2b932a29140912190a697))).map Grid.toRows)
private def box5674_5_gram80_run8 : Option (Grid 12) := box5674_5_gram80_run8Rows.map Grid.ofRows
private theorem box5674_5_gram80_run8_eq : (box5674_5_gram80_run0.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a2914291926132614290b4303210b396a176a2956073b263716395a2b932a29140912190a697)) = box5674_5_gram80_run8 := by decide +kernel

private def box5674_5_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram80_run8.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a2914291926132614290b4303210b396a176a2956073))).map Grid.toRows)
private def box5674_5_gram80_run16 : Option (Grid 12) := box5674_5_gram80_run16Rows.map Grid.ofRows
private theorem box5674_5_gram80_run16_eq : (box5674_5_gram80_run8.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a2914291926132614290b4303210b396a176a2956073)) = box5674_5_gram80_run16 := by decide +kernel

private def box5674_5_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram80_run16.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a29142919261))).map Grid.toRows)
private def box5674_5_gram80_run24 : Option (Grid 12) := box5674_5_gram80_run24Rows.map Grid.ofRows
private theorem box5674_5_gram80_run24_eq : (box5674_5_gram80_run16.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a29142919261)) = box5674_5_gram80_run24 := by decide +kernel

private def box5674_5_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram80_run24.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396))).map Grid.toRows)
private def box5674_5_gram80_run32 : Option (Grid 12) := box5674_5_gram80_run32Rows.map Grid.ofRows
private theorem box5674_5_gram80_run32_eq : (box5674_5_gram80_run24.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396)) = box5674_5_gram80_run32 := by decide +kernel

private def box5674_5_gram80_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram80_run32.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b1848174))).map Grid.toRows)
private def box5674_5_gram80_run40 : Option (Grid 12) := box5674_5_gram80_run40Rows.map Grid.ofRows
private theorem box5674_5_gram80_run40_eq : (box5674_5_gram80_run32.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b1848174)) = box5674_5_gram80_run40 := by decide +kernel

private theorem box5674_5_gram80_run : box5674_5_gram79_left.bind (run row5674Orientation.signs 48 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a2914291926132614290b4303210b396a176a2956073b263716395a2b932a29140912190a697a397b396a176a6937693907390634391) = box5674_5_gram80_run40 :=
  run_from_eq row5674Orientation.signs 8 40 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a2914291926132614290b4303210b396a176a2956073b263716395a2b932a29140912190a697a397b396a176a6937693907390634391 box5674_5_gram80_run0_eq (run_from_eq row5674Orientation.signs 8 32 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a2914291926132614290b4303210b396a176a2956073b263716395a2b932a29140912190a697 box5674_5_gram80_run8_eq (run_from_eq row5674Orientation.signs 8 24 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a2914291926132614290b4303210b396a176a2956073 box5674_5_gram80_run16_eq (run_from_eq row5674Orientation.signs 8 16 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a29142919261 box5674_5_gram80_run24_eq (run_from_eq row5674Orientation.signs 8 8 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396 box5674_5_gram80_run32_eq (box5674_5_gram80_run40_eq)))))

def box5674_5_gram80 : Tree 12 := .close 48 0x312032a7a29721b672a5a295b1848174b432429175907290219074b8b796b396b24395a25062b932b432a2914291926132614290b4303210b396a176a2956073b263716395a2b932a29140912190a697a397b396a176a6937693907390634391
private theorem box5674_5_gram80_checked : box5674_5_gram80.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram79_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram80_run (by decide +kernel)

private def box5674_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram79_right.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a29595a25062603292617590213032103296a295a293729395a250626032926121303210a29392612130a39732969063))).map Grid.toRows)
private def box5674_5_gram81_run0 : Option (Grid 12) := box5674_5_gram81_run0Rows.map Grid.ofRows
private theorem box5674_5_gram81_run0_eq : (box5674_5_gram79_right.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a29595a25062603292617590213032103296a295a293729395a250626032926121303210a29392612130a39732969063)) = box5674_5_gram81_run0 := by decide +kernel

private def box5674_5_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram81_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a29595a25062603292617590213032103296a295a293729395a2506260329261))).map Grid.toRows)
private def box5674_5_gram81_run8 : Option (Grid 12) := box5674_5_gram81_run8Rows.map Grid.ofRows
private theorem box5674_5_gram81_run8_eq : (box5674_5_gram81_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a29595a25062603292617590213032103296a295a293729395a2506260329261)) = box5674_5_gram81_run8 := by decide +kernel

private def box5674_5_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram81_run8.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a29595a2506260329261759021303210))).map Grid.toRows)
private def box5674_5_gram81_run16 : Option (Grid 12) := box5674_5_gram81_run16Rows.map Grid.ofRows
private theorem box5674_5_gram81_run16_eq : (box5674_5_gram81_run8.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a29595a2506260329261759021303210)) = box5674_5_gram81_run16 := by decide +kernel

private def box5674_5_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram81_run16.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5))).map Grid.toRows)
private def box5674_5_gram81_run24 : Option (Grid 12) := box5674_5_gram81_run24Rows.map Grid.ofRows
private theorem box5674_5_gram81_run24_eq : (box5674_5_gram81_run16.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5)) = box5674_5_gram81_run24 := by decide +kernel

private def box5674_5_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram81_run24.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a25062))).map Grid.toRows)
private def box5674_5_gram81_run32 : Option (Grid 12) := box5674_5_gram81_run32Rows.map Grid.ofRows
private theorem box5674_5_gram81_run32_eq : (box5674_5_gram81_run24.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a25062)) = box5674_5_gram81_run32 := by decide +kernel

private def box5674_5_gram81_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram81_run32.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210))).map Grid.toRows)
private def box5674_5_gram81_run40 : Option (Grid 12) := box5674_5_gram81_run40Rows.map Grid.ofRows
private theorem box5674_5_gram81_run40_eq : (box5674_5_gram81_run32.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210)) = box5674_5_gram81_run40 := by decide +kernel

private def box5674_5_gram81_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram81_run40.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_5_gram81_run48 : Option (Grid 12) := box5674_5_gram81_run48Rows.map Grid.ofRows
private theorem box5674_5_gram81_run48_eq : (box5674_5_gram81_run40.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_5_gram81_run48 := by decide +kernel

private theorem box5674_5_gram81_run : box5674_5_gram79_right.bind (run row5674Orientation.signs 49 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a29595a25062603292617590213032103296a295a293729395a250626032926121303210a29392612130a39732969063) = box5674_5_gram81_run48 :=
  run_from_eq row5674Orientation.signs 8 41 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a29595a25062603292617590213032103296a295a293729395a250626032926121303210a29392612130a39732969063 box5674_5_gram81_run0_eq (run_from_eq row5674Orientation.signs 8 33 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a29595a25062603292617590213032103296a295a293729395a2506260329261 box5674_5_gram81_run8_eq (run_from_eq row5674Orientation.signs 8 25 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a29595a2506260329261759021303210 box5674_5_gram81_run16_eq (run_from_eq row5674Orientation.signs 8 17 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5 box5674_5_gram81_run24_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a25062 box5674_5_gram81_run32_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a295729395a295729261759021303210 box5674_5_gram81_run40_eq (box5674_5_gram81_run48_eq))))))

def box5674_5_gram81 : Tree 12 := .close 49 0x72a5a295729395a295729261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a29595a25062603292617590213032103296a295a293729395a250626032926121303210a29392612130a39732969063
private theorem box5674_5_gram81_checked : box5674_5_gram81.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram79_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram81_run (by decide +kernel)

def box5674_5_gram79 : Tree 12 := .split 0 0x0 3 9 (-147807557351217) box5674_5_gram80 box5674_5_gram81
private theorem box5674_5_gram79_checked : box5674_5_gram79.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram77_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram79_run box5674_5_gram79_left_eq box5674_5_gram79_right_eq box5674_5_gram80_checked box5674_5_gram81_checked

def box5674_5_gram77 : Tree 12 := .split 15 0xa29595a2a29595a2a29595a2a29595a2b062a291a173b263a397b396b932 1 9 (40740475077922) box5674_5_gram78 box5674_5_gram79
private theorem box5674_5_gram77_checked : box5674_5_gram77.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram76_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram77_run box5674_5_gram77_left_eq box5674_5_gram77_right_eq box5674_5_gram78_checked box5674_5_gram79_checked

private def box5674_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram76_right.bind (run row5674Orientation.signs 8 0xb263b396a29595a2a29595a2b932a2913210a097a173a06350622190a697a3976097719676939073))).map Grid.toRows)
private def box5674_5_gram82_run0 : Option (Grid 12) := box5674_5_gram82_run0Rows.map Grid.ofRows
private theorem box5674_5_gram82_run0_eq : (box5674_5_gram76_right.bind (run row5674Orientation.signs 8 0xb263b396a29595a2a29595a2b932a2913210a097a173a06350622190a697a3976097719676939073)) = box5674_5_gram82_run0 := by decide +kernel

private def box5674_5_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram82_run0.bind (run row5674Orientation.signs 8 0xb263b396a29595a2a29595a2b932a2913210a097a173a063))).map Grid.toRows)
private def box5674_5_gram82_run8 : Option (Grid 12) := box5674_5_gram82_run8Rows.map Grid.ofRows
private theorem box5674_5_gram82_run8_eq : (box5674_5_gram82_run0.bind (run row5674Orientation.signs 8 0xb263b396a29595a2a29595a2b932a2913210a097a173a063)) = box5674_5_gram82_run8 := by decide +kernel

private def box5674_5_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram82_run8.bind (run row5674Orientation.signs 4 0xb263b396a29595a2))).map Grid.toRows)
private def box5674_5_gram82_run16 : Option (Grid 12) := box5674_5_gram82_run16Rows.map Grid.ofRows
private theorem box5674_5_gram82_run16_eq : (box5674_5_gram82_run8.bind (run row5674Orientation.signs 4 0xb263b396a29595a2)) = box5674_5_gram82_run16 := by decide +kernel

private theorem box5674_5_gram82_run : box5674_5_gram76_right.bind (run row5674Orientation.signs 20 0xb263b396a29595a2a29595a2b932a2913210a097a173a06350622190a697a3976097719676939073) = box5674_5_gram82_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0xb263b396a29595a2a29595a2b932a2913210a097a173a06350622190a697a3976097719676939073 box5674_5_gram82_run0_eq (run_from_eq row5674Orientation.signs 8 4 0xb263b396a29595a2a29595a2b932a2913210a097a173a063 box5674_5_gram82_run8_eq (box5674_5_gram82_run16_eq))

private def box5674_5_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram82_run16 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5674_5_gram82_left : Option (Grid 12) := box5674_5_gram82_leftRows.map Grid.ofRows
private theorem box5674_5_gram82_left_eq : splitChild? row5674Orientation.signs box5674_5_gram82_run16 0 0 1 9 (40740475077922) false = box5674_5_gram82_left := by decide +kernel

private def box5674_5_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram82_run16 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5674_5_gram82_right : Option (Grid 12) := box5674_5_gram82_rightRows.map Grid.ofRows
private theorem box5674_5_gram82_right_eq : splitChild? row5674Orientation.signs box5674_5_gram82_run16 0 0 1 9 (40740475077922) true = box5674_5_gram82_right := by decide +kernel

private def box5674_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram82_left.bind (run row5674Orientation.signs 8 0x907595a275a250a27592a092a05295a1a29172919261759051902190512061975097a176a29595a250a2a192a092a6917691a29192612190))).map Grid.toRows)
private def box5674_5_gram83_run0 : Option (Grid 12) := box5674_5_gram83_run0Rows.map Grid.ofRows
private theorem box5674_5_gram83_run0_eq : (box5674_5_gram82_left.bind (run row5674Orientation.signs 8 0x907595a275a250a27592a092a05295a1a29172919261759051902190512061975097a176a29595a250a2a192a092a6917691a29192612190)) = box5674_5_gram83_run0 := by decide +kernel

private def box5674_5_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram83_run0.bind (run row5674Orientation.signs 8 0x907595a275a250a27592a092a05295a1a29172919261759051902190512061975097a176a29595a2))).map Grid.toRows)
private def box5674_5_gram83_run8 : Option (Grid 12) := box5674_5_gram83_run8Rows.map Grid.ofRows
private theorem box5674_5_gram83_run8_eq : (box5674_5_gram83_run0.bind (run row5674Orientation.signs 8 0x907595a275a250a27592a092a05295a1a29172919261759051902190512061975097a176a29595a2)) = box5674_5_gram83_run8 := by decide +kernel

private def box5674_5_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram83_run8.bind (run row5674Orientation.signs 8 0x907595a275a250a27592a092a05295a1a291729192617590))).map Grid.toRows)
private def box5674_5_gram83_run16 : Option (Grid 12) := box5674_5_gram83_run16Rows.map Grid.ofRows
private theorem box5674_5_gram83_run16_eq : (box5674_5_gram83_run8.bind (run row5674Orientation.signs 8 0x907595a275a250a27592a092a05295a1a291729192617590)) = box5674_5_gram83_run16 := by decide +kernel

private def box5674_5_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram83_run16.bind (run row5674Orientation.signs 4 0x907595a275a250a2))).map Grid.toRows)
private def box5674_5_gram83_run24 : Option (Grid 12) := box5674_5_gram83_run24Rows.map Grid.ofRows
private theorem box5674_5_gram83_run24_eq : (box5674_5_gram83_run16.bind (run row5674Orientation.signs 4 0x907595a275a250a2)) = box5674_5_gram83_run24 := by decide +kernel

private theorem box5674_5_gram83_run : box5674_5_gram82_left.bind (run row5674Orientation.signs 28 0x907595a275a250a27592a092a05295a1a29172919261759051902190512061975097a176a29595a250a2a192a092a6917691a29192612190) = box5674_5_gram83_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0x907595a275a250a27592a092a05295a1a29172919261759051902190512061975097a176a29595a250a2a192a092a6917691a29192612190 box5674_5_gram83_run0_eq (run_from_eq row5674Orientation.signs 8 12 0x907595a275a250a27592a092a05295a1a29172919261759051902190512061975097a176a29595a2 box5674_5_gram83_run8_eq (run_from_eq row5674Orientation.signs 8 4 0x907595a275a250a27592a092a05295a1a291729192617590 box5674_5_gram83_run16_eq (box5674_5_gram83_run24_eq)))

def box5674_5_gram83 : Tree 12 := .close 28 0x907595a275a250a27592a092a05295a1a29172919261759051902190512061975097a176a29595a250a2a192a092a6917691a29192612190
private theorem box5674_5_gram83_checked : box5674_5_gram83.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram82_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram83_run (by decide +kernel)

private def box5674_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram82_right.bind (run row5674Orientation.signs 8 0xb062b073b263b796b396b93243914091))).map Grid.toRows)
private def box5674_5_gram84_run0 : Option (Grid 12) := box5674_5_gram84_run0Rows.map Grid.ofRows
private theorem box5674_5_gram84_run0_eq : (box5674_5_gram82_right.bind (run row5674Orientation.signs 8 0xb062b073b263b796b396b93243914091)) = box5674_5_gram84_run0 := by decide +kernel

private theorem box5674_5_gram84_run : box5674_5_gram82_right.bind (run row5674Orientation.signs 8 0xb062b073b263b796b396b93243914091) = box5674_5_gram84_run0 :=
  box5674_5_gram84_run0_eq

private def box5674_5_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram84_run0 0 0 3 9 (-147807557351217) false).map Grid.toRows)
private def box5674_5_gram84_left : Option (Grid 12) := box5674_5_gram84_leftRows.map Grid.ofRows
private theorem box5674_5_gram84_left_eq : splitChild? row5674Orientation.signs box5674_5_gram84_run0 0 0 3 9 (-147807557351217) false = box5674_5_gram84_left := by decide +kernel

private def box5674_5_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram84_run0 0 0 3 9 (-147807557351217) true).map Grid.toRows)
private def box5674_5_gram84_right : Option (Grid 12) := box5674_5_gram84_rightRows.map Grid.ofRows
private theorem box5674_5_gram84_right_eq : splitChild? row5674Orientation.signs box5674_5_gram84_run0 0 0 3 9 (-147807557351217) true = box5674_5_gram84_right := by decide +kernel

private def box5674_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram84_left.bind (run row5674Orientation.signs 8 0x21b6b1848174b24342902190b43074b842914091b430b796b3967693907390634391))).map Grid.toRows)
private def box5674_5_gram85_run0 : Option (Grid 12) := box5674_5_gram85_run0Rows.map Grid.ofRows
private theorem box5674_5_gram85_run0_eq : (box5674_5_gram84_left.bind (run row5674Orientation.signs 8 0x21b6b1848174b24342902190b43074b842914091b430b796b3967693907390634391)) = box5674_5_gram85_run0 := by decide +kernel

private def box5674_5_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram85_run0.bind (run row5674Orientation.signs 8 0x21b6b1848174b24342902190b43074b84291))).map Grid.toRows)
private def box5674_5_gram85_run8 : Option (Grid 12) := box5674_5_gram85_run8Rows.map Grid.ofRows
private theorem box5674_5_gram85_run8_eq : (box5674_5_gram85_run0.bind (run row5674Orientation.signs 8 0x21b6b1848174b24342902190b43074b84291)) = box5674_5_gram85_run8 := by decide +kernel

private def box5674_5_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram85_run8.bind (run row5674Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box5674_5_gram85_run16 : Option (Grid 12) := box5674_5_gram85_run16Rows.map Grid.ofRows
private theorem box5674_5_gram85_run16_eq : (box5674_5_gram85_run8.bind (run row5674Orientation.signs 1 0x21b6)) = box5674_5_gram85_run16 := by decide +kernel

private theorem box5674_5_gram85_run : box5674_5_gram84_left.bind (run row5674Orientation.signs 17 0x21b6b1848174b24342902190b43074b842914091b430b796b3967693907390634391) = box5674_5_gram85_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x21b6b1848174b24342902190b43074b842914091b430b796b3967693907390634391 box5674_5_gram85_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x21b6b1848174b24342902190b43074b84291 box5674_5_gram85_run8_eq (box5674_5_gram85_run16_eq))

def box5674_5_gram85 : Tree 12 := .close 17 0x21b6b1848174b24342902190b43074b842914091b430b796b3967693907390634391
private theorem box5674_5_gram85_checked : box5674_5_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram84_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram85_run (by decide +kernel)

private def box5674_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram84_right.bind (run row5674Orientation.signs 8 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a29192617590749072902190b430321074b8b396a173b07395a2b062b932a291409192612190b430a397b796b39632967693b2939063b932))).map Grid.toRows)
private def box5674_5_gram86_run0 : Option (Grid 12) := box5674_5_gram86_run0Rows.map Grid.ofRows
private theorem box5674_5_gram86_run0_eq : (box5674_5_gram84_right.bind (run row5674Orientation.signs 8 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a29192617590749072902190b430321074b8b396a173b07395a2b062b932a291409192612190b430a397b796b39632967693b2939063b932)) = box5674_5_gram86_run0 := by decide +kernel

private def box5674_5_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram86_run0.bind (run row5674Orientation.signs 8 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a29192617590749072902190b430321074b8b396a173b07395a2b062b932a291409192612190b430))).map Grid.toRows)
private def box5674_5_gram86_run8 : Option (Grid 12) := box5674_5_gram86_run8Rows.map Grid.ofRows
private theorem box5674_5_gram86_run8_eq : (box5674_5_gram86_run0.bind (run row5674Orientation.signs 8 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a29192617590749072902190b430321074b8b396a173b07395a2b062b932a291409192612190b430)) = box5674_5_gram86_run8 := by decide +kernel

private def box5674_5_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram86_run8.bind (run row5674Orientation.signs 8 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a29192617590749072902190b430321074b8b396a173b073))).map Grid.toRows)
private def box5674_5_gram86_run16 : Option (Grid 12) := box5674_5_gram86_run16Rows.map Grid.ofRows
private theorem box5674_5_gram86_run16_eq : (box5674_5_gram86_run8.bind (run row5674Orientation.signs 8 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a29192617590749072902190b430321074b8b396a173b073)) = box5674_5_gram86_run16 := by decide +kernel

private def box5674_5_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram86_run16.bind (run row5674Orientation.signs 8 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a291926175907490))).map Grid.toRows)
private def box5674_5_gram86_run24 : Option (Grid 12) := box5674_5_gram86_run24Rows.map Grid.ofRows
private theorem box5674_5_gram86_run24_eq : (box5674_5_gram86_run16.bind (run row5674Orientation.signs 8 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a291926175907490)) = box5674_5_gram86_run24 := by decide +kernel

private def box5674_5_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram86_run24.bind (run row5674Orientation.signs 8 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184))).map Grid.toRows)
private def box5674_5_gram86_run32 : Option (Grid 12) := box5674_5_gram86_run32Rows.map Grid.ofRows
private theorem box5674_5_gram86_run32_eq : (box5674_5_gram86_run24.bind (run row5674Orientation.signs 8 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184)) = box5674_5_gram86_run32 := by decide +kernel

private def box5674_5_gram86_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram86_run32.bind (run row5674Orientation.signs 8 0x90b29072973292b132b1b961b261b231b031))).map Grid.toRows)
private def box5674_5_gram86_run40 : Option (Grid 12) := box5674_5_gram86_run40Rows.map Grid.ofRows
private theorem box5674_5_gram86_run40_eq : (box5674_5_gram86_run32.bind (run row5674Orientation.signs 8 0x90b29072973292b132b1b961b261b231b031)) = box5674_5_gram86_run40 := by decide +kernel

private def box5674_5_gram86_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram86_run40.bind (run row5674Orientation.signs 1 0x90b2))).map Grid.toRows)
private def box5674_5_gram86_run48 : Option (Grid 12) := box5674_5_gram86_run48Rows.map Grid.ofRows
private theorem box5674_5_gram86_run48_eq : (box5674_5_gram86_run40.bind (run row5674Orientation.signs 1 0x90b2)) = box5674_5_gram86_run48 := by decide +kernel

private theorem box5674_5_gram86_run : box5674_5_gram84_right.bind (run row5674Orientation.signs 49 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a29192617590749072902190b430321074b8b396a173b07395a2b062b932a291409192612190b430a397b796b39632967693b2939063b932) = box5674_5_gram86_run48 :=
  run_from_eq row5674Orientation.signs 8 41 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a29192617590749072902190b430321074b8b396a173b07395a2b062b932a291409192612190b430a397b796b39632967693b2939063b932 box5674_5_gram86_run0_eq (run_from_eq row5674Orientation.signs 8 33 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a29192617590749072902190b430321074b8b396a173b07395a2b062b932a291409192612190b430 box5674_5_gram86_run8_eq (run_from_eq row5674Orientation.signs 8 25 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a29192617590749072902190b430321074b8b396a173b073 box5674_5_gram86_run16_eq (run_from_eq row5674Orientation.signs 8 17 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a291926175907490 box5674_5_gram86_run24_eq (run_from_eq row5674Orientation.signs 8 9 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184 box5674_5_gram86_run32_eq (run_from_eq row5674Orientation.signs 8 1 0x90b29072973292b132b1b961b261b231b031 box5674_5_gram86_run40_eq (box5674_5_gram86_run48_eq))))))

def box5674_5_gram86 : Tree 12 := .close 49 0x90b29072973292b132b1b961b261b231b031b921213032103297b39672a5a295b184817495a2b162b932a29192617590749072902190b430321074b8b396a173b07395a2b062b932a291409192612190b430a397b796b39632967693b2939063b932
private theorem box5674_5_gram86_checked : box5674_5_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram84_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram86_run (by decide +kernel)

def box5674_5_gram84 : Tree 12 := .split 8 0xb062b073b263b796b396b93243914091 3 9 (-147807557351217) box5674_5_gram85 box5674_5_gram86
private theorem box5674_5_gram84_checked : box5674_5_gram84.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram82_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram84_run box5674_5_gram84_left_eq box5674_5_gram84_right_eq box5674_5_gram85_checked box5674_5_gram86_checked

def box5674_5_gram82 : Tree 12 := .split 20 0xb263b396a29595a2a29595a2b932a2913210a097a173a06350622190a697a3976097719676939073 1 9 (40740475077922) box5674_5_gram83 box5674_5_gram84
private theorem box5674_5_gram82_checked : box5674_5_gram82.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram76_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram82_run box5674_5_gram82_left_eq box5674_5_gram82_right_eq box5674_5_gram83_checked box5674_5_gram84_checked

def box5674_5_gram76 : Tree 12 := .split 3 0x719676939063 7 9 (-89116408366095) box5674_5_gram77 box5674_5_gram82
private theorem box5674_5_gram76_checked : box5674_5_gram76.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram70_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram76_run box5674_5_gram76_left_eq box5674_5_gram76_right_eq box5674_5_gram77_checked box5674_5_gram82_checked

def box5674_5_gram70 : Tree 12 := .split 0 0x0 3 9 (-167206537760848) box5674_5_gram71 box5674_5_gram76
private theorem box5674_5_gram70_checked : box5674_5_gram70.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram69_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram70_run box5674_5_gram70_left_eq box5674_5_gram70_right_eq box5674_5_gram71_checked box5674_5_gram76_checked

private theorem box5674_5_gram87_run : box5674_5_gram69_right.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram69_right :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram69_right

private def box5674_5_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram69_right 0 0 3 9 (-158101611023793) false).map Grid.toRows)
private def box5674_5_gram87_left : Option (Grid 12) := box5674_5_gram87_leftRows.map Grid.ofRows
private theorem box5674_5_gram87_left_eq : splitChild? row5674Orientation.signs box5674_5_gram69_right 0 0 3 9 (-158101611023793) false = box5674_5_gram87_left := by decide +kernel

private def box5674_5_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram69_right 0 0 3 9 (-158101611023793) true).map Grid.toRows)
private def box5674_5_gram87_right : Option (Grid 12) := box5674_5_gram87_rightRows.map Grid.ofRows
private theorem box5674_5_gram87_right_eq : splitChild? row5674Orientation.signs box5674_5_gram69_right 0 0 3 9 (-158101611023793) true = box5674_5_gram87_right := by decide +kernel

private def box5674_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram87_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_5_gram88_run0 : Option (Grid 12) := box5674_5_gram88_run0Rows.map Grid.ofRows
private theorem box5674_5_gram88_run0_eq : (box5674_5_gram87_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_5_gram88_run0 := by decide +kernel

private theorem box5674_5_gram88_run : box5674_5_gram87_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_5_gram88_run0 :=
  box5674_5_gram88_run0_eq

def box5674_5_gram88 : Tree 12 := .close 1 0x9031
private theorem box5674_5_gram88_checked : box5674_5_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram87_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram88_run (by decide +kernel)

private def box5674_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram87_right.bind (run row5674Orientation.signs 6 0xb932b263b396b932b2939063))).map Grid.toRows)
private def box5674_5_gram89_run0 : Option (Grid 12) := box5674_5_gram89_run0Rows.map Grid.ofRows
private theorem box5674_5_gram89_run0_eq : (box5674_5_gram87_right.bind (run row5674Orientation.signs 6 0xb932b263b396b932b2939063)) = box5674_5_gram89_run0 := by decide +kernel

private theorem box5674_5_gram89_run : box5674_5_gram87_right.bind (run row5674Orientation.signs 6 0xb932b263b396b932b2939063) = box5674_5_gram89_run0 :=
  box5674_5_gram89_run0_eq

private def box5674_5_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram89_run0 0 0 7 9 (-89116408366095) false).map Grid.toRows)
private def box5674_5_gram89_left : Option (Grid 12) := box5674_5_gram89_leftRows.map Grid.ofRows
private theorem box5674_5_gram89_left_eq : splitChild? row5674Orientation.signs box5674_5_gram89_run0 0 0 7 9 (-89116408366095) false = box5674_5_gram89_left := by decide +kernel

private def box5674_5_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram89_run0 0 0 7 9 (-89116408366095) true).map Grid.toRows)
private def box5674_5_gram89_right : Option (Grid 12) := box5674_5_gram89_rightRows.map Grid.ofRows
private theorem box5674_5_gram89_right_eq : splitChild? row5674Orientation.signs box5674_5_gram89_run0 0 0 7 9 (-89116408366095) true = box5674_5_gram89_right := by decide +kernel

private def box5674_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram89_left.bind (run row5674Orientation.signs 2 0x71637693))).map Grid.toRows)
private def box5674_5_gram90_run0 : Option (Grid 12) := box5674_5_gram90_run0Rows.map Grid.ofRows
private theorem box5674_5_gram90_run0_eq : (box5674_5_gram89_left.bind (run row5674Orientation.signs 2 0x71637693)) = box5674_5_gram90_run0 := by decide +kernel

private theorem box5674_5_gram90_run : box5674_5_gram89_left.bind (run row5674Orientation.signs 2 0x71637693) = box5674_5_gram90_run0 :=
  box5674_5_gram90_run0_eq

private def box5674_5_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram90_run0 0 0 3 9 (-143255093982689) false).map Grid.toRows)
private def box5674_5_gram90_left : Option (Grid 12) := box5674_5_gram90_leftRows.map Grid.ofRows
private theorem box5674_5_gram90_left_eq : splitChild? row5674Orientation.signs box5674_5_gram90_run0 0 0 3 9 (-143255093982689) false = box5674_5_gram90_left := by decide +kernel

private def box5674_5_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram90_run0 0 0 3 9 (-143255093982689) true).map Grid.toRows)
private def box5674_5_gram90_right : Option (Grid 12) := box5674_5_gram90_rightRows.map Grid.ofRows
private theorem box5674_5_gram90_right_eq : splitChild? row5674Orientation.signs box5674_5_gram90_run0 0 0 3 9 (-143255093982689) true = box5674_5_gram90_right := by decide +kernel

private def box5674_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram90_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_5_gram91_run0 : Option (Grid 12) := box5674_5_gram91_run0Rows.map Grid.ofRows
private theorem box5674_5_gram91_run0_eq : (box5674_5_gram90_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_5_gram91_run0 := by decide +kernel

private theorem box5674_5_gram91_run : box5674_5_gram90_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_5_gram91_run0 :=
  box5674_5_gram91_run0_eq

def box5674_5_gram91 : Tree 12 := .close 1 0x9031
private theorem box5674_5_gram91_checked : box5674_5_gram91.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram90_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram91_run (by decide +kernel)

private def box5674_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram90_right.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2b1625062b9326032b43021303210b396a293b0737163b0624391409190312130a397b79632967693b29391739063b932))).map Grid.toRows)
private def box5674_5_gram92_run0 : Option (Grid 12) := box5674_5_gram92_run0Rows.map Grid.ofRows
private theorem box5674_5_gram92_run0_eq : (box5674_5_gram90_right.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2b1625062b9326032b43021303210b396a293b0737163b0624391409190312130a397b79632967693b29391739063b932)) = box5674_5_gram92_run0 := by decide +kernel

private def box5674_5_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram92_run0.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2b1625062b9326032b43021303210b396a293b0737163b0624391409190312130))).map Grid.toRows)
private def box5674_5_gram92_run8 : Option (Grid 12) := box5674_5_gram92_run8Rows.map Grid.ofRows
private theorem box5674_5_gram92_run8_eq : (box5674_5_gram92_run0.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2b1625062b9326032b43021303210b396a293b0737163b0624391409190312130)) = box5674_5_gram92_run8 := by decide +kernel

private def box5674_5_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram92_run8.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2b1625062b9326032b43021303210b396))).map Grid.toRows)
private def box5674_5_gram92_run16 : Option (Grid 12) := box5674_5_gram92_run16Rows.map Grid.ofRows
private theorem box5674_5_gram92_run16_eq : (box5674_5_gram92_run8.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2b1625062b9326032b43021303210b396)) = box5674_5_gram92_run16 := by decide +kernel

private def box5674_5_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram92_run16.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2))).map Grid.toRows)
private def box5674_5_gram92_run24 : Option (Grid 12) := box5674_5_gram92_run24Rows.map Grid.ofRows
private theorem box5674_5_gram92_run24_eq : (box5674_5_gram92_run16.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2)) = box5674_5_gram92_run24 := by decide +kernel

private def box5674_5_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram92_run24.bind (run row5674Orientation.signs 6 0x32b1b231213032103297b396))).map Grid.toRows)
private def box5674_5_gram92_run32 : Option (Grid 12) := box5674_5_gram92_run32Rows.map Grid.ofRows
private theorem box5674_5_gram92_run32_eq : (box5674_5_gram92_run24.bind (run row5674Orientation.signs 6 0x32b1b231213032103297b396)) = box5674_5_gram92_run32 := by decide +kernel

private theorem box5674_5_gram92_run : box5674_5_gram90_right.bind (run row5674Orientation.signs 38 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2b1625062b9326032b43021303210b396a293b0737163b0624391409190312130a397b79632967693b29391739063b932) = box5674_5_gram92_run32 :=
  run_from_eq row5674Orientation.signs 8 30 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2b1625062b9326032b43021303210b396a293b0737163b0624391409190312130a397b79632967693b29391739063b932 box5674_5_gram92_run0_eq (run_from_eq row5674Orientation.signs 8 22 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2b1625062b9326032b43021303210b396a293b0737163b0624391409190312130 box5674_5_gram92_run8_eq (run_from_eq row5674Orientation.signs 8 14 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2b1625062b9326032b43021303210b396 box5674_5_gram92_run16_eq (run_from_eq row5674Orientation.signs 8 6 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2 box5674_5_gram92_run24_eq (box5674_5_gram92_run32_eq))))

def box5674_5_gram92 : Tree 12 := .close 38 0x32b1b231213032103297b39672a5a295b1848174759074b8729395a2b1625062b9326032b43021303210b396a293b0737163b0624391409190312130a397b79632967693b29391739063b932
private theorem box5674_5_gram92_checked : box5674_5_gram92.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram90_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram92_run (by decide +kernel)

def box5674_5_gram90 : Tree 12 := .split 2 0x71637693 3 9 (-143255093982689) box5674_5_gram91 box5674_5_gram92
private theorem box5674_5_gram90_checked : box5674_5_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram89_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram90_run box5674_5_gram90_left_eq box5674_5_gram90_right_eq box5674_5_gram91_checked box5674_5_gram92_checked

private def box5674_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram89_right.bind (run row5674Orientation.signs 8 0x632121306120321021b6b1848174b2917490b43043104097b1848174907474b87490b430b0737163b06243914091b796769391739073))).map Grid.toRows)
private def box5674_5_gram93_run0 : Option (Grid 12) := box5674_5_gram93_run0Rows.map Grid.ofRows
private theorem box5674_5_gram93_run0_eq : (box5674_5_gram89_right.bind (run row5674Orientation.signs 8 0x632121306120321021b6b1848174b2917490b43043104097b1848174907474b87490b430b0737163b06243914091b796769391739073)) = box5674_5_gram93_run0 := by decide +kernel

private def box5674_5_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram93_run0.bind (run row5674Orientation.signs 8 0x632121306120321021b6b1848174b2917490b43043104097b1848174907474b87490b430b073))).map Grid.toRows)
private def box5674_5_gram93_run8 : Option (Grid 12) := box5674_5_gram93_run8Rows.map Grid.ofRows
private theorem box5674_5_gram93_run8_eq : (box5674_5_gram93_run0.bind (run row5674Orientation.signs 8 0x632121306120321021b6b1848174b2917490b43043104097b1848174907474b87490b430b073)) = box5674_5_gram93_run8 := by decide +kernel

private def box5674_5_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram93_run8.bind (run row5674Orientation.signs 8 0x632121306120321021b6b1848174b2917490b4304310))).map Grid.toRows)
private def box5674_5_gram93_run16 : Option (Grid 12) := box5674_5_gram93_run16Rows.map Grid.ofRows
private theorem box5674_5_gram93_run16_eq : (box5674_5_gram93_run8.bind (run row5674Orientation.signs 8 0x632121306120321021b6b1848174b2917490b4304310)) = box5674_5_gram93_run16 := by decide +kernel

private def box5674_5_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram93_run16.bind (run row5674Orientation.signs 3 0x632121306120))).map Grid.toRows)
private def box5674_5_gram93_run24 : Option (Grid 12) := box5674_5_gram93_run24Rows.map Grid.ofRows
private theorem box5674_5_gram93_run24_eq : (box5674_5_gram93_run16.bind (run row5674Orientation.signs 3 0x632121306120)) = box5674_5_gram93_run24 := by decide +kernel

private theorem box5674_5_gram93_run : box5674_5_gram89_right.bind (run row5674Orientation.signs 27 0x632121306120321021b6b1848174b2917490b43043104097b1848174907474b87490b430b0737163b06243914091b796769391739073) = box5674_5_gram93_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0x632121306120321021b6b1848174b2917490b43043104097b1848174907474b87490b430b0737163b06243914091b796769391739073 box5674_5_gram93_run0_eq (run_from_eq row5674Orientation.signs 8 11 0x632121306120321021b6b1848174b2917490b43043104097b1848174907474b87490b430b073 box5674_5_gram93_run8_eq (run_from_eq row5674Orientation.signs 8 3 0x632121306120321021b6b1848174b2917490b4304310 box5674_5_gram93_run16_eq (box5674_5_gram93_run24_eq)))

def box5674_5_gram93 : Tree 12 := .close 27 0x632121306120321021b6b1848174b2917490b43043104097b1848174907474b87490b430b0737163b06243914091b796769391739073
private theorem box5674_5_gram93_checked : box5674_5_gram93.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram89_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram93_run (by decide +kernel)

def box5674_5_gram89 : Tree 12 := .split 6 0xb932b263b396b932b2939063 7 9 (-89116408366095) box5674_5_gram90 box5674_5_gram93
private theorem box5674_5_gram89_checked : box5674_5_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram87_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram89_run box5674_5_gram89_left_eq box5674_5_gram89_right_eq box5674_5_gram90_checked box5674_5_gram93_checked

def box5674_5_gram87 : Tree 12 := .split 0 0x0 3 9 (-158101611023793) box5674_5_gram88 box5674_5_gram89
private theorem box5674_5_gram87_checked : box5674_5_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram69_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram87_run box5674_5_gram87_left_eq box5674_5_gram87_right_eq box5674_5_gram88_checked box5674_5_gram89_checked

def box5674_5_gram69 : Tree 12 := .split 0 0x0 1 9 (62497395918159) box5674_5_gram70 box5674_5_gram87
private theorem box5674_5_gram69_checked : box5674_5_gram69.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram68_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram69_run box5674_5_gram69_left_eq box5674_5_gram69_right_eq box5674_5_gram70_checked box5674_5_gram87_checked

private def box5674_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram68_right.bind (run row5674Orientation.signs 8 0x50626097907676939376769393767693906393767693a173a3979376769390737192))).map Grid.toRows)
private def box5674_5_gram94_run0 : Option (Grid 12) := box5674_5_gram94_run0Rows.map Grid.ofRows
private theorem box5674_5_gram94_run0_eq : (box5674_5_gram68_right.bind (run row5674Orientation.signs 8 0x50626097907676939376769393767693906393767693a173a3979376769390737192)) = box5674_5_gram94_run0 := by decide +kernel

private def box5674_5_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram94_run0.bind (run row5674Orientation.signs 8 0x506260979076769393767693937676939063))).map Grid.toRows)
private def box5674_5_gram94_run8 : Option (Grid 12) := box5674_5_gram94_run8Rows.map Grid.ofRows
private theorem box5674_5_gram94_run8_eq : (box5674_5_gram94_run0.bind (run row5674Orientation.signs 8 0x506260979076769393767693937676939063)) = box5674_5_gram94_run8 := by decide +kernel

private def box5674_5_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram94_run8.bind (run row5674Orientation.signs 1 0x5062))).map Grid.toRows)
private def box5674_5_gram94_run16 : Option (Grid 12) := box5674_5_gram94_run16Rows.map Grid.ofRows
private theorem box5674_5_gram94_run16_eq : (box5674_5_gram94_run8.bind (run row5674Orientation.signs 1 0x5062)) = box5674_5_gram94_run16 := by decide +kernel

private theorem box5674_5_gram94_run : box5674_5_gram68_right.bind (run row5674Orientation.signs 17 0x50626097907676939376769393767693906393767693a173a3979376769390737192) = box5674_5_gram94_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x50626097907676939376769393767693906393767693a173a3979376769390737192 box5674_5_gram94_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x506260979076769393767693937676939063 box5674_5_gram94_run8_eq (box5674_5_gram94_run16_eq))

private def box5674_5_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram94_run16 0 0 1 9 (62497395918159) false).map Grid.toRows)
private def box5674_5_gram94_left : Option (Grid 12) := box5674_5_gram94_leftRows.map Grid.ofRows
private theorem box5674_5_gram94_left_eq : splitChild? row5674Orientation.signs box5674_5_gram94_run16 0 0 1 9 (62497395918159) false = box5674_5_gram94_left := by decide +kernel

private def box5674_5_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram94_run16 0 0 1 9 (62497395918159) true).map Grid.toRows)
private def box5674_5_gram94_right : Option (Grid 12) := box5674_5_gram94_rightRows.map Grid.ofRows
private theorem box5674_5_gram94_right_eq : splitChild? row5674Orientation.signs box5674_5_gram94_run16 0 0 1 9 (62497395918159) true = box5674_5_gram94_right := by decide +kernel

private def box5674_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram94_left.bind (run row5674Orientation.signs 6 0x72a5a29595a27192a291a091))).map Grid.toRows)
private def box5674_5_gram95_run0 : Option (Grid 12) := box5674_5_gram95_run0Rows.map Grid.ofRows
private theorem box5674_5_gram95_run0_eq : (box5674_5_gram94_left.bind (run row5674Orientation.signs 6 0x72a5a29595a27192a291a091)) = box5674_5_gram95_run0 := by decide +kernel

private theorem box5674_5_gram95_run : box5674_5_gram94_left.bind (run row5674Orientation.signs 6 0x72a5a29595a27192a291a091) = box5674_5_gram95_run0 :=
  box5674_5_gram95_run0_eq

private def box5674_5_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram95_run0 0 0 3 9 (-158999192122868) false).map Grid.toRows)
private def box5674_5_gram95_left : Option (Grid 12) := box5674_5_gram95_leftRows.map Grid.ofRows
private theorem box5674_5_gram95_left_eq : splitChild? row5674Orientation.signs box5674_5_gram95_run0 0 0 3 9 (-158999192122868) false = box5674_5_gram95_left := by decide +kernel

private def box5674_5_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram95_run0 0 0 3 9 (-158999192122868) true).map Grid.toRows)
private def box5674_5_gram95_right : Option (Grid 12) := box5674_5_gram95_rightRows.map Grid.ofRows
private theorem box5674_5_gram95_right_eq : splitChild? row5674Orientation.signs box5674_5_gram95_run0 0 0 3 9 (-158999192122868) true = box5674_5_gram95_right := by decide +kernel

private def box5674_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram95_left.bind (run row5674Orientation.signs 8 0x509790a57095976350929572926195a072902190913061309310a09760977096917690767693609390739763))).map Grid.toRows)
private def box5674_5_gram96_run0 : Option (Grid 12) := box5674_5_gram96_run0Rows.map Grid.ofRows
private theorem box5674_5_gram96_run0_eq : (box5674_5_gram95_left.bind (run row5674Orientation.signs 8 0x509790a57095976350929572926195a072902190913061309310a09760977096917690767693609390739763)) = box5674_5_gram96_run0 := by decide +kernel

private def box5674_5_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram96_run0.bind (run row5674Orientation.signs 8 0x509790a57095976350929572926195a072902190913061309310a097))).map Grid.toRows)
private def box5674_5_gram96_run8 : Option (Grid 12) := box5674_5_gram96_run8Rows.map Grid.ofRows
private theorem box5674_5_gram96_run8_eq : (box5674_5_gram96_run0.bind (run row5674Orientation.signs 8 0x509790a57095976350929572926195a072902190913061309310a097)) = box5674_5_gram96_run8 := by decide +kernel

private def box5674_5_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram96_run8.bind (run row5674Orientation.signs 6 0x509790a57095976350929572))).map Grid.toRows)
private def box5674_5_gram96_run16 : Option (Grid 12) := box5674_5_gram96_run16Rows.map Grid.ofRows
private theorem box5674_5_gram96_run16_eq : (box5674_5_gram96_run8.bind (run row5674Orientation.signs 6 0x509790a57095976350929572)) = box5674_5_gram96_run16 := by decide +kernel

private theorem box5674_5_gram96_run : box5674_5_gram95_left.bind (run row5674Orientation.signs 22 0x509790a57095976350929572926195a072902190913061309310a09760977096917690767693609390739763) = box5674_5_gram96_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x509790a57095976350929572926195a072902190913061309310a09760977096917690767693609390739763 box5674_5_gram96_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x509790a57095976350929572926195a072902190913061309310a097 box5674_5_gram96_run8_eq (box5674_5_gram96_run16_eq))

def box5674_5_gram96 : Tree 12 := .close 22 0x509790a57095976350929572926195a072902190913061309310a09760977096917690767693609390739763
private theorem box5674_5_gram96_checked : box5674_5_gram96.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram95_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram96_run (by decide +kernel)

private def box5674_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram95_right.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2b062b932a69176914391a2914091976192613261703172902190a69761976097b79671969176a6937693b2939063b932))).map Grid.toRows)
private def box5674_5_gram97_run0 : Option (Grid 12) := box5674_5_gram97_run0Rows.map Grid.ofRows
private theorem box5674_5_gram97_run0_eq : (box5674_5_gram95_right.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2b062b932a69176914391a2914091976192613261703172902190a69761976097b79671969176a6937693b2939063b932)) = box5674_5_gram97_run0 := by decide +kernel

private def box5674_5_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram97_run0.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2b062b932a69176914391a2914091976192613261703172902190a69761976097))).map Grid.toRows)
private def box5674_5_gram97_run8 : Option (Grid 12) := box5674_5_gram97_run8Rows.map Grid.ofRows
private theorem box5674_5_gram97_run8_eq : (box5674_5_gram97_run0.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2b062b932a69176914391a2914091976192613261703172902190a69761976097)) = box5674_5_gram97_run8 := by decide +kernel

private def box5674_5_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram97_run8.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2b062b932a69176914391a29140919761))).map Grid.toRows)
private def box5674_5_gram97_run16 : Option (Grid 12) := box5674_5_gram97_run16Rows.map Grid.ofRows
private theorem box5674_5_gram97_run16_eq : (box5674_5_gram97_run8.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2b062b932a69176914391a29140919761)) = box5674_5_gram97_run16 := by decide +kernel

private def box5674_5_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram97_run16.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2))).map Grid.toRows)
private def box5674_5_gram97_run24 : Option (Grid 12) := box5674_5_gram97_run24Rows.map Grid.ofRows
private theorem box5674_5_gram97_run24_eq : (box5674_5_gram97_run16.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2)) = box5674_5_gram97_run24 := by decide +kernel

private def box5674_5_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram97_run24.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b396))).map Grid.toRows)
private def box5674_5_gram97_run32 : Option (Grid 12) := box5674_5_gram97_run32Rows.map Grid.ofRows
private theorem box5674_5_gram97_run32_eq : (box5674_5_gram97_run24.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b396)) = box5674_5_gram97_run32 := by decide +kernel

private def box5674_5_gram97_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram97_run32.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190))).map Grid.toRows)
private def box5674_5_gram97_run40 : Option (Grid 12) := box5674_5_gram97_run40Rows.map Grid.ofRows
private theorem box5674_5_gram97_run40_eq : (box5674_5_gram97_run32.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190)) = box5674_5_gram97_run40 := by decide +kernel

private def box5674_5_gram97_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram97_run40.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a691))).map Grid.toRows)
private def box5674_5_gram97_run48 : Option (Grid 12) := box5674_5_gram97_run48Rows.map Grid.ofRows
private theorem box5674_5_gram97_run48_eq : (box5674_5_gram97_run40.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a691)) = box5674_5_gram97_run48 := by decide +kernel

private def box5674_5_gram97_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram97_run48.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a1769176))).map Grid.toRows)
private def box5674_5_gram97_run56 : Option (Grid 12) := box5674_5_gram97_run56Rows.map Grid.ofRows
private theorem box5674_5_gram97_run56_eq : (box5674_5_gram97_run48.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a1769176)) = box5674_5_gram97_run56 := by decide +kernel

private def box5674_5_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram97_run56.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190))).map Grid.toRows)
private def box5674_5_gram97_run64 : Option (Grid 12) := box5674_5_gram97_run64Rows.map Grid.ofRows
private theorem box5674_5_gram97_run64_eq : (box5674_5_gram97_run56.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190)) = box5674_5_gram97_run64 := by decide +kernel

private def box5674_5_gram97_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram97_run64.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174))).map Grid.toRows)
private def box5674_5_gram97_run72 : Option (Grid 12) := box5674_5_gram97_run72Rows.map Grid.ofRows
private theorem box5674_5_gram97_run72_eq : (box5674_5_gram97_run64.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174)) = box5674_5_gram97_run72 := by decide +kernel

private def box5674_5_gram97_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram97_run72.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b86197))).map Grid.toRows)
private def box5674_5_gram97_run80 : Option (Grid 12) := box5674_5_gram97_run80Rows.map Grid.ofRows
private theorem box5674_5_gram97_run80_eq : (box5674_5_gram97_run72.bind (run row5674Orientation.signs 8 0x907440b370929072b062437192619741b231749074b86197)) = box5674_5_gram97_run80 := by decide +kernel

private def box5674_5_gram97_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram97_run80.bind (run row5674Orientation.signs 4 0x907440b370929072))).map Grid.toRows)
private def box5674_5_gram97_run88 : Option (Grid 12) := box5674_5_gram97_run88Rows.map Grid.ofRows
private theorem box5674_5_gram97_run88_eq : (box5674_5_gram97_run80.bind (run row5674Orientation.signs 4 0x907440b370929072)) = box5674_5_gram97_run88 := by decide +kernel

private theorem box5674_5_gram97_run : box5674_5_gram95_right.bind (run row5674Orientation.signs 92 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2b062b932a69176914391a2914091976192613261703172902190a69761976097b79671969176a6937693b2939063b932) = box5674_5_gram97_run88 :=
  run_from_eq row5674Orientation.signs 8 84 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2b062b932a69176914391a2914091976192613261703172902190a69761976097b79671969176a6937693b2939063b932 box5674_5_gram97_run0_eq (run_from_eq row5674Orientation.signs 8 76 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2b062b932a69176914391a2914091976192613261703172902190a69761976097 box5674_5_gram97_run8_eq (run_from_eq row5674Orientation.signs 8 68 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2b062b932a69176914391a29140919761 box5674_5_gram97_run16_eq (run_from_eq row5674Orientation.signs 8 60 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2 box5674_5_gram97_run24_eq (run_from_eq row5674Orientation.signs 8 52 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b396 box5674_5_gram97_run32_eq (run_from_eq row5674Orientation.signs 8 44 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190 box5674_5_gram97_run40_eq (run_from_eq row5674Orientation.signs 8 36 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a691 box5674_5_gram97_run48_eq (run_from_eq row5674Orientation.signs 8 28 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a1769176 box5674_5_gram97_run56_eq (run_from_eq row5674Orientation.signs 8 20 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190 box5674_5_gram97_run64_eq (run_from_eq row5674Orientation.signs 8 12 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174 box5674_5_gram97_run72_eq (run_from_eq row5674Orientation.signs 8 4 0x907440b370929072b062437192619741b231749074b86197 box5674_5_gram97_run80_eq (box5674_5_gram97_run88_eq)))))))))))

def box5674_5_gram97 : Tree 12 := .close 92 0x907440b370929072b062437192619741b231749074b861974097b487b796b39672a5a295b1848174b932a291409195b07590749072902190b430321074b8b796b3967196a17691769076b07395a2b162b0625062b932a6914391a291409197619261326170312190b430321065a7a69761976097b796b3967196b276a17691769076a295b07395a2b062b932a69176914391a2914091976192613261703172902190a69761976097b79671969176a6937693b2939063b932
private theorem box5674_5_gram97_checked : box5674_5_gram97.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram95_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram97_run (by decide +kernel)

def box5674_5_gram95 : Tree 12 := .split 6 0x72a5a29595a27192a291a091 3 9 (-158999192122868) box5674_5_gram96 box5674_5_gram97
private theorem box5674_5_gram95_checked : box5674_5_gram95.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram94_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram95_run box5674_5_gram95_left_eq box5674_5_gram95_right_eq box5674_5_gram96_checked box5674_5_gram97_checked

private def box5674_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram94_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_5_gram98_run0 : Option (Grid 12) := box5674_5_gram98_run0Rows.map Grid.ofRows
private theorem box5674_5_gram98_run0_eq : (box5674_5_gram94_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_5_gram98_run0 := by decide +kernel

private theorem box5674_5_gram98_run : box5674_5_gram94_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_5_gram98_run0 :=
  box5674_5_gram98_run0_eq

private def box5674_5_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram98_run0 0 0 3 9 (-158101611023793) false).map Grid.toRows)
private def box5674_5_gram98_left : Option (Grid 12) := box5674_5_gram98_leftRows.map Grid.ofRows
private theorem box5674_5_gram98_left_eq : splitChild? row5674Orientation.signs box5674_5_gram98_run0 0 0 3 9 (-158101611023793) false = box5674_5_gram98_left := by decide +kernel

private def box5674_5_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram98_run0 0 0 3 9 (-158101611023793) true).map Grid.toRows)
private def box5674_5_gram98_right : Option (Grid 12) := box5674_5_gram98_rightRows.map Grid.ofRows
private theorem box5674_5_gram98_right_eq : splitChild? row5674Orientation.signs box5674_5_gram98_run0 0 0 3 9 (-158101611023793) true = box5674_5_gram98_right := by decide +kernel

private def box5674_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram98_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_5_gram99_run0 : Option (Grid 12) := box5674_5_gram99_run0Rows.map Grid.ofRows
private theorem box5674_5_gram99_run0_eq : (box5674_5_gram98_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_5_gram99_run0 := by decide +kernel

private theorem box5674_5_gram99_run : box5674_5_gram98_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_5_gram99_run0 :=
  box5674_5_gram99_run0_eq

def box5674_5_gram99 : Tree 12 := .close 1 0x9031
private theorem box5674_5_gram99_checked : box5674_5_gram99.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram98_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram99_run (by decide +kernel)

private def box5674_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram98_right.bind (run row5674Orientation.signs 8 0x70967094907474b8b7967490b430b396b073b062b9324091b7967693b2939063b932))).map Grid.toRows)
private def box5674_5_gram100_run0 : Option (Grid 12) := box5674_5_gram100_run0Rows.map Grid.ofRows
private theorem box5674_5_gram100_run0_eq : (box5674_5_gram98_right.bind (run row5674Orientation.signs 8 0x70967094907474b8b7967490b430b396b073b062b9324091b7967693b2939063b932)) = box5674_5_gram100_run0 := by decide +kernel

private def box5674_5_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram100_run0.bind (run row5674Orientation.signs 8 0x70967094907474b8b7967490b430b396b073))).map Grid.toRows)
private def box5674_5_gram100_run8 : Option (Grid 12) := box5674_5_gram100_run8Rows.map Grid.ofRows
private theorem box5674_5_gram100_run8_eq : (box5674_5_gram100_run0.bind (run row5674Orientation.signs 8 0x70967094907474b8b7967490b430b396b073)) = box5674_5_gram100_run8 := by decide +kernel

private def box5674_5_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram100_run8.bind (run row5674Orientation.signs 1 0x7096))).map Grid.toRows)
private def box5674_5_gram100_run16 : Option (Grid 12) := box5674_5_gram100_run16Rows.map Grid.ofRows
private theorem box5674_5_gram100_run16_eq : (box5674_5_gram100_run8.bind (run row5674Orientation.signs 1 0x7096)) = box5674_5_gram100_run16 := by decide +kernel

private theorem box5674_5_gram100_run : box5674_5_gram98_right.bind (run row5674Orientation.signs 17 0x70967094907474b8b7967490b430b396b073b062b9324091b7967693b2939063b932) = box5674_5_gram100_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x70967094907474b8b7967490b430b396b073b062b9324091b7967693b2939063b932 box5674_5_gram100_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x70967094907474b8b7967490b430b396b073 box5674_5_gram100_run8_eq (box5674_5_gram100_run16_eq))

def box5674_5_gram100 : Tree 12 := .close 17 0x70967094907474b8b7967490b430b396b073b062b9324091b7967693b2939063b932
private theorem box5674_5_gram100_checked : box5674_5_gram100.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram98_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram100_run (by decide +kernel)

def box5674_5_gram98 : Tree 12 := .split 1 0x4391 3 9 (-158101611023793) box5674_5_gram99 box5674_5_gram100
private theorem box5674_5_gram98_checked : box5674_5_gram98.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram94_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram98_run box5674_5_gram98_left_eq box5674_5_gram98_right_eq box5674_5_gram99_checked box5674_5_gram100_checked

def box5674_5_gram94 : Tree 12 := .split 17 0x50626097907676939376769393767693906393767693a173a3979376769390737192 1 9 (62497395918159) box5674_5_gram95 box5674_5_gram98
private theorem box5674_5_gram94_checked : box5674_5_gram94.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram68_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram94_run box5674_5_gram94_left_eq box5674_5_gram94_right_eq box5674_5_gram95_checked box5674_5_gram98_checked

def box5674_5_gram68 : Tree 12 := .split 1 0x9073 7 9 (-65738790323292) box5674_5_gram69 box5674_5_gram94
private theorem box5674_5_gram68_checked : box5674_5_gram68.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram67_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram68_run box5674_5_gram68_left_eq box5674_5_gram68_right_eq box5674_5_gram69_checked box5674_5_gram94_checked

private def box5674_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram67_right.bind (run row5674Orientation.signs 8 0xb2936032213053203210932121303210506260322130321021303296))).map Grid.toRows)
private def box5674_5_gram101_run0 : Option (Grid 12) := box5674_5_gram101_run0Rows.map Grid.ofRows
private theorem box5674_5_gram101_run0_eq : (box5674_5_gram67_right.bind (run row5674Orientation.signs 8 0xb2936032213053203210932121303210506260322130321021303296)) = box5674_5_gram101_run0 := by decide +kernel

private def box5674_5_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram101_run0.bind (run row5674Orientation.signs 6 0xb29360322130532032109321))).map Grid.toRows)
private def box5674_5_gram101_run8 : Option (Grid 12) := box5674_5_gram101_run8Rows.map Grid.ofRows
private theorem box5674_5_gram101_run8_eq : (box5674_5_gram101_run0.bind (run row5674Orientation.signs 6 0xb29360322130532032109321)) = box5674_5_gram101_run8 := by decide +kernel

private theorem box5674_5_gram101_run : box5674_5_gram67_right.bind (run row5674Orientation.signs 14 0xb2936032213053203210932121303210506260322130321021303296) = box5674_5_gram101_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0xb2936032213053203210932121303210506260322130321021303296 box5674_5_gram101_run0_eq (box5674_5_gram101_run8_eq)

private def box5674_5_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram101_run8 0 0 7 9 (-65738790323292) false).map Grid.toRows)
private def box5674_5_gram101_left : Option (Grid 12) := box5674_5_gram101_leftRows.map Grid.ofRows
private theorem box5674_5_gram101_left_eq : splitChild? row5674Orientation.signs box5674_5_gram101_run8 0 0 7 9 (-65738790323292) false = box5674_5_gram101_left := by decide +kernel

private def box5674_5_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram101_run8 0 0 7 9 (-65738790323292) true).map Grid.toRows)
private def box5674_5_gram101_right : Option (Grid 12) := box5674_5_gram101_rightRows.map Grid.ofRows
private theorem box5674_5_gram101_right_eq : splitChild? row5674Orientation.signs box5674_5_gram101_run8 0 0 7 9 (-65738790323292) true = box5674_5_gram101_right := by decide +kernel

private theorem box5674_5_gram102_run : box5674_5_gram101_left.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram101_left :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram101_left

private def box5674_5_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram101_left 0 0 1 9 (71728572218312) false).map Grid.toRows)
private def box5674_5_gram102_left : Option (Grid 12) := box5674_5_gram102_leftRows.map Grid.ofRows
private theorem box5674_5_gram102_left_eq : splitChild? row5674Orientation.signs box5674_5_gram101_left 0 0 1 9 (71728572218312) false = box5674_5_gram102_left := by decide +kernel

private def box5674_5_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram101_left 0 0 1 9 (71728572218312) true).map Grid.toRows)
private def box5674_5_gram102_right : Option (Grid 12) := box5674_5_gram102_rightRows.map Grid.ofRows
private theorem box5674_5_gram102_right_eq : splitChild? row5674Orientation.signs box5674_5_gram101_left 0 0 1 9 (71728572218312) true = box5674_5_gram102_right := by decide +kernel

private def box5674_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram102_left.bind (run row5674Orientation.signs 8 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590b39695b37293917390639072b93253a7a397b39672a5a295b293a29393217590a39795b67293917390637192b9329321))).map Grid.toRows)
private def box5674_5_gram103_run0 : Option (Grid 12) := box5674_5_gram103_run0Rows.map Grid.ofRows
private theorem box5674_5_gram103_run0_eq : (box5674_5_gram102_left.bind (run row5674Orientation.signs 8 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590b39695b37293917390639072b93253a7a397b39672a5a295b293a29393217590a39795b67293917390637192b9329321)) = box5674_5_gram103_run0 := by decide +kernel

private def box5674_5_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram103_run0.bind (run row5674Orientation.signs 8 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590b39695b37293917390639072b93253a7a397b39672a5a295b293a29393217590))).map Grid.toRows)
private def box5674_5_gram103_run8 : Option (Grid 12) := box5674_5_gram103_run8Rows.map Grid.ofRows
private theorem box5674_5_gram103_run8_eq : (box5674_5_gram103_run0.bind (run row5674Orientation.signs 8 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590b39695b37293917390639072b93253a7a397b39672a5a295b293a29393217590)) = box5674_5_gram103_run8 := by decide +kernel

private def box5674_5_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram103_run8.bind (run row5674Orientation.signs 8 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590b39695b37293917390639072b93253a7))).map Grid.toRows)
private def box5674_5_gram103_run16 : Option (Grid 12) := box5674_5_gram103_run16Rows.map Grid.ofRows
private theorem box5674_5_gram103_run16_eq : (box5674_5_gram103_run8.bind (run row5674Orientation.signs 8 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590b39695b37293917390639072b93253a7)) = box5674_5_gram103_run16 := by decide +kernel

private def box5674_5_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram103_run16.bind (run row5674Orientation.signs 8 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590))).map Grid.toRows)
private def box5674_5_gram103_run24 : Option (Grid 12) := box5674_5_gram103_run24Rows.map Grid.ofRows
private theorem box5674_5_gram103_run24_eq : (box5674_5_gram103_run16.bind (run row5674Orientation.signs 8 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590)) = box5674_5_gram103_run24 := by decide +kernel

private def box5674_5_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram103_run24.bind (run row5674Orientation.signs 8 0x71322130329772a5a29595b371929572759053a7))).map Grid.toRows)
private def box5674_5_gram103_run32 : Option (Grid 12) := box5674_5_gram103_run32Rows.map Grid.ofRows
private theorem box5674_5_gram103_run32_eq : (box5674_5_gram103_run24.bind (run row5674Orientation.signs 8 0x71322130329772a5a29595b371929572759053a7)) = box5674_5_gram103_run32 := by decide +kernel

private def box5674_5_gram103_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram103_run32.bind (run row5674Orientation.signs 2 0x71322130))).map Grid.toRows)
private def box5674_5_gram103_run40 : Option (Grid 12) := box5674_5_gram103_run40Rows.map Grid.ofRows
private theorem box5674_5_gram103_run40_eq : (box5674_5_gram103_run32.bind (run row5674Orientation.signs 2 0x71322130)) = box5674_5_gram103_run40 := by decide +kernel

private theorem box5674_5_gram103_run : box5674_5_gram102_left.bind (run row5674Orientation.signs 42 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590b39695b37293917390639072b93253a7a397b39672a5a295b293a29393217590a39795b67293917390637192b9329321) = box5674_5_gram103_run40 :=
  run_from_eq row5674Orientation.signs 8 34 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590b39695b37293917390639072b93253a7a397b39672a5a295b293a29393217590a39795b67293917390637192b9329321 box5674_5_gram103_run0_eq (run_from_eq row5674Orientation.signs 8 26 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590b39695b37293917390639072b93253a7a397b39672a5a295b293a29393217590 box5674_5_gram103_run8_eq (run_from_eq row5674Orientation.signs 8 18 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590b39695b37293917390639072b93253a7 box5674_5_gram103_run16_eq (run_from_eq row5674Orientation.signs 8 10 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590 box5674_5_gram103_run24_eq (run_from_eq row5674Orientation.signs 8 2 0x71322130329772a5a29595b371929572759053a7 box5674_5_gram103_run32_eq (box5674_5_gram103_run40_eq)))))

def box5674_5_gram103 : Tree 12 := .close 42 0x71322130329772a5a29595b371929572759053a7a29772a5a29595b3a2b3ba9390317590b39695b37293917390639072b93253a7a397b39672a5a295b293a29393217590a39795b67293917390637192b9329321
private theorem box5674_5_gram103_checked : box5674_5_gram103.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram102_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram103_run (by decide +kernel)

private theorem box5674_5_gram104_run : box5674_5_gram102_right.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram102_right :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram102_right

private def box5674_5_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram102_right 0 0 3 9 (-98498888758963) false).map Grid.toRows)
private def box5674_5_gram104_left : Option (Grid 12) := box5674_5_gram104_leftRows.map Grid.ofRows
private theorem box5674_5_gram104_left_eq : splitChild? row5674Orientation.signs box5674_5_gram102_right 0 0 3 9 (-98498888758963) false = box5674_5_gram104_left := by decide +kernel

private def box5674_5_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram102_right 0 0 3 9 (-98498888758963) true).map Grid.toRows)
private def box5674_5_gram104_right : Option (Grid 12) := box5674_5_gram104_rightRows.map Grid.ofRows
private theorem box5674_5_gram104_right_eq : splitChild? row5674Orientation.signs box5674_5_gram102_right 0 0 3 9 (-98498888758963) true = box5674_5_gram104_right := by decide +kernel

private def box5674_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram104_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba93759353b2b261b231b921b194b43053a7b162b06240917590a39795b6b39672939063b9324391))).map Grid.toRows)
private def box5674_5_gram105_run0 : Option (Grid 12) := box5674_5_gram105_run0Rows.map Grid.ofRows
private theorem box5674_5_gram105_run0_eq : (box5674_5_gram104_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba93759353b2b261b231b921b194b43053a7b162b06240917590a39795b6b39672939063b9324391)) = box5674_5_gram105_run0 := by decide +kernel

private def box5674_5_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram105_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba93759353b2b261b231b921b194b43053a7b162b0624091))).map Grid.toRows)
private def box5674_5_gram105_run8 : Option (Grid 12) := box5674_5_gram105_run8Rows.map Grid.ofRows
private theorem box5674_5_gram105_run8_eq : (box5674_5_gram105_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba93759353b2b261b231b921b194b43053a7b162b0624091)) = box5674_5_gram105_run8 := by decide +kernel

private def box5674_5_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram105_run8.bind (run row5674Orientation.signs 7 0x72a5a295a2b3ba93759353b2b261))).map Grid.toRows)
private def box5674_5_gram105_run16 : Option (Grid 12) := box5674_5_gram105_run16Rows.map Grid.ofRows
private theorem box5674_5_gram105_run16_eq : (box5674_5_gram105_run8.bind (run row5674Orientation.signs 7 0x72a5a295a2b3ba93759353b2b261)) = box5674_5_gram105_run16 := by decide +kernel

private theorem box5674_5_gram105_run : box5674_5_gram104_left.bind (run row5674Orientation.signs 23 0x72a5a295a2b3ba93759353b2b261b231b921b194b43053a7b162b06240917590a39795b6b39672939063b9324391) = box5674_5_gram105_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x72a5a295a2b3ba93759353b2b261b231b921b194b43053a7b162b06240917590a39795b6b39672939063b9324391 box5674_5_gram105_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x72a5a295a2b3ba93759353b2b261b231b921b194b43053a7b162b0624091 box5674_5_gram105_run8_eq (box5674_5_gram105_run16_eq))

def box5674_5_gram105 : Tree 12 := .close 23 0x72a5a295a2b3ba93759353b2b261b231b921b194b43053a7b162b06240917590a39795b6b39672939063b9324391
private theorem box5674_5_gram105_checked : box5674_5_gram105.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram104_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram105_run (by decide +kernel)

private def box5674_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram104_right.bind (run row5674Orientation.signs 8 0x72a57593a293729353b29321213053a7a39795b63296b293b932))).map Grid.toRows)
private def box5674_5_gram106_run0 : Option (Grid 12) := box5674_5_gram106_run0Rows.map Grid.ofRows
private theorem box5674_5_gram106_run0_eq : (box5674_5_gram104_right.bind (run row5674Orientation.signs 8 0x72a57593a293729353b29321213053a7a39795b63296b293b932)) = box5674_5_gram106_run0 := by decide +kernel

private def box5674_5_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram106_run0.bind (run row5674Orientation.signs 5 0x72a57593a293729353b2))).map Grid.toRows)
private def box5674_5_gram106_run8 : Option (Grid 12) := box5674_5_gram106_run8Rows.map Grid.ofRows
private theorem box5674_5_gram106_run8_eq : (box5674_5_gram106_run0.bind (run row5674Orientation.signs 5 0x72a57593a293729353b2)) = box5674_5_gram106_run8 := by decide +kernel

private theorem box5674_5_gram106_run : box5674_5_gram104_right.bind (run row5674Orientation.signs 13 0x72a57593a293729353b29321213053a7a39795b63296b293b932) = box5674_5_gram106_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x72a57593a293729353b29321213053a7a39795b63296b293b932 box5674_5_gram106_run0_eq (box5674_5_gram106_run8_eq)

def box5674_5_gram106 : Tree 12 := .close 13 0x72a57593a293729353b29321213053a7a39795b63296b293b932
private theorem box5674_5_gram106_checked : box5674_5_gram106.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram104_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram106_run (by decide +kernel)

def box5674_5_gram104 : Tree 12 := .split 0 0x0 3 9 (-98498888758963) box5674_5_gram105 box5674_5_gram106
private theorem box5674_5_gram104_checked : box5674_5_gram104.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram102_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram104_run box5674_5_gram104_left_eq box5674_5_gram104_right_eq box5674_5_gram105_checked box5674_5_gram106_checked

def box5674_5_gram102 : Tree 12 := .split 0 0x0 1 9 (71728572218312) box5674_5_gram103 box5674_5_gram104
private theorem box5674_5_gram102_checked : box5674_5_gram102.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram101_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram102_run box5674_5_gram102_left_eq box5674_5_gram102_right_eq box5674_5_gram103_checked box5674_5_gram104_checked

private theorem box5674_5_gram107_run : box5674_5_gram101_right.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram101_right :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram101_right

private def box5674_5_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram101_right 0 0 1 9 (71728572218312) false).map Grid.toRows)
private def box5674_5_gram107_left : Option (Grid 12) := box5674_5_gram107_leftRows.map Grid.ofRows
private theorem box5674_5_gram107_left_eq : splitChild? row5674Orientation.signs box5674_5_gram101_right 0 0 1 9 (71728572218312) false = box5674_5_gram107_left := by decide +kernel

private def box5674_5_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram101_right 0 0 1 9 (71728572218312) true).map Grid.toRows)
private def box5674_5_gram107_right : Option (Grid 12) := box5674_5_gram107_rightRows.map Grid.ofRows
private theorem box5674_5_gram107_right_eq : splitChild? row5674Orientation.signs box5674_5_gram101_right 0 0 1 9 (71728572218312) true = box5674_5_gram107_right := by decide +kernel

private def box5674_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram107_left.bind (run row5674Orientation.signs 8 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b19443914091b430b3969173b073b162b062b932439140919321b7967196b293917390739063b932769193217196769391329321))).map Grid.toRows)
private def box5674_5_gram108_run0 : Option (Grid 12) := box5674_5_gram108_run0Rows.map Grid.ofRows
private theorem box5674_5_gram108_run0_eq : (box5674_5_gram107_left.bind (run row5674Orientation.signs 8 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b19443914091b430b3969173b073b162b062b932439140919321b7967196b293917390739063b932769193217196769391329321)) = box5674_5_gram108_run0 := by decide +kernel

private def box5674_5_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram108_run0.bind (run row5674Orientation.signs 8 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b19443914091b430b3969173b073b162b062b932439140919321b7967196b29391739073))).map Grid.toRows)
private def box5674_5_gram108_run8 : Option (Grid 12) := box5674_5_gram108_run8Rows.map Grid.ofRows
private theorem box5674_5_gram108_run8_eq : (box5674_5_gram108_run0.bind (run row5674Orientation.signs 8 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b19443914091b430b3969173b073b162b062b932439140919321b7967196b29391739073)) = box5674_5_gram108_run8 := by decide +kernel

private def box5674_5_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram108_run8.bind (run row5674Orientation.signs 8 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b19443914091b430b3969173b073b162b062b932))).map Grid.toRows)
private def box5674_5_gram108_run16 : Option (Grid 12) := box5674_5_gram108_run16Rows.map Grid.ofRows
private theorem box5674_5_gram108_run16_eq : (box5674_5_gram108_run8.bind (run row5674Orientation.signs 8 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b19443914091b430b3969173b073b162b062b932)) = box5674_5_gram108_run16 := by decide +kernel

private def box5674_5_gram108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram108_run16.bind (run row5674Orientation.signs 8 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b1944391))).map Grid.toRows)
private def box5674_5_gram108_run24 : Option (Grid 12) := box5674_5_gram108_run24Rows.map Grid.ofRows
private theorem box5674_5_gram108_run24_eq : (box5674_5_gram108_run16.bind (run row5674Orientation.signs 8 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b1944391)) = box5674_5_gram108_run24 := by decide +kernel

private def box5674_5_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram108_run24.bind (run row5674Orientation.signs 8 0x70944091904174b840979074b43074b8))).map Grid.toRows)
private def box5674_5_gram108_run32 : Option (Grid 12) := box5674_5_gram108_run32Rows.map Grid.ofRows
private theorem box5674_5_gram108_run32_eq : (box5674_5_gram108_run24.bind (run row5674Orientation.signs 8 0x70944091904174b840979074b43074b8)) = box5674_5_gram108_run32 := by decide +kernel

private theorem box5674_5_gram108_run : box5674_5_gram107_left.bind (run row5674Orientation.signs 40 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b19443914091b430b3969173b073b162b062b932439140919321b7967196b293917390739063b932769193217196769391329321) = box5674_5_gram108_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b19443914091b430b3969173b073b162b062b932439140919321b7967196b293917390739063b932769193217196769391329321 box5674_5_gram108_run0_eq (run_from_eq row5674Orientation.signs 8 24 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b19443914091b430b3969173b073b162b062b932439140919321b7967196b29391739073 box5674_5_gram108_run8_eq (run_from_eq row5674Orientation.signs 8 16 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b19443914091b430b3969173b073b162b062b932 box5674_5_gram108_run16_eq (run_from_eq row5674Orientation.signs 8 8 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b1944391 box5674_5_gram108_run24_eq (box5674_5_gram108_run32_eq))))

def box5674_5_gram108 : Tree 12 := .close 40 0x70944091904174b840979074b43074b8b0317490b430b194b031b430b19443914091b430b3969173b073b162b062b932439140919321b7967196b293917390739063b932769193217196769391329321
private theorem box5674_5_gram108_checked : box5674_5_gram108.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram107_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram108_run (by decide +kernel)

private theorem box5674_5_gram109_run : box5674_5_gram107_right.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram107_right :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram107_right

private def box5674_5_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram107_right 0 0 3 9 (-98498888758963) false).map Grid.toRows)
private def box5674_5_gram109_left : Option (Grid 12) := box5674_5_gram109_leftRows.map Grid.ofRows
private theorem box5674_5_gram109_left_eq : splitChild? row5674Orientation.signs box5674_5_gram107_right 0 0 3 9 (-98498888758963) false = box5674_5_gram109_left := by decide +kernel

private def box5674_5_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram107_right 0 0 3 9 (-98498888758963) true).map Grid.toRows)
private def box5674_5_gram109_right : Option (Grid 12) := box5674_5_gram109_rightRows.map Grid.ofRows
private theorem box5674_5_gram109_right_eq : splitChild? row5674Orientation.signs box5674_5_gram107_right 0 0 3 9 (-98498888758963) true = box5674_5_gram109_right := by decide +kernel

private def box5674_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram109_left.bind (run row5674Orientation.signs 8 0xb18481747192b162b26174b8b496b1946492429174904290b4304210b162b062b9324091b796b3967693b2939063b9324391))).map Grid.toRows)
private def box5674_5_gram110_run0 : Option (Grid 12) := box5674_5_gram110_run0Rows.map Grid.ofRows
private theorem box5674_5_gram110_run0_eq : (box5674_5_gram109_left.bind (run row5674Orientation.signs 8 0xb18481747192b162b26174b8b496b1946492429174904290b4304210b162b062b9324091b796b3967693b2939063b9324391)) = box5674_5_gram110_run0 := by decide +kernel

private def box5674_5_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram110_run0.bind (run row5674Orientation.signs 8 0xb18481747192b162b26174b8b496b1946492429174904290b4304210b162b062b932))).map Grid.toRows)
private def box5674_5_gram110_run8 : Option (Grid 12) := box5674_5_gram110_run8Rows.map Grid.ofRows
private theorem box5674_5_gram110_run8_eq : (box5674_5_gram110_run0.bind (run row5674Orientation.signs 8 0xb18481747192b162b26174b8b496b1946492429174904290b4304210b162b062b932)) = box5674_5_gram110_run8 := by decide +kernel

private def box5674_5_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram110_run8.bind (run row5674Orientation.signs 8 0xb18481747192b162b26174b8b496b1946492))).map Grid.toRows)
private def box5674_5_gram110_run16 : Option (Grid 12) := box5674_5_gram110_run16Rows.map Grid.ofRows
private theorem box5674_5_gram110_run16_eq : (box5674_5_gram110_run8.bind (run row5674Orientation.signs 8 0xb18481747192b162b26174b8b496b1946492)) = box5674_5_gram110_run16 := by decide +kernel

private def box5674_5_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram110_run16.bind (run row5674Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5674_5_gram110_run24 : Option (Grid 12) := box5674_5_gram110_run24Rows.map Grid.ofRows
private theorem box5674_5_gram110_run24_eq : (box5674_5_gram110_run16.bind (run row5674Orientation.signs 1 0xb184)) = box5674_5_gram110_run24 := by decide +kernel

private theorem box5674_5_gram110_run : box5674_5_gram109_left.bind (run row5674Orientation.signs 25 0xb18481747192b162b26174b8b496b1946492429174904290b4304210b162b062b9324091b796b3967693b2939063b9324391) = box5674_5_gram110_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0xb18481747192b162b26174b8b496b1946492429174904290b4304210b162b062b9324091b796b3967693b2939063b9324391 box5674_5_gram110_run0_eq (run_from_eq row5674Orientation.signs 8 9 0xb18481747192b162b26174b8b496b1946492429174904290b4304210b162b062b932 box5674_5_gram110_run8_eq (run_from_eq row5674Orientation.signs 8 1 0xb18481747192b162b26174b8b496b1946492 box5674_5_gram110_run16_eq (box5674_5_gram110_run24_eq)))

def box5674_5_gram110 : Tree 12 := .close 25 0xb18481747192b162b26174b8b496b1946492429174904290b4304210b162b062b9324091b796b3967693b2939063b9324391
private theorem box5674_5_gram110_checked : box5674_5_gram110.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram109_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram110_run (by decide +kernel)

private def box5674_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram109_right.bind (run row5674Orientation.signs 8 0xb6526521213051203210509795b651b3906365b253b2b162b9326132603293217590213095b63296b29392639063b932))).map Grid.toRows)
private def box5674_5_gram111_run0 : Option (Grid 12) := box5674_5_gram111_run0Rows.map Grid.ofRows
private theorem box5674_5_gram111_run0_eq : (box5674_5_gram109_right.bind (run row5674Orientation.signs 8 0xb6526521213051203210509795b651b3906365b253b2b162b9326132603293217590213095b63296b29392639063b932)) = box5674_5_gram111_run0 := by decide +kernel

private def box5674_5_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram111_run0.bind (run row5674Orientation.signs 8 0xb6526521213051203210509795b651b3906365b253b2b162b932613260329321))).map Grid.toRows)
private def box5674_5_gram111_run8 : Option (Grid 12) := box5674_5_gram111_run8Rows.map Grid.ofRows
private theorem box5674_5_gram111_run8_eq : (box5674_5_gram111_run0.bind (run row5674Orientation.signs 8 0xb6526521213051203210509795b651b3906365b253b2b162b932613260329321)) = box5674_5_gram111_run8 := by decide +kernel

private def box5674_5_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram111_run8.bind (run row5674Orientation.signs 8 0xb6526521213051203210509795b651b3))).map Grid.toRows)
private def box5674_5_gram111_run16 : Option (Grid 12) := box5674_5_gram111_run16Rows.map Grid.ofRows
private theorem box5674_5_gram111_run16_eq : (box5674_5_gram111_run8.bind (run row5674Orientation.signs 8 0xb6526521213051203210509795b651b3)) = box5674_5_gram111_run16 := by decide +kernel

private theorem box5674_5_gram111_run : box5674_5_gram109_right.bind (run row5674Orientation.signs 24 0xb6526521213051203210509795b651b3906365b253b2b162b9326132603293217590213095b63296b29392639063b932) = box5674_5_gram111_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0xb6526521213051203210509795b651b3906365b253b2b162b9326132603293217590213095b63296b29392639063b932 box5674_5_gram111_run0_eq (run_from_eq row5674Orientation.signs 8 8 0xb6526521213051203210509795b651b3906365b253b2b162b932613260329321 box5674_5_gram111_run8_eq (box5674_5_gram111_run16_eq))

def box5674_5_gram111 : Tree 12 := .close 24 0xb6526521213051203210509795b651b3906365b253b2b162b9326132603293217590213095b63296b29392639063b932
private theorem box5674_5_gram111_checked : box5674_5_gram111.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram109_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram111_run (by decide +kernel)

def box5674_5_gram109 : Tree 12 := .split 0 0x0 3 9 (-98498888758963) box5674_5_gram110 box5674_5_gram111
private theorem box5674_5_gram109_checked : box5674_5_gram109.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram107_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram109_run box5674_5_gram109_left_eq box5674_5_gram109_right_eq box5674_5_gram110_checked box5674_5_gram111_checked

def box5674_5_gram107 : Tree 12 := .split 0 0x0 1 9 (71728572218312) box5674_5_gram108 box5674_5_gram109
private theorem box5674_5_gram107_checked : box5674_5_gram107.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram101_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram107_run box5674_5_gram107_left_eq box5674_5_gram107_right_eq box5674_5_gram108_checked box5674_5_gram109_checked

def box5674_5_gram101 : Tree 12 := .split 14 0xb2936032213053203210932121303210506260322130321021303296 7 9 (-65738790323292) box5674_5_gram102 box5674_5_gram107
private theorem box5674_5_gram101_checked : box5674_5_gram101.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram67_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram101_run box5674_5_gram101_left_eq box5674_5_gram101_right_eq box5674_5_gram102_checked box5674_5_gram107_checked

def box5674_5_gram67 : Tree 12 := .split 0 0x0 3 9 (-128408576941585) box5674_5_gram68 box5674_5_gram101
theorem box5674_5_gram67_checked : box5674_5_gram67.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram66_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram67_run box5674_5_gram67_left_eq box5674_5_gram67_right_eq box5674_5_gram68_checked box5674_5_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
