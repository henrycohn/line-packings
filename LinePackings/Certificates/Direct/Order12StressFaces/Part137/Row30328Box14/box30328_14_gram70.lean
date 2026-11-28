module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram69_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75))).map Grid.toRows)
private def box30328_14_gram70_run0 : Option (Grid 12) := box30328_14_gram70_run0Rows.map Grid.ofRows
private theorem box30328_14_gram70_run0_eq : (box30328_14_gram69_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75)) = box30328_14_gram70_run0 := by decide +kernel

private theorem box30328_14_gram70_run : box30328_14_gram69_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75) = box30328_14_gram70_run0 :=
  box30328_14_gram70_run0_eq

private def box30328_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram70_run0 0 0 0 5 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram70_left : Option (Grid 12) := box30328_14_gram70_leftRows.map Grid.ofRows
private theorem box30328_14_gram70_left_eq : splitChild? row30328Orientation.signs box30328_14_gram70_run0 0 0 0 5 (90676120585678) false = box30328_14_gram70_left := by decide +kernel

private def box30328_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram70_run0 0 0 0 5 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram70_right : Option (Grid 12) := box30328_14_gram70_rightRows.map Grid.ofRows
private theorem box30328_14_gram70_right_eq : splitChild? row30328Orientation.signs box30328_14_gram70_run0 0 0 0 5 (90676120585678) true = box30328_14_gram70_right := by decide +kernel

private def box30328_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram70_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_14_gram71_run0 : Option (Grid 12) := box30328_14_gram71_run0Rows.map Grid.ofRows
private theorem box30328_14_gram71_run0_eq : (box30328_14_gram70_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_14_gram71_run0 := by decide +kernel

private theorem box30328_14_gram71_run : box30328_14_gram70_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_14_gram71_run0 :=
  box30328_14_gram71_run0_eq

private def box30328_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram71_run0 0 0 0 7 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram71_left : Option (Grid 12) := box30328_14_gram71_leftRows.map Grid.ofRows
private theorem box30328_14_gram71_left_eq : splitChild? row30328Orientation.signs box30328_14_gram71_run0 0 0 0 7 (137029133327610) false = box30328_14_gram71_left := by decide +kernel

private def box30328_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram71_run0 0 0 0 7 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram71_right : Option (Grid 12) := box30328_14_gram71_rightRows.map Grid.ofRows
private theorem box30328_14_gram71_right_eq : splitChild? row30328Orientation.signs box30328_14_gram71_run0 0 0 0 7 (137029133327610) true = box30328_14_gram71_right := by decide +kernel

private theorem box30328_14_gram72_run : box30328_14_gram71_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram71_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram71_left

private def box30328_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram71_left 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram72_left : Option (Grid 12) := box30328_14_gram72_leftRows.map Grid.ofRows
private theorem box30328_14_gram72_left_eq : splitChild? row30328Orientation.signs box30328_14_gram71_left 0 0 5 7 (-184730199710416) false = box30328_14_gram72_left := by decide +kernel

private def box30328_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram71_left 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram72_right : Option (Grid 12) := box30328_14_gram72_rightRows.map Grid.ofRows
private theorem box30328_14_gram72_right_eq : splitChild? row30328Orientation.signs box30328_14_gram71_left 0 0 5 7 (-184730199710416) true = box30328_14_gram72_right := by decide +kernel

private def box30328_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram72_left.bind (run row30328Orientation.signs 32 0x768363728762873276328230321063b882b672b531a586538053a372637265b0a1b0b3a0b25053203120b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram73_run0 : Option (Grid 12) := box30328_14_gram73_run0Rows.map Grid.ofRows
private theorem box30328_14_gram73_run0_eq : (box30328_14_gram72_left.bind (run row30328Orientation.signs 32 0x768363728762873276328230321063b882b672b531a586538053a372637265b0a1b0b3a0b25053203120b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75)) = box30328_14_gram73_run0 := by decide +kernel

private def box30328_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram73_run0.bind (run row30328Orientation.signs 15 0x768363728762873276328230321063b882b672b531a586538053a3726372))).map Grid.toRows)
private def box30328_14_gram73_run32 : Option (Grid 12) := box30328_14_gram73_run32Rows.map Grid.ofRows
private theorem box30328_14_gram73_run32_eq : (box30328_14_gram73_run0.bind (run row30328Orientation.signs 15 0x768363728762873276328230321063b882b672b531a586538053a3726372)) = box30328_14_gram73_run32 := by decide +kernel

private theorem box30328_14_gram73_run : box30328_14_gram72_left.bind (run row30328Orientation.signs 47 0x768363728762873276328230321063b882b672b531a586538053a372637265b0a1b0b3a0b25053203120b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75) = box30328_14_gram73_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x768363728762873276328230321063b882b672b531a586538053a372637265b0a1b0b3a0b25053203120b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75 box30328_14_gram73_run0_eq (box30328_14_gram73_run32_eq)

def box30328_14_gram73 : Tree 12 := .close 47 0x768363728762873276328230321063b882b672b531a586538053a372637265b0a1b0b3a0b25053203120b210321063b853b731b772b571a5b073b052b3a08650a1203120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75
private theorem box30328_14_gram73_checked : box30328_14_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram72_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram73_run (by decide +kernel)

private def box30328_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram72_right.bind (run row30328Orientation.signs 17 0xb073b3a0b073b3a0b073b3a0b073b3a771a5a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram74_run0 : Option (Grid 12) := box30328_14_gram74_run0Rows.map Grid.ofRows
private theorem box30328_14_gram74_run0_eq : (box30328_14_gram72_right.bind (run row30328Orientation.signs 17 0xb073b3a0b073b3a0b073b3a0b073b3a771a5a372a072b052327072b5a1b5b2a5ba75)) = box30328_14_gram74_run0 := by decide +kernel

private theorem box30328_14_gram74_run : box30328_14_gram72_right.bind (run row30328Orientation.signs 17 0xb073b3a0b073b3a0b073b3a0b073b3a771a5a372a072b052327072b5a1b5b2a5ba75) = box30328_14_gram74_run0 :=
  box30328_14_gram74_run0_eq

private def box30328_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram74_run0 0 0 0 5 (79087867400195) false).map Grid.toRows)
private def box30328_14_gram74_left : Option (Grid 12) := box30328_14_gram74_leftRows.map Grid.ofRows
private theorem box30328_14_gram74_left_eq : splitChild? row30328Orientation.signs box30328_14_gram74_run0 0 0 0 5 (79087867400195) false = box30328_14_gram74_left := by decide +kernel

private def box30328_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram74_run0 0 0 0 5 (79087867400195) true).map Grid.toRows)
private def box30328_14_gram74_right : Option (Grid 12) := box30328_14_gram74_rightRows.map Grid.ofRows
private theorem box30328_14_gram74_right_eq : splitChild? row30328Orientation.signs box30328_14_gram74_run0 0 0 0 5 (79087867400195) true = box30328_14_gram74_right := by decide +kernel

private def box30328_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram74_left.bind (run row30328Orientation.signs 26 0x5031315053203120321053b731b7b3a5a372325053207120312072b53250b21053b7b073b3a05320a372a072b052327072502150))).map Grid.toRows)
private def box30328_14_gram75_run0 : Option (Grid 12) := box30328_14_gram75_run0Rows.map Grid.ofRows
private theorem box30328_14_gram75_run0_eq : (box30328_14_gram74_left.bind (run row30328Orientation.signs 26 0x5031315053203120321053b731b7b3a5a372325053207120312072b53250b21053b7b073b3a05320a372a072b052327072502150)) = box30328_14_gram75_run0 := by decide +kernel

private theorem box30328_14_gram75_run : box30328_14_gram74_left.bind (run row30328Orientation.signs 26 0x5031315053203120321053b731b7b3a5a372325053207120312072b53250b21053b7b073b3a05320a372a072b052327072502150) = box30328_14_gram75_run0 :=
  box30328_14_gram75_run0_eq

def box30328_14_gram75 : Tree 12 := .close 26 0x5031315053203120321053b731b7b3a5a372325053207120312072b53250b21053b7b073b3a05320a372a072b052327072502150
private theorem box30328_14_gram75_checked : box30328_14_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram75_run (by decide +kernel)

private def box30328_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram74_right.bind (run row30328Orientation.signs 32 0x503131503120321053b731a5a372a1323120b3105310321053b731b772b571a5b073a372b052a132b3a0b2503250532071203120b210321053b731b772b5b073a372a072b052b3a032703120b21072b5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b0522150))).map Grid.toRows)
private def box30328_14_gram76_run0 : Option (Grid 12) := box30328_14_gram76_run0Rows.map Grid.ofRows
private theorem box30328_14_gram76_run0_eq : (box30328_14_gram74_right.bind (run row30328Orientation.signs 32 0x503131503120321053b731a5a372a1323120b3105310321053b731b772b571a5b073a372b052a132b3a0b2503250532071203120b210321053b731b772b5b073a372a072b052b3a032703120b21072b5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b0522150)) = box30328_14_gram76_run0 := by decide +kernel

private def box30328_14_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram76_run0.bind (run row30328Orientation.signs 23 0x503131503120321053b731a5a372a1323120b3105310321053b731b772b571a5b073a372b052a132b3a0b2503250))).map Grid.toRows)
private def box30328_14_gram76_run32 : Option (Grid 12) := box30328_14_gram76_run32Rows.map Grid.ofRows
private theorem box30328_14_gram76_run32_eq : (box30328_14_gram76_run0.bind (run row30328Orientation.signs 23 0x503131503120321053b731a5a372a1323120b3105310321053b731b772b571a5b073a372b052a132b3a0b2503250)) = box30328_14_gram76_run32 := by decide +kernel

private theorem box30328_14_gram76_run : box30328_14_gram74_right.bind (run row30328Orientation.signs 55 0x503131503120321053b731a5a372a1323120b3105310321053b731b772b571a5b073a372b052a132b3a0b2503250532071203120b210321053b731b772b5b073a372a072b052b3a032703120b21072b5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b0522150) = box30328_14_gram76_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x503131503120321053b731a5a372a1323120b3105310321053b731b772b571a5b073a372b052a132b3a0b2503250532071203120b210321053b731b772b5b073a372a072b052b3a032703120b21072b5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b0522150 box30328_14_gram76_run0_eq (box30328_14_gram76_run32_eq)

def box30328_14_gram76 : Tree 12 := .close 55 0x503131503120321053b731a5a372a1323120b3105310321053b731b772b571a5b073a372b052a132b3a0b2503250532071203120b210321053b731b772b5b073a372a072b052b3a032703120b21072b5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b0522150
private theorem box30328_14_gram76_checked : box30328_14_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram76_run (by decide +kernel)

def box30328_14_gram74 : Tree 12 := .split 17 0xb073b3a0b073b3a0b073b3a0b073b3a771a5a372a072b052327072b5a1b5b2a5ba75 0 5 (79087867400195) box30328_14_gram75 box30328_14_gram76
private theorem box30328_14_gram74_checked : box30328_14_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram74_run box30328_14_gram74_left_eq box30328_14_gram74_right_eq box30328_14_gram75_checked box30328_14_gram76_checked

def box30328_14_gram72 : Tree 12 := .split 0 0x0 5 7 (-184730199710416) box30328_14_gram73 box30328_14_gram74
private theorem box30328_14_gram72_checked : box30328_14_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram71_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram72_run box30328_14_gram72_left_eq box30328_14_gram72_right_eq box30328_14_gram73_checked box30328_14_gram74_checked

private def box30328_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram71_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230))).map Grid.toRows)
private def box30328_14_gram77_run0 : Option (Grid 12) := box30328_14_gram77_run0Rows.map Grid.ofRows
private theorem box30328_14_gram77_run0_eq : (box30328_14_gram71_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230)) = box30328_14_gram77_run0 := by decide +kernel

private theorem box30328_14_gram77_run : box30328_14_gram71_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230) = box30328_14_gram77_run0 :=
  box30328_14_gram77_run0_eq

def box30328_14_gram77 : Tree 12 := .close 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a0b073b3a2b0528650b2a7a07380736572a3726372a072607232707230
private theorem box30328_14_gram77_checked : box30328_14_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram77_run (by decide +kernel)

def box30328_14_gram71 : Tree 12 := .split 1 0x2150 0 7 (137029133327610) box30328_14_gram72 box30328_14_gram77
private theorem box30328_14_gram71_checked : box30328_14_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram71_run box30328_14_gram71_left_eq box30328_14_gram71_right_eq box30328_14_gram72_checked box30328_14_gram77_checked

private def box30328_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram70_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_14_gram78_run0 : Option (Grid 12) := box30328_14_gram78_run0Rows.map Grid.ofRows
private theorem box30328_14_gram78_run0_eq : (box30328_14_gram70_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_14_gram78_run0 := by decide +kernel

private theorem box30328_14_gram78_run : box30328_14_gram70_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_14_gram78_run0 :=
  box30328_14_gram78_run0_eq

private def box30328_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram78_run0 0 0 0 7 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram78_left : Option (Grid 12) := box30328_14_gram78_leftRows.map Grid.ofRows
private theorem box30328_14_gram78_left_eq : splitChild? row30328Orientation.signs box30328_14_gram78_run0 0 0 0 7 (137029133327610) false = box30328_14_gram78_left := by decide +kernel

private def box30328_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram78_run0 0 0 0 7 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram78_right : Option (Grid 12) := box30328_14_gram78_rightRows.map Grid.ofRows
private theorem box30328_14_gram78_right_eq : splitChild? row30328Orientation.signs box30328_14_gram78_run0 0 0 0 7 (137029133327610) true = box30328_14_gram78_right := by decide +kernel

private def box30328_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram78_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_14_gram79_run0 : Option (Grid 12) := box30328_14_gram79_run0Rows.map Grid.ofRows
private theorem box30328_14_gram79_run0_eq : (box30328_14_gram78_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_14_gram79_run0 := by decide +kernel

private theorem box30328_14_gram79_run : box30328_14_gram78_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_14_gram79_run0 :=
  box30328_14_gram79_run0_eq

private def box30328_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram79_run0 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram79_left : Option (Grid 12) := box30328_14_gram79_leftRows.map Grid.ofRows
private theorem box30328_14_gram79_left_eq : splitChild? row30328Orientation.signs box30328_14_gram79_run0 0 0 5 7 (-184730199710416) false = box30328_14_gram79_left := by decide +kernel

private def box30328_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram79_run0 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram79_right : Option (Grid 12) := box30328_14_gram79_rightRows.map Grid.ofRows
private theorem box30328_14_gram79_right_eq : splitChild? row30328Orientation.signs box30328_14_gram79_run0 0 0 5 7 (-184730199710416) true = box30328_14_gram79_right := by decide +kernel

private def box30328_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram79_left.bind (run row30328Orientation.signs 32 0x7063637260527632321063b831a565838653637265b05320321063b831a5a3726072a1b086505320321072b531a56572a37260725320b210321053b731b772b571a5b073b052b3a0a120b210b073b3a2a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram80_run0 : Option (Grid 12) := box30328_14_gram80_run0Rows.map Grid.ofRows
private theorem box30328_14_gram80_run0_eq : (box30328_14_gram79_left.bind (run row30328Orientation.signs 32 0x7063637260527632321063b831a565838653637265b05320321063b831a5a3726072a1b086505320321072b531a56572a37260725320b210321053b731b772b571a5b073b052b3a0a120b210b073b3a2a372a072b052327072b5b2a5ba75)) = box30328_14_gram80_run0 := by decide +kernel

private def box30328_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram80_run0.bind (run row30328Orientation.signs 15 0x7063637260527632321063b831a565838653637265b05320321063b831a5))).map Grid.toRows)
private def box30328_14_gram80_run32 : Option (Grid 12) := box30328_14_gram80_run32Rows.map Grid.ofRows
private theorem box30328_14_gram80_run32_eq : (box30328_14_gram80_run0.bind (run row30328Orientation.signs 15 0x7063637260527632321063b831a565838653637265b05320321063b831a5)) = box30328_14_gram80_run32 := by decide +kernel

private theorem box30328_14_gram80_run : box30328_14_gram79_left.bind (run row30328Orientation.signs 47 0x7063637260527632321063b831a565838653637265b05320321063b831a5a3726072a1b086505320321072b531a56572a37260725320b210321053b731b772b571a5b073b052b3a0a120b210b073b3a2a372a072b052327072b5b2a5ba75) = box30328_14_gram80_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x7063637260527632321063b831a565838653637265b05320321063b831a5a3726072a1b086505320321072b531a56572a37260725320b210321053b731b772b571a5b073b052b3a0a120b210b073b3a2a372a072b052327072b5b2a5ba75 box30328_14_gram80_run0_eq (box30328_14_gram80_run32_eq)

def box30328_14_gram80 : Tree 12 := .close 47 0x7063637260527632321063b831a565838653637265b05320321063b831a5a3726072a1b086505320321072b531a56572a37260725320b210321053b731b772b571a5b073b052b3a0a120b210b073b3a2a372a072b052327072b5b2a5ba75
private theorem box30328_14_gram80_checked : box30328_14_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram80_run (by decide +kernel)

private def box30328_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram79_right.bind (run row30328Orientation.signs 32 0x53b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram81_run0 : Option (Grid 12) := box30328_14_gram81_run0Rows.map Grid.ofRows
private theorem box30328_14_gram81_run0_eq : (box30328_14_gram79_right.bind (run row30328Orientation.signs 32 0x53b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75)) = box30328_14_gram81_run0 := by decide +kernel

private def box30328_14_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram81_run0.bind (run row30328Orientation.signs 32 0x53b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073))).map Grid.toRows)
private def box30328_14_gram81_run32 : Option (Grid 12) := box30328_14_gram81_run32Rows.map Grid.ofRows
private theorem box30328_14_gram81_run32_eq : (box30328_14_gram81_run0.bind (run row30328Orientation.signs 32 0x53b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073)) = box30328_14_gram81_run32 := by decide +kernel

private def box30328_14_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram81_run32.bind (run row30328Orientation.signs 17 0x53b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372))).map Grid.toRows)
private def box30328_14_gram81_run64 : Option (Grid 12) := box30328_14_gram81_run64Rows.map Grid.ofRows
private theorem box30328_14_gram81_run64_eq : (box30328_14_gram81_run32.bind (run row30328Orientation.signs 17 0x53b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372)) = box30328_14_gram81_run64 := by decide +kernel

private theorem box30328_14_gram81_run : box30328_14_gram79_right.bind (run row30328Orientation.signs 81 0x53b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75) = box30328_14_gram81_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x53b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75 box30328_14_gram81_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x53b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073 box30328_14_gram81_run32_eq (box30328_14_gram81_run64_eq))

private def box30328_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram81_run64 0 0 0 5 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram81_left : Option (Grid 12) := box30328_14_gram81_leftRows.map Grid.ofRows
private theorem box30328_14_gram81_left_eq : splitChild? row30328Orientation.signs box30328_14_gram81_run64 0 0 0 5 (102264373771161) false = box30328_14_gram81_left := by decide +kernel

private def box30328_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram81_run64 0 0 0 5 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram81_right : Option (Grid 12) := box30328_14_gram81_rightRows.map Grid.ofRows
private theorem box30328_14_gram81_right_eq : splitChild? row30328Orientation.signs box30328_14_gram81_run64 0 0 0 5 (102264373771161) true = box30328_14_gram81_right := by decide +kernel

private def box30328_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram81_left.bind (run row30328Orientation.signs 28 0x852082b680b66085b26565838053637286b065b086505320321053b772b531a5b07380536572a3726072a1b0b3a0b2503250215053203210))).map Grid.toRows)
private def box30328_14_gram82_run0 : Option (Grid 12) := box30328_14_gram82_run0Rows.map Grid.ofRows
private theorem box30328_14_gram82_run0_eq : (box30328_14_gram81_left.bind (run row30328Orientation.signs 28 0x852082b680b66085b26565838053637286b065b086505320321053b772b531a5b07380536572a3726072a1b0b3a0b2503250215053203210)) = box30328_14_gram82_run0 := by decide +kernel

private theorem box30328_14_gram82_run : box30328_14_gram81_left.bind (run row30328Orientation.signs 28 0x852082b680b66085b26565838053637286b065b086505320321053b772b531a5b07380536572a3726072a1b0b3a0b2503250215053203210) = box30328_14_gram82_run0 :=
  box30328_14_gram82_run0_eq

def box30328_14_gram82 : Tree 12 := .close 28 0x852082b680b66085b26565838053637286b065b086505320321053b772b531a5b07380536572a3726072a1b0b3a0b2503250215053203210
private theorem box30328_14_gram82_checked : box30328_14_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram81_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram82_run (by decide +kernel)

private def box30328_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram81_right.bind (run row30328Orientation.signs 26 0x86536372763265325320321063b8b3a0865031505320321053b772b531a580536572a3726372a1726072b3a0b250215053203210))).map Grid.toRows)
private def box30328_14_gram83_run0 : Option (Grid 12) := box30328_14_gram83_run0Rows.map Grid.ofRows
private theorem box30328_14_gram83_run0_eq : (box30328_14_gram81_right.bind (run row30328Orientation.signs 26 0x86536372763265325320321063b8b3a0865031505320321053b772b531a580536572a3726372a1726072b3a0b250215053203210)) = box30328_14_gram83_run0 := by decide +kernel

private theorem box30328_14_gram83_run : box30328_14_gram81_right.bind (run row30328Orientation.signs 26 0x86536372763265325320321063b8b3a0865031505320321053b772b531a580536572a3726372a1726072b3a0b250215053203210) = box30328_14_gram83_run0 :=
  box30328_14_gram83_run0_eq

def box30328_14_gram83 : Tree 12 := .close 26 0x86536372763265325320321063b8b3a0865031505320321053b772b531a580536572a3726372a1726072b3a0b250215053203210
private theorem box30328_14_gram83_checked : box30328_14_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram81_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram83_run (by decide +kernel)

def box30328_14_gram81 : Tree 12 := .split 81 0x53b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b3a2a372a072b052327072b5b2a5ba75 0 5 (102264373771161) box30328_14_gram82 box30328_14_gram83
private theorem box30328_14_gram81_checked : box30328_14_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram79_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram81_run box30328_14_gram81_left_eq box30328_14_gram81_right_eq box30328_14_gram82_checked box30328_14_gram83_checked

def box30328_14_gram79 : Tree 12 := .split 1 0x7120 5 7 (-184730199710416) box30328_14_gram80 box30328_14_gram81
private theorem box30328_14_gram79_checked : box30328_14_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram79_run box30328_14_gram79_left_eq box30328_14_gram79_right_eq box30328_14_gram80_checked box30328_14_gram81_checked

private def box30328_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram78_right.bind (run row30328Orientation.signs 24 0x763063b8b3a0865065206073b052b21063b8b073b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_14_gram84_run0 : Option (Grid 12) := box30328_14_gram84_run0Rows.map Grid.ofRows
private theorem box30328_14_gram84_run0_eq : (box30328_14_gram78_right.bind (run row30328Orientation.signs 24 0x763063b8b3a0865065206073b052b21063b8b073b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230)) = box30328_14_gram84_run0 := by decide +kernel

private theorem box30328_14_gram84_run : box30328_14_gram78_right.bind (run row30328Orientation.signs 24 0x763063b8b3a0865065206073b052b21063b8b073b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230) = box30328_14_gram84_run0 :=
  box30328_14_gram84_run0_eq

def box30328_14_gram84 : Tree 12 := .close 24 0x763063b8b3a0865065206073b052b21063b8b073b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230
private theorem box30328_14_gram84_checked : box30328_14_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram84_run (by decide +kernel)

def box30328_14_gram78 : Tree 12 := .split 2 0x31202150 0 7 (137029133327610) box30328_14_gram79 box30328_14_gram84
private theorem box30328_14_gram78_checked : box30328_14_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram70_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram78_run box30328_14_gram78_left_eq box30328_14_gram78_right_eq box30328_14_gram79_checked box30328_14_gram84_checked

def box30328_14_gram70 : Tree 12 := .split 4 0x3270b2a572a5ba75 0 5 (90676120585678) box30328_14_gram71 box30328_14_gram78
theorem box30328_14_gram70_checked : box30328_14_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram70_run box30328_14_gram70_left_eq box30328_14_gram70_right_eq box30328_14_gram71_checked box30328_14_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
