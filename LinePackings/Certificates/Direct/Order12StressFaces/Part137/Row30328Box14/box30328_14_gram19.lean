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
private def box30328_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram18_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_14_gram19_run0 : Option (Grid 12) := box30328_14_gram19_run0Rows.map Grid.ofRows
private theorem box30328_14_gram19_run0_eq : (box30328_14_gram18_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_14_gram19_run0 := by decide +kernel

private theorem box30328_14_gram19_run : box30328_14_gram18_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_14_gram19_run0 :=
  box30328_14_gram19_run0_eq

private def box30328_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram19_run0 0 0 0 7 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram19_left : Option (Grid 12) := box30328_14_gram19_leftRows.map Grid.ofRows
private theorem box30328_14_gram19_left_eq : splitChild? row30328Orientation.signs box30328_14_gram19_run0 0 0 0 7 (90676120585678) false = box30328_14_gram19_left := by decide +kernel

private def box30328_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram19_run0 0 0 0 7 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram19_right : Option (Grid 12) := box30328_14_gram19_rightRows.map Grid.ofRows
private theorem box30328_14_gram19_right_eq : splitChild? row30328Orientation.signs box30328_14_gram19_run0 0 0 0 7 (90676120585678) true = box30328_14_gram19_right := by decide +kernel

private theorem box30328_14_gram20_run : box30328_14_gram19_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram19_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram19_left

private def box30328_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram19_left 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram20_left : Option (Grid 12) := box30328_14_gram20_leftRows.map Grid.ofRows
private theorem box30328_14_gram20_left_eq : splitChild? row30328Orientation.signs box30328_14_gram19_left 0 0 5 7 (-184730199710416) false = box30328_14_gram20_left := by decide +kernel

private def box30328_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram19_left 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram20_right : Option (Grid 12) := box30328_14_gram20_rightRows.map Grid.ofRows
private theorem box30328_14_gram20_right_eq : splitChild? row30328Orientation.signs box30328_14_gram19_left 0 0 5 7 (-184730199710416) true = box30328_14_gram20_right := by decide +kernel

private def box30328_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram20_left.bind (run row30328Orientation.signs 12 0xa075a072a051a120721071a5a072712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram21_run0 : Option (Grid 12) := box30328_14_gram21_run0Rows.map Grid.ofRows
private theorem box30328_14_gram21_run0_eq : (box30328_14_gram20_left.bind (run row30328Orientation.signs 12 0xa075a072a051a120721071a5a072712072b5a1b5b2a5ba75)) = box30328_14_gram21_run0 := by decide +kernel

private theorem box30328_14_gram21_run : box30328_14_gram20_left.bind (run row30328Orientation.signs 12 0xa075a072a051a120721071a5a072712072b5a1b5b2a5ba75) = box30328_14_gram21_run0 :=
  box30328_14_gram21_run0_eq

def box30328_14_gram21 : Tree 12 := .close 12 0xa075a072a051a120721071a5a072712072b5a1b5b2a5ba75
private theorem box30328_14_gram21_checked : box30328_14_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram21_run (by decide +kernel)

private def box30328_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram20_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_14_gram22_run0 : Option (Grid 12) := box30328_14_gram22_run0Rows.map Grid.ofRows
private theorem box30328_14_gram22_run0_eq : (box30328_14_gram20_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075)) = box30328_14_gram22_run0 := by decide +kernel

private theorem box30328_14_gram22_run : box30328_14_gram20_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075) = box30328_14_gram22_run0 :=
  box30328_14_gram22_run0_eq

def box30328_14_gram22 : Tree 12 := .close 5 0x70b5b0a5ba75b075a075
private theorem box30328_14_gram22_checked : box30328_14_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram22_run (by decide +kernel)

def box30328_14_gram20 : Tree 12 := .split 0 0x0 5 7 (-184730199710416) box30328_14_gram21 box30328_14_gram22
private theorem box30328_14_gram20_checked : box30328_14_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram20_run box30328_14_gram20_left_eq box30328_14_gram20_right_eq box30328_14_gram21_checked box30328_14_gram22_checked

private def box30328_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram19_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_14_gram23_run0 : Option (Grid 12) := box30328_14_gram23_run0Rows.map Grid.ofRows
private theorem box30328_14_gram23_run0_eq : (box30328_14_gram19_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_14_gram23_run0 := by decide +kernel

private theorem box30328_14_gram23_run : box30328_14_gram19_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_14_gram23_run0 :=
  box30328_14_gram23_run0_eq

private def box30328_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram23_run0 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram23_left : Option (Grid 12) := box30328_14_gram23_leftRows.map Grid.ofRows
private theorem box30328_14_gram23_left_eq : splitChild? row30328Orientation.signs box30328_14_gram23_run0 0 0 5 7 (-184730199710416) false = box30328_14_gram23_left := by decide +kernel

private def box30328_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram23_run0 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram23_right : Option (Grid 12) := box30328_14_gram23_rightRows.map Grid.ofRows
private theorem box30328_14_gram23_right_eq : splitChild? row30328Orientation.signs box30328_14_gram23_run0 0 0 5 7 (-184730199710416) true = box30328_14_gram23_right := by decide +kernel

private def box30328_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram23_left.bind (run row30328Orientation.signs 12 0xb073b3a7a372a0723270721071a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram24_run0 : Option (Grid 12) := box30328_14_gram24_run0Rows.map Grid.ofRows
private theorem box30328_14_gram24_run0_eq : (box30328_14_gram23_left.bind (run row30328Orientation.signs 12 0xb073b3a7a372a0723270721071a5712072b5a1b5b2a5ba75)) = box30328_14_gram24_run0 := by decide +kernel

private theorem box30328_14_gram24_run : box30328_14_gram23_left.bind (run row30328Orientation.signs 12 0xb073b3a7a372a0723270721071a5712072b5a1b5b2a5ba75) = box30328_14_gram24_run0 :=
  box30328_14_gram24_run0_eq

private def box30328_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram24_run0 0 0 0 5 (79087867400195) false).map Grid.toRows)
private def box30328_14_gram24_left : Option (Grid 12) := box30328_14_gram24_leftRows.map Grid.ofRows
private theorem box30328_14_gram24_left_eq : splitChild? row30328Orientation.signs box30328_14_gram24_run0 0 0 0 5 (79087867400195) false = box30328_14_gram24_left := by decide +kernel

private def box30328_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram24_run0 0 0 0 5 (79087867400195) true).map Grid.toRows)
private def box30328_14_gram24_right : Option (Grid 12) := box30328_14_gram24_rightRows.map Grid.ofRows
private theorem box30328_14_gram24_right_eq : splitChild? row30328Orientation.signs box30328_14_gram24_run0 0 0 0 5 (79087867400195) true = box30328_14_gram24_right := by decide +kernel

private def box30328_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram24_left.bind (run row30328Orientation.signs 32 0x5320321053b7b350315053203120321053b731b771a5b352a1323250713053203120b210321053b731b7b073a372b3a032505320a37232505320321053b731b7b073b3a0a072b0523120b2107210b073b3a0b073a372a072b3a0327071207210b073a372a072b3a0327071207210b052a0512150))).map Grid.toRows)
private def box30328_14_gram25_run0 : Option (Grid 12) := box30328_14_gram25_run0Rows.map Grid.ofRows
private theorem box30328_14_gram25_run0_eq : (box30328_14_gram24_left.bind (run row30328Orientation.signs 32 0x5320321053b7b350315053203120321053b731b771a5b352a1323250713053203120b210321053b731b7b073a372b3a032505320a37232505320321053b731b7b073b3a0a072b0523120b2107210b073b3a0b073a372a072b3a0327071207210b073a372a072b3a0327071207210b052a0512150)) = box30328_14_gram25_run0 := by decide +kernel

private def box30328_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram25_run0.bind (run row30328Orientation.signs 26 0x5320321053b7b350315053203120321053b731b771a5b352a1323250713053203120b210321053b731b7b073a372b3a032505320))).map Grid.toRows)
private def box30328_14_gram25_run32 : Option (Grid 12) := box30328_14_gram25_run32Rows.map Grid.ofRows
private theorem box30328_14_gram25_run32_eq : (box30328_14_gram25_run0.bind (run row30328Orientation.signs 26 0x5320321053b7b350315053203120321053b731b771a5b352a1323250713053203120b210321053b731b7b073a372b3a032505320)) = box30328_14_gram25_run32 := by decide +kernel

private theorem box30328_14_gram25_run : box30328_14_gram24_left.bind (run row30328Orientation.signs 58 0x5320321053b7b350315053203120321053b731b771a5b352a1323250713053203120b210321053b731b7b073a372b3a032505320a37232505320321053b731b7b073b3a0a072b0523120b2107210b073b3a0b073a372a072b3a0327071207210b073a372a072b3a0327071207210b052a0512150) = box30328_14_gram25_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x5320321053b7b350315053203120321053b731b771a5b352a1323250713053203120b210321053b731b7b073a372b3a032505320a37232505320321053b731b7b073b3a0a072b0523120b2107210b073b3a0b073a372a072b3a0327071207210b073a372a072b3a0327071207210b052a0512150 box30328_14_gram25_run0_eq (box30328_14_gram25_run32_eq)

def box30328_14_gram25 : Tree 12 := .close 58 0x5320321053b7b350315053203120321053b731b771a5b352a1323250713053203120b210321053b731b7b073a372b3a032505320a37232505320321053b731b7b073b3a0a072b0523120b2107210b073b3a0b073a372a072b3a0327071207210b073a372a072b3a0327071207210b052a0512150
private theorem box30328_14_gram25_checked : box30328_14_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram25_run (by decide +kernel)

private def box30328_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram24_right.bind (run row30328Orientation.signs 32 0x64a963b8827680738753a6538653725343a24382a3726372617287626532a432423187b031508230213053203120321063b843b853b782b672b571a586538053a37263726352a13265b0b3708650b350b250315053203120321053b731b7b073805365b2b3a0b250713053203120321053b731b772b571a5b073a372a0726072a051a1b0b250325053207120b310321053b731b772b5b073b3a0b250712072b5b073a372a072b3a03270b25072b5b073a372a072b3a03270b2503120b21072b5b073b052b3a0b210b073a072b052b3a0b210b073a372b3a032707210b073a372a072b3a0327071207210b0524251a0512150))).map Grid.toRows)
private def box30328_14_gram26_run0 : Option (Grid 12) := box30328_14_gram26_run0Rows.map Grid.ofRows
private theorem box30328_14_gram26_run0_eq : (box30328_14_gram24_right.bind (run row30328Orientation.signs 32 0x64a963b8827680738753a6538653725343a24382a3726372617287626532a432423187b031508230213053203120321063b843b853b782b672b571a586538053a37263726352a13265b0b3708650b350b250315053203120321053b731b7b073805365b2b3a0b250713053203120321053b731b772b571a5b073a372a0726072a051a1b0b250325053207120b310321053b731b772b5b073b3a0b250712072b5b073a372a072b3a03270b25072b5b073a372a072b3a03270b2503120b21072b5b073b052b3a0b210b073a072b052b3a0b210b073a372b3a032707210b073a372a072b3a0327071207210b0524251a0512150)) = box30328_14_gram26_run0 := by decide +kernel

private def box30328_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram26_run0.bind (run row30328Orientation.signs 32 0x64a963b8827680738753a6538653725343a24382a3726372617287626532a432423187b031508230213053203120321063b843b853b782b672b571a586538053a37263726352a13265b0b3708650b350b250315053203120321053b731b7b073805365b2b3a0b250713053203120321053b731b772b571a5b073a372a0726072a051a1b0b250325053207120b310321053b731b772b5b073b3a0b250712072b5b073a372a072b3a03270b25072b5b073a372))).map Grid.toRows)
private def box30328_14_gram26_run32 : Option (Grid 12) := box30328_14_gram26_run32Rows.map Grid.ofRows
private theorem box30328_14_gram26_run32_eq : (box30328_14_gram26_run0.bind (run row30328Orientation.signs 32 0x64a963b8827680738753a6538653725343a24382a3726372617287626532a432423187b031508230213053203120321063b843b853b782b672b571a586538053a37263726352a13265b0b3708650b350b250315053203120321053b731b7b073805365b2b3a0b250713053203120321053b731b772b571a5b073a372a0726072a051a1b0b250325053207120b310321053b731b772b5b073b3a0b250712072b5b073a372a072b3a03270b25072b5b073a372)) = box30328_14_gram26_run32 := by decide +kernel

private def box30328_14_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram26_run32.bind (run row30328Orientation.signs 32 0x64a963b8827680738753a6538653725343a24382a3726372617287626532a432423187b031508230213053203120321063b843b853b782b672b571a586538053a37263726352a13265b0b3708650b350b250315053203120321053b731b7b073805365b2b3a0b250713053203120321053b7))).map Grid.toRows)
private def box30328_14_gram26_run64 : Option (Grid 12) := box30328_14_gram26_run64Rows.map Grid.ofRows
private theorem box30328_14_gram26_run64_eq : (box30328_14_gram26_run32.bind (run row30328Orientation.signs 32 0x64a963b8827680738753a6538653725343a24382a3726372617287626532a432423187b031508230213053203120321063b843b853b782b672b571a586538053a37263726352a13265b0b3708650b350b250315053203120321053b731b7b073805365b2b3a0b250713053203120321053b7)) = box30328_14_gram26_run64 := by decide +kernel

private def box30328_14_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram26_run64.bind (run row30328Orientation.signs 25 0x64a963b8827680738753a6538653725343a24382a3726372617287626532a432423187b031508230213053203120321063b8))).map Grid.toRows)
private def box30328_14_gram26_run96 : Option (Grid 12) := box30328_14_gram26_run96Rows.map Grid.ofRows
private theorem box30328_14_gram26_run96_eq : (box30328_14_gram26_run64.bind (run row30328Orientation.signs 25 0x64a963b8827680738753a6538653725343a24382a3726372617287626532a432423187b031508230213053203120321063b8)) = box30328_14_gram26_run96 := by decide +kernel

private theorem box30328_14_gram26_run : box30328_14_gram24_right.bind (run row30328Orientation.signs 121 0x64a963b8827680738753a6538653725343a24382a3726372617287626532a432423187b031508230213053203120321063b843b853b782b672b571a586538053a37263726352a13265b0b3708650b350b250315053203120321053b731b7b073805365b2b3a0b250713053203120321053b731b772b571a5b073a372a0726072a051a1b0b250325053207120b310321053b731b772b5b073b3a0b250712072b5b073a372a072b3a03270b25072b5b073a372a072b3a03270b2503120b21072b5b073b052b3a0b210b073a072b052b3a0b210b073a372b3a032707210b073a372a072b3a0327071207210b0524251a0512150) = box30328_14_gram26_run96 :=
  run_from_eq row30328Orientation.signs 32 89 0x64a963b8827680738753a6538653725343a24382a3726372617287626532a432423187b031508230213053203120321063b843b853b782b672b571a586538053a37263726352a13265b0b3708650b350b250315053203120321053b731b7b073805365b2b3a0b250713053203120321053b731b772b571a5b073a372a0726072a051a1b0b250325053207120b310321053b731b772b5b073b3a0b250712072b5b073a372a072b3a03270b25072b5b073a372a072b3a03270b2503120b21072b5b073b052b3a0b210b073a072b052b3a0b210b073a372b3a032707210b073a372a072b3a0327071207210b0524251a0512150 box30328_14_gram26_run0_eq (run_from_eq row30328Orientation.signs 32 57 0x64a963b8827680738753a6538653725343a24382a3726372617287626532a432423187b031508230213053203120321063b843b853b782b672b571a586538053a37263726352a13265b0b3708650b350b250315053203120321053b731b7b073805365b2b3a0b250713053203120321053b731b772b571a5b073a372a0726072a051a1b0b250325053207120b310321053b731b772b5b073b3a0b250712072b5b073a372a072b3a03270b25072b5b073a372 box30328_14_gram26_run32_eq (run_from_eq row30328Orientation.signs 32 25 0x64a963b8827680738753a6538653725343a24382a3726372617287626532a432423187b031508230213053203120321063b843b853b782b672b571a586538053a37263726352a13265b0b3708650b350b250315053203120321053b731b7b073805365b2b3a0b250713053203120321053b7 box30328_14_gram26_run64_eq (box30328_14_gram26_run96_eq)))

private def box30328_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram26_run96 0 0 5 7 (-195644426075463) false).map Grid.toRows)
private def box30328_14_gram26_left : Option (Grid 12) := box30328_14_gram26_leftRows.map Grid.ofRows
private theorem box30328_14_gram26_left_eq : splitChild? row30328Orientation.signs box30328_14_gram26_run96 0 0 5 7 (-195644426075463) false = box30328_14_gram26_left := by decide +kernel

private def box30328_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram26_run96 0 0 5 7 (-195644426075463) true).map Grid.toRows)
private def box30328_14_gram26_right : Option (Grid 12) := box30328_14_gram26_rightRows.map Grid.ofRows
private theorem box30328_14_gram26_right_eq : splitChild? row30328Orientation.signs box30328_14_gram26_run96 0 0 5 7 (-195644426075463) true = box30328_14_gram26_right := by decide +kernel

private def box30328_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram26_left.bind (run row30328Orientation.signs 3 0x643131203210))).map Grid.toRows)
private def box30328_14_gram27_run0 : Option (Grid 12) := box30328_14_gram27_run0Rows.map Grid.ofRows
private theorem box30328_14_gram27_run0_eq : (box30328_14_gram26_left.bind (run row30328Orientation.signs 3 0x643131203210)) = box30328_14_gram27_run0 := by decide +kernel

private theorem box30328_14_gram27_run : box30328_14_gram26_left.bind (run row30328Orientation.signs 3 0x643131203210) = box30328_14_gram27_run0 :=
  box30328_14_gram27_run0_eq

def box30328_14_gram27 : Tree 12 := .close 3 0x643131203210
private theorem box30328_14_gram27_checked : box30328_14_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram27_run (by decide +kernel)

private def box30328_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram26_right.bind (run row30328Orientation.signs 2 0x87508520))).map Grid.toRows)
private def box30328_14_gram28_run0 : Option (Grid 12) := box30328_14_gram28_run0Rows.map Grid.ofRows
private theorem box30328_14_gram28_run0_eq : (box30328_14_gram26_right.bind (run row30328Orientation.signs 2 0x87508520)) = box30328_14_gram28_run0 := by decide +kernel

private theorem box30328_14_gram28_run : box30328_14_gram26_right.bind (run row30328Orientation.signs 2 0x87508520) = box30328_14_gram28_run0 :=
  box30328_14_gram28_run0_eq

def box30328_14_gram28 : Tree 12 := .close 2 0x87508520
private theorem box30328_14_gram28_checked : box30328_14_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram28_run (by decide +kernel)

def box30328_14_gram26 : Tree 12 := .split 121 0x64a963b8827680738753a6538653725343a24382a3726372617287626532a432423187b031508230213053203120321063b843b853b782b672b571a586538053a37263726352a13265b0b3708650b350b250315053203120321053b731b7b073805365b2b3a0b250713053203120321053b731b772b571a5b073a372a0726072a051a1b0b250325053207120b310321053b731b772b5b073b3a0b250712072b5b073a372a072b3a03270b25072b5b073a372a072b3a03270b2503120b21072b5b073b052b3a0b210b073a072b052b3a0b210b073a372b3a032707210b073a372a072b3a0327071207210b0524251a0512150 5 7 (-195644426075463) box30328_14_gram27 box30328_14_gram28
private theorem box30328_14_gram26_checked : box30328_14_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram26_run box30328_14_gram26_left_eq box30328_14_gram26_right_eq box30328_14_gram27_checked box30328_14_gram28_checked

def box30328_14_gram24 : Tree 12 := .split 12 0xb073b3a7a372a0723270721071a5712072b5a1b5b2a5ba75 0 5 (79087867400195) box30328_14_gram25 box30328_14_gram26
private theorem box30328_14_gram24_checked : box30328_14_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram24_run box30328_14_gram24_left_eq box30328_14_gram24_right_eq box30328_14_gram25_checked box30328_14_gram26_checked

private def box30328_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram23_right.bind (run row30328Orientation.signs 26 0x70b5b075b073b3a0a372a072b052a0513270721072b5b210a1b7b073b3a2a37232707120721071a5b052712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram29_run0 : Option (Grid 12) := box30328_14_gram29_run0Rows.map Grid.ofRows
private theorem box30328_14_gram29_run0_eq : (box30328_14_gram23_right.bind (run row30328Orientation.signs 26 0x70b5b075b073b3a0a372a072b052a0513270721072b5b210a1b7b073b3a2a37232707120721071a5b052712072b5a1b5b2a5ba75)) = box30328_14_gram29_run0 := by decide +kernel

private theorem box30328_14_gram29_run : box30328_14_gram23_right.bind (run row30328Orientation.signs 26 0x70b5b075b073b3a0a372a072b052a0513270721072b5b210a1b7b073b3a2a37232707120721071a5b052712072b5a1b5b2a5ba75) = box30328_14_gram29_run0 :=
  box30328_14_gram29_run0_eq

def box30328_14_gram29 : Tree 12 := .close 26 0x70b5b075b073b3a0a372a072b052a0513270721072b5b210a1b7b073b3a2a37232707120721071a5b052712072b5a1b5b2a5ba75
private theorem box30328_14_gram29_checked : box30328_14_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram29_run (by decide +kernel)

def box30328_14_gram23 : Tree 12 := .split 2 0x80737230 5 7 (-184730199710416) box30328_14_gram24 box30328_14_gram29
private theorem box30328_14_gram23_checked : box30328_14_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram23_run box30328_14_gram23_left_eq box30328_14_gram23_right_eq box30328_14_gram24_checked box30328_14_gram29_checked

def box30328_14_gram19 : Tree 12 := .split 3 0xb052a0512150 0 7 (90676120585678) box30328_14_gram20 box30328_14_gram23
theorem box30328_14_gram19_checked : box30328_14_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram19_run box30328_14_gram19_left_eq box30328_14_gram19_right_eq box30328_14_gram20_checked box30328_14_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
