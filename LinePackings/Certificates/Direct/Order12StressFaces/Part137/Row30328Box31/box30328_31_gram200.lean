module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram199_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_31_gram200_run0 : Option (Grid 12) := box30328_31_gram200_run0Rows.map Grid.ofRows
private theorem box30328_31_gram200_run0_eq : (box30328_31_gram199_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_31_gram200_run0 := by decide +kernel

private theorem box30328_31_gram200_run : box30328_31_gram199_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_31_gram200_run0 :=
  box30328_31_gram200_run0_eq

private def box30328_31_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram200_run0 0 0 0 5 (97653386698533) false).map Grid.toRows)
private def box30328_31_gram200_left : Option (Grid 12) := box30328_31_gram200_leftRows.map Grid.ofRows
private theorem box30328_31_gram200_left_eq : splitChild? row30328Orientation.signs box30328_31_gram200_run0 0 0 0 5 (97653386698533) false = box30328_31_gram200_left := by decide +kernel

private def box30328_31_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram200_run0 0 0 0 5 (97653386698533) true).map Grid.toRows)
private def box30328_31_gram200_right : Option (Grid 12) := box30328_31_gram200_rightRows.map Grid.ofRows
private theorem box30328_31_gram200_right_eq : splitChild? row30328Orientation.signs box30328_31_gram200_run0 0 0 0 5 (97653386698533) true = box30328_31_gram200_right := by decide +kernel

private def box30328_31_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram200_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_31_gram201_run0 : Option (Grid 12) := box30328_31_gram201_run0Rows.map Grid.ofRows
private theorem box30328_31_gram201_run0_eq : (box30328_31_gram200_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_31_gram201_run0 := by decide +kernel

private theorem box30328_31_gram201_run : box30328_31_gram200_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_31_gram201_run0 :=
  box30328_31_gram201_run0_eq

private def box30328_31_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram201_run0 0 0 0 7 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram201_left : Option (Grid 12) := box30328_31_gram201_leftRows.map Grid.ofRows
private theorem box30328_31_gram201_left_eq : splitChild? row30328Orientation.signs box30328_31_gram201_run0 0 0 0 7 (142471575078895) false = box30328_31_gram201_left := by decide +kernel

private def box30328_31_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram201_run0 0 0 0 7 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram201_right : Option (Grid 12) := box30328_31_gram201_rightRows.map Grid.ofRows
private theorem box30328_31_gram201_right_eq : splitChild? row30328Orientation.signs box30328_31_gram201_run0 0 0 0 7 (142471575078895) true = box30328_31_gram201_right := by decide +kernel

private theorem box30328_31_gram202_run : box30328_31_gram201_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram201_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram201_left

private def box30328_31_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram201_left 0 0 5 7 (-190008291879914) false).map Grid.toRows)
private def box30328_31_gram202_left : Option (Grid 12) := box30328_31_gram202_leftRows.map Grid.ofRows
private theorem box30328_31_gram202_left_eq : splitChild? row30328Orientation.signs box30328_31_gram201_left 0 0 5 7 (-190008291879914) false = box30328_31_gram202_left := by decide +kernel

private def box30328_31_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram201_left 0 0 5 7 (-190008291879914) true).map Grid.toRows)
private def box30328_31_gram202_right : Option (Grid 12) := box30328_31_gram202_rightRows.map Grid.ofRows
private theorem box30328_31_gram202_right_eq : splitChild? row30328Orientation.signs box30328_31_gram201_left 0 0 5 7 (-190008291879914) true = box30328_31_gram202_right := by decide +kernel

private def box30328_31_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram202_left.bind (run row30328Orientation.signs 32 0x7630632032766073726076206320607360726320607363727620632072b56073637232a0b21063b886b086538053a37232a0532063b88653a3726372a072607232708650632072b5b052605265b05320b21053b7b073b3a0b073b3a26572a372a0726072b052327072b5b2a5ba75b275))).map Grid.toRows)
private def box30328_31_gram203_run0 : Option (Grid 12) := box30328_31_gram203_run0Rows.map Grid.ofRows
private theorem box30328_31_gram203_run0_eq : (box30328_31_gram202_left.bind (run row30328Orientation.signs 32 0x7630632032766073726076206320607360726320607363727620632072b56073637232a0b21063b886b086538053a37232a0532063b88653a3726372a072607232708650632072b5b052605265b05320b21053b7b073b3a0b073b3a26572a372a0726072b052327072b5b2a5ba75b275)) = box30328_31_gram203_run0 := by decide +kernel

private def box30328_31_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram203_run0.bind (run row30328Orientation.signs 24 0x7630632032766073726076206320607360726320607363727620632072b56073637232a0b21063b886b086538053a372))).map Grid.toRows)
private def box30328_31_gram203_run32 : Option (Grid 12) := box30328_31_gram203_run32Rows.map Grid.ofRows
private theorem box30328_31_gram203_run32_eq : (box30328_31_gram203_run0.bind (run row30328Orientation.signs 24 0x7630632032766073726076206320607360726320607363727620632072b56073637232a0b21063b886b086538053a372)) = box30328_31_gram203_run32 := by decide +kernel

private theorem box30328_31_gram203_run : box30328_31_gram202_left.bind (run row30328Orientation.signs 56 0x7630632032766073726076206320607360726320607363727620632072b56073637232a0b21063b886b086538053a37232a0532063b88653a3726372a072607232708650632072b5b052605265b05320b21053b7b073b3a0b073b3a26572a372a0726072b052327072b5b2a5ba75b275) = box30328_31_gram203_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x7630632032766073726076206320607360726320607363727620632072b56073637232a0b21063b886b086538053a37232a0532063b88653a3726372a072607232708650632072b5b052605265b05320b21053b7b073b3a0b073b3a26572a372a0726072b052327072b5b2a5ba75b275 box30328_31_gram203_run0_eq (box30328_31_gram203_run32_eq)

def box30328_31_gram203 : Tree 12 := .close 56 0x7630632032766073726076206320607360726320607363727620632072b56073637232a0b21063b886b086538053a37232a0532063b88653a3726372a072607232708650632072b5b052605265b05320b21053b7b073b3a0b073b3a26572a372a0726072b052327072b5b2a5ba75b275
private theorem box30328_31_gram203_checked : box30328_31_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram202_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram203_run (by decide +kernel)

private def box30328_31_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram202_right.bind (run row30328Orientation.signs 6 0xb3a7a3723270b2a7b2a5ba75))).map Grid.toRows)
private def box30328_31_gram204_run0 : Option (Grid 12) := box30328_31_gram204_run0Rows.map Grid.ofRows
private theorem box30328_31_gram204_run0_eq : (box30328_31_gram202_right.bind (run row30328Orientation.signs 6 0xb3a7a3723270b2a7b2a5ba75)) = box30328_31_gram204_run0 := by decide +kernel

private theorem box30328_31_gram204_run : box30328_31_gram202_right.bind (run row30328Orientation.signs 6 0xb3a7a3723270b2a7b2a5ba75) = box30328_31_gram204_run0 :=
  box30328_31_gram204_run0_eq

private def box30328_31_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram204_run0 0 0 0 5 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram204_left : Option (Grid 12) := box30328_31_gram204_leftRows.map Grid.ofRows
private theorem box30328_31_gram204_left_eq : splitChild? row30328Orientation.signs box30328_31_gram204_run0 0 0 0 5 (86448839603442) false = box30328_31_gram204_left := by decide +kernel

private def box30328_31_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram204_run0 0 0 0 5 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram204_right : Option (Grid 12) := box30328_31_gram204_rightRows.map Grid.ofRows
private theorem box30328_31_gram204_right_eq : splitChild? row30328Orientation.signs box30328_31_gram204_run0 0 0 0 5 (86448839603442) true = box30328_31_gram204_right := by decide +kernel

private def box30328_31_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram204_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_31_gram205_run0 : Option (Grid 12) := box30328_31_gram205_run0Rows.map Grid.ofRows
private theorem box30328_31_gram205_run0_eq : (box30328_31_gram204_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_31_gram205_run0 := by decide +kernel

private theorem box30328_31_gram205_run : box30328_31_gram204_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_31_gram205_run0 :=
  box30328_31_gram205_run0_eq

private def box30328_31_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram205_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram205_left : Option (Grid 12) := box30328_31_gram205_leftRows.map Grid.ofRows
private theorem box30328_31_gram205_left_eq : splitChild? row30328Orientation.signs box30328_31_gram205_run0 0 0 0 7 (131267027983804) false = box30328_31_gram205_left := by decide +kernel

private def box30328_31_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram205_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram205_right : Option (Grid 12) := box30328_31_gram205_rightRows.map Grid.ofRows
private theorem box30328_31_gram205_right_eq : splitChild? row30328Orientation.signs box30328_31_gram205_run0 0 0 0 7 (131267027983804) true = box30328_31_gram205_right := by decide +kernel

private def box30328_31_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram205_left.bind (run row30328Orientation.signs 21 0x735075305320321031505320312053b731b771a5b3a032a0a120b0a5b073b3a2a372a072327072507120))).map Grid.toRows)
private def box30328_31_gram206_run0 : Option (Grid 12) := box30328_31_gram206_run0Rows.map Grid.ofRows
private theorem box30328_31_gram206_run0_eq : (box30328_31_gram205_left.bind (run row30328Orientation.signs 21 0x735075305320321031505320312053b731b771a5b3a032a0a120b0a5b073b3a2a372a072327072507120)) = box30328_31_gram206_run0 := by decide +kernel

private theorem box30328_31_gram206_run : box30328_31_gram205_left.bind (run row30328Orientation.signs 21 0x735075305320321031505320312053b731b771a5b3a032a0a120b0a5b073b3a2a372a072327072507120) = box30328_31_gram206_run0 :=
  box30328_31_gram206_run0_eq

def box30328_31_gram206 : Tree 12 := .close 21 0x735075305320321031505320312053b731b771a5b3a032a0a120b0a5b073b3a2a372a072327072507120
private theorem box30328_31_gram206_checked : box30328_31_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram205_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram206_run (by decide +kernel)

private def box30328_31_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram205_right.bind (run row30328Orientation.signs 32 0x50866583805363726072605276b186b065b072a0865032505320321053b731b771a5b07380536172a07260726152b05265b0b3a0b2a072a05320a1207120312053b7b3a7b2a7b0a5b073a073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_31_gram207_run0 : Option (Grid 12) := box30328_31_gram207_run0Rows.map Grid.ofRows
private theorem box30328_31_gram207_run0_eq : (box30328_31_gram205_right.bind (run row30328Orientation.signs 32 0x50866583805363726072605276b186b065b072a0865032505320321053b731b771a5b07380536172a07260726152b05265b0b3a0b2a072a05320a1207120312053b7b3a7b2a7b0a5b073a073b3a26572a372a0726072327072507230)) = box30328_31_gram207_run0 := by decide +kernel

private def box30328_31_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram207_run0.bind (run row30328Orientation.signs 14 0x50866583805363726072605276b186b065b072a08650325053203210))).map Grid.toRows)
private def box30328_31_gram207_run32 : Option (Grid 12) := box30328_31_gram207_run32Rows.map Grid.ofRows
private theorem box30328_31_gram207_run32_eq : (box30328_31_gram207_run0.bind (run row30328Orientation.signs 14 0x50866583805363726072605276b186b065b072a08650325053203210)) = box30328_31_gram207_run32 := by decide +kernel

private theorem box30328_31_gram207_run : box30328_31_gram205_right.bind (run row30328Orientation.signs 46 0x50866583805363726072605276b186b065b072a0865032505320321053b731b771a5b07380536172a07260726152b05265b0b3a0b2a072a05320a1207120312053b7b3a7b2a7b0a5b073a073b3a26572a372a0726072327072507230) = box30328_31_gram207_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x50866583805363726072605276b186b065b072a0865032505320321053b731b771a5b07380536172a07260726152b05265b0b3a0b2a072a05320a1207120312053b7b3a7b2a7b0a5b073a073b3a26572a372a0726072327072507230 box30328_31_gram207_run0_eq (box30328_31_gram207_run32_eq)

def box30328_31_gram207 : Tree 12 := .close 46 0x50866583805363726072605276b186b065b072a0865032505320321053b731b771a5b07380536172a07260726152b05265b0b3a0b2a072a05320a1207120312053b7b3a7b2a7b0a5b073a073b3a26572a372a0726072327072507230
private theorem box30328_31_gram207_checked : box30328_31_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram205_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram207_run (by decide +kernel)

def box30328_31_gram205 : Tree 12 := .split 1 0x2150 0 7 (131267027983804) box30328_31_gram206 box30328_31_gram207
private theorem box30328_31_gram205_checked : box30328_31_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram204_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram205_run box30328_31_gram205_left_eq box30328_31_gram205_right_eq box30328_31_gram206_checked box30328_31_gram207_checked

private def box30328_31_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram204_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_31_gram208_run0 : Option (Grid 12) := box30328_31_gram208_run0Rows.map Grid.ofRows
private theorem box30328_31_gram208_run0_eq : (box30328_31_gram204_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_31_gram208_run0 := by decide +kernel

private theorem box30328_31_gram208_run : box30328_31_gram204_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_31_gram208_run0 :=
  box30328_31_gram208_run0_eq

private def box30328_31_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram208_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram208_left : Option (Grid 12) := box30328_31_gram208_leftRows.map Grid.ofRows
private theorem box30328_31_gram208_left_eq : splitChild? row30328Orientation.signs box30328_31_gram208_run0 0 0 0 7 (131267027983804) false = box30328_31_gram208_left := by decide +kernel

private def box30328_31_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram208_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram208_right : Option (Grid 12) := box30328_31_gram208_rightRows.map Grid.ofRows
private theorem box30328_31_gram208_right_eq : splitChild? row30328Orientation.signs box30328_31_gram208_run0 0 0 0 7 (131267027983804) true = box30328_31_gram208_right := by decide +kernel

private def box30328_31_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram208_left.bind (run row30328Orientation.signs 32 0x763063206073607276326370321063b872b531a5a37286b0b3a08650b25053203120321053b731b772b5b07380536072b05265b0b3a072a05320b210321053b731b771a5b073a372a0726072b3a072a032a0a12071203120b073a372a07232707250))).map Grid.toRows)
private def box30328_31_gram209_run0 : Option (Grid 12) := box30328_31_gram209_run0Rows.map Grid.ofRows
private theorem box30328_31_gram209_run0_eq : (box30328_31_gram208_left.bind (run row30328Orientation.signs 32 0x763063206073607276326370321063b872b531a5a37286b0b3a08650b25053203120321053b731b772b5b07380536072b05265b0b3a072a05320b210321053b731b771a5b073a372a0726072b3a072a032a0a12071203120b073a372a07232707250)) = box30328_31_gram209_run0 := by decide +kernel

private def box30328_31_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram209_run0.bind (run row30328Orientation.signs 17 0x763063206073607276326370321063b872b531a5a37286b0b3a08650b25053203120))).map Grid.toRows)
private def box30328_31_gram209_run32 : Option (Grid 12) := box30328_31_gram209_run32Rows.map Grid.ofRows
private theorem box30328_31_gram209_run32_eq : (box30328_31_gram209_run0.bind (run row30328Orientation.signs 17 0x763063206073607276326370321063b872b531a5a37286b0b3a08650b25053203120)) = box30328_31_gram209_run32 := by decide +kernel

private theorem box30328_31_gram209_run : box30328_31_gram208_left.bind (run row30328Orientation.signs 49 0x763063206073607276326370321063b872b531a5a37286b0b3a08650b25053203120321053b731b772b5b07380536072b05265b0b3a072a05320b210321053b731b771a5b073a372a0726072b3a072a032a0a12071203120b073a372a07232707250) = box30328_31_gram209_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x763063206073607276326370321063b872b531a5a37286b0b3a08650b25053203120321053b731b772b5b07380536072b05265b0b3a072a05320b210321053b731b771a5b073a372a0726072b3a072a032a0a12071203120b073a372a07232707250 box30328_31_gram209_run0_eq (box30328_31_gram209_run32_eq)

def box30328_31_gram209 : Tree 12 := .close 49 0x763063206073607276326370321063b872b531a5a37286b0b3a08650b25053203120321053b731b772b5b07380536072b05265b0b3a072a05320b210321053b731b771a5b073a372a0726072b3a072a032a0a12071203120b073a372a07232707250
private theorem box30328_31_gram209_checked : box30328_31_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram208_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram209_run (by decide +kernel)

private def box30328_31_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram208_right.bind (run row30328Orientation.signs 30 0x7632321063b88653315063b853b731b771a565b065a0b3a0637086505320a12071203120b073a0738073b3a26572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_31_gram210_run0 : Option (Grid 12) := box30328_31_gram210_run0Rows.map Grid.ofRows
private theorem box30328_31_gram210_run0_eq : (box30328_31_gram208_right.bind (run row30328Orientation.signs 30 0x7632321063b88653315063b853b731b771a565b065a0b3a0637086505320a12071203120b073a0738073b3a26572a3726372a0726072327072507230)) = box30328_31_gram210_run0 := by decide +kernel

private theorem box30328_31_gram210_run : box30328_31_gram208_right.bind (run row30328Orientation.signs 30 0x7632321063b88653315063b853b731b771a565b065a0b3a0637086505320a12071203120b073a0738073b3a26572a3726372a0726072327072507230) = box30328_31_gram210_run0 :=
  box30328_31_gram210_run0_eq

def box30328_31_gram210 : Tree 12 := .close 30 0x7632321063b88653315063b853b731b771a565b065a0b3a0637086505320a12071203120b073a0738073b3a26572a3726372a0726072327072507230
private theorem box30328_31_gram210_checked : box30328_31_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram208_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram210_run (by decide +kernel)

def box30328_31_gram208 : Tree 12 := .split 2 0xb0522150 0 7 (131267027983804) box30328_31_gram209 box30328_31_gram210
private theorem box30328_31_gram208_checked : box30328_31_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram204_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram208_run box30328_31_gram208_left_eq box30328_31_gram208_right_eq box30328_31_gram209_checked box30328_31_gram210_checked

def box30328_31_gram204 : Tree 12 := .split 6 0xb3a7a3723270b2a7b2a5ba75 0 5 (86448839603442) box30328_31_gram205 box30328_31_gram208
private theorem box30328_31_gram204_checked : box30328_31_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram202_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram204_run box30328_31_gram204_left_eq box30328_31_gram204_right_eq box30328_31_gram205_checked box30328_31_gram208_checked

def box30328_31_gram202 : Tree 12 := .split 0 0x0 5 7 (-190008291879914) box30328_31_gram203 box30328_31_gram204
private theorem box30328_31_gram202_checked : box30328_31_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram201_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram202_run box30328_31_gram202_left_eq box30328_31_gram202_right_eq box30328_31_gram203_checked box30328_31_gram204_checked

private def box30328_31_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram201_right.bind (run row30328Orientation.signs 32 0x763063b860738653b3a0652063b853b7607386537562b052605265b0b3a0b21063b853b7b073b3a063a08650b073b3a2b0526052b2a7a0738073a6726572a37263725372a07232707230))).map Grid.toRows)
private def box30328_31_gram211_run0 : Option (Grid 12) := box30328_31_gram211_run0Rows.map Grid.ofRows
private theorem box30328_31_gram211_run0_eq : (box30328_31_gram201_right.bind (run row30328Orientation.signs 32 0x763063b860738653b3a0652063b853b7607386537562b052605265b0b3a0b21063b853b7b073b3a063a08650b073b3a2b0526052b2a7a0738073a6726572a37263725372a07232707230)) = box30328_31_gram211_run0 := by decide +kernel

private def box30328_31_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram211_run0.bind (run row30328Orientation.signs 5 0x763063b860738653b3a0))).map Grid.toRows)
private def box30328_31_gram211_run32 : Option (Grid 12) := box30328_31_gram211_run32Rows.map Grid.ofRows
private theorem box30328_31_gram211_run32_eq : (box30328_31_gram211_run0.bind (run row30328Orientation.signs 5 0x763063b860738653b3a0)) = box30328_31_gram211_run32 := by decide +kernel

private theorem box30328_31_gram211_run : box30328_31_gram201_right.bind (run row30328Orientation.signs 37 0x763063b860738653b3a0652063b853b7607386537562b052605265b0b3a0b21063b853b7b073b3a063a08650b073b3a2b0526052b2a7a0738073a6726572a37263725372a07232707230) = box30328_31_gram211_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x763063b860738653b3a0652063b853b7607386537562b052605265b0b3a0b21063b853b7b073b3a063a08650b073b3a2b0526052b2a7a0738073a6726572a37263725372a07232707230 box30328_31_gram211_run0_eq (box30328_31_gram211_run32_eq)

def box30328_31_gram211 : Tree 12 := .close 37 0x763063b860738653b3a0652063b853b7607386537562b052605265b0b3a0b21063b853b7b073b3a063a08650b073b3a2b0526052b2a7a0738073a6726572a37263725372a07232707230
private theorem box30328_31_gram211_checked : box30328_31_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram201_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram211_run (by decide +kernel)

def box30328_31_gram201 : Tree 12 := .split 1 0x2150 0 7 (142471575078895) box30328_31_gram202 box30328_31_gram211
private theorem box30328_31_gram201_checked : box30328_31_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram200_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram201_run box30328_31_gram201_left_eq box30328_31_gram201_right_eq box30328_31_gram202_checked box30328_31_gram211_checked

private theorem box30328_31_gram212_run : box30328_31_gram200_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram200_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram200_right

private def box30328_31_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram200_right 0 0 0 7 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram212_left : Option (Grid 12) := box30328_31_gram212_leftRows.map Grid.ofRows
private theorem box30328_31_gram212_left_eq : splitChild? row30328Orientation.signs box30328_31_gram200_right 0 0 0 7 (142471575078895) false = box30328_31_gram212_left := by decide +kernel

private def box30328_31_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram200_right 0 0 0 7 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram212_right : Option (Grid 12) := box30328_31_gram212_rightRows.map Grid.ofRows
private theorem box30328_31_gram212_right_eq : splitChild? row30328Orientation.signs box30328_31_gram200_right 0 0 0 7 (142471575078895) true = box30328_31_gram212_right := by decide +kernel

private def box30328_31_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram212_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_31_gram213_run0 : Option (Grid 12) := box30328_31_gram213_run0Rows.map Grid.ofRows
private theorem box30328_31_gram213_run0_eq : (box30328_31_gram212_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_31_gram213_run0 := by decide +kernel

private theorem box30328_31_gram213_run : box30328_31_gram212_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_31_gram213_run0 :=
  box30328_31_gram213_run0_eq

private def box30328_31_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram213_run0 0 0 5 7 (-190008291879914) false).map Grid.toRows)
private def box30328_31_gram213_left : Option (Grid 12) := box30328_31_gram213_leftRows.map Grid.ofRows
private theorem box30328_31_gram213_left_eq : splitChild? row30328Orientation.signs box30328_31_gram213_run0 0 0 5 7 (-190008291879914) false = box30328_31_gram213_left := by decide +kernel

private def box30328_31_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram213_run0 0 0 5 7 (-190008291879914) true).map Grid.toRows)
private def box30328_31_gram213_right : Option (Grid 12) := box30328_31_gram213_rightRows.map Grid.ofRows
private theorem box30328_31_gram213_right_eq : splitChild? row30328Orientation.signs box30328_31_gram213_run0 0 0 5 7 (-190008291879914) true = box30328_31_gram213_right := by decide +kernel

private def box30328_31_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram213_left.bind (run row30328Orientation.signs 32 0x207672b5b265607370637630652063b86073865363707630652063b86073865363b8865365b063b853b7b0735372b3a063708650b073a372a072b05260523270b3a772b5b2a5ba75b2756572a3727250))).map Grid.toRows)
private def box30328_31_gram214_run0 : Option (Grid 12) := box30328_31_gram214_run0Rows.map Grid.ofRows
private theorem box30328_31_gram214_run0_eq : (box30328_31_gram213_left.bind (run row30328Orientation.signs 32 0x207672b5b265607370637630652063b86073865363707630652063b86073865363b8865365b063b853b7b0735372b3a063708650b073a372a072b05260523270b3a772b5b2a5ba75b2756572a3727250)) = box30328_31_gram214_run0 := by decide +kernel

private def box30328_31_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram214_run0.bind (run row30328Orientation.signs 8 0x207672b5b265607370637630652063b8))).map Grid.toRows)
private def box30328_31_gram214_run32 : Option (Grid 12) := box30328_31_gram214_run32Rows.map Grid.ofRows
private theorem box30328_31_gram214_run32_eq : (box30328_31_gram214_run0.bind (run row30328Orientation.signs 8 0x207672b5b265607370637630652063b8)) = box30328_31_gram214_run32 := by decide +kernel

private theorem box30328_31_gram214_run : box30328_31_gram213_left.bind (run row30328Orientation.signs 40 0x207672b5b265607370637630652063b86073865363707630652063b86073865363b8865365b063b853b7b0735372b3a063708650b073a372a072b05260523270b3a772b5b2a5ba75b2756572a3727250) = box30328_31_gram214_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x207672b5b265607370637630652063b86073865363707630652063b86073865363b8865365b063b853b7b0735372b3a063708650b073a372a072b05260523270b3a772b5b2a5ba75b2756572a3727250 box30328_31_gram214_run0_eq (box30328_31_gram214_run32_eq)

def box30328_31_gram214 : Tree 12 := .close 40 0x207672b5b265607370637630652063b86073865363707630652063b86073865363b8865365b063b853b7b0735372b3a063708650b073a372a072b05260523270b3a772b5b2a5ba75b2756572a3727250
private theorem box30328_31_gram214_checked : box30328_31_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram213_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram214_run (by decide +kernel)

private def box30328_31_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram213_right.bind (run row30328Orientation.signs 4 0xb2a7b2a5b0a5ba75))).map Grid.toRows)
private def box30328_31_gram215_run0 : Option (Grid 12) := box30328_31_gram215_run0Rows.map Grid.ofRows
private theorem box30328_31_gram215_run0_eq : (box30328_31_gram213_right.bind (run row30328Orientation.signs 4 0xb2a7b2a5b0a5ba75)) = box30328_31_gram215_run0 := by decide +kernel

private theorem box30328_31_gram215_run : box30328_31_gram213_right.bind (run row30328Orientation.signs 4 0xb2a7b2a5b0a5ba75) = box30328_31_gram215_run0 :=
  box30328_31_gram215_run0_eq

private def box30328_31_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram215_run0 0 0 0 5 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram215_left : Option (Grid 12) := box30328_31_gram215_leftRows.map Grid.ofRows
private theorem box30328_31_gram215_left_eq : splitChild? row30328Orientation.signs box30328_31_gram215_run0 0 0 0 5 (108857933793623) false = box30328_31_gram215_left := by decide +kernel

private def box30328_31_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram215_run0 0 0 0 5 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram215_right : Option (Grid 12) := box30328_31_gram215_rightRows.map Grid.ofRows
private theorem box30328_31_gram215_right_eq : splitChild? row30328Orientation.signs box30328_31_gram215_run0 0 0 0 5 (108857933793623) true = box30328_31_gram215_right := by decide +kernel

private def box30328_31_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram215_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_31_gram216_run0 : Option (Grid 12) := box30328_31_gram216_run0Rows.map Grid.ofRows
private theorem box30328_31_gram216_run0_eq : (box30328_31_gram215_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_31_gram216_run0 := by decide +kernel

private theorem box30328_31_gram216_run : box30328_31_gram215_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_31_gram216_run0 :=
  box30328_31_gram216_run0_eq

private def box30328_31_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram216_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram216_left : Option (Grid 12) := box30328_31_gram216_leftRows.map Grid.ofRows
private theorem box30328_31_gram216_left_eq : splitChild? row30328Orientation.signs box30328_31_gram216_run0 0 0 0 7 (131267027983804) false = box30328_31_gram216_left := by decide +kernel

private def box30328_31_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram216_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram216_right : Option (Grid 12) := box30328_31_gram216_rightRows.map Grid.ofRows
private theorem box30328_31_gram216_right_eq : splitChild? row30328Orientation.signs box30328_31_gram216_run0 0 0 0 7 (131267027983804) true = box30328_31_gram216_right := by decide +kernel

private def box30328_31_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram216_left.bind (run row30328Orientation.signs 32 0x856363727632653265205320321063b872b586b08650b25031505320321053b731a5b0738053a372607265b0b3705320321053b731b772b5b0736072b052b3a071203120b21071a5b073a372a072b3a072a032a0a120a372a07232707250))).map Grid.toRows)
private def box30328_31_gram217_run0 : Option (Grid 12) := box30328_31_gram217_run0Rows.map Grid.ofRows
private theorem box30328_31_gram217_run0_eq : (box30328_31_gram216_left.bind (run row30328Orientation.signs 32 0x856363727632653265205320321063b872b586b08650b25031505320321053b731a5b0738053a372607265b0b3705320321053b731b772b5b0736072b052b3a071203120b21071a5b073a372a072b3a072a032a0a120a372a07232707250)) = box30328_31_gram217_run0 := by decide +kernel

private def box30328_31_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram217_run0.bind (run row30328Orientation.signs 15 0x856363727632653265205320321063b872b586b08650b250315053203210))).map Grid.toRows)
private def box30328_31_gram217_run32 : Option (Grid 12) := box30328_31_gram217_run32Rows.map Grid.ofRows
private theorem box30328_31_gram217_run32_eq : (box30328_31_gram217_run0.bind (run row30328Orientation.signs 15 0x856363727632653265205320321063b872b586b08650b250315053203210)) = box30328_31_gram217_run32 := by decide +kernel

private theorem box30328_31_gram217_run : box30328_31_gram216_left.bind (run row30328Orientation.signs 47 0x856363727632653265205320321063b872b586b08650b25031505320321053b731a5b0738053a372607265b0b3705320321053b731b772b5b0736072b052b3a071203120b21071a5b073a372a072b3a072a032a0a120a372a07232707250) = box30328_31_gram217_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x856363727632653265205320321063b872b586b08650b25031505320321053b731a5b0738053a372607265b0b3705320321053b731b772b5b0736072b052b3a071203120b21071a5b073a372a072b3a072a032a0a120a372a07232707250 box30328_31_gram217_run0_eq (box30328_31_gram217_run32_eq)

def box30328_31_gram217 : Tree 12 := .close 47 0x856363727632653265205320321063b872b586b08650b25031505320321053b731a5b0738053a372607265b0b3705320321053b731b772b5b0736072b052b3a071203120b21071a5b073a372a072b3a072a032a0a120a372a07232707250
private theorem box30328_31_gram217_checked : box30328_31_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram216_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram217_run (by decide +kernel)

private def box30328_31_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram216_right.bind (run row30328Orientation.signs 24 0x70636072763063b872b5865365b063708650b2505320b21053b7b0736052b3a032a0a0736572a372a072327072507230))).map Grid.toRows)
private def box30328_31_gram218_run0 : Option (Grid 12) := box30328_31_gram218_run0Rows.map Grid.ofRows
private theorem box30328_31_gram218_run0_eq : (box30328_31_gram216_right.bind (run row30328Orientation.signs 24 0x70636072763063b872b5865365b063708650b2505320b21053b7b0736052b3a032a0a0736572a372a072327072507230)) = box30328_31_gram218_run0 := by decide +kernel

private theorem box30328_31_gram218_run : box30328_31_gram216_right.bind (run row30328Orientation.signs 24 0x70636072763063b872b5865365b063708650b2505320b21053b7b0736052b3a032a0a0736572a372a072327072507230) = box30328_31_gram218_run0 :=
  box30328_31_gram218_run0_eq

def box30328_31_gram218 : Tree 12 := .close 24 0x70636072763063b872b5865365b063708650b2505320b21053b7b0736052b3a032a0a0736572a372a072327072507230
private theorem box30328_31_gram218_checked : box30328_31_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram216_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram218_run (by decide +kernel)

def box30328_31_gram216 : Tree 12 := .split 2 0xb0522150 0 7 (131267027983804) box30328_31_gram217 box30328_31_gram218
private theorem box30328_31_gram216_checked : box30328_31_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram215_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram216_run box30328_31_gram216_left_eq box30328_31_gram216_right_eq box30328_31_gram217_checked box30328_31_gram218_checked

private def box30328_31_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram215_right.bind (run row30328Orientation.signs 24 0xb073b3a0b052b210b073b3a0b052b210b073b3a0b052b210b073b3a0b073b3a03120b0a5a372a072b052327072502150))).map Grid.toRows)
private def box30328_31_gram219_run0 : Option (Grid 12) := box30328_31_gram219_run0Rows.map Grid.ofRows
private theorem box30328_31_gram219_run0_eq : (box30328_31_gram215_right.bind (run row30328Orientation.signs 24 0xb073b3a0b052b210b073b3a0b052b210b073b3a0b052b210b073b3a0b073b3a03120b0a5a372a072b052327072502150)) = box30328_31_gram219_run0 := by decide +kernel

private theorem box30328_31_gram219_run : box30328_31_gram215_right.bind (run row30328Orientation.signs 24 0xb073b3a0b052b210b073b3a0b052b210b073b3a0b052b210b073b3a0b073b3a03120b0a5a372a072b052327072502150) = box30328_31_gram219_run0 :=
  box30328_31_gram219_run0_eq

private def box30328_31_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram219_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram219_left : Option (Grid 12) := box30328_31_gram219_leftRows.map Grid.ofRows
private theorem box30328_31_gram219_left_eq : splitChild? row30328Orientation.signs box30328_31_gram219_run0 0 0 0 7 (131267027983804) false = box30328_31_gram219_left := by decide +kernel

private def box30328_31_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram219_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram219_right : Option (Grid 12) := box30328_31_gram219_rightRows.map Grid.ofRows
private theorem box30328_31_gram219_right_eq : splitChild? row30328Orientation.signs box30328_31_gram219_run0 0 0 0 7 (131267027983804) true = box30328_31_gram219_right := by decide +kernel

private def box30328_31_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram219_left.bind (run row30328Orientation.signs 32 0x53865376768563856583856386535382873263703270726082507620652063b880b68276807360738653873287b065b032a08730532063b882b680b68653a372a072605232a0637063b872b5807387536572a372a072605265b08650b2505320321053b731b772b5b07380738753b05265b0b3a05320b210321053b731b7b073b0526052b3a0b21071a5b0736572a372a172a072b052a132327072507120b210))).map Grid.toRows)
private def box30328_31_gram220_run0 : Option (Grid 12) := box30328_31_gram220_run0Rows.map Grid.ofRows
private theorem box30328_31_gram220_run0_eq : (box30328_31_gram219_left.bind (run row30328Orientation.signs 32 0x53865376768563856583856386535382873263703270726082507620652063b880b68276807360738653873287b065b032a08730532063b882b680b68653a372a072605232a0637063b872b5807387536572a372a072605265b08650b2505320321053b731b772b5b07380738753b05265b0b3a05320b210321053b731b7b073b0526052b3a0b21071a5b0736572a372a172a072b052a132327072507120b210)) = box30328_31_gram220_run0 := by decide +kernel

private def box30328_31_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram220_run0.bind (run row30328Orientation.signs 32 0x53865376768563856583856386535382873263703270726082507620652063b880b68276807360738653873287b065b032a08730532063b882b680b68653a372a072605232a0637063b872b5807387536572a372a072605265b08650b2505320))).map Grid.toRows)
private def box30328_31_gram220_run32 : Option (Grid 12) := box30328_31_gram220_run32Rows.map Grid.ofRows
private theorem box30328_31_gram220_run32_eq : (box30328_31_gram220_run0.bind (run row30328Orientation.signs 32 0x53865376768563856583856386535382873263703270726082507620652063b880b68276807360738653873287b065b032a08730532063b882b680b68653a372a072605232a0637063b872b5807387536572a372a072605265b08650b2505320)) = box30328_31_gram220_run32 := by decide +kernel

private def box30328_31_gram220_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram220_run32.bind (run row30328Orientation.signs 16 0x53865376768563856583856386535382873263703270726082507620652063b8))).map Grid.toRows)
private def box30328_31_gram220_run64 : Option (Grid 12) := box30328_31_gram220_run64Rows.map Grid.ofRows
private theorem box30328_31_gram220_run64_eq : (box30328_31_gram220_run32.bind (run row30328Orientation.signs 16 0x53865376768563856583856386535382873263703270726082507620652063b8)) = box30328_31_gram220_run64 := by decide +kernel

private theorem box30328_31_gram220_run : box30328_31_gram219_left.bind (run row30328Orientation.signs 80 0x53865376768563856583856386535382873263703270726082507620652063b880b68276807360738653873287b065b032a08730532063b882b680b68653a372a072605232a0637063b872b5807387536572a372a072605265b08650b2505320321053b731b772b5b07380738753b05265b0b3a05320b210321053b731b7b073b0526052b3a0b21071a5b0736572a372a172a072b052a132327072507120b210) = box30328_31_gram220_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x53865376768563856583856386535382873263703270726082507620652063b880b68276807360738653873287b065b032a08730532063b882b680b68653a372a072605232a0637063b872b5807387536572a372a072605265b08650b2505320321053b731b772b5b07380738753b05265b0b3a05320b210321053b731b7b073b0526052b3a0b21071a5b0736572a372a172a072b052a132327072507120b210 box30328_31_gram220_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x53865376768563856583856386535382873263703270726082507620652063b880b68276807360738653873287b065b032a08730532063b882b680b68653a372a072605232a0637063b872b5807387536572a372a072605265b08650b2505320 box30328_31_gram220_run32_eq (box30328_31_gram220_run64_eq))

def box30328_31_gram220 : Tree 12 := .close 80 0x53865376768563856583856386535382873263703270726082507620652063b880b68276807360738653873287b065b032a08730532063b882b680b68653a372a072605232a0637063b872b5807387536572a372a072605265b08650b2505320321053b731b772b5b07380738753b05265b0b3a05320b210321053b731b7b073b0526052b3a0b21071a5b0736572a372a172a072b052a132327072507120b210
private theorem box30328_31_gram220_checked : box30328_31_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram219_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram220_run (by decide +kernel)

private def box30328_31_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram219_right.bind (run row30328Orientation.signs 17 0x763063b88653537265b06370865053b7b0736052b3a06572a372a072327072507230))).map Grid.toRows)
private def box30328_31_gram221_run0 : Option (Grid 12) := box30328_31_gram221_run0Rows.map Grid.ofRows
private theorem box30328_31_gram221_run0_eq : (box30328_31_gram219_right.bind (run row30328Orientation.signs 17 0x763063b88653537265b06370865053b7b0736052b3a06572a372a072327072507230)) = box30328_31_gram221_run0 := by decide +kernel

private theorem box30328_31_gram221_run : box30328_31_gram219_right.bind (run row30328Orientation.signs 17 0x763063b88653537265b06370865053b7b0736052b3a06572a372a072327072507230) = box30328_31_gram221_run0 :=
  box30328_31_gram221_run0_eq

def box30328_31_gram221 : Tree 12 := .close 17 0x763063b88653537265b06370865053b7b0736052b3a06572a372a072327072507230
private theorem box30328_31_gram221_checked : box30328_31_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram219_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram221_run (by decide +kernel)

def box30328_31_gram219 : Tree 12 := .split 24 0xb073b3a0b052b210b073b3a0b052b210b073b3a0b052b210b073b3a0b073b3a03120b0a5a372a072b052327072502150 0 7 (131267027983804) box30328_31_gram220 box30328_31_gram221
private theorem box30328_31_gram219_checked : box30328_31_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram215_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram219_run box30328_31_gram219_left_eq box30328_31_gram219_right_eq box30328_31_gram220_checked box30328_31_gram221_checked

def box30328_31_gram215 : Tree 12 := .split 4 0xb2a7b2a5b0a5ba75 0 5 (108857933793623) box30328_31_gram216 box30328_31_gram219
private theorem box30328_31_gram215_checked : box30328_31_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram213_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram215_run box30328_31_gram215_left_eq box30328_31_gram215_right_eq box30328_31_gram216_checked box30328_31_gram219_checked

def box30328_31_gram213 : Tree 12 := .split 2 0x63723270 5 7 (-190008291879914) box30328_31_gram214 box30328_31_gram215
private theorem box30328_31_gram213_checked : box30328_31_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram212_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram213_run box30328_31_gram213_left_eq box30328_31_gram213_right_eq box30328_31_gram214_checked box30328_31_gram215_checked

private def box30328_31_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram212_right.bind (run row30328Orientation.signs 28 0x763063b860738653605265a0b3a063a063b8b0526052b3a053a08650b2a7b0a7b0a5a0738073a6726572a3725372a0726072327072507230))).map Grid.toRows)
private def box30328_31_gram222_run0 : Option (Grid 12) := box30328_31_gram222_run0Rows.map Grid.ofRows
private theorem box30328_31_gram222_run0_eq : (box30328_31_gram212_right.bind (run row30328Orientation.signs 28 0x763063b860738653605265a0b3a063a063b8b0526052b3a053a08650b2a7b0a7b0a5a0738073a6726572a3725372a0726072327072507230)) = box30328_31_gram222_run0 := by decide +kernel

private theorem box30328_31_gram222_run : box30328_31_gram212_right.bind (run row30328Orientation.signs 28 0x763063b860738653605265a0b3a063a063b8b0526052b3a053a08650b2a7b0a7b0a5a0738073a6726572a3725372a0726072327072507230) = box30328_31_gram222_run0 :=
  box30328_31_gram222_run0_eq

def box30328_31_gram222 : Tree 12 := .close 28 0x763063b860738653605265a0b3a063a063b8b0526052b3a053a08650b2a7b0a7b0a5a0738073a6726572a3725372a0726072327072507230
private theorem box30328_31_gram222_checked : box30328_31_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram212_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram222_run (by decide +kernel)

def box30328_31_gram212 : Tree 12 := .split 0 0x0 0 7 (142471575078895) box30328_31_gram213 box30328_31_gram222
private theorem box30328_31_gram212_checked : box30328_31_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram200_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram212_run box30328_31_gram212_left_eq box30328_31_gram212_right_eq box30328_31_gram213_checked box30328_31_gram222_checked

def box30328_31_gram200 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (97653386698533) box30328_31_gram201 box30328_31_gram212
theorem box30328_31_gram200_checked : box30328_31_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram199_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram200_run box30328_31_gram200_left_eq box30328_31_gram200_right_eq box30328_31_gram201_checked box30328_31_gram212_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
