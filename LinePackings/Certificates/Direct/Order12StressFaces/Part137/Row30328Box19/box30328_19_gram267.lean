module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram261_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150))).map Grid.toRows)
private def box30328_19_gram267_run0 : Option (Grid 12) := box30328_19_gram267_run0Rows.map Grid.ofRows
private theorem box30328_19_gram267_run0_eq : (box30328_19_gram261_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150)) = box30328_19_gram267_run0 := by decide +kernel

private theorem box30328_19_gram267_run : box30328_19_gram261_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150) = box30328_19_gram267_run0 :=
  box30328_19_gram267_run0_eq

private def box30328_19_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram267_run0 0 0 0 7 (46813935644152) false).map Grid.toRows)
private def box30328_19_gram267_left : Option (Grid 12) := box30328_19_gram267_leftRows.map Grid.ofRows
private theorem box30328_19_gram267_left_eq : splitChild? row30328Orientation.signs box30328_19_gram267_run0 0 0 0 7 (46813935644152) false = box30328_19_gram267_left := by decide +kernel

private def box30328_19_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram267_run0 0 0 0 7 (46813935644152) true).map Grid.toRows)
private def box30328_19_gram267_right : Option (Grid 12) := box30328_19_gram267_rightRows.map Grid.ofRows
private theorem box30328_19_gram267_right_eq : splitChild? row30328Orientation.signs box30328_19_gram267_run0 0 0 0 7 (46813935644152) true = box30328_19_gram267_right := by decide +kernel

private theorem box30328_19_gram268_run : box30328_19_gram267_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram267_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram267_left

private def box30328_19_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram267_left 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram268_left : Option (Grid 12) := box30328_19_gram268_leftRows.map Grid.ofRows
private theorem box30328_19_gram268_left_eq : splitChild? row30328Orientation.signs box30328_19_gram267_left 0 0 5 7 (-143714477694947) false = box30328_19_gram268_left := by decide +kernel

private def box30328_19_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram267_left 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram268_right : Option (Grid 12) := box30328_19_gram268_rightRows.map Grid.ofRows
private theorem box30328_19_gram268_right_eq : splitChild? row30328Orientation.signs box30328_19_gram267_left 0 0 5 7 (-143714477694947) true = box30328_19_gram268_right := by decide +kernel

private def box30328_19_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram268_left.bind (run row30328Orientation.signs 32 0x61a9a1b7b1a5a672a1729172617272b1b271ba21a1b071b072a0a670b17097a692a6a2b52175a672a0726072b052b271b0717251a051a1b071b0217072b571a5a172a0727152b052b271b071a051a1b072a02170712072b571a5a072b052b071a051a1b0b2a072b571a5a072a051a1b0b2a072a0b071a051712072b571a5b0a5a1b2a072b062b2a1217072b571a5a1b26072b2a172a02170a0b571a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram269_run0 : Option (Grid 12) := box30328_19_gram269_run0Rows.map Grid.ofRows
private theorem box30328_19_gram269_run0_eq : (box30328_19_gram268_left.bind (run row30328Orientation.signs 32 0x61a9a1b7b1a5a672a1729172617272b1b271ba21a1b071b072a0a670b17097a692a6a2b52175a672a0726072b052b271b0717251a051a1b071b0217072b571a5a172a0727152b052b271b071a051a1b072a02170712072b571a5a072b052b071a051a1b0b2a072b571a5a072a051a1b0b2a072a0b071a051712072b571a5b0a5a1b2a072b062b2a1217072b571a5a1b26072b2a172a02170a0b571a5b052a05172b5a1b5b2a5ba75)) = box30328_19_gram269_run0 := by decide +kernel

private def box30328_19_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram269_run0.bind (run row30328Orientation.signs 32 0x61a9a1b7b1a5a672a1729172617272b1b271ba21a1b071b072a0a670b17097a692a6a2b52175a672a0726072b052b271b0717251a051a1b071b0217072b571a5a172a0727152b052b271b071a051a1b072a02170712072b571a5a072b052b071a051a1b0b2a072b5))).map Grid.toRows)
private def box30328_19_gram269_run32 : Option (Grid 12) := box30328_19_gram269_run32Rows.map Grid.ofRows
private theorem box30328_19_gram269_run32_eq : (box30328_19_gram269_run0.bind (run row30328Orientation.signs 32 0x61a9a1b7b1a5a672a1729172617272b1b271ba21a1b071b072a0a670b17097a692a6a2b52175a672a0726072b052b271b0717251a051a1b071b0217072b571a5a172a0727152b052b271b071a051a1b072a02170712072b571a5a072b052b071a051a1b0b2a072b5)) = box30328_19_gram269_run32 := by decide +kernel

private def box30328_19_gram269_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram269_run32.bind (run row30328Orientation.signs 20 0x61a9a1b7b1a5a672a1729172617272b1b271ba21a1b071b072a0a670b17097a692a6a2b52175a672))).map Grid.toRows)
private def box30328_19_gram269_run64 : Option (Grid 12) := box30328_19_gram269_run64Rows.map Grid.ofRows
private theorem box30328_19_gram269_run64_eq : (box30328_19_gram269_run32.bind (run row30328Orientation.signs 20 0x61a9a1b7b1a5a672a1729172617272b1b271ba21a1b071b072a0a670b17097a692a6a2b52175a672)) = box30328_19_gram269_run64 := by decide +kernel

private theorem box30328_19_gram269_run : box30328_19_gram268_left.bind (run row30328Orientation.signs 84 0x61a9a1b7b1a5a672a1729172617272b1b271ba21a1b071b072a0a670b17097a692a6a2b52175a672a0726072b052b271b0717251a051a1b071b0217072b571a5a172a0727152b052b271b071a051a1b072a02170712072b571a5a072b052b071a051a1b0b2a072b571a5a072a051a1b0b2a072a0b071a051712072b571a5b0a5a1b2a072b062b2a1217072b571a5a1b26072b2a172a02170a0b571a5b052a05172b5a1b5b2a5ba75) = box30328_19_gram269_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x61a9a1b7b1a5a672a1729172617272b1b271ba21a1b071b072a0a670b17097a692a6a2b52175a672a0726072b052b271b0717251a051a1b071b0217072b571a5a172a0727152b052b271b071a051a1b072a02170712072b571a5a072b052b071a051a1b0b2a072b571a5a072a051a1b0b2a072a0b071a051712072b571a5b0a5a1b2a072b062b2a1217072b571a5a1b26072b2a172a02170a0b571a5b052a05172b5a1b5b2a5ba75 box30328_19_gram269_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x61a9a1b7b1a5a672a1729172617272b1b271ba21a1b071b072a0a670b17097a692a6a2b52175a672a0726072b052b271b0717251a051a1b071b0217072b571a5a172a0727152b052b271b071a051a1b072a02170712072b571a5a072b052b071a051a1b0b2a072b5 box30328_19_gram269_run32_eq (box30328_19_gram269_run64_eq))

def box30328_19_gram269 : Tree 12 := .close 84 0x61a9a1b7b1a5a672a1729172617272b1b271ba21a1b071b072a0a670b17097a692a6a2b52175a672a0726072b052b271b0717251a051a1b071b0217072b571a5a172a0727152b052b271b071a051a1b072a02170712072b571a5a072b052b071a051a1b0b2a072b571a5a072a051a1b0b2a072a0b071a051712072b571a5b0a5a1b2a072b062b2a1217072b571a5a1b26072b2a172a02170a0b571a5b052a05172b5a1b5b2a5ba75
private theorem box30328_19_gram269_checked : box30328_19_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram268_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram269_run (by decide +kernel)

private def box30328_19_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram268_right.bind (run row30328Orientation.signs 23 0x502121707250715072b571a5a152b251217072b571a5a152b251217072b571a5a152b25172a02170712072b571a5))).map Grid.toRows)
private def box30328_19_gram270_run0 : Option (Grid 12) := box30328_19_gram270_run0Rows.map Grid.ofRows
private theorem box30328_19_gram270_run0_eq : (box30328_19_gram268_right.bind (run row30328Orientation.signs 23 0x502121707250715072b571a5a152b251217072b571a5a152b251217072b571a5a152b25172a02170712072b571a5)) = box30328_19_gram270_run0 := by decide +kernel

private theorem box30328_19_gram270_run : box30328_19_gram268_right.bind (run row30328Orientation.signs 23 0x502121707250715072b571a5a152b251217072b571a5a152b251217072b571a5a152b25172a02170712072b571a5) = box30328_19_gram270_run0 :=
  box30328_19_gram270_run0_eq

def box30328_19_gram270 : Tree 12 := .close 23 0x502121707250715072b571a5a152b251217072b571a5a152b251217072b571a5a152b25172a02170712072b571a5
private theorem box30328_19_gram270_checked : box30328_19_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram268_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram270_run (by decide +kernel)

def box30328_19_gram268 : Tree 12 := .split 0 0x0 5 7 (-143714477694947) box30328_19_gram269 box30328_19_gram270
private theorem box30328_19_gram268_checked : box30328_19_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram267_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram268_run box30328_19_gram268_left_eq box30328_19_gram268_right_eq box30328_19_gram269_checked box30328_19_gram270_checked

private theorem box30328_19_gram271_run : box30328_19_gram267_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram267_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram267_right

private def box30328_19_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram267_right 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram271_left : Option (Grid 12) := box30328_19_gram271_leftRows.map Grid.ofRows
private theorem box30328_19_gram271_left_eq : splitChild? row30328Orientation.signs box30328_19_gram267_right 0 0 5 7 (-143714477694947) false = box30328_19_gram271_left := by decide +kernel

private def box30328_19_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram267_right 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram271_right : Option (Grid 12) := box30328_19_gram271_rightRows.map Grid.ofRows
private theorem box30328_19_gram271_right_eq : splitChild? row30328Orientation.signs box30328_19_gram267_right 0 0 5 7 (-143714477694947) true = box30328_19_gram271_right := by decide +kernel

private def box30328_19_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram271_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_19_gram272_run0 : Option (Grid 12) := box30328_19_gram272_run0Rows.map Grid.ofRows
private theorem box30328_19_gram272_run0_eq : (box30328_19_gram271_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_19_gram272_run0 := by decide +kernel

private theorem box30328_19_gram272_run : box30328_19_gram271_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_19_gram272_run0 :=
  box30328_19_gram272_run0_eq

private def box30328_19_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram272_run0 0 0 0 5 (196005934596148) false).map Grid.toRows)
private def box30328_19_gram272_left : Option (Grid 12) := box30328_19_gram272_leftRows.map Grid.ofRows
private theorem box30328_19_gram272_left_eq : splitChild? row30328Orientation.signs box30328_19_gram272_run0 0 0 0 5 (196005934596148) false = box30328_19_gram272_left := by decide +kernel

private def box30328_19_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram272_run0 0 0 0 5 (196005934596148) true).map Grid.toRows)
private def box30328_19_gram272_right : Option (Grid 12) := box30328_19_gram272_rightRows.map Grid.ofRows
private theorem box30328_19_gram272_right_eq : splitChild? row30328Orientation.signs box30328_19_gram272_run0 0 0 0 5 (196005934596148) true = box30328_19_gram272_right := by decide +kernel

private def box30328_19_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram272_left.bind (run row30328Orientation.signs 32 0x9184987291728172873282a072a032a0a830873081b782b680b692a686738073a85397a2a372a051a1b071b0a6706370327063b892a6a2b587658673a6726572a0726072b052b27172a0a6706370b3105310a2b5b1a5b271b071a05187b0a1b071b063723172a0726072b052b271b071a05132707120721072b571a5a172b2717120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_19_gram273_run0 : Option (Grid 12) := box30328_19_gram273_run0Rows.map Grid.ofRows
private theorem box30328_19_gram273_run0_eq : (box30328_19_gram272_left.bind (run row30328Orientation.signs 32 0x9184987291728172873282a072a032a0a830873081b782b680b692a686738073a85397a2a372a051a1b071b0a6706370327063b892a6a2b587658673a6726572a0726072b052b27172a0a6706370b3105310a2b5b1a5b271b071a05187b0a1b071b063723172a0726072b052b271b071a05132707120721072b571a5a172b2717120721072b571a5b0a5a152b2512150)) = box30328_19_gram273_run0 := by decide +kernel

private def box30328_19_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram273_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873282a072a032a0a830873081b782b680b692a686738073a85397a2a372a051a1b071b0a6706370327063b892a6a2b587658673a6726572a0726072b052b27172a0a6706370b310))).map Grid.toRows)
private def box30328_19_gram273_run32 : Option (Grid 12) := box30328_19_gram273_run32Rows.map Grid.ofRows
private theorem box30328_19_gram273_run32_eq : (box30328_19_gram273_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873282a072a032a0a830873081b782b680b692a686738073a85397a2a372a051a1b071b0a6706370327063b892a6a2b587658673a6726572a0726072b052b27172a0a6706370b310)) = box30328_19_gram273_run32 := by decide +kernel

private def box30328_19_gram273_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram273_run32.bind (run row30328Orientation.signs 8 0x9184987291728172873282a072a032a0))).map Grid.toRows)
private def box30328_19_gram273_run64 : Option (Grid 12) := box30328_19_gram273_run64Rows.map Grid.ofRows
private theorem box30328_19_gram273_run64_eq : (box30328_19_gram273_run32.bind (run row30328Orientation.signs 8 0x9184987291728172873282a072a032a0)) = box30328_19_gram273_run64 := by decide +kernel

private theorem box30328_19_gram273_run : box30328_19_gram272_left.bind (run row30328Orientation.signs 72 0x9184987291728172873282a072a032a0a830873081b782b680b692a686738073a85397a2a372a051a1b071b0a6706370327063b892a6a2b587658673a6726572a0726072b052b27172a0a6706370b3105310a2b5b1a5b271b071a05187b0a1b071b063723172a0726072b052b271b071a05132707120721072b571a5a172b2717120721072b571a5b0a5a152b2512150) = box30328_19_gram273_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x9184987291728172873282a072a032a0a830873081b782b680b692a686738073a85397a2a372a051a1b071b0a6706370327063b892a6a2b587658673a6726572a0726072b052b27172a0a6706370b3105310a2b5b1a5b271b071a05187b0a1b071b063723172a0726072b052b271b071a05132707120721072b571a5a172b2717120721072b571a5b0a5a152b2512150 box30328_19_gram273_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x9184987291728172873282a072a032a0a830873081b782b680b692a686738073a85397a2a372a051a1b071b0a6706370327063b892a6a2b587658673a6726572a0726072b052b27172a0a6706370b310 box30328_19_gram273_run32_eq (box30328_19_gram273_run64_eq))

def box30328_19_gram273 : Tree 12 := .close 72 0x9184987291728172873282a072a032a0a830873081b782b680b692a686738073a85397a2a372a051a1b071b0a6706370327063b892a6a2b587658673a6726572a0726072b052b27172a0a6706370b3105310a2b5b1a5b271b071a05187b0a1b071b063723172a0726072b052b271b071a05132707120721072b571a5a172b2717120721072b571a5b0a5a152b2512150
private theorem box30328_19_gram273_checked : box30328_19_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram272_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram273_run (by decide +kernel)

private def box30328_19_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram272_right.bind (run row30328Orientation.signs 32 0xa2b5b1a58765a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a565726372a072b052b071a051ba21a1b071b0b2a072a032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b0b2a07120721072b571a5a072b052b271b071a051a1b07120721072b5a0b571a5b0a5a172b052b271a0517120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_19_gram274_run0 : Option (Grid 12) := box30328_19_gram274_run0Rows.map Grid.ofRows
private theorem box30328_19_gram274_run0_eq : (box30328_19_gram272_right.bind (run row30328Orientation.signs 32 0xa2b5b1a58765a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a565726372a072b052b071a051ba21a1b071b0b2a072a032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b0b2a07120721072b571a5a072b052b271b071a051a1b07120721072b5a0b571a5b0a5a172b052b271a0517120721072b571a5a152b2512150)) = box30328_19_gram274_run0 := by decide +kernel

private def box30328_19_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram274_run0.bind (run row30328Orientation.signs 32 0xa2b5b1a58765a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a565726372a072b052b071a051ba21a1b071b0b2a072a032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0a072))).map Grid.toRows)
private def box30328_19_gram274_run32 : Option (Grid 12) := box30328_19_gram274_run32Rows.map Grid.ofRows
private theorem box30328_19_gram274_run32_eq : (box30328_19_gram274_run0.bind (run row30328Orientation.signs 32 0xa2b5b1a58765a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a565726372a072b052b071a051ba21a1b071b0b2a072a032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0a072)) = box30328_19_gram274_run32 := by decide +kernel

private def box30328_19_gram274_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram274_run32.bind (run row30328Orientation.signs 32 0xa2b5b1a58765a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a565726372a072b052b071a051ba21a1b071b0b2a072a032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5))).map Grid.toRows)
private def box30328_19_gram274_run64 : Option (Grid 12) := box30328_19_gram274_run64Rows.map Grid.ofRows
private theorem box30328_19_gram274_run64_eq : (box30328_19_gram274_run32.bind (run row30328Orientation.signs 32 0xa2b5b1a58765a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a565726372a072b052b071a051ba21a1b071b0b2a072a032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5)) = box30328_19_gram274_run64 := by decide +kernel

private def box30328_19_gram274_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram274_run64.bind (run row30328Orientation.signs 31 0xa2b5b1a58765a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a565726372a072b052b071a051ba21a1b071b0b2a072a032706520a2b5b1a5a072))).map Grid.toRows)
private def box30328_19_gram274_run96 : Option (Grid 12) := box30328_19_gram274_run96Rows.map Grid.ofRows
private theorem box30328_19_gram274_run96_eq : (box30328_19_gram274_run64.bind (run row30328Orientation.signs 31 0xa2b5b1a58765a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a565726372a072b052b071a051ba21a1b071b0b2a072a032706520a2b5b1a5a072)) = box30328_19_gram274_run96 := by decide +kernel

private theorem box30328_19_gram274_run : box30328_19_gram272_right.bind (run row30328Orientation.signs 127 0xa2b5b1a58765a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a565726372a072b052b071a051ba21a1b071b0b2a072a032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b0b2a07120721072b571a5a072b052b271b071a051a1b07120721072b5a0b571a5b0a5a172b052b271a0517120721072b571a5a152b2512150) = box30328_19_gram274_run96 :=
  run_from_eq row30328Orientation.signs 32 95 0xa2b5b1a58765a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a565726372a072b052b071a051ba21a1b071b0b2a072a032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b0b2a07120721072b571a5a072b052b271b071a051a1b07120721072b5a0b571a5b0a5a172b052b271a0517120721072b571a5a152b2512150 box30328_19_gram274_run0_eq (run_from_eq row30328Orientation.signs 32 63 0xa2b5b1a58765a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a565726372a072b052b071a051ba21a1b071b0b2a072a032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0a072 box30328_19_gram274_run32_eq (run_from_eq row30328Orientation.signs 32 31 0xa2b5b1a58765a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a565726372a072b052b071a051ba21a1b071b0b2a072a032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5 box30328_19_gram274_run64_eq (box30328_19_gram274_run96_eq)))

private def box30328_19_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram274_run96 0 0 0 7 (58290243255844) false).map Grid.toRows)
private def box30328_19_gram274_left : Option (Grid 12) := box30328_19_gram274_leftRows.map Grid.ofRows
private theorem box30328_19_gram274_left_eq : splitChild? row30328Orientation.signs box30328_19_gram274_run96 0 0 0 7 (58290243255844) false = box30328_19_gram274_left := by decide +kernel

private def box30328_19_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram274_run96 0 0 0 7 (58290243255844) true).map Grid.toRows)
private def box30328_19_gram274_right : Option (Grid 12) := box30328_19_gram274_rightRows.map Grid.ofRows
private theorem box30328_19_gram274_right_eq : splitChild? row30328Orientation.signs box30328_19_gram274_run96 0 0 0 7 (58290243255844) true = box30328_19_gram274_right := by decide +kernel

private def box30328_19_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram274_left.bind (run row30328Orientation.signs 32 0x7630761061a963b88673a672a1729172607287b076b071b072a0a670b3706370b31063b880b6a2b5867397a23172a0726072b052b271b071a051ba2187b0a1b071b072a0b370637032703170b31063b8b3a780b6a2b5b1a58673a372a1723172a0726072b052b271b071a051ba21a1b071b072a0b3706370327021707210))).map Grid.toRows)
private def box30328_19_gram275_run0 : Option (Grid 12) := box30328_19_gram275_run0Rows.map Grid.ofRows
private theorem box30328_19_gram275_run0_eq : (box30328_19_gram274_left.bind (run row30328Orientation.signs 32 0x7630761061a963b88673a672a1729172607287b076b071b072a0a670b3706370b31063b880b6a2b5867397a23172a0726072b052b271b071a051ba2187b0a1b071b072a0b370637032703170b31063b8b3a780b6a2b5b1a58673a372a1723172a0726072b052b271b071a051ba21a1b071b072a0b3706370327021707210)) = box30328_19_gram275_run0 := by decide +kernel

private def box30328_19_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram275_run0.bind (run row30328Orientation.signs 31 0x7630761061a963b88673a672a1729172607287b076b071b072a0a670b3706370b31063b880b6a2b5867397a23172a0726072b052b271b071a051ba2187b0))).map Grid.toRows)
private def box30328_19_gram275_run32 : Option (Grid 12) := box30328_19_gram275_run32Rows.map Grid.ofRows
private theorem box30328_19_gram275_run32_eq : (box30328_19_gram275_run0.bind (run row30328Orientation.signs 31 0x7630761061a963b88673a672a1729172607287b076b071b072a0a670b3706370b31063b880b6a2b5867397a23172a0726072b052b271b071a051ba2187b0)) = box30328_19_gram275_run32 := by decide +kernel

private theorem box30328_19_gram275_run : box30328_19_gram274_left.bind (run row30328Orientation.signs 63 0x7630761061a963b88673a672a1729172607287b076b071b072a0a670b3706370b31063b880b6a2b5867397a23172a0726072b052b271b071a051ba2187b0a1b071b072a0b370637032703170b31063b8b3a780b6a2b5b1a58673a372a1723172a0726072b052b271b071a051ba21a1b071b072a0b3706370327021707210) = box30328_19_gram275_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x7630761061a963b88673a672a1729172607287b076b071b072a0a670b3706370b31063b880b6a2b5867397a23172a0726072b052b271b071a051ba2187b0a1b071b072a0b370637032703170b31063b8b3a780b6a2b5b1a58673a372a1723172a0726072b052b271b071a051ba21a1b071b072a0b3706370327021707210 box30328_19_gram275_run0_eq (box30328_19_gram275_run32_eq)

def box30328_19_gram275 : Tree 12 := .close 63 0x7630761061a963b88673a672a1729172607287b076b071b072a0a670b3706370b31063b880b6a2b5867397a23172a0726072b052b271b071a051ba2187b0a1b071b072a0b370637032703170b31063b8b3a780b6a2b5b1a58673a372a1723172a0726072b052b271b071a051ba21a1b071b072a0b3706370327021707210
private theorem box30328_19_gram275_checked : box30328_19_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram274_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram275_run (by decide +kernel)

private def box30328_19_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram274_right.bind (run row30328Orientation.signs 32 0x63b882b6b376a2b5b1a58673a051ba2187b0a1b0b2a082a072a0637063b8b376867380a23172a0726072b052a832b071a051a1b071b0b2a082a072a0a37063703270b31063b882b6b376a2b5b1a586738073a853a0726072b052b071a051ba21a1b071b0b2a0531063b8b376a2b5b1a5876586733172a072b052b071a051ba21a1b071b0b2a072a0a370637032706520b310a8b73172a072))).map Grid.toRows)
private def box30328_19_gram276_run0 : Option (Grid 12) := box30328_19_gram276_run0Rows.map Grid.ofRows
private theorem box30328_19_gram276_run0_eq : (box30328_19_gram274_right.bind (run row30328Orientation.signs 32 0x63b882b6b376a2b5b1a58673a051ba2187b0a1b0b2a082a072a0637063b8b376867380a23172a0726072b052a832b071a051a1b071b0b2a082a072a0a37063703270b31063b882b6b376a2b5b1a586738073a853a0726072b052b071a051ba21a1b071b0b2a0531063b8b376a2b5b1a5876586733172a072b052b071a051ba21a1b071b0b2a072a0a370637032706520b310a8b73172a072)) = box30328_19_gram276_run0 := by decide +kernel

private def box30328_19_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram276_run0.bind (run row30328Orientation.signs 32 0x63b882b6b376a2b5b1a58673a051ba2187b0a1b0b2a082a072a0637063b8b376867380a23172a0726072b052a832b071a051a1b071b0b2a082a072a0a37063703270b31063b882b6b376a2b5b1a586738073a853a0726072))).map Grid.toRows)
private def box30328_19_gram276_run32 : Option (Grid 12) := box30328_19_gram276_run32Rows.map Grid.ofRows
private theorem box30328_19_gram276_run32_eq : (box30328_19_gram276_run0.bind (run row30328Orientation.signs 32 0x63b882b6b376a2b5b1a58673a051ba2187b0a1b0b2a082a072a0637063b8b376867380a23172a0726072b052a832b071a051a1b071b0b2a082a072a0a37063703270b31063b882b6b376a2b5b1a586738073a853a0726072)) = box30328_19_gram276_run32 := by decide +kernel

private def box30328_19_gram276_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram276_run32.bind (run row30328Orientation.signs 12 0x63b882b6b376a2b5b1a58673a051ba2187b0a1b0b2a082a0))).map Grid.toRows)
private def box30328_19_gram276_run64 : Option (Grid 12) := box30328_19_gram276_run64Rows.map Grid.ofRows
private theorem box30328_19_gram276_run64_eq : (box30328_19_gram276_run32.bind (run row30328Orientation.signs 12 0x63b882b6b376a2b5b1a58673a051ba2187b0a1b0b2a082a0)) = box30328_19_gram276_run64 := by decide +kernel

private theorem box30328_19_gram276_run : box30328_19_gram274_right.bind (run row30328Orientation.signs 76 0x63b882b6b376a2b5b1a58673a051ba2187b0a1b0b2a082a072a0637063b8b376867380a23172a0726072b052a832b071a051a1b071b0b2a082a072a0a37063703270b31063b882b6b376a2b5b1a586738073a853a0726072b052b071a051ba21a1b071b0b2a0531063b8b376a2b5b1a5876586733172a072b052b071a051ba21a1b071b0b2a072a0a370637032706520b310a8b73172a072) = box30328_19_gram276_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x63b882b6b376a2b5b1a58673a051ba2187b0a1b0b2a082a072a0637063b8b376867380a23172a0726072b052a832b071a051a1b071b0b2a082a072a0a37063703270b31063b882b6b376a2b5b1a586738073a853a0726072b052b071a051ba21a1b071b0b2a0531063b8b376a2b5b1a5876586733172a072b052b071a051ba21a1b071b0b2a072a0a370637032706520b310a8b73172a072 box30328_19_gram276_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x63b882b6b376a2b5b1a58673a051ba2187b0a1b0b2a082a072a0637063b8b376867380a23172a0726072b052a832b071a051a1b071b0b2a082a072a0a37063703270b31063b882b6b376a2b5b1a586738073a853a0726072 box30328_19_gram276_run32_eq (box30328_19_gram276_run64_eq))

private def box30328_19_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram276_run64 0 0 5 7 (-154342438447096) false).map Grid.toRows)
private def box30328_19_gram276_left : Option (Grid 12) := box30328_19_gram276_leftRows.map Grid.ofRows
private theorem box30328_19_gram276_left_eq : splitChild? row30328Orientation.signs box30328_19_gram276_run64 0 0 5 7 (-154342438447096) false = box30328_19_gram276_left := by decide +kernel

private def box30328_19_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram276_run64 0 0 5 7 (-154342438447096) true).map Grid.toRows)
private def box30328_19_gram276_right : Option (Grid 12) := box30328_19_gram276_rightRows.map Grid.ofRows
private theorem box30328_19_gram276_right_eq : splitChild? row30328Orientation.signs box30328_19_gram276_run64 0 0 5 7 (-154342438447096) true = box30328_19_gram276_right := by decide +kernel

private def box30328_19_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram276_left.bind (run row30328Orientation.signs 22 0x85635382853265325310321063b8b3a782b6b3a53285ba752175867387538253a37253703270317072507150))).map Grid.toRows)
private def box30328_19_gram277_run0 : Option (Grid 12) := box30328_19_gram277_run0Rows.map Grid.ofRows
private theorem box30328_19_gram277_run0_eq : (box30328_19_gram276_left.bind (run row30328Orientation.signs 22 0x85635382853265325310321063b8b3a782b6b3a53285ba752175867387538253a37253703270317072507150)) = box30328_19_gram277_run0 := by decide +kernel

private theorem box30328_19_gram277_run : box30328_19_gram276_left.bind (run row30328Orientation.signs 22 0x85635382853265325310321063b8b3a782b6b3a53285ba752175867387538253a37253703270317072507150) = box30328_19_gram277_run0 :=
  box30328_19_gram277_run0_eq

def box30328_19_gram277 : Tree 12 := .close 22 0x85635382853265325310321063b8b3a782b6b3a53285ba752175867387538253a37253703270317072507150
private theorem box30328_19_gram277_checked : box30328_19_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram276_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram277_run (by decide +kernel)

private def box30328_19_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram276_right.bind (run row30328Orientation.signs 32 0x9184987291728172873282a0327087307120721082b692a6217586738073a85397a280a2a672a072a8327251a05187b0a1b071b0a370637032702170531063b882b692a6b376a2b572b571a5ba75b275867380a2a6723172a0726072b052a832b071a051a1b071b0b2a072a0a3703270b310))).map Grid.toRows)
private def box30328_19_gram278_run0 : Option (Grid 12) := box30328_19_gram278_run0Rows.map Grid.ofRows
private theorem box30328_19_gram278_run0_eq : (box30328_19_gram276_right.bind (run row30328Orientation.signs 32 0x9184987291728172873282a0327087307120721082b692a6217586738073a85397a280a2a672a072a8327251a05187b0a1b071b0a370637032702170531063b882b692a6b376a2b572b571a5ba75b275867380a2a6723172a0726072b052a832b071a051a1b071b0b2a072a0a3703270b310)) = box30328_19_gram278_run0 := by decide +kernel

private def box30328_19_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram278_run0.bind (run row30328Orientation.signs 25 0x9184987291728172873282a0327087307120721082b692a6217586738073a85397a280a2a672a072a8327251a05187b0a1b0))).map Grid.toRows)
private def box30328_19_gram278_run32 : Option (Grid 12) := box30328_19_gram278_run32Rows.map Grid.ofRows
private theorem box30328_19_gram278_run32_eq : (box30328_19_gram278_run0.bind (run row30328Orientation.signs 25 0x9184987291728172873282a0327087307120721082b692a6217586738073a85397a280a2a672a072a8327251a05187b0a1b0)) = box30328_19_gram278_run32 := by decide +kernel

private theorem box30328_19_gram278_run : box30328_19_gram276_right.bind (run row30328Orientation.signs 57 0x9184987291728172873282a0327087307120721082b692a6217586738073a85397a280a2a672a072a8327251a05187b0a1b071b0a370637032702170531063b882b692a6b376a2b572b571a5ba75b275867380a2a6723172a0726072b052a832b071a051a1b071b0b2a072a0a3703270b310) = box30328_19_gram278_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x9184987291728172873282a0327087307120721082b692a6217586738073a85397a280a2a672a072a8327251a05187b0a1b071b0a370637032702170531063b882b692a6b376a2b572b571a5ba75b275867380a2a6723172a0726072b052a832b071a051a1b071b0b2a072a0a3703270b310 box30328_19_gram278_run0_eq (box30328_19_gram278_run32_eq)

def box30328_19_gram278 : Tree 12 := .close 57 0x9184987291728172873282a0327087307120721082b692a6217586738073a85397a280a2a672a072a8327251a05187b0a1b071b0a370637032702170531063b882b692a6b376a2b572b571a5ba75b275867380a2a6723172a0726072b052a832b071a051a1b071b0b2a072a0a3703270b310
private theorem box30328_19_gram278_checked : box30328_19_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram276_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram278_run (by decide +kernel)

def box30328_19_gram276 : Tree 12 := .split 76 0x63b882b6b376a2b5b1a58673a051ba2187b0a1b0b2a082a072a0637063b8b376867380a23172a0726072b052a832b071a051a1b071b0b2a082a072a0a37063703270b31063b882b6b376a2b5b1a586738073a853a0726072b052b071a051ba21a1b071b0b2a0531063b8b376a2b5b1a5876586733172a072b052b071a051ba21a1b071b0b2a072a0a370637032706520b310a8b73172a072 5 7 (-154342438447096) box30328_19_gram277 box30328_19_gram278
private theorem box30328_19_gram276_checked : box30328_19_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram274_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram276_run box30328_19_gram276_left_eq box30328_19_gram276_right_eq box30328_19_gram277_checked box30328_19_gram278_checked

def box30328_19_gram274 : Tree 12 := .split 127 0xa2b5b1a58765a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a565726372a072b052b071a051ba21a1b071b0b2a072a032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b0b2a07120721072b571a5a072b052b271b071a051a1b07120721072b5a0b571a5b0a5a172b052b271a0517120721072b571a5a152b2512150 0 7 (58290243255844) box30328_19_gram275 box30328_19_gram276
private theorem box30328_19_gram274_checked : box30328_19_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram272_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram274_run box30328_19_gram274_left_eq box30328_19_gram274_right_eq box30328_19_gram275_checked box30328_19_gram276_checked

def box30328_19_gram272 : Tree 12 := .split 1 0xba75 0 5 (196005934596148) box30328_19_gram273 box30328_19_gram274
private theorem box30328_19_gram272_checked : box30328_19_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram271_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram272_run box30328_19_gram272_left_eq box30328_19_gram272_right_eq box30328_19_gram273_checked box30328_19_gram274_checked

private def box30328_19_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram271_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_19_gram279_run0 : Option (Grid 12) := box30328_19_gram279_run0Rows.map Grid.ofRows
private theorem box30328_19_gram279_run0_eq : (box30328_19_gram271_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_19_gram279_run0 := by decide +kernel

private theorem box30328_19_gram279_run : box30328_19_gram271_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_19_gram279_run0 :=
  box30328_19_gram279_run0_eq

private def box30328_19_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram279_run0 0 0 0 5 (196005934596148) false).map Grid.toRows)
private def box30328_19_gram279_left : Option (Grid 12) := box30328_19_gram279_leftRows.map Grid.ofRows
private theorem box30328_19_gram279_left_eq : splitChild? row30328Orientation.signs box30328_19_gram279_run0 0 0 0 5 (196005934596148) false = box30328_19_gram279_left := by decide +kernel

private def box30328_19_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram279_run0 0 0 0 5 (196005934596148) true).map Grid.toRows)
private def box30328_19_gram279_right : Option (Grid 12) := box30328_19_gram279_rightRows.map Grid.ofRows
private theorem box30328_19_gram279_right_eq : splitChild? row30328Orientation.signs box30328_19_gram279_run0 0 0 0 5 (196005934596148) true = box30328_19_gram279_right := by decide +kernel

private def box30328_19_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram279_left.bind (run row30328Orientation.signs 32 0x91849872917281728732927171b082a072a032a08730a8b782b680b68675807397a26572a372a0726072b052b07172a092a6a2b572b5b2758765a6726572a072a0513270b210721071a5a175a172b0717251712072b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_19_gram280_run0 : Option (Grid 12) := box30328_19_gram280_run0Rows.map Grid.ofRows
private theorem box30328_19_gram280_run0_eq : (box30328_19_gram279_left.bind (run row30328Orientation.signs 32 0x91849872917281728732927171b082a072a032a08730a8b782b680b68675807397a26572a372a0726072b052b07172a092a6a2b572b5b2758765a6726572a072a0513270b210721071a5a175a172b0717251712072b571a5a152b052b2512150)) = box30328_19_gram280_run0 := by decide +kernel

private def box30328_19_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram280_run0.bind (run row30328Orientation.signs 16 0x91849872917281728732927171b082a072a032a08730a8b782b680b686758073))).map Grid.toRows)
private def box30328_19_gram280_run32 : Option (Grid 12) := box30328_19_gram280_run32Rows.map Grid.ofRows
private theorem box30328_19_gram280_run32_eq : (box30328_19_gram280_run0.bind (run row30328Orientation.signs 16 0x91849872917281728732927171b082a072a032a08730a8b782b680b686758073)) = box30328_19_gram280_run32 := by decide +kernel

private theorem box30328_19_gram280_run : box30328_19_gram279_left.bind (run row30328Orientation.signs 48 0x91849872917281728732927171b082a072a032a08730a8b782b680b68675807397a26572a372a0726072b052b07172a092a6a2b572b5b2758765a6726572a072a0513270b210721071a5a175a172b0717251712072b571a5a152b052b2512150) = box30328_19_gram280_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x91849872917281728732927171b082a072a032a08730a8b782b680b68675807397a26572a372a0726072b052b07172a092a6a2b572b5b2758765a6726572a072a0513270b210721071a5a175a172b0717251712072b571a5a152b052b2512150 box30328_19_gram280_run0_eq (box30328_19_gram280_run32_eq)

def box30328_19_gram280 : Tree 12 := .close 48 0x91849872917281728732927171b082a072a032a08730a8b782b680b68675807397a26572a372a0726072b052b07172a092a6a2b572b5b2758765a6726572a072a0513270b210721071a5a175a172b0717251712072b571a5a152b052b2512150
private theorem box30328_19_gram280_checked : box30328_19_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram279_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram280_run (by decide +kernel)

private def box30328_19_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram279_right.bind (run row30328Orientation.signs 32 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b31063b8a8b782b6a2b5b1a586738073a85397a2a1726072b052b271b071a05171b072a06370b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a05171b072a063703270b31063b8b376a2b5b1a58673a1723172a0726072b052b271b071a05171b072a0b310a2b5b1a5a1758765a072b052b271b071a05171b063706520a2b5b1a56372a1726072b052b271b071327071207210a2b572b5b1a571a5b275a175b2717210a1b7712072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_19_gram281_run0 : Option (Grid 12) := box30328_19_gram281_run0Rows.map Grid.ofRows
private theorem box30328_19_gram281_run0_eq : (box30328_19_gram279_right.bind (run row30328Orientation.signs 32 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b31063b8a8b782b6a2b5b1a586738073a85397a2a1726072b052b271b071a05171b072a06370b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a05171b072a063703270b31063b8b376a2b5b1a58673a1723172a0726072b052b271b071a05171b072a0b310a2b5b1a5a1758765a072b052b271b071a05171b063706520a2b5b1a56372a1726072b052b271b071327071207210a2b572b5b1a571a5b275a175b2717210a1b7712072b571a5b0a5a152b2512150)) = box30328_19_gram281_run0 := by decide +kernel

private def box30328_19_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram281_run0.bind (run row30328Orientation.signs 32 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b31063b8a8b782b6a2b5b1a586738073a85397a2a1726072b052b271b071a05171b072a06370b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a05171b072a063703270b31063b8b376a2b5b1a58673a1723172a0726072b052b271b071a05171b072a0b310a2b5b1a5a1758765a072b052b271))).map Grid.toRows)
private def box30328_19_gram281_run32 : Option (Grid 12) := box30328_19_gram281_run32Rows.map Grid.ofRows
private theorem box30328_19_gram281_run32_eq : (box30328_19_gram281_run0.bind (run row30328Orientation.signs 32 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b31063b8a8b782b6a2b5b1a586738073a85397a2a1726072b052b271b071a05171b072a06370b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a05171b072a063703270b31063b8b376a2b5b1a58673a1723172a0726072b052b271b071a05171b072a0b310a2b5b1a5a1758765a072b052b271)) = box30328_19_gram281_run32 := by decide +kernel

private def box30328_19_gram281_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram281_run32.bind (run row30328Orientation.signs 32 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b31063b8a8b782b6a2b5b1a586738073a85397a2a1726072b052b271b071a05171b072a06370b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072))).map Grid.toRows)
private def box30328_19_gram281_run64 : Option (Grid 12) := box30328_19_gram281_run64Rows.map Grid.ofRows
private theorem box30328_19_gram281_run64_eq : (box30328_19_gram281_run32.bind (run row30328Orientation.signs 32 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b31063b8a8b782b6a2b5b1a586738073a85397a2a1726072b052b271b071a05171b072a06370b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072)) = box30328_19_gram281_run64 := by decide +kernel

private def box30328_19_gram281_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram281_run64.bind (run row30328Orientation.signs 32 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b310))).map Grid.toRows)
private def box30328_19_gram281_run96 : Option (Grid 12) := box30328_19_gram281_run96Rows.map Grid.ofRows
private theorem box30328_19_gram281_run96_eq : (box30328_19_gram281_run64.bind (run row30328Orientation.signs 32 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b310)) = box30328_19_gram281_run96 := by decide +kernel

private def box30328_19_gram281_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram281_run96.bind (run row30328Orientation.signs 26 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071))).map Grid.toRows)
private def box30328_19_gram281_run128 : Option (Grid 12) := box30328_19_gram281_run128Rows.map Grid.ofRows
private theorem box30328_19_gram281_run128_eq : (box30328_19_gram281_run96.bind (run row30328Orientation.signs 26 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071)) = box30328_19_gram281_run128 := by decide +kernel

private theorem box30328_19_gram281_run : box30328_19_gram279_right.bind (run row30328Orientation.signs 154 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b31063b8a8b782b6a2b5b1a586738073a85397a2a1726072b052b271b071a05171b072a06370b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a05171b072a063703270b31063b8b376a2b5b1a58673a1723172a0726072b052b271b071a05171b072a0b310a2b5b1a5a1758765a072b052b271b071a05171b063706520a2b5b1a56372a1726072b052b271b071327071207210a2b572b5b1a571a5b275a175b2717210a1b7712072b571a5b0a5a152b2512150) = box30328_19_gram281_run128 :=
  run_from_eq row30328Orientation.signs 32 122 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b31063b8a8b782b6a2b5b1a586738073a85397a2a1726072b052b271b071a05171b072a06370b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a05171b072a063703270b31063b8b376a2b5b1a58673a1723172a0726072b052b271b071a05171b072a0b310a2b5b1a5a1758765a072b052b271b071a05171b063706520a2b5b1a56372a1726072b052b271b071327071207210a2b572b5b1a571a5b275a175b2717210a1b7712072b571a5b0a5a152b2512150 box30328_19_gram281_run0_eq (run_from_eq row30328Orientation.signs 32 90 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b31063b8a8b782b6a2b5b1a586738073a85397a2a1726072b052b271b071a05171b072a06370b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a05171b072a063703270b31063b8b376a2b5b1a58673a1723172a0726072b052b271b071a05171b072a0b310a2b5b1a5a1758765a072b052b271 box30328_19_gram281_run32_eq (run_from_eq row30328Orientation.signs 32 58 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b31063b8a8b782b6a2b5b1a586738073a85397a2a1726072b052b271b071a05171b072a06370b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072 box30328_19_gram281_run64_eq (run_from_eq row30328Orientation.signs 32 26 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b310 box30328_19_gram281_run96_eq (box30328_19_gram281_run128_eq))))

def box30328_19_gram281 : Tree 12 := .close 154 0x761061a971b8819491849872a1729172817260728752927171b082a072a08730a8b782b68673807397a280a28752b052b271b071a051a82171b082a072a06370873063b8a8b782b692a6876581948673807380a2a6726572a17291728172a07260728752b052b271a05171b082a072a06370b31063b8a8b782b6a2b5b1a586738073a85397a2a1726072b052b271b071a05171b072a06370b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a05171b072a063703270b31063b8b376a2b5b1a58673a1723172a0726072b052b271b071a05171b072a0b310a2b5b1a5a1758765a072b052b271b071a05171b063706520a2b5b1a56372a1726072b052b271b071327071207210a2b572b5b1a571a5b275a175b2717210a1b7712072b571a5b0a5a152b2512150
private theorem box30328_19_gram281_checked : box30328_19_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram279_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram281_run (by decide +kernel)

def box30328_19_gram279 : Tree 12 := .split 1 0xba75 0 5 (196005934596148) box30328_19_gram280 box30328_19_gram281
private theorem box30328_19_gram279_checked : box30328_19_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram271_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram279_run box30328_19_gram279_left_eq box30328_19_gram279_right_eq box30328_19_gram280_checked box30328_19_gram281_checked

def box30328_19_gram271 : Tree 12 := .split 0 0x0 5 7 (-143714477694947) box30328_19_gram272 box30328_19_gram279
private theorem box30328_19_gram271_checked : box30328_19_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram267_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram271_run box30328_19_gram271_left_eq box30328_19_gram271_right_eq box30328_19_gram272_checked box30328_19_gram279_checked

def box30328_19_gram267 : Tree 12 := .split 5 0xa0516120a152b2512150 0 7 (46813935644152) box30328_19_gram268 box30328_19_gram271
theorem box30328_19_gram267_checked : box30328_19_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram261_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram267_run box30328_19_gram267_left_eq box30328_19_gram267_right_eq box30328_19_gram268_checked box30328_19_gram271_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
