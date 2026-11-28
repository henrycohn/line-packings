module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box04.Bounds

/-! # Gram checks for row 27919 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram0_left.bind (run row27919Orientation.signs 8 0x92b63210b28721b5b175b78182717351))).map Grid.toRows)
private def box27919_4_gram1_run0 : Option (Grid 12) := box27919_4_gram1_run0Rows.map Grid.ofRows
private theorem box27919_4_gram1_run0_eq : (box27919_4_gram0_left.bind (run row27919Orientation.signs 8 0x92b63210b28721b5b175b78182717351)) = box27919_4_gram1_run0 := by decide +kernel

private theorem box27919_4_gram1_run : box27919_4_gram0_left.bind (run row27919Orientation.signs 8 0x92b63210b28721b5b175b78182717351) = box27919_4_gram1_run0 :=
  box27919_4_gram1_run0_eq

private def box27919_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram1_run0 0 0 3 7 (81782999132096) false).map Grid.toRows)
private def box27919_4_gram1_left : Option (Grid 12) := box27919_4_gram1_leftRows.map Grid.ofRows
private theorem box27919_4_gram1_left_eq : splitChild? row27919Orientation.signs box27919_4_gram1_run0 0 0 3 7 (81782999132096) false = box27919_4_gram1_left := by decide +kernel

private def box27919_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram1_run0 0 0 3 7 (81782999132096) true).map Grid.toRows)
private def box27919_4_gram1_right : Option (Grid 12) := box27919_4_gram1_rightRows.map Grid.ofRows
private theorem box27919_4_gram1_right_eq : splitChild? row27919Orientation.signs box27919_4_gram1_run0 0 0 3 7 (81782999132096) true = box27919_4_gram1_right := by decide +kernel

private theorem box27919_4_gram2_run : box27919_4_gram1_left.bind (run row27919Orientation.signs 0 0x0) = box27919_4_gram1_left :=
  run_from_zero row27919Orientation.signs 0 box27919_4_gram1_left

private def box27919_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram1_left 0 0 1 7 (-155163486422269) false).map Grid.toRows)
private def box27919_4_gram2_left : Option (Grid 12) := box27919_4_gram2_leftRows.map Grid.ofRows
private theorem box27919_4_gram2_left_eq : splitChild? row27919Orientation.signs box27919_4_gram1_left 0 0 1 7 (-155163486422269) false = box27919_4_gram2_left := by decide +kernel

private def box27919_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram1_left 0 0 1 7 (-155163486422269) true).map Grid.toRows)
private def box27919_4_gram2_right : Option (Grid 12) := box27919_4_gram2_rightRows.map Grid.ofRows
private theorem box27919_4_gram2_right_eq : splitChild? row27919Orientation.signs box27919_4_gram1_left 0 0 1 7 (-155163486422269) true = box27919_4_gram2_right := by decide +kernel

private def box27919_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram2_left.bind (run row27919Orientation.signs 2 0x80628271))).map Grid.toRows)
private def box27919_4_gram3_run0 : Option (Grid 12) := box27919_4_gram3_run0Rows.map Grid.ofRows
private theorem box27919_4_gram3_run0_eq : (box27919_4_gram2_left.bind (run row27919Orientation.signs 2 0x80628271)) = box27919_4_gram3_run0 := by decide +kernel

private theorem box27919_4_gram3_run : box27919_4_gram2_left.bind (run row27919Orientation.signs 2 0x80628271) = box27919_4_gram3_run0 :=
  box27919_4_gram3_run0_eq

def box27919_4_gram3 : Tree 12 := .close 2 0x80628271
private theorem box27919_4_gram3_checked : box27919_4_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram3_run (by decide +kernel)

private def box27919_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram2_right.bind (run row27919Orientation.signs 1 0xb175))).map Grid.toRows)
private def box27919_4_gram4_run0 : Option (Grid 12) := box27919_4_gram4_run0Rows.map Grid.ofRows
private theorem box27919_4_gram4_run0_eq : (box27919_4_gram2_right.bind (run row27919Orientation.signs 1 0xb175)) = box27919_4_gram4_run0 := by decide +kernel

private theorem box27919_4_gram4_run : box27919_4_gram2_right.bind (run row27919Orientation.signs 1 0xb175) = box27919_4_gram4_run0 :=
  box27919_4_gram4_run0_eq

private def box27919_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram4_run0 0 0 3 7 (49843969530003) false).map Grid.toRows)
private def box27919_4_gram4_left : Option (Grid 12) := box27919_4_gram4_leftRows.map Grid.ofRows
private theorem box27919_4_gram4_left_eq : splitChild? row27919Orientation.signs box27919_4_gram4_run0 0 0 3 7 (49843969530003) false = box27919_4_gram4_left := by decide +kernel

private def box27919_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram4_run0 0 0 3 7 (49843969530003) true).map Grid.toRows)
private def box27919_4_gram4_right : Option (Grid 12) := box27919_4_gram4_rightRows.map Grid.ofRows
private theorem box27919_4_gram4_right_eq : splitChild? row27919Orientation.signs box27919_4_gram4_run0 0 0 3 7 (49843969530003) true = box27919_4_gram4_right := by decide +kernel

private def box27919_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram4_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_4_gram5_run0 : Option (Grid 12) := box27919_4_gram5_run0Rows.map Grid.ofRows
private theorem box27919_4_gram5_run0_eq : (box27919_4_gram4_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_4_gram5_run0 := by decide +kernel

private theorem box27919_4_gram5_run : box27919_4_gram4_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_4_gram5_run0 :=
  box27919_4_gram5_run0_eq

private def box27919_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram5_run0 0 0 1 7 (-133466743861407) false).map Grid.toRows)
private def box27919_4_gram5_left : Option (Grid 12) := box27919_4_gram5_leftRows.map Grid.ofRows
private theorem box27919_4_gram5_left_eq : splitChild? row27919Orientation.signs box27919_4_gram5_run0 0 0 1 7 (-133466743861407) false = box27919_4_gram5_left := by decide +kernel

private def box27919_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram5_run0 0 0 1 7 (-133466743861407) true).map Grid.toRows)
private def box27919_4_gram5_right : Option (Grid 12) := box27919_4_gram5_rightRows.map Grid.ofRows
private theorem box27919_4_gram5_right_eq : splitChild? row27919Orientation.signs box27919_4_gram5_run0 0 0 1 7 (-133466743861407) true = box27919_4_gram5_right := by decide +kernel

private def box27919_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram5_left.bind (run row27919Orientation.signs 32 0x925365b2b32153219740213032105287b35282b14051403150219450435021303210528792b650732130321085b7b287975376b2b7514251405185415321502121303210b28721b5b175b78154714371827132717031))).map Grid.toRows)
private def box27919_4_gram6_run0 : Option (Grid 12) := box27919_4_gram6_run0Rows.map Grid.ofRows
private theorem box27919_4_gram6_run0_eq : (box27919_4_gram5_left.bind (run row27919Orientation.signs 32 0x925365b2b32153219740213032105287b35282b14051403150219450435021303210528792b650732130321085b7b287975376b2b7514251405185415321502121303210b28721b5b175b78154714371827132717031)) = box27919_4_gram6_run0 := by decide +kernel

private def box27919_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram6_run0.bind (run row27919Orientation.signs 11 0x925365b2b32153219740213032105287b35282b14051))).map Grid.toRows)
private def box27919_4_gram6_run32 : Option (Grid 12) := box27919_4_gram6_run32Rows.map Grid.ofRows
private theorem box27919_4_gram6_run32_eq : (box27919_4_gram6_run0.bind (run row27919Orientation.signs 11 0x925365b2b32153219740213032105287b35282b14051)) = box27919_4_gram6_run32 := by decide +kernel

private theorem box27919_4_gram6_run : box27919_4_gram5_left.bind (run row27919Orientation.signs 43 0x925365b2b32153219740213032105287b35282b14051403150219450435021303210528792b650732130321085b7b287975376b2b7514251405185415321502121303210b28721b5b175b78154714371827132717031) = box27919_4_gram6_run32 :=
  run_from_eq row27919Orientation.signs 32 11 0x925365b2b32153219740213032105287b35282b14051403150219450435021303210528792b650732130321085b7b287975376b2b7514251405185415321502121303210b28721b5b175b78154714371827132717031 box27919_4_gram6_run0_eq (box27919_4_gram6_run32_eq)

private def box27919_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram6_run32 0 0 3 7 (33874454728956) false).map Grid.toRows)
private def box27919_4_gram6_left : Option (Grid 12) := box27919_4_gram6_leftRows.map Grid.ofRows
private theorem box27919_4_gram6_left_eq : splitChild? row27919Orientation.signs box27919_4_gram6_run32 0 0 3 7 (33874454728956) false = box27919_4_gram6_left := by decide +kernel

private def box27919_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram6_run32 0 0 3 7 (33874454728956) true).map Grid.toRows)
private def box27919_4_gram6_right : Option (Grid 12) := box27919_4_gram6_rightRows.map Grid.ofRows
private theorem box27919_4_gram6_right_eq : splitChild? row27919Orientation.signs box27919_4_gram6_run32 0 0 3 7 (33874454728956) true = box27919_4_gram6_right := by decide +kernel

private def box27919_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram6_left.bind (run row27919Orientation.signs 32 0x321021a661b5a295a574a1746174a5737632a790a74063b964a96485a09496739073a0627632a031945097406320a3b963b9a2959673907360737632a2b1a541ba2163b9a194917397539653925365b291b2b35253219450974063b9527390735073965365b2b3529152403153219450974063b996b76387a573527390735073975343717031))).map Grid.toRows)
private def box27919_4_gram7_run0 : Option (Grid 12) := box27919_4_gram7_run0Rows.map Grid.ofRows
private theorem box27919_4_gram7_run0_eq : (box27919_4_gram6_left.bind (run row27919Orientation.signs 32 0x321021a661b5a295a574a1746174a5737632a790a74063b964a96485a09496739073a0627632a031945097406320a3b963b9a2959673907360737632a2b1a541ba2163b9a194917397539653925365b291b2b35253219450974063b9527390735073965365b2b3529152403153219450974063b996b76387a573527390735073975343717031)) = box27919_4_gram7_run0 := by decide +kernel

private def box27919_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram7_run0.bind (run row27919Orientation.signs 32 0x321021a661b5a295a574a1746174a5737632a790a74063b964a96485a09496739073a0627632a031945097406320a3b963b9a2959673907360737632a2b1a541ba2163b9a194))).map Grid.toRows)
private def box27919_4_gram7_run32 : Option (Grid 12) := box27919_4_gram7_run32Rows.map Grid.ofRows
private theorem box27919_4_gram7_run32_eq : (box27919_4_gram7_run0.bind (run row27919Orientation.signs 32 0x321021a661b5a295a574a1746174a5737632a790a74063b964a96485a09496739073a0627632a031945097406320a3b963b9a2959673907360737632a2b1a541ba2163b9a194)) = box27919_4_gram7_run32 := by decide +kernel

private def box27919_4_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram7_run32.bind (run row27919Orientation.signs 3 0x321021a661b5))).map Grid.toRows)
private def box27919_4_gram7_run64 : Option (Grid 12) := box27919_4_gram7_run64Rows.map Grid.ofRows
private theorem box27919_4_gram7_run64_eq : (box27919_4_gram7_run32.bind (run row27919Orientation.signs 3 0x321021a661b5)) = box27919_4_gram7_run64 := by decide +kernel

private theorem box27919_4_gram7_run : box27919_4_gram6_left.bind (run row27919Orientation.signs 67 0x321021a661b5a295a574a1746174a5737632a790a74063b964a96485a09496739073a0627632a031945097406320a3b963b9a2959673907360737632a2b1a541ba2163b9a194917397539653925365b291b2b35253219450974063b9527390735073965365b2b3529152403153219450974063b996b76387a573527390735073975343717031) = box27919_4_gram7_run64 :=
  run_from_eq row27919Orientation.signs 32 35 0x321021a661b5a295a574a1746174a5737632a790a74063b964a96485a09496739073a0627632a031945097406320a3b963b9a2959673907360737632a2b1a541ba2163b9a194917397539653925365b291b2b35253219450974063b9527390735073965365b2b3529152403153219450974063b996b76387a573527390735073975343717031 box27919_4_gram7_run0_eq (run_from_eq row27919Orientation.signs 32 3 0x321021a661b5a295a574a1746174a5737632a790a74063b964a96485a09496739073a0627632a031945097406320a3b963b9a2959673907360737632a2b1a541ba2163b9a194 box27919_4_gram7_run32_eq (box27919_4_gram7_run64_eq))

def box27919_4_gram7 : Tree 12 := .close 67 0x321021a661b5a295a574a1746174a5737632a790a74063b964a96485a09496739073a0627632a031945097406320a3b963b9a2959673907360737632a2b1a541ba2163b9a194917397539653925365b291b2b35253219450974063b9527390735073965365b2b3529152403153219450974063b996b76387a573527390735073975343717031
private theorem box27919_4_gram7_checked : box27919_4_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram7_run (by decide +kernel)

private def box27919_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram6_right.bind (run row27919Orientation.signs 32 0x926596a4965394536453925395b265b2437263526532b2814231532195402130321063b964a9528792b68175857382739073507396539253705396b265b24372b3526352b2814051423140318521b321532150219450435097402130632032105287827321739073507370536052437132717031))).map Grid.toRows)
private def box27919_4_gram8_run0 : Option (Grid 12) := box27919_4_gram8_run0Rows.map Grid.ofRows
private theorem box27919_4_gram8_run0_eq : (box27919_4_gram6_right.bind (run row27919Orientation.signs 32 0x926596a4965394536453925395b265b2437263526532b2814231532195402130321063b964a9528792b68175857382739073507396539253705396b265b24372b3526352b2814051423140318521b321532150219450435097402130632032105287827321739073507370536052437132717031)) = box27919_4_gram8_run0 := by decide +kernel

private def box27919_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram8_run0.bind (run row27919Orientation.signs 26 0x926596a4965394536453925395b265b2437263526532b2814231532195402130321063b964a9528792b681758573827390735073))).map Grid.toRows)
private def box27919_4_gram8_run32 : Option (Grid 12) := box27919_4_gram8_run32Rows.map Grid.ofRows
private theorem box27919_4_gram8_run32_eq : (box27919_4_gram8_run0.bind (run row27919Orientation.signs 26 0x926596a4965394536453925395b265b2437263526532b2814231532195402130321063b964a9528792b681758573827390735073)) = box27919_4_gram8_run32 := by decide +kernel

private theorem box27919_4_gram8_run : box27919_4_gram6_right.bind (run row27919Orientation.signs 58 0x926596a4965394536453925395b265b2437263526532b2814231532195402130321063b964a9528792b68175857382739073507396539253705396b265b24372b3526352b2814051423140318521b321532150219450435097402130632032105287827321739073507370536052437132717031) = box27919_4_gram8_run32 :=
  run_from_eq row27919Orientation.signs 32 26 0x926596a4965394536453925395b265b2437263526532b2814231532195402130321063b964a9528792b68175857382739073507396539253705396b265b24372b3526352b2814051423140318521b321532150219450435097402130632032105287827321739073507370536052437132717031 box27919_4_gram8_run0_eq (box27919_4_gram8_run32_eq)

def box27919_4_gram8 : Tree 12 := .close 58 0x926596a4965394536453925395b265b2437263526532b2814231532195402130321063b964a9528792b68175857382739073507396539253705396b265b24372b3526352b2814051423140318521b321532150219450435097402130632032105287827321739073507370536052437132717031
private theorem box27919_4_gram8_checked : box27919_4_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram8_run (by decide +kernel)

def box27919_4_gram6 : Tree 12 := .split 43 0x925365b2b32153219740213032105287b35282b14051403150219450435021303210528792b650732130321085b7b287975376b2b7514251405185415321502121303210b28721b5b175b78154714371827132717031 3 7 (33874454728956) box27919_4_gram7 box27919_4_gram8
private theorem box27919_4_gram6_checked : box27919_4_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram6_run box27919_4_gram6_left_eq box27919_4_gram6_right_eq box27919_4_gram7_checked box27919_4_gram8_checked

private def box27919_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471))).map Grid.toRows)
private def box27919_4_gram9_run0 : Option (Grid 12) := box27919_4_gram9_run0Rows.map Grid.ofRows
private theorem box27919_4_gram9_run0_eq : (box27919_4_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471)) = box27919_4_gram9_run0 := by decide +kernel

private theorem box27919_4_gram9_run : box27919_4_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471) = box27919_4_gram9_run0 :=
  box27919_4_gram9_run0_eq

private def box27919_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram9_run0 0 0 3 7 (33874454728956) false).map Grid.toRows)
private def box27919_4_gram9_left : Option (Grid 12) := box27919_4_gram9_leftRows.map Grid.ofRows
private theorem box27919_4_gram9_left_eq : splitChild? row27919Orientation.signs box27919_4_gram9_run0 0 0 3 7 (33874454728956) false = box27919_4_gram9_left := by decide +kernel

private def box27919_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram9_run0 0 0 3 7 (33874454728956) true).map Grid.toRows)
private def box27919_4_gram9_right : Option (Grid 12) := box27919_4_gram9_rightRows.map Grid.ofRows
private theorem box27919_4_gram9_right_eq : splitChild? row27919Orientation.signs box27919_4_gram9_run0 0 0 3 7 (33874454728956) true = box27919_4_gram9_right := by decide +kernel

private def box27919_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram9_left.bind (run row27919Orientation.signs 7 0x9173975353414031437553414371))).map Grid.toRows)
private def box27919_4_gram10_run0 : Option (Grid 12) := box27919_4_gram10_run0Rows.map Grid.ofRows
private theorem box27919_4_gram10_run0_eq : (box27919_4_gram9_left.bind (run row27919Orientation.signs 7 0x9173975353414031437553414371)) = box27919_4_gram10_run0 := by decide +kernel

private theorem box27919_4_gram10_run : box27919_4_gram9_left.bind (run row27919Orientation.signs 7 0x9173975353414031437553414371) = box27919_4_gram10_run0 :=
  box27919_4_gram10_run0_eq

private def box27919_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram10_run0 0 0 1 7 (-122618372580976) false).map Grid.toRows)
private def box27919_4_gram10_left : Option (Grid 12) := box27919_4_gram10_leftRows.map Grid.ofRows
private theorem box27919_4_gram10_left_eq : splitChild? row27919Orientation.signs box27919_4_gram10_run0 0 0 1 7 (-122618372580976) false = box27919_4_gram10_left := by decide +kernel

private def box27919_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram10_run0 0 0 1 7 (-122618372580976) true).map Grid.toRows)
private def box27919_4_gram10_right : Option (Grid 12) := box27919_4_gram10_rightRows.map Grid.ofRows
private theorem box27919_4_gram10_right_eq : splitChild? row27919Orientation.signs box27919_4_gram10_run0 0 0 1 7 (-122618372580976) true = box27919_4_gram10_right := by decide +kernel

private def box27919_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram10_left.bind (run row27919Orientation.signs 32 0xa3212130321021a992a532a5a395a574a17495739173a763a2539253a5327681a571a541a731a2319740213063b961a996b76387a395b375a574a1745273917390739753b35276b1a7915341403132709740b175a19452739173945391436152b7815471437132717031))).map Grid.toRows)
private def box27919_4_gram11_run0 : Option (Grid 12) := box27919_4_gram11_run0Rows.map Grid.ofRows
private theorem box27919_4_gram11_run0_eq : (box27919_4_gram10_left.bind (run row27919Orientation.signs 32 0xa3212130321021a992a532a5a395a574a17495739173a763a2539253a5327681a571a541a731a2319740213063b961a996b76387a395b375a574a1745273917390739753b35276b1a7915341403132709740b175a19452739173945391436152b7815471437132717031)) = box27919_4_gram11_run0 := by decide +kernel

private def box27919_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram11_run0.bind (run row27919Orientation.signs 21 0xa3212130321021a992a532a5a395a574a17495739173a763a2539253a5327681a571a541a731a2319740))).map Grid.toRows)
private def box27919_4_gram11_run32 : Option (Grid 12) := box27919_4_gram11_run32Rows.map Grid.ofRows
private theorem box27919_4_gram11_run32_eq : (box27919_4_gram11_run0.bind (run row27919Orientation.signs 21 0xa3212130321021a992a532a5a395a574a17495739173a763a2539253a5327681a571a541a731a2319740)) = box27919_4_gram11_run32 := by decide +kernel

private theorem box27919_4_gram11_run : box27919_4_gram10_left.bind (run row27919Orientation.signs 53 0xa3212130321021a992a532a5a395a574a17495739173a763a2539253a5327681a571a541a731a2319740213063b961a996b76387a395b375a574a1745273917390739753b35276b1a7915341403132709740b175a19452739173945391436152b7815471437132717031) = box27919_4_gram11_run32 :=
  run_from_eq row27919Orientation.signs 32 21 0xa3212130321021a992a532a5a395a574a17495739173a763a2539253a5327681a571a541a731a2319740213063b961a996b76387a395b375a574a1745273917390739753b35276b1a7915341403132709740b175a19452739173945391436152b7815471437132717031 box27919_4_gram11_run0_eq (box27919_4_gram11_run32_eq)

def box27919_4_gram11 : Tree 12 := .close 53 0xa3212130321021a992a532a5a395a574a17495739173a763a2539253a5327681a571a541a731a2319740213063b961a996b76387a395b375a574a1745273917390739753b35276b1a7915341403132709740b175a19452739173945391436152b7815471437132717031
private theorem box27919_4_gram11_checked : box27919_4_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram11_run (by decide +kernel)

private def box27919_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram10_right.bind (run row27919Orientation.signs 22 0x312021a992a532a5a395a295a574a1745273917397539253a791534132709740a19494539143547143717031))).map Grid.toRows)
private def box27919_4_gram12_run0 : Option (Grid 12) := box27919_4_gram12_run0Rows.map Grid.ofRows
private theorem box27919_4_gram12_run0_eq : (box27919_4_gram10_right.bind (run row27919Orientation.signs 22 0x312021a992a532a5a395a295a574a1745273917397539253a791534132709740a19494539143547143717031)) = box27919_4_gram12_run0 := by decide +kernel

private theorem box27919_4_gram12_run : box27919_4_gram10_right.bind (run row27919Orientation.signs 22 0x312021a992a532a5a395a295a574a1745273917397539253a791534132709740a19494539143547143717031) = box27919_4_gram12_run0 :=
  box27919_4_gram12_run0_eq

def box27919_4_gram12 : Tree 12 := .close 22 0x312021a992a532a5a395a295a574a1745273917397539253a791534132709740a19494539143547143717031
private theorem box27919_4_gram12_checked : box27919_4_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram12_run (by decide +kernel)

def box27919_4_gram10 : Tree 12 := .split 7 0x9173975353414031437553414371 1 7 (-122618372580976) box27919_4_gram11 box27919_4_gram12
private theorem box27919_4_gram10_checked : box27919_4_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram10_run box27919_4_gram10_left_eq box27919_4_gram10_right_eq box27919_4_gram11_checked box27919_4_gram12_checked

private def box27919_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram9_right.bind (run row27919Orientation.signs 7 0x3210534140312130975343713271))).map Grid.toRows)
private def box27919_4_gram13_run0 : Option (Grid 12) := box27919_4_gram13_run0Rows.map Grid.ofRows
private theorem box27919_4_gram13_run0_eq : (box27919_4_gram9_right.bind (run row27919Orientation.signs 7 0x3210534140312130975343713271)) = box27919_4_gram13_run0 := by decide +kernel

private theorem box27919_4_gram13_run : box27919_4_gram9_right.bind (run row27919Orientation.signs 7 0x3210534140312130975343713271) = box27919_4_gram13_run0 :=
  box27919_4_gram13_run0_eq

private def box27919_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram13_run0 0 0 1 7 (-122618372580976) false).map Grid.toRows)
private def box27919_4_gram13_left : Option (Grid 12) := box27919_4_gram13_leftRows.map Grid.ofRows
private theorem box27919_4_gram13_left_eq : splitChild? row27919Orientation.signs box27919_4_gram13_run0 0 0 1 7 (-122618372580976) false = box27919_4_gram13_left := by decide +kernel

private def box27919_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram13_run0 0 0 1 7 (-122618372580976) true).map Grid.toRows)
private def box27919_4_gram13_right : Option (Grid 12) := box27919_4_gram13_rightRows.map Grid.ofRows
private theorem box27919_4_gram13_right_eq : splitChild? row27919Orientation.signs box27919_4_gram13_run0 0 0 1 7 (-122618372580976) true = box27919_4_gram13_right := by decide +kernel

private def box27919_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram13_left.bind (run row27919Orientation.signs 32 0x95a2a592a562a532a395a2959253a54365b2a5323210528792b6b2a6a395a2958573827352739253a543ba2185402130321092b6a395a1945273917397539453a543b281a541854153414031502197402130b175a394a1949073807394539143b78154714371827132717031))).map Grid.toRows)
private def box27919_4_gram14_run0 : Option (Grid 12) := box27919_4_gram14_run0Rows.map Grid.ofRows
private theorem box27919_4_gram14_run0_eq : (box27919_4_gram13_left.bind (run row27919Orientation.signs 32 0x95a2a592a562a532a395a2959253a54365b2a5323210528792b6b2a6a395a2958573827352739253a543ba2185402130321092b6a395a1945273917397539453a543b281a541854153414031502197402130b175a394a1949073807394539143b78154714371827132717031)) = box27919_4_gram14_run0 := by decide +kernel

private def box27919_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram14_run0.bind (run row27919Orientation.signs 22 0x95a2a592a562a532a395a2959253a54365b2a5323210528792b6b2a6a395a2958573827352739253a543ba21))).map Grid.toRows)
private def box27919_4_gram14_run32 : Option (Grid 12) := box27919_4_gram14_run32Rows.map Grid.ofRows
private theorem box27919_4_gram14_run32_eq : (box27919_4_gram14_run0.bind (run row27919Orientation.signs 22 0x95a2a592a562a532a395a2959253a54365b2a5323210528792b6b2a6a395a2958573827352739253a543ba21)) = box27919_4_gram14_run32 := by decide +kernel

private theorem box27919_4_gram14_run : box27919_4_gram13_left.bind (run row27919Orientation.signs 54 0x95a2a592a562a532a395a2959253a54365b2a5323210528792b6b2a6a395a2958573827352739253a543ba2185402130321092b6a395a1945273917397539453a543b281a541854153414031502197402130b175a394a1949073807394539143b78154714371827132717031) = box27919_4_gram14_run32 :=
  run_from_eq row27919Orientation.signs 32 22 0x95a2a592a562a532a395a2959253a54365b2a5323210528792b6b2a6a395a2958573827352739253a543ba2185402130321092b6a395a1945273917397539453a543b281a541854153414031502197402130b175a394a1949073807394539143b78154714371827132717031 box27919_4_gram14_run0_eq (box27919_4_gram14_run32_eq)

def box27919_4_gram14 : Tree 12 := .close 54 0x95a2a592a562a532a395a2959253a54365b2a5323210528792b6b2a6a395a2958573827352739253a543ba2185402130321092b6a395a1945273917397539453a543b281a541854153414031502197402130b175a394a1949073807394539143b78154714371827132717031
private theorem box27919_4_gram14_checked : box27919_4_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram14_run (by decide +kernel)

private def box27919_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram13_right.bind (run row27919Orientation.signs 32 0xa73232a13271a790a7402130972092a532a5a395a095a574a1749073a062a532a7909740a5405287a395a09490739453a253a543a0626052a79185415041a03140315021974021305287a395a295847543758175a574857382735273907397539453a2539253a543a7918571a54185415341403132709740a394a194527391739753945391435471537143717031))).map Grid.toRows)
private def box27919_4_gram15_run0 : Option (Grid 12) := box27919_4_gram15_run0Rows.map Grid.ofRows
private theorem box27919_4_gram15_run0_eq : (box27919_4_gram13_right.bind (run row27919Orientation.signs 32 0xa73232a13271a790a7402130972092a532a5a395a095a574a1749073a062a532a7909740a5405287a395a09490739453a253a543a0626052a79185415041a03140315021974021305287a395a295847543758175a574857382735273907397539453a2539253a543a7918571a54185415341403132709740a394a194527391739753945391435471537143717031)) = box27919_4_gram15_run0 := by decide +kernel

private def box27919_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram15_run0.bind (run row27919Orientation.signs 32 0xa73232a13271a790a7402130972092a532a5a395a095a574a1749073a062a532a7909740a5405287a395a09490739453a253a543a0626052a79185415041a03140315021974021305287a395a295))).map Grid.toRows)
private def box27919_4_gram15_run32 : Option (Grid 12) := box27919_4_gram15_run32Rows.map Grid.ofRows
private theorem box27919_4_gram15_run32_eq : (box27919_4_gram15_run0.bind (run row27919Orientation.signs 32 0xa73232a13271a790a7402130972092a532a5a395a095a574a1749073a062a532a7909740a5405287a395a09490739453a253a543a0626052a79185415041a03140315021974021305287a395a295)) = box27919_4_gram15_run32 := by decide +kernel

private def box27919_4_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram15_run32.bind (run row27919Orientation.signs 7 0xa73232a13271a790a74021309720))).map Grid.toRows)
private def box27919_4_gram15_run64 : Option (Grid 12) := box27919_4_gram15_run64Rows.map Grid.ofRows
private theorem box27919_4_gram15_run64_eq : (box27919_4_gram15_run32.bind (run row27919Orientation.signs 7 0xa73232a13271a790a74021309720)) = box27919_4_gram15_run64 := by decide +kernel

private theorem box27919_4_gram15_run : box27919_4_gram13_right.bind (run row27919Orientation.signs 71 0xa73232a13271a790a7402130972092a532a5a395a095a574a1749073a062a532a7909740a5405287a395a09490739453a253a543a0626052a79185415041a03140315021974021305287a395a295847543758175a574857382735273907397539453a2539253a543a7918571a54185415341403132709740a394a194527391739753945391435471537143717031) = box27919_4_gram15_run64 :=
  run_from_eq row27919Orientation.signs 32 39 0xa73232a13271a790a7402130972092a532a5a395a095a574a1749073a062a532a7909740a5405287a395a09490739453a253a543a0626052a79185415041a03140315021974021305287a395a295847543758175a574857382735273907397539453a2539253a543a7918571a54185415341403132709740a394a194527391739753945391435471537143717031 box27919_4_gram15_run0_eq (run_from_eq row27919Orientation.signs 32 7 0xa73232a13271a790a7402130972092a532a5a395a095a574a1749073a062a532a7909740a5405287a395a09490739453a253a543a0626052a79185415041a03140315021974021305287a395a295 box27919_4_gram15_run32_eq (box27919_4_gram15_run64_eq))

def box27919_4_gram15 : Tree 12 := .close 71 0xa73232a13271a790a7402130972092a532a5a395a095a574a1749073a062a532a7909740a5405287a395a09490739453a253a543a0626052a79185415041a03140315021974021305287a395a295847543758175a574857382735273907397539453a2539253a543a7918571a54185415341403132709740a394a194527391739753945391435471537143717031
private theorem box27919_4_gram15_checked : box27919_4_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram15_run (by decide +kernel)

def box27919_4_gram13 : Tree 12 := .split 7 0x3210534140312130975343713271 1 7 (-122618372580976) box27919_4_gram14 box27919_4_gram15
private theorem box27919_4_gram13_checked : box27919_4_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram13_run box27919_4_gram13_left_eq box27919_4_gram13_right_eq box27919_4_gram14_checked box27919_4_gram15_checked

def box27919_4_gram9 : Tree 12 := .split 3 0x945043755471 3 7 (33874454728956) box27919_4_gram10 box27919_4_gram13
private theorem box27919_4_gram9_checked : box27919_4_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram9_run box27919_4_gram9_left_eq box27919_4_gram9_right_eq box27919_4_gram10_checked box27919_4_gram13_checked

def box27919_4_gram5 : Tree 12 := .split 1 0x9783 1 7 (-133466743861407) box27919_4_gram6 box27919_4_gram9
private theorem box27919_4_gram5_checked : box27919_4_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram5_run box27919_4_gram5_left_eq box27919_4_gram5_right_eq box27919_4_gram6_checked box27919_4_gram9_checked

private def box27919_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram4_right.bind (run row27919Orientation.signs 14 0x3210b281852153215021213032108273213032102130321021303271))).map Grid.toRows)
private def box27919_4_gram16_run0 : Option (Grid 12) := box27919_4_gram16_run0Rows.map Grid.ofRows
private theorem box27919_4_gram16_run0_eq : (box27919_4_gram4_right.bind (run row27919Orientation.signs 14 0x3210b281852153215021213032108273213032102130321021303271)) = box27919_4_gram16_run0 := by decide +kernel

private theorem box27919_4_gram16_run : box27919_4_gram4_right.bind (run row27919Orientation.signs 14 0x3210b281852153215021213032108273213032102130321021303271) = box27919_4_gram16_run0 :=
  box27919_4_gram16_run0_eq

private def box27919_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram16_run0 0 0 1 7 (-133466743861407) false).map Grid.toRows)
private def box27919_4_gram16_left : Option (Grid 12) := box27919_4_gram16_leftRows.map Grid.ofRows
private theorem box27919_4_gram16_left_eq : splitChild? row27919Orientation.signs box27919_4_gram16_run0 0 0 1 7 (-133466743861407) false = box27919_4_gram16_left := by decide +kernel

private def box27919_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram16_run0 0 0 1 7 (-133466743861407) true).map Grid.toRows)
private def box27919_4_gram16_right : Option (Grid 12) := box27919_4_gram16_rightRows.map Grid.ofRows
private theorem box27919_4_gram16_right_eq : splitChild? row27919Orientation.signs box27919_4_gram16_run0 0 0 1 7 (-133466743861407) true = box27919_4_gram16_right := by decide +kernel

private def box27919_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram16_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_4_gram17_run0 : Option (Grid 12) := box27919_4_gram17_run0Rows.map Grid.ofRows
private theorem box27919_4_gram17_run0_eq : (box27919_4_gram16_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_4_gram17_run0 := by decide +kernel

private theorem box27919_4_gram17_run : box27919_4_gram16_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_4_gram17_run0 :=
  box27919_4_gram17_run0_eq

def box27919_4_gram17 : Tree 12 := .close 1 0x3271
private theorem box27919_4_gram17_checked : box27919_4_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram17_run (by decide +kernel)

private def box27919_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram16_right.bind (run row27919Orientation.signs 7 0x8541403143505073547143717031))).map Grid.toRows)
private def box27919_4_gram18_run0 : Option (Grid 12) := box27919_4_gram18_run0Rows.map Grid.ofRows
private theorem box27919_4_gram18_run0_eq : (box27919_4_gram16_right.bind (run row27919Orientation.signs 7 0x8541403143505073547143717031)) = box27919_4_gram18_run0 := by decide +kernel

private theorem box27919_4_gram18_run : box27919_4_gram16_right.bind (run row27919Orientation.signs 7 0x8541403143505073547143717031) = box27919_4_gram18_run0 :=
  box27919_4_gram18_run0_eq

private def box27919_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram18_run0 0 0 3 7 (65813484331049) false).map Grid.toRows)
private def box27919_4_gram18_left : Option (Grid 12) := box27919_4_gram18_leftRows.map Grid.ofRows
private theorem box27919_4_gram18_left_eq : splitChild? row27919Orientation.signs box27919_4_gram18_run0 0 0 3 7 (65813484331049) false = box27919_4_gram18_left := by decide +kernel

private def box27919_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram18_run0 0 0 3 7 (65813484331049) true).map Grid.toRows)
private def box27919_4_gram18_right : Option (Grid 12) := box27919_4_gram18_rightRows.map Grid.ofRows
private theorem box27919_4_gram18_right_eq : splitChild? row27919Orientation.signs box27919_4_gram18_run0 0 0 3 7 (65813484331049) true = box27919_4_gram18_right := by decide +kernel

private def box27919_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram18_left.bind (run row27919Orientation.signs 7 0x8573915242515321528785739253))).map Grid.toRows)
private def box27919_4_gram19_run0 : Option (Grid 12) := box27919_4_gram19_run0Rows.map Grid.ofRows
private theorem box27919_4_gram19_run0_eq : (box27919_4_gram18_left.bind (run row27919Orientation.signs 7 0x8573915242515321528785739253)) = box27919_4_gram19_run0 := by decide +kernel

private theorem box27919_4_gram19_run : box27919_4_gram18_left.bind (run row27919Orientation.signs 7 0x8573915242515321528785739253) = box27919_4_gram19_run0 :=
  box27919_4_gram19_run0_eq

private def box27919_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram19_run0 0 0 1 7 (-122618372580976) false).map Grid.toRows)
private def box27919_4_gram19_left : Option (Grid 12) := box27919_4_gram19_leftRows.map Grid.ofRows
private theorem box27919_4_gram19_left_eq : splitChild? row27919Orientation.signs box27919_4_gram19_run0 0 0 1 7 (-122618372580976) false = box27919_4_gram19_left := by decide +kernel

private def box27919_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram19_run0 0 0 1 7 (-122618372580976) true).map Grid.toRows)
private def box27919_4_gram19_right : Option (Grid 12) := box27919_4_gram19_rightRows.map Grid.ofRows
private theorem box27919_4_gram19_right_eq : splitChild? row27919Orientation.signs box27919_4_gram19_run0 0 0 1 7 (-122618372580976) true = box27919_4_gram19_right := by decide +kernel

private def box27919_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram19_left.bind (run row27919Orientation.signs 32 0x95a2a592a562a53232105287a395a29592a4a3948573827394539253a54365b24372b2814251a54185415321213032105287b1758175a394a194217394534372b78154714371827142713271))).map Grid.toRows)
private def box27919_4_gram20_run0 : Option (Grid 12) := box27919_4_gram20_run0Rows.map Grid.ofRows
private theorem box27919_4_gram20_run0_eq : (box27919_4_gram19_left.bind (run row27919Orientation.signs 32 0x95a2a592a562a53232105287a395a29592a4a3948573827394539253a54365b24372b2814251a54185415321213032105287b1758175a394a194217394534372b78154714371827142713271)) = box27919_4_gram20_run0 := by decide +kernel

private def box27919_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram20_run0.bind (run row27919Orientation.signs 6 0x95a2a592a562a53232105287))).map Grid.toRows)
private def box27919_4_gram20_run32 : Option (Grid 12) := box27919_4_gram20_run32Rows.map Grid.ofRows
private theorem box27919_4_gram20_run32_eq : (box27919_4_gram20_run0.bind (run row27919Orientation.signs 6 0x95a2a592a562a53232105287)) = box27919_4_gram20_run32 := by decide +kernel

private theorem box27919_4_gram20_run : box27919_4_gram19_left.bind (run row27919Orientation.signs 38 0x95a2a592a562a53232105287a395a29592a4a3948573827394539253a54365b24372b2814251a54185415321213032105287b1758175a394a194217394534372b78154714371827142713271) = box27919_4_gram20_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0x95a2a592a562a53232105287a395a29592a4a3948573827394539253a54365b24372b2814251a54185415321213032105287b1758175a394a194217394534372b78154714371827142713271 box27919_4_gram20_run0_eq (box27919_4_gram20_run32_eq)

def box27919_4_gram20 : Tree 12 := .close 38 0x95a2a592a562a53232105287a395a29592a4a3948573827394539253a54365b24372b2814251a54185415321213032105287b1758175a394a194217394534372b78154714371827142713271
private theorem box27919_4_gram20_checked : box27919_4_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram20_run (by decide +kernel)

private def box27919_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram19_right.bind (run row27919Orientation.signs 32 0x95a2a530a395a053a543a0626052a532a395a29592a4a2539253a543a0315287a395a394a194857350739453a5434251a54185415341a394a1949453547143717031))).map Grid.toRows)
private def box27919_4_gram21_run0 : Option (Grid 12) := box27919_4_gram21_run0Rows.map Grid.ofRows
private theorem box27919_4_gram21_run0_eq : (box27919_4_gram19_right.bind (run row27919Orientation.signs 32 0x95a2a530a395a053a543a0626052a532a395a29592a4a2539253a543a0315287a395a394a194857350739453a5434251a54185415341a394a1949453547143717031)) = box27919_4_gram21_run0 := by decide +kernel

private def box27919_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram21_run0.bind (run row27919Orientation.signs 1 0x95a2))).map Grid.toRows)
private def box27919_4_gram21_run32 : Option (Grid 12) := box27919_4_gram21_run32Rows.map Grid.ofRows
private theorem box27919_4_gram21_run32_eq : (box27919_4_gram21_run0.bind (run row27919Orientation.signs 1 0x95a2)) = box27919_4_gram21_run32 := by decide +kernel

private theorem box27919_4_gram21_run : box27919_4_gram19_right.bind (run row27919Orientation.signs 33 0x95a2a530a395a053a543a0626052a532a395a29592a4a2539253a543a0315287a395a394a194857350739453a5434251a54185415341a394a1949453547143717031) = box27919_4_gram21_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x95a2a530a395a053a543a0626052a532a395a29592a4a2539253a543a0315287a395a394a194857350739453a5434251a54185415341a394a1949453547143717031 box27919_4_gram21_run0_eq (box27919_4_gram21_run32_eq)

def box27919_4_gram21 : Tree 12 := .close 33 0x95a2a530a395a053a543a0626052a532a395a29592a4a2539253a543a0315287a395a394a194857350739453a5434251a54185415341a394a1949453547143717031
private theorem box27919_4_gram21_checked : box27919_4_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram21_run (by decide +kernel)

def box27919_4_gram19 : Tree 12 := .split 7 0x8573915242515321528785739253 1 7 (-122618372580976) box27919_4_gram20 box27919_4_gram21
private theorem box27919_4_gram19_checked : box27919_4_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram19_run box27919_4_gram19_left_eq box27919_4_gram19_right_eq box27919_4_gram20_checked box27919_4_gram21_checked

private def box27919_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram18_right.bind (run row27919Orientation.signs 32 0x9152913221303210528792b685739653925365b2b28185417321532121306320321063b9b3875287b785968398738573827397536352b152605281325032b281b32153219870213063208120321052876084978385738273217380739753703232717031))).map Grid.toRows)
private def box27919_4_gram22_run0 : Option (Grid 12) := box27919_4_gram22_run0Rows.map Grid.ofRows
private theorem box27919_4_gram22_run0_eq : (box27919_4_gram18_right.bind (run row27919Orientation.signs 32 0x9152913221303210528792b685739653925365b2b28185417321532121306320321063b9b3875287b785968398738573827397536352b152605281325032b281b32153219870213063208120321052876084978385738273217380739753703232717031)) = box27919_4_gram22_run0 := by decide +kernel

private def box27919_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram22_run0.bind (run row27919Orientation.signs 18 0x9152913221303210528792b685739653925365b2b28185417321532121306320321063b9))).map Grid.toRows)
private def box27919_4_gram22_run32 : Option (Grid 12) := box27919_4_gram22_run32Rows.map Grid.ofRows
private theorem box27919_4_gram22_run32_eq : (box27919_4_gram22_run0.bind (run row27919Orientation.signs 18 0x9152913221303210528792b685739653925365b2b28185417321532121306320321063b9)) = box27919_4_gram22_run32 := by decide +kernel

private theorem box27919_4_gram22_run : box27919_4_gram18_right.bind (run row27919Orientation.signs 50 0x9152913221303210528792b685739653925365b2b28185417321532121306320321063b9b3875287b785968398738573827397536352b152605281325032b281b32153219870213063208120321052876084978385738273217380739753703232717031) = box27919_4_gram22_run32 :=
  run_from_eq row27919Orientation.signs 32 18 0x9152913221303210528792b685739653925365b2b28185417321532121306320321063b9b3875287b785968398738573827397536352b152605281325032b281b32153219870213063208120321052876084978385738273217380739753703232717031 box27919_4_gram22_run0_eq (box27919_4_gram22_run32_eq)

def box27919_4_gram22 : Tree 12 := .close 50 0x9152913221303210528792b685739653925365b2b28185417321532121306320321063b9b3875287b785968398738573827397536352b152605281325032b281b32153219870213063208120321052876084978385738273217380739753703232717031
private theorem box27919_4_gram22_checked : box27919_4_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram22_run (by decide +kernel)

def box27919_4_gram18 : Tree 12 := .split 7 0x8541403143505073547143717031 3 7 (65813484331049) box27919_4_gram19 box27919_4_gram22
private theorem box27919_4_gram18_checked : box27919_4_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram18_run box27919_4_gram18_left_eq box27919_4_gram18_right_eq box27919_4_gram19_checked box27919_4_gram22_checked

def box27919_4_gram16 : Tree 12 := .split 14 0x3210b281852153215021213032108273213032102130321021303271 1 7 (-133466743861407) box27919_4_gram17 box27919_4_gram18
private theorem box27919_4_gram16_checked : box27919_4_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram16_run box27919_4_gram16_left_eq box27919_4_gram16_right_eq box27919_4_gram17_checked box27919_4_gram18_checked

def box27919_4_gram4 : Tree 12 := .split 1 0xb175 3 7 (49843969530003) box27919_4_gram5 box27919_4_gram16
private theorem box27919_4_gram4_checked : box27919_4_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram4_run box27919_4_gram4_left_eq box27919_4_gram4_right_eq box27919_4_gram5_checked box27919_4_gram16_checked

def box27919_4_gram2 : Tree 12 := .split 0 0x0 1 7 (-155163486422269) box27919_4_gram3 box27919_4_gram4
private theorem box27919_4_gram2_checked : box27919_4_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram2_run box27919_4_gram2_left_eq box27919_4_gram2_right_eq box27919_4_gram3_checked box27919_4_gram4_checked

private def box27919_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram1_right.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_4_gram23_run0 : Option (Grid 12) := box27919_4_gram23_run0Rows.map Grid.ofRows
private theorem box27919_4_gram23_run0_eq : (box27919_4_gram1_right.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_4_gram23_run0 := by decide +kernel

private theorem box27919_4_gram23_run : box27919_4_gram1_right.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_4_gram23_run0 :=
  box27919_4_gram23_run0_eq

def box27919_4_gram23 : Tree 12 := .close 3 0x321021733271
private theorem box27919_4_gram23_checked : box27919_4_gram23.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram23_run (by decide +kernel)

def box27919_4_gram1 : Tree 12 := .split 8 0x92b63210b28721b5b175b78182717351 3 7 (81782999132096) box27919_4_gram2 box27919_4_gram23
theorem box27919_4_gram1_checked : box27919_4_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram1_run box27919_4_gram1_left_eq box27919_4_gram1_right_eq box27919_4_gram2_checked box27919_4_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
