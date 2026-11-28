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
private def box30328_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram18_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_14_gram30_run0 : Option (Grid 12) := box30328_14_gram30_run0Rows.map Grid.ofRows
private theorem box30328_14_gram30_run0_eq : (box30328_14_gram18_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_14_gram30_run0 := by decide +kernel

private theorem box30328_14_gram30_run : box30328_14_gram18_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_14_gram30_run0 :=
  box30328_14_gram30_run0_eq

private def box30328_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram30_run0 0 0 0 7 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram30_left : Option (Grid 12) := box30328_14_gram30_leftRows.map Grid.ofRows
private theorem box30328_14_gram30_left_eq : splitChild? row30328Orientation.signs box30328_14_gram30_run0 0 0 0 7 (90676120585678) false = box30328_14_gram30_left := by decide +kernel

private def box30328_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram30_run0 0 0 0 7 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram30_right : Option (Grid 12) := box30328_14_gram30_rightRows.map Grid.ofRows
private theorem box30328_14_gram30_right_eq : splitChild? row30328Orientation.signs box30328_14_gram30_run0 0 0 0 7 (90676120585678) true = box30328_14_gram30_right := by decide +kernel

private theorem box30328_14_gram31_run : box30328_14_gram30_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram30_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram30_left

private def box30328_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram30_left 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram31_left : Option (Grid 12) := box30328_14_gram31_leftRows.map Grid.ofRows
private theorem box30328_14_gram31_left_eq : splitChild? row30328Orientation.signs box30328_14_gram30_left 0 0 5 7 (-184730199710416) false = box30328_14_gram31_left := by decide +kernel

private def box30328_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram30_left 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram31_right : Option (Grid 12) := box30328_14_gram31_rightRows.map Grid.ofRows
private theorem box30328_14_gram31_right_eq : splitChild? row30328Orientation.signs box30328_14_gram30_left 0 0 5 7 (-184730199710416) true = box30328_14_gram31_right := by decide +kernel

private def box30328_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram31_left.bind (run row30328Orientation.signs 32 0x917671a5a195768591849563865397a293a253829872937291729362815287328532653263b8658792a6937682768653a253825397a2a37261728732a63263b882b692a68653a253a3726372a6b065b05320321031707120b210721053b731b7a0726072b071b3a0ba70217072b571a5b073a672a372b052b271a051b3a0a3703270a120721071a5b073b3a2a372a072b052a05132707120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_14_gram32_run0 : Option (Grid 12) := box30328_14_gram32_run0Rows.map Grid.ofRows
private theorem box30328_14_gram32_run0_eq : (box30328_14_gram31_left.bind (run row30328Orientation.signs 32 0x917671a5a195768591849563865397a293a253829872937291729362815287328532653263b8658792a6937682768653a253825397a2a37261728732a63263b882b692a68653a253a3726372a6b065b05320321031707120b210721053b731b7a0726072b071b3a0ba70217072b571a5b073a672a372b052b271a051b3a0a3703270a120721071a5b073b3a2a372a072b052a05132707120721072b5a1b5b2a571a5ba75)) = box30328_14_gram32_run0 := by decide +kernel

private def box30328_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram32_run0.bind (run row30328Orientation.signs 32 0x917671a5a195768591849563865397a293a253829872937291729362815287328532653263b8658792a6937682768653a253825397a2a37261728732a63263b882b692a68653a253a3726372a6b065b05320321031707120b210721053b731b7a0726072))).map Grid.toRows)
private def box30328_14_gram32_run32 : Option (Grid 12) := box30328_14_gram32_run32Rows.map Grid.ofRows
private theorem box30328_14_gram32_run32_eq : (box30328_14_gram32_run0.bind (run row30328Orientation.signs 32 0x917671a5a195768591849563865397a293a253829872937291729362815287328532653263b8658792a6937682768653a253825397a2a37261728732a63263b882b692a68653a253a3726372a6b065b05320321031707120b210721053b731b7a0726072)) = box30328_14_gram32_run32 := by decide +kernel

private def box30328_14_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram32_run32.bind (run row30328Orientation.signs 18 0x917671a5a195768591849563865397a293a2538298729372917293628152873285326532))).map Grid.toRows)
private def box30328_14_gram32_run64 : Option (Grid 12) := box30328_14_gram32_run64Rows.map Grid.ofRows
private theorem box30328_14_gram32_run64_eq : (box30328_14_gram32_run32.bind (run row30328Orientation.signs 18 0x917671a5a195768591849563865397a293a2538298729372917293628152873285326532)) = box30328_14_gram32_run64 := by decide +kernel

private theorem box30328_14_gram32_run : box30328_14_gram31_left.bind (run row30328Orientation.signs 82 0x917671a5a195768591849563865397a293a253829872937291729362815287328532653263b8658792a6937682768653a253825397a2a37261728732a63263b882b692a68653a253a3726372a6b065b05320321031707120b210721053b731b7a0726072b071b3a0ba70217072b571a5b073a672a372b052b271a051b3a0a3703270a120721071a5b073b3a2a372a072b052a05132707120721072b5a1b5b2a571a5ba75) = box30328_14_gram32_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x917671a5a195768591849563865397a293a253829872937291729362815287328532653263b8658792a6937682768653a253825397a2a37261728732a63263b882b692a68653a253a3726372a6b065b05320321031707120b210721053b731b7a0726072b071b3a0ba70217072b571a5b073a672a372b052b271a051b3a0a3703270a120721071a5b073b3a2a372a072b052a05132707120721072b5a1b5b2a571a5ba75 box30328_14_gram32_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x917671a5a195768591849563865397a293a253829872937291729362815287328532653263b8658792a6937682768653a253825397a2a37261728732a63263b882b692a68653a253a3726372a6b065b05320321031707120b210721053b731b7a0726072 box30328_14_gram32_run32_eq (box30328_14_gram32_run64_eq))

def box30328_14_gram32 : Tree 12 := .close 82 0x917671a5a195768591849563865397a293a253829872937291729362815287328532653263b8658792a6937682768653a253825397a2a37261728732a63263b882b692a68653a253a3726372a6b065b05320321031707120b210721053b731b7a0726072b071b3a0ba70217072b571a5b073a672a372b052b271a051b3a0a3703270a120721071a5b073b3a2a372a072b052a05132707120721072b5a1b5b2a571a5ba75
private theorem box30328_14_gram32_checked : box30328_14_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram32_run (by decide +kernel)

private def box30328_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram31_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_14_gram33_run0 : Option (Grid 12) := box30328_14_gram33_run0Rows.map Grid.ofRows
private theorem box30328_14_gram33_run0_eq : (box30328_14_gram31_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75)) = box30328_14_gram33_run0 := by decide +kernel

private theorem box30328_14_gram33_run : box30328_14_gram31_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75) = box30328_14_gram33_run0 :=
  box30328_14_gram33_run0_eq

def box30328_14_gram33 : Tree 12 := .close 9 0xa075a072a051721072b5a1b5b2a571a5ba75
private theorem box30328_14_gram33_checked : box30328_14_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram33_run (by decide +kernel)

def box30328_14_gram31 : Tree 12 := .split 0 0x0 5 7 (-184730199710416) box30328_14_gram32 box30328_14_gram33
private theorem box30328_14_gram31_checked : box30328_14_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram31_run box30328_14_gram31_left_eq box30328_14_gram31_right_eq box30328_14_gram32_checked box30328_14_gram33_checked

private def box30328_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram30_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_14_gram34_run0 : Option (Grid 12) := box30328_14_gram34_run0Rows.map Grid.ofRows
private theorem box30328_14_gram34_run0_eq : (box30328_14_gram30_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_14_gram34_run0 := by decide +kernel

private theorem box30328_14_gram34_run : box30328_14_gram30_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_14_gram34_run0 :=
  box30328_14_gram34_run0_eq

private def box30328_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram34_run0 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram34_left : Option (Grid 12) := box30328_14_gram34_leftRows.map Grid.ofRows
private theorem box30328_14_gram34_left_eq : splitChild? row30328Orientation.signs box30328_14_gram34_run0 0 0 5 7 (-184730199710416) false = box30328_14_gram34_left := by decide +kernel

private def box30328_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram34_run0 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram34_right : Option (Grid 12) := box30328_14_gram34_rightRows.map Grid.ofRows
private theorem box30328_14_gram34_right_eq : splitChild? row30328Orientation.signs box30328_14_gram34_run0 0 0 5 7 (-184730199710416) true = box30328_14_gram34_right := by decide +kernel

private def box30328_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram34_left.bind (run row30328Orientation.signs 10 0xb073b3a771a5a372a072327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram35_run0 : Option (Grid 12) := box30328_14_gram35_run0Rows.map Grid.ofRows
private theorem box30328_14_gram35_run0_eq : (box30328_14_gram34_left.bind (run row30328Orientation.signs 10 0xb073b3a771a5a372a072327072b5a1b5b2a5ba75)) = box30328_14_gram35_run0 := by decide +kernel

private theorem box30328_14_gram35_run : box30328_14_gram34_left.bind (run row30328Orientation.signs 10 0xb073b3a771a5a372a072327072b5a1b5b2a5ba75) = box30328_14_gram35_run0 :=
  box30328_14_gram35_run0_eq

private def box30328_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram35_run0 0 0 0 5 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram35_left : Option (Grid 12) := box30328_14_gram35_leftRows.map Grid.ofRows
private theorem box30328_14_gram35_left_eq : splitChild? row30328Orientation.signs box30328_14_gram35_run0 0 0 0 5 (102264373771161) false = box30328_14_gram35_left := by decide +kernel

private def box30328_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram35_run0 0 0 0 5 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram35_right : Option (Grid 12) := box30328_14_gram35_rightRows.map Grid.ofRows
private theorem box30328_14_gram35_right_eq : splitChild? row30328Orientation.signs box30328_14_gram35_run0 0 0 0 5 (102264373771161) true = box30328_14_gram35_right := by decide +kernel

private def box30328_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram35_left.bind (run row30328Orientation.signs 32 0x43b853b772b5b07365b2b370b25031505320b310321053b731b771a5b073a132b3a071303120321031b771a5b073a372a0726072a051a1b071b0b3a0321031b772b571a5b073a372a072a051b3a0b250a1207120321031b772b5b073a372a072b3a03270b2507120312072b5b073a372a072b3a03270b25072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073a372a072b3a032707210b3a7a37272a0327071207210b0524251a0512150))).map Grid.toRows)
private def box30328_14_gram36_run0 : Option (Grid 12) := box30328_14_gram36_run0Rows.map Grid.ofRows
private theorem box30328_14_gram36_run0_eq : (box30328_14_gram35_left.bind (run row30328Orientation.signs 32 0x43b853b772b5b07365b2b370b25031505320b310321053b731b771a5b073a132b3a071303120321031b771a5b073a372a0726072a051a1b071b0b3a0321031b772b571a5b073a372a072a051b3a0b250a1207120321031b772b5b073a372a072b3a03270b2507120312072b5b073a372a072b3a03270b25072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073a372a072b3a032707210b3a7a37272a0327071207210b0524251a0512150)) = box30328_14_gram36_run0 := by decide +kernel

private def box30328_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram36_run0.bind (run row30328Orientation.signs 32 0x43b853b772b5b07365b2b370b25031505320b310321053b731b771a5b073a132b3a071303120321031b771a5b073a372a0726072a051a1b071b0b3a0321031b772b571a5b073a372a072a051b3a0b250a1207120321031b772b5b073a372a072b3a03270b2507120312072b5b073a372a072b3a03270b25072b5b073a372a072b052))).map Grid.toRows)
private def box30328_14_gram36_run32 : Option (Grid 12) := box30328_14_gram36_run32Rows.map Grid.ofRows
private theorem box30328_14_gram36_run32_eq : (box30328_14_gram36_run0.bind (run row30328Orientation.signs 32 0x43b853b772b5b07365b2b370b25031505320b310321053b731b771a5b073a132b3a071303120321031b771a5b073a372a0726072a051a1b071b0b3a0321031b772b571a5b073a372a072a051b3a0b250a1207120321031b772b5b073a372a072b3a03270b2507120312072b5b073a372a072b3a03270b25072b5b073a372a072b052)) = box30328_14_gram36_run32 := by decide +kernel

private def box30328_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram36_run32.bind (run row30328Orientation.signs 32 0x43b853b772b5b07365b2b370b25031505320b310321053b731b771a5b073a132b3a071303120321031b771a5b073a372a0726072a051a1b071b0b3a0321031b772b5))).map Grid.toRows)
private def box30328_14_gram36_run64 : Option (Grid 12) := box30328_14_gram36_run64Rows.map Grid.ofRows
private theorem box30328_14_gram36_run64_eq : (box30328_14_gram36_run32.bind (run row30328Orientation.signs 32 0x43b853b772b5b07365b2b370b25031505320b310321053b731b771a5b073a132b3a071303120321031b771a5b073a372a0726072a051a1b071b0b3a0321031b772b5)) = box30328_14_gram36_run64 := by decide +kernel

private def box30328_14_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram36_run64.bind (run row30328Orientation.signs 1 0x43b8))).map Grid.toRows)
private def box30328_14_gram36_run96 : Option (Grid 12) := box30328_14_gram36_run96Rows.map Grid.ofRows
private theorem box30328_14_gram36_run96_eq : (box30328_14_gram36_run64.bind (run row30328Orientation.signs 1 0x43b8)) = box30328_14_gram36_run96 := by decide +kernel

private theorem box30328_14_gram36_run : box30328_14_gram35_left.bind (run row30328Orientation.signs 97 0x43b853b772b5b07365b2b370b25031505320b310321053b731b771a5b073a132b3a071303120321031b771a5b073a372a0726072a051a1b071b0b3a0321031b772b571a5b073a372a072a051b3a0b250a1207120321031b772b5b073a372a072b3a03270b2507120312072b5b073a372a072b3a03270b25072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073a372a072b3a032707210b3a7a37272a0327071207210b0524251a0512150) = box30328_14_gram36_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x43b853b772b5b07365b2b370b25031505320b310321053b731b771a5b073a132b3a071303120321031b771a5b073a372a0726072a051a1b071b0b3a0321031b772b571a5b073a372a072a051b3a0b250a1207120321031b772b5b073a372a072b3a03270b2507120312072b5b073a372a072b3a03270b25072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073a372a072b3a032707210b3a7a37272a0327071207210b0524251a0512150 box30328_14_gram36_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x43b853b772b5b07365b2b370b25031505320b310321053b731b771a5b073a132b3a071303120321031b771a5b073a372a0726072a051a1b071b0b3a0321031b772b571a5b073a372a072a051b3a0b250a1207120321031b772b5b073a372a072b3a03270b2507120312072b5b073a372a072b3a03270b25072b5b073a372a072b052 box30328_14_gram36_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x43b853b772b5b07365b2b370b25031505320b310321053b731b771a5b073a132b3a071303120321031b771a5b073a372a0726072a051a1b071b0b3a0321031b772b5 box30328_14_gram36_run64_eq (box30328_14_gram36_run96_eq)))

private def box30328_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram36_run96 0 0 0 7 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram36_left : Option (Grid 12) := box30328_14_gram36_leftRows.map Grid.ofRows
private theorem box30328_14_gram36_left_eq : splitChild? row30328Orientation.signs box30328_14_gram36_run96 0 0 0 7 (102264373771161) false = box30328_14_gram36_left := by decide +kernel

private def box30328_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram36_run96 0 0 0 7 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram36_right : Option (Grid 12) := box30328_14_gram36_rightRows.map Grid.ofRows
private theorem box30328_14_gram36_right_eq : splitChild? row30328Orientation.signs box30328_14_gram36_run96 0 0 0 7 (102264373771161) true = box30328_14_gram36_right := by decide +kernel

private def box30328_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram36_left.bind (run row30328Orientation.signs 32 0x6341612064a963b843b860b880b660856583b483807343a2a672a37263728762b352a4324271423186b065b086507130312074107210b073a25382538053a3726072403165b0315082307130532072103210))).map Grid.toRows)
private def box30328_14_gram37_run0 : Option (Grid 12) := box30328_14_gram37_run0Rows.map Grid.ofRows
private theorem box30328_14_gram37_run0_eq : (box30328_14_gram36_left.bind (run row30328Orientation.signs 32 0x6341612064a963b843b860b880b660856583b483807343a2a672a37263728762b352a4324271423186b065b086507130312074107210b073a25382538053a3726072403165b0315082307130532072103210)) = box30328_14_gram37_run0 := by decide +kernel

private def box30328_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram37_run0.bind (run row30328Orientation.signs 9 0x6341612064a963b843b860b880b660856583))).map Grid.toRows)
private def box30328_14_gram37_run32 : Option (Grid 12) := box30328_14_gram37_run32Rows.map Grid.ofRows
private theorem box30328_14_gram37_run32_eq : (box30328_14_gram37_run0.bind (run row30328Orientation.signs 9 0x6341612064a963b843b860b880b660856583)) = box30328_14_gram37_run32 := by decide +kernel

private theorem box30328_14_gram37_run : box30328_14_gram36_left.bind (run row30328Orientation.signs 41 0x6341612064a963b843b860b880b660856583b483807343a2a672a37263728762b352a4324271423186b065b086507130312074107210b073a25382538053a3726072403165b0315082307130532072103210) = box30328_14_gram37_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x6341612064a963b843b860b880b660856583b483807343a2a672a37263728762b352a4324271423186b065b086507130312074107210b073a25382538053a3726072403165b0315082307130532072103210 box30328_14_gram37_run0_eq (box30328_14_gram37_run32_eq)

def box30328_14_gram37 : Tree 12 := .close 41 0x6341612064a963b843b860b880b660856583b483807343a2a672a37263728762b352a4324271423186b065b086507130312074107210b073a25382538053a3726072403165b0315082307130532072103210
private theorem box30328_14_gram37_checked : box30328_14_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram37_run (by decide +kernel)

private def box30328_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram36_right.bind (run row30328Orientation.signs 22 0x806565838073637260728762635265b086505320321072b5b073825380536072b25031508230723053203210))).map Grid.toRows)
private def box30328_14_gram38_run0 : Option (Grid 12) := box30328_14_gram38_run0Rows.map Grid.ofRows
private theorem box30328_14_gram38_run0_eq : (box30328_14_gram36_right.bind (run row30328Orientation.signs 22 0x806565838073637260728762635265b086505320321072b5b073825380536072b25031508230723053203210)) = box30328_14_gram38_run0 := by decide +kernel

private theorem box30328_14_gram38_run : box30328_14_gram36_right.bind (run row30328Orientation.signs 22 0x806565838073637260728762635265b086505320321072b5b073825380536072b25031508230723053203210) = box30328_14_gram38_run0 :=
  box30328_14_gram38_run0_eq

def box30328_14_gram38 : Tree 12 := .close 22 0x806565838073637260728762635265b086505320321072b5b073825380536072b25031508230723053203210
private theorem box30328_14_gram38_checked : box30328_14_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram38_run (by decide +kernel)

def box30328_14_gram36 : Tree 12 := .split 97 0x43b853b772b5b07365b2b370b25031505320b310321053b731b771a5b073a132b3a071303120321031b771a5b073a372a0726072a051a1b071b0b3a0321031b772b571a5b073a372a072a051b3a0b250a1207120321031b772b5b073a372a072b3a03270b2507120312072b5b073a372a072b3a03270b25072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073a372a072b3a032707210b3a7a37272a0327071207210b0524251a0512150 0 7 (102264373771161) box30328_14_gram37 box30328_14_gram38
private theorem box30328_14_gram36_checked : box30328_14_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram36_run box30328_14_gram36_left_eq box30328_14_gram36_right_eq box30328_14_gram37_checked box30328_14_gram38_checked

private def box30328_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram35_right.bind (run row30328Orientation.signs 32 0x31b771a5b073b3a0a372a172a072a05171b0321031b772b571a5b073a17271b0b3a0b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b250b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372b052b3a03270b210b073a372b052b3a072a03270b210b073a372a072b3a072a03120b0a5b052a0512150))).map Grid.toRows)
private def box30328_14_gram39_run0 : Option (Grid 12) := box30328_14_gram39_run0Rows.map Grid.ofRows
private theorem box30328_14_gram39_run0_eq : (box30328_14_gram35_right.bind (run row30328Orientation.signs 32 0x31b771a5b073b3a0a372a172a072a05171b0321031b772b571a5b073a17271b0b3a0b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b250b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372b052b3a03270b210b073a372b052b3a072a03270b210b073a372a072b3a072a03120b0a5b052a0512150)) = box30328_14_gram39_run0 := by decide +kernel

private def box30328_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram39_run0.bind (run row30328Orientation.signs 32 0x31b771a5b073b3a0a372a172a072a05171b0321031b772b571a5b073a17271b0b3a0b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b250b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a03270b210))).map Grid.toRows)
private def box30328_14_gram39_run32 : Option (Grid 12) := box30328_14_gram39_run32Rows.map Grid.ofRows
private theorem box30328_14_gram39_run32_eq : (box30328_14_gram39_run0.bind (run row30328Orientation.signs 32 0x31b771a5b073b3a0a372a172a072a05171b0321031b772b571a5b073a17271b0b3a0b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b250b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a03270b210)) = box30328_14_gram39_run32 := by decide +kernel

private def box30328_14_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram39_run32.bind (run row30328Orientation.signs 21 0x31b771a5b073b3a0a372a172a072a05171b0321031b772b571a5b073a17271b0b3a0b25072b571a5b073))).map Grid.toRows)
private def box30328_14_gram39_run64 : Option (Grid 12) := box30328_14_gram39_run64Rows.map Grid.ofRows
private theorem box30328_14_gram39_run64_eq : (box30328_14_gram39_run32.bind (run row30328Orientation.signs 21 0x31b771a5b073b3a0a372a172a072a05171b0321031b772b571a5b073a17271b0b3a0b25072b571a5b073)) = box30328_14_gram39_run64 := by decide +kernel

private theorem box30328_14_gram39_run : box30328_14_gram35_right.bind (run row30328Orientation.signs 85 0x31b771a5b073b3a0a372a172a072a05171b0321031b772b571a5b073a17271b0b3a0b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b250b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372b052b3a03270b210b073a372b052b3a072a03270b210b073a372a072b3a072a03120b0a5b052a0512150) = box30328_14_gram39_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x31b771a5b073b3a0a372a172a072a05171b0321031b772b571a5b073a17271b0b3a0b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b250b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372b052b3a03270b210b073a372b052b3a072a03270b210b073a372a072b3a072a03120b0a5b052a0512150 box30328_14_gram39_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x31b771a5b073b3a0a372a172a072a05171b0321031b772b571a5b073a17271b0b3a0b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b250b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a03270b210 box30328_14_gram39_run32_eq (box30328_14_gram39_run64_eq))

private def box30328_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram39_run64 0 0 0 7 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram39_left : Option (Grid 12) := box30328_14_gram39_leftRows.map Grid.ofRows
private theorem box30328_14_gram39_left_eq : splitChild? row30328Orientation.signs box30328_14_gram39_run64 0 0 0 7 (102264373771161) false = box30328_14_gram39_left := by decide +kernel

private def box30328_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram39_run64 0 0 0 7 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram39_right : Option (Grid 12) := box30328_14_gram39_rightRows.map Grid.ofRows
private theorem box30328_14_gram39_right_eq : splitChild? row30328Orientation.signs box30328_14_gram39_run64 0 0 0 7 (102264373771161) true = box30328_14_gram39_right := by decide +kernel

private def box30328_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram39_left.bind (run row30328Orientation.signs 32 0xb08660858065658380738653538263728762605276328532653272a063b882b665838653a253632086baa8538253a3726372605265b0823053203210a8b753b787b3b073a0726072a051b3703170721031b771a5b073a1727120b310))).map Grid.toRows)
private def box30328_14_gram40_run0 : Option (Grid 12) := box30328_14_gram40_run0Rows.map Grid.ofRows
private theorem box30328_14_gram40_run0_eq : (box30328_14_gram39_left.bind (run row30328Orientation.signs 32 0xb08660858065658380738653538263728762605276328532653272a063b882b665838653a253632086baa8538253a3726372605265b0823053203210a8b753b787b3b073a0726072a051b3703170721031b771a5b073a1727120b310)) = box30328_14_gram40_run0 := by decide +kernel

private def box30328_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram40_run0.bind (run row30328Orientation.signs 14 0xb08660858065658380738653538263728762605276328532653272a0))).map Grid.toRows)
private def box30328_14_gram40_run32 : Option (Grid 12) := box30328_14_gram40_run32Rows.map Grid.ofRows
private theorem box30328_14_gram40_run32_eq : (box30328_14_gram40_run0.bind (run row30328Orientation.signs 14 0xb08660858065658380738653538263728762605276328532653272a0)) = box30328_14_gram40_run32 := by decide +kernel

private theorem box30328_14_gram40_run : box30328_14_gram39_left.bind (run row30328Orientation.signs 46 0xb08660858065658380738653538263728762605276328532653272a063b882b665838653a253632086baa8538253a3726372605265b0823053203210a8b753b787b3b073a0726072a051b3703170721031b771a5b073a1727120b310) = box30328_14_gram40_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0xb08660858065658380738653538263728762605276328532653272a063b882b665838653a253632086baa8538253a3726372605265b0823053203210a8b753b787b3b073a0726072a051b3703170721031b771a5b073a1727120b310 box30328_14_gram40_run0_eq (box30328_14_gram40_run32_eq)

def box30328_14_gram40 : Tree 12 := .close 46 0xb08660858065658380738653538263728762605276328532653272a063b882b665838653a253632086baa8538253a3726372605265b0823053203210a8b753b787b3b073a0726072a051b3703170721031b771a5b073a1727120b310
private theorem box30328_14_gram40_checked : box30328_14_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram40_run (by decide +kernel)

private def box30328_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram39_right.bind (run row30328Orientation.signs 32 0x327672b56385b265658385636372763265325320321063b886536372865031505320321072b531a5a37265b0b250a150321053b731b772b5b0738073a0726072b370b2507230b310))).map Grid.toRows)
private def box30328_14_gram41_run0 : Option (Grid 12) := box30328_14_gram41_run0Rows.map Grid.ofRows
private theorem box30328_14_gram41_run0_eq : (box30328_14_gram39_right.bind (run row30328Orientation.signs 32 0x327672b56385b265658385636372763265325320321063b886536372865031505320321072b531a5a37265b0b250a150321053b731b772b5b0738073a0726072b370b2507230b310)) = box30328_14_gram41_run0 := by decide +kernel

private def box30328_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram41_run0.bind (run row30328Orientation.signs 4 0x327672b56385b265))).map Grid.toRows)
private def box30328_14_gram41_run32 : Option (Grid 12) := box30328_14_gram41_run32Rows.map Grid.ofRows
private theorem box30328_14_gram41_run32_eq : (box30328_14_gram41_run0.bind (run row30328Orientation.signs 4 0x327672b56385b265)) = box30328_14_gram41_run32 := by decide +kernel

private theorem box30328_14_gram41_run : box30328_14_gram39_right.bind (run row30328Orientation.signs 36 0x327672b56385b265658385636372763265325320321063b886536372865031505320321072b531a5a37265b0b250a150321053b731b772b5b0738073a0726072b370b2507230b310) = box30328_14_gram41_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x327672b56385b265658385636372763265325320321063b886536372865031505320321072b531a5a37265b0b250a150321053b731b772b5b0738073a0726072b370b2507230b310 box30328_14_gram41_run0_eq (box30328_14_gram41_run32_eq)

def box30328_14_gram41 : Tree 12 := .close 36 0x327672b56385b265658385636372763265325320321063b886536372865031505320321072b531a5a37265b0b250a150321053b731b772b5b0738073a0726072b370b2507230b310
private theorem box30328_14_gram41_checked : box30328_14_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram41_run (by decide +kernel)

def box30328_14_gram39 : Tree 12 := .split 85 0x31b771a5b073b3a0a372a172a072a05171b0321031b772b571a5b073a17271b0b3a0b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b250b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372b052b3a03270b210b073a372b052b3a072a03270b210b073a372a072b3a072a03120b0a5b052a0512150 0 7 (102264373771161) box30328_14_gram40 box30328_14_gram41
private theorem box30328_14_gram39_checked : box30328_14_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram39_run box30328_14_gram39_left_eq box30328_14_gram39_right_eq box30328_14_gram40_checked box30328_14_gram41_checked

def box30328_14_gram35 : Tree 12 := .split 10 0xb073b3a771a5a372a072327072b5a1b5b2a5ba75 0 5 (102264373771161) box30328_14_gram36 box30328_14_gram39
private theorem box30328_14_gram35_checked : box30328_14_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram35_run box30328_14_gram35_left_eq box30328_14_gram35_right_eq box30328_14_gram36_checked box30328_14_gram39_checked

private def box30328_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram34_right.bind (run row30328Orientation.signs 7 0x721071a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram42_run0 : Option (Grid 12) := box30328_14_gram42_run0Rows.map Grid.ofRows
private theorem box30328_14_gram42_run0_eq : (box30328_14_gram34_right.bind (run row30328Orientation.signs 7 0x721071a5712072b5a1b5b2a5ba75)) = box30328_14_gram42_run0 := by decide +kernel

private theorem box30328_14_gram42_run : box30328_14_gram34_right.bind (run row30328Orientation.signs 7 0x721071a5712072b5a1b5b2a5ba75) = box30328_14_gram42_run0 :=
  box30328_14_gram42_run0_eq

private def box30328_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram42_run0 0 0 0 5 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram42_left : Option (Grid 12) := box30328_14_gram42_leftRows.map Grid.ofRows
private theorem box30328_14_gram42_left_eq : splitChild? row30328Orientation.signs box30328_14_gram42_run0 0 0 0 5 (102264373771161) false = box30328_14_gram42_left := by decide +kernel

private def box30328_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram42_run0 0 0 0 5 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram42_right : Option (Grid 12) := box30328_14_gram42_rightRows.map Grid.ofRows
private theorem box30328_14_gram42_right_eq : splitChild? row30328Orientation.signs box30328_14_gram42_run0 0 0 0 5 (102264373771161) true = box30328_14_gram42_right := by decide +kernel

private def box30328_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram42_left.bind (run row30328Orientation.signs 25 0x507171507130312031505320321053b731b7b3a0712072b571a5b073b3a2a372a172a072b052b271a0513270712072102150))).map Grid.toRows)
private def box30328_14_gram43_run0 : Option (Grid 12) := box30328_14_gram43_run0Rows.map Grid.ofRows
private theorem box30328_14_gram43_run0_eq : (box30328_14_gram42_left.bind (run row30328Orientation.signs 25 0x507171507130312031505320321053b731b7b3a0712072b571a5b073b3a2a372a172a072b052b271a0513270712072102150)) = box30328_14_gram43_run0 := by decide +kernel

private theorem box30328_14_gram43_run : box30328_14_gram42_left.bind (run row30328Orientation.signs 25 0x507171507130312031505320321053b731b7b3a0712072b571a5b073b3a2a372a172a072b052b271a0513270712072102150) = box30328_14_gram43_run0 :=
  box30328_14_gram43_run0_eq

def box30328_14_gram43 : Tree 12 := .close 25 0x507171507130312031505320321053b731b7b3a0712072b571a5b073b3a2a372a172a072b052b271a0513270712072102150
private theorem box30328_14_gram43_checked : box30328_14_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram43_run (by decide +kernel)

private def box30328_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram42_right.bind (run row30328Orientation.signs 32 0x87628732321082b6867587b382537253b35265b0315082305320321053b7b073317031505320b3107210321053b731b771a5b073a1726072b3a072b5b073b3a2a372a072b052b271a051327071203120721072b571a5a172b2712150))).map Grid.toRows)
private def box30328_14_gram44_run0 : Option (Grid 12) := box30328_14_gram44_run0Rows.map Grid.ofRows
private theorem box30328_14_gram44_run0_eq : (box30328_14_gram42_right.bind (run row30328Orientation.signs 32 0x87628732321082b6867587b382537253b35265b0315082305320321053b7b073317031505320b3107210321053b731b771a5b073a1726072b3a072b5b073b3a2a372a072b052b271a051327071203120721072b571a5a172b2712150)) = box30328_14_gram44_run0 := by decide +kernel

private def box30328_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram44_run0.bind (run row30328Orientation.signs 14 0x87628732321082b6867587b382537253b35265b03150823053203210))).map Grid.toRows)
private def box30328_14_gram44_run32 : Option (Grid 12) := box30328_14_gram44_run32Rows.map Grid.ofRows
private theorem box30328_14_gram44_run32_eq : (box30328_14_gram44_run0.bind (run row30328Orientation.signs 14 0x87628732321082b6867587b382537253b35265b03150823053203210)) = box30328_14_gram44_run32 := by decide +kernel

private theorem box30328_14_gram44_run : box30328_14_gram42_right.bind (run row30328Orientation.signs 46 0x87628732321082b6867587b382537253b35265b0315082305320321053b7b073317031505320b3107210321053b731b771a5b073a1726072b3a072b5b073b3a2a372a072b052b271a051327071203120721072b571a5a172b2712150) = box30328_14_gram44_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x87628732321082b6867587b382537253b35265b0315082305320321053b7b073317031505320b3107210321053b731b771a5b073a1726072b3a072b5b073b3a2a372a072b052b271a051327071203120721072b571a5a172b2712150 box30328_14_gram44_run0_eq (box30328_14_gram44_run32_eq)

def box30328_14_gram44 : Tree 12 := .close 46 0x87628732321082b6867587b382537253b35265b0315082305320321053b7b073317031505320b3107210321053b731b771a5b073a1726072b3a072b5b073b3a2a372a072b052b271a051327071203120721072b571a5a172b2712150
private theorem box30328_14_gram44_checked : box30328_14_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram44_run (by decide +kernel)

def box30328_14_gram42 : Tree 12 := .split 7 0x721071a5712072b5a1b5b2a5ba75 0 5 (102264373771161) box30328_14_gram43 box30328_14_gram44
private theorem box30328_14_gram42_checked : box30328_14_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram42_run box30328_14_gram42_left_eq box30328_14_gram42_right_eq box30328_14_gram43_checked box30328_14_gram44_checked

def box30328_14_gram34 : Tree 12 := .split 2 0x80737230 5 7 (-184730199710416) box30328_14_gram35 box30328_14_gram42
private theorem box30328_14_gram34_checked : box30328_14_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram34_run box30328_14_gram34_left_eq box30328_14_gram34_right_eq box30328_14_gram35_checked box30328_14_gram42_checked

def box30328_14_gram30 : Tree 12 := .split 2 0x31202150 0 7 (90676120585678) box30328_14_gram31 box30328_14_gram34
theorem box30328_14_gram30_checked : box30328_14_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram30_run box30328_14_gram30_left_eq box30328_14_gram30_right_eq box30328_14_gram31_checked box30328_14_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
