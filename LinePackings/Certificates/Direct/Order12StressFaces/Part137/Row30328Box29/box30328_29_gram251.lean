module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram235_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150))).map Grid.toRows)
private def box30328_29_gram251_run0 : Option (Grid 12) := box30328_29_gram251_run0Rows.map Grid.ofRows
private theorem box30328_29_gram251_run0_eq : (box30328_29_gram235_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150)) = box30328_29_gram251_run0 := by decide +kernel

private theorem box30328_29_gram251_run : box30328_29_gram235_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150) = box30328_29_gram251_run0 :=
  box30328_29_gram251_run0_eq

private def box30328_29_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram251_run0 0 0 0 7 (51827411798673) false).map Grid.toRows)
private def box30328_29_gram251_left : Option (Grid 12) := box30328_29_gram251_leftRows.map Grid.ofRows
private theorem box30328_29_gram251_left_eq : splitChild? row30328Orientation.signs box30328_29_gram251_run0 0 0 0 7 (51827411798673) false = box30328_29_gram251_left := by decide +kernel

private def box30328_29_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram251_run0 0 0 0 7 (51827411798673) true).map Grid.toRows)
private def box30328_29_gram251_right : Option (Grid 12) := box30328_29_gram251_rightRows.map Grid.ofRows
private theorem box30328_29_gram251_right_eq : splitChild? row30328Orientation.signs box30328_29_gram251_run0 0 0 0 7 (51827411798673) true = box30328_29_gram251_right := by decide +kernel

private def box30328_29_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram251_left.bind (run row30328Orientation.signs 32 0x5460654065206510541064a961a960a940a99076a07260729071a451a1b071b097a0b170917090a790a6907672b571a597a290a29172a6b076b097a072a0ba70a27075ba21ba92a690a2a672a0726072b052b071a051a6b0a1b071b0b2a072a0ba70a270b170ba50a0726072b052b271b071a051a1b071b072a0ba70a270b17092a672b571a5b0a5a672a172a072b052b271a051a1b071b072a0ba70712072b571a5b0a5a072b052b271a05172a0712072b5a1b5b2a5a07272a0ba70))).map Grid.toRows)
private def box30328_29_gram252_run0 : Option (Grid 12) := box30328_29_gram252_run0Rows.map Grid.ofRows
private theorem box30328_29_gram252_run0_eq : (box30328_29_gram251_left.bind (run row30328Orientation.signs 32 0x5460654065206510541064a961a960a940a99076a07260729071a451a1b071b097a0b170917090a790a6907672b571a597a290a29172a6b076b097a072a0ba70a27075ba21ba92a690a2a672a0726072b052b071a051a6b0a1b071b0b2a072a0ba70a270b170ba50a0726072b052b271b071a051a1b071b072a0ba70a270b17092a672b571a5b0a5a672a172a072b052b271a051a1b071b072a0ba70712072b571a5b0a5a072b052b271a05172a0712072b5a1b5b2a5a07272a0ba70)) = box30328_29_gram252_run0 := by decide +kernel

private def box30328_29_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram252_run0.bind (run row30328Orientation.signs 32 0x5460654065206510541064a961a960a940a99076a07260729071a451a1b071b097a0b170917090a790a6907672b571a597a290a29172a6b076b097a072a0ba70a27075ba21ba92a690a2a672a0726072b052b071a051a6b0a1b071b0b2a072a0ba70a270b170ba50a0726072b052b271b071a051a1b071b072a0ba70))).map Grid.toRows)
private def box30328_29_gram252_run32 : Option (Grid 12) := box30328_29_gram252_run32Rows.map Grid.ofRows
private theorem box30328_29_gram252_run32_eq : (box30328_29_gram252_run0.bind (run row30328Orientation.signs 32 0x5460654065206510541064a961a960a940a99076a07260729071a451a1b071b097a0b170917090a790a6907672b571a597a290a29172a6b076b097a072a0ba70a27075ba21ba92a690a2a672a0726072b052b071a051a6b0a1b071b0b2a072a0ba70a270b170ba50a0726072b052b271b071a051a1b071b072a0ba70)) = box30328_29_gram252_run32 := by decide +kernel

private def box30328_29_gram252_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram252_run32.bind (run row30328Orientation.signs 30 0x5460654065206510541064a961a960a940a99076a07260729071a451a1b071b097a0b170917090a790a6907672b571a597a290a29172a6b076b097a0))).map Grid.toRows)
private def box30328_29_gram252_run64 : Option (Grid 12) := box30328_29_gram252_run64Rows.map Grid.ofRows
private theorem box30328_29_gram252_run64_eq : (box30328_29_gram252_run32.bind (run row30328Orientation.signs 30 0x5460654065206510541064a961a960a940a99076a07260729071a451a1b071b097a0b170917090a790a6907672b571a597a290a29172a6b076b097a0)) = box30328_29_gram252_run64 := by decide +kernel

private theorem box30328_29_gram252_run : box30328_29_gram251_left.bind (run row30328Orientation.signs 94 0x5460654065206510541064a961a960a940a99076a07260729071a451a1b071b097a0b170917090a790a6907672b571a597a290a29172a6b076b097a072a0ba70a27075ba21ba92a690a2a672a0726072b052b071a051a6b0a1b071b0b2a072a0ba70a270b170ba50a0726072b052b271b071a051a1b071b072a0ba70a270b17092a672b571a5b0a5a672a172a072b052b271a051a1b071b072a0ba70712072b571a5b0a5a072b052b271a05172a0712072b5a1b5b2a5a07272a0ba70) = box30328_29_gram252_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x5460654065206510541064a961a960a940a99076a07260729071a451a1b071b097a0b170917090a790a6907672b571a597a290a29172a6b076b097a072a0ba70a27075ba21ba92a690a2a672a0726072b052b071a051a6b0a1b071b0b2a072a0ba70a270b170ba50a0726072b052b271b071a051a1b071b072a0ba70a270b17092a672b571a5b0a5a672a172a072b052b271a051a1b071b072a0ba70712072b571a5b0a5a072b052b271a05172a0712072b5a1b5b2a5a07272a0ba70 box30328_29_gram252_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x5460654065206510541064a961a960a940a99076a07260729071a451a1b071b097a0b170917090a790a6907672b571a597a290a29172a6b076b097a072a0ba70a27075ba21ba92a690a2a672a0726072b052b071a051a6b0a1b071b0b2a072a0ba70a270b170ba50a0726072b052b271b071a051a1b071b072a0ba70 box30328_29_gram252_run32_eq (box30328_29_gram252_run64_eq))

def box30328_29_gram252 : Tree 12 := .close 94 0x5460654065206510541064a961a960a940a99076a07260729071a451a1b071b097a0b170917090a790a6907672b571a597a290a29172a6b076b097a072a0ba70a27075ba21ba92a690a2a672a0726072b052b071a051a6b0a1b071b0b2a072a0ba70a270b170ba50a0726072b052b271b071a051a1b071b072a0ba70a270b17092a672b571a5b0a5a672a172a072b052b271a051a1b071b072a0ba70712072b571a5b0a5a072b052b271a05172a0712072b5a1b5b2a5a07272a0ba70
private theorem box30328_29_gram252_checked : box30328_29_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram251_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram252_run (by decide +kernel)

private theorem box30328_29_gram253_run : box30328_29_gram251_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram251_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram251_right

private def box30328_29_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram251_right 0 0 5 7 (-189358586733260) false).map Grid.toRows)
private def box30328_29_gram253_left : Option (Grid 12) := box30328_29_gram253_leftRows.map Grid.ofRows
private theorem box30328_29_gram253_left_eq : splitChild? row30328Orientation.signs box30328_29_gram251_right 0 0 5 7 (-189358586733260) false = box30328_29_gram253_left := by decide +kernel

private def box30328_29_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram251_right 0 0 5 7 (-189358586733260) true).map Grid.toRows)
private def box30328_29_gram253_right : Option (Grid 12) := box30328_29_gram253_rightRows.map Grid.ofRows
private theorem box30328_29_gram253_right_eq : splitChild? row30328Orientation.signs box30328_29_gram251_right 0 0 5 7 (-189358586733260) true = box30328_29_gram253_right := by decide +kernel

private def box30328_29_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram253_left.bind (run row30328Orientation.signs 15 0x72b571a5a0726072a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram254_run0 : Option (Grid 12) := box30328_29_gram254_run0Rows.map Grid.ofRows
private theorem box30328_29_gram254_run0_eq : (box30328_29_gram253_left.bind (run row30328Orientation.signs 15 0x72b571a5a0726072a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75)) = box30328_29_gram254_run0 := by decide +kernel

private theorem box30328_29_gram254_run : box30328_29_gram253_left.bind (run row30328Orientation.signs 15 0x72b571a5a0726072a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75) = box30328_29_gram254_run0 :=
  box30328_29_gram254_run0_eq

private def box30328_29_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram254_run0 0 0 0 5 (153078703905422) false).map Grid.toRows)
private def box30328_29_gram254_left : Option (Grid 12) := box30328_29_gram254_leftRows.map Grid.ofRows
private theorem box30328_29_gram254_left_eq : splitChild? row30328Orientation.signs box30328_29_gram254_run0 0 0 0 5 (153078703905422) false = box30328_29_gram254_left := by decide +kernel

private def box30328_29_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram254_run0 0 0 0 5 (153078703905422) true).map Grid.toRows)
private def box30328_29_gram254_right : Option (Grid 12) := box30328_29_gram254_rightRows.map Grid.ofRows
private theorem box30328_29_gram254_right_eq : splitChild? row30328Orientation.signs box30328_29_gram254_run0 0 0 0 5 (153078703905422) true = box30328_29_gram254_right := by decide +kernel

private def box30328_29_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram254_left.bind (run row30328Orientation.signs 19 0x92a6a6726372a6b071b0b2a072a032a0a370a8b5a0b5b0a5607265a0ba704210b052a0512150))).map Grid.toRows)
private def box30328_29_gram255_run0 : Option (Grid 12) := box30328_29_gram255_run0Rows.map Grid.ofRows
private theorem box30328_29_gram255_run0_eq : (box30328_29_gram254_left.bind (run row30328Orientation.signs 19 0x92a6a6726372a6b071b0b2a072a032a0a370a8b5a0b5b0a5607265a0ba704210b052a0512150)) = box30328_29_gram255_run0 := by decide +kernel

private theorem box30328_29_gram255_run : box30328_29_gram254_left.bind (run row30328Orientation.signs 19 0x92a6a6726372a6b071b0b2a072a032a0a370a8b5a0b5b0a5607265a0ba704210b052a0512150) = box30328_29_gram255_run0 :=
  box30328_29_gram255_run0_eq

private def box30328_29_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram255_run0 0 0 0 7 (63077555366089) false).map Grid.toRows)
private def box30328_29_gram255_left : Option (Grid 12) := box30328_29_gram255_leftRows.map Grid.ofRows
private theorem box30328_29_gram255_left_eq : splitChild? row30328Orientation.signs box30328_29_gram255_run0 0 0 0 7 (63077555366089) false = box30328_29_gram255_left := by decide +kernel

private def box30328_29_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram255_run0 0 0 0 7 (63077555366089) true).map Grid.toRows)
private def box30328_29_gram255_right : Option (Grid 12) := box30328_29_gram255_rightRows.map Grid.ofRows
private theorem box30328_29_gram255_right_eq : splitChild? row30328Orientation.signs box30328_29_gram255_run0 0 0 0 7 (63077555366089) true = box30328_29_gram255_right := by decide +kernel

private def box30328_29_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram255_left.bind (run row30328Orientation.signs 32 0x91849164985393a29341643195a093a03170813064a961a963b843b853b731b795a780b690a69276917690768653637291726172a0726052b071a451a6b076b065b0a1b071b097a072a032a0b370a37090a2a0726072b07171b0b3a072a0ba70a3705370a270b170))).map Grid.toRows)
private def box30328_29_gram256_run0 : Option (Grid 12) := box30328_29_gram256_run0Rows.map Grid.ofRows
private theorem box30328_29_gram256_run0_eq : (box30328_29_gram255_left.bind (run row30328Orientation.signs 32 0x91849164985393a29341643195a093a03170813064a961a963b843b853b731b795a780b690a69276917690768653637291726172a0726052b071a451a6b076b065b0a1b071b097a072a032a0b370a37090a2a0726072b07171b0b3a072a0ba70a3705370a270b170)) = box30328_29_gram256_run0 := by decide +kernel

private def box30328_29_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram256_run0.bind (run row30328Orientation.signs 20 0x91849164985393a29341643195a093a03170813064a961a963b843b853b731b795a780b690a69276))).map Grid.toRows)
private def box30328_29_gram256_run32 : Option (Grid 12) := box30328_29_gram256_run32Rows.map Grid.ofRows
private theorem box30328_29_gram256_run32_eq : (box30328_29_gram256_run0.bind (run row30328Orientation.signs 20 0x91849164985393a29341643195a093a03170813064a961a963b843b853b731b795a780b690a69276)) = box30328_29_gram256_run32 := by decide +kernel

private theorem box30328_29_gram256_run : box30328_29_gram255_left.bind (run row30328Orientation.signs 52 0x91849164985393a29341643195a093a03170813064a961a963b843b853b731b795a780b690a69276917690768653637291726172a0726052b071a451a6b076b065b0a1b071b097a072a032a0b370a37090a2a0726072b07171b0b3a072a0ba70a3705370a270b170) = box30328_29_gram256_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x91849164985393a29341643195a093a03170813064a961a963b843b853b731b795a780b690a69276917690768653637291726172a0726052b071a451a6b076b065b0a1b071b097a072a032a0b370a37090a2a0726072b07171b0b3a072a0ba70a3705370a270b170 box30328_29_gram256_run0_eq (box30328_29_gram256_run32_eq)

def box30328_29_gram256 : Tree 12 := .close 52 0x91849164985393a29341643195a093a03170813064a961a963b843b853b731b795a780b690a69276917690768653637291726172a0726052b071a451a6b076b065b0a1b071b097a072a032a0b370a37090a2a0726072b07171b0b3a072a0ba70a3705370a270b170
private theorem box30328_29_gram256_checked : box30328_29_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram255_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram256_run (by decide +kernel)

private def box30328_29_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram255_right.bind (run row30328Orientation.signs 22 0x63b8805282b68653825363b882b6865365b0637053103210607286b1317043b853b731b7b3706172b3a0a370))).map Grid.toRows)
private def box30328_29_gram257_run0 : Option (Grid 12) := box30328_29_gram257_run0Rows.map Grid.ofRows
private theorem box30328_29_gram257_run0_eq : (box30328_29_gram255_right.bind (run row30328Orientation.signs 22 0x63b8805282b68653825363b882b6865365b0637053103210607286b1317043b853b731b7b3706172b3a0a370)) = box30328_29_gram257_run0 := by decide +kernel

private theorem box30328_29_gram257_run : box30328_29_gram255_right.bind (run row30328Orientation.signs 22 0x63b8805282b68653825363b882b6865365b0637053103210607286b1317043b853b731b7b3706172b3a0a370) = box30328_29_gram257_run0 :=
  box30328_29_gram257_run0_eq

private def box30328_29_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram257_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram257_left : Option (Grid 12) := box30328_29_gram257_leftRows.map Grid.ofRows
private theorem box30328_29_gram257_left_eq : splitChild? row30328Orientation.signs box30328_29_gram257_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram257_left := by decide +kernel

private def box30328_29_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram257_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram257_right : Option (Grid 12) := box30328_29_gram257_rightRows.map Grid.ofRows
private theorem box30328_29_gram257_right_eq : splitChild? row30328Orientation.signs box30328_29_gram257_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram257_right := by decide +kernel

private def box30328_29_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram257_left.bind (run row30328Orientation.signs 32 0x6194918498648653917261726532643176b097a0813064a963b892a6865390a2a6b0a4806370a85092a68073a8538753a253a372617260728052605265324031a6b076b031505310321063b843b853b782b686538253a6726572607276b065b071b072a0b3703170a250b150b41053b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram258_run0 : Option (Grid 12) := box30328_29_gram258_run0Rows.map Grid.ofRows
private theorem box30328_29_gram258_run0_eq : (box30328_29_gram257_left.bind (run row30328Orientation.signs 32 0x6194918498648653917261726532643176b097a0813064a963b892a6865390a2a6b0a4806370a85092a68073a8538753a253a372617260728052605265324031a6b076b031505310321063b843b853b782b686538253a6726572607276b065b071b072a0b3703170a250b150b41053b772b5a0b571a5b0a5ba75)) = box30328_29_gram258_run0 := by decide +kernel

private def box30328_29_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram258_run0.bind (run row30328Orientation.signs 29 0x6194918498648653917261726532643176b097a0813064a963b892a6865390a2a6b0a4806370a85092a68073a8538753a253a372617260728052))).map Grid.toRows)
private def box30328_29_gram258_run32 : Option (Grid 12) := box30328_29_gram258_run32Rows.map Grid.ofRows
private theorem box30328_29_gram258_run32_eq : (box30328_29_gram258_run0.bind (run row30328Orientation.signs 29 0x6194918498648653917261726532643176b097a0813064a963b892a6865390a2a6b0a4806370a85092a68073a8538753a253a372617260728052)) = box30328_29_gram258_run32 := by decide +kernel

private theorem box30328_29_gram258_run : box30328_29_gram257_left.bind (run row30328Orientation.signs 61 0x6194918498648653917261726532643176b097a0813064a963b892a6865390a2a6b0a4806370a85092a68073a8538753a253a372617260728052605265324031a6b076b031505310321063b843b853b782b686538253a6726572607276b065b071b072a0b3703170a250b150b41053b772b5a0b571a5b0a5ba75) = box30328_29_gram258_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x6194918498648653917261726532643176b097a0813064a963b892a6865390a2a6b0a4806370a85092a68073a8538753a253a372617260728052605265324031a6b076b031505310321063b843b853b782b686538253a6726572607276b065b071b072a0b3703170a250b150b41053b772b5a0b571a5b0a5ba75 box30328_29_gram258_run0_eq (box30328_29_gram258_run32_eq)

def box30328_29_gram258 : Tree 12 := .close 61 0x6194918498648653917261726532643176b097a0813064a963b892a6865390a2a6b0a4806370a85092a68073a8538753a253a372617260728052605265324031a6b076b031505310321063b843b853b782b686538253a6726572607276b065b071b072a0b3703170a250b150b41053b772b5a0b571a5b0a5ba75
private theorem box30328_29_gram258_checked : box30328_29_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram257_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram258_run (by decide +kernel)

private def box30328_29_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram257_right.bind (run row30328Orientation.signs 32 0x619491849872917261728732643187b076b071b097a08130321064a963b881b731b782b692a690a2a482a872a67286726172a0724271b071423171b072a0a270b1703170a850873082b672b571a5748380738653653287b08730))).map Grid.toRows)
private def box30328_29_gram259_run0 : Option (Grid 12) := box30328_29_gram259_run0Rows.map Grid.ofRows
private theorem box30328_29_gram259_run0_eq : (box30328_29_gram257_right.bind (run row30328Orientation.signs 32 0x619491849872917261728732643187b076b071b097a08130321064a963b881b731b782b692a690a2a482a872a67286726172a0724271b071423171b072a0a270b1703170a850873082b672b571a5748380738653653287b08730)) = box30328_29_gram259_run0 := by decide +kernel

private def box30328_29_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram259_run0.bind (run row30328Orientation.signs 13 0x619491849872917261728732643187b076b071b097a081303210))).map Grid.toRows)
private def box30328_29_gram259_run32 : Option (Grid 12) := box30328_29_gram259_run32Rows.map Grid.ofRows
private theorem box30328_29_gram259_run32_eq : (box30328_29_gram259_run0.bind (run row30328Orientation.signs 13 0x619491849872917261728732643187b076b071b097a081303210)) = box30328_29_gram259_run32 := by decide +kernel

private theorem box30328_29_gram259_run : box30328_29_gram257_right.bind (run row30328Orientation.signs 45 0x619491849872917261728732643187b076b071b097a08130321064a963b881b731b782b692a690a2a482a872a67286726172a0724271b071423171b072a0a270b1703170a850873082b672b571a5748380738653653287b08730) = box30328_29_gram259_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x619491849872917261728732643187b076b071b097a08130321064a963b881b731b782b692a690a2a482a872a67286726172a0724271b071423171b072a0a270b1703170a850873082b672b571a5748380738653653287b08730 box30328_29_gram259_run0_eq (box30328_29_gram259_run32_eq)

def box30328_29_gram259 : Tree 12 := .close 45 0x619491849872917261728732643187b076b071b097a08130321064a963b881b731b782b692a690a2a482a872a67286726172a0724271b071423171b072a0a270b1703170a850873082b672b571a5748380738653653287b08730
private theorem box30328_29_gram259_checked : box30328_29_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram257_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram259_run (by decide +kernel)

def box30328_29_gram257 : Tree 12 := .split 22 0x63b8805282b68653825363b882b6865365b0637053103210607286b1317043b853b731b7b3706172b3a0a370 5 7 (-199344004237883) box30328_29_gram258 box30328_29_gram259
private theorem box30328_29_gram257_checked : box30328_29_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram255_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram257_run box30328_29_gram257_left_eq box30328_29_gram257_right_eq box30328_29_gram258_checked box30328_29_gram259_checked

def box30328_29_gram255 : Tree 12 := .split 19 0x92a6a6726372a6b071b0b2a072a032a0a370a8b5a0b5b0a5607265a0ba704210b052a0512150 0 7 (63077555366089) box30328_29_gram256 box30328_29_gram257
private theorem box30328_29_gram255_checked : box30328_29_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram255_run box30328_29_gram255_left_eq box30328_29_gram255_right_eq box30328_29_gram256_checked box30328_29_gram257_checked

private def box30328_29_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram254_right.bind (run row30328Orientation.signs 18 0x71b06072b052b2a072a0a0b5b0a5b052a051a1b0b2a04210a0b5b0a5b052b271a0512150))).map Grid.toRows)
private def box30328_29_gram260_run0 : Option (Grid 12) := box30328_29_gram260_run0Rows.map Grid.ofRows
private theorem box30328_29_gram260_run0_eq : (box30328_29_gram254_right.bind (run row30328Orientation.signs 18 0x71b06072b052b2a072a0a0b5b0a5b052a051a1b0b2a04210a0b5b0a5b052b271a0512150)) = box30328_29_gram260_run0 := by decide +kernel

private theorem box30328_29_gram260_run : box30328_29_gram254_right.bind (run row30328Orientation.signs 18 0x71b06072b052b2a072a0a0b5b0a5b052a051a1b0b2a04210a0b5b0a5b052b271a0512150) = box30328_29_gram260_run0 :=
  box30328_29_gram260_run0_eq

private def box30328_29_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram260_run0 0 0 0 7 (63077555366089) false).map Grid.toRows)
private def box30328_29_gram260_left : Option (Grid 12) := box30328_29_gram260_leftRows.map Grid.ofRows
private theorem box30328_29_gram260_left_eq : splitChild? row30328Orientation.signs box30328_29_gram260_run0 0 0 0 7 (63077555366089) false = box30328_29_gram260_left := by decide +kernel

private def box30328_29_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram260_run0 0 0 0 7 (63077555366089) true).map Grid.toRows)
private def box30328_29_gram260_right : Option (Grid 12) := box30328_29_gram260_rightRows.map Grid.ofRows
private theorem box30328_29_gram260_right_eq : splitChild? row30328Orientation.signs box30328_29_gram260_run0 0 0 0 7 (63077555366089) true = box30328_29_gram260_right := by decide +kernel

private def box30328_29_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram260_left.bind (run row30328Orientation.signs 32 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431a6b076b065b0a1b071b097a0b2a072a0ba70b370a3706370a270b17031705310321064a961a963b843b853b782b692a6a0b5b0a5865390a291726072b052a451a0514051a6b076b065b0a1b071b0b2a072a0ba70b3706370a270b1703170ba503120b31063b853b731b797a692a6a0b5b0a58653a67263726072b05286b1a051a6b076b065b0a1b071b0b3a0b2a072a0ba70b370a3706370a2703270b170ba50a8b5a0b561726072b052b271b071a051a1b071b065a072a0ba705370a270b170))).map Grid.toRows)
private def box30328_29_gram261_run0 : Option (Grid 12) := box30328_29_gram261_run0Rows.map Grid.ofRows
private theorem box30328_29_gram261_run0_eq : (box30328_29_gram260_left.bind (run row30328Orientation.signs 32 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431a6b076b065b0a1b071b097a0b2a072a0ba70b370a3706370a270b17031705310321064a961a963b843b853b782b692a6a0b5b0a5865390a291726072b052a451a0514051a6b076b065b0a1b071b0b2a072a0ba70b3706370a270b1703170ba503120b31063b853b731b797a692a6a0b5b0a58653a67263726072b05286b1a051a6b076b065b0a1b071b0b3a0b2a072a0ba70b370a3706370a2703270b170ba50a8b5a0b561726072b052b271b071a051a1b071b065a072a0ba705370a270b170)) = box30328_29_gram261_run0 := by decide +kernel

private def box30328_29_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram261_run0.bind (run row30328Orientation.signs 32 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431a6b076b065b0a1b071b097a0b2a072a0ba70b370a3706370a270b17031705310321064a961a963b843b853b782b692a6a0b5b0a5865390a291726072b052a451a0514051a6b076b065b0a1b071b0b2a072a0ba70b3706370a270b1703170ba503120b31063b853b731b797a692a6a0b5b0a58653a67263726072b05286b1a051))).map Grid.toRows)
private def box30328_29_gram261_run32 : Option (Grid 12) := box30328_29_gram261_run32Rows.map Grid.ofRows
private theorem box30328_29_gram261_run32_eq : (box30328_29_gram261_run0.bind (run row30328Orientation.signs 32 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431a6b076b065b0a1b071b097a0b2a072a0ba70b370a3706370a270b17031705310321064a961a963b843b853b782b692a6a0b5b0a5865390a291726072b052a451a0514051a6b076b065b0a1b071b0b2a072a0ba70b3706370a270b1703170ba503120b31063b853b731b797a692a6a0b5b0a58653a67263726072b05286b1a051)) = box30328_29_gram261_run32 := by decide +kernel

private def box30328_29_gram261_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram261_run32.bind (run row30328Orientation.signs 32 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431a6b076b065b0a1b071b097a0b2a072a0ba70b370a3706370a270b17031705310321064a961a963b843b853b782b692a6a0b5b0a5865390a291726072b052a451))).map Grid.toRows)
private def box30328_29_gram261_run64 : Option (Grid 12) := box30328_29_gram261_run64Rows.map Grid.ofRows
private theorem box30328_29_gram261_run64_eq : (box30328_29_gram261_run32.bind (run row30328Orientation.signs 32 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431a6b076b065b0a1b071b097a0b2a072a0ba70b370a3706370a270b17031705310321064a961a963b843b853b782b692a6a0b5b0a5865390a291726072b052a451)) = box30328_29_gram261_run64 := by decide +kernel

private def box30328_29_gram261_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram261_run64.bind (run row30328Orientation.signs 32 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431))).map Grid.toRows)
private def box30328_29_gram261_run96 : Option (Grid 12) := box30328_29_gram261_run96Rows.map Grid.ofRows
private theorem box30328_29_gram261_run96_eq : (box30328_29_gram261_run64.bind (run row30328Orientation.signs 32 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431)) = box30328_29_gram261_run96 := by decide +kernel

private def box30328_29_gram261_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram261_run96.bind (run row30328Orientation.signs 12 0x634164a963b843b843969376a4826172934164314231a6b0))).map Grid.toRows)
private def box30328_29_gram261_run128 : Option (Grid 12) := box30328_29_gram261_run128Rows.map Grid.ofRows
private theorem box30328_29_gram261_run128_eq : (box30328_29_gram261_run96.bind (run row30328Orientation.signs 12 0x634164a963b843b843969376a4826172934164314231a6b0)) = box30328_29_gram261_run128 := by decide +kernel

private theorem box30328_29_gram261_run : box30328_29_gram260_left.bind (run row30328Orientation.signs 140 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431a6b076b065b0a1b071b097a0b2a072a0ba70b370a3706370a270b17031705310321064a961a963b843b853b782b692a6a0b5b0a5865390a291726072b052a451a0514051a6b076b065b0a1b071b0b2a072a0ba70b3706370a270b1703170ba503120b31063b853b731b797a692a6a0b5b0a58653a67263726072b05286b1a051a6b076b065b0a1b071b0b3a0b2a072a0ba70b370a3706370a2703270b170ba50a8b5a0b561726072b052b271b071a051a1b071b065a072a0ba705370a270b170) = box30328_29_gram261_run128 :=
  run_from_eq row30328Orientation.signs 32 108 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431a6b076b065b0a1b071b097a0b2a072a0ba70b370a3706370a270b17031705310321064a961a963b843b853b782b692a6a0b5b0a5865390a291726072b052a451a0514051a6b076b065b0a1b071b0b2a072a0ba70b3706370a270b1703170ba503120b31063b853b731b797a692a6a0b5b0a58653a67263726072b05286b1a051a6b076b065b0a1b071b0b3a0b2a072a0ba70b370a3706370a2703270b170ba50a8b5a0b561726072b052b271b071a051a1b071b065a072a0ba705370a270b170 box30328_29_gram261_run0_eq (run_from_eq row30328Orientation.signs 32 76 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431a6b076b065b0a1b071b097a0b2a072a0ba70b370a3706370a270b17031705310321064a961a963b843b853b782b692a6a0b5b0a5865390a291726072b052a451a0514051a6b076b065b0a1b071b0b2a072a0ba70b3706370a270b1703170ba503120b31063b853b731b797a692a6a0b5b0a58653a67263726072b05286b1a051 box30328_29_gram261_run32_eq (run_from_eq row30328Orientation.signs 32 44 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431a6b076b065b0a1b071b097a0b2a072a0ba70b370a3706370a270b17031705310321064a961a963b843b853b782b692a6a0b5b0a5865390a291726072b052a451 box30328_29_gram261_run64_eq (run_from_eq row30328Orientation.signs 32 12 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431 box30328_29_gram261_run96_eq (box30328_29_gram261_run128_eq))))

def box30328_29_gram261 : Tree 12 := .close 140 0x634164a963b843b843969376a4826172934164314231a6b076b097a0b4a072a0ba70b3706370321064a961a963b843b882b6a4964296927691769076a0b5b0a5a8538653825390a2a672917261726072b052a451a0516431a6b076b065b0a1b071b097a0b2a072a0ba70b370a3706370a270b17031705310321064a961a963b843b853b782b692a6a0b5b0a5865390a291726072b052a451a0514051a6b076b065b0a1b071b0b2a072a0ba70b3706370a270b1703170ba503120b31063b853b731b797a692a6a0b5b0a58653a67263726072b05286b1a051a6b076b065b0a1b071b0b3a0b2a072a0ba70b370a3706370a2703270b170ba50a8b5a0b561726072b052b271b071a051a1b071b065a072a0ba705370a270b170
private theorem box30328_29_gram261_checked : box30328_29_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram260_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram261_run (by decide +kernel)

private def box30328_29_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram260_right.bind (run row30328Orientation.signs 5 0x63703120a8b763723270))).map Grid.toRows)
private def box30328_29_gram262_run0 : Option (Grid 12) := box30328_29_gram262_run0Rows.map Grid.ofRows
private theorem box30328_29_gram262_run0_eq : (box30328_29_gram260_right.bind (run row30328Orientation.signs 5 0x63703120a8b763723270)) = box30328_29_gram262_run0 := by decide +kernel

private theorem box30328_29_gram262_run : box30328_29_gram260_right.bind (run row30328Orientation.signs 5 0x63703120a8b763723270) = box30328_29_gram262_run0 :=
  box30328_29_gram262_run0_eq

private def box30328_29_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram262_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram262_left : Option (Grid 12) := box30328_29_gram262_leftRows.map Grid.ofRows
private theorem box30328_29_gram262_left_eq : splitChild? row30328Orientation.signs box30328_29_gram262_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram262_left := by decide +kernel

private def box30328_29_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram262_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram262_right : Option (Grid 12) := box30328_29_gram262_rightRows.map Grid.ofRows
private theorem box30328_29_gram262_right_eq : splitChild? row30328Orientation.signs box30328_29_gram262_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram262_right := by decide +kernel

private def box30328_29_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram262_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram263_run0 : Option (Grid 12) := box30328_29_gram263_run0Rows.map Grid.ofRows
private theorem box30328_29_gram263_run0_eq : (box30328_29_gram262_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram263_run0 := by decide +kernel

private theorem box30328_29_gram263_run : box30328_29_gram262_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram263_run0 :=
  box30328_29_gram263_run0_eq

def box30328_29_gram263 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram263_checked : box30328_29_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram262_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram263_run (by decide +kernel)

private def box30328_29_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram262_right.bind (run row30328Orientation.signs 32 0x205454a3a46354634263a3724372653242b154a1b4716471427140717461634176b071b0b2a072a07480317064a961a963b8a49674838073607387538653a253a482917261728052a83287326532405164314231a6b076b061a963b843b853b731b782b697a64296a2b5b1a5b0a5a85386538253a6726572a372917261726072b052653274b154b1a051a6b076b0a1b071b0b2a072a0b3706370a270b1705310321063b853b782b697a692a6a0b5b0a58653a6726072b052a051a6b065b0a1b065a0b3a0b2a072a0b370a370a270b170317072b5a0b571a5b0a5ba75867387535370))).map Grid.toRows)
private def box30328_29_gram264_run0 : Option (Grid 12) := box30328_29_gram264_run0Rows.map Grid.ofRows
private theorem box30328_29_gram264_run0_eq : (box30328_29_gram262_right.bind (run row30328Orientation.signs 32 0x205454a3a46354634263a3724372653242b154a1b4716471427140717461634176b071b0b2a072a07480317064a961a963b8a49674838073607387538653a253a482917261728052a83287326532405164314231a6b076b061a963b843b853b731b782b697a64296a2b5b1a5b0a5a85386538253a6726572a372917261726072b052653274b154b1a051a6b076b0a1b071b0b2a072a0b3706370a270b1705310321063b853b782b697a692a6a0b5b0a58653a6726072b052a051a6b065b0a1b065a0b3a0b2a072a0b370a370a270b170317072b5a0b571a5b0a5ba75867387535370)) = box30328_29_gram264_run0 := by decide +kernel

private def box30328_29_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram264_run0.bind (run row30328Orientation.signs 32 0x205454a3a46354634263a3724372653242b154a1b4716471427140717461634176b071b0b2a072a07480317064a961a963b8a49674838073607387538653a253a482917261728052a83287326532405164314231a6b076b061a963b843b853b731b782b697a64296a2b5b1a5b0a5a85386538253a6726572a372917261726072b052653274b154b1a051a6b076b0a1b071b0b2a072a0b3706370a270b17053103210))).map Grid.toRows)
private def box30328_29_gram264_run32 : Option (Grid 12) := box30328_29_gram264_run32Rows.map Grid.ofRows
private theorem box30328_29_gram264_run32_eq : (box30328_29_gram264_run0.bind (run row30328Orientation.signs 32 0x205454a3a46354634263a3724372653242b154a1b4716471427140717461634176b071b0b2a072a07480317064a961a963b8a49674838073607387538653a253a482917261728052a83287326532405164314231a6b076b061a963b843b853b731b782b697a64296a2b5b1a5b0a5a85386538253a6726572a372917261726072b052653274b154b1a051a6b076b0a1b071b0b2a072a0b3706370a270b17053103210)) = box30328_29_gram264_run32 := by decide +kernel

private def box30328_29_gram264_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram264_run32.bind (run row30328Orientation.signs 32 0x205454a3a46354634263a3724372653242b154a1b4716471427140717461634176b071b0b2a072a07480317064a961a963b8a49674838073607387538653a253a482917261728052a83287326532405164314231a6b076b061a963b843b853b731b7))).map Grid.toRows)
private def box30328_29_gram264_run64 : Option (Grid 12) := box30328_29_gram264_run64Rows.map Grid.ofRows
private theorem box30328_29_gram264_run64_eq : (box30328_29_gram264_run32.bind (run row30328Orientation.signs 32 0x205454a3a46354634263a3724372653242b154a1b4716471427140717461634176b071b0b2a072a07480317064a961a963b8a49674838073607387538653a253a482917261728052a83287326532405164314231a6b076b061a963b843b853b731b7)) = box30328_29_gram264_run64 := by decide +kernel

private def box30328_29_gram264_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram264_run64.bind (run row30328Orientation.signs 17 0x205454a3a46354634263a3724372653242b154a1b4716471427140717461634176b0))).map Grid.toRows)
private def box30328_29_gram264_run96 : Option (Grid 12) := box30328_29_gram264_run96Rows.map Grid.ofRows
private theorem box30328_29_gram264_run96_eq : (box30328_29_gram264_run64.bind (run row30328Orientation.signs 17 0x205454a3a46354634263a3724372653242b154a1b4716471427140717461634176b0)) = box30328_29_gram264_run96 := by decide +kernel

private theorem box30328_29_gram264_run : box30328_29_gram262_right.bind (run row30328Orientation.signs 113 0x205454a3a46354634263a3724372653242b154a1b4716471427140717461634176b071b0b2a072a07480317064a961a963b8a49674838073607387538653a253a482917261728052a83287326532405164314231a6b076b061a963b843b853b731b782b697a64296a2b5b1a5b0a5a85386538253a6726572a372917261726072b052653274b154b1a051a6b076b0a1b071b0b2a072a0b3706370a270b1705310321063b853b782b697a692a6a0b5b0a58653a6726072b052a051a6b065b0a1b065a0b3a0b2a072a0b370a370a270b170317072b5a0b571a5b0a5ba75867387535370) = box30328_29_gram264_run96 :=
  run_from_eq row30328Orientation.signs 32 81 0x205454a3a46354634263a3724372653242b154a1b4716471427140717461634176b071b0b2a072a07480317064a961a963b8a49674838073607387538653a253a482917261728052a83287326532405164314231a6b076b061a963b843b853b731b782b697a64296a2b5b1a5b0a5a85386538253a6726572a372917261726072b052653274b154b1a051a6b076b0a1b071b0b2a072a0b3706370a270b1705310321063b853b782b697a692a6a0b5b0a58653a6726072b052a051a6b065b0a1b065a0b3a0b2a072a0b370a370a270b170317072b5a0b571a5b0a5ba75867387535370 box30328_29_gram264_run0_eq (run_from_eq row30328Orientation.signs 32 49 0x205454a3a46354634263a3724372653242b154a1b4716471427140717461634176b071b0b2a072a07480317064a961a963b8a49674838073607387538653a253a482917261728052a83287326532405164314231a6b076b061a963b843b853b731b782b697a64296a2b5b1a5b0a5a85386538253a6726572a372917261726072b052653274b154b1a051a6b076b0a1b071b0b2a072a0b3706370a270b17053103210 box30328_29_gram264_run32_eq (run_from_eq row30328Orientation.signs 32 17 0x205454a3a46354634263a3724372653242b154a1b4716471427140717461634176b071b0b2a072a07480317064a961a963b8a49674838073607387538653a253a482917261728052a83287326532405164314231a6b076b061a963b843b853b731b7 box30328_29_gram264_run64_eq (box30328_29_gram264_run96_eq)))

def box30328_29_gram264 : Tree 12 := .close 113 0x205454a3a46354634263a3724372653242b154a1b4716471427140717461634176b071b0b2a072a07480317064a961a963b8a49674838073607387538653a253a482917261728052a83287326532405164314231a6b076b061a963b843b853b731b782b697a64296a2b5b1a5b0a5a85386538253a6726572a372917261726072b052653274b154b1a051a6b076b0a1b071b0b2a072a0b3706370a270b1705310321063b853b782b697a692a6a0b5b0a58653a6726072b052a051a6b065b0a1b065a0b3a0b2a072a0b370a370a270b170317072b5a0b571a5b0a5ba75867387535370
private theorem box30328_29_gram264_checked : box30328_29_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram262_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram264_run (by decide +kernel)

def box30328_29_gram262 : Tree 12 := .split 5 0x63703120a8b763723270 5 7 (-199344004237883) box30328_29_gram263 box30328_29_gram264
private theorem box30328_29_gram262_checked : box30328_29_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram260_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram262_run box30328_29_gram262_left_eq box30328_29_gram262_right_eq box30328_29_gram263_checked box30328_29_gram264_checked

def box30328_29_gram260 : Tree 12 := .split 18 0x71b06072b052b2a072a0a0b5b0a5b052a051a1b0b2a04210a0b5b0a5b052b271a0512150 0 7 (63077555366089) box30328_29_gram261 box30328_29_gram262
private theorem box30328_29_gram260_checked : box30328_29_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram254_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram260_run box30328_29_gram260_left_eq box30328_29_gram260_right_eq box30328_29_gram261_checked box30328_29_gram262_checked

def box30328_29_gram254 : Tree 12 := .split 15 0x72b571a5a0726072a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75 0 5 (153078703905422) box30328_29_gram255 box30328_29_gram260
private theorem box30328_29_gram254_checked : box30328_29_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram253_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram254_run box30328_29_gram254_left_eq box30328_29_gram254_right_eq box30328_29_gram255_checked box30328_29_gram260_checked

private def box30328_29_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram253_right.bind (run row30328Orientation.signs 32 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b792a687656572a37290726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370b1703170b31031b7867390a2a672a3726372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70b370a270b17092a68765a672a372b052b071a051a6b076b065b0a1b071b0b2a072a032a0ba70a370a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram265_run0 : Option (Grid 12) := box30328_29_gram265_run0Rows.map Grid.ofRows
private theorem box30328_29_gram265_run0_eq : (box30328_29_gram253_right.bind (run row30328Orientation.signs 32 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b792a687656572a37290726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370b1703170b31031b7867390a2a672a3726372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70b370a270b17092a68765a672a372b052b071a051a6b076b065b0a1b071b0b2a072a032a0ba70a370a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75)) = box30328_29_gram265_run0 := by decide +kernel

private def box30328_29_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram265_run0.bind (run row30328Orientation.signs 32 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b792a687656572a37290726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370b1703170b31031b7867390a2a672a3726372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70b370a270b17092a68765a672a372b052b071a051a6b076b065b0a1b071b0b2a072a032a0ba70a370a0726072b052b271))).map Grid.toRows)
private def box30328_29_gram265_run32 : Option (Grid 12) := box30328_29_gram265_run32Rows.map Grid.ofRows
private theorem box30328_29_gram265_run32_eq : (box30328_29_gram265_run0.bind (run row30328Orientation.signs 32 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b792a687656572a37290726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370b1703170b31031b7867390a2a672a3726372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70b370a270b17092a68765a672a372b052b071a051a6b076b065b0a1b071b0b2a072a032a0ba70a370a0726072b052b271)) = box30328_29_gram265_run32 := by decide +kernel

private def box30328_29_gram265_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram265_run32.bind (run row30328Orientation.signs 32 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b792a687656572a37290726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370b1703170b31031b7867390a2a672a3726372a0726072b052b071))).map Grid.toRows)
private def box30328_29_gram265_run64 : Option (Grid 12) := box30328_29_gram265_run64Rows.map Grid.ofRows
private theorem box30328_29_gram265_run64_eq : (box30328_29_gram265_run32.bind (run row30328Orientation.signs 32 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b792a687656572a37290726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370b1703170b31031b7867390a2a672a3726372a0726072b052b071)) = box30328_29_gram265_run64 := by decide +kernel

private def box30328_29_gram265_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram265_run64.bind (run row30328Orientation.signs 32 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b7))).map Grid.toRows)
private def box30328_29_gram265_run96 : Option (Grid 12) := box30328_29_gram265_run96Rows.map Grid.ofRows
private theorem box30328_29_gram265_run96_eq : (box30328_29_gram265_run64.bind (run row30328Orientation.signs 32 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b7)) = box30328_29_gram265_run96 := by decide +kernel

private def box30328_29_gram265_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram265_run96.bind (run row30328Orientation.signs 7 0x61a99184987291726172873297a0))).map Grid.toRows)
private def box30328_29_gram265_run128 : Option (Grid 12) := box30328_29_gram265_run128Rows.map Grid.ofRows
private theorem box30328_29_gram265_run128_eq : (box30328_29_gram265_run96.bind (run row30328Orientation.signs 7 0x61a99184987291726172873297a0)) = box30328_29_gram265_run128 := by decide +kernel

private theorem box30328_29_gram265_run : box30328_29_gram253_right.bind (run row30328Orientation.signs 135 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b792a687656572a37290726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370b1703170b31031b7867390a2a672a3726372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70b370a270b17092a68765a672a372b052b071a051a6b076b065b0a1b071b0b2a072a032a0ba70a370a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75) = box30328_29_gram265_run128 :=
  run_from_eq row30328Orientation.signs 32 103 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b792a687656572a37290726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370b1703170b31031b7867390a2a672a3726372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70b370a270b17092a68765a672a372b052b071a051a6b076b065b0a1b071b0b2a072a032a0ba70a370a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75 box30328_29_gram265_run0_eq (run_from_eq row30328Orientation.signs 32 71 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b792a687656572a37290726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370b1703170b31031b7867390a2a672a3726372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70b370a270b17092a68765a672a372b052b071a051a6b076b065b0a1b071b0b2a072a032a0ba70a370a0726072b052b271 box30328_29_gram265_run32_eq (run_from_eq row30328Orientation.signs 32 39 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b792a687656572a37290726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370b1703170b31031b7867390a2a672a3726372a0726072b052b071 box30328_29_gram265_run64_eq (run_from_eq row30328Orientation.signs 32 7 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b7 box30328_29_gram265_run96_eq (box30328_29_gram265_run128_eq))))

def box30328_29_gram265 : Tree 12 := .close 135 0x61a99184987291726172873297a032a0813082b680b692a687658653825363b853b78273865390a2a6726572a3726372a07290726072b052a6b076b097a0b2a072a032a0ba70a270b310531031b792a687656572a37290726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370b1703170b31031b7867390a2a672a3726372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70b370a270b17092a68765a672a372b052b071a051a6b076b065b0a1b071b0b2a072a032a0ba70a370a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75
private theorem box30328_29_gram265_checked : box30328_29_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram253_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram265_run (by decide +kernel)

def box30328_29_gram253 : Tree 12 := .split 0 0x0 5 7 (-189358586733260) box30328_29_gram254 box30328_29_gram265
private theorem box30328_29_gram253_checked : box30328_29_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram251_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram253_run box30328_29_gram253_left_eq box30328_29_gram253_right_eq box30328_29_gram254_checked box30328_29_gram265_checked

def box30328_29_gram251 : Tree 12 := .split 5 0xa0b5b052a05140512150 0 7 (51827411798673) box30328_29_gram252 box30328_29_gram253
theorem box30328_29_gram251_checked : box30328_29_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram235_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram251_run box30328_29_gram251_left_eq box30328_29_gram251_right_eq box30328_29_gram252_checked box30328_29_gram253_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
