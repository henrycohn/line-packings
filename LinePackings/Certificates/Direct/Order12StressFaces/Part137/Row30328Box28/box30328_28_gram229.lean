module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram215_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150))).map Grid.toRows)
private def box30328_28_gram229_run0 : Option (Grid 12) := box30328_28_gram229_run0Rows.map Grid.ofRows
private theorem box30328_28_gram229_run0_eq : (box30328_28_gram215_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150)) = box30328_28_gram229_run0 := by decide +kernel

private theorem box30328_28_gram229_run : box30328_28_gram215_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150) = box30328_28_gram229_run0 :=
  box30328_28_gram229_run0_eq

private def box30328_28_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram229_run0 0 0 0 7 (51324154950001) false).map Grid.toRows)
private def box30328_28_gram229_left : Option (Grid 12) := box30328_28_gram229_leftRows.map Grid.ofRows
private theorem box30328_28_gram229_left_eq : splitChild? row30328Orientation.signs box30328_28_gram229_run0 0 0 0 7 (51324154950001) false = box30328_28_gram229_left := by decide +kernel

private def box30328_28_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram229_run0 0 0 0 7 (51324154950001) true).map Grid.toRows)
private def box30328_28_gram229_right : Option (Grid 12) := box30328_28_gram229_rightRows.map Grid.ofRows
private theorem box30328_28_gram229_right_eq : splitChild? row30328Orientation.signs box30328_28_gram229_run0 0 0 0 7 (51324154950001) true = box30328_28_gram229_right := by decide +kernel

private def box30328_28_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram229_left.bind (run row30328Orientation.signs 32 0x647074607640741074a964a940a990a7907671a5a0726072a0b170b1a451a6b076b0a1b071b097a072a0ba70a270b17075ba90a7907672b571a597a290a2a0726072b052a05176b0a1b0b2a072a0ba70a27075ba92a6a672a0726072b052b271b071a051a6b0a1b071b072a0ba70a270b170ba5072b571a5a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b271a05172a0a120712072b5b2a5a07272a0ba70))).map Grid.toRows)
private def box30328_28_gram230_run0 : Option (Grid 12) := box30328_28_gram230_run0Rows.map Grid.ofRows
private theorem box30328_28_gram230_run0_eq : (box30328_28_gram229_left.bind (run row30328Orientation.signs 32 0x647074607640741074a964a940a990a7907671a5a0726072a0b170b1a451a6b076b0a1b071b097a072a0ba70a270b17075ba90a7907672b571a597a290a2a0726072b052a05176b0a1b0b2a072a0ba70a27075ba92a6a672a0726072b052b271b071a051a6b0a1b071b072a0ba70a270b170ba5072b571a5a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b271a05172a0a120712072b5b2a5a07272a0ba70)) = box30328_28_gram230_run0 := by decide +kernel

private def box30328_28_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram230_run0.bind (run row30328Orientation.signs 32 0x647074607640741074a964a940a990a7907671a5a0726072a0b170b1a451a6b076b0a1b071b097a072a0ba70a270b17075ba90a7907672b571a597a290a2a0726072b052a05176b0a1b0b2a072a0ba70a27075ba92a6a672a0726072b052b271b071a051a6b0a1b071b072a0))).map Grid.toRows)
private def box30328_28_gram230_run32 : Option (Grid 12) := box30328_28_gram230_run32Rows.map Grid.ofRows
private theorem box30328_28_gram230_run32_eq : (box30328_28_gram230_run0.bind (run row30328Orientation.signs 32 0x647074607640741074a964a940a990a7907671a5a0726072a0b170b1a451a6b076b0a1b071b097a072a0ba70a270b17075ba90a7907672b571a597a290a2a0726072b052a05176b0a1b0b2a072a0ba70a27075ba92a6a672a0726072b052b271b071a051a6b0a1b071b072a0)) = box30328_28_gram230_run32 := by decide +kernel

private def box30328_28_gram230_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram230_run32.bind (run row30328Orientation.signs 22 0x647074607640741074a964a940a990a7907671a5a0726072a0b170b1a451a6b076b0a1b071b097a072a0ba70))).map Grid.toRows)
private def box30328_28_gram230_run64 : Option (Grid 12) := box30328_28_gram230_run64Rows.map Grid.ofRows
private theorem box30328_28_gram230_run64_eq : (box30328_28_gram230_run32.bind (run row30328Orientation.signs 22 0x647074607640741074a964a940a990a7907671a5a0726072a0b170b1a451a6b076b0a1b071b097a072a0ba70)) = box30328_28_gram230_run64 := by decide +kernel

private theorem box30328_28_gram230_run : box30328_28_gram229_left.bind (run row30328Orientation.signs 86 0x647074607640741074a964a940a990a7907671a5a0726072a0b170b1a451a6b076b0a1b071b097a072a0ba70a270b17075ba90a7907672b571a597a290a2a0726072b052a05176b0a1b0b2a072a0ba70a27075ba92a6a672a0726072b052b271b071a051a6b0a1b071b072a0ba70a270b170ba5072b571a5a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b271a05172a0a120712072b5b2a5a07272a0ba70) = box30328_28_gram230_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x647074607640741074a964a940a990a7907671a5a0726072a0b170b1a451a6b076b0a1b071b097a072a0ba70a270b17075ba90a7907672b571a597a290a2a0726072b052a05176b0a1b0b2a072a0ba70a27075ba92a6a672a0726072b052b271b071a051a6b0a1b071b072a0ba70a270b170ba5072b571a5a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b271a05172a0a120712072b5b2a5a07272a0ba70 box30328_28_gram230_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x647074607640741074a964a940a990a7907671a5a0726072a0b170b1a451a6b076b0a1b071b097a072a0ba70a270b17075ba90a7907672b571a597a290a2a0726072b052a05176b0a1b0b2a072a0ba70a27075ba92a6a672a0726072b052b271b071a051a6b0a1b071b072a0 box30328_28_gram230_run32_eq (box30328_28_gram230_run64_eq))

def box30328_28_gram230 : Tree 12 := .close 86 0x647074607640741074a964a940a990a7907671a5a0726072a0b170b1a451a6b076b0a1b071b097a072a0ba70a270b17075ba90a7907672b571a597a290a2a0726072b052a05176b0a1b0b2a072a0ba70a27075ba92a6a672a0726072b052b271b071a051a6b0a1b071b072a0ba70a270b170ba5072b571a5a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b271a05172a0a120712072b5b2a5a07272a0ba70
private theorem box30328_28_gram230_checked : box30328_28_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram229_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram230_run (by decide +kernel)

private theorem box30328_28_gram231_run : box30328_28_gram229_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram229_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram229_right

private def box30328_28_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram229_right 0 0 5 7 (-189036698875532) false).map Grid.toRows)
private def box30328_28_gram231_left : Option (Grid 12) := box30328_28_gram231_leftRows.map Grid.ofRows
private theorem box30328_28_gram231_left_eq : splitChild? row30328Orientation.signs box30328_28_gram229_right 0 0 5 7 (-189036698875532) false = box30328_28_gram231_left := by decide +kernel

private def box30328_28_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram229_right 0 0 5 7 (-189036698875532) true).map Grid.toRows)
private def box30328_28_gram231_right : Option (Grid 12) := box30328_28_gram231_rightRows.map Grid.ofRows
private theorem box30328_28_gram231_right_eq : splitChild? row30328Orientation.signs box30328_28_gram229_right 0 0 5 7 (-189036698875532) true = box30328_28_gram231_right := by decide +kernel

private def box30328_28_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram231_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram232_run0 : Option (Grid 12) := box30328_28_gram232_run0Rows.map Grid.ofRows
private theorem box30328_28_gram232_run0_eq : (box30328_28_gram231_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_28_gram232_run0 := by decide +kernel

private theorem box30328_28_gram232_run : box30328_28_gram231_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_28_gram232_run0 :=
  box30328_28_gram232_run0_eq

private def box30328_28_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram232_run0 0 0 0 5 (152780222060810) false).map Grid.toRows)
private def box30328_28_gram232_left : Option (Grid 12) := box30328_28_gram232_leftRows.map Grid.ofRows
private theorem box30328_28_gram232_left_eq : splitChild? row30328Orientation.signs box30328_28_gram232_run0 0 0 0 5 (152780222060810) false = box30328_28_gram232_left := by decide +kernel

private def box30328_28_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram232_run0 0 0 0 5 (152780222060810) true).map Grid.toRows)
private def box30328_28_gram232_right : Option (Grid 12) := box30328_28_gram232_rightRows.map Grid.ofRows
private theorem box30328_28_gram232_right_eq : splitChild? row30328Orientation.signs box30328_28_gram232_run0 0 0 0 5 (152780222060810) true = box30328_28_gram232_right := by decide +kernel

private def box30328_28_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram232_left.bind (run row30328Orientation.signs 16 0x92a6637271b0b2a072a032a0a370a8b5a0b5b0a5a672ba704210b052a0512150))).map Grid.toRows)
private def box30328_28_gram233_run0 : Option (Grid 12) := box30328_28_gram233_run0Rows.map Grid.ofRows
private theorem box30328_28_gram233_run0_eq : (box30328_28_gram232_left.bind (run row30328Orientation.signs 16 0x92a6637271b0b2a072a032a0a370a8b5a0b5b0a5a672ba704210b052a0512150)) = box30328_28_gram233_run0 := by decide +kernel

private theorem box30328_28_gram233_run : box30328_28_gram232_left.bind (run row30328Orientation.signs 16 0x92a6637271b0b2a072a032a0a370a8b5a0b5b0a5a672ba704210b052a0512150) = box30328_28_gram233_run0 :=
  box30328_28_gram233_run0_eq

private def box30328_28_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram233_run0 0 0 0 7 (62597051295646) false).map Grid.toRows)
private def box30328_28_gram233_left : Option (Grid 12) := box30328_28_gram233_leftRows.map Grid.ofRows
private theorem box30328_28_gram233_left_eq : splitChild? row30328Orientation.signs box30328_28_gram233_run0 0 0 0 7 (62597051295646) false = box30328_28_gram233_left := by decide +kernel

private def box30328_28_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram233_run0 0 0 0 7 (62597051295646) true).map Grid.toRows)
private def box30328_28_gram233_right : Option (Grid 12) := box30328_28_gram233_rightRows.map Grid.ofRows
private theorem box30328_28_gram233_right_eq : splitChild? row30328Orientation.signs box30328_28_gram233_run0 0 0 0 7 (62597051295646) true = box30328_28_gram233_right := by decide +kernel

private def box30328_28_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram233_left.bind (run row30328Orientation.signs 32 0x6341643163703170431064a940a963b843b831b790a690768653a451a6b076b065b0a1b071b097a0b3706370b31053b731b790a2a6726172a0726072b071b3a072a0ba70a270b170))).map Grid.toRows)
private def box30328_28_gram234_run0 : Option (Grid 12) := box30328_28_gram234_run0Rows.map Grid.ofRows
private theorem box30328_28_gram234_run0_eq : (box30328_28_gram233_left.bind (run row30328Orientation.signs 32 0x6341643163703170431064a940a963b843b831b790a690768653a451a6b076b065b0a1b071b097a0b3706370b31053b731b790a2a6726172a0726072b071b3a072a0ba70a270b170)) = box30328_28_gram234_run0 := by decide +kernel

private def box30328_28_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram234_run0.bind (run row30328Orientation.signs 4 0x6341643163703170))).map Grid.toRows)
private def box30328_28_gram234_run32 : Option (Grid 12) := box30328_28_gram234_run32Rows.map Grid.ofRows
private theorem box30328_28_gram234_run32_eq : (box30328_28_gram234_run0.bind (run row30328Orientation.signs 4 0x6341643163703170)) = box30328_28_gram234_run32 := by decide +kernel

private theorem box30328_28_gram234_run : box30328_28_gram233_left.bind (run row30328Orientation.signs 36 0x6341643163703170431064a940a963b843b831b790a690768653a451a6b076b065b0a1b071b097a0b3706370b31053b731b790a2a6726172a0726072b071b3a072a0ba70a270b170) = box30328_28_gram234_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x6341643163703170431064a940a963b843b831b790a690768653a451a6b076b065b0a1b071b097a0b3706370b31053b731b790a2a6726172a0726072b071b3a072a0ba70a270b170 box30328_28_gram234_run0_eq (box30328_28_gram234_run32_eq)

def box30328_28_gram234 : Tree 12 := .close 36 0x6341643163703170431064a940a963b843b831b790a690768653a451a6b076b065b0a1b071b097a0b3706370b31053b731b790a2a6726172a0726072b071b3a072a0ba70a270b170
private theorem box30328_28_gram234_checked : box30328_28_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram233_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram234_run (by decide +kernel)

private def box30328_28_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram233_right.bind (run row30328Orientation.signs 32 0x63b886538052653263b882b680738653653287b063b8429686538052653276b0637063b882b692a68653825363b882b68653607286b1a6b076b065b063705310321043b853b7b370317031b761726072b3a0a370))).map Grid.toRows)
private def box30328_28_gram235_run0 : Option (Grid 12) := box30328_28_gram235_run0Rows.map Grid.ofRows
private theorem box30328_28_gram235_run0_eq : (box30328_28_gram233_right.bind (run row30328Orientation.signs 32 0x63b886538052653263b882b680738653653287b063b8429686538052653276b0637063b882b692a68653825363b882b68653607286b1a6b076b065b063705310321043b853b7b370317031b761726072b3a0a370)) = box30328_28_gram235_run0 := by decide +kernel

private def box30328_28_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram235_run0.bind (run row30328Orientation.signs 10 0x63b886538052653263b882b680738653653287b0))).map Grid.toRows)
private def box30328_28_gram235_run32 : Option (Grid 12) := box30328_28_gram235_run32Rows.map Grid.ofRows
private theorem box30328_28_gram235_run32_eq : (box30328_28_gram235_run0.bind (run row30328Orientation.signs 10 0x63b886538052653263b882b680738653653287b0)) = box30328_28_gram235_run32 := by decide +kernel

private theorem box30328_28_gram235_run : box30328_28_gram233_right.bind (run row30328Orientation.signs 42 0x63b886538052653263b882b680738653653287b063b8429686538052653276b0637063b882b692a68653825363b882b68653607286b1a6b076b065b063705310321043b853b7b370317031b761726072b3a0a370) = box30328_28_gram235_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x63b886538052653263b882b680738653653287b063b8429686538052653276b0637063b882b692a68653825363b882b68653607286b1a6b076b065b063705310321043b853b7b370317031b761726072b3a0a370 box30328_28_gram235_run0_eq (box30328_28_gram235_run32_eq)

private def box30328_28_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram235_run32 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram235_left : Option (Grid 12) := box30328_28_gram235_leftRows.map Grid.ofRows
private theorem box30328_28_gram235_left_eq : splitChild? row30328Orientation.signs box30328_28_gram235_run32 0 0 5 7 (-199090701332286) false = box30328_28_gram235_left := by decide +kernel

private def box30328_28_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram235_run32 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram235_right : Option (Grid 12) := box30328_28_gram235_rightRows.map Grid.ofRows
private theorem box30328_28_gram235_right_eq : splitChild? row30328Orientation.signs box30328_28_gram235_run32 0 0 5 7 (-199090701332286) true = box30328_28_gram235_right := by decide +kernel

private def box30328_28_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram235_left.bind (run row30328Orientation.signs 32 0x764374a2a43264324361634176b064a963b842b6a496b48661848653653264314231a6b0a4806370a850315081305310321064a963b843b853b78073a8538653a482a872a6726572a37261726072805260524231403187b0a6b076b065b074b0b370a2703170a85031508730b41053b782b672b5a0b571a5b0a5ba7580738653653287b06370))).map Grid.toRows)
private def box30328_28_gram236_run0 : Option (Grid 12) := box30328_28_gram236_run0Rows.map Grid.ofRows
private theorem box30328_28_gram236_run0_eq : (box30328_28_gram235_left.bind (run row30328Orientation.signs 32 0x764374a2a43264324361634176b064a963b842b6a496b48661848653653264314231a6b0a4806370a850315081305310321064a963b843b853b78073a8538653a482a872a6726572a37261726072805260524231403187b0a6b076b065b074b0b370a2703170a85031508730b41053b782b672b5a0b571a5b0a5ba7580738653653287b06370)) = box30328_28_gram236_run0 := by decide +kernel

private def box30328_28_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram236_run0.bind (run row30328Orientation.signs 32 0x764374a2a43264324361634176b064a963b842b6a496b48661848653653264314231a6b0a4806370a850315081305310321064a963b843b853b78073a8538653a482a872a672))).map Grid.toRows)
private def box30328_28_gram236_run32 : Option (Grid 12) := box30328_28_gram236_run32Rows.map Grid.ofRows
private theorem box30328_28_gram236_run32_eq : (box30328_28_gram236_run0.bind (run row30328Orientation.signs 32 0x764374a2a43264324361634176b064a963b842b6a496b48661848653653264314231a6b0a4806370a850315081305310321064a963b843b853b78073a8538653a482a872a672)) = box30328_28_gram236_run32 := by decide +kernel

private def box30328_28_gram236_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram236_run32.bind (run row30328Orientation.signs 3 0x764374a2a432))).map Grid.toRows)
private def box30328_28_gram236_run64 : Option (Grid 12) := box30328_28_gram236_run64Rows.map Grid.ofRows
private theorem box30328_28_gram236_run64_eq : (box30328_28_gram236_run32.bind (run row30328Orientation.signs 3 0x764374a2a432)) = box30328_28_gram236_run64 := by decide +kernel

private theorem box30328_28_gram236_run : box30328_28_gram235_left.bind (run row30328Orientation.signs 67 0x764374a2a43264324361634176b064a963b842b6a496b48661848653653264314231a6b0a4806370a850315081305310321064a963b843b853b78073a8538653a482a872a6726572a37261726072805260524231403187b0a6b076b065b074b0b370a2703170a85031508730b41053b782b672b5a0b571a5b0a5ba7580738653653287b06370) = box30328_28_gram236_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x764374a2a43264324361634176b064a963b842b6a496b48661848653653264314231a6b0a4806370a850315081305310321064a963b843b853b78073a8538653a482a872a6726572a37261726072805260524231403187b0a6b076b065b074b0b370a2703170a85031508730b41053b782b672b5a0b571a5b0a5ba7580738653653287b06370 box30328_28_gram236_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x764374a2a43264324361634176b064a963b842b6a496b48661848653653264314231a6b0a4806370a850315081305310321064a963b843b853b78073a8538653a482a872a672 box30328_28_gram236_run32_eq (box30328_28_gram236_run64_eq))

def box30328_28_gram236 : Tree 12 := .close 67 0x764374a2a43264324361634176b064a963b842b6a496b48661848653653264314231a6b0a4806370a850315081305310321064a963b843b853b78073a8538653a482a872a6726572a37261726072805260524231403187b0a6b076b065b074b0b370a2703170a85031508730b41053b782b672b5a0b571a5b0a5ba7580738653653287b06370
private theorem box30328_28_gram236_checked : box30328_28_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram235_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram236_run (by decide +kernel)

private def box30328_28_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram235_right.bind (run row30328Orientation.signs 13 0x91849872917297a072a08730813090a2a072a270317072b571a5))).map Grid.toRows)
private def box30328_28_gram237_run0 : Option (Grid 12) := box30328_28_gram237_run0Rows.map Grid.ofRows
private theorem box30328_28_gram237_run0_eq : (box30328_28_gram235_right.bind (run row30328Orientation.signs 13 0x91849872917297a072a08730813090a2a072a270317072b571a5)) = box30328_28_gram237_run0 := by decide +kernel

private theorem box30328_28_gram237_run : box30328_28_gram235_right.bind (run row30328Orientation.signs 13 0x91849872917297a072a08730813090a2a072a270317072b571a5) = box30328_28_gram237_run0 :=
  box30328_28_gram237_run0_eq

def box30328_28_gram237 : Tree 12 := .close 13 0x91849872917297a072a08730813090a2a072a270317072b571a5
private theorem box30328_28_gram237_checked : box30328_28_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram235_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram237_run (by decide +kernel)

def box30328_28_gram235 : Tree 12 := .split 42 0x63b886538052653263b882b680738653653287b063b8429686538052653276b0637063b882b692a68653825363b882b68653607286b1a6b076b065b063705310321043b853b7b370317031b761726072b3a0a370 5 7 (-199090701332286) box30328_28_gram236 box30328_28_gram237
private theorem box30328_28_gram235_checked : box30328_28_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram233_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram235_run box30328_28_gram235_left_eq box30328_28_gram235_right_eq box30328_28_gram236_checked box30328_28_gram237_checked

def box30328_28_gram233 : Tree 12 := .split 16 0x92a6637271b0b2a072a032a0a370a8b5a0b5b0a5a672ba704210b052a0512150 0 7 (62597051295646) box30328_28_gram234 box30328_28_gram235
private theorem box30328_28_gram233_checked : box30328_28_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram232_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram233_run box30328_28_gram233_left_eq box30328_28_gram233_right_eq box30328_28_gram234_checked box30328_28_gram235_checked

private def box30328_28_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram232_right.bind (run row30328Orientation.signs 12 0xa0b56072b052a051a1b0b2a072a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_28_gram238_run0 : Option (Grid 12) := box30328_28_gram238_run0Rows.map Grid.ofRows
private theorem box30328_28_gram238_run0_eq : (box30328_28_gram232_right.bind (run row30328Orientation.signs 12 0xa0b56072b052a051a1b0b2a072a0a0b5b0a5b052a0512150)) = box30328_28_gram238_run0 := by decide +kernel

private theorem box30328_28_gram238_run : box30328_28_gram232_right.bind (run row30328Orientation.signs 12 0xa0b56072b052a051a1b0b2a072a0a0b5b0a5b052a0512150) = box30328_28_gram238_run0 :=
  box30328_28_gram238_run0_eq

private def box30328_28_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram238_run0 0 0 0 7 (62597051295646) false).map Grid.toRows)
private def box30328_28_gram238_left : Option (Grid 12) := box30328_28_gram238_leftRows.map Grid.ofRows
private theorem box30328_28_gram238_left_eq : splitChild? row30328Orientation.signs box30328_28_gram238_run0 0 0 0 7 (62597051295646) false = box30328_28_gram238_left := by decide +kernel

private def box30328_28_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram238_run0 0 0 0 7 (62597051295646) true).map Grid.toRows)
private def box30328_28_gram238_right : Option (Grid 12) := box30328_28_gram238_rightRows.map Grid.ofRows
private theorem box30328_28_gram238_right_eq : splitChild? row30328Orientation.signs box30328_28_gram238_run0 0 0 0 7 (62597051295646) true = box30328_28_gram238_right := by decide +kernel

private def box30328_28_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram238_left.bind (run row30328Orientation.signs 32 0x804343828052407174614361317064a963b882b642b643a6a4967496619486538253a67291726172a45164314231a6b076b065b0a1b071b097a072a032a0ba70b370a3706370a270b1703170531064a961a963b843b853b782b6a0b5b0a5865390a2a672917261726072b052a451a051a6b076b065b0a1b071b097a0b2a072a0ba70b3706370a270b1703170ba50b410421063b853b731b792a6a0b5b0a5865390a26072b05286b1a051a6b076b065b0a1b0b3a0b2a072a0ba70b370a3706370a270b170ba5092a6a0b5a672637261726072b052b271b071a051a1b071b072a0ba70a6705370a2703270b170))).map Grid.toRows)
private def box30328_28_gram239_run0 : Option (Grid 12) := box30328_28_gram239_run0Rows.map Grid.ofRows
private theorem box30328_28_gram239_run0_eq : (box30328_28_gram238_left.bind (run row30328Orientation.signs 32 0x804343828052407174614361317064a963b882b642b643a6a4967496619486538253a67291726172a45164314231a6b076b065b0a1b071b097a072a032a0ba70b370a3706370a270b1703170531064a961a963b843b853b782b6a0b5b0a5865390a2a672917261726072b052a451a051a6b076b065b0a1b071b097a0b2a072a0ba70b3706370a270b1703170ba50b410421063b853b731b792a6a0b5b0a5865390a26072b05286b1a051a6b076b065b0a1b0b3a0b2a072a0ba70b370a3706370a270b170ba5092a6a0b5a672637261726072b052b271b071a051a1b071b072a0ba70a6705370a2703270b170)) = box30328_28_gram239_run0 := by decide +kernel

private def box30328_28_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram239_run0.bind (run row30328Orientation.signs 32 0x804343828052407174614361317064a963b882b642b643a6a4967496619486538253a67291726172a45164314231a6b076b065b0a1b071b097a072a032a0ba70b370a3706370a270b1703170531064a961a963b843b853b782b6a0b5b0a5865390a2a672917261726072b052a451a051a6b076b065b0a1b071b097a0b2a072a0ba70b3706370a270b1703170ba50b410421063b853b731b792a6a0b5b0a5865390a26072b05286b1a051a6b0))).map Grid.toRows)
private def box30328_28_gram239_run32 : Option (Grid 12) := box30328_28_gram239_run32Rows.map Grid.ofRows
private theorem box30328_28_gram239_run32_eq : (box30328_28_gram239_run0.bind (run row30328Orientation.signs 32 0x804343828052407174614361317064a963b882b642b643a6a4967496619486538253a67291726172a45164314231a6b076b065b0a1b071b097a072a032a0ba70b370a3706370a270b1703170531064a961a963b843b853b782b6a0b5b0a5865390a2a672917261726072b052a451a051a6b076b065b0a1b071b097a0b2a072a0ba70b3706370a270b1703170ba50b410421063b853b731b792a6a0b5b0a5865390a26072b05286b1a051a6b0)) = box30328_28_gram239_run32 := by decide +kernel

private def box30328_28_gram239_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram239_run32.bind (run row30328Orientation.signs 32 0x804343828052407174614361317064a963b882b642b643a6a4967496619486538253a67291726172a45164314231a6b076b065b0a1b071b097a072a032a0ba70b370a3706370a270b1703170531064a961a963b843b853b782b6a0b5b0a5865390a2a672917261726072b052))).map Grid.toRows)
private def box30328_28_gram239_run64 : Option (Grid 12) := box30328_28_gram239_run64Rows.map Grid.ofRows
private theorem box30328_28_gram239_run64_eq : (box30328_28_gram239_run32.bind (run row30328Orientation.signs 32 0x804343828052407174614361317064a963b882b642b643a6a4967496619486538253a67291726172a45164314231a6b076b065b0a1b071b097a072a032a0ba70b370a3706370a270b1703170531064a961a963b843b853b782b6a0b5b0a5865390a2a672917261726072b052)) = box30328_28_gram239_run64 := by decide +kernel

private def box30328_28_gram239_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram239_run64.bind (run row30328Orientation.signs 22 0x804343828052407174614361317064a963b882b642b643a6a4967496619486538253a67291726172a4516431))).map Grid.toRows)
private def box30328_28_gram239_run96 : Option (Grid 12) := box30328_28_gram239_run96Rows.map Grid.ofRows
private theorem box30328_28_gram239_run96_eq : (box30328_28_gram239_run64.bind (run row30328Orientation.signs 22 0x804343828052407174614361317064a963b882b642b643a6a4967496619486538253a67291726172a4516431)) = box30328_28_gram239_run96 := by decide +kernel

private theorem box30328_28_gram239_run : box30328_28_gram238_left.bind (run row30328Orientation.signs 118 0x804343828052407174614361317064a963b882b642b643a6a4967496619486538253a67291726172a45164314231a6b076b065b0a1b071b097a072a032a0ba70b370a3706370a270b1703170531064a961a963b843b853b782b6a0b5b0a5865390a2a672917261726072b052a451a051a6b076b065b0a1b071b097a0b2a072a0ba70b3706370a270b1703170ba50b410421063b853b731b792a6a0b5b0a5865390a26072b05286b1a051a6b076b065b0a1b0b3a0b2a072a0ba70b370a3706370a270b170ba5092a6a0b5a672637261726072b052b271b071a051a1b071b072a0ba70a6705370a2703270b170) = box30328_28_gram239_run96 :=
  run_from_eq row30328Orientation.signs 32 86 0x804343828052407174614361317064a963b882b642b643a6a4967496619486538253a67291726172a45164314231a6b076b065b0a1b071b097a072a032a0ba70b370a3706370a270b1703170531064a961a963b843b853b782b6a0b5b0a5865390a2a672917261726072b052a451a051a6b076b065b0a1b071b097a0b2a072a0ba70b3706370a270b1703170ba50b410421063b853b731b792a6a0b5b0a5865390a26072b05286b1a051a6b076b065b0a1b0b3a0b2a072a0ba70b370a3706370a270b170ba5092a6a0b5a672637261726072b052b271b071a051a1b071b072a0ba70a6705370a2703270b170 box30328_28_gram239_run0_eq (run_from_eq row30328Orientation.signs 32 54 0x804343828052407174614361317064a963b882b642b643a6a4967496619486538253a67291726172a45164314231a6b076b065b0a1b071b097a072a032a0ba70b370a3706370a270b1703170531064a961a963b843b853b782b6a0b5b0a5865390a2a672917261726072b052a451a051a6b076b065b0a1b071b097a0b2a072a0ba70b3706370a270b1703170ba50b410421063b853b731b792a6a0b5b0a5865390a26072b05286b1a051a6b0 box30328_28_gram239_run32_eq (run_from_eq row30328Orientation.signs 32 22 0x804343828052407174614361317064a963b882b642b643a6a4967496619486538253a67291726172a45164314231a6b076b065b0a1b071b097a072a032a0ba70b370a3706370a270b1703170531064a961a963b843b853b782b6a0b5b0a5865390a2a672917261726072b052 box30328_28_gram239_run64_eq (box30328_28_gram239_run96_eq)))

def box30328_28_gram239 : Tree 12 := .close 118 0x804343828052407174614361317064a963b882b642b643a6a4967496619486538253a67291726172a45164314231a6b076b065b0a1b071b097a072a032a0ba70b370a3706370a270b1703170531064a961a963b843b853b782b6a0b5b0a5865390a2a672917261726072b052a451a051a6b076b065b0a1b071b097a0b2a072a0ba70b3706370a270b1703170ba50b410421063b853b731b792a6a0b5b0a5865390a26072b05286b1a051a6b076b065b0a1b0b3a0b2a072a0ba70b370a3706370a270b170ba5092a6a0b5a672637261726072b052b271b071a051a1b071b072a0ba70a6705370a2703270b170
private theorem box30328_28_gram239_checked : box30328_28_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram238_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram239_run (by decide +kernel)

private def box30328_28_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram238_right.bind (run row30328Orientation.signs 5 0x3120a8b5637271b03270))).map Grid.toRows)
private def box30328_28_gram240_run0 : Option (Grid 12) := box30328_28_gram240_run0Rows.map Grid.ofRows
private theorem box30328_28_gram240_run0_eq : (box30328_28_gram238_right.bind (run row30328Orientation.signs 5 0x3120a8b5637271b03270)) = box30328_28_gram240_run0 := by decide +kernel

private theorem box30328_28_gram240_run : box30328_28_gram238_right.bind (run row30328Orientation.signs 5 0x3120a8b5637271b03270) = box30328_28_gram240_run0 :=
  box30328_28_gram240_run0_eq

private def box30328_28_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram240_run0 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram240_left : Option (Grid 12) := box30328_28_gram240_leftRows.map Grid.ofRows
private theorem box30328_28_gram240_left_eq : splitChild? row30328Orientation.signs box30328_28_gram240_run0 0 0 5 7 (-199090701332286) false = box30328_28_gram240_left := by decide +kernel

private def box30328_28_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram240_run0 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram240_right : Option (Grid 12) := box30328_28_gram240_rightRows.map Grid.ofRows
private theorem box30328_28_gram240_right_eq : splitChild? row30328Orientation.signs box30328_28_gram240_run0 0 0 5 7 (-199090701332286) true = box30328_28_gram240_right := by decide +kernel

private def box30328_28_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram240_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram241_run0 : Option (Grid 12) := box30328_28_gram241_run0Rows.map Grid.ofRows
private theorem box30328_28_gram241_run0_eq : (box30328_28_gram240_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram241_run0 := by decide +kernel

private theorem box30328_28_gram241_run : box30328_28_gram240_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram241_run0 :=
  box30328_28_gram241_run0_eq

def box30328_28_gram241 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram241_checked : box30328_28_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram240_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram241_run (by decide +kernel)

private def box30328_28_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram240_right.bind (run row30328Orientation.signs 32 0x61a991849872917281726172873297a072a082b692a687538653825390a2a6b076b065b086a06370a2705310321092a6a853a672a372a0726072b052b071a051a6b0a1b071b0b2a082a072a0a270b170317072b5a0b571a5b0a5ba7582738073a85387535370))).map Grid.toRows)
private def box30328_28_gram242_run0 : Option (Grid 12) := box30328_28_gram242_run0Rows.map Grid.ofRows
private theorem box30328_28_gram242_run0_eq : (box30328_28_gram240_right.bind (run row30328Orientation.signs 32 0x61a991849872917281726172873297a072a082b692a687538653825390a2a6b076b065b086a06370a2705310321092a6a853a672a372a0726072b052b071a051a6b0a1b071b0b2a082a072a0a270b170317072b5a0b571a5b0a5ba7582738073a85387535370)) = box30328_28_gram242_run0 := by decide +kernel

private def box30328_28_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram242_run0.bind (run row30328Orientation.signs 19 0x61a991849872917281726172873297a072a082b692a687538653825390a2a6b076b065b086a0))).map Grid.toRows)
private def box30328_28_gram242_run32 : Option (Grid 12) := box30328_28_gram242_run32Rows.map Grid.ofRows
private theorem box30328_28_gram242_run32_eq : (box30328_28_gram242_run0.bind (run row30328Orientation.signs 19 0x61a991849872917281726172873297a072a082b692a687538653825390a2a6b076b065b086a0)) = box30328_28_gram242_run32 := by decide +kernel

private theorem box30328_28_gram242_run : box30328_28_gram240_right.bind (run row30328Orientation.signs 51 0x61a991849872917281726172873297a072a082b692a687538653825390a2a6b076b065b086a06370a2705310321092a6a853a672a372a0726072b052b071a051a6b0a1b071b0b2a082a072a0a270b170317072b5a0b571a5b0a5ba7582738073a85387535370) = box30328_28_gram242_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x61a991849872917281726172873297a072a082b692a687538653825390a2a6b076b065b086a06370a2705310321092a6a853a672a372a0726072b052b071a051a6b0a1b071b0b2a082a072a0a270b170317072b5a0b571a5b0a5ba7582738073a85387535370 box30328_28_gram242_run0_eq (box30328_28_gram242_run32_eq)

def box30328_28_gram242 : Tree 12 := .close 51 0x61a991849872917281726172873297a072a082b692a687538653825390a2a6b076b065b086a06370a2705310321092a6a853a672a372a0726072b052b071a051a6b0a1b071b0b2a082a072a0a270b170317072b5a0b571a5b0a5ba7582738073a85387535370
private theorem box30328_28_gram242_checked : box30328_28_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram240_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram242_run (by decide +kernel)

def box30328_28_gram240 : Tree 12 := .split 5 0x3120a8b5637271b03270 5 7 (-199090701332286) box30328_28_gram241 box30328_28_gram242
private theorem box30328_28_gram240_checked : box30328_28_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram238_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram240_run box30328_28_gram240_left_eq box30328_28_gram240_right_eq box30328_28_gram241_checked box30328_28_gram242_checked

def box30328_28_gram238 : Tree 12 := .split 12 0xa0b56072b052a051a1b0b2a072a0a0b5b0a5b052a0512150 0 7 (62597051295646) box30328_28_gram239 box30328_28_gram240
private theorem box30328_28_gram238_checked : box30328_28_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram232_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram238_run box30328_28_gram238_left_eq box30328_28_gram238_right_eq box30328_28_gram239_checked box30328_28_gram240_checked

def box30328_28_gram232 : Tree 12 := .split 12 0x72b571a5a1b0b2a0b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (152780222060810) box30328_28_gram233 box30328_28_gram238
private theorem box30328_28_gram232_checked : box30328_28_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram231_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram232_run box30328_28_gram232_left_eq box30328_28_gram232_right_eq box30328_28_gram233_checked box30328_28_gram238_checked

private def box30328_28_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram231_right.bind (run row30328Orientation.signs 32 0x918498729172873297a032a0813031b782b680b68653825390a26572a3726372a0726072a05132a0b310531063b853b731b792a686738273a672a3726372a6b076b0a1b071b072a032a0ba70b370a270b170b31031b787656572a372a0726072b052b071a05176b065b0a1b071b0b3a0b2a072a032a0ba70a370a270b170a0726072b052b271b071a051a1b071b072a0ba70a270b17072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_28_gram243_run0 : Option (Grid 12) := box30328_28_gram243_run0Rows.map Grid.ofRows
private theorem box30328_28_gram243_run0_eq : (box30328_28_gram231_right.bind (run row30328Orientation.signs 32 0x918498729172873297a032a0813031b782b680b68653825390a26572a3726372a0726072a05132a0b310531063b853b731b792a686738273a672a3726372a6b076b0a1b071b072a032a0ba70b370a270b170b31031b787656572a372a0726072b052b071a05176b065b0a1b071b0b3a0b2a072a032a0ba70a370a270b170a0726072b052b271b071a051a1b071b072a0ba70a270b17072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_28_gram243_run0 := by decide +kernel

private def box30328_28_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram243_run0.bind (run row30328Orientation.signs 32 0x918498729172873297a032a0813031b782b680b68653825390a26572a3726372a0726072a05132a0b310531063b853b731b792a686738273a672a3726372a6b076b0a1b071b072a032a0ba70b370a270b170b31031b787656572a372a0726072b052b071a05176b065b0a1b071b0b3a0b2a072a032a0ba70a370a270b170a0726072b052b271))).map Grid.toRows)
private def box30328_28_gram243_run32 : Option (Grid 12) := box30328_28_gram243_run32Rows.map Grid.ofRows
private theorem box30328_28_gram243_run32_eq : (box30328_28_gram243_run0.bind (run row30328Orientation.signs 32 0x918498729172873297a032a0813031b782b680b68653825390a26572a3726372a0726072a05132a0b310531063b853b731b792a686738273a672a3726372a6b076b0a1b071b072a032a0ba70b370a270b170b31031b787656572a372a0726072b052b071a05176b065b0a1b071b0b3a0b2a072a032a0ba70a370a270b170a0726072b052b271)) = box30328_28_gram243_run32 := by decide +kernel

private def box30328_28_gram243_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram243_run32.bind (run row30328Orientation.signs 32 0x918498729172873297a032a0813031b782b680b68653825390a26572a3726372a0726072a05132a0b310531063b853b731b792a686738273a672a3726372a6b076b0a1b071b0))).map Grid.toRows)
private def box30328_28_gram243_run64 : Option (Grid 12) := box30328_28_gram243_run64Rows.map Grid.ofRows
private theorem box30328_28_gram243_run64_eq : (box30328_28_gram243_run32.bind (run row30328Orientation.signs 32 0x918498729172873297a032a0813031b782b680b68653825390a26572a3726372a0726072a05132a0b310531063b853b731b792a686738273a672a3726372a6b076b0a1b071b0)) = box30328_28_gram243_run64 := by decide +kernel

private def box30328_28_gram243_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram243_run64.bind (run row30328Orientation.signs 3 0x918498729172))).map Grid.toRows)
private def box30328_28_gram243_run96 : Option (Grid 12) := box30328_28_gram243_run96Rows.map Grid.ofRows
private theorem box30328_28_gram243_run96_eq : (box30328_28_gram243_run64.bind (run row30328Orientation.signs 3 0x918498729172)) = box30328_28_gram243_run96 := by decide +kernel

private theorem box30328_28_gram243_run : box30328_28_gram231_right.bind (run row30328Orientation.signs 99 0x918498729172873297a032a0813031b782b680b68653825390a26572a3726372a0726072a05132a0b310531063b853b731b792a686738273a672a3726372a6b076b0a1b071b072a032a0ba70b370a270b170b31031b787656572a372a0726072b052b071a05176b065b0a1b071b0b3a0b2a072a032a0ba70a370a270b170a0726072b052b271b071a051a1b071b072a0ba70a270b17072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_28_gram243_run96 :=
  run_from_eq row30328Orientation.signs 32 67 0x918498729172873297a032a0813031b782b680b68653825390a26572a3726372a0726072a05132a0b310531063b853b731b792a686738273a672a3726372a6b076b0a1b071b072a032a0ba70b370a270b170b31031b787656572a372a0726072b052b071a05176b065b0a1b071b0b3a0b2a072a032a0ba70a370a270b170a0726072b052b271b071a051a1b071b072a0ba70a270b17072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_28_gram243_run0_eq (run_from_eq row30328Orientation.signs 32 35 0x918498729172873297a032a0813031b782b680b68653825390a26572a3726372a0726072a05132a0b310531063b853b731b792a686738273a672a3726372a6b076b0a1b071b072a032a0ba70b370a270b170b31031b787656572a372a0726072b052b071a05176b065b0a1b071b0b3a0b2a072a032a0ba70a370a270b170a0726072b052b271 box30328_28_gram243_run32_eq (run_from_eq row30328Orientation.signs 32 3 0x918498729172873297a032a0813031b782b680b68653825390a26572a3726372a0726072a05132a0b310531063b853b731b792a686738273a672a3726372a6b076b0a1b071b0 box30328_28_gram243_run64_eq (box30328_28_gram243_run96_eq)))

def box30328_28_gram243 : Tree 12 := .close 99 0x918498729172873297a032a0813031b782b680b68653825390a26572a3726372a0726072a05132a0b310531063b853b731b792a686738273a672a3726372a6b076b0a1b071b072a032a0ba70b370a270b170b31031b787656572a372a0726072b052b071a05176b065b0a1b071b0b3a0b2a072a032a0ba70a370a270b170a0726072b052b271b071a051a1b071b072a0ba70a270b17072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_28_gram243_checked : box30328_28_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram231_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram243_run (by decide +kernel)

def box30328_28_gram231 : Tree 12 := .split 0 0x0 5 7 (-189036698875532) box30328_28_gram232 box30328_28_gram243
private theorem box30328_28_gram231_checked : box30328_28_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram229_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram231_run box30328_28_gram231_left_eq box30328_28_gram231_right_eq box30328_28_gram232_checked box30328_28_gram243_checked

def box30328_28_gram229 : Tree 12 := .split 5 0xa0b5b052a05140512150 0 7 (51324154950001) box30328_28_gram230 box30328_28_gram231
theorem box30328_28_gram229_checked : box30328_28_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram215_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram229_run box30328_28_gram229_left_eq box30328_28_gram229_right_eq box30328_28_gram230_checked box30328_28_gram231_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
