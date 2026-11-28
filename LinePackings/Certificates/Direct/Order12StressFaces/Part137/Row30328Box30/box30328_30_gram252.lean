module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram251_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_30_gram252_run0 : Option (Grid 12) := box30328_30_gram252_run0Rows.map Grid.ofRows
private theorem box30328_30_gram252_run0_eq : (box30328_30_gram251_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150)) = box30328_30_gram252_run0 := by decide +kernel

private theorem box30328_30_gram252_run : box30328_30_gram251_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150) = box30328_30_gram252_run0 :=
  box30328_30_gram252_run0_eq

private def box30328_30_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram252_run0 0 0 0 7 (52331092921398) false).map Grid.toRows)
private def box30328_30_gram252_left : Option (Grid 12) := box30328_30_gram252_leftRows.map Grid.ofRows
private theorem box30328_30_gram252_left_eq : splitChild? row30328Orientation.signs box30328_30_gram252_run0 0 0 0 7 (52331092921398) false = box30328_30_gram252_left := by decide +kernel

private def box30328_30_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram252_run0 0 0 0 7 (52331092921398) true).map Grid.toRows)
private def box30328_30_gram252_right : Option (Grid 12) := box30328_30_gram252_rightRows.map Grid.ofRows
private theorem box30328_30_gram252_right_eq : splitChild? row30328Orientation.signs box30328_30_gram252_run0 0 0 0 7 (52331092921398) true = box30328_30_gram252_right := by decide +kernel

private def box30328_30_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram252_left.bind (run row30328Orientation.signs 32 0x641064a961a960a940a990a790a670a5a07590a2a67291726172a07260727052a4514051a6b076b0a1b097a075a072a0ba70a270b170217050a792a672b571a570a590a2a0726072b052b071a05171b075a072a0a670a27050a792a672b571a5b0a5a0726072b052b271a051ba70a1207120721072b5b2a571a5a672a172a072b052b271ba7071207210))).map Grid.toRows)
private def box30328_30_gram253_run0 : Option (Grid 12) := box30328_30_gram253_run0Rows.map Grid.ofRows
private theorem box30328_30_gram253_run0_eq : (box30328_30_gram252_left.bind (run row30328Orientation.signs 32 0x641064a961a960a940a990a790a670a5a07590a2a67291726172a07260727052a4514051a6b076b0a1b097a075a072a0ba70a270b170217050a792a672b571a570a590a2a0726072b052b071a05171b075a072a0a670a27050a792a672b571a5b0a5a0726072b052b271a051ba70a1207120721072b5b2a571a5a672a172a072b052b271ba7071207210)) = box30328_30_gram253_run0 := by decide +kernel

private def box30328_30_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram253_run0.bind (run row30328Orientation.signs 32 0x641064a961a960a940a990a790a670a5a07590a2a67291726172a07260727052a4514051a6b076b0a1b097a075a072a0ba70a270b170217050a792a672b571a570a590a2a0726072b052))).map Grid.toRows)
private def box30328_30_gram253_run32 : Option (Grid 12) := box30328_30_gram253_run32Rows.map Grid.ofRows
private theorem box30328_30_gram253_run32_eq : (box30328_30_gram253_run0.bind (run row30328Orientation.signs 32 0x641064a961a960a940a990a790a670a5a07590a2a67291726172a07260727052a4514051a6b076b0a1b097a075a072a0ba70a270b170217050a792a672b571a570a590a2a0726072b052)) = box30328_30_gram253_run32 := by decide +kernel

private def box30328_30_gram253_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram253_run32.bind (run row30328Orientation.signs 5 0x641064a961a960a940a9))).map Grid.toRows)
private def box30328_30_gram253_run64 : Option (Grid 12) := box30328_30_gram253_run64Rows.map Grid.ofRows
private theorem box30328_30_gram253_run64_eq : (box30328_30_gram253_run32.bind (run row30328Orientation.signs 5 0x641064a961a960a940a9)) = box30328_30_gram253_run64 := by decide +kernel

private theorem box30328_30_gram253_run : box30328_30_gram252_left.bind (run row30328Orientation.signs 69 0x641064a961a960a940a990a790a670a5a07590a2a67291726172a07260727052a4514051a6b076b0a1b097a075a072a0ba70a270b170217050a792a672b571a570a590a2a0726072b052b071a05171b075a072a0a670a27050a792a672b571a5b0a5a0726072b052b271a051ba70a1207120721072b5b2a571a5a672a172a072b052b271ba7071207210) = box30328_30_gram253_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x641064a961a960a940a990a790a670a5a07590a2a67291726172a07260727052a4514051a6b076b0a1b097a075a072a0ba70a270b170217050a792a672b571a570a590a2a0726072b052b071a05171b075a072a0a670a27050a792a672b571a5b0a5a0726072b052b271a051ba70a1207120721072b5b2a571a5a672a172a072b052b271ba7071207210 box30328_30_gram253_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x641064a961a960a940a990a790a670a5a07590a2a67291726172a07260727052a4514051a6b076b0a1b097a075a072a0ba70a270b170217050a792a672b571a570a590a2a0726072b052 box30328_30_gram253_run32_eq (box30328_30_gram253_run64_eq))

def box30328_30_gram253 : Tree 12 := .close 69 0x641064a961a960a940a990a790a670a5a07590a2a67291726172a07260727052a4514051a6b076b0a1b097a075a072a0ba70a270b170217050a792a672b571a570a590a2a0726072b052b071a05171b075a072a0a670a27050a792a672b571a5b0a5a0726072b052b271a051ba70a1207120721072b5b2a571a5a672a172a072b052b271ba7071207210
private theorem box30328_30_gram253_checked : box30328_30_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram252_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram253_run (by decide +kernel)

private theorem box30328_30_gram254_run : box30328_30_gram252_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram252_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram252_right

private def box30328_30_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram252_right 0 0 5 7 (-189682446628139) false).map Grid.toRows)
private def box30328_30_gram254_left : Option (Grid 12) := box30328_30_gram254_leftRows.map Grid.ofRows
private theorem box30328_30_gram254_left_eq : splitChild? row30328Orientation.signs box30328_30_gram252_right 0 0 5 7 (-189682446628139) false = box30328_30_gram254_left := by decide +kernel

private def box30328_30_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram252_right 0 0 5 7 (-189682446628139) true).map Grid.toRows)
private def box30328_30_gram254_right : Option (Grid 12) := box30328_30_gram254_rightRows.map Grid.ofRows
private theorem box30328_30_gram254_right_eq : splitChild? row30328Orientation.signs box30328_30_gram252_right 0 0 5 7 (-189682446628139) true = box30328_30_gram254_right := by decide +kernel

private def box30328_30_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram254_left.bind (run row30328Orientation.signs 18 0x72b571a5a072b27171b072a0a12071a5b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram255_run0 : Option (Grid 12) := box30328_30_gram255_run0Rows.map Grid.ofRows
private theorem box30328_30_gram255_run0_eq : (box30328_30_gram254_left.bind (run row30328Orientation.signs 18 0x72b571a5a072b27171b072a0a12071a5b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75)) = box30328_30_gram255_run0 := by decide +kernel

private theorem box30328_30_gram255_run : box30328_30_gram254_left.bind (run row30328Orientation.signs 18 0x72b571a5a072b27171b072a0a12071a5b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75) = box30328_30_gram255_run0 :=
  box30328_30_gram255_run0_eq

private def box30328_30_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram255_run0 0 0 0 5 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram255_left : Option (Grid 12) := box30328_30_gram255_leftRows.map Grid.ofRows
private theorem box30328_30_gram255_left_eq : splitChild? row30328Orientation.signs box30328_30_gram255_run0 0 0 0 5 (130922616308685) false = box30328_30_gram255_left := by decide +kernel

private def box30328_30_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram255_run0 0 0 0 5 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram255_right : Option (Grid 12) := box30328_30_gram255_rightRows.map Grid.ofRows
private theorem box30328_30_gram255_right_eq : splitChild? row30328Orientation.signs box30328_30_gram255_run0 0 0 0 5 (130922616308685) true = box30328_30_gram255_right := by decide +kernel

private def box30328_30_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram255_left.bind (run row30328Orientation.signs 32 0x53b731b792a66052a6b065b0b3a0a372607276b032a0a372605265b032a0a37232a0a37232a0b250b410a8b5a672a372a0726072b071ba70a2703270b170712072104210b052a0512150))).map Grid.toRows)
private def box30328_30_gram256_run0 : Option (Grid 12) := box30328_30_gram256_run0Rows.map Grid.ofRows
private theorem box30328_30_gram256_run0_eq : (box30328_30_gram255_left.bind (run row30328Orientation.signs 32 0x53b731b792a66052a6b065b0b3a0a372607276b032a0a372605265b032a0a37232a0a37232a0b250b410a8b5a672a372a0726072b071ba70a2703270b170712072104210b052a0512150)) = box30328_30_gram256_run0 := by decide +kernel

private def box30328_30_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram256_run0.bind (run row30328Orientation.signs 5 0x53b731b792a66052a6b0))).map Grid.toRows)
private def box30328_30_gram256_run32 : Option (Grid 12) := box30328_30_gram256_run32Rows.map Grid.ofRows
private theorem box30328_30_gram256_run32_eq : (box30328_30_gram256_run0.bind (run row30328Orientation.signs 5 0x53b731b792a66052a6b0)) = box30328_30_gram256_run32 := by decide +kernel

private theorem box30328_30_gram256_run : box30328_30_gram255_left.bind (run row30328Orientation.signs 37 0x53b731b792a66052a6b065b0b3a0a372607276b032a0a372605265b032a0a37232a0a37232a0b250b410a8b5a672a372a0726072b071ba70a2703270b170712072104210b052a0512150) = box30328_30_gram256_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x53b731b792a66052a6b065b0b3a0a372607276b032a0a372605265b032a0a37232a0a37232a0b250b410a8b5a672a372a0726072b071ba70a2703270b170712072104210b052a0512150 box30328_30_gram256_run0_eq (box30328_30_gram256_run32_eq)

private def box30328_30_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram256_run32 0 0 0 7 (63558453405296) false).map Grid.toRows)
private def box30328_30_gram256_left : Option (Grid 12) := box30328_30_gram256_leftRows.map Grid.ofRows
private theorem box30328_30_gram256_left_eq : splitChild? row30328Orientation.signs box30328_30_gram256_run32 0 0 0 7 (63558453405296) false = box30328_30_gram256_left := by decide +kernel

private def box30328_30_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram256_run32 0 0 0 7 (63558453405296) true).map Grid.toRows)
private def box30328_30_gram256_right : Option (Grid 12) := box30328_30_gram256_rightRows.map Grid.ofRows
private theorem box30328_30_gram256_right_eq : splitChild? row30328Orientation.signs box30328_30_gram256_run32 0 0 0 7 (63558453405296) true = box30328_30_gram256_right := by decide +kernel

private def box30328_30_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram256_left.bind (run row30328Orientation.signs 32 0x71969184987291726172873287b076b097a087308130321082b680b692a670a5b275865390a2a67265726372a0726072b071a6b076b0ba70a27032703170217071207210))).map Grid.toRows)
private def box30328_30_gram257_run0 : Option (Grid 12) := box30328_30_gram257_run0Rows.map Grid.ofRows
private theorem box30328_30_gram257_run0_eq : (box30328_30_gram256_left.bind (run row30328Orientation.signs 32 0x71969184987291726172873287b076b097a087308130321082b680b692a670a5b275865390a2a67265726372a0726072b071a6b076b0ba70a27032703170217071207210)) = box30328_30_gram257_run0 := by decide +kernel

private def box30328_30_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram257_run0.bind (run row30328Orientation.signs 2 0x71969184))).map Grid.toRows)
private def box30328_30_gram257_run32 : Option (Grid 12) := box30328_30_gram257_run32Rows.map Grid.ofRows
private theorem box30328_30_gram257_run32_eq : (box30328_30_gram257_run0.bind (run row30328Orientation.signs 2 0x71969184)) = box30328_30_gram257_run32 := by decide +kernel

private theorem box30328_30_gram257_run : box30328_30_gram256_left.bind (run row30328Orientation.signs 34 0x71969184987291726172873287b076b097a087308130321082b680b692a670a5b275865390a2a67265726372a0726072b071a6b076b0ba70a27032703170217071207210) = box30328_30_gram257_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x71969184987291726172873287b076b097a087308130321082b680b692a670a5b275865390a2a67265726372a0726072b071a6b076b0ba70a27032703170217071207210 box30328_30_gram257_run0_eq (box30328_30_gram257_run32_eq)

def box30328_30_gram257 : Tree 12 := .close 34 0x71969184987291726172873287b076b097a087308130321082b680b692a670a5b275865390a2a67265726372a0726072b071a6b076b0ba70a27032703170217071207210
private theorem box30328_30_gram257_checked : box30328_30_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram256_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram257_run (by decide +kernel)

private def box30328_30_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram256_right.bind (run row30328Orientation.signs 20 0x76b065b063b886538253607263b882b6865363725310321043b853b7b370317031b776b0b3a0a370))).map Grid.toRows)
private def box30328_30_gram258_run0 : Option (Grid 12) := box30328_30_gram258_run0Rows.map Grid.ofRows
private theorem box30328_30_gram258_run0_eq : (box30328_30_gram256_right.bind (run row30328Orientation.signs 20 0x76b065b063b886538253607263b882b6865363725310321043b853b7b370317031b776b0b3a0a370)) = box30328_30_gram258_run0 := by decide +kernel

private theorem box30328_30_gram258_run : box30328_30_gram256_right.bind (run row30328Orientation.signs 20 0x76b065b063b886538253607263b882b6865363725310321043b853b7b370317031b776b0b3a0a370) = box30328_30_gram258_run0 :=
  box30328_30_gram258_run0_eq

private def box30328_30_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram258_run0 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram258_left : Option (Grid 12) := box30328_30_gram258_leftRows.map Grid.ofRows
private theorem box30328_30_gram258_left_eq : splitChild? row30328Orientation.signs box30328_30_gram258_run0 0 0 5 7 (-199598293162056) false = box30328_30_gram258_left := by decide +kernel

private def box30328_30_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram258_run0 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram258_right : Option (Grid 12) := box30328_30_gram258_rightRows.map Grid.ofRows
private theorem box30328_30_gram258_right_eq : splitChild? row30328Orientation.signs box30328_30_gram258_run0 0 0 5 7 (-199598293162056) true = box30328_30_gram258_right := by decide +kernel

private def box30328_30_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram258_left.bind (run row30328Orientation.signs 32 0x604164314031431064a963b843b840b6b486619491849864a463865343826372917261726072b4616431a6b076b065b097a0813064a961a963b882b692a642969184865390a2a4829872637291726172607280526052a832873287b0a6b076b065b097a0813064a963b882b692a642968073a8538653825390a26372607280526052423187b0a6b076b065b064a963b843b853b782b692a686538253a3726372607280526052a4324271a6b076b065b0b370a120321063b874838653a6726572a3726372a07260728732b0714231a270b17031707120721063b853b782b672b571a586536572))).map Grid.toRows)
private def box30328_30_gram259_run0 : Option (Grid 12) := box30328_30_gram259_run0Rows.map Grid.ofRows
private theorem box30328_30_gram259_run0_eq : (box30328_30_gram258_left.bind (run row30328Orientation.signs 32 0x604164314031431064a963b843b840b6b486619491849864a463865343826372917261726072b4616431a6b076b065b097a0813064a961a963b882b692a642969184865390a2a4829872637291726172607280526052a832873287b0a6b076b065b097a0813064a963b882b692a642968073a8538653825390a26372607280526052423187b0a6b076b065b064a963b843b853b782b692a686538253a3726372607280526052a4324271a6b076b065b0b370a120321063b874838653a6726572a3726372a07260728732b0714231a270b17031707120721063b853b782b672b571a586536572)) = box30328_30_gram259_run0 := by decide +kernel

private def box30328_30_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram259_run0.bind (run row30328Orientation.signs 32 0x604164314031431064a963b843b840b6b486619491849864a463865343826372917261726072b4616431a6b076b065b097a0813064a961a963b882b692a642969184865390a2a4829872637291726172607280526052a832873287b0a6b076b065b097a0813064a963b882b692a642968073a8538653825390a26372607280526052423187b0a6b076b065b064a963b843b853b782b692a686538253a3726372607280526052))).map Grid.toRows)
private def box30328_30_gram259_run32 : Option (Grid 12) := box30328_30_gram259_run32Rows.map Grid.ofRows
private theorem box30328_30_gram259_run32_eq : (box30328_30_gram259_run0.bind (run row30328Orientation.signs 32 0x604164314031431064a963b843b840b6b486619491849864a463865343826372917261726072b4616431a6b076b065b097a0813064a961a963b882b692a642969184865390a2a4829872637291726172607280526052a832873287b0a6b076b065b097a0813064a963b882b692a642968073a8538653825390a26372607280526052423187b0a6b076b065b064a963b843b853b782b692a686538253a3726372607280526052)) = box30328_30_gram259_run32 := by decide +kernel

private def box30328_30_gram259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram259_run32.bind (run row30328Orientation.signs 32 0x604164314031431064a963b843b840b6b486619491849864a463865343826372917261726072b4616431a6b076b065b097a0813064a961a963b882b692a642969184865390a2a4829872637291726172607280526052a832873287b0a6b076b065b097a08130))).map Grid.toRows)
private def box30328_30_gram259_run64 : Option (Grid 12) := box30328_30_gram259_run64Rows.map Grid.ofRows
private theorem box30328_30_gram259_run64_eq : (box30328_30_gram259_run32.bind (run row30328Orientation.signs 32 0x604164314031431064a963b843b840b6b486619491849864a463865343826372917261726072b4616431a6b076b065b097a0813064a961a963b882b692a642969184865390a2a4829872637291726172607280526052a832873287b0a6b076b065b097a08130)) = box30328_30_gram259_run64 := by decide +kernel

private def box30328_30_gram259_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram259_run64.bind (run row30328Orientation.signs 19 0x604164314031431064a963b843b840b6b486619491849864a463865343826372917261726072))).map Grid.toRows)
private def box30328_30_gram259_run96 : Option (Grid 12) := box30328_30_gram259_run96Rows.map Grid.ofRows
private theorem box30328_30_gram259_run96_eq : (box30328_30_gram259_run64.bind (run row30328Orientation.signs 19 0x604164314031431064a963b843b840b6b486619491849864a463865343826372917261726072)) = box30328_30_gram259_run96 := by decide +kernel

private theorem box30328_30_gram259_run : box30328_30_gram258_left.bind (run row30328Orientation.signs 115 0x604164314031431064a963b843b840b6b486619491849864a463865343826372917261726072b4616431a6b076b065b097a0813064a961a963b882b692a642969184865390a2a4829872637291726172607280526052a832873287b0a6b076b065b097a0813064a963b882b692a642968073a8538653825390a26372607280526052423187b0a6b076b065b064a963b843b853b782b692a686538253a3726372607280526052a4324271a6b076b065b0b370a120321063b874838653a6726572a3726372a07260728732b0714231a270b17031707120721063b853b782b672b571a586536572) = box30328_30_gram259_run96 :=
  run_from_eq row30328Orientation.signs 32 83 0x604164314031431064a963b843b840b6b486619491849864a463865343826372917261726072b4616431a6b076b065b097a0813064a961a963b882b692a642969184865390a2a4829872637291726172607280526052a832873287b0a6b076b065b097a0813064a963b882b692a642968073a8538653825390a26372607280526052423187b0a6b076b065b064a963b843b853b782b692a686538253a3726372607280526052a4324271a6b076b065b0b370a120321063b874838653a6726572a3726372a07260728732b0714231a270b17031707120721063b853b782b672b571a586536572 box30328_30_gram259_run0_eq (run_from_eq row30328Orientation.signs 32 51 0x604164314031431064a963b843b840b6b486619491849864a463865343826372917261726072b4616431a6b076b065b097a0813064a961a963b882b692a642969184865390a2a4829872637291726172607280526052a832873287b0a6b076b065b097a0813064a963b882b692a642968073a8538653825390a26372607280526052423187b0a6b076b065b064a963b843b853b782b692a686538253a3726372607280526052 box30328_30_gram259_run32_eq (run_from_eq row30328Orientation.signs 32 19 0x604164314031431064a963b843b840b6b486619491849864a463865343826372917261726072b4616431a6b076b065b097a0813064a961a963b882b692a642969184865390a2a4829872637291726172607280526052a832873287b0a6b076b065b097a08130 box30328_30_gram259_run64_eq (box30328_30_gram259_run96_eq)))

def box30328_30_gram259 : Tree 12 := .close 115 0x604164314031431064a963b843b840b6b486619491849864a463865343826372917261726072b4616431a6b076b065b097a0813064a961a963b882b692a642969184865390a2a4829872637291726172607280526052a832873287b0a6b076b065b097a0813064a963b882b692a642968073a8538653825390a26372607280526052423187b0a6b076b065b064a963b843b853b782b692a686538253a3726372607280526052a4324271a6b076b065b0b370a120321063b874838653a6726572a3726372a07260728732b0714231a270b17031707120721063b853b782b672b571a586536572
private theorem box30328_30_gram259_checked : box30328_30_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram258_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram259_run (by decide +kernel)

private def box30328_30_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram258_right.bind (run row30328Orientation.signs 4 0x70b5b0a5b075a075))).map Grid.toRows)
private def box30328_30_gram260_run0 : Option (Grid 12) := box30328_30_gram260_run0Rows.map Grid.ofRows
private theorem box30328_30_gram260_run0_eq : (box30328_30_gram258_right.bind (run row30328Orientation.signs 4 0x70b5b0a5b075a075)) = box30328_30_gram260_run0 := by decide +kernel

private theorem box30328_30_gram260_run : box30328_30_gram258_right.bind (run row30328Orientation.signs 4 0x70b5b0a5b075a075) = box30328_30_gram260_run0 :=
  box30328_30_gram260_run0_eq

def box30328_30_gram260 : Tree 12 := .close 4 0x70b5b0a5b075a075
private theorem box30328_30_gram260_checked : box30328_30_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram258_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram260_run (by decide +kernel)

def box30328_30_gram258 : Tree 12 := .split 20 0x76b065b063b886538253607263b882b6865363725310321043b853b7b370317031b776b0b3a0a370 5 7 (-199598293162056) box30328_30_gram259 box30328_30_gram260
private theorem box30328_30_gram258_checked : box30328_30_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram256_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram258_run box30328_30_gram258_left_eq box30328_30_gram258_right_eq box30328_30_gram259_checked box30328_30_gram260_checked

def box30328_30_gram256 : Tree 12 := .split 37 0x53b731b792a66052a6b065b0b3a0a372607276b032a0a372605265b032a0a37232a0a37232a0b250b410a8b5a672a372a0726072b071ba70a2703270b170712072104210b052a0512150 0 7 (63558453405296) box30328_30_gram257 box30328_30_gram258
private theorem box30328_30_gram256_checked : box30328_30_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram255_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram256_run box30328_30_gram256_left_eq box30328_30_gram256_right_eq box30328_30_gram257_checked box30328_30_gram258_checked

private def box30328_30_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram255_right.bind (run row30328Orientation.signs 24 0x92a66372605286b1a6b065b071b0b2a072a032a0a370b07171b0a8b5a6726172a0726072b071ba70b0524251a0512150))).map Grid.toRows)
private def box30328_30_gram261_run0 : Option (Grid 12) := box30328_30_gram261_run0Rows.map Grid.ofRows
private theorem box30328_30_gram261_run0_eq : (box30328_30_gram255_right.bind (run row30328Orientation.signs 24 0x92a66372605286b1a6b065b071b0b2a072a032a0a370b07171b0a8b5a6726172a0726072b071ba70b0524251a0512150)) = box30328_30_gram261_run0 := by decide +kernel

private theorem box30328_30_gram261_run : box30328_30_gram255_right.bind (run row30328Orientation.signs 24 0x92a66372605286b1a6b065b071b0b2a072a032a0a370b07171b0a8b5a6726172a0726072b071ba70b0524251a0512150) = box30328_30_gram261_run0 :=
  box30328_30_gram261_run0_eq

private def box30328_30_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram261_run0 0 0 0 7 (63558453405296) false).map Grid.toRows)
private def box30328_30_gram261_left : Option (Grid 12) := box30328_30_gram261_leftRows.map Grid.ofRows
private theorem box30328_30_gram261_left_eq : splitChild? row30328Orientation.signs box30328_30_gram261_run0 0 0 0 7 (63558453405296) false = box30328_30_gram261_left := by decide +kernel

private def box30328_30_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram261_run0 0 0 0 7 (63558453405296) true).map Grid.toRows)
private def box30328_30_gram261_right : Option (Grid 12) := box30328_30_gram261_rightRows.map Grid.ofRows
private theorem box30328_30_gram261_right_eq : splitChild? row30328Orientation.signs box30328_30_gram261_run0 0 0 0 7 (63558453405296) true = box30328_30_gram261_right := by decide +kernel

private def box30328_30_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram261_left.bind (run row30328Orientation.signs 32 0x316443929372617293416431423176b097a093a0637031704310321064a942a961a940a963b843b890a69276917690768653637291726172a07260726052a451a6b076b065b0a1b071b097a053a072a032a0b370a3703170ba5053b731b790a2a672a0726072b07171b0b3a072a0ba70b370a370a270b170))).map Grid.toRows)
private def box30328_30_gram262_run0 : Option (Grid 12) := box30328_30_gram262_run0Rows.map Grid.ofRows
private theorem box30328_30_gram262_run0_eq : (box30328_30_gram261_left.bind (run row30328Orientation.signs 32 0x316443929372617293416431423176b097a093a0637031704310321064a942a961a940a963b843b890a69276917690768653637291726172a07260726052a451a6b076b065b0a1b071b097a053a072a032a0b370a3703170ba5053b731b790a2a672a0726072b07171b0b3a072a0ba70b370a370a270b170)) = box30328_30_gram262_run0 := by decide +kernel

private def box30328_30_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram262_run0.bind (run row30328Orientation.signs 28 0x316443929372617293416431423176b097a093a0637031704310321064a942a961a940a963b843b890a69276917690768653637291726172))).map Grid.toRows)
private def box30328_30_gram262_run32 : Option (Grid 12) := box30328_30_gram262_run32Rows.map Grid.ofRows
private theorem box30328_30_gram262_run32_eq : (box30328_30_gram262_run0.bind (run row30328Orientation.signs 28 0x316443929372617293416431423176b097a093a0637031704310321064a942a961a940a963b843b890a69276917690768653637291726172)) = box30328_30_gram262_run32 := by decide +kernel

private theorem box30328_30_gram262_run : box30328_30_gram261_left.bind (run row30328Orientation.signs 60 0x316443929372617293416431423176b097a093a0637031704310321064a942a961a940a963b843b890a69276917690768653637291726172a07260726052a451a6b076b065b0a1b071b097a053a072a032a0b370a3703170ba5053b731b790a2a672a0726072b07171b0b3a072a0ba70b370a370a270b170) = box30328_30_gram262_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x316443929372617293416431423176b097a093a0637031704310321064a942a961a940a963b843b890a69276917690768653637291726172a07260726052a451a6b076b065b0a1b071b097a053a072a032a0b370a3703170ba5053b731b790a2a672a0726072b07171b0b3a072a0ba70b370a370a270b170 box30328_30_gram262_run0_eq (box30328_30_gram262_run32_eq)

def box30328_30_gram262 : Tree 12 := .close 60 0x316443929372617293416431423176b097a093a0637031704310321064a942a961a940a963b843b890a69276917690768653637291726172a07260726052a451a6b076b065b0a1b071b097a053a072a032a0b370a3703170ba5053b731b790a2a672a0726072b07171b0b3a072a0ba70b370a370a270b170
private theorem box30328_30_gram262_checked : box30328_30_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram261_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram262_run (by decide +kernel)

private def box30328_30_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram261_right.bind (run row30328Orientation.signs 14 0x63b882b6865363b8865353103210317053b731b7b370b3a0a3706370))).map Grid.toRows)
private def box30328_30_gram263_run0 : Option (Grid 12) := box30328_30_gram263_run0Rows.map Grid.ofRows
private theorem box30328_30_gram263_run0_eq : (box30328_30_gram261_right.bind (run row30328Orientation.signs 14 0x63b882b6865363b8865353103210317053b731b7b370b3a0a3706370)) = box30328_30_gram263_run0 := by decide +kernel

private theorem box30328_30_gram263_run : box30328_30_gram261_right.bind (run row30328Orientation.signs 14 0x63b882b6865363b8865353103210317053b731b7b370b3a0a3706370) = box30328_30_gram263_run0 :=
  box30328_30_gram263_run0_eq

private def box30328_30_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram263_run0 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram263_left : Option (Grid 12) := box30328_30_gram263_leftRows.map Grid.ofRows
private theorem box30328_30_gram263_left_eq : splitChild? row30328Orientation.signs box30328_30_gram263_run0 0 0 5 7 (-199598293162056) false = box30328_30_gram263_left := by decide +kernel

private def box30328_30_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram263_run0 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram263_right : Option (Grid 12) := box30328_30_gram263_rightRows.map Grid.ofRows
private theorem box30328_30_gram263_right_eq : splitChild? row30328Orientation.signs box30328_30_gram263_run0 0 0 5 7 (-199598293162056) true = box30328_30_gram263_right := by decide +kernel

private def box30328_30_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram263_left.bind (run row30328Orientation.signs 32 0xb071a6b076b0813063b843b853b782b692a67483a85386538253a672a3726372a0726072805260528732a6b076b065b071b072a0b37063b843b853b782b68653825365726372a07260726052b07176b065b071b072a0b370b4105310321063b8a0726072b07171b072a0a270b170317053b772b571a5ba758653))).map Grid.toRows)
private def box30328_30_gram264_run0 : Option (Grid 12) := box30328_30_gram264_run0Rows.map Grid.ofRows
private theorem box30328_30_gram264_run0_eq : (box30328_30_gram263_left.bind (run row30328Orientation.signs 32 0xb071a6b076b0813063b843b853b782b692a67483a85386538253a672a3726372a0726072805260528732a6b076b065b071b072a0b37063b843b853b782b68653825365726372a07260726052b07176b065b071b072a0b370b4105310321063b8a0726072b07171b072a0a270b170317053b772b571a5ba758653)) = box30328_30_gram264_run0 := by decide +kernel

private def box30328_30_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram264_run0.bind (run row30328Orientation.signs 29 0xb071a6b076b0813063b843b853b782b692a67483a85386538253a672a3726372a0726072805260528732a6b076b065b071b072a0b37063b843b8))).map Grid.toRows)
private def box30328_30_gram264_run32 : Option (Grid 12) := box30328_30_gram264_run32Rows.map Grid.ofRows
private theorem box30328_30_gram264_run32_eq : (box30328_30_gram264_run0.bind (run row30328Orientation.signs 29 0xb071a6b076b0813063b843b853b782b692a67483a85386538253a672a3726372a0726072805260528732a6b076b065b071b072a0b37063b843b8)) = box30328_30_gram264_run32 := by decide +kernel

private theorem box30328_30_gram264_run : box30328_30_gram263_left.bind (run row30328Orientation.signs 61 0xb071a6b076b0813063b843b853b782b692a67483a85386538253a672a3726372a0726072805260528732a6b076b065b071b072a0b37063b843b853b782b68653825365726372a07260726052b07176b065b071b072a0b370b4105310321063b8a0726072b07171b072a0a270b170317053b772b571a5ba758653) = box30328_30_gram264_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0xb071a6b076b0813063b843b853b782b692a67483a85386538253a672a3726372a0726072805260528732a6b076b065b071b072a0b37063b843b853b782b68653825365726372a07260726052b07176b065b071b072a0b370b4105310321063b8a0726072b07171b072a0a270b170317053b772b571a5ba758653 box30328_30_gram264_run0_eq (box30328_30_gram264_run32_eq)

private def box30328_30_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram264_run32 0 0 0 5 (136536296550634) false).map Grid.toRows)
private def box30328_30_gram264_left : Option (Grid 12) := box30328_30_gram264_leftRows.map Grid.ofRows
private theorem box30328_30_gram264_left_eq : splitChild? row30328Orientation.signs box30328_30_gram264_run32 0 0 0 5 (136536296550634) false = box30328_30_gram264_left := by decide +kernel

private def box30328_30_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram264_run32 0 0 0 5 (136536296550634) true).map Grid.toRows)
private def box30328_30_gram264_right : Option (Grid 12) := box30328_30_gram264_rightRows.map Grid.ofRows
private theorem box30328_30_gram264_right_eq : splitChild? row30328Orientation.signs box30328_30_gram264_run32 0 0 0 5 (136536296550634) true = box30328_30_gram264_right := by decide +kernel

private def box30328_30_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram264_left.bind (run row30328Orientation.signs 32 0xa432436142616431a250315064a963b843b853b7a496619491848653a4829872a672a372637291726172a072a83287324261643187b0a6b076b065b071b097a072a0ba70b370a850a250b150321064a963b882b692a68653825390a2a482a6726572a37263726172a0726072b0526052a832a4324271b071a051423165b071b072a0a250b150315021505310))).map Grid.toRows)
private def box30328_30_gram265_run0 : Option (Grid 12) := box30328_30_gram265_run0Rows.map Grid.ofRows
private theorem box30328_30_gram265_run0_eq : (box30328_30_gram264_left.bind (run row30328Orientation.signs 32 0xa432436142616431a250315064a963b843b853b7a496619491848653a4829872a672a372637291726172a072a83287324261643187b0a6b076b065b071b097a072a0ba70b370a850a250b150321064a963b882b692a68653825390a2a482a6726572a37263726172a0726072b0526052a832a4324271b071a051423165b071b072a0a250b150315021505310)) = box30328_30_gram265_run0 := by decide +kernel

private def box30328_30_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram265_run0.bind (run row30328Orientation.signs 32 0xa432436142616431a250315064a963b843b853b7a496619491848653a4829872a672a372637291726172a072a83287324261643187b0a6b076b065b071b097a072a0ba70b370a850a250b150))).map Grid.toRows)
private def box30328_30_gram265_run32 : Option (Grid 12) := box30328_30_gram265_run32Rows.map Grid.ofRows
private theorem box30328_30_gram265_run32_eq : (box30328_30_gram265_run0.bind (run row30328Orientation.signs 32 0xa432436142616431a250315064a963b843b853b7a496619491848653a4829872a672a372637291726172a072a83287324261643187b0a6b076b065b071b097a072a0ba70b370a850a250b150)) = box30328_30_gram265_run32 := by decide +kernel

private def box30328_30_gram265_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram265_run32.bind (run row30328Orientation.signs 6 0xa432436142616431a2503150))).map Grid.toRows)
private def box30328_30_gram265_run64 : Option (Grid 12) := box30328_30_gram265_run64Rows.map Grid.ofRows
private theorem box30328_30_gram265_run64_eq : (box30328_30_gram265_run32.bind (run row30328Orientation.signs 6 0xa432436142616431a2503150)) = box30328_30_gram265_run64 := by decide +kernel

private theorem box30328_30_gram265_run : box30328_30_gram264_left.bind (run row30328Orientation.signs 70 0xa432436142616431a250315064a963b843b853b7a496619491848653a4829872a672a372637291726172a072a83287324261643187b0a6b076b065b071b097a072a0ba70b370a850a250b150321064a963b882b692a68653825390a2a482a6726572a37263726172a0726072b0526052a832a4324271b071a051423165b071b072a0a250b150315021505310) = box30328_30_gram265_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0xa432436142616431a250315064a963b843b853b7a496619491848653a4829872a672a372637291726172a072a83287324261643187b0a6b076b065b071b097a072a0ba70b370a850a250b150321064a963b882b692a68653825390a2a482a6726572a37263726172a0726072b0526052a832a4324271b071a051423165b071b072a0a250b150315021505310 box30328_30_gram265_run0_eq (run_from_eq row30328Orientation.signs 32 6 0xa432436142616431a250315064a963b843b853b7a496619491848653a4829872a672a372637291726172a072a83287324261643187b0a6b076b065b071b097a072a0ba70b370a850a250b150 box30328_30_gram265_run32_eq (box30328_30_gram265_run64_eq))

def box30328_30_gram265 : Tree 12 := .close 70 0xa432436142616431a250315064a963b843b853b7a496619491848653a4829872a672a372637291726172a072a83287324261643187b0a6b076b065b071b097a072a0ba70b370a850a250b150321064a963b882b692a68653825390a2a482a6726572a37263726172a0726072b0526052a832a4324271b071a051423165b071b072a0a250b150315021505310
private theorem box30328_30_gram265_checked : box30328_30_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram264_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram265_run (by decide +kernel)

private def box30328_30_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram264_right.bind (run row30328Orientation.signs 26 0x61949184986486539172617265326341643197a072a0321064a990a2a4826172a8324271a051423171b0a250b150315021505310))).map Grid.toRows)
private def box30328_30_gram266_run0 : Option (Grid 12) := box30328_30_gram266_run0Rows.map Grid.ofRows
private theorem box30328_30_gram266_run0_eq : (box30328_30_gram264_right.bind (run row30328Orientation.signs 26 0x61949184986486539172617265326341643197a072a0321064a990a2a4826172a8324271a051423171b0a250b150315021505310)) = box30328_30_gram266_run0 := by decide +kernel

private theorem box30328_30_gram266_run : box30328_30_gram264_right.bind (run row30328Orientation.signs 26 0x61949184986486539172617265326341643197a072a0321064a990a2a4826172a8324271a051423171b0a250b150315021505310) = box30328_30_gram266_run0 :=
  box30328_30_gram266_run0_eq

def box30328_30_gram266 : Tree 12 := .close 26 0x61949184986486539172617265326341643197a072a0321064a990a2a4826172a8324271a051423171b0a250b150315021505310
private theorem box30328_30_gram266_checked : box30328_30_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram264_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram266_run (by decide +kernel)

def box30328_30_gram264 : Tree 12 := .split 61 0xb071a6b076b0813063b843b853b782b692a67483a85386538253a672a3726372a0726072805260528732a6b076b065b071b072a0b37063b843b853b782b68653825365726372a07260726052b07176b065b071b072a0b370b4105310321063b8a0726072b07171b072a0a270b170317053b772b571a5ba758653 0 5 (136536296550634) box30328_30_gram265 box30328_30_gram266
private theorem box30328_30_gram264_checked : box30328_30_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram263_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram264_run box30328_30_gram264_left_eq box30328_30_gram264_right_eq box30328_30_gram265_checked box30328_30_gram266_checked

private def box30328_30_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram263_right.bind (run row30328Orientation.signs 32 0x7196619491849872917261728732643187b076b071b097a072a08130321043b882b680b692a68653825390a2a67265726372a0726072b071a6b072a0a270b1703170712053b7a0b7b0a772b571a5ba75))).map Grid.toRows)
private def box30328_30_gram267_run0 : Option (Grid 12) := box30328_30_gram267_run0Rows.map Grid.ofRows
private theorem box30328_30_gram267_run0_eq : (box30328_30_gram263_right.bind (run row30328Orientation.signs 32 0x7196619491849872917261728732643187b076b071b097a072a08130321043b882b680b692a68653825390a2a67265726372a0726072b071a6b072a0a270b1703170712053b7a0b7b0a772b571a5ba75)) = box30328_30_gram267_run0 := by decide +kernel

private def box30328_30_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram267_run0.bind (run row30328Orientation.signs 8 0x71966194918498729172617287326431))).map Grid.toRows)
private def box30328_30_gram267_run32 : Option (Grid 12) := box30328_30_gram267_run32Rows.map Grid.ofRows
private theorem box30328_30_gram267_run32_eq : (box30328_30_gram267_run0.bind (run row30328Orientation.signs 8 0x71966194918498729172617287326431)) = box30328_30_gram267_run32 := by decide +kernel

private theorem box30328_30_gram267_run : box30328_30_gram263_right.bind (run row30328Orientation.signs 40 0x7196619491849872917261728732643187b076b071b097a072a08130321043b882b680b692a68653825390a2a67265726372a0726072b071a6b072a0a270b1703170712053b7a0b7b0a772b571a5ba75) = box30328_30_gram267_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x7196619491849872917261728732643187b076b071b097a072a08130321043b882b680b692a68653825390a2a67265726372a0726072b071a6b072a0a270b1703170712053b7a0b7b0a772b571a5ba75 box30328_30_gram267_run0_eq (box30328_30_gram267_run32_eq)

def box30328_30_gram267 : Tree 12 := .close 40 0x7196619491849872917261728732643187b076b071b097a072a08130321043b882b680b692a68653825390a2a67265726372a0726072b071a6b072a0a270b1703170712053b7a0b7b0a772b571a5ba75
private theorem box30328_30_gram267_checked : box30328_30_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram263_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram267_run (by decide +kernel)

def box30328_30_gram263 : Tree 12 := .split 14 0x63b882b6865363b8865353103210317053b731b7b370b3a0a3706370 5 7 (-199598293162056) box30328_30_gram264 box30328_30_gram267
private theorem box30328_30_gram263_checked : box30328_30_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram261_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram263_run box30328_30_gram263_left_eq box30328_30_gram263_right_eq box30328_30_gram264_checked box30328_30_gram267_checked

def box30328_30_gram261 : Tree 12 := .split 24 0x92a66372605286b1a6b065b071b0b2a072a032a0a370b07171b0a8b5a6726172a0726072b071ba70b0524251a0512150 0 7 (63558453405296) box30328_30_gram262 box30328_30_gram263
private theorem box30328_30_gram261_checked : box30328_30_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram255_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram261_run box30328_30_gram261_left_eq box30328_30_gram261_right_eq box30328_30_gram262_checked box30328_30_gram263_checked

def box30328_30_gram255 : Tree 12 := .split 18 0x72b571a5a072b27171b072a0a12071a5b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75 0 5 (130922616308685) box30328_30_gram256 box30328_30_gram261
private theorem box30328_30_gram255_checked : box30328_30_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram255_run box30328_30_gram255_left_eq box30328_30_gram255_right_eq box30328_30_gram256_checked box30328_30_gram261_checked

private def box30328_30_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram254_right.bind (run row30328Orientation.signs 28 0x70a5a075a07275b072a0a27050b772b570b5a072b052b271b071a051b1707210b0a772b571a5a172b052b2717120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_30_gram268_run0 : Option (Grid 12) := box30328_30_gram268_run0Rows.map Grid.ofRows
private theorem box30328_30_gram268_run0_eq : (box30328_30_gram254_right.bind (run row30328Orientation.signs 28 0x70a5a075a07275b072a0a27050b772b570b5a072b052b271b071a051b1707210b0a772b571a5a172b052b2717120721072b5b2a571a5ba75)) = box30328_30_gram268_run0 := by decide +kernel

private theorem box30328_30_gram268_run : box30328_30_gram254_right.bind (run row30328Orientation.signs 28 0x70a5a075a07275b072a0a27050b772b570b5a072b052b271b071a051b1707210b0a772b571a5a172b052b2717120721072b5b2a571a5ba75) = box30328_30_gram268_run0 :=
  box30328_30_gram268_run0_eq

def box30328_30_gram268 : Tree 12 := .close 28 0x70a5a075a07275b072a0a27050b772b570b5a072b052b271b071a051b1707210b0a772b571a5a172b052b2717120721072b5b2a571a5ba75
private theorem box30328_30_gram268_checked : box30328_30_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram254_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram268_run (by decide +kernel)

def box30328_30_gram254 : Tree 12 := .split 0 0x0 5 7 (-189682446628139) box30328_30_gram255 box30328_30_gram268
private theorem box30328_30_gram254_checked : box30328_30_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram252_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram254_run box30328_30_gram254_left_eq box30328_30_gram254_right_eq box30328_30_gram255_checked box30328_30_gram268_checked

def box30328_30_gram252 : Tree 12 := .split 5 0xa0b5b0a5b052a0512150 0 7 (52331092921398) box30328_30_gram253 box30328_30_gram254
theorem box30328_30_gram252_checked : box30328_30_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram251_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram252_run box30328_30_gram252_left_eq box30328_30_gram252_right_eq box30328_30_gram253_checked box30328_30_gram254_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
