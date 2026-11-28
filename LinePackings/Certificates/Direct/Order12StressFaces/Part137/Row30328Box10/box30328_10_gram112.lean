module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram96_right.bind (run row30328Orientation.signs 4 0x6152b052a0512150))).map Grid.toRows)
private def box30328_10_gram112_run0 : Option (Grid 12) := box30328_10_gram112_run0Rows.map Grid.ofRows
private theorem box30328_10_gram112_run0_eq : (box30328_10_gram96_right.bind (run row30328Orientation.signs 4 0x6152b052a0512150)) = box30328_10_gram112_run0 := by decide +kernel

private theorem box30328_10_gram112_run : box30328_10_gram96_right.bind (run row30328Orientation.signs 4 0x6152b052a0512150) = box30328_10_gram112_run0 :=
  box30328_10_gram112_run0_eq

private def box30328_10_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram112_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram112_left : Option (Grid 12) := box30328_10_gram112_leftRows.map Grid.ofRows
private theorem box30328_10_gram112_left_eq : splitChild? row30328Orientation.signs box30328_10_gram112_run0 0 0 0 7 (89047139133544) false = box30328_10_gram112_left := by decide +kernel

private def box30328_10_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram112_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram112_right : Option (Grid 12) := box30328_10_gram112_rightRows.map Grid.ofRows
private theorem box30328_10_gram112_right_eq : splitChild? row30328Orientation.signs box30328_10_gram112_run0 0 0 0 7 (89047139133544) true = box30328_10_gram112_right := by decide +kernel

private theorem box30328_10_gram113_run : box30328_10_gram112_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram112_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram112_left

private def box30328_10_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram112_left 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram113_left : Option (Grid 12) := box30328_10_gram113_leftRows.map Grid.ofRows
private theorem box30328_10_gram113_left_eq : splitChild? row30328Orientation.signs box30328_10_gram112_left 0 0 5 7 (-183565563210422) false = box30328_10_gram113_left := by decide +kernel

private def box30328_10_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram112_left 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram113_right : Option (Grid 12) := box30328_10_gram113_rightRows.map Grid.ofRows
private theorem box30328_10_gram113_right_eq : splitChild? row30328Orientation.signs box30328_10_gram112_left 0 0 5 7 (-183565563210422) true = box30328_10_gram113_right := by decide +kernel

private def box30328_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram113_left.bind (run row30328Orientation.signs 32 0x53b792a6a8b5a672a37232a0b3703170a1b071b0b3a031b7a372a0726072b07171b0b3a072a032a0a670a37072b571a5a0726072b052b271b071a051a1b071b072a0a0b571a5b052a05172b5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_10_gram114_run0 : Option (Grid 12) := box30328_10_gram114_run0Rows.map Grid.ofRows
private theorem box30328_10_gram114_run0_eq : (box30328_10_gram113_left.bind (run row30328Orientation.signs 32 0x53b792a6a8b5a672a37232a0b3703170a1b071b0b3a031b7a372a0726072b07171b0b3a072a032a0a670a37072b571a5a0726072b052b271b071a051a1b071b072a0a0b571a5b052a05172b5a1b5b2a5b0a5ba75)) = box30328_10_gram114_run0 := by decide +kernel

private def box30328_10_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram114_run0.bind (run row30328Orientation.signs 10 0x53b792a6a8b5a672a37232a0b3703170a1b071b0))).map Grid.toRows)
private def box30328_10_gram114_run32 : Option (Grid 12) := box30328_10_gram114_run32Rows.map Grid.ofRows
private theorem box30328_10_gram114_run32_eq : (box30328_10_gram114_run0.bind (run row30328Orientation.signs 10 0x53b792a6a8b5a672a37232a0b3703170a1b071b0)) = box30328_10_gram114_run32 := by decide +kernel

private theorem box30328_10_gram114_run : box30328_10_gram113_left.bind (run row30328Orientation.signs 42 0x53b792a6a8b5a672a37232a0b3703170a1b071b0b3a031b7a372a0726072b07171b0b3a072a032a0a670a37072b571a5a0726072b052b271b071a051a1b071b072a0a0b571a5b052a05172b5a1b5b2a5b0a5ba75) = box30328_10_gram114_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x53b792a6a8b5a672a37232a0b3703170a1b071b0b3a031b7a372a0726072b07171b0b3a072a032a0a670a37072b571a5a0726072b052b271b071a051a1b071b072a0a0b571a5b052a05172b5a1b5b2a5b0a5ba75 box30328_10_gram114_run0_eq (box30328_10_gram114_run32_eq)

private def box30328_10_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram114_run32 0 0 0 5 (147433459880093) false).map Grid.toRows)
private def box30328_10_gram114_left : Option (Grid 12) := box30328_10_gram114_leftRows.map Grid.ofRows
private theorem box30328_10_gram114_left_eq : splitChild? row30328Orientation.signs box30328_10_gram114_run32 0 0 0 5 (147433459880093) false = box30328_10_gram114_left := by decide +kernel

private def box30328_10_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram114_run32 0 0 0 5 (147433459880093) true).map Grid.toRows)
private def box30328_10_gram114_right : Option (Grid 12) := box30328_10_gram114_rightRows.map Grid.ofRows
private theorem box30328_10_gram114_right_eq : splitChild? row30328Orientation.signs box30328_10_gram114_run32 0 0 0 5 (147433459880093) true = box30328_10_gram114_right := by decide +kernel

private def box30328_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram114_left.bind (run row30328Orientation.signs 32 0x71969176918497a29872917281726172873297a072a032a061a982b692a68653a25390a2a672a37263729172a6b065b0a1b071b097a0b2a072a032a086ba53b792a6a0b5b0a5a85390a2a372a0726072a6b072a032a0ba70b370ba50b052a05165a021505310))).map Grid.toRows)
private def box30328_10_gram115_run0 : Option (Grid 12) := box30328_10_gram115_run0Rows.map Grid.ofRows
private theorem box30328_10_gram115_run0_eq : (box30328_10_gram114_left.bind (run row30328Orientation.signs 32 0x71969176918497a29872917281726172873297a072a032a061a982b692a68653a25390a2a672a37263729172a6b065b0a1b071b097a0b2a072a032a086ba53b792a6a0b5b0a5a85390a2a372a0726072a6b072a032a0ba70b370ba50b052a05165a021505310)) = box30328_10_gram115_run0 := by decide +kernel

private def box30328_10_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram115_run0.bind (run row30328Orientation.signs 19 0x71969176918497a29872917281726172873297a072a032a061a982b692a68653a25390a2a672))).map Grid.toRows)
private def box30328_10_gram115_run32 : Option (Grid 12) := box30328_10_gram115_run32Rows.map Grid.ofRows
private theorem box30328_10_gram115_run32_eq : (box30328_10_gram115_run0.bind (run row30328Orientation.signs 19 0x71969176918497a29872917281726172873297a072a032a061a982b692a68653a25390a2a672)) = box30328_10_gram115_run32 := by decide +kernel

private theorem box30328_10_gram115_run : box30328_10_gram114_left.bind (run row30328Orientation.signs 51 0x71969176918497a29872917281726172873297a072a032a061a982b692a68653a25390a2a672a37263729172a6b065b0a1b071b097a0b2a072a032a086ba53b792a6a0b5b0a5a85390a2a372a0726072a6b072a032a0ba70b370ba50b052a05165a021505310) = box30328_10_gram115_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x71969176918497a29872917281726172873297a072a032a061a982b692a68653a25390a2a672a37263729172a6b065b0a1b071b097a0b2a072a032a086ba53b792a6a0b5b0a5a85390a2a372a0726072a6b072a032a0ba70b370ba50b052a05165a021505310 box30328_10_gram115_run0_eq (box30328_10_gram115_run32_eq)

def box30328_10_gram115 : Tree 12 := .close 51 0x71969176918497a29872917281726172873297a072a032a061a982b692a68653a25390a2a672a37263729172a6b065b0a1b071b097a0b2a072a032a086ba53b792a6a0b5b0a5a85390a2a372a0726072a6b072a032a0ba70b370ba50b052a05165a021505310
private theorem box30328_10_gram115_checked : box30328_10_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram114_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram115_run (by decide +kernel)

private def box30328_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram114_right.bind (run row30328Orientation.signs 32 0x91849872917281728762873271b072a032a082b6a0b58653a253825397a2a3726372b052a05165b0a1b0b2a072a032a0ba7063b853b792a6a0b5b0a5a253a672a3726072b052a051a6b0a1b086a0b2a082a072a032a0ba70b370a0b5b0a582738073a8538753a25365b2a372b052b271a05132a021505310))).map Grid.toRows)
private def box30328_10_gram116_run0 : Option (Grid 12) := box30328_10_gram116_run0Rows.map Grid.ofRows
private theorem box30328_10_gram116_run0_eq : (box30328_10_gram114_right.bind (run row30328Orientation.signs 32 0x91849872917281728762873271b072a032a082b6a0b58653a253825397a2a3726372b052a05165b0a1b0b2a072a032a0ba7063b853b792a6a0b5b0a5a253a672a3726072b052a051a6b0a1b086a0b2a082a072a032a0ba70b370a0b5b0a582738073a8538753a25365b2a372b052b271a05132a021505310)) = box30328_10_gram116_run0 := by decide +kernel

private def box30328_10_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram116_run0.bind (run row30328Orientation.signs 28 0x91849872917281728762873271b072a032a082b6a0b58653a253825397a2a3726372b052a05165b0a1b0b2a072a032a0ba7063b853b792a6))).map Grid.toRows)
private def box30328_10_gram116_run32 : Option (Grid 12) := box30328_10_gram116_run32Rows.map Grid.ofRows
private theorem box30328_10_gram116_run32_eq : (box30328_10_gram116_run0.bind (run row30328Orientation.signs 28 0x91849872917281728762873271b072a032a082b6a0b58653a253825397a2a3726372b052a05165b0a1b0b2a072a032a0ba7063b853b792a6)) = box30328_10_gram116_run32 := by decide +kernel

private theorem box30328_10_gram116_run : box30328_10_gram114_right.bind (run row30328Orientation.signs 60 0x91849872917281728762873271b072a032a082b6a0b58653a253825397a2a3726372b052a05165b0a1b0b2a072a032a0ba7063b853b792a6a0b5b0a5a253a672a3726072b052a051a6b0a1b086a0b2a082a072a032a0ba70b370a0b5b0a582738073a8538753a25365b2a372b052b271a05132a021505310) = box30328_10_gram116_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x91849872917281728762873271b072a032a082b6a0b58653a253825397a2a3726372b052a05165b0a1b0b2a072a032a0ba7063b853b792a6a0b5b0a5a253a672a3726072b052a051a6b0a1b086a0b2a082a072a032a0ba70b370a0b5b0a582738073a8538753a25365b2a372b052b271a05132a021505310 box30328_10_gram116_run0_eq (box30328_10_gram116_run32_eq)

def box30328_10_gram116 : Tree 12 := .close 60 0x91849872917281728762873271b072a032a082b6a0b58653a253825397a2a3726372b052a05165b0a1b0b2a072a032a0ba7063b853b792a6a0b5b0a5a253a672a3726072b052a051a6b0a1b086a0b2a082a072a032a0ba70b370a0b5b0a582738073a8538753a25365b2a372b052b271a05132a021505310
private theorem box30328_10_gram116_checked : box30328_10_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram114_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram116_run (by decide +kernel)

def box30328_10_gram114 : Tree 12 := .split 42 0x53b792a6a8b5a672a37232a0b3703170a1b071b0b3a031b7a372a0726072b07171b0b3a072a032a0a670a37072b571a5a0726072b052b271b071a051a1b071b072a0a0b571a5b052a05172b5a1b5b2a5b0a5ba75 0 5 (147433459880093) box30328_10_gram115 box30328_10_gram116
private theorem box30328_10_gram114_checked : box30328_10_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram114_run box30328_10_gram114_left_eq box30328_10_gram114_right_eq box30328_10_gram115_checked box30328_10_gram116_checked

private def box30328_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram113_right.bind (run row30328Orientation.signs 32 0x63413160431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a051a6b076b0a1b072a032a0ba70a270b1703170b31031b792a6876597a2b3a2a6726572a372a0726072b052b271b071a051a6b0a1b071b065a072a032a0ba70a670a370a270b170217092a672b571a5a0726072b052b271b071a051a1b071b072a072b571a5b0a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_10_gram117_run0 : Option (Grid 12) := box30328_10_gram117_run0Rows.map Grid.ofRows
private theorem box30328_10_gram117_run0_eq : (box30328_10_gram113_right.bind (run row30328Orientation.signs 32 0x63413160431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a051a6b076b0a1b072a032a0ba70a270b1703170b31031b792a6876597a2b3a2a6726572a372a0726072b052b271b071a051a6b0a1b071b065a072a032a0ba70a670a370a270b170217092a672b571a5a0726072b052b271b071a051a1b071b072a072b571a5b0a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_10_gram117_run0 := by decide +kernel

private def box30328_10_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram117_run0.bind (run row30328Orientation.signs 32 0x63413160431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a051a6b076b0a1b072a032a0ba70a270b1703170b31031b792a6876597a2b3a2a6726572a372a0726072b052b271b071a051a6b0a1b071b065a072a032a0ba70a670))).map Grid.toRows)
private def box30328_10_gram117_run32 : Option (Grid 12) := box30328_10_gram117_run32Rows.map Grid.ofRows
private theorem box30328_10_gram117_run32_eq : (box30328_10_gram117_run0.bind (run row30328Orientation.signs 32 0x63413160431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a051a6b076b0a1b072a032a0ba70a270b1703170b31031b792a6876597a2b3a2a6726572a372a0726072b052b271b071a051a6b0a1b071b065a072a032a0ba70a670)) = box30328_10_gram117_run32 := by decide +kernel

private def box30328_10_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram117_run32.bind (run row30328Orientation.signs 22 0x63413160431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a051))).map Grid.toRows)
private def box30328_10_gram117_run64 : Option (Grid 12) := box30328_10_gram117_run64Rows.map Grid.ofRows
private theorem box30328_10_gram117_run64_eq : (box30328_10_gram117_run32.bind (run row30328Orientation.signs 22 0x63413160431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a051)) = box30328_10_gram117_run64 := by decide +kernel

private theorem box30328_10_gram117_run : box30328_10_gram113_right.bind (run row30328Orientation.signs 86 0x63413160431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a051a6b076b0a1b072a032a0ba70a270b1703170b31031b792a6876597a2b3a2a6726572a372a0726072b052b271b071a051a6b0a1b071b065a072a032a0ba70a670a370a270b170217092a672b571a5a0726072b052b271b071a051a1b071b072a072b571a5b0a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_10_gram117_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x63413160431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a051a6b076b0a1b072a032a0ba70a270b1703170b31031b792a6876597a2b3a2a6726572a372a0726072b052b271b071a051a6b0a1b071b065a072a032a0ba70a670a370a270b170217092a672b571a5a0726072b052b271b071a051a1b071b072a072b571a5b0a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_10_gram117_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x63413160431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a051a6b076b0a1b072a032a0ba70a270b1703170b31031b792a6876597a2b3a2a6726572a372a0726072b052b271b071a051a6b0a1b071b065a072a032a0ba70a670 box30328_10_gram117_run32_eq (box30328_10_gram117_run64_eq))

def box30328_10_gram117 : Tree 12 := .close 86 0x63413160431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a051a6b076b0a1b072a032a0ba70a270b1703170b31031b792a6876597a2b3a2a6726572a372a0726072b052b271b071a051a6b0a1b071b065a072a032a0ba70a670a370a270b170217092a672b571a5a0726072b052b271b071a051a1b071b072a072b571a5b0a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_10_gram117_checked : box30328_10_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram113_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram117_run (by decide +kernel)

def box30328_10_gram113 : Tree 12 := .split 0 0x0 5 7 (-183565563210422) box30328_10_gram114 box30328_10_gram117
private theorem box30328_10_gram113_checked : box30328_10_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram112_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram113_run box30328_10_gram113_left_eq box30328_10_gram113_right_eq box30328_10_gram114_checked box30328_10_gram117_checked

private theorem box30328_10_gram118_run : box30328_10_gram112_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram112_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram112_right

private def box30328_10_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram112_right 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram118_left : Option (Grid 12) := box30328_10_gram118_leftRows.map Grid.ofRows
private theorem box30328_10_gram118_left_eq : splitChild? row30328Orientation.signs box30328_10_gram112_right 0 0 5 7 (-183565563210422) false = box30328_10_gram118_left := by decide +kernel

private def box30328_10_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram112_right 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram118_right : Option (Grid 12) := box30328_10_gram118_rightRows.map Grid.ofRows
private theorem box30328_10_gram118_right_eq : splitChild? row30328Orientation.signs box30328_10_gram112_right 0 0 5 7 (-183565563210422) true = box30328_10_gram118_right := by decide +kernel

private def box30328_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram118_left.bind (run row30328Orientation.signs 10 0xb3a0b2a0a370a051a1b0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_10_gram119_run0 : Option (Grid 12) := box30328_10_gram119_run0Rows.map Grid.ofRows
private theorem box30328_10_gram119_run0_eq : (box30328_10_gram118_left.bind (run row30328Orientation.signs 10 0xb3a0b2a0a370a051a1b0a0b5b052b2a5b0a5ba75)) = box30328_10_gram119_run0 := by decide +kernel

private theorem box30328_10_gram119_run : box30328_10_gram118_left.bind (run row30328Orientation.signs 10 0xb3a0b2a0a370a051a1b0a0b5b052b2a5b0a5ba75) = box30328_10_gram119_run0 :=
  box30328_10_gram119_run0_eq

private def box30328_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram119_run0 0 0 0 5 (147433459880093) false).map Grid.toRows)
private def box30328_10_gram119_left : Option (Grid 12) := box30328_10_gram119_leftRows.map Grid.ofRows
private theorem box30328_10_gram119_left_eq : splitChild? row30328Orientation.signs box30328_10_gram119_run0 0 0 0 5 (147433459880093) false = box30328_10_gram119_left := by decide +kernel

private def box30328_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram119_run0 0 0 0 5 (147433459880093) true).map Grid.toRows)
private def box30328_10_gram119_right : Option (Grid 12) := box30328_10_gram119_rightRows.map Grid.ofRows
private theorem box30328_10_gram119_right_eq : splitChild? row30328Orientation.signs box30328_10_gram119_run0 0 0 0 5 (147433459880093) true = box30328_10_gram119_right := by decide +kernel

private def box30328_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram119_left.bind (run row30328Orientation.signs 12 0x32a0a37232a072b571a5a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_10_gram120_run0 : Option (Grid 12) := box30328_10_gram120_run0Rows.map Grid.ofRows
private theorem box30328_10_gram120_run0_eq : (box30328_10_gram119_left.bind (run row30328Orientation.signs 12 0x32a0a37232a072b571a5a1b0b2a0a0b5b0a5b052a0512150)) = box30328_10_gram120_run0 := by decide +kernel

private theorem box30328_10_gram120_run : box30328_10_gram119_left.bind (run row30328Orientation.signs 12 0x32a0a37232a072b571a5a1b0b2a0a0b5b0a5b052a0512150) = box30328_10_gram120_run0 :=
  box30328_10_gram120_run0_eq

private def box30328_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram120_run0 0 0 0 7 (100724403282854) false).map Grid.toRows)
private def box30328_10_gram120_left : Option (Grid 12) := box30328_10_gram120_leftRows.map Grid.ofRows
private theorem box30328_10_gram120_left_eq : splitChild? row30328Orientation.signs box30328_10_gram120_run0 0 0 0 7 (100724403282854) false = box30328_10_gram120_left := by decide +kernel

private def box30328_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram120_run0 0 0 0 7 (100724403282854) true).map Grid.toRows)
private def box30328_10_gram120_right : Option (Grid 12) := box30328_10_gram120_rightRows.map Grid.ofRows
private theorem box30328_10_gram120_right_eq : splitChild? row30328Orientation.signs box30328_10_gram120_run0 0 0 0 7 (100724403282854) true = box30328_10_gram120_right := by decide +kernel

private def box30328_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram120_left.bind (run row30328Orientation.signs 32 0x80b6b0868073607386535382876280526052652063b860b882b66583807386538253637287628052653265b032a063b882b6a2538253a372637272a086708230321080738753a25365b2a37231505310321053b787b3607272a0b37031703120))).map Grid.toRows)
private def box30328_10_gram121_run0 : Option (Grid 12) := box30328_10_gram121_run0Rows.map Grid.ofRows
private theorem box30328_10_gram121_run0_eq : (box30328_10_gram120_left.bind (run row30328Orientation.signs 32 0x80b6b0868073607386535382876280526052652063b860b882b66583807386538253637287628052653265b032a063b882b6a2538253a372637272a086708230321080738753a25365b2a37231505310321053b787b3607272a0b37031703120)) = box30328_10_gram121_run0 := by decide +kernel

private def box30328_10_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram121_run0.bind (run row30328Orientation.signs 16 0x80b6b0868073607386535382876280526052652063b860b882b6658380738653))).map Grid.toRows)
private def box30328_10_gram121_run32 : Option (Grid 12) := box30328_10_gram121_run32Rows.map Grid.ofRows
private theorem box30328_10_gram121_run32_eq : (box30328_10_gram121_run0.bind (run row30328Orientation.signs 16 0x80b6b0868073607386535382876280526052652063b860b882b6658380738653)) = box30328_10_gram121_run32 := by decide +kernel

private theorem box30328_10_gram121_run : box30328_10_gram120_left.bind (run row30328Orientation.signs 48 0x80b6b0868073607386535382876280526052652063b860b882b66583807386538253637287628052653265b032a063b882b6a2538253a372637272a086708230321080738753a25365b2a37231505310321053b787b3607272a0b37031703120) = box30328_10_gram121_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x80b6b0868073607386535382876280526052652063b860b882b66583807386538253637287628052653265b032a063b882b6a2538253a372637272a086708230321080738753a25365b2a37231505310321053b787b3607272a0b37031703120 box30328_10_gram121_run0_eq (box30328_10_gram121_run32_eq)

def box30328_10_gram121 : Tree 12 := .close 48 0x80b6b0868073607386535382876280526052652063b860b882b66583807386538253637287628052653265b032a063b882b6a2538253a372637272a086708230321080738753a25365b2a37231505310321053b787b3607272a0b37031703120
private theorem box30328_10_gram121_checked : box30328_10_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram120_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram121_run (by decide +kernel)

private def box30328_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram120_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram122_run0 : Option (Grid 12) := box30328_10_gram122_run0Rows.map Grid.ofRows
private theorem box30328_10_gram122_run0_eq : (box30328_10_gram120_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram122_run0 := by decide +kernel

private theorem box30328_10_gram122_run : box30328_10_gram120_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram122_run0 :=
  box30328_10_gram122_run0_eq

def box30328_10_gram122 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram122_checked : box30328_10_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram120_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram122_run (by decide +kernel)

def box30328_10_gram120 : Tree 12 := .split 12 0x32a0a37232a072b571a5a1b0b2a0a0b5b0a5b052a0512150 0 7 (100724403282854) box30328_10_gram121 box30328_10_gram122
private theorem box30328_10_gram120_checked : box30328_10_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram119_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram120_run box30328_10_gram120_left_eq box30328_10_gram120_right_eq box30328_10_gram121_checked box30328_10_gram122_checked

private def box30328_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram119_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram123_run0 : Option (Grid 12) := box30328_10_gram123_run0Rows.map Grid.ofRows
private theorem box30328_10_gram123_run0_eq : (box30328_10_gram119_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram123_run0 := by decide +kernel

private theorem box30328_10_gram123_run : box30328_10_gram119_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram123_run0 :=
  box30328_10_gram123_run0_eq

def box30328_10_gram123 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram123_checked : box30328_10_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram119_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram123_run (by decide +kernel)

def box30328_10_gram119 : Tree 12 := .split 10 0xb3a0b2a0a370a051a1b0a0b5b052b2a5b0a5ba75 0 5 (147433459880093) box30328_10_gram120 box30328_10_gram123
private theorem box30328_10_gram119_checked : box30328_10_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram118_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram119_run box30328_10_gram119_left_eq box30328_10_gram119_right_eq box30328_10_gram120_checked box30328_10_gram123_checked

private def box30328_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram118_right.bind (run row30328Orientation.signs 32 0x317031b7b07371b0b3a0b073a372b052b3a0b2a072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram124_run0 : Option (Grid 12) := box30328_10_gram124_run0Rows.map Grid.ofRows
private theorem box30328_10_gram124_run0_eq : (box30328_10_gram118_right.bind (run row30328Orientation.signs 32 0x317031b7b07371b0b3a0b073a372b052b3a0b2a072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_10_gram124_run0 := by decide +kernel

private def box30328_10_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram124_run0.bind (run row30328Orientation.signs 6 0x317031b7b07371b0b3a0b073))).map Grid.toRows)
private def box30328_10_gram124_run32 : Option (Grid 12) := box30328_10_gram124_run32Rows.map Grid.ofRows
private theorem box30328_10_gram124_run32_eq : (box30328_10_gram124_run0.bind (run row30328Orientation.signs 6 0x317031b7b07371b0b3a0b073)) = box30328_10_gram124_run32 := by decide +kernel

private theorem box30328_10_gram124_run : box30328_10_gram118_right.bind (run row30328Orientation.signs 38 0x317031b7b07371b0b3a0b073a372b052b3a0b2a072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_10_gram124_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x317031b7b07371b0b3a0b073a372b052b3a0b2a072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_10_gram124_run0_eq (box30328_10_gram124_run32_eq)

private def box30328_10_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram124_run32 0 0 0 5 (147433459880093) false).map Grid.toRows)
private def box30328_10_gram124_left : Option (Grid 12) := box30328_10_gram124_leftRows.map Grid.ofRows
private theorem box30328_10_gram124_left_eq : splitChild? row30328Orientation.signs box30328_10_gram124_run32 0 0 0 5 (147433459880093) false = box30328_10_gram124_left := by decide +kernel

private def box30328_10_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram124_run32 0 0 0 5 (147433459880093) true).map Grid.toRows)
private def box30328_10_gram124_right : Option (Grid 12) := box30328_10_gram124_rightRows.map Grid.ofRows
private theorem box30328_10_gram124_right_eq : splitChild? row30328Orientation.signs box30328_10_gram124_run32 0 0 0 5 (147433459880093) true = box30328_10_gram124_right := by decide +kernel

private def box30328_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram124_left.bind (run row30328Orientation.signs 32 0xa253a372a07272a032a0a253a372a07272a032a0a253a372a07272a032a0a253a372a07272a080738753a253a372a07272a05310321053b73120a0b5b052a0512150))).map Grid.toRows)
private def box30328_10_gram125_run0 : Option (Grid 12) := box30328_10_gram125_run0Rows.map Grid.ofRows
private theorem box30328_10_gram125_run0_eq : (box30328_10_gram124_left.bind (run row30328Orientation.signs 32 0xa253a372a07272a032a0a253a372a07272a032a0a253a372a07272a032a0a253a372a07272a080738753a253a372a07272a05310321053b73120a0b5b052a0512150)) = box30328_10_gram125_run0 := by decide +kernel

private def box30328_10_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram125_run0.bind (run row30328Orientation.signs 1 0xa253))).map Grid.toRows)
private def box30328_10_gram125_run32 : Option (Grid 12) := box30328_10_gram125_run32Rows.map Grid.ofRows
private theorem box30328_10_gram125_run32_eq : (box30328_10_gram125_run0.bind (run row30328Orientation.signs 1 0xa253)) = box30328_10_gram125_run32 := by decide +kernel

private theorem box30328_10_gram125_run : box30328_10_gram124_left.bind (run row30328Orientation.signs 33 0xa253a372a07272a032a0a253a372a07272a032a0a253a372a07272a032a0a253a372a07272a080738753a253a372a07272a05310321053b73120a0b5b052a0512150) = box30328_10_gram125_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xa253a372a07272a032a0a253a372a07272a032a0a253a372a07272a032a0a253a372a07272a080738753a253a372a07272a05310321053b73120a0b5b052a0512150 box30328_10_gram125_run0_eq (box30328_10_gram125_run32_eq)

private def box30328_10_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram125_run32 0 0 0 7 (100724403282854) false).map Grid.toRows)
private def box30328_10_gram125_left : Option (Grid 12) := box30328_10_gram125_leftRows.map Grid.ofRows
private theorem box30328_10_gram125_left_eq : splitChild? row30328Orientation.signs box30328_10_gram125_run32 0 0 0 7 (100724403282854) false = box30328_10_gram125_left := by decide +kernel

private def box30328_10_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram125_run32 0 0 0 7 (100724403282854) true).map Grid.toRows)
private def box30328_10_gram125_right : Option (Grid 12) := box30328_10_gram125_rightRows.map Grid.ofRows
private theorem box30328_10_gram125_right_eq : splitChild? row30328Orientation.signs box30328_10_gram125_run32 0 0 0 7 (100724403282854) true = box30328_10_gram125_right := by decide +kernel

private def box30328_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram125_left.bind (run row30328Orientation.signs 28 0x8762873272a032a082b686738753a2538253a3726372a07282a072a032a082305310a8b753b787b3a853a253a372a07272a032a0b3703170))).map Grid.toRows)
private def box30328_10_gram126_run0 : Option (Grid 12) := box30328_10_gram126_run0Rows.map Grid.ofRows
private theorem box30328_10_gram126_run0_eq : (box30328_10_gram125_left.bind (run row30328Orientation.signs 28 0x8762873272a032a082b686738753a2538253a3726372a07282a072a032a082305310a8b753b787b3a853a253a372a07272a032a0b3703170)) = box30328_10_gram126_run0 := by decide +kernel

private theorem box30328_10_gram126_run : box30328_10_gram125_left.bind (run row30328Orientation.signs 28 0x8762873272a032a082b686738753a2538253a3726372a07282a072a032a082305310a8b753b787b3a853a253a372a07272a032a0b3703170) = box30328_10_gram126_run0 :=
  box30328_10_gram126_run0_eq

def box30328_10_gram126 : Tree 12 := .close 28 0x8762873272a032a082b686738753a2538253a3726372a07282a072a032a082305310a8b753b787b3a853a253a372a07272a032a0b3703170
private theorem box30328_10_gram126_checked : box30328_10_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram125_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram126_run (by decide +kernel)

private def box30328_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram125_right.bind (run row30328Orientation.signs 25 0x60b880b6867380738762867063b882b687b3867380738753825363726072b37082305310321053b787b3b0738073b3703170))).map Grid.toRows)
private def box30328_10_gram127_run0 : Option (Grid 12) := box30328_10_gram127_run0Rows.map Grid.ofRows
private theorem box30328_10_gram127_run0_eq : (box30328_10_gram125_right.bind (run row30328Orientation.signs 25 0x60b880b6867380738762867063b882b687b3867380738753825363726072b37082305310321053b787b3b0738073b3703170)) = box30328_10_gram127_run0 := by decide +kernel

private theorem box30328_10_gram127_run : box30328_10_gram125_right.bind (run row30328Orientation.signs 25 0x60b880b6867380738762867063b882b687b3867380738753825363726072b37082305310321053b787b3b0738073b3703170) = box30328_10_gram127_run0 :=
  box30328_10_gram127_run0_eq

def box30328_10_gram127 : Tree 12 := .close 25 0x60b880b6867380738762867063b882b687b3867380738753825363726072b37082305310321053b787b3b0738073b3703170
private theorem box30328_10_gram127_checked : box30328_10_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram125_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram127_run (by decide +kernel)

def box30328_10_gram125 : Tree 12 := .split 33 0xa253a372a07272a032a0a253a372a07272a032a0a253a372a07272a032a0a253a372a07272a080738753a253a372a07272a05310321053b73120a0b5b052a0512150 0 7 (100724403282854) box30328_10_gram126 box30328_10_gram127
private theorem box30328_10_gram125_checked : box30328_10_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram124_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram125_run box30328_10_gram125_left_eq box30328_10_gram125_right_eq box30328_10_gram126_checked box30328_10_gram127_checked

private def box30328_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram124_right.bind (run row30328Orientation.signs 32 0x80738762805282b6865382536532657171b061b032a0823063b853b7867380738753a253a3726372617272a032a0b37063b853b7a0b5b0a5a253a372b052a051a1b086a0b2a072a032a0b37053b7a0b5b0a5a853a672a3726072b052a051a1b0b2a072a032a0b370a8b753b7a0b5b0a580738753a372b052b271a051a1b071b032a0b37021505310))).map Grid.toRows)
private def box30328_10_gram128_run0 : Option (Grid 12) := box30328_10_gram128_run0Rows.map Grid.ofRows
private theorem box30328_10_gram128_run0_eq : (box30328_10_gram124_right.bind (run row30328Orientation.signs 32 0x80738762805282b6865382536532657171b061b032a0823063b853b7867380738753a253a3726372617272a032a0b37063b853b7a0b5b0a5a253a372b052a051a1b086a0b2a072a032a0b37053b7a0b5b0a5a853a672a3726072b052a051a1b0b2a072a032a0b370a8b753b7a0b5b0a580738753a372b052b271a051a1b071b032a0b37021505310)) = box30328_10_gram128_run0 := by decide +kernel

private def box30328_10_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram128_run0.bind (run row30328Orientation.signs 32 0x80738762805282b6865382536532657171b061b032a0823063b853b7867380738753a253a3726372617272a032a0b37063b853b7a0b5b0a5a253a372b052a051a1b086a0b2a072a0))).map Grid.toRows)
private def box30328_10_gram128_run32 : Option (Grid 12) := box30328_10_gram128_run32Rows.map Grid.ofRows
private theorem box30328_10_gram128_run32_eq : (box30328_10_gram128_run0.bind (run row30328Orientation.signs 32 0x80738762805282b6865382536532657171b061b032a0823063b853b7867380738753a253a3726372617272a032a0b37063b853b7a0b5b0a5a253a372b052a051a1b086a0b2a072a0)) = box30328_10_gram128_run32 := by decide +kernel

private def box30328_10_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram128_run32.bind (run row30328Orientation.signs 4 0x80738762805282b6))).map Grid.toRows)
private def box30328_10_gram128_run64 : Option (Grid 12) := box30328_10_gram128_run64Rows.map Grid.ofRows
private theorem box30328_10_gram128_run64_eq : (box30328_10_gram128_run32.bind (run row30328Orientation.signs 4 0x80738762805282b6)) = box30328_10_gram128_run64 := by decide +kernel

private theorem box30328_10_gram128_run : box30328_10_gram124_right.bind (run row30328Orientation.signs 68 0x80738762805282b6865382536532657171b061b032a0823063b853b7867380738753a253a3726372617272a032a0b37063b853b7a0b5b0a5a253a372b052a051a1b086a0b2a072a032a0b37053b7a0b5b0a5a853a672a3726072b052a051a1b0b2a072a032a0b370a8b753b7a0b5b0a580738753a372b052b271a051a1b071b032a0b37021505310) = box30328_10_gram128_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x80738762805282b6865382536532657171b061b032a0823063b853b7867380738753a253a3726372617272a032a0b37063b853b7a0b5b0a5a253a372b052a051a1b086a0b2a072a032a0b37053b7a0b5b0a5a853a672a3726072b052a051a1b0b2a072a032a0b370a8b753b7a0b5b0a580738753a372b052b271a051a1b071b032a0b37021505310 box30328_10_gram128_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x80738762805282b6865382536532657171b061b032a0823063b853b7867380738753a253a3726372617272a032a0b37063b853b7a0b5b0a5a253a372b052a051a1b086a0b2a072a0 box30328_10_gram128_run32_eq (box30328_10_gram128_run64_eq))

def box30328_10_gram128 : Tree 12 := .close 68 0x80738762805282b6865382536532657171b061b032a0823063b853b7867380738753a253a3726372617272a032a0b37063b853b7a0b5b0a5a253a372b052a051a1b086a0b2a072a032a0b37053b7a0b5b0a5a853a672a3726072b052a051a1b0b2a072a032a0b370a8b753b7a0b5b0a580738753a372b052b271a051a1b071b032a0b37021505310
private theorem box30328_10_gram128_checked : box30328_10_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram124_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram128_run (by decide +kernel)

def box30328_10_gram124 : Tree 12 := .split 38 0x317031b7b07371b0b3a0b073a372b052b3a0b2a072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (147433459880093) box30328_10_gram125 box30328_10_gram128
private theorem box30328_10_gram124_checked : box30328_10_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram118_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram124_run box30328_10_gram124_left_eq box30328_10_gram124_right_eq box30328_10_gram125_checked box30328_10_gram128_checked

def box30328_10_gram118 : Tree 12 := .split 0 0x0 5 7 (-183565563210422) box30328_10_gram119 box30328_10_gram124
private theorem box30328_10_gram118_checked : box30328_10_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram112_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram118_run box30328_10_gram118_left_eq box30328_10_gram118_right_eq box30328_10_gram119_checked box30328_10_gram124_checked

def box30328_10_gram112 : Tree 12 := .split 4 0x6152b052a0512150 0 7 (89047139133544) box30328_10_gram113 box30328_10_gram118
theorem box30328_10_gram112_checked : box30328_10_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram96_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram112_run box30328_10_gram112_left_eq box30328_10_gram112_right_eq box30328_10_gram113_checked box30328_10_gram118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
