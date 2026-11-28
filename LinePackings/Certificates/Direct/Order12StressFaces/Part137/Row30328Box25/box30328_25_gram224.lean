module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram223_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram224_run0 : Option (Grid 12) := box30328_25_gram224_run0Rows.map Grid.ofRows
private theorem box30328_25_gram224_run0_eq : (box30328_25_gram223_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_25_gram224_run0 := by decide +kernel

private theorem box30328_25_gram224_run : box30328_25_gram223_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_25_gram224_run0 :=
  box30328_25_gram224_run0_eq

private def box30328_25_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram224_run0 0 0 0 5 (151885685685651) false).map Grid.toRows)
private def box30328_25_gram224_left : Option (Grid 12) := box30328_25_gram224_leftRows.map Grid.ofRows
private theorem box30328_25_gram224_left_eq : splitChild? row30328Orientation.signs box30328_25_gram224_run0 0 0 0 5 (151885685685651) false = box30328_25_gram224_left := by decide +kernel

private def box30328_25_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram224_run0 0 0 0 5 (151885685685651) true).map Grid.toRows)
private def box30328_25_gram224_right : Option (Grid 12) := box30328_25_gram224_rightRows.map Grid.ofRows
private theorem box30328_25_gram224_right_eq : splitChild? row30328Orientation.signs box30328_25_gram224_run0 0 0 0 5 (151885685685651) true = box30328_25_gram224_right := by decide +kernel

private def box30328_25_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram224_left.bind (run row30328Orientation.signs 8 0x6372b3a032a0a370a0b5b052a0512150))).map Grid.toRows)
private def box30328_25_gram225_run0 : Option (Grid 12) := box30328_25_gram225_run0Rows.map Grid.ofRows
private theorem box30328_25_gram225_run0_eq : (box30328_25_gram224_left.bind (run row30328Orientation.signs 8 0x6372b3a032a0a370a0b5b052a0512150)) = box30328_25_gram225_run0 := by decide +kernel

private theorem box30328_25_gram225_run : box30328_25_gram224_left.bind (run row30328Orientation.signs 8 0x6372b3a032a0a370a0b5b052a0512150) = box30328_25_gram225_run0 :=
  box30328_25_gram225_run0_eq

private def box30328_25_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram225_run0 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram225_left : Option (Grid 12) := box30328_25_gram225_leftRows.map Grid.ofRows
private theorem box30328_25_gram225_left_eq : splitChild? row30328Orientation.signs box30328_25_gram225_run0 0 0 0 7 (83839848594065) false = box30328_25_gram225_left := by decide +kernel

private def box30328_25_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram225_run0 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram225_right : Option (Grid 12) := box30328_25_gram225_rightRows.map Grid.ofRows
private theorem box30328_25_gram225_right_eq : splitChild? row30328Orientation.signs box30328_25_gram225_run0 0 0 0 7 (83839848594065) true = box30328_25_gram225_right := by decide +kernel

private def box30328_25_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram225_left.bind (run row30328Orientation.signs 8 0xb370637031b7b0a5607271b0b3a0a370))).map Grid.toRows)
private def box30328_25_gram226_run0 : Option (Grid 12) := box30328_25_gram226_run0Rows.map Grid.ofRows
private theorem box30328_25_gram226_run0_eq : (box30328_25_gram225_left.bind (run row30328Orientation.signs 8 0xb370637031b7b0a5607271b0b3a0a370)) = box30328_25_gram226_run0 := by decide +kernel

private theorem box30328_25_gram226_run : box30328_25_gram225_left.bind (run row30328Orientation.signs 8 0xb370637031b7b0a5607271b0b3a0a370) = box30328_25_gram226_run0 :=
  box30328_25_gram226_run0_eq

private def box30328_25_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram226_run0 0 0 5 7 (-198336643183669) false).map Grid.toRows)
private def box30328_25_gram226_left : Option (Grid 12) := box30328_25_gram226_leftRows.map Grid.ofRows
private theorem box30328_25_gram226_left_eq : splitChild? row30328Orientation.signs box30328_25_gram226_run0 0 0 5 7 (-198336643183669) false = box30328_25_gram226_left := by decide +kernel

private def box30328_25_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram226_run0 0 0 5 7 (-198336643183669) true).map Grid.toRows)
private def box30328_25_gram226_right : Option (Grid 12) := box30328_25_gram226_rightRows.map Grid.ofRows
private theorem box30328_25_gram226_right_eq : splitChild? row30328Orientation.signs box30328_25_gram226_run0 0 0 5 7 (-198336643183669) true = box30328_25_gram226_right := by decide +kernel

private def box30328_25_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram226_left.bind (run row30328Orientation.signs 32 0x61a99184987291726172a6b097a087508730813082b6865390a26072805263b882b692a68653a2538253a672a6b065b0a1b082a0a37063703170321063b853b772b5a0b571a5b0a5ba75867382738073a853875360725370317072507150))).map Grid.toRows)
private def box30328_25_gram227_run0 : Option (Grid 12) := box30328_25_gram227_run0Rows.map Grid.ofRows
private theorem box30328_25_gram227_run0_eq : (box30328_25_gram226_left.bind (run row30328Orientation.signs 32 0x61a99184987291726172a6b097a087508730813082b6865390a26072805263b882b692a68653a2538253a672a6b065b0a1b082a0a37063703170321063b853b772b5a0b571a5b0a5ba75867382738073a853875360725370317072507150)) = box30328_25_gram227_run0 := by decide +kernel

private def box30328_25_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram227_run0.bind (run row30328Orientation.signs 15 0x61a99184987291726172a6b097a087508730813082b6865390a260728052))).map Grid.toRows)
private def box30328_25_gram227_run32 : Option (Grid 12) := box30328_25_gram227_run32Rows.map Grid.ofRows
private theorem box30328_25_gram227_run32_eq : (box30328_25_gram227_run0.bind (run row30328Orientation.signs 15 0x61a99184987291726172a6b097a087508730813082b6865390a260728052)) = box30328_25_gram227_run32 := by decide +kernel

private theorem box30328_25_gram227_run : box30328_25_gram226_left.bind (run row30328Orientation.signs 47 0x61a99184987291726172a6b097a087508730813082b6865390a26072805263b882b692a68653a2538253a672a6b065b0a1b082a0a37063703170321063b853b772b5a0b571a5b0a5ba75867382738073a853875360725370317072507150) = box30328_25_gram227_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x61a99184987291726172a6b097a087508730813082b6865390a26072805263b882b692a68653a2538253a672a6b065b0a1b082a0a37063703170321063b853b772b5a0b571a5b0a5ba75867382738073a853875360725370317072507150 box30328_25_gram227_run0_eq (box30328_25_gram227_run32_eq)

def box30328_25_gram227 : Tree 12 := .close 47 0x61a99184987291726172a6b097a087508730813082b6865390a26072805263b882b692a68653a2538253a672a6b065b0a1b082a0a37063703170321063b853b772b5a0b571a5b0a5ba75867382738073a853875360725370317072507150
private theorem box30328_25_gram227_checked : box30328_25_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram226_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram227_run (by decide +kernel)

private def box30328_25_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram226_right.bind (run row30328Orientation.signs 32 0x64b1b471b461746164317480317064a961a96385918465837483865398729172817261728052873285326532a1b071b072a0a480825082b680b697a692a663858073a85387538653a25363a2a6726572a37263724031a6b076b065b031705310321086ba43b853b7a853a372a0726072b07171b0b2a072a0b370a270b1703170b41053b731b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram228_run0 : Option (Grid 12) := box30328_25_gram228_run0Rows.map Grid.ofRows
private theorem box30328_25_gram228_run0_eq : (box30328_25_gram226_right.bind (run row30328Orientation.signs 32 0x64b1b471b461746164317480317064a961a96385918465837483865398729172817261728052873285326532a1b071b072a0a480825082b680b697a692a663858073a85387538653a25363a2a6726572a37263724031a6b076b065b031705310321086ba43b853b7a853a372a0726072b07171b0b2a072a0b370a270b1703170b41053b731b772b5a0b571a5b0a5ba75)) = box30328_25_gram228_run0 := by decide +kernel

private def box30328_25_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram228_run0.bind (run row30328Orientation.signs 32 0x64b1b471b461746164317480317064a961a96385918465837483865398729172817261728052873285326532a1b071b072a0a480825082b680b697a692a663858073a85387538653a25363a2a6726572))).map Grid.toRows)
private def box30328_25_gram228_run32 : Option (Grid 12) := box30328_25_gram228_run32Rows.map Grid.ofRows
private theorem box30328_25_gram228_run32_eq : (box30328_25_gram228_run0.bind (run row30328Orientation.signs 32 0x64b1b471b461746164317480317064a961a96385918465837483865398729172817261728052873285326532a1b071b072a0a480825082b680b697a692a663858073a85387538653a25363a2a6726572)) = box30328_25_gram228_run32 := by decide +kernel

private def box30328_25_gram228_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram228_run32.bind (run row30328Orientation.signs 8 0x64b1b471b461746164317480317064a9))).map Grid.toRows)
private def box30328_25_gram228_run64 : Option (Grid 12) := box30328_25_gram228_run64Rows.map Grid.ofRows
private theorem box30328_25_gram228_run64_eq : (box30328_25_gram228_run32.bind (run row30328Orientation.signs 8 0x64b1b471b461746164317480317064a9)) = box30328_25_gram228_run64 := by decide +kernel

private theorem box30328_25_gram228_run : box30328_25_gram226_right.bind (run row30328Orientation.signs 72 0x64b1b471b461746164317480317064a961a96385918465837483865398729172817261728052873285326532a1b071b072a0a480825082b680b697a692a663858073a85387538653a25363a2a6726572a37263724031a6b076b065b031705310321086ba43b853b7a853a372a0726072b07171b0b2a072a0b370a270b1703170b41053b731b772b5a0b571a5b0a5ba75) = box30328_25_gram228_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x64b1b471b461746164317480317064a961a96385918465837483865398729172817261728052873285326532a1b071b072a0a480825082b680b697a692a663858073a85387538653a25363a2a6726572a37263724031a6b076b065b031705310321086ba43b853b7a853a372a0726072b07171b0b2a072a0b370a270b1703170b41053b731b772b5a0b571a5b0a5ba75 box30328_25_gram228_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x64b1b471b461746164317480317064a961a96385918465837483865398729172817261728052873285326532a1b071b072a0a480825082b680b697a692a663858073a85387538653a25363a2a6726572 box30328_25_gram228_run32_eq (box30328_25_gram228_run64_eq))

def box30328_25_gram228 : Tree 12 := .close 72 0x64b1b471b461746164317480317064a961a96385918465837483865398729172817261728052873285326532a1b071b072a0a480825082b680b697a692a663858073a85387538653a25363a2a6726572a37263724031a6b076b065b031705310321086ba43b853b7a853a372a0726072b07171b0b2a072a0b370a270b1703170b41053b731b772b5a0b571a5b0a5ba75
private theorem box30328_25_gram228_checked : box30328_25_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram226_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram228_run (by decide +kernel)

def box30328_25_gram226 : Tree 12 := .split 8 0xb370637031b7b0a5607271b0b3a0a370 5 7 (-198336643183669) box30328_25_gram227 box30328_25_gram228
private theorem box30328_25_gram226_checked : box30328_25_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram225_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram226_run box30328_25_gram226_left_eq box30328_25_gram226_right_eq box30328_25_gram227_checked box30328_25_gram228_checked

private def box30328_25_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram225_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram229_run0 : Option (Grid 12) := box30328_25_gram229_run0Rows.map Grid.ofRows
private theorem box30328_25_gram229_run0_eq : (box30328_25_gram225_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram229_run0 := by decide +kernel

private theorem box30328_25_gram229_run : box30328_25_gram225_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram229_run0 :=
  box30328_25_gram229_run0_eq

private def box30328_25_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram229_run0 0 0 5 7 (-198336643183669) false).map Grid.toRows)
private def box30328_25_gram229_left : Option (Grid 12) := box30328_25_gram229_leftRows.map Grid.ofRows
private theorem box30328_25_gram229_left_eq : splitChild? row30328Orientation.signs box30328_25_gram229_run0 0 0 5 7 (-198336643183669) false = box30328_25_gram229_left := by decide +kernel

private def box30328_25_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram229_run0 0 0 5 7 (-198336643183669) true).map Grid.toRows)
private def box30328_25_gram229_right : Option (Grid 12) := box30328_25_gram229_rightRows.map Grid.ofRows
private theorem box30328_25_gram229_right_eq : splitChild? row30328Orientation.signs box30328_25_gram229_run0 0 0 5 7 (-198336643183669) true = box30328_25_gram229_right := by decide +kernel

private def box30328_25_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram229_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram230_run0 : Option (Grid 12) := box30328_25_gram230_run0Rows.map Grid.ofRows
private theorem box30328_25_gram230_run0_eq : (box30328_25_gram229_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram230_run0 := by decide +kernel

private theorem box30328_25_gram230_run : box30328_25_gram229_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram230_run0 :=
  box30328_25_gram230_run0_eq

def box30328_25_gram230 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram230_checked : box30328_25_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram229_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram230_run (by decide +kernel)

private def box30328_25_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram229_right.bind (run row30328Orientation.signs 32 0x61a991849872917261728730813082b6807397a2867287628052873282b692a68653a2538253a672a3726372a6b065b086a05310321053b772b5a85365b26072a6b0b2a072a0b370a3703170a150823031b772b5a0b571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_25_gram231_run0 : Option (Grid 12) := box30328_25_gram231_run0Rows.map Grid.ofRows
private theorem box30328_25_gram231_run0_eq : (box30328_25_gram229_right.bind (run row30328Orientation.signs 32 0x61a991849872917261728730813082b6807397a2867287628052873282b692a68653a2538253a672a3726372a6b065b086a05310321053b772b5a85365b26072a6b0b2a072a0b370a3703170a150823031b772b5a0b571a5b0a5ba75807387535370)) = box30328_25_gram231_run0 := by decide +kernel

private def box30328_25_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram231_run0.bind (run row30328Orientation.signs 17 0x61a991849872917261728730813082b6807397a2867287628052873282b692a68653))).map Grid.toRows)
private def box30328_25_gram231_run32 : Option (Grid 12) := box30328_25_gram231_run32Rows.map Grid.ofRows
private theorem box30328_25_gram231_run32_eq : (box30328_25_gram231_run0.bind (run row30328Orientation.signs 17 0x61a991849872917261728730813082b6807397a2867287628052873282b692a68653)) = box30328_25_gram231_run32 := by decide +kernel

private theorem box30328_25_gram231_run : box30328_25_gram229_right.bind (run row30328Orientation.signs 49 0x61a991849872917261728730813082b6807397a2867287628052873282b692a68653a2538253a672a3726372a6b065b086a05310321053b772b5a85365b26072a6b0b2a072a0b370a3703170a150823031b772b5a0b571a5b0a5ba75807387535370) = box30328_25_gram231_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x61a991849872917261728730813082b6807397a2867287628052873282b692a68653a2538253a672a3726372a6b065b086a05310321053b772b5a85365b26072a6b0b2a072a0b370a3703170a150823031b772b5a0b571a5b0a5ba75807387535370 box30328_25_gram231_run0_eq (box30328_25_gram231_run32_eq)

def box30328_25_gram231 : Tree 12 := .close 49 0x61a991849872917261728730813082b6807397a2867287628052873282b692a68653a2538253a672a3726372a6b065b086a05310321053b772b5a85365b26072a6b0b2a072a0b370a3703170a150823031b772b5a0b571a5b0a5ba75807387535370
private theorem box30328_25_gram231_checked : box30328_25_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram229_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram231_run (by decide +kernel)

def box30328_25_gram229 : Tree 12 := .split 1 0x7150 5 7 (-198336643183669) box30328_25_gram230 box30328_25_gram231
private theorem box30328_25_gram229_checked : box30328_25_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram225_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram229_run box30328_25_gram229_left_eq box30328_25_gram229_right_eq box30328_25_gram230_checked box30328_25_gram231_checked

def box30328_25_gram225 : Tree 12 := .split 8 0x6372b3a032a0a370a0b5b052a0512150 0 7 (83839848594065) box30328_25_gram226 box30328_25_gram229
private theorem box30328_25_gram225_checked : box30328_25_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram224_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram225_run box30328_25_gram225_left_eq box30328_25_gram225_right_eq box30328_25_gram226_checked box30328_25_gram229_checked

private def box30328_25_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram224_right.bind (run row30328Orientation.signs 15 0xa0b5b0a56372b052a051a1b0b2a032a0a370a0b5b0a5b052a05140512150))).map Grid.toRows)
private def box30328_25_gram232_run0 : Option (Grid 12) := box30328_25_gram232_run0Rows.map Grid.ofRows
private theorem box30328_25_gram232_run0_eq : (box30328_25_gram224_right.bind (run row30328Orientation.signs 15 0xa0b5b0a56372b052a051a1b0b2a032a0a370a0b5b0a5b052a05140512150)) = box30328_25_gram232_run0 := by decide +kernel

private theorem box30328_25_gram232_run : box30328_25_gram224_right.bind (run row30328Orientation.signs 15 0xa0b5b0a56372b052a051a1b0b2a032a0a370a0b5b0a5b052a05140512150) = box30328_25_gram232_run0 :=
  box30328_25_gram232_run0_eq

private def box30328_25_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram232_run0 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram232_left : Option (Grid 12) := box30328_25_gram232_leftRows.map Grid.ofRows
private theorem box30328_25_gram232_left_eq : splitChild? row30328Orientation.signs box30328_25_gram232_run0 0 0 0 7 (83839848594065) false = box30328_25_gram232_left := by decide +kernel

private def box30328_25_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram232_run0 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram232_right : Option (Grid 12) := box30328_25_gram232_rightRows.map Grid.ofRows
private theorem box30328_25_gram232_right_eq : splitChild? row30328Orientation.signs box30328_25_gram232_run0 0 0 0 7 (83839848594065) true = box30328_25_gram232_right := by decide +kernel

private def box30328_25_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram232_left.bind (run row30328Orientation.signs 32 0x74207410421040b660524081b47174618150813064a96587b0a5807380526471a4807480a870a8508750873082b674838073865380526532a051a6b074b0a1b061b08750873063b882b6a0b58653b05280526532b2a063b882b6865382535310321063b88673317063b831a58673875365a063b843b853b78673a6b0b370637082308073875361726072b3a0a370537072507150))).map Grid.toRows)
private def box30328_25_gram233_run0 : Option (Grid 12) := box30328_25_gram233_run0Rows.map Grid.ofRows
private theorem box30328_25_gram233_run0_eq : (box30328_25_gram232_left.bind (run row30328Orientation.signs 32 0x74207410421040b660524081b47174618150813064a96587b0a5807380526471a4807480a870a8508750873082b674838073865380526532a051a6b074b0a1b061b08750873063b882b6a0b58653b05280526532b2a063b882b6865382535310321063b88673317063b831a58673875365a063b843b853b78673a6b0b370637082308073875361726072b3a0a370537072507150)) = box30328_25_gram233_run0 := by decide +kernel

private def box30328_25_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram233_run0.bind (run row30328Orientation.signs 32 0x74207410421040b660524081b47174618150813064a96587b0a5807380526471a4807480a870a8508750873082b674838073865380526532a051a6b074b0a1b061b08750873063b882b6a0b58653b05280526532))).map Grid.toRows)
private def box30328_25_gram233_run32 : Option (Grid 12) := box30328_25_gram233_run32Rows.map Grid.ofRows
private theorem box30328_25_gram233_run32_eq : (box30328_25_gram233_run0.bind (run row30328Orientation.signs 32 0x74207410421040b660524081b47174618150813064a96587b0a5807380526471a4807480a870a8508750873082b674838073865380526532a051a6b074b0a1b061b08750873063b882b6a0b58653b05280526532)) = box30328_25_gram233_run32 := by decide +kernel

private def box30328_25_gram233_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram233_run32.bind (run row30328Orientation.signs 10 0x74207410421040b660524081b471746181508130))).map Grid.toRows)
private def box30328_25_gram233_run64 : Option (Grid 12) := box30328_25_gram233_run64Rows.map Grid.ofRows
private theorem box30328_25_gram233_run64_eq : (box30328_25_gram233_run32.bind (run row30328Orientation.signs 10 0x74207410421040b660524081b471746181508130)) = box30328_25_gram233_run64 := by decide +kernel

private theorem box30328_25_gram233_run : box30328_25_gram232_left.bind (run row30328Orientation.signs 74 0x74207410421040b660524081b47174618150813064a96587b0a5807380526471a4807480a870a8508750873082b674838073865380526532a051a6b074b0a1b061b08750873063b882b6a0b58653b05280526532b2a063b882b6865382535310321063b88673317063b831a58673875365a063b843b853b78673a6b0b370637082308073875361726072b3a0a370537072507150) = box30328_25_gram233_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x74207410421040b660524081b47174618150813064a96587b0a5807380526471a4807480a870a8508750873082b674838073865380526532a051a6b074b0a1b061b08750873063b882b6a0b58653b05280526532b2a063b882b6865382535310321063b88673317063b831a58673875365a063b843b853b78673a6b0b370637082308073875361726072b3a0a370537072507150 box30328_25_gram233_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x74207410421040b660524081b47174618150813064a96587b0a5807380526471a4807480a870a8508750873082b674838073865380526532a051a6b074b0a1b061b08750873063b882b6a0b58653b05280526532 box30328_25_gram233_run32_eq (box30328_25_gram233_run64_eq))

def box30328_25_gram233 : Tree 12 := .close 74 0x74207410421040b660524081b47174618150813064a96587b0a5807380526471a4807480a870a8508750873082b674838073865380526532a051a6b074b0a1b061b08750873063b882b6a0b58653b05280526532b2a063b882b6865382535310321063b88673317063b831a58673875365a063b843b853b78673a6b0b370637082308073875361726072b3a0a370537072507150
private theorem box30328_25_gram233_checked : box30328_25_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram232_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram233_run (by decide +kernel)

private def box30328_25_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram232_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram234_run0 : Option (Grid 12) := box30328_25_gram234_run0Rows.map Grid.ofRows
private theorem box30328_25_gram234_run0_eq : (box30328_25_gram232_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram234_run0 := by decide +kernel

private theorem box30328_25_gram234_run : box30328_25_gram232_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram234_run0 :=
  box30328_25_gram234_run0_eq

def box30328_25_gram234 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram234_checked : box30328_25_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram232_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram234_run (by decide +kernel)

def box30328_25_gram232 : Tree 12 := .split 15 0xa0b5b0a56372b052a051a1b0b2a032a0a370a0b5b0a5b052a05140512150 0 7 (83839848594065) box30328_25_gram233 box30328_25_gram234
private theorem box30328_25_gram232_checked : box30328_25_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram224_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram232_run box30328_25_gram232_left_eq box30328_25_gram232_right_eq box30328_25_gram233_checked box30328_25_gram234_checked

def box30328_25_gram224 : Tree 12 := .split 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 5 (151885685685651) box30328_25_gram225 box30328_25_gram232
theorem box30328_25_gram224_checked : box30328_25_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram223_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram224_run box30328_25_gram224_left_eq box30328_25_gram224_right_eq box30328_25_gram225_checked box30328_25_gram232_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
