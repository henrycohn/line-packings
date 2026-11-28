module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_6_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram174_left.bind (run row30328Orientation.signs 3 0xa152b2512150))).map Grid.toRows)
private def box30328_6_gram175_run0 : Option (Grid 12) := box30328_6_gram175_run0Rows.map Grid.ofRows
private theorem box30328_6_gram175_run0_eq : (box30328_6_gram174_left.bind (run row30328Orientation.signs 3 0xa152b2512150)) = box30328_6_gram175_run0 := by decide +kernel

private theorem box30328_6_gram175_run : box30328_6_gram174_left.bind (run row30328Orientation.signs 3 0xa152b2512150) = box30328_6_gram175_run0 :=
  box30328_6_gram175_run0_eq

private def box30328_6_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram175_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram175_left : Option (Grid 12) := box30328_6_gram175_leftRows.map Grid.ofRows
private theorem box30328_6_gram175_left_eq : splitChild? row30328Orientation.signs box30328_6_gram175_run0 0 0 0 7 (87423006527693) false = box30328_6_gram175_left := by decide +kernel

private def box30328_6_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram175_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram175_right : Option (Grid 12) := box30328_6_gram175_rightRows.map Grid.ofRows
private theorem box30328_6_gram175_right_eq : splitChild? row30328Orientation.signs box30328_6_gram175_run0 0 0 0 7 (87423006527693) true = box30328_6_gram175_right := by decide +kernel

private theorem box30328_6_gram176_run : box30328_6_gram175_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram175_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram175_left

private def box30328_6_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram175_left 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram176_left : Option (Grid 12) := box30328_6_gram176_leftRows.map Grid.ofRows
private theorem box30328_6_gram176_left_eq : splitChild? row30328Orientation.signs box30328_6_gram175_left 0 0 5 7 (-137124678549732) false = box30328_6_gram176_left := by decide +kernel

private def box30328_6_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram175_left 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram176_right : Option (Grid 12) := box30328_6_gram176_rightRows.map Grid.ofRows
private theorem box30328_6_gram176_right_eq : splitChild? row30328Orientation.signs box30328_6_gram175_left 0 0 5 7 (-137124678549732) true = box30328_6_gram176_right := by decide +kernel

private def box30328_6_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram176_left.bind (run row30328Orientation.signs 32 0x7630761061a963b88653a67265726372a17291726072a6b071b072a032a0b310531063b8a2b5b1a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a0327021706520721092a672b571a5a0726072b052b271b071a051a1b071b072a0712072b5a072b052b271b071a051a1b072a0712072b571a5a072b052b271a051a1b072a071a5b0a5a672a051a1b0a0726120721071a5b0a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram177_run0 : Option (Grid 12) := box30328_6_gram177_run0Rows.map Grid.ofRows
private theorem box30328_6_gram177_run0_eq : (box30328_6_gram176_left.bind (run row30328Orientation.signs 32 0x7630761061a963b88653a67265726372a17291726072a6b071b072a032a0b310531063b8a2b5b1a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a0327021706520721092a672b571a5a0726072b052b271b071a051a1b071b072a0712072b5a072b052b271b071a051a1b072a0712072b571a5a072b052b271a051a1b072a071a5b0a5a672a051a1b0a0726120721071a5b0a5b052a051712072b5a1b5b2a5ba75)) = box30328_6_gram177_run0 := by decide +kernel

private def box30328_6_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram177_run0.bind (run row30328Orientation.signs 32 0x7630761061a963b88653a67265726372a17291726072a6b071b072a032a0b310531063b8a2b5b1a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a0327021706520721092a672b571a5a0726072b052b271b071a051a1b071b072a0712072b5a072))).map Grid.toRows)
private def box30328_6_gram177_run32 : Option (Grid 12) := box30328_6_gram177_run32Rows.map Grid.ofRows
private theorem box30328_6_gram177_run32_eq : (box30328_6_gram177_run0.bind (run row30328Orientation.signs 32 0x7630761061a963b88653a67265726372a17291726072a6b071b072a032a0b310531063b8a2b5b1a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a0327021706520721092a672b571a5a0726072b052b271b071a051a1b071b072a0712072b5a072)) = box30328_6_gram177_run32 := by decide +kernel

private def box30328_6_gram177_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram177_run32.bind (run row30328Orientation.signs 23 0x7630761061a963b88653a67265726372a17291726072a6b071b072a032a0b310531063b8a2b5b1a5867597a2b3a2))).map Grid.toRows)
private def box30328_6_gram177_run64 : Option (Grid 12) := box30328_6_gram177_run64Rows.map Grid.ofRows
private theorem box30328_6_gram177_run64_eq : (box30328_6_gram177_run32.bind (run row30328Orientation.signs 23 0x7630761061a963b88653a67265726372a17291726072a6b071b072a032a0b310531063b8a2b5b1a5867597a2b3a2)) = box30328_6_gram177_run64 := by decide +kernel

private theorem box30328_6_gram177_run : box30328_6_gram176_left.bind (run row30328Orientation.signs 87 0x7630761061a963b88653a67265726372a17291726072a6b071b072a032a0b310531063b8a2b5b1a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a0327021706520721092a672b571a5a0726072b052b271b071a051a1b071b072a0712072b5a072b052b271b071a051a1b072a0712072b571a5a072b052b271a051a1b072a071a5b0a5a672a051a1b0a0726120721071a5b0a5b052a051712072b5a1b5b2a5ba75) = box30328_6_gram177_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0x7630761061a963b88653a67265726372a17291726072a6b071b072a032a0b310531063b8a2b5b1a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a0327021706520721092a672b571a5a0726072b052b271b071a051a1b071b072a0712072b5a072b052b271b071a051a1b072a0712072b571a5a072b052b271a051a1b072a071a5b0a5a672a051a1b0a0726120721071a5b0a5b052a051712072b5a1b5b2a5ba75 box30328_6_gram177_run0_eq (run_from_eq row30328Orientation.signs 32 23 0x7630761061a963b88653a67265726372a17291726072a6b071b072a032a0b310531063b8a2b5b1a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a0327021706520721092a672b571a5a0726072b052b271b071a051a1b071b072a0712072b5a072 box30328_6_gram177_run32_eq (box30328_6_gram177_run64_eq))

def box30328_6_gram177 : Tree 12 := .close 87 0x7630761061a963b88653a67265726372a17291726072a6b071b072a032a0b310531063b8a2b5b1a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a0327021706520721092a672b571a5a0726072b052b271b071a051a1b071b072a0712072b5a072b052b271b071a051a1b072a0712072b571a5a072b052b271a051a1b072a071a5b0a5a672a051a1b0a0726120721071a5b0a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_6_gram177_checked : box30328_6_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram176_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram177_run (by decide +kernel)

private def box30328_6_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram176_right.bind (run row30328Orientation.signs 32 0x8073807287528732705171b082a072a032a08730a8b7a0b7b0a782b680b6a2b572b5b1a571a58675b275a17587656572a3726072b052b271a051a1b071b07210a0b7a2b572b571a5a172b052b271b071327071207210b0a772b571a5b271a0517210a1b771a57120a1b772b57120b2a772b57210b2a771a57210a1b7807372a0712065b787b572b5a0b571a5ba75))).map Grid.toRows)
private def box30328_6_gram178_run0 : Option (Grid 12) := box30328_6_gram178_run0Rows.map Grid.ofRows
private theorem box30328_6_gram178_run0_eq : (box30328_6_gram176_right.bind (run row30328Orientation.signs 32 0x8073807287528732705171b082a072a032a08730a8b7a0b7b0a782b680b6a2b572b5b1a571a58675b275a17587656572a3726072b052b271a051a1b071b07210a0b7a2b572b571a5a172b052b271b071327071207210b0a772b571a5b271a0517210a1b771a57120a1b772b57120b2a772b57210b2a771a57210a1b7807372a0712065b787b572b5a0b571a5ba75)) = box30328_6_gram178_run0 := by decide +kernel

private def box30328_6_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram178_run0.bind (run row30328Orientation.signs 32 0x8073807287528732705171b082a072a032a08730a8b7a0b7b0a782b680b6a2b572b5b1a571a58675b275a17587656572a3726072b052b271a051a1b071b07210a0b7a2b572b571a5a172b052b271))).map Grid.toRows)
private def box30328_6_gram178_run32 : Option (Grid 12) := box30328_6_gram178_run32Rows.map Grid.ofRows
private theorem box30328_6_gram178_run32_eq : (box30328_6_gram178_run0.bind (run row30328Orientation.signs 32 0x8073807287528732705171b082a072a032a08730a8b7a0b7b0a782b680b6a2b572b5b1a571a58675b275a17587656572a3726072b052b271a051a1b071b07210a0b7a2b572b571a5a172b052b271)) = box30328_6_gram178_run32 := by decide +kernel

private def box30328_6_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram178_run32.bind (run row30328Orientation.signs 7 0x8073807287528732705171b082a0))).map Grid.toRows)
private def box30328_6_gram178_run64 : Option (Grid 12) := box30328_6_gram178_run64Rows.map Grid.ofRows
private theorem box30328_6_gram178_run64_eq : (box30328_6_gram178_run32.bind (run row30328Orientation.signs 7 0x8073807287528732705171b082a0)) = box30328_6_gram178_run64 := by decide +kernel

private theorem box30328_6_gram178_run : box30328_6_gram176_right.bind (run row30328Orientation.signs 71 0x8073807287528732705171b082a072a032a08730a8b7a0b7b0a782b680b6a2b572b5b1a571a58675b275a17587656572a3726072b052b271a051a1b071b07210a0b7a2b572b571a5a172b052b271b071327071207210b0a772b571a5b271a0517210a1b771a57120a1b772b57120b2a772b57210b2a771a57210a1b7807372a0712065b787b572b5a0b571a5ba75) = box30328_6_gram178_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x8073807287528732705171b082a072a032a08730a8b7a0b7b0a782b680b6a2b572b5b1a571a58675b275a17587656572a3726072b052b271a051a1b071b07210a0b7a2b572b571a5a172b052b271b071327071207210b0a772b571a5b271a0517210a1b771a57120a1b772b57120b2a772b57210b2a771a57210a1b7807372a0712065b787b572b5a0b571a5ba75 box30328_6_gram178_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x8073807287528732705171b082a072a032a08730a8b7a0b7b0a782b680b6a2b572b5b1a571a58675b275a17587656572a3726072b052b271a051a1b071b07210a0b7a2b572b571a5a172b052b271 box30328_6_gram178_run32_eq (box30328_6_gram178_run64_eq))

def box30328_6_gram178 : Tree 12 := .close 71 0x8073807287528732705171b082a072a032a08730a8b7a0b7b0a782b680b6a2b572b5b1a571a58675b275a17587656572a3726072b052b271a051a1b071b07210a0b7a2b572b571a5a172b052b271b071327071207210b0a772b571a5b271a0517210a1b771a57120a1b772b57120b2a772b57210b2a771a57210a1b7807372a0712065b787b572b5a0b571a5ba75
private theorem box30328_6_gram178_checked : box30328_6_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram176_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram178_run (by decide +kernel)

def box30328_6_gram176 : Tree 12 := .split 0 0x0 5 7 (-137124678549732) box30328_6_gram177 box30328_6_gram178
private theorem box30328_6_gram176_checked : box30328_6_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram175_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram176_run box30328_6_gram176_left_eq box30328_6_gram176_right_eq box30328_6_gram177_checked box30328_6_gram178_checked

private def box30328_6_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram175_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_6_gram179_run0 : Option (Grid 12) := box30328_6_gram179_run0Rows.map Grid.ofRows
private theorem box30328_6_gram179_run0_eq : (box30328_6_gram175_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_6_gram179_run0 := by decide +kernel

private theorem box30328_6_gram179_run : box30328_6_gram175_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_6_gram179_run0 :=
  box30328_6_gram179_run0_eq

private def box30328_6_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram179_run0 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram179_left : Option (Grid 12) := box30328_6_gram179_leftRows.map Grid.ofRows
private theorem box30328_6_gram179_left_eq : splitChild? row30328Orientation.signs box30328_6_gram179_run0 0 0 5 7 (-137124678549732) false = box30328_6_gram179_left := by decide +kernel

private def box30328_6_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram179_run0 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram179_right : Option (Grid 12) := box30328_6_gram179_rightRows.map Grid.ofRows
private theorem box30328_6_gram179_right_eq : splitChild? row30328Orientation.signs box30328_6_gram179_run0 0 0 5 7 (-137124678549732) true = box30328_6_gram179_right := by decide +kernel

private def box30328_6_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram179_left.bind (run row30328Orientation.signs 10 0xb052b2a0a0b5b052b2a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_6_gram180_run0 : Option (Grid 12) := box30328_6_gram180_run0Rows.map Grid.ofRows
private theorem box30328_6_gram180_run0_eq : (box30328_6_gram179_left.bind (run row30328Orientation.signs 10 0xb052b2a0a0b5b052b2a0a0b5b052b2a5b0a5ba75)) = box30328_6_gram180_run0 := by decide +kernel

private theorem box30328_6_gram180_run : box30328_6_gram179_left.bind (run row30328Orientation.signs 10 0xb052b2a0a0b5b052b2a0a0b5b052b2a5b0a5ba75) = box30328_6_gram180_run0 :=
  box30328_6_gram180_run0_eq

private def box30328_6_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram180_run0 0 0 0 5 (169783538127252) false).map Grid.toRows)
private def box30328_6_gram180_left : Option (Grid 12) := box30328_6_gram180_leftRows.map Grid.ofRows
private theorem box30328_6_gram180_left_eq : splitChild? row30328Orientation.signs box30328_6_gram180_run0 0 0 0 5 (169783538127252) false = box30328_6_gram180_left := by decide +kernel

private def box30328_6_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram180_run0 0 0 0 5 (169783538127252) true).map Grid.toRows)
private def box30328_6_gram180_right : Option (Grid 12) := box30328_6_gram180_rightRows.map Grid.ofRows
private theorem box30328_6_gram180_right_eq : splitChild? row30328Orientation.signs box30328_6_gram180_run0 0 0 0 5 (169783538127252) true = box30328_6_gram180_right := by decide +kernel

private def box30328_6_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram180_left.bind (run row30328Orientation.signs 32 0x9184987291728172873271b072a032a082b692a6b1a582a386738273a8538753a25397a2a3726372a172a072b052b271a051a6b071b072a032a0531063b8a8b792a6a2b5b1a58675a6726572a372a172a0726072b052b271b071a051a6b0a1b071b072a032a031706520b310a2b5b1a5a372a1723172a0726072b052b271b071a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_6_gram181_run0 : Option (Grid 12) := box30328_6_gram181_run0Rows.map Grid.ofRows
private theorem box30328_6_gram181_run0_eq : (box30328_6_gram180_left.bind (run row30328Orientation.signs 32 0x9184987291728172873271b072a032a082b692a6b1a582a386738273a8538753a25397a2a3726372a172a072b052b271a051a6b071b072a032a0531063b8a8b792a6a2b5b1a58675a6726572a372a172a0726072b052b271b071a051a6b0a1b071b072a032a031706520b310a2b5b1a5a372a1723172a0726072b052b271b071a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150)) = box30328_6_gram181_run0 := by decide +kernel

private def box30328_6_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram181_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b072a032a082b692a6b1a582a386738273a8538753a25397a2a3726372a172a072b052b271a051a6b071b072a032a0531063b8a8b792a6a2b5b1a58675a6726572a372a172a0726072b052b271b071a051a6b0a1b071b072a032a031706520b310))).map Grid.toRows)
private def box30328_6_gram181_run32 : Option (Grid 12) := box30328_6_gram181_run32Rows.map Grid.ofRows
private theorem box30328_6_gram181_run32_eq : (box30328_6_gram181_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b072a032a082b692a6b1a582a386738273a8538753a25397a2a3726372a172a072b052b271a051a6b071b072a032a0531063b8a8b792a6a2b5b1a58675a6726572a372a172a0726072b052b271b071a051a6b0a1b071b072a032a031706520b310)) = box30328_6_gram181_run32 := by decide +kernel

private def box30328_6_gram181_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram181_run32.bind (run row30328Orientation.signs 22 0x9184987291728172873271b072a032a082b692a6b1a582a386738273a8538753a25397a2a3726372a172a072))).map Grid.toRows)
private def box30328_6_gram181_run64 : Option (Grid 12) := box30328_6_gram181_run64Rows.map Grid.ofRows
private theorem box30328_6_gram181_run64_eq : (box30328_6_gram181_run32.bind (run row30328Orientation.signs 22 0x9184987291728172873271b072a032a082b692a6b1a582a386738273a8538753a25397a2a3726372a172a072)) = box30328_6_gram181_run64 := by decide +kernel

private theorem box30328_6_gram181_run : box30328_6_gram180_left.bind (run row30328Orientation.signs 86 0x9184987291728172873271b072a032a082b692a6b1a582a386738273a8538753a25397a2a3726372a172a072b052b271a051a6b071b072a032a0531063b8a8b792a6a2b5b1a58675a6726572a372a172a0726072b052b271b071a051a6b0a1b071b072a032a031706520b310a2b5b1a5a372a1723172a0726072b052b271b071a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150) = box30328_6_gram181_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x9184987291728172873271b072a032a082b692a6b1a582a386738273a8538753a25397a2a3726372a172a072b052b271a051a6b071b072a032a0531063b8a8b792a6a2b5b1a58675a6726572a372a172a0726072b052b271b071a051a6b0a1b071b072a032a031706520b310a2b5b1a5a372a1723172a0726072b052b271b071a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150 box30328_6_gram181_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x9184987291728172873271b072a032a082b692a6b1a582a386738273a8538753a25397a2a3726372a172a072b052b271a051a6b071b072a032a0531063b8a8b792a6a2b5b1a58675a6726572a372a172a0726072b052b271b071a051a6b0a1b071b072a032a031706520b310 box30328_6_gram181_run32_eq (box30328_6_gram181_run64_eq))

def box30328_6_gram181 : Tree 12 := .close 86 0x9184987291728172873271b072a032a082b692a6b1a582a386738273a8538753a25397a2a3726372a172a072b052b271a051a6b071b072a032a0531063b8a8b792a6a2b5b1a58675a6726572a372a172a0726072b052b271b071a051a6b0a1b071b072a032a031706520b310a2b5b1a5a372a1723172a0726072b052b271b071a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150
private theorem box30328_6_gram181_checked : box30328_6_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram180_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram181_run (by decide +kernel)

private def box30328_6_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram180_right.bind (run row30328Orientation.signs 32 0x807387628052853272a082b68253867082738073875353103210317031726072a051a1b071b072a032707120721072b5a0b571a5b052a051a1b0b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_6_gram182_run0 : Option (Grid 12) := box30328_6_gram182_run0Rows.map Grid.ofRows
private theorem box30328_6_gram182_run0_eq : (box30328_6_gram180_right.bind (run row30328Orientation.signs 32 0x807387628052853272a082b68253867082738073875353103210317031726072a051a1b071b072a032707120721072b5a0b571a5b052a051a1b0b2a0a0b5b0a52150)) = box30328_6_gram182_run0 := by decide +kernel

private def box30328_6_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram182_run0.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_6_gram182_run32 : Option (Grid 12) := box30328_6_gram182_run32Rows.map Grid.ofRows
private theorem box30328_6_gram182_run32_eq : (box30328_6_gram182_run0.bind (run row30328Orientation.signs 1 0x8073)) = box30328_6_gram182_run32 := by decide +kernel

private theorem box30328_6_gram182_run : box30328_6_gram180_right.bind (run row30328Orientation.signs 33 0x807387628052853272a082b68253867082738073875353103210317031726072a051a1b071b072a032707120721072b5a0b571a5b052a051a1b0b2a0a0b5b0a52150) = box30328_6_gram182_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x807387628052853272a082b68253867082738073875353103210317031726072a051a1b071b072a032707120721072b5a0b571a5b052a051a1b0b2a0a0b5b0a52150 box30328_6_gram182_run0_eq (box30328_6_gram182_run32_eq)

def box30328_6_gram182 : Tree 12 := .close 33 0x807387628052853272a082b68253867082738073875353103210317031726072a051a1b071b072a032707120721072b5a0b571a5b052a051a1b0b2a0a0b5b0a52150
private theorem box30328_6_gram182_checked : box30328_6_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram180_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram182_run (by decide +kernel)

def box30328_6_gram180 : Tree 12 := .split 10 0xb052b2a0a0b5b052b2a0a0b5b052b2a5b0a5ba75 0 5 (169783538127252) box30328_6_gram181 box30328_6_gram182
private theorem box30328_6_gram180_checked : box30328_6_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram179_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram180_run box30328_6_gram180_left_eq box30328_6_gram180_right_eq box30328_6_gram181_checked box30328_6_gram182_checked

private def box30328_6_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram179_right.bind (run row30328Orientation.signs 6 0x807372a0b3a787b5a0b5ba75))).map Grid.toRows)
private def box30328_6_gram183_run0 : Option (Grid 12) := box30328_6_gram183_run0Rows.map Grid.ofRows
private theorem box30328_6_gram183_run0_eq : (box30328_6_gram179_right.bind (run row30328Orientation.signs 6 0x807372a0b3a787b5a0b5ba75)) = box30328_6_gram183_run0 := by decide +kernel

private theorem box30328_6_gram183_run : box30328_6_gram179_right.bind (run row30328Orientation.signs 6 0x807372a0b3a787b5a0b5ba75) = box30328_6_gram183_run0 :=
  box30328_6_gram183_run0_eq

private def box30328_6_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram183_run0 0 0 0 5 (169783538127252) false).map Grid.toRows)
private def box30328_6_gram183_left : Option (Grid 12) := box30328_6_gram183_leftRows.map Grid.ofRows
private theorem box30328_6_gram183_left_eq : splitChild? row30328Orientation.signs box30328_6_gram183_run0 0 0 0 5 (169783538127252) false = box30328_6_gram183_left := by decide +kernel

private def box30328_6_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram183_run0 0 0 0 5 (169783538127252) true).map Grid.toRows)
private def box30328_6_gram183_right : Option (Grid 12) := box30328_6_gram183_rightRows.map Grid.ofRows
private theorem box30328_6_gram183_right_eq : splitChild? row30328Orientation.signs box30328_6_gram183_run0 0 0 0 5 (169783538127252) true = box30328_6_gram183_right := by decide +kernel

private def box30328_6_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram183_left.bind (run row30328Orientation.signs 32 0x76535382857263728732653282a072a032a063b8a8b753a782b6a2b5b3a58675b27587656572a372a072a05132705310721072b571a5a175a1723172b2717120721072b571a5a172b27132707120721072b571a5a172b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_6_gram184_run0 : Option (Grid 12) := box30328_6_gram184_run0Rows.map Grid.ofRows
private theorem box30328_6_gram184_run0_eq : (box30328_6_gram183_left.bind (run row30328Orientation.signs 32 0x76535382857263728732653282a072a032a063b8a8b753a782b6a2b5b3a58675b27587656572a372a072a05132705310721072b571a5a175a1723172b2717120721072b571a5a172b27132707120721072b571a5a172b2717120721072b571a5a152b2512150)) = box30328_6_gram184_run0 := by decide +kernel

private def box30328_6_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram184_run0.bind (run row30328Orientation.signs 19 0x76535382857263728732653282a072a032a063b8a8b753a782b6a2b5b3a58675b27587656572))).map Grid.toRows)
private def box30328_6_gram184_run32 : Option (Grid 12) := box30328_6_gram184_run32Rows.map Grid.ofRows
private theorem box30328_6_gram184_run32_eq : (box30328_6_gram184_run0.bind (run row30328Orientation.signs 19 0x76535382857263728732653282a072a032a063b8a8b753a782b6a2b5b3a58675b27587656572)) = box30328_6_gram184_run32 := by decide +kernel

private theorem box30328_6_gram184_run : box30328_6_gram183_left.bind (run row30328Orientation.signs 51 0x76535382857263728732653282a072a032a063b8a8b753a782b6a2b5b3a58675b27587656572a372a072a05132705310721072b571a5a175a1723172b2717120721072b571a5a172b27132707120721072b571a5a172b2717120721072b571a5a152b2512150) = box30328_6_gram184_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x76535382857263728732653282a072a032a063b8a8b753a782b6a2b5b3a58675b27587656572a372a072a05132705310721072b571a5a175a1723172b2717120721072b571a5a172b27132707120721072b571a5a172b2717120721072b571a5a152b2512150 box30328_6_gram184_run0_eq (box30328_6_gram184_run32_eq)

def box30328_6_gram184 : Tree 12 := .close 51 0x76535382857263728732653282a072a032a063b8a8b753a782b6a2b5b3a58675b27587656572a372a072a05132705310721072b571a5a175a1723172b2717120721072b571a5a172b27132707120721072b571a5a172b2717120721072b571a5a152b2512150
private theorem box30328_6_gram184_checked : box30328_6_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram183_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram184_run (by decide +kernel)

private def box30328_6_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram183_right.bind (run row30328Orientation.signs 22 0x72b5a0b56072b2a0b052b2a0a0b5b0a5b052b2a0a0b5b0a563723270721072b5a0b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_6_gram185_run0 : Option (Grid 12) := box30328_6_gram185_run0Rows.map Grid.ofRows
private theorem box30328_6_gram185_run0_eq : (box30328_6_gram183_right.bind (run row30328Orientation.signs 22 0x72b5a0b56072b2a0b052b2a0a0b5b0a5b052b2a0a0b5b0a563723270721072b5a0b571a5a152b052b2512150)) = box30328_6_gram185_run0 := by decide +kernel

private theorem box30328_6_gram185_run : box30328_6_gram183_right.bind (run row30328Orientation.signs 22 0x72b5a0b56072b2a0b052b2a0a0b5b0a5b052b2a0a0b5b0a563723270721072b5a0b571a5a152b052b2512150) = box30328_6_gram185_run0 :=
  box30328_6_gram185_run0_eq

private def box30328_6_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram185_run0 0 0 0 7 (99188796756201) false).map Grid.toRows)
private def box30328_6_gram185_left : Option (Grid 12) := box30328_6_gram185_leftRows.map Grid.ofRows
private theorem box30328_6_gram185_left_eq : splitChild? row30328Orientation.signs box30328_6_gram185_run0 0 0 0 7 (99188796756201) false = box30328_6_gram185_left := by decide +kernel

private def box30328_6_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram185_run0 0 0 0 7 (99188796756201) true).map Grid.toRows)
private def box30328_6_gram185_right : Option (Grid 12) := box30328_6_gram185_rightRows.map Grid.ofRows
private theorem box30328_6_gram185_right_eq : splitChild? row30328Orientation.signs box30328_6_gram185_run0 0 0 0 7 (99188796756201) true = box30328_6_gram185_right := by decide +kernel

private def box30328_6_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram185_left.bind (run row30328Orientation.signs 32 0x7653538285326532827171b072a087305310321063b882b680b6a2b5b1a58675a1756572a0726072b052b271b071a05131707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271327071207210))).map Grid.toRows)
private def box30328_6_gram186_run0 : Option (Grid 12) := box30328_6_gram186_run0Rows.map Grid.ofRows
private theorem box30328_6_gram186_run0_eq : (box30328_6_gram185_left.bind (run row30328Orientation.signs 32 0x7653538285326532827171b072a087305310321063b882b680b6a2b5b1a58675a1756572a0726072b052b271b071a05131707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271327071207210)) = box30328_6_gram186_run0 := by decide +kernel

private def box30328_6_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram186_run0.bind (run row30328Orientation.signs 9 0x7653538285326532827171b072a087305310))).map Grid.toRows)
private def box30328_6_gram186_run32 : Option (Grid 12) := box30328_6_gram186_run32Rows.map Grid.ofRows
private theorem box30328_6_gram186_run32_eq : (box30328_6_gram186_run0.bind (run row30328Orientation.signs 9 0x7653538285326532827171b072a087305310)) = box30328_6_gram186_run32 := by decide +kernel

private theorem box30328_6_gram186_run : box30328_6_gram185_left.bind (run row30328Orientation.signs 41 0x7653538285326532827171b072a087305310321063b882b680b6a2b5b1a58675a1756572a0726072b052b271b071a05131707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271327071207210) = box30328_6_gram186_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x7653538285326532827171b072a087305310321063b882b680b6a2b5b1a58675a1756572a0726072b052b271b071a05131707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271327071207210 box30328_6_gram186_run0_eq (box30328_6_gram186_run32_eq)

def box30328_6_gram186 : Tree 12 := .close 41 0x7653538285326532827171b072a087305310321063b882b680b6a2b5b1a58675a1756572a0726072b052b271b071a05131707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271327071207210
private theorem box30328_6_gram186_checked : box30328_6_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram185_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram186_run (by decide +kernel)

private def box30328_6_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram185_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a571a58675b27587656572a372a17231726072b052b27172a0637032707130721063b8b37672b5a0b571a5b0a58675a073a17231726072b2a072a063703270713065203120))).map Grid.toRows)
private def box30328_6_gram187_run0 : Option (Grid 12) := box30328_6_gram187_run0Rows.map Grid.ofRows
private theorem box30328_6_gram187_run0_eq : (box30328_6_gram185_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a571a58675b27587656572a372a17231726072b052b27172a0637032707130721063b8b37672b5a0b571a5b0a58675a073a17231726072b2a072a063703270713065203120)) = box30328_6_gram187_run0 := by decide +kernel

private def box30328_6_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram187_run0.bind (run row30328Orientation.signs 28 0x763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a571a58675))).map Grid.toRows)
private def box30328_6_gram187_run32 : Option (Grid 12) := box30328_6_gram187_run32Rows.map Grid.ofRows
private theorem box30328_6_gram187_run32_eq : (box30328_6_gram187_run0.bind (run row30328Orientation.signs 28 0x763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a571a58675)) = box30328_6_gram187_run32 := by decide +kernel

private theorem box30328_6_gram187_run : box30328_6_gram185_right.bind (run row30328Orientation.signs 60 0x763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a571a58675b27587656572a372a17231726072b052b27172a0637032707130721063b8b37672b5a0b571a5b0a58675a073a17231726072b2a072a063703270713065203120) = box30328_6_gram187_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a571a58675b27587656572a372a17231726072b052b27172a0637032707130721063b8b37672b5a0b571a5b0a58675a073a17231726072b2a072a063703270713065203120 box30328_6_gram187_run0_eq (box30328_6_gram187_run32_eq)

def box30328_6_gram187 : Tree 12 := .close 60 0x763063b860b880b6b3a58073607386536572a3726072b052b271b07172a0637032707130531063b853a7b376a2b572b5a0b5b1a571a58675b27587656572a372a17231726072b052b27172a0637032707130721063b8b37672b5a0b571a5b0a58675a073a17231726072b2a072a063703270713065203120
private theorem box30328_6_gram187_checked : box30328_6_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram185_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram187_run (by decide +kernel)

def box30328_6_gram185 : Tree 12 := .split 22 0x72b5a0b56072b2a0b052b2a0a0b5b0a5b052b2a0a0b5b0a563723270721072b5a0b571a5a152b052b2512150 0 7 (99188796756201) box30328_6_gram186 box30328_6_gram187
private theorem box30328_6_gram185_checked : box30328_6_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram183_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram185_run box30328_6_gram185_left_eq box30328_6_gram185_right_eq box30328_6_gram186_checked box30328_6_gram187_checked

def box30328_6_gram183 : Tree 12 := .split 6 0x807372a0b3a787b5a0b5ba75 0 5 (169783538127252) box30328_6_gram184 box30328_6_gram185
private theorem box30328_6_gram183_checked : box30328_6_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram179_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram183_run box30328_6_gram183_left_eq box30328_6_gram183_right_eq box30328_6_gram184_checked box30328_6_gram185_checked

def box30328_6_gram179 : Tree 12 := .split 1 0xa073 5 7 (-137124678549732) box30328_6_gram180 box30328_6_gram183
private theorem box30328_6_gram179_checked : box30328_6_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram175_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram179_run box30328_6_gram179_left_eq box30328_6_gram179_right_eq box30328_6_gram180_checked box30328_6_gram183_checked

def box30328_6_gram175 : Tree 12 := .split 3 0xa152b2512150 0 7 (87423006527693) box30328_6_gram176 box30328_6_gram179
theorem box30328_6_gram175_checked : box30328_6_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram174_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram175_run box30328_6_gram175_left_eq box30328_6_gram175_right_eq box30328_6_gram176_checked box30328_6_gram179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
