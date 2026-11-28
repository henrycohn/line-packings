module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box03.Bounds

/-! # Gram checks for row 6980 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram7_left.bind (run row6980Orientation.signs 1 0x5163))).map Grid.toRows)
private def box6980_3_gram8_run0 : Option (Grid 12) := box6980_3_gram8_run0Rows.map Grid.ofRows
private theorem box6980_3_gram8_run0_eq : (box6980_3_gram7_left.bind (run row6980Orientation.signs 1 0x5163)) = box6980_3_gram8_run0 := by decide +kernel

private theorem box6980_3_gram8_run : box6980_3_gram7_left.bind (run row6980Orientation.signs 1 0x5163) = box6980_3_gram8_run0 :=
  box6980_3_gram8_run0_eq

private def box6980_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram8_run0 0 0 3 4 (63937605559042) false).map Grid.toRows)
private def box6980_3_gram8_left : Option (Grid 12) := box6980_3_gram8_leftRows.map Grid.ofRows
private theorem box6980_3_gram8_left_eq : splitChild? row6980Orientation.signs box6980_3_gram8_run0 0 0 3 4 (63937605559042) false = box6980_3_gram8_left := by decide +kernel

private def box6980_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram8_run0 0 0 3 4 (63937605559042) true).map Grid.toRows)
private def box6980_3_gram8_right : Option (Grid 12) := box6980_3_gram8_rightRows.map Grid.ofRows
private theorem box6980_3_gram8_right_eq : splitChild? row6980Orientation.signs box6980_3_gram8_run0 0 0 3 4 (63937605559042) true = box6980_3_gram8_right := by decide +kernel

private def box6980_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram8_left.bind (run row6980Orientation.signs 3 0xa17464314031))).map Grid.toRows)
private def box6980_3_gram9_run0 : Option (Grid 12) := box6980_3_gram9_run0Rows.map Grid.ofRows
private theorem box6980_3_gram9_run0_eq : (box6980_3_gram8_left.bind (run row6980Orientation.signs 3 0xa17464314031)) = box6980_3_gram9_run0 := by decide +kernel

private theorem box6980_3_gram9_run : box6980_3_gram8_left.bind (run row6980Orientation.signs 3 0xa17464314031) = box6980_3_gram9_run0 :=
  box6980_3_gram9_run0_eq

private def box6980_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram9_run0 0 0 1 5 (-9622865011944) false).map Grid.toRows)
private def box6980_3_gram9_left : Option (Grid 12) := box6980_3_gram9_leftRows.map Grid.ofRows
private theorem box6980_3_gram9_left_eq : splitChild? row6980Orientation.signs box6980_3_gram9_run0 0 0 1 5 (-9622865011944) false = box6980_3_gram9_left := by decide +kernel

private def box6980_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram9_run0 0 0 1 5 (-9622865011944) true).map Grid.toRows)
private def box6980_3_gram9_right : Option (Grid 12) := box6980_3_gram9_rightRows.map Grid.ofRows
private theorem box6980_3_gram9_right_eq : splitChild? row6980Orientation.signs box6980_3_gram9_run0 0 0 1 5 (-9622865011944) true = box6980_3_gram9_right := by decide +kernel

private def box6980_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram9_left.bind (run row6980Orientation.signs 7 0x7251827021707063536176517251))).map Grid.toRows)
private def box6980_3_gram10_run0 : Option (Grid 12) := box6980_3_gram10_run0Rows.map Grid.ofRows
private theorem box6980_3_gram10_run0_eq : (box6980_3_gram9_left.bind (run row6980Orientation.signs 7 0x7251827021707063536176517251)) = box6980_3_gram10_run0 := by decide +kernel

private theorem box6980_3_gram10_run : box6980_3_gram9_left.bind (run row6980Orientation.signs 7 0x7251827021707063536176517251) = box6980_3_gram10_run0 :=
  box6980_3_gram10_run0_eq

private def box6980_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram10_run0 0 0 3 5 (-108493971526292) false).map Grid.toRows)
private def box6980_3_gram10_left : Option (Grid 12) := box6980_3_gram10_leftRows.map Grid.ofRows
private theorem box6980_3_gram10_left_eq : splitChild? row6980Orientation.signs box6980_3_gram10_run0 0 0 3 5 (-108493971526292) false = box6980_3_gram10_left := by decide +kernel

private def box6980_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram10_run0 0 0 3 5 (-108493971526292) true).map Grid.toRows)
private def box6980_3_gram10_right : Option (Grid 12) := box6980_3_gram10_rightRows.map Grid.ofRows
private theorem box6980_3_gram10_right_eq : splitChild? row6980Orientation.signs box6980_3_gram10_run0 0 0 3 5 (-108493971526292) true = box6980_3_gram10_right := by decide +kernel

private def box6980_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram10_left.bind (run row6980Orientation.signs 6 0x618586735163875361536531))).map Grid.toRows)
private def box6980_3_gram11_run0 : Option (Grid 12) := box6980_3_gram11_run0Rows.map Grid.ofRows
private theorem box6980_3_gram11_run0_eq : (box6980_3_gram10_left.bind (run row6980Orientation.signs 6 0x618586735163875361536531)) = box6980_3_gram11_run0 := by decide +kernel

private theorem box6980_3_gram11_run : box6980_3_gram10_left.bind (run row6980Orientation.signs 6 0x618586735163875361536531) = box6980_3_gram11_run0 :=
  box6980_3_gram11_run0_eq

def box6980_3_gram11 : Tree 12 := .close 6 0x618586735163875361536531
private theorem box6980_3_gram11_checked : box6980_3_gram11.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box6980_3_gram11_run (by decide +kernel)

private def box6980_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram10_right.bind (run row6980Orientation.signs 8 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261a6517651725165217421a27021704230421070636153a571a07132617651725180312170928681757183518387536153))).map Grid.toRows)
private def box6980_3_gram12_run0 : Option (Grid 12) := box6980_3_gram12_run0Rows.map Grid.ofRows
private theorem box6980_3_gram12_run0_eq : (box6980_3_gram10_right.bind (run row6980Orientation.signs 8 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261a6517651725165217421a27021704230421070636153a571a07132617651725180312170928681757183518387536153)) = box6980_3_gram12_run0 := by decide +kernel

private def box6980_3_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram12_run0.bind (run row6980Orientation.signs 8 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261a6517651725165217421a27021704230421070636153a571a071326176517251))).map Grid.toRows)
private def box6980_3_gram12_run8 : Option (Grid 12) := box6980_3_gram12_run8Rows.map Grid.ofRows
private theorem box6980_3_gram12_run8_eq : (box6980_3_gram12_run0.bind (run row6980Orientation.signs 8 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261a6517651725165217421a27021704230421070636153a571a071326176517251)) = box6980_3_gram12_run8 := by decide +kernel

private def box6980_3_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram12_run8.bind (run row6980Orientation.signs 8 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261a6517651725165217421a27021704230))).map Grid.toRows)
private def box6980_3_gram12_run16 : Option (Grid 12) := box6980_3_gram12_run16Rows.map Grid.ofRows
private theorem box6980_3_gram12_run16_eq : (box6980_3_gram12_run8.bind (run row6980Orientation.signs 8 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261a6517651725165217421a27021704230)) = box6980_3_gram12_run16 := by decide +kernel

private def box6980_3_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram12_run16.bind (run row6980Orientation.signs 8 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261))).map Grid.toRows)
private def box6980_3_gram12_run24 : Option (Grid 12) := box6980_3_gram12_run24Rows.map Grid.ofRows
private theorem box6980_3_gram12_run24_eq : (box6980_3_gram12_run16.bind (run row6980Orientation.signs 8 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261)) = box6980_3_gram12_run24 := by decide +kernel

private def box6980_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram12_run24.bind (run row6980Orientation.signs 8 0xa2b6b286a571326172517621652174218270217042307251))).map Grid.toRows)
private def box6980_3_gram12_run32 : Option (Grid 12) := box6980_3_gram12_run32Rows.map Grid.ofRows
private theorem box6980_3_gram12_run32_eq : (box6980_3_gram12_run24.bind (run row6980Orientation.signs 8 0xa2b6b286a571326172517621652174218270217042307251)) = box6980_3_gram12_run32 := by decide +kernel

private def box6980_3_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram12_run32.bind (run row6980Orientation.signs 4 0xa2b6b286a5713261))).map Grid.toRows)
private def box6980_3_gram12_run40 : Option (Grid 12) := box6980_3_gram12_run40Rows.map Grid.ofRows
private theorem box6980_3_gram12_run40_eq : (box6980_3_gram12_run32.bind (run row6980Orientation.signs 4 0xa2b6b286a5713261)) = box6980_3_gram12_run40 := by decide +kernel

private theorem box6980_3_gram12_run : box6980_3_gram10_right.bind (run row6980Orientation.signs 44 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261a6517651725165217421a27021704230421070636153a571a07132617651725180312170928681757183518387536153) = box6980_3_gram12_run40 :=
  run_from_eq row6980Orientation.signs 8 36 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261a6517651725165217421a27021704230421070636153a571a07132617651725180312170928681757183518387536153 box6980_3_gram12_run0_eq (run_from_eq row6980Orientation.signs 8 28 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261a6517651725165217421a27021704230421070636153a571a071326176517251 box6980_3_gram12_run8_eq (run_from_eq row6980Orientation.signs 8 20 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261a6517651725165217421a27021704230 box6980_3_gram12_run16_eq (run_from_eq row6980Orientation.signs 8 12 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261 box6980_3_gram12_run24_eq (run_from_eq row6980Orientation.signs 8 4 0xa2b6b286a571326172517621652174218270217042307251 box6980_3_gram12_run32_eq (box6980_3_gram12_run40_eq)))))

private def box6980_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram12_run40 0 0 3 4 (40382935357842) false).map Grid.toRows)
private def box6980_3_gram12_left : Option (Grid 12) := box6980_3_gram12_leftRows.map Grid.ofRows
private theorem box6980_3_gram12_left_eq : splitChild? row6980Orientation.signs box6980_3_gram12_run40 0 0 3 4 (40382935357842) false = box6980_3_gram12_left := by decide +kernel

private def box6980_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram12_run40 0 0 3 4 (40382935357842) true).map Grid.toRows)
private def box6980_3_gram12_right : Option (Grid 12) := box6980_3_gram12_rightRows.map Grid.ofRows
private theorem box6980_3_gram12_right_eq : splitChild? row6980Orientation.signs box6980_3_gram12_run40 0 0 3 4 (40382935357842) true = box6980_3_gram12_right := by decide +kernel

private def box6980_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram12_left.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571a271a071a651a87042a7a2b6a174a87374a2a372a172a072a571a271a071a651423042a7a2b6a174a172a65174314031))).map Grid.toRows)
private def box6980_3_gram13_run0 : Option (Grid 12) := box6980_3_gram13_run0Rows.map Grid.ofRows
private theorem box6980_3_gram13_run0_eq : (box6980_3_gram12_left.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571a271a071a651a87042a7a2b6a174a87374a2a372a172a072a571a271a071a651423042a7a2b6a174a172a65174314031)) = box6980_3_gram13_run0 := by decide +kernel

private def box6980_3_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run0.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571a271a071a651a87042a7a2b6a174a87374a2a372a172a072a571a271a071a651))).map Grid.toRows)
private def box6980_3_gram13_run8 : Option (Grid 12) := box6980_3_gram13_run8Rows.map Grid.ofRows
private theorem box6980_3_gram13_run8_eq : (box6980_3_gram13_run0.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571a271a071a651a87042a7a2b6a174a87374a2a372a172a072a571a271a071a651)) = box6980_3_gram13_run8 := by decide +kernel

private def box6980_3_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run8.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571a271a071a651a87042a7a2b6a174a873))).map Grid.toRows)
private def box6980_3_gram13_run16 : Option (Grid 12) := box6980_3_gram13_run16Rows.map Grid.ofRows
private theorem box6980_3_gram13_run16_eq : (box6980_3_gram13_run8.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571a271a071a651a87042a7a2b6a174a873)) = box6980_3_gram13_run16 := by decide +kernel

private def box6980_3_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run16.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571))).map Grid.toRows)
private def box6980_3_gram13_run24 : Option (Grid 12) := box6980_3_gram13_run24Rows.map Grid.ofRows
private theorem box6980_3_gram13_run24_eq : (box6980_3_gram13_run16.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571)) = box6980_3_gram13_run24 := by decide +kernel

private def box6980_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run24.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071))).map Grid.toRows)
private def box6980_3_gram13_run32 : Option (Grid 12) := box6980_3_gram13_run32Rows.map Grid.ofRows
private theorem box6980_3_gram13_run32_eq : (box6980_3_gram13_run24.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071)) = box6980_3_gram13_run32 := by decide +kernel

private def box6980_3_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run32.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a651))).map Grid.toRows)
private def box6980_3_gram13_run40 : Option (Grid 12) := box6980_3_gram13_run40Rows.map Grid.ofRows
private theorem box6980_3_gram13_run40_eq : (box6980_3_gram13_run32.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a651)) = box6980_3_gram13_run40 := by decide +kernel

private def box6980_3_gram13_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run40.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a651))).map Grid.toRows)
private def box6980_3_gram13_run48 : Option (Grid 12) := box6980_3_gram13_run48Rows.map Grid.ofRows
private theorem box6980_3_gram13_run48_eq : (box6980_3_gram13_run40.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a651)) = box6980_3_gram13_run48 := by decide +kernel

private def box6980_3_gram13_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run48.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271))).map Grid.toRows)
private def box6980_3_gram13_run56 : Option (Grid 12) := box6980_3_gram13_run56Rows.map Grid.ofRows
private theorem box6980_3_gram13_run56_eq : (box6980_3_gram13_run48.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271)) = box6980_3_gram13_run56 := by decide +kernel

private def box6980_3_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run56.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651))).map Grid.toRows)
private def box6980_3_gram13_run64 : Option (Grid 12) := box6980_3_gram13_run64Rows.map Grid.ofRows
private theorem box6980_3_gram13_run64_eq : (box6980_3_gram13_run56.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651)) = box6980_3_gram13_run64 := by decide +kernel

private def box6980_3_gram13_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run64.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a651))).map Grid.toRows)
private def box6980_3_gram13_run72 : Option (Grid 12) := box6980_3_gram13_run72Rows.map Grid.ofRows
private theorem box6980_3_gram13_run72_eq : (box6980_3_gram13_run64.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a651)) = box6980_3_gram13_run72 := by decide +kernel

private def box6980_3_gram13_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run72.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7))).map Grid.toRows)
private def box6980_3_gram13_run80 : Option (Grid 12) := box6980_3_gram13_run80Rows.map Grid.ofRows
private theorem box6980_3_gram13_run80_eq : (box6980_3_gram13_run72.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7)) = box6980_3_gram13_run80 := by decide +kernel

private def box6980_3_gram13_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run80.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6))).map Grid.toRows)
private def box6980_3_gram13_run88 : Option (Grid 12) := box6980_3_gram13_run88Rows.map Grid.ofRows
private theorem box6980_3_gram13_run88_eq : (box6980_3_gram13_run80.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6)) = box6980_3_gram13_run88 := by decide +kernel

private def box6980_3_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run88.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2))).map Grid.toRows)
private def box6980_3_gram13_run96 : Option (Grid 12) := box6980_3_gram13_run96Rows.map Grid.ofRows
private theorem box6980_3_gram13_run96_eq : (box6980_3_gram13_run88.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2)) = box6980_3_gram13_run96 := by decide +kernel

private def box6980_3_gram13_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run96.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571))).map Grid.toRows)
private def box6980_3_gram13_run104 : Option (Grid 12) := box6980_3_gram13_run104Rows.map Grid.ofRows
private theorem box6980_3_gram13_run104_eq : (box6980_3_gram13_run96.bind (run row6980Orientation.signs 8 0x42a7a2b6b7a6b1a4a174b16374a2a172a571)) = box6980_3_gram13_run104 := by decide +kernel

private def box6980_3_gram13_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_run104.bind (run row6980Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box6980_3_gram13_run112 : Option (Grid 12) := box6980_3_gram13_run112Rows.map Grid.ofRows
private theorem box6980_3_gram13_run112_eq : (box6980_3_gram13_run104.bind (run row6980Orientation.signs 1 0x42a7)) = box6980_3_gram13_run112 := by decide +kernel

private theorem box6980_3_gram13_run : box6980_3_gram12_left.bind (run row6980Orientation.signs 113 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571a271a071a651a87042a7a2b6a174a87374a2a372a172a072a571a271a071a651423042a7a2b6a174a172a65174314031) = box6980_3_gram13_run112 :=
  run_from_eq row6980Orientation.signs 8 105 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571a271a071a651a87042a7a2b6a174a87374a2a372a172a072a571a271a071a651423042a7a2b6a174a172a65174314031 box6980_3_gram13_run0_eq (run_from_eq row6980Orientation.signs 8 97 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571a271a071a651a87042a7a2b6a174a87374a2a372a172a072a571a271a071a651 box6980_3_gram13_run8_eq (run_from_eq row6980Orientation.signs 8 89 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571a271a071a651a87042a7a2b6a174a873 box6980_3_gram13_run16_eq (run_from_eq row6980Orientation.signs 8 81 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571 box6980_3_gram13_run24_eq (run_from_eq row6980Orientation.signs 8 73 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071 box6980_3_gram13_run32_eq (run_from_eq row6980Orientation.signs 8 65 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a651 box6980_3_gram13_run40_eq (run_from_eq row6980Orientation.signs 8 57 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a651 box6980_3_gram13_run48_eq (run_from_eq row6980Orientation.signs 8 49 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271 box6980_3_gram13_run56_eq (run_from_eq row6980Orientation.signs 8 41 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651 box6980_3_gram13_run64_eq (run_from_eq row6980Orientation.signs 8 33 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a651 box6980_3_gram13_run72_eq (run_from_eq row6980Orientation.signs 8 25 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7 box6980_3_gram13_run80_eq (run_from_eq row6980Orientation.signs 8 17 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6 box6980_3_gram13_run88_eq (run_from_eq row6980Orientation.signs 8 9 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2 box6980_3_gram13_run96_eq (run_from_eq row6980Orientation.signs 8 1 0x42a7a2b6b7a6b1a4a174b16374a2a172a571 box6980_3_gram13_run104_eq (box6980_3_gram13_run112_eq))))))))))))))

private def box6980_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram13_run112 0 0 1 5 (-24190626678974) false).map Grid.toRows)
private def box6980_3_gram13_left : Option (Grid 12) := box6980_3_gram13_leftRows.map Grid.ofRows
private theorem box6980_3_gram13_left_eq : splitChild? row6980Orientation.signs box6980_3_gram13_run112 0 0 1 5 (-24190626678974) false = box6980_3_gram13_left := by decide +kernel

private def box6980_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram13_run112 0 0 1 5 (-24190626678974) true).map Grid.toRows)
private def box6980_3_gram13_right : Option (Grid 12) := box6980_3_gram13_rightRows.map Grid.ofRows
private theorem box6980_3_gram13_right_eq : splitChild? row6980Orientation.signs box6980_3_gram13_run112 0 0 1 5 (-24190626678974) true = box6980_3_gram13_right := by decide +kernel

private def box6980_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_left.bind (run row6980Orientation.signs 8 0x51835381518661858175867376516521))).map Grid.toRows)
private def box6980_3_gram14_run0 : Option (Grid 12) := box6980_3_gram14_run0Rows.map Grid.ofRows
private theorem box6980_3_gram14_run0_eq : (box6980_3_gram13_left.bind (run row6980Orientation.signs 8 0x51835381518661858175867376516521)) = box6980_3_gram14_run0 := by decide +kernel

private theorem box6980_3_gram14_run : box6980_3_gram13_left.bind (run row6980Orientation.signs 8 0x51835381518661858175867376516521) = box6980_3_gram14_run0 :=
  box6980_3_gram14_run0_eq

def box6980_3_gram14 : Tree 12 := .close 8 0x51835381518661858175867376516521
private theorem box6980_3_gram14_checked : box6980_3_gram14.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box6980_3_gram14_run (by decide +kernel)

private def box6980_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram13_right.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b6a16571a4a1545473706374a2a172a5715471b271a2714271a6517651725154316521))).map Grid.toRows)
private def box6980_3_gram15_run0 : Option (Grid 12) := box6980_3_gram15_run0Rows.map Grid.ofRows
private theorem box6980_3_gram15_run0_eq : (box6980_3_gram13_right.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b6a16571a4a1545473706374a2a172a5715471b271a2714271a6517651725154316521)) = box6980_3_gram15_run0 := by decide +kernel

private def box6980_3_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram15_run0.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b6a16571a4a1545473706374a2a172a5715471))).map Grid.toRows)
private def box6980_3_gram15_run8 : Option (Grid 12) := box6980_3_gram15_run8Rows.map Grid.ofRows
private theorem box6980_3_gram15_run8_eq : (box6980_3_gram15_run0.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b6a16571a4a1545473706374a2a172a5715471)) = box6980_3_gram15_run8 := by decide +kernel

private def box6980_3_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram15_run8.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b6a165))).map Grid.toRows)
private def box6980_3_gram15_run16 : Option (Grid 12) := box6980_3_gram15_run16Rows.map Grid.ofRows
private theorem box6980_3_gram15_run16_eq : (box6980_3_gram15_run8.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b6a165)) = box6980_3_gram15_run16 := by decide +kernel

private def box6980_3_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram15_run16.bind (run row6980Orientation.signs 3 0xa152a142a571))).map Grid.toRows)
private def box6980_3_gram15_run24 : Option (Grid 12) := box6980_3_gram15_run24Rows.map Grid.ofRows
private theorem box6980_3_gram15_run24_eq : (box6980_3_gram15_run16.bind (run row6980Orientation.signs 3 0xa152a142a571)) = box6980_3_gram15_run24 := by decide +kernel

private theorem box6980_3_gram15_run : box6980_3_gram13_right.bind (run row6980Orientation.signs 27 0xa152a142a571a27142717251a241217042a7a2b6a16571a4a1545473706374a2a172a5715471b271a2714271a6517651725154316521) = box6980_3_gram15_run24 :=
  run_from_eq row6980Orientation.signs 8 19 0xa152a142a571a27142717251a241217042a7a2b6a16571a4a1545473706374a2a172a5715471b271a2714271a6517651725154316521 box6980_3_gram15_run0_eq (run_from_eq row6980Orientation.signs 8 11 0xa152a142a571a27142717251a241217042a7a2b6a16571a4a1545473706374a2a172a5715471 box6980_3_gram15_run8_eq (run_from_eq row6980Orientation.signs 8 3 0xa152a142a571a27142717251a241217042a7a2b6a165 box6980_3_gram15_run16_eq (box6980_3_gram15_run24_eq)))

def box6980_3_gram15 : Tree 12 := .close 27 0xa152a142a571a27142717251a241217042a7a2b6a16571a4a1545473706374a2a172a5715471b271a2714271a6517651725154316521
private theorem box6980_3_gram15_checked : box6980_3_gram15.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box6980_3_gram15_run (by decide +kernel)

def box6980_3_gram13 : Tree 12 := .split 113 0x42a7a2b6b7a6b1a4a174b16374a2a172a571a2714271a65142a7a2b6b3a6a17474a2a372a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a2714271a65142a7a2b6a17474a2a172a571a271a651427042a7a2b6a17474a2a172a571a271a651427042a7a2b6a174a172a571a65174a0a2b6a086a174a172a571a071a65174a0a870a2b6a086a174a172a571a071a65174a0a870a2b6a086a17474a2a571a271a071a651a87042a7a2b6a174a87374a2a372a172a072a571a271a071a651423042a7a2b6a174a172a65174314031 1 5 (-24190626678974) box6980_3_gram14 box6980_3_gram15
private theorem box6980_3_gram13_checked : box6980_3_gram13.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box6980_3_gram13_run box6980_3_gram13_left_eq box6980_3_gram13_right_eq box6980_3_gram14_checked box6980_3_gram15_checked

private def box6980_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram12_right.bind (run row6980Orientation.signs 8 0x432042983285829492439241324042304298938484314031))).map Grid.toRows)
private def box6980_3_gram16_run0 : Option (Grid 12) := box6980_3_gram16_run0Rows.map Grid.ofRows
private theorem box6980_3_gram16_run0_eq : (box6980_3_gram12_right.bind (run row6980Orientation.signs 8 0x432042983285829492439241324042304298938484314031)) = box6980_3_gram16_run0 := by decide +kernel

private def box6980_3_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram16_run0.bind (run row6980Orientation.signs 4 0x4320429832858294))).map Grid.toRows)
private def box6980_3_gram16_run8 : Option (Grid 12) := box6980_3_gram16_run8Rows.map Grid.ofRows
private theorem box6980_3_gram16_run8_eq : (box6980_3_gram16_run0.bind (run row6980Orientation.signs 4 0x4320429832858294)) = box6980_3_gram16_run8 := by decide +kernel

private theorem box6980_3_gram16_run : box6980_3_gram12_right.bind (run row6980Orientation.signs 12 0x432042983285829492439241324042304298938484314031) = box6980_3_gram16_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x432042983285829492439241324042304298938484314031 box6980_3_gram16_run0_eq (box6980_3_gram16_run8_eq)

def box6980_3_gram16 : Tree 12 := .close 12 0x432042983285829492439241324042304298938484314031
private theorem box6980_3_gram16_checked : box6980_3_gram16.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box6980_3_gram16_run (by decide +kernel)

def box6980_3_gram12 : Tree 12 := .split 44 0xa2b6b286a5713261725176216521742182702170423072512170a3768265a1746083867370633261a6517651725165217421a27021704230421070636153a571a07132617651725180312170928681757183518387536153 3 4 (40382935357842) box6980_3_gram13 box6980_3_gram16
private theorem box6980_3_gram12_checked : box6980_3_gram12.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box6980_3_gram12_run box6980_3_gram12_left_eq box6980_3_gram12_right_eq box6980_3_gram13_checked box6980_3_gram16_checked

def box6980_3_gram10 : Tree 12 := .split 7 0x7251827021707063536176517251 3 5 (-108493971526292) box6980_3_gram11 box6980_3_gram12
private theorem box6980_3_gram10_checked : box6980_3_gram10.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box6980_3_gram10_run box6980_3_gram10_left_eq box6980_3_gram10_right_eq box6980_3_gram11_checked box6980_3_gram12_checked

private def box6980_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram9_right.bind (run row6980Orientation.signs 8 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a2517251a2702170421071837063875361535072b152a571a0715361765172512170b5867183706387536153536176517251))).map Grid.toRows)
private def box6980_3_gram17_run0 : Option (Grid 12) := box6980_3_gram17_run0Rows.map Grid.ofRows
private theorem box6980_3_gram17_run0_eq : (box6980_3_gram9_right.bind (run row6980Orientation.signs 8 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a2517251a2702170421071837063875361535072b152a571a0715361765172512170b5867183706387536153536176517251)) = box6980_3_gram17_run0 := by decide +kernel

private def box6980_3_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram17_run0.bind (run row6980Orientation.signs 8 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a2517251a2702170421071837063875361535072b152a571a0715361765172512170))).map Grid.toRows)
private def box6980_3_gram17_run8 : Option (Grid 12) := box6980_3_gram17_run8Rows.map Grid.ofRows
private theorem box6980_3_gram17_run8_eq : (box6980_3_gram17_run0.bind (run row6980Orientation.signs 8 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a2517251a2702170421071837063875361535072b152a571a0715361765172512170)) = box6980_3_gram17_run8 := by decide +kernel

private def box6980_3_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram17_run8.bind (run row6980Orientation.signs 8 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a2517251a270217042107183706387536153))).map Grid.toRows)
private def box6980_3_gram17_run16 : Option (Grid 12) := box6980_3_gram17_run16Rows.map Grid.ofRows
private theorem box6980_3_gram17_run16_eq : (box6980_3_gram17_run8.bind (run row6980Orientation.signs 8 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a2517251a270217042107183706387536153)) = box6980_3_gram17_run16 := by decide +kernel

private def box6980_3_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram17_run16.bind (run row6980Orientation.signs 8 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a251))).map Grid.toRows)
private def box6980_3_gram17_run24 : Option (Grid 12) := box6980_3_gram17_run24Rows.map Grid.ofRows
private theorem box6980_3_gram17_run24_eq : (box6980_3_gram17_run16.bind (run row6980Orientation.signs 8 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a251)) = box6980_3_gram17_run24 := by decide +kernel

private def box6980_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram17_run24.bind (run row6980Orientation.signs 8 0xa172a072a870a2b6a651a5712170b286b1658165a174b5627251605165217421827021704230))).map Grid.toRows)
private def box6980_3_gram17_run32 : Option (Grid 12) := box6980_3_gram17_run32Rows.map Grid.ofRows
private theorem box6980_3_gram17_run32_eq : (box6980_3_gram17_run24.bind (run row6980Orientation.signs 8 0xa172a072a870a2b6a651a5712170b286b1658165a174b5627251605165217421827021704230)) = box6980_3_gram17_run32 := by decide +kernel

private def box6980_3_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram17_run32.bind (run row6980Orientation.signs 8 0xa172a072a870a2b6a651a5712170b286b1658165a174))).map Grid.toRows)
private def box6980_3_gram17_run40 : Option (Grid 12) := box6980_3_gram17_run40Rows.map Grid.ofRows
private theorem box6980_3_gram17_run40_eq : (box6980_3_gram17_run32.bind (run row6980Orientation.signs 8 0xa172a072a870a2b6a651a5712170b286b1658165a174)) = box6980_3_gram17_run40 := by decide +kernel

private def box6980_3_gram17_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram17_run40.bind (run row6980Orientation.signs 3 0xa172a072a870))).map Grid.toRows)
private def box6980_3_gram17_run48 : Option (Grid 12) := box6980_3_gram17_run48Rows.map Grid.ofRows
private theorem box6980_3_gram17_run48_eq : (box6980_3_gram17_run40.bind (run row6980Orientation.signs 3 0xa172a072a870)) = box6980_3_gram17_run48 := by decide +kernel

private theorem box6980_3_gram17_run : box6980_3_gram9_right.bind (run row6980Orientation.signs 51 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a2517251a2702170421071837063875361535072b152a571a0715361765172512170b5867183706387536153536176517251) = box6980_3_gram17_run48 :=
  run_from_eq row6980Orientation.signs 8 43 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a2517251a2702170421071837063875361535072b152a571a0715361765172512170b5867183706387536153536176517251 box6980_3_gram17_run0_eq (run_from_eq row6980Orientation.signs 8 35 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a2517251a2702170421071837063875361535072b152a571a0715361765172512170 box6980_3_gram17_run8_eq (run_from_eq row6980Orientation.signs 8 27 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a2517251a270217042107183706387536153 box6980_3_gram17_run16_eq (run_from_eq row6980Orientation.signs 8 19 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a251 box6980_3_gram17_run24_eq (run_from_eq row6980Orientation.signs 8 11 0xa172a072a870a2b6a651a5712170b286b1658165a174b5627251605165217421827021704230 box6980_3_gram17_run32_eq (run_from_eq row6980Orientation.signs 8 3 0xa172a072a870a2b6a651a5712170b286b1658165a174 box6980_3_gram17_run40_eq (box6980_3_gram17_run48_eq))))))

private def box6980_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram17_run48 0 0 3 4 (40382935357842) false).map Grid.toRows)
private def box6980_3_gram17_left : Option (Grid 12) := box6980_3_gram17_leftRows.map Grid.ofRows
private theorem box6980_3_gram17_left_eq : splitChild? row6980Orientation.signs box6980_3_gram17_run48 0 0 3 4 (40382935357842) false = box6980_3_gram17_left := by decide +kernel

private def box6980_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram17_run48 0 0 3 4 (40382935357842) true).map Grid.toRows)
private def box6980_3_gram17_right : Option (Grid 12) := box6980_3_gram17_rightRows.map Grid.ofRows
private theorem box6980_3_gram17_right_eq : splitChild? row6980Orientation.signs box6980_3_gram17_run48 0 0 3 4 (40382935357842) true = box6980_3_gram17_right := by decide +kernel

private def box6980_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram17_left.bind (run row6980Orientation.signs 8 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271a65142a7a2b6b1a4a17474a2a172b2a1a571a271a65142a7a2b6a174b2a1a571a271a65174214230b1a4a17474314031))).map Grid.toRows)
private def box6980_3_gram18_run0 : Option (Grid 12) := box6980_3_gram18_run0Rows.map Grid.ofRows
private theorem box6980_3_gram18_run0_eq : (box6980_3_gram17_left.bind (run row6980Orientation.signs 8 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271a65142a7a2b6b1a4a17474a2a172b2a1a571a271a65142a7a2b6a174b2a1a571a271a65174214230b1a4a17474314031)) = box6980_3_gram18_run0 := by decide +kernel

private def box6980_3_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram18_run0.bind (run row6980Orientation.signs 8 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271a65142a7a2b6b1a4a17474a2a172b2a1a571a271a65142a7a2b6a174b2a1a571))).map Grid.toRows)
private def box6980_3_gram18_run8 : Option (Grid 12) := box6980_3_gram18_run8Rows.map Grid.ofRows
private theorem box6980_3_gram18_run8_eq : (box6980_3_gram18_run0.bind (run row6980Orientation.signs 8 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271a65142a7a2b6b1a4a17474a2a172b2a1a571a271a65142a7a2b6a174b2a1a571)) = box6980_3_gram18_run8 := by decide +kernel

private def box6980_3_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram18_run8.bind (run row6980Orientation.signs 8 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271a65142a7a2b6b1a4a17474a2a172b2a1))).map Grid.toRows)
private def box6980_3_gram18_run16 : Option (Grid 12) := box6980_3_gram18_run16Rows.map Grid.ofRows
private theorem box6980_3_gram18_run16_eq : (box6980_3_gram18_run8.bind (run row6980Orientation.signs 8 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271a65142a7a2b6b1a4a17474a2a172b2a1)) = box6980_3_gram18_run16 := by decide +kernel

private def box6980_3_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram18_run16.bind (run row6980Orientation.signs 8 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271))).map Grid.toRows)
private def box6980_3_gram18_run24 : Option (Grid 12) := box6980_3_gram18_run24Rows.map Grid.ofRows
private theorem box6980_3_gram18_run24_eq : (box6980_3_gram18_run16.bind (run row6980Orientation.signs 8 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271)) = box6980_3_gram18_run24 := by decide +kernel

private def box6980_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram18_run24.bind (run row6980Orientation.signs 6 0xa17474a2a172a271a2417421))).map Grid.toRows)
private def box6980_3_gram18_run32 : Option (Grid 12) := box6980_3_gram18_run32Rows.map Grid.ofRows
private theorem box6980_3_gram18_run32_eq : (box6980_3_gram18_run24.bind (run row6980Orientation.signs 6 0xa17474a2a172a271a2417421)) = box6980_3_gram18_run32 := by decide +kernel

private theorem box6980_3_gram18_run : box6980_3_gram17_left.bind (run row6980Orientation.signs 38 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271a65142a7a2b6b1a4a17474a2a172b2a1a571a271a65142a7a2b6a174b2a1a571a271a65174214230b1a4a17474314031) = box6980_3_gram18_run32 :=
  run_from_eq row6980Orientation.signs 8 30 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271a65142a7a2b6b1a4a17474a2a172b2a1a571a271a65142a7a2b6a174b2a1a571a271a65174214230b1a4a17474314031 box6980_3_gram18_run0_eq (run_from_eq row6980Orientation.signs 8 22 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271a65142a7a2b6b1a4a17474a2a172b2a1a571a271a65142a7a2b6a174b2a1a571 box6980_3_gram18_run8_eq (run_from_eq row6980Orientation.signs 8 14 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271a65142a7a2b6b1a4a17474a2a172b2a1 box6980_3_gram18_run16_eq (run_from_eq row6980Orientation.signs 8 6 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271 box6980_3_gram18_run24_eq (box6980_3_gram18_run32_eq))))

def box6980_3_gram18 : Tree 12 := .close 38 0xa17474a2a172a271a2417421427042a7a2b6a17474a2a172b2a1a271a65142a7a2b6b1a4a17474a2a172b2a1a571a271a65142a7a2b6a174b2a1a571a271a65174214230b1a4a17474314031
private theorem box6980_3_gram18_checked : box6980_3_gram18.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box6980_3_gram18_run (by decide +kernel)

private def box6980_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram17_right.bind (run row6980Orientation.signs 8 0x21b6b1a4a174a172b2a1a271b45174a0b470a2b6a086b1a4a174b062a071b461a65154315421a84074306430a17474328431423140314230))).map Grid.toRows)
private def box6980_3_gram19_run0 : Option (Grid 12) := box6980_3_gram19_run0Rows.map Grid.ofRows
private theorem box6980_3_gram19_run0_eq : (box6980_3_gram17_right.bind (run row6980Orientation.signs 8 0x21b6b1a4a174a172b2a1a271b45174a0b470a2b6a086b1a4a174b062a071b461a65154315421a84074306430a17474328431423140314230)) = box6980_3_gram19_run0 := by decide +kernel

private def box6980_3_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram19_run0.bind (run row6980Orientation.signs 8 0x21b6b1a4a174a172b2a1a271b45174a0b470a2b6a086b1a4a174b062a071b461a65154315421a840))).map Grid.toRows)
private def box6980_3_gram19_run8 : Option (Grid 12) := box6980_3_gram19_run8Rows.map Grid.ofRows
private theorem box6980_3_gram19_run8_eq : (box6980_3_gram19_run0.bind (run row6980Orientation.signs 8 0x21b6b1a4a174a172b2a1a271b45174a0b470a2b6a086b1a4a174b062a071b461a65154315421a840)) = box6980_3_gram19_run8 := by decide +kernel

private def box6980_3_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram19_run8.bind (run row6980Orientation.signs 8 0x21b6b1a4a174a172b2a1a271b45174a0b470a2b6a086b1a4))).map Grid.toRows)
private def box6980_3_gram19_run16 : Option (Grid 12) := box6980_3_gram19_run16Rows.map Grid.ofRows
private theorem box6980_3_gram19_run16_eq : (box6980_3_gram19_run8.bind (run row6980Orientation.signs 8 0x21b6b1a4a174a172b2a1a271b45174a0b470a2b6a086b1a4)) = box6980_3_gram19_run16 := by decide +kernel

private def box6980_3_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram19_run16.bind (run row6980Orientation.signs 4 0x21b6b1a4a174a172))).map Grid.toRows)
private def box6980_3_gram19_run24 : Option (Grid 12) := box6980_3_gram19_run24Rows.map Grid.ofRows
private theorem box6980_3_gram19_run24_eq : (box6980_3_gram19_run16.bind (run row6980Orientation.signs 4 0x21b6b1a4a174a172)) = box6980_3_gram19_run24 := by decide +kernel

private theorem box6980_3_gram19_run : box6980_3_gram17_right.bind (run row6980Orientation.signs 28 0x21b6b1a4a174a172b2a1a271b45174a0b470a2b6a086b1a4a174b062a071b461a65154315421a84074306430a17474328431423140314230) = box6980_3_gram19_run24 :=
  run_from_eq row6980Orientation.signs 8 20 0x21b6b1a4a174a172b2a1a271b45174a0b470a2b6a086b1a4a174b062a071b461a65154315421a84074306430a17474328431423140314230 box6980_3_gram19_run0_eq (run_from_eq row6980Orientation.signs 8 12 0x21b6b1a4a174a172b2a1a271b45174a0b470a2b6a086b1a4a174b062a071b461a65154315421a840 box6980_3_gram19_run8_eq (run_from_eq row6980Orientation.signs 8 4 0x21b6b1a4a174a172b2a1a271b45174a0b470a2b6a086b1a4 box6980_3_gram19_run16_eq (box6980_3_gram19_run24_eq)))

def box6980_3_gram19 : Tree 12 := .close 28 0x21b6b1a4a174a172b2a1a271b45174a0b470a2b6a086b1a4a174b062a071b461a65154315421a84074306430a17474328431423140314230
private theorem box6980_3_gram19_checked : box6980_3_gram19.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box6980_3_gram19_run (by decide +kernel)

def box6980_3_gram17 : Tree 12 := .split 51 0xa172a072a870a2b6a651a5712170b286b1658165a174b56272516051652174218270217042307183867370638753536132617651a2517251a2702170421071837063875361535072b152a571a0715361765172512170b5867183706387536153536176517251 3 4 (40382935357842) box6980_3_gram18 box6980_3_gram19
private theorem box6980_3_gram17_checked : box6980_3_gram17.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box6980_3_gram17_run box6980_3_gram17_left_eq box6980_3_gram17_right_eq box6980_3_gram18_checked box6980_3_gram19_checked

def box6980_3_gram9 : Tree 12 := .split 3 0xa17464314031 1 5 (-9622865011944) box6980_3_gram10 box6980_3_gram17
private theorem box6980_3_gram9_checked : box6980_3_gram9.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box6980_3_gram9_run box6980_3_gram9_left_eq box6980_3_gram9_right_eq box6980_3_gram10_checked box6980_3_gram17_checked

private def box6980_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram8_right.bind (run row6980Orientation.signs 4 0x2170421072514031))).map Grid.toRows)
private def box6980_3_gram20_run0 : Option (Grid 12) := box6980_3_gram20_run0Rows.map Grid.ofRows
private theorem box6980_3_gram20_run0_eq : (box6980_3_gram8_right.bind (run row6980Orientation.signs 4 0x2170421072514031)) = box6980_3_gram20_run0 := by decide +kernel

private theorem box6980_3_gram20_run : box6980_3_gram8_right.bind (run row6980Orientation.signs 4 0x2170421072514031) = box6980_3_gram20_run0 :=
  box6980_3_gram20_run0_eq

private def box6980_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram20_run0 0 0 1 5 (-9622865011944) false).map Grid.toRows)
private def box6980_3_gram20_left : Option (Grid 12) := box6980_3_gram20_leftRows.map Grid.ofRows
private theorem box6980_3_gram20_left_eq : splitChild? row6980Orientation.signs box6980_3_gram20_run0 0 0 1 5 (-9622865011944) false = box6980_3_gram20_left := by decide +kernel

private def box6980_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram20_run0 0 0 1 5 (-9622865011944) true).map Grid.toRows)
private def box6980_3_gram20_right : Option (Grid 12) := box6980_3_gram20_rightRows.map Grid.ofRows
private theorem box6980_3_gram20_right_eq : splitChild? row6980Orientation.signs box6980_3_gram20_run0 0 0 1 5 (-9622865011944) true = box6980_3_gram20_right := by decide +kernel

private def box6980_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram20_left.bind (run row6980Orientation.signs 8 0x91839342326132419231423143212170324042988265816593849184725192418431652182702170816586737063765172516521))).map Grid.toRows)
private def box6980_3_gram21_run0 : Option (Grid 12) := box6980_3_gram21_run0Rows.map Grid.ofRows
private theorem box6980_3_gram21_run0_eq : (box6980_3_gram20_left.bind (run row6980Orientation.signs 8 0x91839342326132419231423143212170324042988265816593849184725192418431652182702170816586737063765172516521)) = box6980_3_gram21_run0 := by decide +kernel

private def box6980_3_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram21_run0.bind (run row6980Orientation.signs 8 0x918393423261324192314231432121703240429882658165938491847251924184316521))).map Grid.toRows)
private def box6980_3_gram21_run8 : Option (Grid 12) := box6980_3_gram21_run8Rows.map Grid.ofRows
private theorem box6980_3_gram21_run8_eq : (box6980_3_gram21_run0.bind (run row6980Orientation.signs 8 0x918393423261324192314231432121703240429882658165938491847251924184316521)) = box6980_3_gram21_run8 := by decide +kernel

private def box6980_3_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram21_run8.bind (run row6980Orientation.signs 8 0x9183934232613241923142314321217032404298))).map Grid.toRows)
private def box6980_3_gram21_run16 : Option (Grid 12) := box6980_3_gram21_run16Rows.map Grid.ofRows
private theorem box6980_3_gram21_run16_eq : (box6980_3_gram21_run8.bind (run row6980Orientation.signs 8 0x9183934232613241923142314321217032404298)) = box6980_3_gram21_run16 := by decide +kernel

private def box6980_3_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram21_run16.bind (run row6980Orientation.signs 2 0x91839342))).map Grid.toRows)
private def box6980_3_gram21_run24 : Option (Grid 12) := box6980_3_gram21_run24Rows.map Grid.ofRows
private theorem box6980_3_gram21_run24_eq : (box6980_3_gram21_run16.bind (run row6980Orientation.signs 2 0x91839342)) = box6980_3_gram21_run24 := by decide +kernel

private theorem box6980_3_gram21_run : box6980_3_gram20_left.bind (run row6980Orientation.signs 26 0x91839342326132419231423143212170324042988265816593849184725192418431652182702170816586737063765172516521) = box6980_3_gram21_run24 :=
  run_from_eq row6980Orientation.signs 8 18 0x91839342326132419231423143212170324042988265816593849184725192418431652182702170816586737063765172516521 box6980_3_gram21_run0_eq (run_from_eq row6980Orientation.signs 8 10 0x918393423261324192314231432121703240429882658165938491847251924184316521 box6980_3_gram21_run8_eq (run_from_eq row6980Orientation.signs 8 2 0x9183934232613241923142314321217032404298 box6980_3_gram21_run16_eq (box6980_3_gram21_run24_eq)))

def box6980_3_gram21 : Tree 12 := .close 26 0x91839342326132419231423143212170324042988265816593849184725192418431652182702170816586737063765172516521
private theorem box6980_3_gram21_checked : box6980_3_gram21.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box6980_3_gram21_run (by decide +kernel)

private def box6980_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram20_right.bind (run row6980Orientation.signs 8 0x918393428132324182314231432121703240432042988265816593849184706332617651725192418431423165218270217081657183867370638753615353617651725132516521))).map Grid.toRows)
private def box6980_3_gram22_run0 : Option (Grid 12) := box6980_3_gram22_run0Rows.map Grid.ofRows
private theorem box6980_3_gram22_run0_eq : (box6980_3_gram20_right.bind (run row6980Orientation.signs 8 0x918393428132324182314231432121703240432042988265816593849184706332617651725192418431423165218270217081657183867370638753615353617651725132516521)) = box6980_3_gram22_run0 := by decide +kernel

private def box6980_3_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram22_run0.bind (run row6980Orientation.signs 8 0x9183934281323241823142314321217032404320429882658165938491847063326176517251924184314231652182702170816571838673))).map Grid.toRows)
private def box6980_3_gram22_run8 : Option (Grid 12) := box6980_3_gram22_run8Rows.map Grid.ofRows
private theorem box6980_3_gram22_run8_eq : (box6980_3_gram22_run0.bind (run row6980Orientation.signs 8 0x9183934281323241823142314321217032404320429882658165938491847063326176517251924184314231652182702170816571838673)) = box6980_3_gram22_run8 := by decide +kernel

private def box6980_3_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram22_run8.bind (run row6980Orientation.signs 8 0x91839342813232418231423143212170324043204298826581659384918470633261765172519241))).map Grid.toRows)
private def box6980_3_gram22_run16 : Option (Grid 12) := box6980_3_gram22_run16Rows.map Grid.ofRows
private theorem box6980_3_gram22_run16_eq : (box6980_3_gram22_run8.bind (run row6980Orientation.signs 8 0x91839342813232418231423143212170324043204298826581659384918470633261765172519241)) = box6980_3_gram22_run16 := by decide +kernel

private def box6980_3_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram22_run16.bind (run row6980Orientation.signs 8 0x918393428132324182314231432121703240432042988265))).map Grid.toRows)
private def box6980_3_gram22_run24 : Option (Grid 12) := box6980_3_gram22_run24Rows.map Grid.ofRows
private theorem box6980_3_gram22_run24_eq : (box6980_3_gram22_run16.bind (run row6980Orientation.signs 8 0x918393428132324182314231432121703240432042988265)) = box6980_3_gram22_run24 := by decide +kernel

private def box6980_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram22_run24.bind (run row6980Orientation.signs 4 0x9183934281323241))).map Grid.toRows)
private def box6980_3_gram22_run32 : Option (Grid 12) := box6980_3_gram22_run32Rows.map Grid.ofRows
private theorem box6980_3_gram22_run32_eq : (box6980_3_gram22_run24.bind (run row6980Orientation.signs 4 0x9183934281323241)) = box6980_3_gram22_run32 := by decide +kernel

private theorem box6980_3_gram22_run : box6980_3_gram20_right.bind (run row6980Orientation.signs 36 0x918393428132324182314231432121703240432042988265816593849184706332617651725192418431423165218270217081657183867370638753615353617651725132516521) = box6980_3_gram22_run32 :=
  run_from_eq row6980Orientation.signs 8 28 0x918393428132324182314231432121703240432042988265816593849184706332617651725192418431423165218270217081657183867370638753615353617651725132516521 box6980_3_gram22_run0_eq (run_from_eq row6980Orientation.signs 8 20 0x9183934281323241823142314321217032404320429882658165938491847063326176517251924184314231652182702170816571838673 box6980_3_gram22_run8_eq (run_from_eq row6980Orientation.signs 8 12 0x91839342813232418231423143212170324043204298826581659384918470633261765172519241 box6980_3_gram22_run16_eq (run_from_eq row6980Orientation.signs 8 4 0x918393428132324182314231432121703240432042988265 box6980_3_gram22_run24_eq (box6980_3_gram22_run32_eq))))

def box6980_3_gram22 : Tree 12 := .close 36 0x918393428132324182314231432121703240432042988265816593849184706332617651725192418431423165218270217081657183867370638753615353617651725132516521
private theorem box6980_3_gram22_checked : box6980_3_gram22.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box6980_3_gram22_run (by decide +kernel)

def box6980_3_gram20 : Tree 12 := .split 4 0x2170421072514031 1 5 (-9622865011944) box6980_3_gram21 box6980_3_gram22
private theorem box6980_3_gram20_checked : box6980_3_gram20.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box6980_3_gram20_run box6980_3_gram20_left_eq box6980_3_gram20_right_eq box6980_3_gram21_checked box6980_3_gram22_checked

def box6980_3_gram8 : Tree 12 := .split 1 0x5163 3 4 (63937605559042) box6980_3_gram9 box6980_3_gram20
theorem box6980_3_gram8_checked : box6980_3_gram8.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box6980_3_gram8_run box6980_3_gram8_left_eq box6980_3_gram8_right_eq box6980_3_gram9_checked box6980_3_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
