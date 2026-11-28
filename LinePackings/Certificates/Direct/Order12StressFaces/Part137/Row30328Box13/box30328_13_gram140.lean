module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram116_right.bind (run row30328Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box30328_13_gram140_run0 : Option (Grid 12) := box30328_13_gram140_run0Rows.map Grid.ofRows
private theorem box30328_13_gram140_run0_eq : (box30328_13_gram116_right.bind (run row30328Orientation.signs 2 0x40512150)) = box30328_13_gram140_run0 := by decide +kernel

private theorem box30328_13_gram140_run : box30328_13_gram116_right.bind (run row30328Orientation.signs 2 0x40512150) = box30328_13_gram140_run0 :=
  box30328_13_gram140_run0_eq

private def box30328_13_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram140_run0 0 0 0 7 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram140_left : Option (Grid 12) := box30328_13_gram140_leftRows.map Grid.ofRows
private theorem box30328_13_gram140_left_eq : splitChild? row30328Orientation.signs box30328_13_gram140_run0 0 0 0 7 (90268420643304) false = box30328_13_gram140_left := by decide +kernel

private def box30328_13_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram140_run0 0 0 0 7 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram140_right : Option (Grid 12) := box30328_13_gram140_rightRows.map Grid.ofRows
private theorem box30328_13_gram140_right_eq : splitChild? row30328Orientation.signs box30328_13_gram140_run0 0 0 0 7 (90268420643304) true = box30328_13_gram140_right := by decide +kernel

private theorem box30328_13_gram141_run : box30328_13_gram140_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram140_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram140_left

private def box30328_13_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram140_left 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram141_left : Option (Grid 12) := box30328_13_gram141_leftRows.map Grid.ofRows
private theorem box30328_13_gram141_left_eq : splitChild? row30328Orientation.signs box30328_13_gram140_left 0 0 5 7 (-184436386170806) false = box30328_13_gram141_left := by decide +kernel

private def box30328_13_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram140_left 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram141_right : Option (Grid 12) := box30328_13_gram141_rightRows.map Grid.ofRows
private theorem box30328_13_gram141_right_eq : splitChild? row30328Orientation.signs box30328_13_gram140_left 0 0 5 7 (-184436386170806) true = box30328_13_gram141_right := by decide +kernel

private def box30328_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram141_left.bind (run row30328Orientation.signs 32 0xb3a072a0a372a0726072a051a1b071b072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram142_run0 : Option (Grid 12) := box30328_13_gram142_run0Rows.map Grid.ofRows
private theorem box30328_13_gram142_run0_eq : (box30328_13_gram141_left.bind (run row30328Orientation.signs 32 0xb3a072a0a372a0726072a051a1b071b072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_13_gram142_run0 := by decide +kernel

private def box30328_13_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram142_run0.bind (run row30328Orientation.signs 5 0xb3a072a0a372a0726072))).map Grid.toRows)
private def box30328_13_gram142_run32 : Option (Grid 12) := box30328_13_gram142_run32Rows.map Grid.ofRows
private theorem box30328_13_gram142_run32_eq : (box30328_13_gram142_run0.bind (run row30328Orientation.signs 5 0xb3a072a0a372a0726072)) = box30328_13_gram142_run32 := by decide +kernel

private theorem box30328_13_gram142_run : box30328_13_gram141_left.bind (run row30328Orientation.signs 37 0xb3a072a0a372a0726072a051a1b071b072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_13_gram142_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xb3a072a0a372a0726072a051a1b071b072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75 box30328_13_gram142_run0_eq (box30328_13_gram142_run32_eq)

private def box30328_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram142_run32 0 0 0 5 (148321177565173) false).map Grid.toRows)
private def box30328_13_gram142_left : Option (Grid 12) := box30328_13_gram142_leftRows.map Grid.ofRows
private theorem box30328_13_gram142_left_eq : splitChild? row30328Orientation.signs box30328_13_gram142_run32 0 0 0 5 (148321177565173) false = box30328_13_gram142_left := by decide +kernel

private def box30328_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram142_run32 0 0 0 5 (148321177565173) true).map Grid.toRows)
private def box30328_13_gram142_right : Option (Grid 12) := box30328_13_gram142_rightRows.map Grid.ofRows
private theorem box30328_13_gram142_right_eq : splitChild? row30328Orientation.signs box30328_13_gram142_run32 0 0 0 5 (148321177565173) true = box30328_13_gram142_right := by decide +kernel

private def box30328_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram142_left.bind (run row30328Orientation.signs 32 0x61a991849872825391728172873297a032a0873082b680b6865390a2a372637263b865b032a0531086ba53b792a6a853a672a37261726072a6b0b2a072a032a0b3703170ba5053b731b7a8b5a0b5b0a571b065a0ba70a670b370b052a0512150))).map Grid.toRows)
private def box30328_13_gram143_run0 : Option (Grid 12) := box30328_13_gram143_run0Rows.map Grid.ofRows
private theorem box30328_13_gram143_run0_eq : (box30328_13_gram142_left.bind (run row30328Orientation.signs 32 0x61a991849872825391728172873297a032a0873082b680b6865390a2a372637263b865b032a0531086ba53b792a6a853a672a37261726072a6b0b2a072a032a0b3703170ba5053b731b7a8b5a0b5b0a571b065a0ba70a670b370b052a0512150)) = box30328_13_gram143_run0 := by decide +kernel

private def box30328_13_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram143_run0.bind (run row30328Orientation.signs 16 0x61a991849872825391728172873297a032a0873082b680b6865390a2a3726372))).map Grid.toRows)
private def box30328_13_gram143_run32 : Option (Grid 12) := box30328_13_gram143_run32Rows.map Grid.ofRows
private theorem box30328_13_gram143_run32_eq : (box30328_13_gram143_run0.bind (run row30328Orientation.signs 16 0x61a991849872825391728172873297a032a0873082b680b6865390a2a3726372)) = box30328_13_gram143_run32 := by decide +kernel

private theorem box30328_13_gram143_run : box30328_13_gram142_left.bind (run row30328Orientation.signs 48 0x61a991849872825391728172873297a032a0873082b680b6865390a2a372637263b865b032a0531086ba53b792a6a853a672a37261726072a6b0b2a072a032a0b3703170ba5053b731b7a8b5a0b5b0a571b065a0ba70a670b370b052a0512150) = box30328_13_gram143_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x61a991849872825391728172873297a032a0873082b680b6865390a2a372637263b865b032a0531086ba53b792a6a853a672a37261726072a6b0b2a072a032a0b3703170ba5053b731b7a8b5a0b5b0a571b065a0ba70a670b370b052a0512150 box30328_13_gram143_run0_eq (box30328_13_gram143_run32_eq)

def box30328_13_gram143 : Tree 12 := .close 48 0x61a991849872825391728172873297a032a0873082b680b6865390a2a372637263b865b032a0531086ba53b792a6a853a672a37261726072a6b0b2a072a032a0b3703170ba5053b731b7a8b5a0b5b0a571b065a0ba70a670b370b052a0512150
private theorem box30328_13_gram143_checked : box30328_13_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram142_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram143_run (by decide +kernel)

private def box30328_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram142_right.bind (run row30328Orientation.signs 32 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762b052a051a6b0a1b086a0b2a072a032a0b37063b853b782b6a0b5b0a586738073a8538753a2538253a672a37263726072b052a051a1b0b2a072a032a0b37063b853b7a0b5a253a372b052a051a1b086a0b2a082a072a032a0b37053b7a0b5b0a582738073a8538753a253a672a3726072b052a051a1b0b2a072a032a0b370531053b7a0b5b0a5a372b052a051a1b0b2a072a032a0b370317031b7a0b5b0a565b2a372b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052b271a05132a02150))).map Grid.toRows)
private def box30328_13_gram144_run0 : Option (Grid 12) := box30328_13_gram144_run0Rows.map Grid.ofRows
private theorem box30328_13_gram144_run0_eq : (box30328_13_gram142_right.bind (run row30328Orientation.signs 32 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762b052a051a6b0a1b086a0b2a072a032a0b37063b853b782b6a0b5b0a586738073a8538753a2538253a672a37263726072b052a051a1b0b2a072a032a0b37063b853b7a0b5a253a372b052a051a1b086a0b2a082a072a032a0b37053b7a0b5b0a582738073a8538753a253a672a3726072b052a051a1b0b2a072a032a0b370531053b7a0b5b0a5a372b052a051a1b0b2a072a032a0b370317031b7a0b5b0a565b2a372b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052b271a05132a02150)) = box30328_13_gram144_run0 := by decide +kernel

private def box30328_13_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram144_run0.bind (run row30328Orientation.signs 32 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762b052a051a6b0a1b086a0b2a072a032a0b37063b853b782b6a0b5b0a586738073a8538753a2538253a672a37263726072b052a051a1b0b2a072a032a0b37063b853b7a0b5a253a372b052a051a1b086a0b2a082a072a032a0b37053b7a0b5b0a582738073a8538753a253a672a3726072b052a051a1b0b2a072a032a0b3705310))).map Grid.toRows)
private def box30328_13_gram144_run32 : Option (Grid 12) := box30328_13_gram144_run32Rows.map Grid.ofRows
private theorem box30328_13_gram144_run32_eq : (box30328_13_gram144_run0.bind (run row30328Orientation.signs 32 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762b052a051a6b0a1b086a0b2a072a032a0b37063b853b782b6a0b5b0a586738073a8538753a2538253a672a37263726072b052a051a1b0b2a072a032a0b37063b853b7a0b5a253a372b052a051a1b086a0b2a082a072a032a0b37053b7a0b5b0a582738073a8538753a253a672a3726072b052a051a1b0b2a072a032a0b3705310)) = box30328_13_gram144_run32 := by decide +kernel

private def box30328_13_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram144_run32.bind (run row30328Orientation.signs 32 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762b052a051a6b0a1b086a0b2a072a032a0b37063b853b782b6a0b5b0a586738073a8538753a2538253a672a37263726072b052a051a1b0b2a072a032a0b37063b8))).map Grid.toRows)
private def box30328_13_gram144_run64 : Option (Grid 12) := box30328_13_gram144_run64Rows.map Grid.ofRows
private theorem box30328_13_gram144_run64_eq : (box30328_13_gram144_run32.bind (run row30328Orientation.signs 32 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762b052a051a6b0a1b086a0b2a072a032a0b37063b853b782b6a0b5b0a586738073a8538753a2538253a672a37263726072b052a051a1b0b2a072a032a0b37063b8)) = box30328_13_gram144_run64 := by decide +kernel

private def box30328_13_gram144_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram144_run64.bind (run row30328Orientation.signs 32 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762))).map Grid.toRows)
private def box30328_13_gram144_run96 : Option (Grid 12) := box30328_13_gram144_run96Rows.map Grid.ofRows
private theorem box30328_13_gram144_run96_eq : (box30328_13_gram144_run64.bind (run row30328Orientation.signs 32 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762)) = box30328_13_gram144_run96 := by decide +kernel

private def box30328_13_gram144_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram144_run96.bind (run row30328Orientation.signs 22 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a0))).map Grid.toRows)
private def box30328_13_gram144_run128 : Option (Grid 12) := box30328_13_gram144_run128Rows.map Grid.ofRows
private theorem box30328_13_gram144_run128_eq : (box30328_13_gram144_run96.bind (run row30328Orientation.signs 22 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a0)) = box30328_13_gram144_run128 := by decide +kernel

private theorem box30328_13_gram144_run : box30328_13_gram142_right.bind (run row30328Orientation.signs 150 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762b052a051a6b0a1b086a0b2a072a032a0b37063b853b782b6a0b5b0a586738073a8538753a2538253a672a37263726072b052a051a1b0b2a072a032a0b37063b853b7a0b5a253a372b052a051a1b086a0b2a082a072a032a0b37053b7a0b5b0a582738073a8538753a253a672a3726072b052a051a1b0b2a072a032a0b370531053b7a0b5b0a5a372b052a051a1b0b2a072a032a0b370317031b7a0b5b0a565b2a372b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052b271a05132a02150) = box30328_13_gram144_run128 :=
  run_from_eq row30328Orientation.signs 32 118 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762b052a051a6b0a1b086a0b2a072a032a0b37063b853b782b6a0b5b0a586738073a8538753a2538253a672a37263726072b052a051a1b0b2a072a032a0b37063b853b7a0b5a253a372b052a051a1b086a0b2a082a072a032a0b37053b7a0b5b0a582738073a8538753a253a672a3726072b052a051a1b0b2a072a032a0b370531053b7a0b5b0a5a372b052a051a1b0b2a072a032a0b370317031b7a0b5b0a565b2a372b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052b271a05132a02150 box30328_13_gram144_run0_eq (run_from_eq row30328Orientation.signs 32 86 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762b052a051a6b0a1b086a0b2a072a032a0b37063b853b782b6a0b5b0a586738073a8538753a2538253a672a37263726072b052a051a1b0b2a072a032a0b37063b853b7a0b5a253a372b052a051a1b086a0b2a082a072a032a0b37053b7a0b5b0a582738073a8538753a253a672a3726072b052a051a1b0b2a072a032a0b3705310 box30328_13_gram144_run32_eq (run_from_eq row30328Orientation.signs 32 54 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762b052a051a6b0a1b086a0b2a072a032a0b37063b853b782b6a0b5b0a586738073a8538753a2538253a672a37263726072b052a051a1b0b2a072a032a0b37063b8 box30328_13_gram144_run64_eq (run_from_eq row30328Orientation.signs 32 22 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762 box30328_13_gram144_run96_eq (box30328_13_gram144_run128_eq))))

def box30328_13_gram144 : Tree 12 := .close 150 0x918498729172873272619841813061a982b691849872a6728672917281726172876280528732a6b071b072a032a082b692a6a0b58653a253825397a2a672a37263726072b052a051a6b065b0a1b0b2a072a032a063b853b792a6a0b5b0a58673a253a672a372637260728762b052a051a6b0a1b086a0b2a072a032a0b37063b853b782b6a0b5b0a586738073a8538753a2538253a672a37263726072b052a051a1b0b2a072a032a0b37063b853b7a0b5a253a372b052a051a1b086a0b2a082a072a032a0b37053b7a0b5b0a582738073a8538753a253a672a3726072b052a051a1b0b2a072a032a0b370531053b7a0b5b0a5a372b052a051a1b0b2a072a032a0b370317031b7a0b5b0a565b2a372b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052b271a05132a02150
private theorem box30328_13_gram144_checked : box30328_13_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram142_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram144_run (by decide +kernel)

def box30328_13_gram142 : Tree 12 := .split 37 0xb3a072a0a372a0726072a051a1b071b072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 5 (148321177565173) box30328_13_gram143 box30328_13_gram144
private theorem box30328_13_gram142_checked : box30328_13_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram141_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram142_run box30328_13_gram142_left_eq box30328_13_gram142_right_eq box30328_13_gram143_checked box30328_13_gram144_checked

private def box30328_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram141_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b032a0b17082b692a687658673827397a2a6726572a3726372a07272a032a0a27092a68765a6726572a372a072b052b071a051a6b065b0a1b071b065a0b2a072a032a0ba70a270a372a0726072b052b271b071a051a1b071b072a032a072b571a5a172a072b052b271b071a051a1b071b072a0a37071a5b0a5a072b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram145_run0 : Option (Grid 12) := box30328_13_gram145_run0Rows.map Grid.ofRows
private theorem box30328_13_gram145_run0_eq : (box30328_13_gram141_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b032a0b17082b692a687658673827397a2a6726572a3726372a07272a032a0a27092a68765a6726572a372a072b052b071a051a6b065b0a1b071b065a0b2a072a032a0ba70a270a372a0726072b052b271b071a051a1b071b072a032a072b571a5a172a072b052b271b071a051a1b071b072a0a37071a5b0a5a072b052a051712072b5a1b5b2a5ba75)) = box30328_13_gram145_run0 := by decide +kernel

private def box30328_13_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram145_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b032a0b17082b692a687658673827397a2a6726572a3726372a07272a032a0a27092a68765a6726572a372a072b052b071a051a6b065b0a1b071b065a0b2a072a032a0ba70a270a372))).map Grid.toRows)
private def box30328_13_gram145_run32 : Option (Grid 12) := box30328_13_gram145_run32Rows.map Grid.ofRows
private theorem box30328_13_gram145_run32_eq : (box30328_13_gram145_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b032a0b17082b692a687658673827397a2a6726572a3726372a07272a032a0a27092a68765a6726572a372a072b052b071a051a6b065b0a1b071b065a0b2a072a032a0ba70a270a372)) = box30328_13_gram145_run32 := by decide +kernel

private def box30328_13_gram145_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram145_run32.bind (run row30328Orientation.signs 10 0x9184987291728172873271b032a0b17082b692a6))).map Grid.toRows)
private def box30328_13_gram145_run64 : Option (Grid 12) := box30328_13_gram145_run64Rows.map Grid.ofRows
private theorem box30328_13_gram145_run64_eq : (box30328_13_gram145_run32.bind (run row30328Orientation.signs 10 0x9184987291728172873271b032a0b17082b692a6)) = box30328_13_gram145_run64 := by decide +kernel

private theorem box30328_13_gram145_run : box30328_13_gram141_right.bind (run row30328Orientation.signs 74 0x9184987291728172873271b032a0b17082b692a687658673827397a2a6726572a3726372a07272a032a0a27092a68765a6726572a372a072b052b071a051a6b065b0a1b071b065a0b2a072a032a0ba70a270a372a0726072b052b271b071a051a1b071b072a032a072b571a5a172a072b052b271b071a051a1b071b072a0a37071a5b0a5a072b052a051712072b5a1b5b2a5ba75) = box30328_13_gram145_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x9184987291728172873271b032a0b17082b692a687658673827397a2a6726572a3726372a07272a032a0a27092a68765a6726572a372a072b052b071a051a6b065b0a1b071b065a0b2a072a032a0ba70a270a372a0726072b052b271b071a051a1b071b072a032a072b571a5a172a072b052b271b071a051a1b071b072a0a37071a5b0a5a072b052a051712072b5a1b5b2a5ba75 box30328_13_gram145_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x9184987291728172873271b032a0b17082b692a687658673827397a2a6726572a3726372a07272a032a0a27092a68765a6726572a372a072b052b071a051a6b065b0a1b071b065a0b2a072a032a0ba70a270a372 box30328_13_gram145_run32_eq (box30328_13_gram145_run64_eq))

def box30328_13_gram145 : Tree 12 := .close 74 0x9184987291728172873271b032a0b17082b692a687658673827397a2a6726572a3726372a07272a032a0a27092a68765a6726572a372a072b052b071a051a6b065b0a1b071b065a0b2a072a032a0ba70a270a372a0726072b052b271b071a051a1b071b072a032a072b571a5a172a072b052b271b071a051a1b071b072a0a37071a5b0a5a072b052a051712072b5a1b5b2a5ba75
private theorem box30328_13_gram145_checked : box30328_13_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram141_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram145_run (by decide +kernel)

def box30328_13_gram141 : Tree 12 := .split 0 0x0 5 7 (-184436386170806) box30328_13_gram142 box30328_13_gram145
private theorem box30328_13_gram141_checked : box30328_13_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram140_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram141_run box30328_13_gram141_left_eq box30328_13_gram141_right_eq box30328_13_gram142_checked box30328_13_gram145_checked

private def box30328_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram140_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_13_gram146_run0 : Option (Grid 12) := box30328_13_gram146_run0Rows.map Grid.ofRows
private theorem box30328_13_gram146_run0_eq : (box30328_13_gram140_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_13_gram146_run0 := by decide +kernel

private theorem box30328_13_gram146_run : box30328_13_gram140_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_13_gram146_run0 :=
  box30328_13_gram146_run0_eq

private def box30328_13_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram146_run0 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram146_left : Option (Grid 12) := box30328_13_gram146_leftRows.map Grid.ofRows
private theorem box30328_13_gram146_left_eq : splitChild? row30328Orientation.signs box30328_13_gram146_run0 0 0 5 7 (-184436386170806) false = box30328_13_gram146_left := by decide +kernel

private def box30328_13_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram146_run0 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram146_right : Option (Grid 12) := box30328_13_gram146_rightRows.map Grid.ofRows
private theorem box30328_13_gram146_right_eq : splitChild? row30328Orientation.signs box30328_13_gram146_run0 0 0 5 7 (-184436386170806) true = box30328_13_gram146_right := by decide +kernel

private def box30328_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram146_left.bind (run row30328Orientation.signs 11 0xb052b2a0a370a051a1b0a0b5b0a5b052a051b2a5ba75))).map Grid.toRows)
private def box30328_13_gram147_run0 : Option (Grid 12) := box30328_13_gram147_run0Rows.map Grid.ofRows
private theorem box30328_13_gram147_run0_eq : (box30328_13_gram146_left.bind (run row30328Orientation.signs 11 0xb052b2a0a370a051a1b0a0b5b0a5b052a051b2a5ba75)) = box30328_13_gram147_run0 := by decide +kernel

private theorem box30328_13_gram147_run : box30328_13_gram146_left.bind (run row30328Orientation.signs 11 0xb052b2a0a370a051a1b0a0b5b0a5b052a051b2a5ba75) = box30328_13_gram147_run0 :=
  box30328_13_gram147_run0_eq

private def box30328_13_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram147_run0 0 0 0 5 (148321177565173) false).map Grid.toRows)
private def box30328_13_gram147_left : Option (Grid 12) := box30328_13_gram147_leftRows.map Grid.ofRows
private theorem box30328_13_gram147_left_eq : splitChild? row30328Orientation.signs box30328_13_gram147_run0 0 0 0 5 (148321177565173) false = box30328_13_gram147_left := by decide +kernel

private def box30328_13_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram147_run0 0 0 0 5 (148321177565173) true).map Grid.toRows)
private def box30328_13_gram147_right : Option (Grid 12) := box30328_13_gram147_rightRows.map Grid.ofRows
private theorem box30328_13_gram147_right_eq : splitChild? row30328Orientation.signs box30328_13_gram147_run0 0 0 0 5 (148321177565173) true = box30328_13_gram147_right := by decide +kernel

private def box30328_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram147_left.bind (run row30328Orientation.signs 26 0x605265b032a0a372605265b032a0a372605265b032a0a372605265b072b571a56052a1b0b2a0a0b5b0a5b052a051b3a032a02150))).map Grid.toRows)
private def box30328_13_gram148_run0 : Option (Grid 12) := box30328_13_gram148_run0Rows.map Grid.ofRows
private theorem box30328_13_gram148_run0_eq : (box30328_13_gram147_left.bind (run row30328Orientation.signs 26 0x605265b032a0a372605265b032a0a372605265b032a0a372605265b072b571a56052a1b0b2a0a0b5b0a5b052a051b3a032a02150)) = box30328_13_gram148_run0 := by decide +kernel

private theorem box30328_13_gram148_run : box30328_13_gram147_left.bind (run row30328Orientation.signs 26 0x605265b032a0a372605265b032a0a372605265b032a0a372605265b072b571a56052a1b0b2a0a0b5b0a5b052a051b3a032a02150) = box30328_13_gram148_run0 :=
  box30328_13_gram148_run0_eq

private def box30328_13_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram148_run0 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram148_left : Option (Grid 12) := box30328_13_gram148_leftRows.map Grid.ofRows
private theorem box30328_13_gram148_left_eq : splitChild? row30328Orientation.signs box30328_13_gram148_run0 0 0 0 7 (101878972027678) false = box30328_13_gram148_left := by decide +kernel

private def box30328_13_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram148_run0 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram148_right : Option (Grid 12) := box30328_13_gram148_rightRows.map Grid.ofRows
private theorem box30328_13_gram148_right_eq : splitChild? row30328Orientation.signs box30328_13_gram148_run0 0 0 0 7 (101878972027678) true = box30328_13_gram148_right := by decide +kernel

private def box30328_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram148_left.bind (run row30328Orientation.signs 32 0x80a5a0848073a8728052408187b072a0a480a870a8508730813082b68653a25353828052653263b882b680738653653263b886736372876272a063b882b6a253825365b2a37286a0b2a0823032108073a8538753a253a372315053103210a8b753b787b3a67272a0b37031703120))).map Grid.toRows)
private def box30328_13_gram149_run0 : Option (Grid 12) := box30328_13_gram149_run0Rows.map Grid.ofRows
private theorem box30328_13_gram149_run0_eq : (box30328_13_gram148_left.bind (run row30328Orientation.signs 32 0x80a5a0848073a8728052408187b072a0a480a870a8508730813082b68653a25353828052653263b882b680738653653263b886736372876272a063b882b6a253825365b2a37286a0b2a0823032108073a8538753a253a372315053103210a8b753b787b3a67272a0b37031703120)) = box30328_13_gram149_run0 := by decide +kernel

private def box30328_13_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram149_run0.bind (run row30328Orientation.signs 23 0x80a5a0848073a8728052408187b072a0a480a870a8508730813082b68653a25353828052653263b882b680738653))).map Grid.toRows)
private def box30328_13_gram149_run32 : Option (Grid 12) := box30328_13_gram149_run32Rows.map Grid.ofRows
private theorem box30328_13_gram149_run32_eq : (box30328_13_gram149_run0.bind (run row30328Orientation.signs 23 0x80a5a0848073a8728052408187b072a0a480a870a8508730813082b68653a25353828052653263b882b680738653)) = box30328_13_gram149_run32 := by decide +kernel

private theorem box30328_13_gram149_run : box30328_13_gram148_left.bind (run row30328Orientation.signs 55 0x80a5a0848073a8728052408187b072a0a480a870a8508730813082b68653a25353828052653263b882b680738653653263b886736372876272a063b882b6a253825365b2a37286a0b2a0823032108073a8538753a253a372315053103210a8b753b787b3a67272a0b37031703120) = box30328_13_gram149_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x80a5a0848073a8728052408187b072a0a480a870a8508730813082b68653a25353828052653263b882b680738653653263b886736372876272a063b882b6a253825365b2a37286a0b2a0823032108073a8538753a253a372315053103210a8b753b787b3a67272a0b37031703120 box30328_13_gram149_run0_eq (box30328_13_gram149_run32_eq)

def box30328_13_gram149 : Tree 12 := .close 55 0x80a5a0848073a8728052408187b072a0a480a870a8508730813082b68653a25353828052653263b882b680738653653263b886736372876272a063b882b6a253825365b2a37286a0b2a0823032108073a8538753a253a372315053103210a8b753b787b3a67272a0b37031703120
private theorem box30328_13_gram149_checked : box30328_13_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram148_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram149_run (by decide +kernel)

private def box30328_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram148_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram150_run0 : Option (Grid 12) := box30328_13_gram150_run0Rows.map Grid.ofRows
private theorem box30328_13_gram150_run0_eq : (box30328_13_gram148_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram150_run0 := by decide +kernel

private theorem box30328_13_gram150_run : box30328_13_gram148_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram150_run0 :=
  box30328_13_gram150_run0_eq

def box30328_13_gram150 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram150_checked : box30328_13_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram148_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram150_run (by decide +kernel)

def box30328_13_gram148 : Tree 12 := .split 26 0x605265b032a0a372605265b032a0a372605265b032a0a372605265b072b571a56052a1b0b2a0a0b5b0a5b052a051b3a032a02150 0 7 (101878972027678) box30328_13_gram149 box30328_13_gram150
private theorem box30328_13_gram148_checked : box30328_13_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram147_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram148_run box30328_13_gram148_left_eq box30328_13_gram148_right_eq box30328_13_gram149_checked box30328_13_gram150_checked

private def box30328_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram147_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram151_run0 : Option (Grid 12) := box30328_13_gram151_run0Rows.map Grid.ofRows
private theorem box30328_13_gram151_run0_eq : (box30328_13_gram147_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram151_run0 := by decide +kernel

private theorem box30328_13_gram151_run : box30328_13_gram147_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram151_run0 :=
  box30328_13_gram151_run0_eq

def box30328_13_gram151 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram151_checked : box30328_13_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram147_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram151_run (by decide +kernel)

def box30328_13_gram147 : Tree 12 := .split 11 0xb052b2a0a370a051a1b0a0b5b0a5b052a051b2a5ba75 0 5 (148321177565173) box30328_13_gram148 box30328_13_gram151
private theorem box30328_13_gram147_checked : box30328_13_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram146_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram147_run box30328_13_gram147_left_eq box30328_13_gram147_right_eq box30328_13_gram148_checked box30328_13_gram151_checked

private def box30328_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram146_right.bind (run row30328Orientation.signs 32 0xb073b3a0a37272a032a072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram152_run0 : Option (Grid 12) := box30328_13_gram152_run0Rows.map Grid.ofRows
private theorem box30328_13_gram152_run0_eq : (box30328_13_gram146_right.bind (run row30328Orientation.signs 32 0xb073b3a0a37272a032a072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_13_gram152_run0 := by decide +kernel

private def box30328_13_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram152_run0.bind (run row30328Orientation.signs 4 0xb073b3a0a37272a0))).map Grid.toRows)
private def box30328_13_gram152_run32 : Option (Grid 12) := box30328_13_gram152_run32Rows.map Grid.ofRows
private theorem box30328_13_gram152_run32_eq : (box30328_13_gram152_run0.bind (run row30328Orientation.signs 4 0xb073b3a0a37272a0)) = box30328_13_gram152_run32 := by decide +kernel

private theorem box30328_13_gram152_run : box30328_13_gram146_right.bind (run row30328Orientation.signs 36 0xb073b3a0a37272a032a072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_13_gram152_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0xb073b3a0a37272a032a072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_13_gram152_run0_eq (box30328_13_gram152_run32_eq)

private def box30328_13_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram152_run32 0 0 0 5 (148321177565173) false).map Grid.toRows)
private def box30328_13_gram152_left : Option (Grid 12) := box30328_13_gram152_leftRows.map Grid.ofRows
private theorem box30328_13_gram152_left_eq : splitChild? row30328Orientation.signs box30328_13_gram152_run32 0 0 0 5 (148321177565173) false = box30328_13_gram152_left := by decide +kernel

private def box30328_13_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram152_run32 0 0 0 5 (148321177565173) true).map Grid.toRows)
private def box30328_13_gram152_right : Option (Grid 12) := box30328_13_gram152_rightRows.map Grid.ofRows
private theorem box30328_13_gram152_right_eq : splitChild? row30328Orientation.signs box30328_13_gram152_run32 0 0 0 5 (148321177565173) true = box30328_13_gram152_right := by decide +kernel

private def box30328_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram152_left.bind (run row30328Orientation.signs 13 0x875353103210317053b7317271b072a032a03120b052a0512150))).map Grid.toRows)
private def box30328_13_gram153_run0 : Option (Grid 12) := box30328_13_gram153_run0Rows.map Grid.ofRows
private theorem box30328_13_gram153_run0_eq : (box30328_13_gram152_left.bind (run row30328Orientation.signs 13 0x875353103210317053b7317271b072a032a03120b052a0512150)) = box30328_13_gram153_run0 := by decide +kernel

private theorem box30328_13_gram153_run : box30328_13_gram152_left.bind (run row30328Orientation.signs 13 0x875353103210317053b7317271b072a032a03120b052a0512150) = box30328_13_gram153_run0 :=
  box30328_13_gram153_run0_eq

private def box30328_13_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram153_run0 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram153_left : Option (Grid 12) := box30328_13_gram153_leftRows.map Grid.ofRows
private theorem box30328_13_gram153_left_eq : splitChild? row30328Orientation.signs box30328_13_gram153_run0 0 0 0 7 (101878972027678) false = box30328_13_gram153_left := by decide +kernel

private def box30328_13_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram153_run0 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram153_right : Option (Grid 12) := box30328_13_gram153_rightRows.map Grid.ofRows
private theorem box30328_13_gram153_right_eq : splitChild? row30328Orientation.signs box30328_13_gram153_run0 0 0 0 7 (101878972027678) true = box30328_13_gram153_right := by decide +kernel

private def box30328_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram153_left.bind (run row30328Orientation.signs 32 0x86528532653232a063b882b6b26565838653a2538253a3726372a072653272a032a063b853b7867382738753a253a3726372a07272a0b3705310321053b787b3a253a372a072b07171b072a0b3703170))).map Grid.toRows)
private def box30328_13_gram154_run0 : Option (Grid 12) := box30328_13_gram154_run0Rows.map Grid.ofRows
private theorem box30328_13_gram154_run0_eq : (box30328_13_gram153_left.bind (run row30328Orientation.signs 32 0x86528532653232a063b882b6b26565838653a2538253a3726372a072653272a032a063b853b7867382738753a253a3726372a07272a0b3705310321053b787b3a253a372a072b07171b072a0b3703170)) = box30328_13_gram154_run0 := by decide +kernel

private def box30328_13_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram154_run0.bind (run row30328Orientation.signs 8 0x86528532653232a063b882b6b2656583))).map Grid.toRows)
private def box30328_13_gram154_run32 : Option (Grid 12) := box30328_13_gram154_run32Rows.map Grid.ofRows
private theorem box30328_13_gram154_run32_eq : (box30328_13_gram154_run0.bind (run row30328Orientation.signs 8 0x86528532653232a063b882b6b2656583)) = box30328_13_gram154_run32 := by decide +kernel

private theorem box30328_13_gram154_run : box30328_13_gram153_left.bind (run row30328Orientation.signs 40 0x86528532653232a063b882b6b26565838653a2538253a3726372a072653272a032a063b853b7867382738753a253a3726372a07272a0b3705310321053b787b3a253a372a072b07171b072a0b3703170) = box30328_13_gram154_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x86528532653232a063b882b6b26565838653a2538253a3726372a072653272a032a063b853b7867382738753a253a3726372a07272a0b3705310321053b787b3a253a372a072b07171b072a0b3703170 box30328_13_gram154_run0_eq (box30328_13_gram154_run32_eq)

def box30328_13_gram154 : Tree 12 := .close 40 0x86528532653232a063b882b6b26565838653a2538253a3726372a072653272a032a063b853b7867382738753a253a3726372a07272a0b3705310321053b787b3a253a372a072b07171b072a0b3703170
private theorem box30328_13_gram154_checked : box30328_13_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram153_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram154_run (by decide +kernel)

private def box30328_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram153_right.bind (run row30328Orientation.signs 32 0x652060b880b66583867380736372876265b086a072a063b882b6a853a25382538670a8b753b787b380738753a672a3726072b37082305310321053b7b0738073b37031707230))).map Grid.toRows)
private def box30328_13_gram155_run0 : Option (Grid 12) := box30328_13_gram155_run0Rows.map Grid.ofRows
private theorem box30328_13_gram155_run0_eq : (box30328_13_gram153_right.bind (run row30328Orientation.signs 32 0x652060b880b66583867380736372876265b086a072a063b882b6a853a25382538670a8b753b787b380738753a672a3726072b37082305310321053b7b0738073b37031707230)) = box30328_13_gram155_run0 := by decide +kernel

private def box30328_13_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram155_run0.bind (run row30328Orientation.signs 3 0x652060b880b6))).map Grid.toRows)
private def box30328_13_gram155_run32 : Option (Grid 12) := box30328_13_gram155_run32Rows.map Grid.ofRows
private theorem box30328_13_gram155_run32_eq : (box30328_13_gram155_run0.bind (run row30328Orientation.signs 3 0x652060b880b6)) = box30328_13_gram155_run32 := by decide +kernel

private theorem box30328_13_gram155_run : box30328_13_gram153_right.bind (run row30328Orientation.signs 35 0x652060b880b66583867380736372876265b086a072a063b882b6a853a25382538670a8b753b787b380738753a672a3726072b37082305310321053b7b0738073b37031707230) = box30328_13_gram155_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x652060b880b66583867380736372876265b086a072a063b882b6a853a25382538670a8b753b787b380738753a672a3726072b37082305310321053b7b0738073b37031707230 box30328_13_gram155_run0_eq (box30328_13_gram155_run32_eq)

def box30328_13_gram155 : Tree 12 := .close 35 0x652060b880b66583867380736372876265b086a072a063b882b6a853a25382538670a8b753b787b380738753a672a3726072b37082305310321053b7b0738073b37031707230
private theorem box30328_13_gram155_checked : box30328_13_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram153_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram155_run (by decide +kernel)

def box30328_13_gram153 : Tree 12 := .split 13 0x875353103210317053b7317271b072a032a03120b052a0512150 0 7 (101878972027678) box30328_13_gram154 box30328_13_gram155
private theorem box30328_13_gram153_checked : box30328_13_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram152_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram153_run box30328_13_gram153_left_eq box30328_13_gram153_right_eq box30328_13_gram154_checked box30328_13_gram155_checked

private def box30328_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram152_right.bind (run row30328Orientation.signs 31 0x63b8637286a0a853a37232a0a8b780738753a672a372531053b7b370317031726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a05132a02150))).map Grid.toRows)
private def box30328_13_gram156_run0 : Option (Grid 12) := box30328_13_gram156_run0Rows.map Grid.ofRows
private theorem box30328_13_gram156_run0_eq : (box30328_13_gram152_right.bind (run row30328Orientation.signs 31 0x63b8637286a0a853a37232a0a8b780738753a672a372531053b7b370317031726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a05132a02150)) = box30328_13_gram156_run0 := by decide +kernel

private theorem box30328_13_gram156_run : box30328_13_gram152_right.bind (run row30328Orientation.signs 31 0x63b8637286a0a853a37232a0a8b780738753a672a372531053b7b370317031726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a05132a02150) = box30328_13_gram156_run0 :=
  box30328_13_gram156_run0_eq

private def box30328_13_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram156_run0 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram156_left : Option (Grid 12) := box30328_13_gram156_leftRows.map Grid.ofRows
private theorem box30328_13_gram156_left_eq : splitChild? row30328Orientation.signs box30328_13_gram156_run0 0 0 0 7 (101878972027678) false = box30328_13_gram156_left := by decide +kernel

private def box30328_13_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram156_run0 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram156_right : Option (Grid 12) := box30328_13_gram156_rightRows.map Grid.ofRows
private theorem box30328_13_gram156_right_eq : splitChild? row30328Orientation.signs box30328_13_gram156_run0 0 0 0 7 (101878972027678) true = box30328_13_gram156_right := by decide +kernel

private def box30328_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram156_left.bind (run row30328Orientation.signs 16 0x80738762805282b6867387538253637082305310321053b7607272a0b3703170))).map Grid.toRows)
private def box30328_13_gram157_run0 : Option (Grid 12) := box30328_13_gram157_run0Rows.map Grid.ofRows
private theorem box30328_13_gram157_run0_eq : (box30328_13_gram156_left.bind (run row30328Orientation.signs 16 0x80738762805282b6867387538253637082305310321053b7607272a0b3703170)) = box30328_13_gram157_run0 := by decide +kernel

private theorem box30328_13_gram157_run : box30328_13_gram156_left.bind (run row30328Orientation.signs 16 0x80738762805282b6867387538253637082305310321053b7607272a0b3703170) = box30328_13_gram157_run0 :=
  box30328_13_gram157_run0_eq

def box30328_13_gram157 : Tree 12 := .close 16 0x80738762805282b6867387538253637082305310321053b7607272a0b3703170
private theorem box30328_13_gram157_checked : box30328_13_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram156_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram157_run (by decide +kernel)

private def box30328_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram156_right.bind (run row30328Orientation.signs 30 0x852082b68073867287628052873082b68673807387538253805282a032a063708230531063b853b782b686738073a372607232a0b370637031707230))).map Grid.toRows)
private def box30328_13_gram158_run0 : Option (Grid 12) := box30328_13_gram158_run0Rows.map Grid.ofRows
private theorem box30328_13_gram158_run0_eq : (box30328_13_gram156_right.bind (run row30328Orientation.signs 30 0x852082b68073867287628052873082b68673807387538253805282a032a063708230531063b853b782b686738073a372607232a0b370637031707230)) = box30328_13_gram158_run0 := by decide +kernel

private theorem box30328_13_gram158_run : box30328_13_gram156_right.bind (run row30328Orientation.signs 30 0x852082b68073867287628052873082b68673807387538253805282a032a063708230531063b853b782b686738073a372607232a0b370637031707230) = box30328_13_gram158_run0 :=
  box30328_13_gram158_run0_eq

def box30328_13_gram158 : Tree 12 := .close 30 0x852082b68073867287628052873082b68673807387538253805282a032a063708230531063b853b782b686738073a372607232a0b370637031707230
private theorem box30328_13_gram158_checked : box30328_13_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram156_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram158_run (by decide +kernel)

def box30328_13_gram156 : Tree 12 := .split 31 0x63b8637286a0a853a37232a0a8b780738753a672a372531053b7b370317031726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a05132a02150 0 7 (101878972027678) box30328_13_gram157 box30328_13_gram158
private theorem box30328_13_gram156_checked : box30328_13_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram152_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram156_run box30328_13_gram156_left_eq box30328_13_gram156_right_eq box30328_13_gram157_checked box30328_13_gram158_checked

def box30328_13_gram152 : Tree 12 := .split 36 0xb073b3a0a37272a032a072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (148321177565173) box30328_13_gram153 box30328_13_gram156
private theorem box30328_13_gram152_checked : box30328_13_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram146_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram152_run box30328_13_gram152_left_eq box30328_13_gram152_right_eq box30328_13_gram153_checked box30328_13_gram156_checked

def box30328_13_gram146 : Tree 12 := .split 1 0x7230 5 7 (-184436386170806) box30328_13_gram147 box30328_13_gram152
private theorem box30328_13_gram146_checked : box30328_13_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram140_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram146_run box30328_13_gram146_left_eq box30328_13_gram146_right_eq box30328_13_gram147_checked box30328_13_gram152_checked

def box30328_13_gram140 : Tree 12 := .split 2 0x40512150 0 7 (90268420643304) box30328_13_gram141 box30328_13_gram146
theorem box30328_13_gram140_checked : box30328_13_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram116_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram140_run box30328_13_gram140_left_eq box30328_13_gram140_right_eq box30328_13_gram141_checked box30328_13_gram146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
