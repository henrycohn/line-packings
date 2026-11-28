module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram215_right.bind (run row30328Orientation.signs 15 0x71b072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0524251a0512150))).map Grid.toRows)
private def box30328_26_gram231_run0 : Option (Grid 12) := box30328_26_gram231_run0Rows.map Grid.ofRows
private theorem box30328_26_gram231_run0_eq : (box30328_26_gram215_right.bind (run row30328Orientation.signs 15 0x71b072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0524251a0512150)) = box30328_26_gram231_run0 := by decide +kernel

private theorem box30328_26_gram231_run : box30328_26_gram215_right.bind (run row30328Orientation.signs 15 0x71b072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0524251a0512150) = box30328_26_gram231_run0 :=
  box30328_26_gram231_run0_eq

private def box30328_26_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram231_run0 0 0 0 7 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram231_left : Option (Grid 12) := box30328_26_gram231_leftRows.map Grid.ofRows
private theorem box30328_26_gram231_left_eq : splitChild? row30328Orientation.signs box30328_26_gram231_run0 0 0 0 7 (84273847033508) false = box30328_26_gram231_left := by decide +kernel

private def box30328_26_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram231_run0 0 0 0 7 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram231_right : Option (Grid 12) := box30328_26_gram231_rightRows.map Grid.ofRows
private theorem box30328_26_gram231_right_eq : splitChild? row30328Orientation.signs box30328_26_gram231_run0 0 0 0 7 (84273847033508) true = box30328_26_gram231_right := by decide +kernel

private def box30328_26_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram231_left.bind (run row30328Orientation.signs 8 0xb37071b0b3a0a370a0726072b07172a0))).map Grid.toRows)
private def box30328_26_gram232_run0 : Option (Grid 12) := box30328_26_gram232_run0Rows.map Grid.ofRows
private theorem box30328_26_gram232_run0_eq : (box30328_26_gram231_left.bind (run row30328Orientation.signs 8 0xb37071b0b3a0a370a0726072b07172a0)) = box30328_26_gram232_run0 := by decide +kernel

private theorem box30328_26_gram232_run : box30328_26_gram231_left.bind (run row30328Orientation.signs 8 0xb37071b0b3a0a370a0726072b07172a0) = box30328_26_gram232_run0 :=
  box30328_26_gram232_run0_eq

private def box30328_26_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram232_run0 0 0 5 7 (-198587027290023) false).map Grid.toRows)
private def box30328_26_gram232_left : Option (Grid 12) := box30328_26_gram232_leftRows.map Grid.ofRows
private theorem box30328_26_gram232_left_eq : splitChild? row30328Orientation.signs box30328_26_gram232_run0 0 0 5 7 (-198587027290023) false = box30328_26_gram232_left := by decide +kernel

private def box30328_26_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram232_run0 0 0 5 7 (-198587027290023) true).map Grid.toRows)
private def box30328_26_gram232_right : Option (Grid 12) := box30328_26_gram232_rightRows.map Grid.ofRows
private theorem box30328_26_gram232_right_eq : splitChild? row30328Orientation.signs box30328_26_gram232_run0 0 0 5 7 (-198587027290023) true = box30328_26_gram232_right := by decide +kernel

private def box30328_26_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram232_left.bind (run row30328Orientation.signs 32 0x63b8658782b6748386728052873082b680738672805287b0873082b680738672805287b082b68672a37280528732a6b082b6865382536072653272a063b843b882b68653a253a372637265b05310321086ba53b7a8536072a6b071b0b2a072a0b370a3703170b41053b731b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_26_gram233_run0 : Option (Grid 12) := box30328_26_gram233_run0Rows.map Grid.ofRows
private theorem box30328_26_gram233_run0_eq : (box30328_26_gram232_left.bind (run row30328Orientation.signs 32 0x63b8658782b6748386728052873082b680738672805287b0873082b680738672805287b082b68672a37280528732a6b082b6865382536072653272a063b843b882b68653a253a372637265b05310321086ba53b7a8536072a6b071b0b2a072a0b370a3703170b41053b731b772b5a0b571a5b0a5ba75)) = box30328_26_gram233_run0 := by decide +kernel

private def box30328_26_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram233_run0.bind (run row30328Orientation.signs 27 0x63b8658782b6748386728052873082b680738672805287b0873082b680738672805287b082b68672a37280528732a6b082b686538253))).map Grid.toRows)
private def box30328_26_gram233_run32 : Option (Grid 12) := box30328_26_gram233_run32Rows.map Grid.ofRows
private theorem box30328_26_gram233_run32_eq : (box30328_26_gram233_run0.bind (run row30328Orientation.signs 27 0x63b8658782b6748386728052873082b680738672805287b0873082b680738672805287b082b68672a37280528732a6b082b686538253)) = box30328_26_gram233_run32 := by decide +kernel

private theorem box30328_26_gram233_run : box30328_26_gram232_left.bind (run row30328Orientation.signs 59 0x63b8658782b6748386728052873082b680738672805287b0873082b680738672805287b082b68672a37280528732a6b082b6865382536072653272a063b843b882b68653a253a372637265b05310321086ba53b7a8536072a6b071b0b2a072a0b370a3703170b41053b731b772b5a0b571a5b0a5ba75) = box30328_26_gram233_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x63b8658782b6748386728052873082b680738672805287b0873082b680738672805287b082b68672a37280528732a6b082b6865382536072653272a063b843b882b68653a253a372637265b05310321086ba53b7a8536072a6b071b0b2a072a0b370a3703170b41053b731b772b5a0b571a5b0a5ba75 box30328_26_gram233_run0_eq (box30328_26_gram233_run32_eq)

private def box30328_26_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram233_run32 0 0 0 5 (135206246471571) false).map Grid.toRows)
private def box30328_26_gram233_left : Option (Grid 12) := box30328_26_gram233_leftRows.map Grid.ofRows
private theorem box30328_26_gram233_left_eq : splitChild? row30328Orientation.signs box30328_26_gram233_run32 0 0 0 5 (135206246471571) false = box30328_26_gram233_left := by decide +kernel

private def box30328_26_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram233_run32 0 0 0 5 (135206246471571) true).map Grid.toRows)
private def box30328_26_gram233_right : Option (Grid 12) := box30328_26_gram233_rightRows.map Grid.ofRows
private theorem box30328_26_gram233_right_eq : splitChild? row30328Orientation.signs box30328_26_gram233_run32 0 0 0 5 (135206246471571) true = box30328_26_gram233_right := by decide +kernel

private def box30328_26_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram233_left.bind (run row30328Orientation.signs 32 0x43a2436242b1b4717461436164a963b842b6b486a4638653a25374824382a672a37263726172873265324271643187b0a6b071b072a0321064a982b6b0a574838253a48286726172b0528052a832a4324271a0514231a8503150215087305310))).map Grid.toRows)
private def box30328_26_gram234_run0 : Option (Grid 12) := box30328_26_gram234_run0Rows.map Grid.ofRows
private theorem box30328_26_gram234_run0_eq : (box30328_26_gram233_left.bind (run row30328Orientation.signs 32 0x43a2436242b1b4717461436164a963b842b6b486a4638653a25374824382a672a37263726172873265324271643187b0a6b071b072a0321064a982b6b0a574838253a48286726172b0528052a832a4324271a0514231a8503150215087305310)) = box30328_26_gram234_run0 := by decide +kernel

private def box30328_26_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram234_run0.bind (run row30328Orientation.signs 16 0x43a2436242b1b4717461436164a963b842b6b486a4638653a25374824382a672))).map Grid.toRows)
private def box30328_26_gram234_run32 : Option (Grid 12) := box30328_26_gram234_run32Rows.map Grid.ofRows
private theorem box30328_26_gram234_run32_eq : (box30328_26_gram234_run0.bind (run row30328Orientation.signs 16 0x43a2436242b1b4717461436164a963b842b6b486a4638653a25374824382a672)) = box30328_26_gram234_run32 := by decide +kernel

private theorem box30328_26_gram234_run : box30328_26_gram233_left.bind (run row30328Orientation.signs 48 0x43a2436242b1b4717461436164a963b842b6b486a4638653a25374824382a672a37263726172873265324271643187b0a6b071b072a0321064a982b6b0a574838253a48286726172b0528052a832a4324271a0514231a8503150215087305310) = box30328_26_gram234_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x43a2436242b1b4717461436164a963b842b6b486a4638653a25374824382a672a37263726172873265324271643187b0a6b071b072a0321064a982b6b0a574838253a48286726172b0528052a832a4324271a0514231a8503150215087305310 box30328_26_gram234_run0_eq (box30328_26_gram234_run32_eq)

def box30328_26_gram234 : Tree 12 := .close 48 0x43a2436242b1b4717461436164a963b842b6b486a4638653a25374824382a672a37263726172873265324271643187b0a6b071b072a0321064a982b6b0a574838253a48286726172b0528052a832a4324271a0514231a8503150215087305310
private theorem box30328_26_gram234_checked : box30328_26_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram233_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram234_run (by decide +kernel)

private def box30328_26_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram233_right.bind (run row30328Orientation.signs 32 0x72a442634382a47242b1b471427174616341643176b074b071b0b2a072a0a250b150321064a963b882b6a0b5b0a58653a48274826172b0526052a83265324271a05142314031a850315021505310))).map Grid.toRows)
private def box30328_26_gram235_run0 : Option (Grid 12) := box30328_26_gram235_run0Rows.map Grid.ofRows
private theorem box30328_26_gram235_run0_eq : (box30328_26_gram233_right.bind (run row30328Orientation.signs 32 0x72a442634382a47242b1b471427174616341643176b074b071b0b2a072a0a250b150321064a963b882b6a0b5b0a58653a48274826172b0526052a83265324271a05142314031a850315021505310)) = box30328_26_gram235_run0 := by decide +kernel

private def box30328_26_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram235_run0.bind (run row30328Orientation.signs 7 0x72a442634382a47242b1b4714271))).map Grid.toRows)
private def box30328_26_gram235_run32 : Option (Grid 12) := box30328_26_gram235_run32Rows.map Grid.ofRows
private theorem box30328_26_gram235_run32_eq : (box30328_26_gram235_run0.bind (run row30328Orientation.signs 7 0x72a442634382a47242b1b4714271)) = box30328_26_gram235_run32 := by decide +kernel

private theorem box30328_26_gram235_run : box30328_26_gram233_right.bind (run row30328Orientation.signs 39 0x72a442634382a47242b1b471427174616341643176b074b071b0b2a072a0a250b150321064a963b882b6a0b5b0a58653a48274826172b0526052a83265324271a05142314031a850315021505310) = box30328_26_gram235_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x72a442634382a47242b1b471427174616341643176b074b071b0b2a072a0a250b150321064a963b882b6a0b5b0a58653a48274826172b0526052a83265324271a05142314031a850315021505310 box30328_26_gram235_run0_eq (box30328_26_gram235_run32_eq)

def box30328_26_gram235 : Tree 12 := .close 39 0x72a442634382a47242b1b471427174616341643176b074b071b0b2a072a0a250b150321064a963b882b6a0b5b0a58653a48274826172b0526052a83265324271a05142314031a850315021505310
private theorem box30328_26_gram235_checked : box30328_26_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram233_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram235_run (by decide +kernel)

def box30328_26_gram233 : Tree 12 := .split 59 0x63b8658782b6748386728052873082b680738672805287b0873082b680738672805287b082b68672a37280528732a6b082b6865382536072653272a063b843b882b68653a253a372637265b05310321086ba53b7a8536072a6b071b0b2a072a0b370a3703170b41053b731b772b5a0b571a5b0a5ba75 0 5 (135206246471571) box30328_26_gram234 box30328_26_gram235
private theorem box30328_26_gram233_checked : box30328_26_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram232_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram233_run box30328_26_gram233_left_eq box30328_26_gram233_right_eq box30328_26_gram234_checked box30328_26_gram235_checked

private def box30328_26_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram232_right.bind (run row30328Orientation.signs 32 0x91849872917281728152873297a072a0825390a282b692a68653a25363a2a672a3726372a6b065b071b05310b2103210a0726072b07172a0a270b170317053b731b772b571a5ba75))).map Grid.toRows)
private def box30328_26_gram236_run0 : Option (Grid 12) := box30328_26_gram236_run0Rows.map Grid.ofRows
private theorem box30328_26_gram236_run0_eq : (box30328_26_gram232_right.bind (run row30328Orientation.signs 32 0x91849872917281728152873297a072a0825390a282b692a68653a25363a2a672a3726372a6b065b071b05310b2103210a0726072b07172a0a270b170317053b731b772b571a5ba75)) = box30328_26_gram236_run0 := by decide +kernel

private def box30328_26_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram236_run0.bind (run row30328Orientation.signs 4 0x9184987291728172))).map Grid.toRows)
private def box30328_26_gram236_run32 : Option (Grid 12) := box30328_26_gram236_run32Rows.map Grid.ofRows
private theorem box30328_26_gram236_run32_eq : (box30328_26_gram236_run0.bind (run row30328Orientation.signs 4 0x9184987291728172)) = box30328_26_gram236_run32 := by decide +kernel

private theorem box30328_26_gram236_run : box30328_26_gram232_right.bind (run row30328Orientation.signs 36 0x91849872917281728152873297a072a0825390a282b692a68653a25363a2a672a3726372a6b065b071b05310b2103210a0726072b07172a0a270b170317053b731b772b571a5ba75) = box30328_26_gram236_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x91849872917281728152873297a072a0825390a282b692a68653a25363a2a672a3726372a6b065b071b05310b2103210a0726072b07172a0a270b170317053b731b772b571a5ba75 box30328_26_gram236_run0_eq (box30328_26_gram236_run32_eq)

def box30328_26_gram236 : Tree 12 := .close 36 0x91849872917281728152873297a072a0825390a282b692a68653a25363a2a672a3726372a6b065b071b05310b2103210a0726072b07172a0a270b170317053b731b772b571a5ba75
private theorem box30328_26_gram236_checked : box30328_26_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram232_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram236_run (by decide +kernel)

def box30328_26_gram232 : Tree 12 := .split 8 0xb37071b0b3a0a370a0726072b07172a0 5 7 (-198587027290023) box30328_26_gram233 box30328_26_gram236
private theorem box30328_26_gram232_checked : box30328_26_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram231_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram232_run box30328_26_gram232_left_eq box30328_26_gram232_right_eq box30328_26_gram233_checked box30328_26_gram236_checked

private def box30328_26_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram231_right.bind (run row30328Orientation.signs 2 0xb3a0a370))).map Grid.toRows)
private def box30328_26_gram237_run0 : Option (Grid 12) := box30328_26_gram237_run0Rows.map Grid.ofRows
private theorem box30328_26_gram237_run0_eq : (box30328_26_gram231_right.bind (run row30328Orientation.signs 2 0xb3a0a370)) = box30328_26_gram237_run0 := by decide +kernel

private theorem box30328_26_gram237_run : box30328_26_gram231_right.bind (run row30328Orientation.signs 2 0xb3a0a370) = box30328_26_gram237_run0 :=
  box30328_26_gram237_run0_eq

private def box30328_26_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram237_run0 0 0 5 7 (-198587027290023) false).map Grid.toRows)
private def box30328_26_gram237_left : Option (Grid 12) := box30328_26_gram237_leftRows.map Grid.ofRows
private theorem box30328_26_gram237_left_eq : splitChild? row30328Orientation.signs box30328_26_gram237_run0 0 0 5 7 (-198587027290023) false = box30328_26_gram237_left := by decide +kernel

private def box30328_26_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram237_run0 0 0 5 7 (-198587027290023) true).map Grid.toRows)
private def box30328_26_gram237_right : Option (Grid 12) := box30328_26_gram237_rightRows.map Grid.ofRows
private theorem box30328_26_gram237_right_eq : splitChild? row30328Orientation.signs box30328_26_gram237_run0 0 0 5 7 (-198587027290023) true = box30328_26_gram237_right := by decide +kernel

private def box30328_26_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram237_left.bind (run row30328Orientation.signs 32 0x8073805285708750825085b78276807380528750873082768073867280528750873082b68073867280528750873082b686728052873282b686538253637265b06570321063b853b7607286a0b3703170823031b772b5a0b571a5b0a5ba758073a8538753a67260725370327072507150))).map Grid.toRows)
private def box30328_26_gram238_run0 : Option (Grid 12) := box30328_26_gram238_run0Rows.map Grid.ofRows
private theorem box30328_26_gram238_run0_eq : (box30328_26_gram237_left.bind (run row30328Orientation.signs 32 0x8073805285708750825085b78276807380528750873082768073867280528750873082b68073867280528750873082b686728052873282b686538253637265b06570321063b853b7607286a0b3703170823031b772b5a0b571a5b0a5ba758073a8538753a67260725370327072507150)) = box30328_26_gram238_run0 := by decide +kernel

private def box30328_26_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram238_run0.bind (run row30328Orientation.signs 24 0x8073805285708750825085b78276807380528750873082768073867280528750873082b68073867280528750873082b6))).map Grid.toRows)
private def box30328_26_gram238_run32 : Option (Grid 12) := box30328_26_gram238_run32Rows.map Grid.ofRows
private theorem box30328_26_gram238_run32_eq : (box30328_26_gram238_run0.bind (run row30328Orientation.signs 24 0x8073805285708750825085b78276807380528750873082768073867280528750873082b68073867280528750873082b6)) = box30328_26_gram238_run32 := by decide +kernel

private theorem box30328_26_gram238_run : box30328_26_gram237_left.bind (run row30328Orientation.signs 56 0x8073805285708750825085b78276807380528750873082768073867280528750873082b68073867280528750873082b686728052873282b686538253637265b06570321063b853b7607286a0b3703170823031b772b5a0b571a5b0a5ba758073a8538753a67260725370327072507150) = box30328_26_gram238_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x8073805285708750825085b78276807380528750873082768073867280528750873082b68073867280528750873082b686728052873282b686538253637265b06570321063b853b7607286a0b3703170823031b772b5a0b571a5b0a5ba758073a8538753a67260725370327072507150 box30328_26_gram238_run0_eq (box30328_26_gram238_run32_eq)

def box30328_26_gram238 : Tree 12 := .close 56 0x8073805285708750825085b78276807380528750873082768073867280528750873082b68073867280528750873082b686728052873282b686538253637265b06570321063b853b7607286a0b3703170823031b772b5a0b571a5b0a5ba758073a8538753a67260725370327072507150
private theorem box30328_26_gram238_checked : box30328_26_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram237_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram238_run (by decide +kernel)

private def box30328_26_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram237_right.bind (run row30328Orientation.signs 32 0xa0848073a053a4825382a8724081427142317480a850815031508730813082768765807372638653a25382535382a372805287328532653263b865878276876574838653a25353828732653263b8658782b68672873272a082b68653a253825365b086a065a063b8867382738073a853875363a2a3726372a6b05310321043b853b7607272a0b370317031b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_26_gram239_run0 : Option (Grid 12) := box30328_26_gram239_run0Rows.map Grid.ofRows
private theorem box30328_26_gram239_run0_eq : (box30328_26_gram237_right.bind (run row30328Orientation.signs 32 0xa0848073a053a4825382a8724081427142317480a850815031508730813082768765807372638653a25382535382a372805287328532653263b865878276876574838653a25353828732653263b8658782b68672873272a082b68653a253825365b086a065a063b8867382738073a853875363a2a3726372a6b05310321043b853b7607272a0b370317031b772b5a0b571a5b0a5ba75)) = box30328_26_gram239_run0 := by decide +kernel

private def box30328_26_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram239_run0.bind (run row30328Orientation.signs 32 0xa0848073a053a4825382a8724081427142317480a850815031508730813082768765807372638653a25382535382a372805287328532653263b865878276876574838653a25353828732653263b8658782b686728732))).map Grid.toRows)
private def box30328_26_gram239_run32 : Option (Grid 12) := box30328_26_gram239_run32Rows.map Grid.ofRows
private theorem box30328_26_gram239_run32_eq : (box30328_26_gram239_run0.bind (run row30328Orientation.signs 32 0xa0848073a053a4825382a8724081427142317480a850815031508730813082768765807372638653a25382535382a372805287328532653263b865878276876574838653a25353828732653263b8658782b686728732)) = box30328_26_gram239_run32 := by decide +kernel

private def box30328_26_gram239_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram239_run32.bind (run row30328Orientation.signs 11 0xa0848073a053a4825382a8724081427142317480a850))).map Grid.toRows)
private def box30328_26_gram239_run64 : Option (Grid 12) := box30328_26_gram239_run64Rows.map Grid.ofRows
private theorem box30328_26_gram239_run64_eq : (box30328_26_gram239_run32.bind (run row30328Orientation.signs 11 0xa0848073a053a4825382a8724081427142317480a850)) = box30328_26_gram239_run64 := by decide +kernel

private theorem box30328_26_gram239_run : box30328_26_gram237_right.bind (run row30328Orientation.signs 75 0xa0848073a053a4825382a8724081427142317480a850815031508730813082768765807372638653a25382535382a372805287328532653263b865878276876574838653a25353828732653263b8658782b68672873272a082b68653a253825365b086a065a063b8867382738073a853875363a2a3726372a6b05310321043b853b7607272a0b370317031b772b5a0b571a5b0a5ba75) = box30328_26_gram239_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0xa0848073a053a4825382a8724081427142317480a850815031508730813082768765807372638653a25382535382a372805287328532653263b865878276876574838653a25353828732653263b8658782b68672873272a082b68653a253825365b086a065a063b8867382738073a853875363a2a3726372a6b05310321043b853b7607272a0b370317031b772b5a0b571a5b0a5ba75 box30328_26_gram239_run0_eq (run_from_eq row30328Orientation.signs 32 11 0xa0848073a053a4825382a8724081427142317480a850815031508730813082768765807372638653a25382535382a372805287328532653263b865878276876574838653a25353828732653263b8658782b686728732 box30328_26_gram239_run32_eq (box30328_26_gram239_run64_eq))

def box30328_26_gram239 : Tree 12 := .close 75 0xa0848073a053a4825382a8724081427142317480a850815031508730813082768765807372638653a25382535382a372805287328532653263b865878276876574838653a25353828732653263b8658782b68672873272a082b68653a253825365b086a065a063b8867382738073a853875363a2a3726372a6b05310321043b853b7607272a0b370317031b772b5a0b571a5b0a5ba75
private theorem box30328_26_gram239_checked : box30328_26_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram237_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram239_run (by decide +kernel)

def box30328_26_gram237 : Tree 12 := .split 2 0xb3a0a370 5 7 (-198587027290023) box30328_26_gram238 box30328_26_gram239
private theorem box30328_26_gram237_checked : box30328_26_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram231_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram237_run box30328_26_gram237_left_eq box30328_26_gram237_right_eq box30328_26_gram238_checked box30328_26_gram239_checked

def box30328_26_gram231 : Tree 12 := .split 15 0x71b072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0524251a0512150 0 7 (84273847033508) box30328_26_gram232 box30328_26_gram237
theorem box30328_26_gram231_checked : box30328_26_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram215_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram231_run box30328_26_gram231_left_eq box30328_26_gram231_right_eq box30328_26_gram232_checked box30328_26_gram237_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
