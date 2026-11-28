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
private def box30328_26_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram245_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram246_run0 : Option (Grid 12) := box30328_26_gram246_run0Rows.map Grid.ofRows
private theorem box30328_26_gram246_run0_eq : (box30328_26_gram245_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_26_gram246_run0 := by decide +kernel

private theorem box30328_26_gram246_run : box30328_26_gram245_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_26_gram246_run0 :=
  box30328_26_gram246_run0_eq

private def box30328_26_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram246_run0 0 0 0 5 (152183712950925) false).map Grid.toRows)
private def box30328_26_gram246_left : Option (Grid 12) := box30328_26_gram246_leftRows.map Grid.ofRows
private theorem box30328_26_gram246_left_eq : splitChild? row30328Orientation.signs box30328_26_gram246_run0 0 0 0 5 (152183712950925) false = box30328_26_gram246_left := by decide +kernel

private def box30328_26_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram246_run0 0 0 0 5 (152183712950925) true).map Grid.toRows)
private def box30328_26_gram246_right : Option (Grid 12) := box30328_26_gram246_rightRows.map Grid.ofRows
private theorem box30328_26_gram246_right_eq : splitChild? row30328Orientation.signs box30328_26_gram246_run0 0 0 0 5 (152183712950925) true = box30328_26_gram246_right := by decide +kernel

private def box30328_26_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram246_left.bind (run row30328Orientation.signs 9 0x6372b3a032a0a370a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_26_gram247_run0 : Option (Grid 12) := box30328_26_gram247_run0Rows.map Grid.ofRows
private theorem box30328_26_gram247_run0_eq : (box30328_26_gram246_left.bind (run row30328Orientation.signs 9 0x6372b3a032a0a370a0b5b0a5b052a0512150)) = box30328_26_gram247_run0 := by decide +kernel

private theorem box30328_26_gram247_run : box30328_26_gram246_left.bind (run row30328Orientation.signs 9 0x6372b3a032a0a370a0b5b0a5b052a0512150) = box30328_26_gram247_run0 :=
  box30328_26_gram247_run0_eq

private def box30328_26_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram247_run0 0 0 0 7 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram247_left : Option (Grid 12) := box30328_26_gram247_leftRows.map Grid.ofRows
private theorem box30328_26_gram247_left_eq : splitChild? row30328Orientation.signs box30328_26_gram247_run0 0 0 0 7 (84273847033508) false = box30328_26_gram247_left := by decide +kernel

private def box30328_26_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram247_run0 0 0 0 7 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram247_right : Option (Grid 12) := box30328_26_gram247_rightRows.map Grid.ofRows
private theorem box30328_26_gram247_right_eq : splitChild? row30328Orientation.signs box30328_26_gram247_run0 0 0 0 7 (84273847033508) true = box30328_26_gram247_right := by decide +kernel

private def box30328_26_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram247_left.bind (run row30328Orientation.signs 11 0x637043b8b370b41031b7b0a5607271b0b3a0ba70a370))).map Grid.toRows)
private def box30328_26_gram248_run0 : Option (Grid 12) := box30328_26_gram248_run0Rows.map Grid.ofRows
private theorem box30328_26_gram248_run0_eq : (box30328_26_gram247_left.bind (run row30328Orientation.signs 11 0x637043b8b370b41031b7b0a5607271b0b3a0ba70a370)) = box30328_26_gram248_run0 := by decide +kernel

private theorem box30328_26_gram248_run : box30328_26_gram247_left.bind (run row30328Orientation.signs 11 0x637043b8b370b41031b7b0a5607271b0b3a0ba70a370) = box30328_26_gram248_run0 :=
  box30328_26_gram248_run0_eq

private def box30328_26_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram248_run0 0 0 5 7 (-198587027290023) false).map Grid.toRows)
private def box30328_26_gram248_left : Option (Grid 12) := box30328_26_gram248_leftRows.map Grid.ofRows
private theorem box30328_26_gram248_left_eq : splitChild? row30328Orientation.signs box30328_26_gram248_run0 0 0 5 7 (-198587027290023) false = box30328_26_gram248_left := by decide +kernel

private def box30328_26_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram248_run0 0 0 5 7 (-198587027290023) true).map Grid.toRows)
private def box30328_26_gram248_right : Option (Grid 12) := box30328_26_gram248_rightRows.map Grid.ofRows
private theorem box30328_26_gram248_right_eq : splitChild? row30328Orientation.signs box30328_26_gram248_run0 0 0 5 7 (-198587027290023) true = box30328_26_gram248_right := by decide +kernel

private def box30328_26_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram248_left.bind (run row30328Orientation.signs 32 0x619491849864813064a9917280526431a6b086b0a48063b882b680b697a692a68073a853875386538253a672617260724031a8b0a6b065b0637031703150823063b853b772b5a0b571a5b0a5ba7586738073875360725370327072507150))).map Grid.toRows)
private def box30328_26_gram249_run0 : Option (Grid 12) := box30328_26_gram249_run0Rows.map Grid.ofRows
private theorem box30328_26_gram249_run0_eq : (box30328_26_gram248_left.bind (run row30328Orientation.signs 32 0x619491849864813064a9917280526431a6b086b0a48063b882b680b697a692a68073a853875386538253a672617260724031a8b0a6b065b0637031703150823063b853b772b5a0b571a5b0a5ba7586738073875360725370327072507150)) = box30328_26_gram249_run0 := by decide +kernel

private def box30328_26_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram249_run0.bind (run row30328Orientation.signs 15 0x619491849864813064a9917280526431a6b086b0a48063b882b680b697a6))).map Grid.toRows)
private def box30328_26_gram249_run32 : Option (Grid 12) := box30328_26_gram249_run32Rows.map Grid.ofRows
private theorem box30328_26_gram249_run32_eq : (box30328_26_gram249_run0.bind (run row30328Orientation.signs 15 0x619491849864813064a9917280526431a6b086b0a48063b882b680b697a6)) = box30328_26_gram249_run32 := by decide +kernel

private theorem box30328_26_gram249_run : box30328_26_gram248_left.bind (run row30328Orientation.signs 47 0x619491849864813064a9917280526431a6b086b0a48063b882b680b697a692a68073a853875386538253a672617260724031a8b0a6b065b0637031703150823063b853b772b5a0b571a5b0a5ba7586738073875360725370327072507150) = box30328_26_gram249_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x619491849864813064a9917280526431a6b086b0a48063b882b680b697a692a68073a853875386538253a672617260724031a8b0a6b065b0637031703150823063b853b772b5a0b571a5b0a5ba7586738073875360725370327072507150 box30328_26_gram249_run0_eq (box30328_26_gram249_run32_eq)

def box30328_26_gram249 : Tree 12 := .close 47 0x619491849864813064a9917280526431a6b086b0a48063b882b680b697a692a68073a853875386538253a672617260724031a8b0a6b065b0637031703150823063b853b772b5a0b571a5b0a5ba7586738073875360725370327072507150
private theorem box30328_26_gram249_checked : box30328_26_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram248_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram249_run (by decide +kernel)

private def box30328_26_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram248_right.bind (run row30328Orientation.signs 32 0x9184987291728152873297a0813082b68653825390a2a0728052653263b882b692a6827387538653a25363a2a672a3726372a6b065b05310321086baa8536072b071a6b072a0317053b731b772b5a0b571a5ba75))).map Grid.toRows)
private def box30328_26_gram250_run0 : Option (Grid 12) := box30328_26_gram250_run0Rows.map Grid.ofRows
private theorem box30328_26_gram250_run0_eq : (box30328_26_gram248_right.bind (run row30328Orientation.signs 32 0x9184987291728152873297a0813082b68653825390a2a0728052653263b882b692a6827387538653a25363a2a672a3726372a6b065b05310321086baa8536072b071a6b072a0317053b731b772b5a0b571a5ba75)) = box30328_26_gram250_run0 := by decide +kernel

private def box30328_26_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram250_run0.bind (run row30328Orientation.signs 10 0x9184987291728152873297a0813082b686538253))).map Grid.toRows)
private def box30328_26_gram250_run32 : Option (Grid 12) := box30328_26_gram250_run32Rows.map Grid.ofRows
private theorem box30328_26_gram250_run32_eq : (box30328_26_gram250_run0.bind (run row30328Orientation.signs 10 0x9184987291728152873297a0813082b686538253)) = box30328_26_gram250_run32 := by decide +kernel

private theorem box30328_26_gram250_run : box30328_26_gram248_right.bind (run row30328Orientation.signs 42 0x9184987291728152873297a0813082b68653825390a2a0728052653263b882b692a6827387538653a25363a2a672a3726372a6b065b05310321086baa8536072b071a6b072a0317053b731b772b5a0b571a5ba75) = box30328_26_gram250_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x9184987291728152873297a0813082b68653825390a2a0728052653263b882b692a6827387538653a25363a2a672a3726372a6b065b05310321086baa8536072b071a6b072a0317053b731b772b5a0b571a5ba75 box30328_26_gram250_run0_eq (box30328_26_gram250_run32_eq)

def box30328_26_gram250 : Tree 12 := .close 42 0x9184987291728152873297a0813082b68653825390a2a0728052653263b882b692a6827387538653a25363a2a672a3726372a6b065b05310321086baa8536072b071a6b072a0317053b731b772b5a0b571a5ba75
private theorem box30328_26_gram250_checked : box30328_26_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram248_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram250_run (by decide +kernel)

def box30328_26_gram248 : Tree 12 := .split 11 0x637043b8b370b41031b7b0a5607271b0b3a0ba70a370 5 7 (-198587027290023) box30328_26_gram249 box30328_26_gram250
private theorem box30328_26_gram248_checked : box30328_26_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram247_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram248_run box30328_26_gram248_left_eq box30328_26_gram248_right_eq box30328_26_gram249_checked box30328_26_gram250_checked

private def box30328_26_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram247_right.bind (run row30328Orientation.signs 11 0x823053b780738753a6726072b370a370537072507150))).map Grid.toRows)
private def box30328_26_gram251_run0 : Option (Grid 12) := box30328_26_gram251_run0Rows.map Grid.ofRows
private theorem box30328_26_gram251_run0_eq : (box30328_26_gram247_right.bind (run row30328Orientation.signs 11 0x823053b780738753a6726072b370a370537072507150)) = box30328_26_gram251_run0 := by decide +kernel

private theorem box30328_26_gram251_run : box30328_26_gram247_right.bind (run row30328Orientation.signs 11 0x823053b780738753a6726072b370a370537072507150) = box30328_26_gram251_run0 :=
  box30328_26_gram251_run0_eq

private def box30328_26_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram251_run0 0 0 5 7 (-198587027290023) false).map Grid.toRows)
private def box30328_26_gram251_left : Option (Grid 12) := box30328_26_gram251_leftRows.map Grid.ofRows
private theorem box30328_26_gram251_left_eq : splitChild? row30328Orientation.signs box30328_26_gram251_run0 0 0 5 7 (-198587027290023) false = box30328_26_gram251_left := by decide +kernel

private def box30328_26_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram251_run0 0 0 5 7 (-198587027290023) true).map Grid.toRows)
private def box30328_26_gram251_right : Option (Grid 12) := box30328_26_gram251_rightRows.map Grid.ofRows
private theorem box30328_26_gram251_right_eq : splitChild? row30328Orientation.signs box30328_26_gram251_run0 0 0 5 7 (-198587027290023) true = box30328_26_gram251_right := by decide +kernel

private def box30328_26_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram251_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram252_run0 : Option (Grid 12) := box30328_26_gram252_run0Rows.map Grid.ofRows
private theorem box30328_26_gram252_run0_eq : (box30328_26_gram251_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram252_run0 := by decide +kernel

private theorem box30328_26_gram252_run : box30328_26_gram251_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram252_run0 :=
  box30328_26_gram252_run0_eq

def box30328_26_gram252 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram252_checked : box30328_26_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram251_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram252_run (by decide +kernel)

private def box30328_26_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram251_right.bind (run row30328Orientation.signs 32 0x60516021652061a9918460739872a6729172617260728152637087508730813063b882b672b56073865397a280526532b2a063b882b692a6807387538653a2538253a372a6b065b063705310321063b853b7a25365b2a67265726072a1b086a0b2a032a0b370a370317031b772b5a0b571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_26_gram253_run0 : Option (Grid 12) := box30328_26_gram253_run0Rows.map Grid.ofRows
private theorem box30328_26_gram253_run0_eq : (box30328_26_gram251_right.bind (run row30328Orientation.signs 32 0x60516021652061a9918460739872a6729172617260728152637087508730813063b882b672b56073865397a280526532b2a063b882b692a6807387538653a2538253a372a6b065b063705310321063b853b7a25365b2a67265726072a1b086a0b2a032a0b370a370317031b772b5a0b571a5b0a5ba758073a85387535370)) = box30328_26_gram253_run0 := by decide +kernel

private def box30328_26_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram253_run0.bind (run row30328Orientation.signs 31 0x60516021652061a9918460739872a6729172617260728152637087508730813063b882b672b56073865397a280526532b2a063b882b692a6807387538653))).map Grid.toRows)
private def box30328_26_gram253_run32 : Option (Grid 12) := box30328_26_gram253_run32Rows.map Grid.ofRows
private theorem box30328_26_gram253_run32_eq : (box30328_26_gram253_run0.bind (run row30328Orientation.signs 31 0x60516021652061a9918460739872a6729172617260728152637087508730813063b882b672b56073865397a280526532b2a063b882b692a6807387538653)) = box30328_26_gram253_run32 := by decide +kernel

private theorem box30328_26_gram253_run : box30328_26_gram251_right.bind (run row30328Orientation.signs 63 0x60516021652061a9918460739872a6729172617260728152637087508730813063b882b672b56073865397a280526532b2a063b882b692a6807387538653a2538253a372a6b065b063705310321063b853b7a25365b2a67265726072a1b086a0b2a032a0b370a370317031b772b5a0b571a5b0a5ba758073a85387535370) = box30328_26_gram253_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x60516021652061a9918460739872a6729172617260728152637087508730813063b882b672b56073865397a280526532b2a063b882b692a6807387538653a2538253a372a6b065b063705310321063b853b7a25365b2a67265726072a1b086a0b2a032a0b370a370317031b772b5a0b571a5b0a5ba758073a85387535370 box30328_26_gram253_run0_eq (box30328_26_gram253_run32_eq)

def box30328_26_gram253 : Tree 12 := .close 63 0x60516021652061a9918460739872a6729172617260728152637087508730813063b882b672b56073865397a280526532b2a063b882b692a6807387538653a2538253a372a6b065b063705310321063b853b7a25365b2a67265726072a1b086a0b2a032a0b370a370317031b772b5a0b571a5b0a5ba758073a85387535370
private theorem box30328_26_gram253_checked : box30328_26_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram251_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram253_run (by decide +kernel)

def box30328_26_gram251 : Tree 12 := .split 11 0x823053b780738753a6726072b370a370537072507150 5 7 (-198587027290023) box30328_26_gram252 box30328_26_gram253
private theorem box30328_26_gram251_checked : box30328_26_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram247_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram251_run box30328_26_gram251_left_eq box30328_26_gram251_right_eq box30328_26_gram252_checked box30328_26_gram253_checked

def box30328_26_gram247 : Tree 12 := .split 9 0x6372b3a032a0a370a0b5b0a5b052a0512150 0 7 (84273847033508) box30328_26_gram248 box30328_26_gram251
private theorem box30328_26_gram247_checked : box30328_26_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram246_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram247_run box30328_26_gram247_left_eq box30328_26_gram247_right_eq box30328_26_gram248_checked box30328_26_gram251_checked

private def box30328_26_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram246_right.bind (run row30328Orientation.signs 20 0x82a0b0a5a051a1b08230a0b5b0a58073a85387536372b052b271a051405153703270725071502150))).map Grid.toRows)
private def box30328_26_gram254_run0 : Option (Grid 12) := box30328_26_gram254_run0Rows.map Grid.ofRows
private theorem box30328_26_gram254_run0_eq : (box30328_26_gram246_right.bind (run row30328Orientation.signs 20 0x82a0b0a5a051a1b08230a0b5b0a58073a85387536372b052b271a051405153703270725071502150)) = box30328_26_gram254_run0 := by decide +kernel

private theorem box30328_26_gram254_run : box30328_26_gram246_right.bind (run row30328Orientation.signs 20 0x82a0b0a5a051a1b08230a0b5b0a58073a85387536372b052b271a051405153703270725071502150) = box30328_26_gram254_run0 :=
  box30328_26_gram254_run0_eq

private def box30328_26_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram254_run0 0 0 0 7 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram254_left : Option (Grid 12) := box30328_26_gram254_leftRows.map Grid.ofRows
private theorem box30328_26_gram254_left_eq : splitChild? row30328Orientation.signs box30328_26_gram254_run0 0 0 0 7 (84273847033508) false = box30328_26_gram254_left := by decide +kernel

private def box30328_26_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram254_run0 0 0 0 7 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram254_right : Option (Grid 12) := box30328_26_gram254_rightRows.map Grid.ofRows
private theorem box30328_26_gram254_right_eq : splitChild? row30328Orientation.signs box30328_26_gram254_run0 0 0 0 7 (84273847033508) true = box30328_26_gram254_right := by decide +kernel

private def box30328_26_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram254_left.bind (run row30328Orientation.signs 32 0x421042b640b660524081b4716471746161b074808150813064a96587608780738052a480a870a8508750873082b674838073867280528750873082b686538052653263b882b6865382535310321063b853b7a6b065b086a06570b3706370317031208073a8538753a67261726072b3a0a3705370327072507150))).map Grid.toRows)
private def box30328_26_gram255_run0 : Option (Grid 12) := box30328_26_gram255_run0Rows.map Grid.ofRows
private theorem box30328_26_gram255_run0_eq : (box30328_26_gram254_left.bind (run row30328Orientation.signs 32 0x421042b640b660524081b4716471746161b074808150813064a96587608780738052a480a870a8508750873082b674838073867280528750873082b686538052653263b882b6865382535310321063b853b7a6b065b086a06570b3706370317031208073a8538753a67261726072b3a0a3705370327072507150)) = box30328_26_gram255_run0 := by decide +kernel

private def box30328_26_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram255_run0.bind (run row30328Orientation.signs 29 0x421042b640b660524081b4716471746161b074808150813064a96587608780738052a480a870a8508750873082b6748380738672805287508730))).map Grid.toRows)
private def box30328_26_gram255_run32 : Option (Grid 12) := box30328_26_gram255_run32Rows.map Grid.ofRows
private theorem box30328_26_gram255_run32_eq : (box30328_26_gram255_run0.bind (run row30328Orientation.signs 29 0x421042b640b660524081b4716471746161b074808150813064a96587608780738052a480a870a8508750873082b6748380738672805287508730)) = box30328_26_gram255_run32 := by decide +kernel

private theorem box30328_26_gram255_run : box30328_26_gram254_left.bind (run row30328Orientation.signs 61 0x421042b640b660524081b4716471746161b074808150813064a96587608780738052a480a870a8508750873082b674838073867280528750873082b686538052653263b882b6865382535310321063b853b7a6b065b086a06570b3706370317031208073a8538753a67261726072b3a0a3705370327072507150) = box30328_26_gram255_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x421042b640b660524081b4716471746161b074808150813064a96587608780738052a480a870a8508750873082b674838073867280528750873082b686538052653263b882b6865382535310321063b853b7a6b065b086a06570b3706370317031208073a8538753a67261726072b3a0a3705370327072507150 box30328_26_gram255_run0_eq (box30328_26_gram255_run32_eq)

def box30328_26_gram255 : Tree 12 := .close 61 0x421042b640b660524081b4716471746161b074808150813064a96587608780738052a480a870a8508750873082b674838073867280528750873082b686538052653263b882b6865382535310321063b853b7a6b065b086a06570b3706370317031208073a8538753a67261726072b3a0a3705370327072507150
private theorem box30328_26_gram255_checked : box30328_26_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram254_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram255_run (by decide +kernel)

private def box30328_26_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram254_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram256_run0 : Option (Grid 12) := box30328_26_gram256_run0Rows.map Grid.ofRows
private theorem box30328_26_gram256_run0_eq : (box30328_26_gram254_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram256_run0 := by decide +kernel

private theorem box30328_26_gram256_run : box30328_26_gram254_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram256_run0 :=
  box30328_26_gram256_run0_eq

def box30328_26_gram256 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram256_checked : box30328_26_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram254_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram256_run (by decide +kernel)

def box30328_26_gram254 : Tree 12 := .split 20 0x82a0b0a5a051a1b08230a0b5b0a58073a85387536372b052b271a051405153703270725071502150 0 7 (84273847033508) box30328_26_gram255 box30328_26_gram256
private theorem box30328_26_gram254_checked : box30328_26_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram246_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram254_run box30328_26_gram254_left_eq box30328_26_gram254_right_eq box30328_26_gram255_checked box30328_26_gram256_checked

def box30328_26_gram246 : Tree 12 := .split 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 5 (152183712950925) box30328_26_gram247 box30328_26_gram254
theorem box30328_26_gram246_checked : box30328_26_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram245_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram246_run box30328_26_gram246_left_eq box30328_26_gram246_right_eq box30328_26_gram247_checked box30328_26_gram254_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
