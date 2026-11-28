module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_24_gram245_run : box30328_24_gram244_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram244_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram244_left

private def box30328_24_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram244_left 0 0 5 7 (-187768606334403) false).map Grid.toRows)
private def box30328_24_gram245_left : Option (Grid 12) := box30328_24_gram245_leftRows.map Grid.ofRows
private theorem box30328_24_gram245_left_eq : splitChild? row30328Orientation.signs box30328_24_gram244_left 0 0 5 7 (-187768606334403) false = box30328_24_gram245_left := by decide +kernel

private def box30328_24_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram244_left 0 0 5 7 (-187768606334403) true).map Grid.toRows)
private def box30328_24_gram245_right : Option (Grid 12) := box30328_24_gram245_rightRows.map Grid.ofRows
private theorem box30328_24_gram245_right_eq : splitChild? row30328Orientation.signs box30328_24_gram244_left 0 0 5 7 (-187768606334403) true = box30328_24_gram245_right := by decide +kernel

private def box30328_24_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram245_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram246_run0 : Option (Grid 12) := box30328_24_gram246_run0Rows.map Grid.ofRows
private theorem box30328_24_gram246_run0_eq : (box30328_24_gram245_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_24_gram246_run0 := by decide +kernel

private theorem box30328_24_gram246_run : box30328_24_gram245_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_24_gram246_run0 :=
  box30328_24_gram246_run0_eq

private def box30328_24_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram246_run0 0 0 0 5 (151587809946824) false).map Grid.toRows)
private def box30328_24_gram246_left : Option (Grid 12) := box30328_24_gram246_leftRows.map Grid.ofRows
private theorem box30328_24_gram246_left_eq : splitChild? row30328Orientation.signs box30328_24_gram246_run0 0 0 0 5 (151587809946824) false = box30328_24_gram246_left := by decide +kernel

private def box30328_24_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram246_run0 0 0 0 5 (151587809946824) true).map Grid.toRows)
private def box30328_24_gram246_right : Option (Grid 12) := box30328_24_gram246_rightRows.map Grid.ofRows
private theorem box30328_24_gram246_right_eq : splitChild? row30328Orientation.signs box30328_24_gram246_run0 0 0 0 5 (151587809946824) true = box30328_24_gram246_right := by decide +kernel

private def box30328_24_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram246_left.bind (run row30328Orientation.signs 11 0x6372a1b0b3a032a0a370ba50a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_24_gram247_run0 : Option (Grid 12) := box30328_24_gram247_run0Rows.map Grid.ofRows
private theorem box30328_24_gram247_run0_eq : (box30328_24_gram246_left.bind (run row30328Orientation.signs 11 0x6372a1b0b3a032a0a370ba50a0b5b0a5b052a0512150)) = box30328_24_gram247_run0 := by decide +kernel

private theorem box30328_24_gram247_run : box30328_24_gram246_left.bind (run row30328Orientation.signs 11 0x6372a1b0b3a032a0a370ba50a0b5b0a5b052a0512150) = box30328_24_gram247_run0 :=
  box30328_24_gram247_run0_eq

private def box30328_24_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram247_run0 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram247_left : Option (Grid 12) := box30328_24_gram247_leftRows.map Grid.ofRows
private theorem box30328_24_gram247_left_eq : splitChild? row30328Orientation.signs box30328_24_gram247_run0 0 0 0 7 (83406183512805) false = box30328_24_gram247_left := by decide +kernel

private def box30328_24_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram247_run0 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram247_right : Option (Grid 12) := box30328_24_gram247_rightRows.map Grid.ofRows
private theorem box30328_24_gram247_right_eq : splitChild? row30328Orientation.signs box30328_24_gram247_run0 0 0 0 7 (83406183512805) true = box30328_24_gram247_right := by decide +kernel

private def box30328_24_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram247_left.bind (run row30328Orientation.signs 18 0x825382308073a85387535310321053b765a0a3706370317031b7a672607271b072a0b370))).map Grid.toRows)
private def box30328_24_gram248_run0 : Option (Grid 12) := box30328_24_gram248_run0Rows.map Grid.ofRows
private theorem box30328_24_gram248_run0_eq : (box30328_24_gram247_left.bind (run row30328Orientation.signs 18 0x825382308073a85387535310321053b765a0a3706370317031b7a672607271b072a0b370)) = box30328_24_gram248_run0 := by decide +kernel

private theorem box30328_24_gram248_run : box30328_24_gram247_left.bind (run row30328Orientation.signs 18 0x825382308073a85387535310321053b765a0a3706370317031b7a672607271b072a0b370) = box30328_24_gram248_run0 :=
  box30328_24_gram248_run0_eq

private def box30328_24_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram248_run0 0 0 5 7 (-198087219154788) false).map Grid.toRows)
private def box30328_24_gram248_left : Option (Grid 12) := box30328_24_gram248_leftRows.map Grid.ofRows
private theorem box30328_24_gram248_left_eq : splitChild? row30328Orientation.signs box30328_24_gram248_run0 0 0 5 7 (-198087219154788) false = box30328_24_gram248_left := by decide +kernel

private def box30328_24_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram248_run0 0 0 5 7 (-198087219154788) true).map Grid.toRows)
private def box30328_24_gram248_right : Option (Grid 12) := box30328_24_gram248_rightRows.map Grid.ofRows
private theorem box30328_24_gram248_right_eq : splitChild? row30328Orientation.signs box30328_24_gram248_run0 0 0 5 7 (-198087219154788) true = box30328_24_gram248_right := by decide +kernel

private def box30328_24_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram248_left.bind (run row30328Orientation.signs 32 0x61a9918498729172617287b0a6b097a072a08730813082b692a690a2a672867260728052873282b692a672b58653a253a6b065b0a1b071b0a370317063b853b7a0b571a5b0a5ba75867380738753))).map Grid.toRows)
private def box30328_24_gram249_run0 : Option (Grid 12) := box30328_24_gram249_run0Rows.map Grid.ofRows
private theorem box30328_24_gram249_run0_eq : (box30328_24_gram248_left.bind (run row30328Orientation.signs 32 0x61a9918498729172617287b0a6b097a072a08730813082b692a690a2a672867260728052873282b692a672b58653a253a6b065b0a1b071b0a370317063b853b7a0b571a5b0a5ba75867380738753)) = box30328_24_gram249_run0 := by decide +kernel

private def box30328_24_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram249_run0.bind (run row30328Orientation.signs 7 0x61a9918498729172617287b0a6b0))).map Grid.toRows)
private def box30328_24_gram249_run32 : Option (Grid 12) := box30328_24_gram249_run32Rows.map Grid.ofRows
private theorem box30328_24_gram249_run32_eq : (box30328_24_gram249_run0.bind (run row30328Orientation.signs 7 0x61a9918498729172617287b0a6b0)) = box30328_24_gram249_run32 := by decide +kernel

private theorem box30328_24_gram249_run : box30328_24_gram248_left.bind (run row30328Orientation.signs 39 0x61a9918498729172617287b0a6b097a072a08730813082b692a690a2a672867260728052873282b692a672b58653a253a6b065b0a1b071b0a370317063b853b7a0b571a5b0a5ba75867380738753) = box30328_24_gram249_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x61a9918498729172617287b0a6b097a072a08730813082b692a690a2a672867260728052873282b692a672b58653a253a6b065b0a1b071b0a370317063b853b7a0b571a5b0a5ba75867380738753 box30328_24_gram249_run0_eq (box30328_24_gram249_run32_eq)

def box30328_24_gram249 : Tree 12 := .close 39 0x61a9918498729172617287b0a6b097a072a08730813082b692a690a2a672867260728052873282b692a672b58653a253a6b065b0a1b071b0a370317063b853b7a0b571a5b0a5ba75867380738753
private theorem box30328_24_gram249_checked : box30328_24_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram248_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram249_run (by decide +kernel)

private def box30328_24_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram248_right.bind (run row30328Orientation.signs 32 0x91849872917287628152873271b097a072a0813082b692a68653a253825390a280526532a6b05310321063b882b692a68653a6726572a3726372a0726072b071a6b065b071b086a072a0a270317072b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_24_gram250_run0 : Option (Grid 12) := box30328_24_gram250_run0Rows.map Grid.ofRows
private theorem box30328_24_gram250_run0_eq : (box30328_24_gram248_right.bind (run row30328Orientation.signs 32 0x91849872917287628152873271b097a072a0813082b692a68653a253825390a280526532a6b05310321063b882b692a68653a6726572a3726372a0726072b071a6b065b071b086a072a0a270317072b5a0b571a5b0a5ba75)) = box30328_24_gram250_run0 := by decide +kernel

private def box30328_24_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram250_run0.bind (run row30328Orientation.signs 12 0x91849872917287628152873271b097a072a0813082b692a6))).map Grid.toRows)
private def box30328_24_gram250_run32 : Option (Grid 12) := box30328_24_gram250_run32Rows.map Grid.ofRows
private theorem box30328_24_gram250_run32_eq : (box30328_24_gram250_run0.bind (run row30328Orientation.signs 12 0x91849872917287628152873271b097a072a0813082b692a6)) = box30328_24_gram250_run32 := by decide +kernel

private theorem box30328_24_gram250_run : box30328_24_gram248_right.bind (run row30328Orientation.signs 44 0x91849872917287628152873271b097a072a0813082b692a68653a253825390a280526532a6b05310321063b882b692a68653a6726572a3726372a0726072b071a6b065b071b086a072a0a270317072b5a0b571a5b0a5ba75) = box30328_24_gram250_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x91849872917287628152873271b097a072a0813082b692a68653a253825390a280526532a6b05310321063b882b692a68653a6726572a3726372a0726072b071a6b065b071b086a072a0a270317072b5a0b571a5b0a5ba75 box30328_24_gram250_run0_eq (box30328_24_gram250_run32_eq)

def box30328_24_gram250 : Tree 12 := .close 44 0x91849872917287628152873271b097a072a0813082b692a68653a253825390a280526532a6b05310321063b882b692a68653a6726572a3726372a0726072b071a6b065b071b086a072a0a270317072b5a0b571a5b0a5ba75
private theorem box30328_24_gram250_checked : box30328_24_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram248_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram250_run (by decide +kernel)

def box30328_24_gram248 : Tree 12 := .split 18 0x825382308073a85387535310321053b765a0a3706370317031b7a672607271b072a0b370 5 7 (-198087219154788) box30328_24_gram249 box30328_24_gram250
private theorem box30328_24_gram248_checked : box30328_24_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram247_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram248_run box30328_24_gram248_left_eq box30328_24_gram248_right_eq box30328_24_gram249_checked box30328_24_gram250_checked

private def box30328_24_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram247_right.bind (run row30328Orientation.signs 3 0x315053b7b370))).map Grid.toRows)
private def box30328_24_gram251_run0 : Option (Grid 12) := box30328_24_gram251_run0Rows.map Grid.ofRows
private theorem box30328_24_gram251_run0_eq : (box30328_24_gram247_right.bind (run row30328Orientation.signs 3 0x315053b7b370)) = box30328_24_gram251_run0 := by decide +kernel

private theorem box30328_24_gram251_run : box30328_24_gram247_right.bind (run row30328Orientation.signs 3 0x315053b7b370) = box30328_24_gram251_run0 :=
  box30328_24_gram251_run0_eq

private def box30328_24_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram251_run0 0 0 5 7 (-198087219154788) false).map Grid.toRows)
private def box30328_24_gram251_left : Option (Grid 12) := box30328_24_gram251_leftRows.map Grid.ofRows
private theorem box30328_24_gram251_left_eq : splitChild? row30328Orientation.signs box30328_24_gram251_run0 0 0 5 7 (-198087219154788) false = box30328_24_gram251_left := by decide +kernel

private def box30328_24_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram251_run0 0 0 5 7 (-198087219154788) true).map Grid.toRows)
private def box30328_24_gram251_right : Option (Grid 12) := box30328_24_gram251_rightRows.map Grid.ofRows
private theorem box30328_24_gram251_right_eq : splitChild? row30328Orientation.signs box30328_24_gram251_run0 0 0 5 7 (-198087219154788) true = box30328_24_gram251_right := by decide +kernel

private def box30328_24_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram251_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram252_run0 : Option (Grid 12) := box30328_24_gram252_run0Rows.map Grid.ofRows
private theorem box30328_24_gram252_run0_eq : (box30328_24_gram251_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram252_run0 := by decide +kernel

private theorem box30328_24_gram252_run : box30328_24_gram251_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram252_run0 :=
  box30328_24_gram252_run0_eq

def box30328_24_gram252 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram252_checked : box30328_24_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram251_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram252_run (by decide +kernel)

private def box30328_24_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram251_right.bind (run row30328Orientation.signs 32 0x218772867186827676858765819461949184658382535382987286729172617285326532647187b07480637081508730813063b882b692a672b574838073607397a2a67286726072876280528732b2a072a063b882b692a68653a253825363a2a6726572a37263726172a6b065b086a05310321043b853b765b26072a6b074b071b072a0b3703170b2508230b41031b772b5a0b571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_24_gram253_run0 : Option (Grid 12) := box30328_24_gram253_run0Rows.map Grid.ofRows
private theorem box30328_24_gram253_run0_eq : (box30328_24_gram251_right.bind (run row30328Orientation.signs 32 0x218772867186827676858765819461949184658382535382987286729172617285326532647187b07480637081508730813063b882b692a672b574838073607397a2a67286726072876280528732b2a072a063b882b692a68653a253825363a2a6726572a37263726172a6b065b086a05310321043b853b765b26072a6b074b071b072a0b3703170b2508230b41031b772b5a0b571a5b0a5ba758073a85387535370)) = box30328_24_gram253_run0 := by decide +kernel

private def box30328_24_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram253_run0.bind (run row30328Orientation.signs 32 0x218772867186827676858765819461949184658382535382987286729172617285326532647187b07480637081508730813063b882b692a672b574838073607397a2a67286726072876280528732b2a072a063b882b692a68653a253825363a2a672))).map Grid.toRows)
private def box30328_24_gram253_run32 : Option (Grid 12) := box30328_24_gram253_run32Rows.map Grid.ofRows
private theorem box30328_24_gram253_run32_eq : (box30328_24_gram253_run0.bind (run row30328Orientation.signs 32 0x218772867186827676858765819461949184658382535382987286729172617285326532647187b07480637081508730813063b882b692a672b574838073607397a2a67286726072876280528732b2a072a063b882b692a68653a253825363a2a672)) = box30328_24_gram253_run32 := by decide +kernel

private def box30328_24_gram253_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram253_run32.bind (run row30328Orientation.signs 17 0x21877286718682767685876581946194918465838253538298728672917261728532))).map Grid.toRows)
private def box30328_24_gram253_run64 : Option (Grid 12) := box30328_24_gram253_run64Rows.map Grid.ofRows
private theorem box30328_24_gram253_run64_eq : (box30328_24_gram253_run32.bind (run row30328Orientation.signs 17 0x21877286718682767685876581946194918465838253538298728672917261728532)) = box30328_24_gram253_run64 := by decide +kernel

private theorem box30328_24_gram253_run : box30328_24_gram251_right.bind (run row30328Orientation.signs 81 0x218772867186827676858765819461949184658382535382987286729172617285326532647187b07480637081508730813063b882b692a672b574838073607397a2a67286726072876280528732b2a072a063b882b692a68653a253825363a2a6726572a37263726172a6b065b086a05310321043b853b765b26072a6b074b071b072a0b3703170b2508230b41031b772b5a0b571a5b0a5ba758073a85387535370) = box30328_24_gram253_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x218772867186827676858765819461949184658382535382987286729172617285326532647187b07480637081508730813063b882b692a672b574838073607397a2a67286726072876280528732b2a072a063b882b692a68653a253825363a2a6726572a37263726172a6b065b086a05310321043b853b765b26072a6b074b071b072a0b3703170b2508230b41031b772b5a0b571a5b0a5ba758073a85387535370 box30328_24_gram253_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x218772867186827676858765819461949184658382535382987286729172617285326532647187b07480637081508730813063b882b692a672b574838073607397a2a67286726072876280528732b2a072a063b882b692a68653a253825363a2a672 box30328_24_gram253_run32_eq (box30328_24_gram253_run64_eq))

def box30328_24_gram253 : Tree 12 := .close 81 0x218772867186827676858765819461949184658382535382987286729172617285326532647187b07480637081508730813063b882b692a672b574838073607397a2a67286726072876280528732b2a072a063b882b692a68653a253825363a2a6726572a37263726172a6b065b086a05310321043b853b765b26072a6b074b071b072a0b3703170b2508230b41031b772b5a0b571a5b0a5ba758073a85387535370
private theorem box30328_24_gram253_checked : box30328_24_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram251_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram253_run (by decide +kernel)

def box30328_24_gram251 : Tree 12 := .split 3 0x315053b7b370 5 7 (-198087219154788) box30328_24_gram252 box30328_24_gram253
private theorem box30328_24_gram251_checked : box30328_24_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram247_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram251_run box30328_24_gram251_left_eq box30328_24_gram251_right_eq box30328_24_gram252_checked box30328_24_gram253_checked

def box30328_24_gram247 : Tree 12 := .split 11 0x6372a1b0b3a032a0a370ba50a0b5b0a5b052a0512150 0 7 (83406183512805) box30328_24_gram248 box30328_24_gram251
private theorem box30328_24_gram247_checked : box30328_24_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram246_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram247_run box30328_24_gram247_left_eq box30328_24_gram247_right_eq box30328_24_gram248_checked box30328_24_gram251_checked

private def box30328_24_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram246_right.bind (run row30328Orientation.signs 17 0xb3a0a370ba50a0b5b052a051a1b0b2a0a0b5b0a56372b052a0514051327072502150))).map Grid.toRows)
private def box30328_24_gram254_run0 : Option (Grid 12) := box30328_24_gram254_run0Rows.map Grid.ofRows
private theorem box30328_24_gram254_run0_eq : (box30328_24_gram246_right.bind (run row30328Orientation.signs 17 0xb3a0a370ba50a0b5b052a051a1b0b2a0a0b5b0a56372b052a0514051327072502150)) = box30328_24_gram254_run0 := by decide +kernel

private theorem box30328_24_gram254_run : box30328_24_gram246_right.bind (run row30328Orientation.signs 17 0xb3a0a370ba50a0b5b052a051a1b0b2a0a0b5b0a56372b052a0514051327072502150) = box30328_24_gram254_run0 :=
  box30328_24_gram254_run0_eq

private def box30328_24_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram254_run0 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram254_left : Option (Grid 12) := box30328_24_gram254_leftRows.map Grid.ofRows
private theorem box30328_24_gram254_left_eq : splitChild? row30328Orientation.signs box30328_24_gram254_run0 0 0 0 7 (83406183512805) false = box30328_24_gram254_left := by decide +kernel

private def box30328_24_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram254_run0 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram254_right : Option (Grid 12) := box30328_24_gram254_rightRows.map Grid.ofRows
private theorem box30328_24_gram254_right_eq : splitChild? row30328Orientation.signs box30328_24_gram254_run0 0 0 0 7 (83406183512805) true = box30328_24_gram254_right := by decide +kernel

private def box30328_24_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram254_left.bind (run row30328Orientation.signs 32 0x421042b640b660524081b4717461815064a9658780736471a6b074b061b0a4807480a870a850875087308130b0a574838052873082b686538052653263b882b6865363b8867380738753825365a053103210637031708230312043b853b7807387536172607271b072a032a0b370a3705370))).map Grid.toRows)
private def box30328_24_gram255_run0 : Option (Grid 12) := box30328_24_gram255_run0Rows.map Grid.ofRows
private theorem box30328_24_gram255_run0_eq : (box30328_24_gram254_left.bind (run row30328Orientation.signs 32 0x421042b640b660524081b4717461815064a9658780736471a6b074b061b0a4807480a870a850875087308130b0a574838052873082b686538052653263b882b6865363b8867380738753825365a053103210637031708230312043b853b7807387536172607271b072a032a0b370a3705370)) = box30328_24_gram255_run0 := by decide +kernel

private def box30328_24_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram255_run0.bind (run row30328Orientation.signs 25 0x421042b640b660524081b4717461815064a9658780736471a6b074b061b0a4807480a870a850875087308130b0a574838052))).map Grid.toRows)
private def box30328_24_gram255_run32 : Option (Grid 12) := box30328_24_gram255_run32Rows.map Grid.ofRows
private theorem box30328_24_gram255_run32_eq : (box30328_24_gram255_run0.bind (run row30328Orientation.signs 25 0x421042b640b660524081b4717461815064a9658780736471a6b074b061b0a4807480a870a850875087308130b0a574838052)) = box30328_24_gram255_run32 := by decide +kernel

private theorem box30328_24_gram255_run : box30328_24_gram254_left.bind (run row30328Orientation.signs 57 0x421042b640b660524081b4717461815064a9658780736471a6b074b061b0a4807480a870a850875087308130b0a574838052873082b686538052653263b882b6865363b8867380738753825365a053103210637031708230312043b853b7807387536172607271b072a032a0b370a3705370) = box30328_24_gram255_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x421042b640b660524081b4717461815064a9658780736471a6b074b061b0a4807480a870a850875087308130b0a574838052873082b686538052653263b882b6865363b8867380738753825365a053103210637031708230312043b853b7807387536172607271b072a032a0b370a3705370 box30328_24_gram255_run0_eq (box30328_24_gram255_run32_eq)

def box30328_24_gram255 : Tree 12 := .close 57 0x421042b640b660524081b4717461815064a9658780736471a6b074b061b0a4807480a870a850875087308130b0a574838052873082b686538052653263b882b6865363b8867380738753825365a053103210637031708230312043b853b7807387536172607271b072a032a0b370a3705370
private theorem box30328_24_gram255_checked : box30328_24_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram254_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram255_run (by decide +kernel)

private def box30328_24_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram254_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram256_run0 : Option (Grid 12) := box30328_24_gram256_run0Rows.map Grid.ofRows
private theorem box30328_24_gram256_run0_eq : (box30328_24_gram254_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram256_run0 := by decide +kernel

private theorem box30328_24_gram256_run : box30328_24_gram254_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram256_run0 :=
  box30328_24_gram256_run0_eq

def box30328_24_gram256 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram256_checked : box30328_24_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram254_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram256_run (by decide +kernel)

def box30328_24_gram254 : Tree 12 := .split 17 0xb3a0a370ba50a0b5b052a051a1b0b2a0a0b5b0a56372b052a0514051327072502150 0 7 (83406183512805) box30328_24_gram255 box30328_24_gram256
private theorem box30328_24_gram254_checked : box30328_24_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram246_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram254_run box30328_24_gram254_left_eq box30328_24_gram254_right_eq box30328_24_gram255_checked box30328_24_gram256_checked

def box30328_24_gram246 : Tree 12 := .split 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 5 (151587809946824) box30328_24_gram247 box30328_24_gram254
private theorem box30328_24_gram246_checked : box30328_24_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram245_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram246_run box30328_24_gram246_left_eq box30328_24_gram246_right_eq box30328_24_gram247_checked box30328_24_gram254_checked

private def box30328_24_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram245_right.bind (run row30328Orientation.signs 32 0xa372a072b052b071a051a1b0b2a072a0327072b571a56372a072b052b071a051a1b071b0b2a072a072b571a5b0a5a072b052a051a1b0b2a072a03270b0a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram257_run0 : Option (Grid 12) := box30328_24_gram257_run0Rows.map Grid.ofRows
private theorem box30328_24_gram257_run0_eq : (box30328_24_gram245_right.bind (run row30328Orientation.signs 32 0xa372a072b052b071a051a1b0b2a072a0327072b571a56372a072b052b071a051a1b071b0b2a072a072b571a5b0a5a072b052a051a1b0b2a072a03270b0a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_24_gram257_run0 := by decide +kernel

private def box30328_24_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram257_run0.bind (run row30328Orientation.signs 19 0xa372a072b052b071a051a1b0b2a072a0327072b571a56372a072b052b071a051a1b071b0b2a0))).map Grid.toRows)
private def box30328_24_gram257_run32 : Option (Grid 12) := box30328_24_gram257_run32Rows.map Grid.ofRows
private theorem box30328_24_gram257_run32_eq : (box30328_24_gram257_run0.bind (run row30328Orientation.signs 19 0xa372a072b052b071a051a1b0b2a072a0327072b571a56372a072b052b071a051a1b071b0b2a0)) = box30328_24_gram257_run32 := by decide +kernel

private theorem box30328_24_gram257_run : box30328_24_gram245_right.bind (run row30328Orientation.signs 51 0xa372a072b052b071a051a1b0b2a072a0327072b571a56372a072b052b071a051a1b071b0b2a072a072b571a5b0a5a072b052a051a1b0b2a072a03270b0a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_24_gram257_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0xa372a072b052b071a051a1b0b2a072a0327072b571a56372a072b052b071a051a1b071b0b2a072a072b571a5b0a5a072b052a051a1b0b2a072a03270b0a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_24_gram257_run0_eq (box30328_24_gram257_run32_eq)

private def box30328_24_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram257_run32 0 0 0 5 (151587809946824) false).map Grid.toRows)
private def box30328_24_gram257_left : Option (Grid 12) := box30328_24_gram257_leftRows.map Grid.ofRows
private theorem box30328_24_gram257_left_eq : splitChild? row30328Orientation.signs box30328_24_gram257_run32 0 0 0 5 (151587809946824) false = box30328_24_gram257_left := by decide +kernel

private def box30328_24_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram257_run32 0 0 0 5 (151587809946824) true).map Grid.toRows)
private def box30328_24_gram257_right : Option (Grid 12) := box30328_24_gram257_rightRows.map Grid.ofRows
private theorem box30328_24_gram257_right_eq : splitChild? row30328Orientation.signs box30328_24_gram257_run32 0 0 0 5 (151587809946824) true = box30328_24_gram257_right := by decide +kernel

private def box30328_24_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram257_left.bind (run row30328Orientation.signs 22 0xa8b78753a67265b05310317031b7b07171b065a0b3a0ba70a372a0726072b052b071a05171b072a032a02150))).map Grid.toRows)
private def box30328_24_gram258_run0 : Option (Grid 12) := box30328_24_gram258_run0Rows.map Grid.ofRows
private theorem box30328_24_gram258_run0_eq : (box30328_24_gram257_left.bind (run row30328Orientation.signs 22 0xa8b78753a67265b05310317031b7b07171b065a0b3a0ba70a372a0726072b052b071a05171b072a032a02150)) = box30328_24_gram258_run0 := by decide +kernel

private theorem box30328_24_gram258_run : box30328_24_gram257_left.bind (run row30328Orientation.signs 22 0xa8b78753a67265b05310317031b7b07171b065a0b3a0ba70a372a0726072b052b071a05171b072a032a02150) = box30328_24_gram258_run0 :=
  box30328_24_gram258_run0_eq

private def box30328_24_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram258_run0 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram258_left : Option (Grid 12) := box30328_24_gram258_leftRows.map Grid.ofRows
private theorem box30328_24_gram258_left_eq : splitChild? row30328Orientation.signs box30328_24_gram258_run0 0 0 0 7 (83406183512805) false = box30328_24_gram258_left := by decide +kernel

private def box30328_24_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram258_run0 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram258_right : Option (Grid 12) := box30328_24_gram258_rightRows.map Grid.ofRows
private theorem box30328_24_gram258_right_eq : splitChild? row30328Orientation.signs box30328_24_gram258_run0 0 0 0 7 (83406183512805) true = box30328_24_gram258_right := by decide +kernel

private def box30328_24_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram258_left.bind (run row30328Orientation.signs 32 0x918498729172873271b097a072a0813082b680b682a38273a853865390a26572a3726372a072607286b1b0715310321031b792a66172a6b071b072a0ba70b370a270b1703170))).map Grid.toRows)
private def box30328_24_gram259_run0 : Option (Grid 12) := box30328_24_gram259_run0Rows.map Grid.ofRows
private theorem box30328_24_gram259_run0_eq : (box30328_24_gram258_left.bind (run row30328Orientation.signs 32 0x918498729172873271b097a072a0813082b680b682a38273a853865390a26572a3726372a072607286b1b0715310321031b792a66172a6b071b072a0ba70b370a270b1703170)) = box30328_24_gram259_run0 := by decide +kernel

private def box30328_24_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram259_run0.bind (run row30328Orientation.signs 3 0x918498729172))).map Grid.toRows)
private def box30328_24_gram259_run32 : Option (Grid 12) := box30328_24_gram259_run32Rows.map Grid.ofRows
private theorem box30328_24_gram259_run32_eq : (box30328_24_gram259_run0.bind (run row30328Orientation.signs 3 0x918498729172)) = box30328_24_gram259_run32 := by decide +kernel

private theorem box30328_24_gram259_run : box30328_24_gram258_left.bind (run row30328Orientation.signs 35 0x918498729172873271b097a072a0813082b680b682a38273a853865390a26572a3726372a072607286b1b0715310321031b792a66172a6b071b072a0ba70b370a270b1703170) = box30328_24_gram259_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x918498729172873271b097a072a0813082b680b682a38273a853865390a26572a3726372a072607286b1b0715310321031b792a66172a6b071b072a0ba70b370a270b1703170 box30328_24_gram259_run0_eq (box30328_24_gram259_run32_eq)

def box30328_24_gram259 : Tree 12 := .close 35 0x918498729172873271b097a072a0813082b680b682a38273a853865390a26572a3726372a072607286b1b0715310321031b792a66172a6b071b072a0ba70b370a270b1703170
private theorem box30328_24_gram259_checked : box30328_24_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram258_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram259_run (by decide +kernel)

private def box30328_24_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram258_right.bind (run row30328Orientation.signs 32 0x7086768587656583708380736073865376825382637287628052605276328532653272a0873063b8658782768073a253825353828672a372a07287628052873272a082b68653a2538253a37286a072a063b8867382738073a8538753a253a37263725310321053b731b7b37063703170))).map Grid.toRows)
private def box30328_24_gram260_run0 : Option (Grid 12) := box30328_24_gram260_run0Rows.map Grid.ofRows
private theorem box30328_24_gram260_run0_eq : (box30328_24_gram258_right.bind (run row30328Orientation.signs 32 0x7086768587656583708380736073865376825382637287628052605276328532653272a0873063b8658782768073a253825353828672a372a07287628052873272a082b68653a2538253a37286a072a063b8867382738073a8538753a253a37263725310321053b731b7b37063703170)) = box30328_24_gram260_run0 := by decide +kernel

private def box30328_24_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram260_run0.bind (run row30328Orientation.signs 24 0x7086768587656583708380736073865376825382637287628052605276328532653272a0873063b8658782768073a253))).map Grid.toRows)
private def box30328_24_gram260_run32 : Option (Grid 12) := box30328_24_gram260_run32Rows.map Grid.ofRows
private theorem box30328_24_gram260_run32_eq : (box30328_24_gram260_run0.bind (run row30328Orientation.signs 24 0x7086768587656583708380736073865376825382637287628052605276328532653272a0873063b8658782768073a253)) = box30328_24_gram260_run32 := by decide +kernel

private theorem box30328_24_gram260_run : box30328_24_gram258_right.bind (run row30328Orientation.signs 56 0x7086768587656583708380736073865376825382637287628052605276328532653272a0873063b8658782768073a253825353828672a372a07287628052873272a082b68653a2538253a37286a072a063b8867382738073a8538753a253a37263725310321053b731b7b37063703170) = box30328_24_gram260_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x7086768587656583708380736073865376825382637287628052605276328532653272a0873063b8658782768073a253825353828672a372a07287628052873272a082b68653a2538253a37286a072a063b8867382738073a8538753a253a37263725310321053b731b7b37063703170 box30328_24_gram260_run0_eq (box30328_24_gram260_run32_eq)

def box30328_24_gram260 : Tree 12 := .close 56 0x7086768587656583708380736073865376825382637287628052605276328532653272a0873063b8658782768073a253825353828672a372a07287628052873272a082b68653a2538253a37286a072a063b8867382738073a8538753a253a37263725310321053b731b7b37063703170
private theorem box30328_24_gram260_checked : box30328_24_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram258_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram260_run (by decide +kernel)

def box30328_24_gram258 : Tree 12 := .split 22 0xa8b78753a67265b05310317031b7b07171b065a0b3a0ba70a372a0726072b052b071a05171b072a032a02150 0 7 (83406183512805) box30328_24_gram259 box30328_24_gram260
private theorem box30328_24_gram258_checked : box30328_24_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram257_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram258_run box30328_24_gram258_left_eq box30328_24_gram258_right_eq box30328_24_gram259_checked box30328_24_gram260_checked

private def box30328_24_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram257_right.bind (run row30328Orientation.signs 26 0xb0a5b3a0a3726072b052b271a05132a0a0b5a372a17271b072a032a0a372b052b271a05132a0a0b5b0a5a372a17272a032a02150))).map Grid.toRows)
private def box30328_24_gram261_run0 : Option (Grid 12) := box30328_24_gram261_run0Rows.map Grid.ofRows
private theorem box30328_24_gram261_run0_eq : (box30328_24_gram257_right.bind (run row30328Orientation.signs 26 0xb0a5b3a0a3726072b052b271a05132a0a0b5a372a17271b072a032a0a372b052b271a05132a0a0b5b0a5a372a17272a032a02150)) = box30328_24_gram261_run0 := by decide +kernel

private theorem box30328_24_gram261_run : box30328_24_gram257_right.bind (run row30328Orientation.signs 26 0xb0a5b3a0a3726072b052b271a05132a0a0b5a372a17271b072a032a0a372b052b271a05132a0a0b5b0a5a372a17272a032a02150) = box30328_24_gram261_run0 :=
  box30328_24_gram261_run0_eq

private def box30328_24_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram261_run0 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram261_left : Option (Grid 12) := box30328_24_gram261_leftRows.map Grid.ofRows
private theorem box30328_24_gram261_left_eq : splitChild? row30328Orientation.signs box30328_24_gram261_run0 0 0 0 7 (83406183512805) false = box30328_24_gram261_left := by decide +kernel

private def box30328_24_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram261_run0 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram261_right : Option (Grid 12) := box30328_24_gram261_rightRows.map Grid.ofRows
private theorem box30328_24_gram261_right_eq : splitChild? row30328Orientation.signs box30328_24_gram261_run0 0 0 0 7 (83406183512805) true = box30328_24_gram261_right := by decide +kernel

private def box30328_24_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram261_left.bind (run row30328Orientation.signs 32 0x7063605263856583865353828532653282a063b882b68073a85387538653a253a372b3105310321063b8a8b753b731b78673b07187b065b071b065a0b370637031703172a0726072b07171b072a0))).map Grid.toRows)
private def box30328_24_gram262_run0 : Option (Grid 12) := box30328_24_gram262_run0Rows.map Grid.ofRows
private theorem box30328_24_gram262_run0_eq : (box30328_24_gram261_left.bind (run row30328Orientation.signs 32 0x7063605263856583865353828532653282a063b882b68073a85387538653a253a372b3105310321063b8a8b753b731b78673b07187b065b071b065a0b370637031703172a0726072b07171b072a0)) = box30328_24_gram262_run0 := by decide +kernel

private def box30328_24_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram262_run0.bind (run row30328Orientation.signs 7 0x7063605263856583865353828532))).map Grid.toRows)
private def box30328_24_gram262_run32 : Option (Grid 12) := box30328_24_gram262_run32Rows.map Grid.ofRows
private theorem box30328_24_gram262_run32_eq : (box30328_24_gram262_run0.bind (run row30328Orientation.signs 7 0x7063605263856583865353828532)) = box30328_24_gram262_run32 := by decide +kernel

private theorem box30328_24_gram262_run : box30328_24_gram261_left.bind (run row30328Orientation.signs 39 0x7063605263856583865353828532653282a063b882b68073a85387538653a253a372b3105310321063b8a8b753b731b78673b07187b065b071b065a0b370637031703172a0726072b07171b072a0) = box30328_24_gram262_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x7063605263856583865353828532653282a063b882b68073a85387538653a253a372b3105310321063b8a8b753b731b78673b07187b065b071b065a0b370637031703172a0726072b07171b072a0 box30328_24_gram262_run0_eq (box30328_24_gram262_run32_eq)

def box30328_24_gram262 : Tree 12 := .close 39 0x7063605263856583865353828532653282a063b882b68073a85387538653a253a372b3105310321063b8a8b753b731b78673b07187b065b071b065a0b370637031703172a0726072b07171b072a0
private theorem box30328_24_gram262_checked : box30328_24_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram261_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram262_run (by decide +kernel)

private def box30328_24_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram261_right.bind (run row30328Orientation.signs 32 0x7063605263706587638587656073865353828532653265b0873063b882b686538052653263b882b68673825363b8867382738073875353103210317053b731b7b3706370))).map Grid.toRows)
private def box30328_24_gram263_run0 : Option (Grid 12) := box30328_24_gram263_run0Rows.map Grid.ofRows
private theorem box30328_24_gram263_run0_eq : (box30328_24_gram261_right.bind (run row30328Orientation.signs 32 0x7063605263706587638587656073865353828532653265b0873063b882b686538052653263b882b68673825363b8867382738073875353103210317053b731b7b3706370)) = box30328_24_gram263_run0 := by decide +kernel

private def box30328_24_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram263_run0.bind (run row30328Orientation.signs 2 0x70636052))).map Grid.toRows)
private def box30328_24_gram263_run32 : Option (Grid 12) := box30328_24_gram263_run32Rows.map Grid.ofRows
private theorem box30328_24_gram263_run32_eq : (box30328_24_gram263_run0.bind (run row30328Orientation.signs 2 0x70636052)) = box30328_24_gram263_run32 := by decide +kernel

private theorem box30328_24_gram263_run : box30328_24_gram261_right.bind (run row30328Orientation.signs 34 0x7063605263706587638587656073865353828532653265b0873063b882b686538052653263b882b68673825363b8867382738073875353103210317053b731b7b3706370) = box30328_24_gram263_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x7063605263706587638587656073865353828532653265b0873063b882b686538052653263b882b68673825363b8867382738073875353103210317053b731b7b3706370 box30328_24_gram263_run0_eq (box30328_24_gram263_run32_eq)

def box30328_24_gram263 : Tree 12 := .close 34 0x7063605263706587638587656073865353828532653265b0873063b882b686538052653263b882b68673825363b8867382738073875353103210317053b731b7b3706370
private theorem box30328_24_gram263_checked : box30328_24_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram261_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram263_run (by decide +kernel)

def box30328_24_gram261 : Tree 12 := .split 26 0xb0a5b3a0a3726072b052b271a05132a0a0b5a372a17271b072a032a0a372b052b271a05132a0a0b5b0a5a372a17272a032a02150 0 7 (83406183512805) box30328_24_gram262 box30328_24_gram263
private theorem box30328_24_gram261_checked : box30328_24_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram257_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram261_run box30328_24_gram261_left_eq box30328_24_gram261_right_eq box30328_24_gram262_checked box30328_24_gram263_checked

def box30328_24_gram257 : Tree 12 := .split 51 0xa372a072b052b071a051a1b0b2a072a0327072b571a56372a072b052b071a051a1b071b0b2a072a072b571a5b0a5a072b052a051a1b0b2a072a03270b0a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (151587809946824) box30328_24_gram258 box30328_24_gram261
private theorem box30328_24_gram257_checked : box30328_24_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram245_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram257_run box30328_24_gram257_left_eq box30328_24_gram257_right_eq box30328_24_gram258_checked box30328_24_gram261_checked

def box30328_24_gram245 : Tree 12 := .split 0 0x0 5 7 (-187768606334403) box30328_24_gram246 box30328_24_gram257
theorem box30328_24_gram245_checked : box30328_24_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram244_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram245_run box30328_24_gram245_left_eq box30328_24_gram245_right_eq box30328_24_gram246_checked box30328_24_gram257_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
