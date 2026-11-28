module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_16_gram360_run : box30328_16_gram359_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram359_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram359_left

private def box30328_16_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram359_left 0 0 0 7 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram360_left : Option (Grid 12) := box30328_16_gram360_leftRows.map Grid.ofRows
private theorem box30328_16_gram360_left_eq : splitChild? row30328Orientation.signs box30328_16_gram359_left 0 0 0 7 (137666693116435) false = box30328_16_gram360_left := by decide +kernel

private def box30328_16_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram359_left 0 0 0 7 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram360_right : Option (Grid 12) := box30328_16_gram360_rightRows.map Grid.ofRows
private theorem box30328_16_gram360_right_eq : splitChild? row30328Orientation.signs box30328_16_gram359_left 0 0 0 7 (137666693116435) true = box30328_16_gram360_right := by decide +kernel

private theorem box30328_16_gram361_run : box30328_16_gram360_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram360_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram360_left

private def box30328_16_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram360_left 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram361_left : Option (Grid 12) := box30328_16_gram361_leftRows.map Grid.ofRows
private theorem box30328_16_gram361_left_eq : splitChild? row30328Orientation.signs box30328_16_gram360_left 0 0 5 7 (-142113432226200) false = box30328_16_gram361_left := by decide +kernel

private def box30328_16_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram360_left 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram361_right : Option (Grid 12) := box30328_16_gram361_rightRows.map Grid.ofRows
private theorem box30328_16_gram361_right_eq : splitChild? row30328Orientation.signs box30328_16_gram360_left 0 0 5 7 (-142113432226200) true = box30328_16_gram361_right := by decide +kernel

private def box30328_16_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram361_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram362_run0 : Option (Grid 12) := box30328_16_gram362_run0Rows.map Grid.ofRows
private theorem box30328_16_gram362_run0_eq : (box30328_16_gram361_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_16_gram362_run0 := by decide +kernel

private theorem box30328_16_gram362_run : box30328_16_gram361_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_16_gram362_run0 :=
  box30328_16_gram362_run0_eq

private def box30328_16_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram362_run0 0 0 0 5 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram362_left : Option (Grid 12) := box30328_16_gram362_leftRows.map Grid.ofRows
private theorem box30328_16_gram362_left_eq : splitChild? row30328Orientation.signs box30328_16_gram362_run0 0 0 0 5 (126123127244601) false = box30328_16_gram362_left := by decide +kernel

private def box30328_16_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram362_run0 0 0 0 5 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram362_right : Option (Grid 12) := box30328_16_gram362_rightRows.map Grid.ofRows
private theorem box30328_16_gram362_right_eq : splitChild? row30328Orientation.signs box30328_16_gram362_run0 0 0 0 5 (126123127244601) true = box30328_16_gram362_right := by decide +kernel

private def box30328_16_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram362_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150))).map Grid.toRows)
private def box30328_16_gram363_run0 : Option (Grid 12) := box30328_16_gram363_run0Rows.map Grid.ofRows
private theorem box30328_16_gram363_run0_eq : (box30328_16_gram362_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150)) = box30328_16_gram363_run0 := by decide +kernel

private theorem box30328_16_gram363_run : box30328_16_gram362_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150) = box30328_16_gram363_run0 :=
  box30328_16_gram363_run0_eq

private def box30328_16_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram363_run0 0 0 0 7 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram363_left : Option (Grid 12) := box30328_16_gram363_leftRows.map Grid.ofRows
private theorem box30328_16_gram363_left_eq : splitChild? row30328Orientation.signs box30328_16_gram363_run0 0 0 0 7 (126123127244601) false = box30328_16_gram363_left := by decide +kernel

private def box30328_16_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram363_run0 0 0 0 7 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram363_right : Option (Grid 12) := box30328_16_gram363_rightRows.map Grid.ofRows
private theorem box30328_16_gram363_right_eq : splitChild? row30328Orientation.signs box30328_16_gram363_run0 0 0 0 7 (126123127244601) true = box30328_16_gram363_right := by decide +kernel

private def box30328_16_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram363_left.bind (run row30328Orientation.signs 28 0x8265658386538253637265b053705320321063b853b7b073317086508230b31031726072b052b271b0717210b0a771a5a17272a032707120))).map Grid.toRows)
private def box30328_16_gram364_run0 : Option (Grid 12) := box30328_16_gram364_run0Rows.map Grid.ofRows
private theorem box30328_16_gram364_run0_eq : (box30328_16_gram363_left.bind (run row30328Orientation.signs 28 0x8265658386538253637265b053705320321063b853b7b073317086508230b31031726072b052b271b0717210b0a771a5a17272a032707120)) = box30328_16_gram364_run0 := by decide +kernel

private theorem box30328_16_gram364_run : box30328_16_gram363_left.bind (run row30328Orientation.signs 28 0x8265658386538253637265b053705320321063b853b7b073317086508230b31031726072b052b271b0717210b0a771a5a17272a032707120) = box30328_16_gram364_run0 :=
  box30328_16_gram364_run0_eq

def box30328_16_gram364 : Tree 12 := .close 28 0x8265658386538253637265b053705320321063b853b7b073317086508230b31031726072b052b271b0717210b0a771a5a17272a032707120
private theorem box30328_16_gram364_checked : box30328_16_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram363_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram364_run (by decide +kernel)

private def box30328_16_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram363_right.bind (run row30328Orientation.signs 32 0x826565838563865382536372653265b082305320321063b853b782b6b0733172607265a0b3a072a032a0865071a56572a372a172a0726072b052b27172a07120b0a7a0738073a07232707230))).map Grid.toRows)
private def box30328_16_gram365_run0 : Option (Grid 12) := box30328_16_gram365_run0Rows.map Grid.ofRows
private theorem box30328_16_gram365_run0_eq : (box30328_16_gram363_right.bind (run row30328Orientation.signs 32 0x826565838563865382536372653265b082305320321063b853b782b6b0733172607265a0b3a072a032a0865071a56572a372a172a0726072b052b27172a07120b0a7a0738073a07232707230)) = box30328_16_gram365_run0 := by decide +kernel

private def box30328_16_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram365_run0.bind (run row30328Orientation.signs 6 0x826565838563865382536372))).map Grid.toRows)
private def box30328_16_gram365_run32 : Option (Grid 12) := box30328_16_gram365_run32Rows.map Grid.ofRows
private theorem box30328_16_gram365_run32_eq : (box30328_16_gram365_run0.bind (run row30328Orientation.signs 6 0x826565838563865382536372)) = box30328_16_gram365_run32 := by decide +kernel

private theorem box30328_16_gram365_run : box30328_16_gram363_right.bind (run row30328Orientation.signs 38 0x826565838563865382536372653265b082305320321063b853b782b6b0733172607265a0b3a072a032a0865071a56572a372a172a0726072b052b27172a07120b0a7a0738073a07232707230) = box30328_16_gram365_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x826565838563865382536372653265b082305320321063b853b782b6b0733172607265a0b3a072a032a0865071a56572a372a172a0726072b052b27172a07120b0a7a0738073a07232707230 box30328_16_gram365_run0_eq (box30328_16_gram365_run32_eq)

def box30328_16_gram365 : Tree 12 := .close 38 0x826565838563865382536372653265b082305320321063b853b782b6b0733172607265a0b3a072a032a0865071a56572a372a172a0726072b052b27172a07120b0a7a0738073a07232707230
private theorem box30328_16_gram365_checked : box30328_16_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram363_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram365_run (by decide +kernel)

def box30328_16_gram363 : Tree 12 := .split 5 0x72a03120a0b5b0522150 0 7 (126123127244601) box30328_16_gram364 box30328_16_gram365
private theorem box30328_16_gram363_checked : box30328_16_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram362_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram363_run box30328_16_gram363_left_eq box30328_16_gram363_right_eq box30328_16_gram364_checked box30328_16_gram365_checked

private def box30328_16_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram362_right.bind (run row30328Orientation.signs 6 0x72a03120a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_16_gram366_run0 : Option (Grid 12) := box30328_16_gram366_run0Rows.map Grid.ofRows
private theorem box30328_16_gram366_run0_eq : (box30328_16_gram362_right.bind (run row30328Orientation.signs 6 0x72a03120a0b5b0a5b0522150)) = box30328_16_gram366_run0 := by decide +kernel

private theorem box30328_16_gram366_run : box30328_16_gram362_right.bind (run row30328Orientation.signs 6 0x72a03120a0b5b0a5b0522150) = box30328_16_gram366_run0 :=
  box30328_16_gram366_run0_eq

private def box30328_16_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram366_run0 0 0 0 7 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram366_left : Option (Grid 12) := box30328_16_gram366_leftRows.map Grid.ofRows
private theorem box30328_16_gram366_left_eq : splitChild? row30328Orientation.signs box30328_16_gram366_run0 0 0 0 7 (126123127244601) false = box30328_16_gram366_left := by decide +kernel

private def box30328_16_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram366_run0 0 0 0 7 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram366_right : Option (Grid 12) := box30328_16_gram366_rightRows.map Grid.ofRows
private theorem box30328_16_gram366_right_eq : splitChild? row30328Orientation.signs box30328_16_gram366_run0 0 0 0 7 (126123127244601) true = box30328_16_gram366_right := by decide +kernel

private def box30328_16_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram366_left.bind (run row30328Orientation.signs 32 0x652060b880b6658386738073876272a0865063b882b665a3867380738753a25382536572a372637282305310321053b772a0b3703170b310b0733172a0726072b052b271a051b3a03270721071a5a372a172a072b052b27172a032707120))).map Grid.toRows)
private def box30328_16_gram367_run0 : Option (Grid 12) := box30328_16_gram367_run0Rows.map Grid.ofRows
private theorem box30328_16_gram367_run0_eq : (box30328_16_gram366_left.bind (run row30328Orientation.signs 32 0x652060b880b6658386738073876272a0865063b882b665a3867380738753a25382536572a372637282305310321053b772a0b3703170b310b0733172a0726072b052b271a051b3a03270721071a5a372a172a072b052b27172a032707120)) = box30328_16_gram367_run0 := by decide +kernel

private def box30328_16_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram367_run0.bind (run row30328Orientation.signs 15 0x652060b880b6658386738073876272a0865063b882b665a3867380738753))).map Grid.toRows)
private def box30328_16_gram367_run32 : Option (Grid 12) := box30328_16_gram367_run32Rows.map Grid.ofRows
private theorem box30328_16_gram367_run32_eq : (box30328_16_gram367_run0.bind (run row30328Orientation.signs 15 0x652060b880b6658386738073876272a0865063b882b665a3867380738753)) = box30328_16_gram367_run32 := by decide +kernel

private theorem box30328_16_gram367_run : box30328_16_gram366_left.bind (run row30328Orientation.signs 47 0x652060b880b6658386738073876272a0865063b882b665a3867380738753a25382536572a372637282305310321053b772a0b3703170b310b0733172a0726072b052b271a051b3a03270721071a5a372a172a072b052b27172a032707120) = box30328_16_gram367_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x652060b880b6658386738073876272a0865063b882b665a3867380738753a25382536572a372637282305310321053b772a0b3703170b310b0733172a0726072b052b271a051b3a03270721071a5a372a172a072b052b27172a032707120 box30328_16_gram367_run0_eq (box30328_16_gram367_run32_eq)

def box30328_16_gram367 : Tree 12 := .close 47 0x652060b880b6658386738073876272a0865063b882b665a3867380738753a25382536572a372637282305310321053b772a0b3703170b310b0733172a0726072b052b271a051b3a03270721071a5a372a172a072b052b27172a032707120
private theorem box30328_16_gram367_checked : box30328_16_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram366_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram367_run (by decide +kernel)

private def box30328_16_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram366_right.bind (run row30328Orientation.signs 32 0x852082b680b6b2656583865382538053637265b05310b210321063b853b7b07331726072b05265a0b3a0b2a072a032a071a5a372a172a0726072b052b2a072a0865082307120a07380736572a072607232707230))).map Grid.toRows)
private def box30328_16_gram368_run0 : Option (Grid 12) := box30328_16_gram368_run0Rows.map Grid.ofRows
private theorem box30328_16_gram368_run0_eq : (box30328_16_gram366_right.bind (run row30328Orientation.signs 32 0x852082b680b6b2656583865382538053637265b05310b210321063b853b7b07331726072b05265a0b3a0b2a072a032a071a5a372a172a0726072b052b2a072a0865082307120a07380736572a072607232707230)) = box30328_16_gram368_run0 := by decide +kernel

private def box30328_16_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram368_run0.bind (run row30328Orientation.signs 10 0x852082b680b6b2656583865382538053637265b0))).map Grid.toRows)
private def box30328_16_gram368_run32 : Option (Grid 12) := box30328_16_gram368_run32Rows.map Grid.ofRows
private theorem box30328_16_gram368_run32_eq : (box30328_16_gram368_run0.bind (run row30328Orientation.signs 10 0x852082b680b6b2656583865382538053637265b0)) = box30328_16_gram368_run32 := by decide +kernel

private theorem box30328_16_gram368_run : box30328_16_gram366_right.bind (run row30328Orientation.signs 42 0x852082b680b6b2656583865382538053637265b05310b210321063b853b7b07331726072b05265a0b3a0b2a072a032a071a5a372a172a0726072b052b2a072a0865082307120a07380736572a072607232707230) = box30328_16_gram368_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x852082b680b6b2656583865382538053637265b05310b210321063b853b7b07331726072b05265a0b3a0b2a072a032a071a5a372a172a0726072b052b2a072a0865082307120a07380736572a072607232707230 box30328_16_gram368_run0_eq (box30328_16_gram368_run32_eq)

def box30328_16_gram368 : Tree 12 := .close 42 0x852082b680b6b2656583865382538053637265b05310b210321063b853b7b07331726072b05265a0b3a0b2a072a032a071a5a372a172a0726072b052b2a072a0865082307120a07380736572a072607232707230
private theorem box30328_16_gram368_checked : box30328_16_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram366_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram368_run (by decide +kernel)

def box30328_16_gram366 : Tree 12 := .split 6 0x72a03120a0b5b0a5b0522150 0 7 (126123127244601) box30328_16_gram367 box30328_16_gram368
private theorem box30328_16_gram366_checked : box30328_16_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram362_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram366_run box30328_16_gram366_left_eq box30328_16_gram366_right_eq box30328_16_gram367_checked box30328_16_gram368_checked

def box30328_16_gram362 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (126123127244601) box30328_16_gram363 box30328_16_gram366
private theorem box30328_16_gram362_checked : box30328_16_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram361_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram362_run box30328_16_gram362_left_eq box30328_16_gram362_right_eq box30328_16_gram363_checked box30328_16_gram366_checked

private def box30328_16_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram361_right.bind (run row30328Orientation.signs 11 0x3270807372a065b765a7b3a7b0a787b5ba75a07272a0))).map Grid.toRows)
private def box30328_16_gram369_run0 : Option (Grid 12) := box30328_16_gram369_run0Rows.map Grid.ofRows
private theorem box30328_16_gram369_run0_eq : (box30328_16_gram361_right.bind (run row30328Orientation.signs 11 0x3270807372a065b765a7b3a7b0a787b5ba75a07272a0)) = box30328_16_gram369_run0 := by decide +kernel

private theorem box30328_16_gram369_run : box30328_16_gram361_right.bind (run row30328Orientation.signs 11 0x3270807372a065b765a7b3a7b0a787b5ba75a07272a0) = box30328_16_gram369_run0 :=
  box30328_16_gram369_run0_eq

private def box30328_16_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram369_run0 0 0 0 5 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram369_left : Option (Grid 12) := box30328_16_gram369_leftRows.map Grid.ofRows
private theorem box30328_16_gram369_left_eq : splitChild? row30328Orientation.signs box30328_16_gram369_run0 0 0 0 5 (126123127244601) false = box30328_16_gram369_left := by decide +kernel

private def box30328_16_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram369_run0 0 0 0 5 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram369_right : Option (Grid 12) := box30328_16_gram369_rightRows.map Grid.ofRows
private theorem box30328_16_gram369_right_eq : splitChild? row30328Orientation.signs box30328_16_gram369_run0 0 0 0 5 (126123127244601) true = box30328_16_gram369_right := by decide +kernel

private def box30328_16_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram369_left.bind (run row30328Orientation.signs 32 0x6530652063b860b853b76587b3a5867587656583b073875380536372b35286505310321063b853a7b3a586756572a37231726072b0523270b210721053a7b1a571a5a372a1b77120312021505320))).map Grid.toRows)
private def box30328_16_gram370_run0 : Option (Grid 12) := box30328_16_gram370_run0Rows.map Grid.ofRows
private theorem box30328_16_gram370_run0_eq : (box30328_16_gram369_left.bind (run row30328Orientation.signs 32 0x6530652063b860b853b76587b3a5867587656583b073875380536372b35286505310321063b853a7b3a586756572a37231726072b0523270b210721053a7b1a571a5a372a1b77120312021505320)) = box30328_16_gram370_run0 := by decide +kernel

private def box30328_16_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram370_run0.bind (run row30328Orientation.signs 7 0x6530652063b860b853b76587b3a5))).map Grid.toRows)
private def box30328_16_gram370_run32 : Option (Grid 12) := box30328_16_gram370_run32Rows.map Grid.ofRows
private theorem box30328_16_gram370_run32_eq : (box30328_16_gram370_run0.bind (run row30328Orientation.signs 7 0x6530652063b860b853b76587b3a5)) = box30328_16_gram370_run32 := by decide +kernel

private theorem box30328_16_gram370_run : box30328_16_gram369_left.bind (run row30328Orientation.signs 39 0x6530652063b860b853b76587b3a5867587656583b073875380536372b35286505310321063b853a7b3a586756572a37231726072b0523270b210721053a7b1a571a5a372a1b77120312021505320) = box30328_16_gram370_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x6530652063b860b853b76587b3a5867587656583b073875380536372b35286505310321063b853a7b3a586756572a37231726072b0523270b210721053a7b1a571a5a372a1b77120312021505320 box30328_16_gram370_run0_eq (box30328_16_gram370_run32_eq)

def box30328_16_gram370 : Tree 12 := .close 39 0x6530652063b860b853b76587b3a5867587656583b073875380536372b35286505310321063b853a7b3a586756572a37231726072b0523270b210721053a7b1a571a5a372a1b77120312021505320
private theorem box30328_16_gram370_checked : box30328_16_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram369_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram370_run (by decide +kernel)

private def box30328_16_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram369_right.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150))).map Grid.toRows)
private def box30328_16_gram371_run0 : Option (Grid 12) := box30328_16_gram371_run0Rows.map Grid.ofRows
private theorem box30328_16_gram371_run0_eq : (box30328_16_gram369_right.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150)) = box30328_16_gram371_run0 := by decide +kernel

private theorem box30328_16_gram371_run : box30328_16_gram369_right.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150) = box30328_16_gram371_run0 :=
  box30328_16_gram371_run0_eq

private def box30328_16_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram371_run0 0 0 0 7 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram371_left : Option (Grid 12) := box30328_16_gram371_leftRows.map Grid.ofRows
private theorem box30328_16_gram371_left_eq : splitChild? row30328Orientation.signs box30328_16_gram371_run0 0 0 0 7 (126123127244601) false = box30328_16_gram371_left := by decide +kernel

private def box30328_16_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram371_run0 0 0 0 7 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram371_right : Option (Grid 12) := box30328_16_gram371_rightRows.map Grid.ofRows
private theorem box30328_16_gram371_right_eq : splitChild? row30328Orientation.signs box30328_16_gram371_run0 0 0 0 7 (126123127244601) true = box30328_16_gram371_right := by decide +kernel

private def box30328_16_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram371_left.bind (run row30328Orientation.signs 3 0x517071507120))).map Grid.toRows)
private def box30328_16_gram372_run0 : Option (Grid 12) := box30328_16_gram372_run0Rows.map Grid.ofRows
private theorem box30328_16_gram372_run0_eq : (box30328_16_gram371_left.bind (run row30328Orientation.signs 3 0x517071507120)) = box30328_16_gram372_run0 := by decide +kernel

private theorem box30328_16_gram372_run : box30328_16_gram371_left.bind (run row30328Orientation.signs 3 0x517071507120) = box30328_16_gram372_run0 :=
  box30328_16_gram372_run0_eq

def box30328_16_gram372 : Tree 12 := .close 3 0x517071507120
private theorem box30328_16_gram372_checked : box30328_16_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram371_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram372_run (by decide +kernel)

private def box30328_16_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram371_right.bind (run row30328Orientation.signs 32 0x658385638653657263727632653272a05310321063b853b731b7a2b5b3a5b1a571a5a1756572a372a172a07272a08650a12071205310b21053a7b0a7a07380736572a3723172a072607232707230))).map Grid.toRows)
private def box30328_16_gram373_run0 : Option (Grid 12) := box30328_16_gram373_run0Rows.map Grid.ofRows
private theorem box30328_16_gram373_run0_eq : (box30328_16_gram371_right.bind (run row30328Orientation.signs 32 0x658385638653657263727632653272a05310321063b853b731b7a2b5b3a5b1a571a5a1756572a372a172a07272a08650a12071205310b21053a7b0a7a07380736572a3723172a072607232707230)) = box30328_16_gram373_run0 := by decide +kernel

private def box30328_16_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram373_run0.bind (run row30328Orientation.signs 7 0x6583856386536572637276326532))).map Grid.toRows)
private def box30328_16_gram373_run32 : Option (Grid 12) := box30328_16_gram373_run32Rows.map Grid.ofRows
private theorem box30328_16_gram373_run32_eq : (box30328_16_gram373_run0.bind (run row30328Orientation.signs 7 0x6583856386536572637276326532)) = box30328_16_gram373_run32 := by decide +kernel

private theorem box30328_16_gram373_run : box30328_16_gram371_right.bind (run row30328Orientation.signs 39 0x658385638653657263727632653272a05310321063b853b731b7a2b5b3a5b1a571a5a1756572a372a172a07272a08650a12071205310b21053a7b0a7a07380736572a3723172a072607232707230) = box30328_16_gram373_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x658385638653657263727632653272a05310321063b853b731b7a2b5b3a5b1a571a5a1756572a372a172a07272a08650a12071205310b21053a7b0a7a07380736572a3723172a072607232707230 box30328_16_gram373_run0_eq (box30328_16_gram373_run32_eq)

def box30328_16_gram373 : Tree 12 := .close 39 0x658385638653657263727632653272a05310321063b853b731b7a2b5b3a5b1a571a5a1756572a372a172a07272a08650a12071205310b21053a7b0a7a07380736572a3723172a072607232707230
private theorem box30328_16_gram373_checked : box30328_16_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram371_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram373_run (by decide +kernel)

def box30328_16_gram371 : Tree 12 := .split 9 0x71a572a0a1b7a0b5b05271203120b2102150 0 7 (126123127244601) box30328_16_gram372 box30328_16_gram373
private theorem box30328_16_gram371_checked : box30328_16_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram369_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram371_run box30328_16_gram371_left_eq box30328_16_gram371_right_eq box30328_16_gram372_checked box30328_16_gram373_checked

def box30328_16_gram369 : Tree 12 := .split 11 0x3270807372a065b765a7b3a7b0a787b5ba75a07272a0 0 5 (126123127244601) box30328_16_gram370 box30328_16_gram371
private theorem box30328_16_gram369_checked : box30328_16_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram361_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram369_run box30328_16_gram369_left_eq box30328_16_gram369_right_eq box30328_16_gram370_checked box30328_16_gram371_checked

def box30328_16_gram361 : Tree 12 := .split 0 0x0 5 7 (-142113432226200) box30328_16_gram362 box30328_16_gram369
private theorem box30328_16_gram361_checked : box30328_16_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram360_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram361_run box30328_16_gram361_left_eq box30328_16_gram361_right_eq box30328_16_gram362_checked box30328_16_gram369_checked

private def box30328_16_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram360_right.bind (run row30328Orientation.signs 16 0xa07272a0a07272a0a07272a0a07272a06372a07272a0a0738073a07232707230))).map Grid.toRows)
private def box30328_16_gram374_run0 : Option (Grid 12) := box30328_16_gram374_run0Rows.map Grid.ofRows
private theorem box30328_16_gram374_run0_eq : (box30328_16_gram360_right.bind (run row30328Orientation.signs 16 0xa07272a0a07272a0a07272a0a07272a06372a07272a0a0738073a07232707230)) = box30328_16_gram374_run0 := by decide +kernel

private theorem box30328_16_gram374_run : box30328_16_gram360_right.bind (run row30328Orientation.signs 16 0xa07272a0a07272a0a07272a0a07272a06372a07272a0a0738073a07232707230) = box30328_16_gram374_run0 :=
  box30328_16_gram374_run0_eq

private def box30328_16_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram374_run0 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram374_left : Option (Grid 12) := box30328_16_gram374_leftRows.map Grid.ofRows
private theorem box30328_16_gram374_left_eq : splitChild? row30328Orientation.signs box30328_16_gram374_run0 0 0 5 7 (-142113432226200) false = box30328_16_gram374_left := by decide +kernel

private def box30328_16_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram374_run0 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram374_right : Option (Grid 12) := box30328_16_gram374_rightRows.map Grid.ofRows
private theorem box30328_16_gram374_right_eq : splitChild? row30328Orientation.signs box30328_16_gram374_run0 0 0 5 7 (-142113432226200) true = box30328_16_gram374_right := by decide +kernel

private def box30328_16_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram374_left.bind (run row30328Orientation.signs 32 0x76306320607363b88653637086506520532063b853b760736052b3a063b86572a072b052b3a0b2a072a08650a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0))).map Grid.toRows)
private def box30328_16_gram375_run0 : Option (Grid 12) := box30328_16_gram375_run0Rows.map Grid.ofRows
private theorem box30328_16_gram375_run0_eq : (box30328_16_gram374_left.bind (run row30328Orientation.signs 32 0x76306320607363b88653637086506520532063b853b760736052b3a063b86572a072b052b3a0b2a072a08650a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0)) = box30328_16_gram375_run0 := by decide +kernel

private def box30328_16_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram375_run0.bind (run row30328Orientation.signs 3 0x763063206073))).map Grid.toRows)
private def box30328_16_gram375_run32 : Option (Grid 12) := box30328_16_gram375_run32Rows.map Grid.ofRows
private theorem box30328_16_gram375_run32_eq : (box30328_16_gram375_run0.bind (run row30328Orientation.signs 3 0x763063206073)) = box30328_16_gram375_run32 := by decide +kernel

private theorem box30328_16_gram375_run : box30328_16_gram374_left.bind (run row30328Orientation.signs 35 0x76306320607363b88653637086506520532063b853b760736052b3a063b86572a072b052b3a0b2a072a08650a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0) = box30328_16_gram375_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x76306320607363b88653637086506520532063b853b760736052b3a063b86572a072b052b3a0b2a072a08650a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0 box30328_16_gram375_run0_eq (box30328_16_gram375_run32_eq)

def box30328_16_gram375 : Tree 12 := .close 35 0x76306320607363b88653637086506520532063b853b760736052b3a063b86572a072b052b3a0b2a072a08650a372a072b052605272a03270b2a7b2a5b0a5ba756572a07272a0
private theorem box30328_16_gram375_checked : box30328_16_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram374_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram375_run (by decide +kernel)

private def box30328_16_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram374_right.bind (run row30328Orientation.signs 26 0x8073805282b686758765b26565206073637063b8b3a586508230532053a7b2a78073a372605272a0327065a7b3a787b5ba756572))).map Grid.toRows)
private def box30328_16_gram376_run0 : Option (Grid 12) := box30328_16_gram376_run0Rows.map Grid.ofRows
private theorem box30328_16_gram376_run0_eq : (box30328_16_gram374_right.bind (run row30328Orientation.signs 26 0x8073805282b686758765b26565206073637063b8b3a586508230532053a7b2a78073a372605272a0327065a7b3a787b5ba756572)) = box30328_16_gram376_run0 := by decide +kernel

private theorem box30328_16_gram376_run : box30328_16_gram374_right.bind (run row30328Orientation.signs 26 0x8073805282b686758765b26565206073637063b8b3a586508230532053a7b2a78073a372605272a0327065a7b3a787b5ba756572) = box30328_16_gram376_run0 :=
  box30328_16_gram376_run0_eq

def box30328_16_gram376 : Tree 12 := .close 26 0x8073805282b686758765b26565206073637063b8b3a586508230532053a7b2a78073a372605272a0327065a7b3a787b5ba756572
private theorem box30328_16_gram376_checked : box30328_16_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram374_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram376_run (by decide +kernel)

def box30328_16_gram374 : Tree 12 := .split 16 0xa07272a0a07272a0a07272a0a07272a06372a07272a0a0738073a07232707230 5 7 (-142113432226200) box30328_16_gram375 box30328_16_gram376
private theorem box30328_16_gram374_checked : box30328_16_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram360_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram374_run box30328_16_gram374_left_eq box30328_16_gram374_right_eq box30328_16_gram375_checked box30328_16_gram376_checked

def box30328_16_gram360 : Tree 12 := .split 0 0x0 0 7 (137666693116435) box30328_16_gram361 box30328_16_gram374
theorem box30328_16_gram360_checked : box30328_16_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram359_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram360_run box30328_16_gram360_left_eq box30328_16_gram360_right_eq box30328_16_gram361_checked box30328_16_gram374_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
