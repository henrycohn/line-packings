module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram205_right.bind (run row30328Orientation.signs 8 0x72a071a5b052a051a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram221_run0 : Option (Grid 12) := box30328_23_gram221_run0Rows.map Grid.ofRows
private theorem box30328_23_gram221_run0_eq : (box30328_23_gram205_right.bind (run row30328Orientation.signs 8 0x72a071a5b052a051a1b5a0b5b2a5ba75)) = box30328_23_gram221_run0 := by decide +kernel

private theorem box30328_23_gram221_run : box30328_23_gram205_right.bind (run row30328Orientation.signs 8 0x72a071a5b052a051a1b5a0b5b2a5ba75) = box30328_23_gram221_run0 :=
  box30328_23_gram221_run0_eq

private def box30328_23_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram221_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram221_left : Option (Grid 12) := box30328_23_gram221_leftRows.map Grid.ofRows
private theorem box30328_23_gram221_left_eq : splitChild? row30328Orientation.signs box30328_23_gram221_run0 0 0 0 7 (105745263104631) false = box30328_23_gram221_left := by decide +kernel

private def box30328_23_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram221_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram221_right : Option (Grid 12) := box30328_23_gram221_rightRows.map Grid.ofRows
private theorem box30328_23_gram221_right_eq : splitChild? row30328Orientation.signs box30328_23_gram221_run0 0 0 0 7 (105745263104631) true = box30328_23_gram221_right := by decide +kernel

private def box30328_23_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram221_left.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07271207210))).map Grid.toRows)
private def box30328_23_gram222_run0 : Option (Grid 12) := box30328_23_gram222_run0Rows.map Grid.ofRows
private theorem box30328_23_gram222_run0_eq : (box30328_23_gram221_left.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07271207210)) = box30328_23_gram222_run0 := by decide +kernel

private theorem box30328_23_gram222_run : box30328_23_gram221_left.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07271207210) = box30328_23_gram222_run0 :=
  box30328_23_gram222_run0_eq

private def box30328_23_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram222_run0 0 0 0 5 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram222_left : Option (Grid 12) := box30328_23_gram222_leftRows.map Grid.ofRows
private theorem box30328_23_gram222_left_eq : splitChild? row30328Orientation.signs box30328_23_gram222_run0 0 0 0 5 (128517674419536) false = box30328_23_gram222_left := by decide +kernel

private def box30328_23_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram222_run0 0 0 0 5 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram222_right : Option (Grid 12) := box30328_23_gram222_rightRows.map Grid.ofRows
private theorem box30328_23_gram222_right_eq : splitChild? row30328Orientation.signs box30328_23_gram222_run0 0 0 0 5 (128517674419536) true = box30328_23_gram222_right := by decide +kernel

private def box30328_23_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram222_left.bind (run row30328Orientation.signs 32 0x8076768560858765658380738653876253626052873276328532653263b882b66583865365b086a063b88673a85365a263a2a672a3726372607280528732a8b78753a253825382305320321053b7b07380738753b3703170531053b731b7b3a07120721072b571a5a372a172a072b052b271b071a05132703120721071a5b0a5a172a05172a0a1207120a0512150))).map Grid.toRows)
private def box30328_23_gram223_run0 : Option (Grid 12) := box30328_23_gram223_run0Rows.map Grid.ofRows
private theorem box30328_23_gram223_run0_eq : (box30328_23_gram222_left.bind (run row30328Orientation.signs 32 0x8076768560858765658380738653876253626052873276328532653263b882b66583865365b086a063b88673a85365a263a2a672a3726372607280528732a8b78753a253825382305320321053b7b07380738753b3703170531053b731b7b3a07120721072b571a5a372a172a072b052b271b071a05132703120721071a5b0a5a172a05172a0a1207120a0512150)) = box30328_23_gram223_run0 := by decide +kernel

private def box30328_23_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram223_run0.bind (run row30328Orientation.signs 32 0x8076768560858765658380738653876253626052873276328532653263b882b66583865365b086a063b88673a85365a263a2a672a3726372607280528732a8b78753a253825382305320321053b7))).map Grid.toRows)
private def box30328_23_gram223_run32 : Option (Grid 12) := box30328_23_gram223_run32Rows.map Grid.ofRows
private theorem box30328_23_gram223_run32_eq : (box30328_23_gram223_run0.bind (run row30328Orientation.signs 32 0x8076768560858765658380738653876253626052873276328532653263b882b66583865365b086a063b88673a85365a263a2a672a3726372607280528732a8b78753a253825382305320321053b7)) = box30328_23_gram223_run32 := by decide +kernel

private def box30328_23_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram223_run32.bind (run row30328Orientation.signs 7 0x8076768560858765658380738653))).map Grid.toRows)
private def box30328_23_gram223_run64 : Option (Grid 12) := box30328_23_gram223_run64Rows.map Grid.ofRows
private theorem box30328_23_gram223_run64_eq : (box30328_23_gram223_run32.bind (run row30328Orientation.signs 7 0x8076768560858765658380738653)) = box30328_23_gram223_run64 := by decide +kernel

private theorem box30328_23_gram223_run : box30328_23_gram222_left.bind (run row30328Orientation.signs 71 0x8076768560858765658380738653876253626052873276328532653263b882b66583865365b086a063b88673a85365a263a2a672a3726372607280528732a8b78753a253825382305320321053b7b07380738753b3703170531053b731b7b3a07120721072b571a5a372a172a072b052b271b071a05132703120721071a5b0a5a172a05172a0a1207120a0512150) = box30328_23_gram223_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x8076768560858765658380738653876253626052873276328532653263b882b66583865365b086a063b88673a85365a263a2a672a3726372607280528732a8b78753a253825382305320321053b7b07380738753b3703170531053b731b7b3a07120721072b571a5a372a172a072b052b271b071a05132703120721071a5b0a5a172a05172a0a1207120a0512150 box30328_23_gram223_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x8076768560858765658380738653876253626052873276328532653263b882b66583865365b086a063b88673a85365a263a2a672a3726372607280528732a8b78753a253825382305320321053b7 box30328_23_gram223_run32_eq (box30328_23_gram223_run64_eq))

def box30328_23_gram223 : Tree 12 := .close 71 0x8076768560858765658380738653876253626052873276328532653263b882b66583865365b086a063b88673a85365a263a2a672a3726372607280528732a8b78753a253825382305320321053b7b07380738753b3703170531053b731b7b3a07120721072b571a5a372a172a072b052b271b071a05132703120721071a5b0a5a172a05172a0a1207120a0512150
private theorem box30328_23_gram223_checked : box30328_23_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram222_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram223_run (by decide +kernel)

private def box30328_23_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram222_right.bind (run row30328Orientation.signs 32 0xb370321053b7317031b771b0b3a0a372a072b052b271b071a05171b072a032703120721072b5a0b571a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a051a1b071b072a071a5b0a5a172b052b271a0512150))).map Grid.toRows)
private def box30328_23_gram224_run0 : Option (Grid 12) := box30328_23_gram224_run0Rows.map Grid.ofRows
private theorem box30328_23_gram224_run0_eq : (box30328_23_gram222_right.bind (run row30328Orientation.signs 32 0xb370321053b7317031b771b0b3a0a372a072b052b271b071a05171b072a032703120721072b5a0b571a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a051a1b071b072a071a5b0a5a172b052b271a0512150)) = box30328_23_gram224_run0 := by decide +kernel

private def box30328_23_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram224_run0.bind (run row30328Orientation.signs 12 0xb370321053b7317031b771b0b3a0a372a072b052b271b071))).map Grid.toRows)
private def box30328_23_gram224_run32 : Option (Grid 12) := box30328_23_gram224_run32Rows.map Grid.ofRows
private theorem box30328_23_gram224_run32_eq : (box30328_23_gram224_run0.bind (run row30328Orientation.signs 12 0xb370321053b7317031b771b0b3a0a372a072b052b271b071)) = box30328_23_gram224_run32 := by decide +kernel

private theorem box30328_23_gram224_run : box30328_23_gram222_right.bind (run row30328Orientation.signs 44 0xb370321053b7317031b771b0b3a0a372a072b052b271b071a05171b072a032703120721072b5a0b571a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a051a1b071b072a071a5b0a5a172b052b271a0512150) = box30328_23_gram224_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0xb370321053b7317031b771b0b3a0a372a072b052b271b071a05171b072a032703120721072b5a0b571a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a051a1b071b072a071a5b0a5a172b052b271a0512150 box30328_23_gram224_run0_eq (box30328_23_gram224_run32_eq)

private def box30328_23_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram224_run32 0 0 5 7 (-177074018621745) false).map Grid.toRows)
private def box30328_23_gram224_left : Option (Grid 12) := box30328_23_gram224_leftRows.map Grid.ofRows
private theorem box30328_23_gram224_left_eq : splitChild? row30328Orientation.signs box30328_23_gram224_run32 0 0 5 7 (-177074018621745) false = box30328_23_gram224_left := by decide +kernel

private def box30328_23_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram224_run32 0 0 5 7 (-177074018621745) true).map Grid.toRows)
private def box30328_23_gram224_right : Option (Grid 12) := box30328_23_gram224_rightRows.map Grid.ofRows
private theorem box30328_23_gram224_right_eq : splitChild? row30328Orientation.signs box30328_23_gram224_run32 0 0 5 7 (-177074018621745) true = box30328_23_gram224_right := by decide +kernel

private def box30328_23_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram224_left.bind (run row30328Orientation.signs 32 0x852080b6827680738762605287328650652060b882b680b6658386738073825365726372876286a072a0321063b882b686738073a8538753a2538253a672a3726372a072607272a03170823053b7a8b572b571a5b0a5ba7580738753))).map Grid.toRows)
private def box30328_23_gram225_run0 : Option (Grid 12) := box30328_23_gram225_run0Rows.map Grid.ofRows
private theorem box30328_23_gram225_run0_eq : (box30328_23_gram224_left.bind (run row30328Orientation.signs 32 0x852080b6827680738762605287328650652060b882b680b6658386738073825365726372876286a072a0321063b882b686738073a8538753a2538253a672a3726372a072607272a03170823053b7a8b572b571a5b0a5ba7580738753)) = box30328_23_gram225_run0 := by decide +kernel

private def box30328_23_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram225_run0.bind (run row30328Orientation.signs 14 0x852080b6827680738762605287328650652060b882b680b665838673))).map Grid.toRows)
private def box30328_23_gram225_run32 : Option (Grid 12) := box30328_23_gram225_run32Rows.map Grid.ofRows
private theorem box30328_23_gram225_run32_eq : (box30328_23_gram225_run0.bind (run row30328Orientation.signs 14 0x852080b6827680738762605287328650652060b882b680b665838673)) = box30328_23_gram225_run32 := by decide +kernel

private theorem box30328_23_gram225_run : box30328_23_gram224_left.bind (run row30328Orientation.signs 46 0x852080b6827680738762605287328650652060b882b680b6658386738073825365726372876286a072a0321063b882b686738073a8538753a2538253a672a3726372a072607272a03170823053b7a8b572b571a5b0a5ba7580738753) = box30328_23_gram225_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x852080b6827680738762605287328650652060b882b680b6658386738073825365726372876286a072a0321063b882b686738073a8538753a2538253a672a3726372a072607272a03170823053b7a8b572b571a5b0a5ba7580738753 box30328_23_gram225_run0_eq (box30328_23_gram225_run32_eq)

def box30328_23_gram225 : Tree 12 := .close 46 0x852080b6827680738762605287328650652060b882b680b6658386738073825365726372876286a072a0321063b882b686738073a8538753a2538253a672a3726372a072607272a03170823053b7a8b572b571a5b0a5ba7580738753
private theorem box30328_23_gram225_checked : box30328_23_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram224_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram225_run (by decide +kernel)

private def box30328_23_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram224_right.bind (run row30328Orientation.signs 32 0x7653638253828562865263528532653263b882b6658386538253637265b072a05320321063b8867382738753a253a3726372a0726072b07131707120721053b772b571a5a175))).map Grid.toRows)
private def box30328_23_gram226_run0 : Option (Grid 12) := box30328_23_gram226_run0Rows.map Grid.ofRows
private theorem box30328_23_gram226_run0_eq : (box30328_23_gram224_right.bind (run row30328Orientation.signs 32 0x7653638253828562865263528532653263b882b6658386538253637265b072a05320321063b8867382738753a253a3726372a0726072b07131707120721053b772b571a5a175)) = box30328_23_gram226_run0 := by decide +kernel

private def box30328_23_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram226_run0.bind (run row30328Orientation.signs 3 0x765363825382))).map Grid.toRows)
private def box30328_23_gram226_run32 : Option (Grid 12) := box30328_23_gram226_run32Rows.map Grid.ofRows
private theorem box30328_23_gram226_run32_eq : (box30328_23_gram226_run0.bind (run row30328Orientation.signs 3 0x765363825382)) = box30328_23_gram226_run32 := by decide +kernel

private theorem box30328_23_gram226_run : box30328_23_gram224_right.bind (run row30328Orientation.signs 35 0x7653638253828562865263528532653263b882b6658386538253637265b072a05320321063b8867382738753a253a3726372a0726072b07131707120721053b772b571a5a175) = box30328_23_gram226_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x7653638253828562865263528532653263b882b6658386538253637265b072a05320321063b8867382738753a253a3726372a0726072b07131707120721053b772b571a5a175 box30328_23_gram226_run0_eq (box30328_23_gram226_run32_eq)

def box30328_23_gram226 : Tree 12 := .close 35 0x7653638253828562865263528532653263b882b6658386538253637265b072a05320321063b8867382738753a253a3726372a0726072b07131707120721053b772b571a5a175
private theorem box30328_23_gram226_checked : box30328_23_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram224_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram226_run (by decide +kernel)

def box30328_23_gram224 : Tree 12 := .split 44 0xb370321053b7317031b771b0b3a0a372a072b052b271b071a05171b072a032703120721072b5a0b571a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a051a1b071b072a071a5b0a5a172b052b271a0512150 5 7 (-177074018621745) box30328_23_gram225 box30328_23_gram226
private theorem box30328_23_gram224_checked : box30328_23_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram222_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram224_run box30328_23_gram224_left_eq box30328_23_gram224_right_eq box30328_23_gram225_checked box30328_23_gram226_checked

def box30328_23_gram222 : Tree 12 := .split 6 0x72a0a07272a0a07271207210 0 5 (128517674419536) box30328_23_gram223 box30328_23_gram224
private theorem box30328_23_gram222_checked : box30328_23_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram221_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram222_run box30328_23_gram222_left_eq box30328_23_gram222_right_eq box30328_23_gram223_checked box30328_23_gram224_checked

private def box30328_23_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram221_right.bind (run row30328Orientation.signs 32 0xb073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a0b052a051a1b0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072a051a1b0b3a072a0b073a372a051b3a03270a120b073a372a072a051b3a072a03270a120b073a372a07272a0b3a7a3726372a07232707230))).map Grid.toRows)
private def box30328_23_gram227_run0 : Option (Grid 12) := box30328_23_gram227_run0Rows.map Grid.ofRows
private theorem box30328_23_gram227_run0_eq : (box30328_23_gram221_right.bind (run row30328Orientation.signs 32 0xb073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a0b052a051a1b0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072a051a1b0b3a072a0b073a372a051b3a03270a120b073a372a072a051b3a072a03270a120b073a372a07272a0b3a7a3726372a07232707230)) = box30328_23_gram227_run0 := by decide +kernel

private def box30328_23_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram227_run0.bind (run row30328Orientation.signs 32 0xb073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a0b052a051a1b0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a0))).map Grid.toRows)
private def box30328_23_gram227_run32 : Option (Grid 12) := box30328_23_gram227_run32Rows.map Grid.ofRows
private theorem box30328_23_gram227_run32_eq : (box30328_23_gram227_run0.bind (run row30328Orientation.signs 32 0xb073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a0b052a051a1b0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a0)) = box30328_23_gram227_run32 := by decide +kernel

private def box30328_23_gram227_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram227_run32.bind (run row30328Orientation.signs 31 0xb073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073))).map Grid.toRows)
private def box30328_23_gram227_run64 : Option (Grid 12) := box30328_23_gram227_run64Rows.map Grid.ofRows
private theorem box30328_23_gram227_run64_eq : (box30328_23_gram227_run32.bind (run row30328Orientation.signs 31 0xb073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073)) = box30328_23_gram227_run64 := by decide +kernel

private theorem box30328_23_gram227_run : box30328_23_gram221_right.bind (run row30328Orientation.signs 95 0xb073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a0b052a051a1b0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072a051a1b0b3a072a0b073a372a051b3a03270a120b073a372a072a051b3a072a03270a120b073a372a07272a0b3a7a3726372a07232707230) = box30328_23_gram227_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0xb073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a0b052a051a1b0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072a051a1b0b3a072a0b073a372a051b3a03270a120b073a372a072a051b3a072a03270a120b073a372a07272a0b3a7a3726372a07232707230 box30328_23_gram227_run0_eq (run_from_eq row30328Orientation.signs 32 31 0xb073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a0b052a051a1b0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a0 box30328_23_gram227_run32_eq (box30328_23_gram227_run64_eq))

private def box30328_23_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram227_run64 0 0 0 5 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram227_left : Option (Grid 12) := box30328_23_gram227_leftRows.map Grid.ofRows
private theorem box30328_23_gram227_left_eq : splitChild? row30328Orientation.signs box30328_23_gram227_run64 0 0 0 5 (128517674419536) false = box30328_23_gram227_left := by decide +kernel

private def box30328_23_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram227_run64 0 0 0 5 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram227_right : Option (Grid 12) := box30328_23_gram227_rightRows.map Grid.ofRows
private theorem box30328_23_gram227_right_eq : splitChild? row30328Orientation.signs box30328_23_gram227_run64 0 0 0 5 (128517674419536) true = box30328_23_gram227_right := by decide +kernel

private def box30328_23_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram227_left.bind (run row30328Orientation.signs 15 0x6370b25053b7b073607272a0b37071203120b073b052a051a1b0b3a02150))).map Grid.toRows)
private def box30328_23_gram228_run0 : Option (Grid 12) := box30328_23_gram228_run0Rows.map Grid.ofRows
private theorem box30328_23_gram228_run0_eq : (box30328_23_gram227_left.bind (run row30328Orientation.signs 15 0x6370b25053b7b073607272a0b37071203120b073b052a051a1b0b3a02150)) = box30328_23_gram228_run0 := by decide +kernel

private theorem box30328_23_gram228_run : box30328_23_gram227_left.bind (run row30328Orientation.signs 15 0x6370b25053b7b073607272a0b37071203120b073b052a051a1b0b3a02150) = box30328_23_gram228_run0 :=
  box30328_23_gram228_run0_eq

private def box30328_23_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram228_run0 0 0 5 7 (-177074018621745) false).map Grid.toRows)
private def box30328_23_gram228_left : Option (Grid 12) := box30328_23_gram228_leftRows.map Grid.ofRows
private theorem box30328_23_gram228_left_eq : splitChild? row30328Orientation.signs box30328_23_gram228_run0 0 0 5 7 (-177074018621745) false = box30328_23_gram228_left := by decide +kernel

private def box30328_23_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram228_run0 0 0 5 7 (-177074018621745) true).map Grid.toRows)
private def box30328_23_gram228_right : Option (Grid 12) := box30328_23_gram228_rightRows.map Grid.ofRows
private theorem box30328_23_gram228_right_eq : splitChild? row30328Orientation.signs box30328_23_gram228_run0 0 0 5 7 (-177074018621745) true = box30328_23_gram228_right := by decide +kernel

private def box30328_23_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram228_left.bind (run row30328Orientation.signs 32 0x65838563865385626352653263b882b665838253637286a05320321063b88073a8538753a672a372a072317086508230321053b731b7a8b572b571a5ba75807387536572))).map Grid.toRows)
private def box30328_23_gram229_run0 : Option (Grid 12) := box30328_23_gram229_run0Rows.map Grid.ofRows
private theorem box30328_23_gram229_run0_eq : (box30328_23_gram228_left.bind (run row30328Orientation.signs 32 0x65838563865385626352653263b882b665838253637286a05320321063b88073a8538753a672a372a072317086508230321053b731b7a8b572b571a5ba75807387536572)) = box30328_23_gram229_run0 := by decide +kernel

private def box30328_23_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram229_run0.bind (run row30328Orientation.signs 2 0x65838563))).map Grid.toRows)
private def box30328_23_gram229_run32 : Option (Grid 12) := box30328_23_gram229_run32Rows.map Grid.ofRows
private theorem box30328_23_gram229_run32_eq : (box30328_23_gram229_run0.bind (run row30328Orientation.signs 2 0x65838563)) = box30328_23_gram229_run32 := by decide +kernel

private theorem box30328_23_gram229_run : box30328_23_gram228_left.bind (run row30328Orientation.signs 34 0x65838563865385626352653263b882b665838253637286a05320321063b88073a8538753a672a372a072317086508230321053b731b7a8b572b571a5ba75807387536572) = box30328_23_gram229_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x65838563865385626352653263b882b665838253637286a05320321063b88073a8538753a672a372a072317086508230321053b731b7a8b572b571a5ba75807387536572 box30328_23_gram229_run0_eq (box30328_23_gram229_run32_eq)

def box30328_23_gram229 : Tree 12 := .close 34 0x65838563865385626352653263b882b665838253637286a05320321063b88073a8538753a672a372a072317086508230321053b731b7a8b572b571a5ba75807387536572
private theorem box30328_23_gram229_checked : box30328_23_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram228_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram229_run (by decide +kernel)

private def box30328_23_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram228_right.bind (run row30328Orientation.signs 30 0x85628532653263b882b665838253637286a05320321063b8867382738073a8538753a672a07260723170532072103210a3b753b731b7a8b571a5ba75))).map Grid.toRows)
private def box30328_23_gram230_run0 : Option (Grid 12) := box30328_23_gram230_run0Rows.map Grid.ofRows
private theorem box30328_23_gram230_run0_eq : (box30328_23_gram228_right.bind (run row30328Orientation.signs 30 0x85628532653263b882b665838253637286a05320321063b8867382738073a8538753a672a07260723170532072103210a3b753b731b7a8b571a5ba75)) = box30328_23_gram230_run0 := by decide +kernel

private theorem box30328_23_gram230_run : box30328_23_gram228_right.bind (run row30328Orientation.signs 30 0x85628532653263b882b665838253637286a05320321063b8867382738073a8538753a672a07260723170532072103210a3b753b731b7a8b571a5ba75) = box30328_23_gram230_run0 :=
  box30328_23_gram230_run0_eq

def box30328_23_gram230 : Tree 12 := .close 30 0x85628532653263b882b665838253637286a05320321063b8867382738073a8538753a672a07260723170532072103210a3b753b731b7a8b571a5ba75
private theorem box30328_23_gram230_checked : box30328_23_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram228_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram230_run (by decide +kernel)

def box30328_23_gram228 : Tree 12 := .split 15 0x6370b25053b7b073607272a0b37071203120b073b052a051a1b0b3a02150 5 7 (-177074018621745) box30328_23_gram229 box30328_23_gram230
private theorem box30328_23_gram228_checked : box30328_23_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram227_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram228_run box30328_23_gram228_left_eq box30328_23_gram228_right_eq box30328_23_gram229_checked box30328_23_gram230_checked

private def box30328_23_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram227_right.bind (run row30328Orientation.signs 9 0x71b032a0b3703120b073b052a051b3a02150))).map Grid.toRows)
private def box30328_23_gram231_run0 : Option (Grid 12) := box30328_23_gram231_run0Rows.map Grid.ofRows
private theorem box30328_23_gram231_run0_eq : (box30328_23_gram227_right.bind (run row30328Orientation.signs 9 0x71b032a0b3703120b073b052a051b3a02150)) = box30328_23_gram231_run0 := by decide +kernel

private theorem box30328_23_gram231_run : box30328_23_gram227_right.bind (run row30328Orientation.signs 9 0x71b032a0b3703120b073b052a051b3a02150) = box30328_23_gram231_run0 :=
  box30328_23_gram231_run0_eq

private def box30328_23_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram231_run0 0 0 5 7 (-177074018621745) false).map Grid.toRows)
private def box30328_23_gram231_left : Option (Grid 12) := box30328_23_gram231_leftRows.map Grid.ofRows
private theorem box30328_23_gram231_left_eq : splitChild? row30328Orientation.signs box30328_23_gram231_run0 0 0 5 7 (-177074018621745) false = box30328_23_gram231_left := by decide +kernel

private def box30328_23_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram231_run0 0 0 5 7 (-177074018621745) true).map Grid.toRows)
private def box30328_23_gram231_right : Option (Grid 12) := box30328_23_gram231_rightRows.map Grid.ofRows
private theorem box30328_23_gram231_right_eq : splitChild? row30328Orientation.signs box30328_23_gram231_run0 0 0 5 7 (-177074018621745) true = box30328_23_gram231_right := by decide +kernel

private def box30328_23_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram231_left.bind (run row30328Orientation.signs 28 0x7063605263b86583865363726532321063b886a031708073a85387533172605232a053b7a8b5a0b571a5ba75a6726572a372a17272507150))).map Grid.toRows)
private def box30328_23_gram232_run0 : Option (Grid 12) := box30328_23_gram232_run0Rows.map Grid.ofRows
private theorem box30328_23_gram232_run0_eq : (box30328_23_gram231_left.bind (run row30328Orientation.signs 28 0x7063605263b86583865363726532321063b886a031708073a85387533172605232a053b7a8b5a0b571a5ba75a6726572a372a17272507150)) = box30328_23_gram232_run0 := by decide +kernel

private theorem box30328_23_gram232_run : box30328_23_gram231_left.bind (run row30328Orientation.signs 28 0x7063605263b86583865363726532321063b886a031708073a85387533172605232a053b7a8b5a0b571a5ba75a6726572a372a17272507150) = box30328_23_gram232_run0 :=
  box30328_23_gram232_run0_eq

def box30328_23_gram232 : Tree 12 := .close 28 0x7063605263b86583865363726532321063b886a031708073a85387533172605232a053b7a8b5a0b571a5ba75a6726572a372a17272507150
private theorem box30328_23_gram232_checked : box30328_23_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram231_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram232_run (by decide +kernel)

private def box30328_23_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram231_right.bind (run row30328Orientation.signs 32 0x8752873272868276876565837263865382536372873265325310321063b882b686a0317082308073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75))).map Grid.toRows)
private def box30328_23_gram233_run0 : Option (Grid 12) := box30328_23_gram233_run0Rows.map Grid.ofRows
private theorem box30328_23_gram233_run0_eq : (box30328_23_gram231_right.bind (run row30328Orientation.signs 32 0x8752873272868276876565837263865382536372873265325310321063b882b686a0317082308073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75)) = box30328_23_gram233_run0 := by decide +kernel

private def box30328_23_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram233_run0.bind (run row30328Orientation.signs 1 0x8752))).map Grid.toRows)
private def box30328_23_gram233_run32 : Option (Grid 12) := box30328_23_gram233_run32Rows.map Grid.ofRows
private theorem box30328_23_gram233_run32_eq : (box30328_23_gram233_run0.bind (run row30328Orientation.signs 1 0x8752)) = box30328_23_gram233_run32 := by decide +kernel

private theorem box30328_23_gram233_run : box30328_23_gram231_right.bind (run row30328Orientation.signs 33 0x8752873272868276876565837263865382536372873265325310321063b882b686a0317082308073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75) = box30328_23_gram233_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x8752873272868276876565837263865382536372873265325310321063b882b686a0317082308073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75 box30328_23_gram233_run0_eq (box30328_23_gram233_run32_eq)

def box30328_23_gram233 : Tree 12 := .close 33 0x8752873272868276876565837263865382536372873265325310321063b882b686a0317082308073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75
private theorem box30328_23_gram233_checked : box30328_23_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram231_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram233_run (by decide +kernel)

def box30328_23_gram231 : Tree 12 := .split 9 0x71b032a0b3703120b073b052a051b3a02150 5 7 (-177074018621745) box30328_23_gram232 box30328_23_gram233
private theorem box30328_23_gram231_checked : box30328_23_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram227_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram231_run box30328_23_gram231_left_eq box30328_23_gram231_right_eq box30328_23_gram232_checked box30328_23_gram233_checked

def box30328_23_gram227 : Tree 12 := .split 95 0xb073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a0b052a051a1b0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072a051a1b0b3a072a0b073a372a051b3a03270a120b073a372a072a051b3a072a03270a120b073a372a07272a0b3a7a3726372a07232707230 0 5 (128517674419536) box30328_23_gram228 box30328_23_gram231
private theorem box30328_23_gram227_checked : box30328_23_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram221_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram227_run box30328_23_gram227_left_eq box30328_23_gram227_right_eq box30328_23_gram228_checked box30328_23_gram231_checked

def box30328_23_gram221 : Tree 12 := .split 8 0x72a071a5b052a051a1b5a0b5b2a5ba75 0 7 (105745263104631) box30328_23_gram222 box30328_23_gram227
theorem box30328_23_gram221_checked : box30328_23_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram205_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram221_run box30328_23_gram221_left_eq box30328_23_gram221_right_eq box30328_23_gram222_checked box30328_23_gram227_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
