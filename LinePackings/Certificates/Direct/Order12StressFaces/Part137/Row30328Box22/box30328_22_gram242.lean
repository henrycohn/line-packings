module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_22_gram242_run : box30328_22_gram212_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram212_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram212_right

private def box30328_22_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram212_right 0 0 5 7 (-187146056203559) false).map Grid.toRows)
private def box30328_22_gram242_left : Option (Grid 12) := box30328_22_gram242_leftRows.map Grid.ofRows
private theorem box30328_22_gram242_left_eq : splitChild? row30328Orientation.signs box30328_22_gram212_right 0 0 5 7 (-187146056203559) false = box30328_22_gram242_left := by decide +kernel

private def box30328_22_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram212_right 0 0 5 7 (-187146056203559) true).map Grid.toRows)
private def box30328_22_gram242_right : Option (Grid 12) := box30328_22_gram242_rightRows.map Grid.ofRows
private theorem box30328_22_gram242_right_eq : splitChild? row30328Orientation.signs box30328_22_gram212_right 0 0 5 7 (-187146056203559) true = box30328_22_gram242_right := by decide +kernel

private def box30328_22_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram242_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram243_run0 : Option (Grid 12) := box30328_22_gram243_run0Rows.map Grid.ofRows
private theorem box30328_22_gram243_run0_eq : (box30328_22_gram242_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram243_run0 := by decide +kernel

private theorem box30328_22_gram243_run : box30328_22_gram242_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram243_run0 :=
  box30328_22_gram243_run0_eq

def box30328_22_gram243 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram243_checked : box30328_22_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram242_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram243_run (by decide +kernel)

private def box30328_22_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram242_right.bind (run row30328Orientation.signs 27 0x72b571a5a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram244_run0 : Option (Grid 12) := box30328_22_gram244_run0Rows.map Grid.ofRows
private theorem box30328_22_gram244_run0_eq : (box30328_22_gram242_right.bind (run row30328Orientation.signs 27 0x72b571a5a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_22_gram244_run0 := by decide +kernel

private theorem box30328_22_gram244_run : box30328_22_gram242_right.bind (run row30328Orientation.signs 27 0x72b571a5a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_22_gram244_run0 :=
  box30328_22_gram244_run0_eq

private def box30328_22_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram244_run0 0 0 0 5 (150992513048507) false).map Grid.toRows)
private def box30328_22_gram244_left : Option (Grid 12) := box30328_22_gram244_leftRows.map Grid.ofRows
private theorem box30328_22_gram244_left_eq : splitChild? row30328Orientation.signs box30328_22_gram244_run0 0 0 0 5 (150992513048507) false = box30328_22_gram244_left := by decide +kernel

private def box30328_22_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram244_run0 0 0 0 5 (150992513048507) true).map Grid.toRows)
private def box30328_22_gram244_right : Option (Grid 12) := box30328_22_gram244_rightRows.map Grid.ofRows
private theorem box30328_22_gram244_right_eq : splitChild? row30328Orientation.signs box30328_22_gram244_run0 0 0 0 5 (150992513048507) true = box30328_22_gram244_right := by decide +kernel

private def box30328_22_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram244_left.bind (run row30328Orientation.signs 10 0x71b0b3a072a0a3703120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_22_gram245_run0 : Option (Grid 12) := box30328_22_gram245_run0Rows.map Grid.ofRows
private theorem box30328_22_gram245_run0_eq : (box30328_22_gram244_left.bind (run row30328Orientation.signs 10 0x71b0b3a072a0a3703120a0b5b0a5b052a0512150)) = box30328_22_gram245_run0 := by decide +kernel

private theorem box30328_22_gram245_run : box30328_22_gram244_left.bind (run row30328Orientation.signs 10 0x71b0b3a072a0a3703120a0b5b0a5b052a0512150) = box30328_22_gram245_run0 :=
  box30328_22_gram245_run0_eq

private def box30328_22_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram245_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram245_left : Option (Grid 12) := box30328_22_gram245_leftRows.map Grid.ofRows
private theorem box30328_22_gram245_left_eq : splitChild? row30328Orientation.signs box30328_22_gram245_run0 0 0 0 7 (105357406632722) false = box30328_22_gram245_left := by decide +kernel

private def box30328_22_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram245_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram245_right : Option (Grid 12) := box30328_22_gram245_rightRows.map Grid.ofRows
private theorem box30328_22_gram245_right_eq : splitChild? row30328Orientation.signs box30328_22_gram245_run0 0 0 0 7 (105357406632722) true = box30328_22_gram245_right := by decide +kernel

private def box30328_22_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram245_left.bind (run row30328Orientation.signs 32 0x852082767685728580737263865353828762805285326532873063b882b680738253538286728052873282b68673876272a063b882b686a0a853a2538253a672a3726372607272a08230a8b78073875353103210317053b731b771b0b370))).map Grid.toRows)
private def box30328_22_gram246_run0 : Option (Grid 12) := box30328_22_gram246_run0Rows.map Grid.ofRows
private theorem box30328_22_gram246_run0_eq : (box30328_22_gram245_left.bind (run row30328Orientation.signs 32 0x852082767685728580737263865353828762805285326532873063b882b680738253538286728052873282b68673876272a063b882b686a0a853a2538253a672a3726372607272a08230a8b78073875353103210317053b731b771b0b370)) = box30328_22_gram246_run0 := by decide +kernel

private def box30328_22_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram246_run0.bind (run row30328Orientation.signs 15 0x852082767685728580737263865353828762805285326532873063b882b6))).map Grid.toRows)
private def box30328_22_gram246_run32 : Option (Grid 12) := box30328_22_gram246_run32Rows.map Grid.ofRows
private theorem box30328_22_gram246_run32_eq : (box30328_22_gram246_run0.bind (run row30328Orientation.signs 15 0x852082767685728580737263865353828762805285326532873063b882b6)) = box30328_22_gram246_run32 := by decide +kernel

private theorem box30328_22_gram246_run : box30328_22_gram245_left.bind (run row30328Orientation.signs 47 0x852082767685728580737263865353828762805285326532873063b882b680738253538286728052873282b68673876272a063b882b686a0a853a2538253a672a3726372607272a08230a8b78073875353103210317053b731b771b0b370) = box30328_22_gram246_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x852082767685728580737263865353828762805285326532873063b882b680738253538286728052873282b68673876272a063b882b686a0a853a2538253a672a3726372607272a08230a8b78073875353103210317053b731b771b0b370 box30328_22_gram246_run0_eq (box30328_22_gram246_run32_eq)

def box30328_22_gram246 : Tree 12 := .close 47 0x852082767685728580737263865353828762805285326532873063b882b680738253538286728052873282b68673876272a063b882b686a0a853a2538253a672a3726372607272a08230a8b78073875353103210317053b731b771b0b370
private theorem box30328_22_gram246_checked : box30328_22_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram245_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram246_run (by decide +kernel)

private def box30328_22_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram245_right.bind (run row30328Orientation.signs 6 0x317232a0a37232a0b3707230))).map Grid.toRows)
private def box30328_22_gram247_run0 : Option (Grid 12) := box30328_22_gram247_run0Rows.map Grid.ofRows
private theorem box30328_22_gram247_run0_eq : (box30328_22_gram245_right.bind (run row30328Orientation.signs 6 0x317232a0a37232a0b3707230)) = box30328_22_gram247_run0 := by decide +kernel

private theorem box30328_22_gram247_run : box30328_22_gram245_right.bind (run row30328Orientation.signs 6 0x317232a0a37232a0b3707230) = box30328_22_gram247_run0 :=
  box30328_22_gram247_run0_eq

private def box30328_22_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram247_run0 0 0 5 7 (-176700886271219) false).map Grid.toRows)
private def box30328_22_gram247_left : Option (Grid 12) := box30328_22_gram247_leftRows.map Grid.ofRows
private theorem box30328_22_gram247_left_eq : splitChild? row30328Orientation.signs box30328_22_gram247_run0 0 0 5 7 (-176700886271219) false = box30328_22_gram247_left := by decide +kernel

private def box30328_22_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram247_run0 0 0 5 7 (-176700886271219) true).map Grid.toRows)
private def box30328_22_gram247_right : Option (Grid 12) := box30328_22_gram247_rightRows.map Grid.ofRows
private theorem box30328_22_gram247_right_eq : splitChild? row30328Orientation.signs box30328_22_gram247_run0 0 0 5 7 (-176700886271219) true = box30328_22_gram247_right := by decide +kernel

private def box30328_22_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram247_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram248_run0 : Option (Grid 12) := box30328_22_gram248_run0Rows.map Grid.ofRows
private theorem box30328_22_gram248_run0_eq : (box30328_22_gram247_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram248_run0 := by decide +kernel

private theorem box30328_22_gram248_run : box30328_22_gram247_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram248_run0 :=
  box30328_22_gram248_run0_eq

def box30328_22_gram248 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram248_checked : box30328_22_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram247_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram248_run (by decide +kernel)

private def box30328_22_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram247_right.bind (run row30328Orientation.signs 25 0x85208276807387628052873282b6825386a08230531032108073a8538753a67260523170a3b753b7a8b5a0b571a5ba756572))).map Grid.toRows)
private def box30328_22_gram249_run0 : Option (Grid 12) := box30328_22_gram249_run0Rows.map Grid.ofRows
private theorem box30328_22_gram249_run0_eq : (box30328_22_gram247_right.bind (run row30328Orientation.signs 25 0x85208276807387628052873282b6825386a08230531032108073a8538753a67260523170a3b753b7a8b5a0b571a5ba756572)) = box30328_22_gram249_run0 := by decide +kernel

private theorem box30328_22_gram249_run : box30328_22_gram247_right.bind (run row30328Orientation.signs 25 0x85208276807387628052873282b6825386a08230531032108073a8538753a67260523170a3b753b7a8b5a0b571a5ba756572) = box30328_22_gram249_run0 :=
  box30328_22_gram249_run0_eq

def box30328_22_gram249 : Tree 12 := .close 25 0x85208276807387628052873282b6825386a08230531032108073a8538753a67260523170a3b753b7a8b5a0b571a5ba756572
private theorem box30328_22_gram249_checked : box30328_22_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram247_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram249_run (by decide +kernel)

def box30328_22_gram247 : Tree 12 := .split 6 0x317232a0a37232a0b3707230 5 7 (-176700886271219) box30328_22_gram248 box30328_22_gram249
private theorem box30328_22_gram247_checked : box30328_22_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram245_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram247_run box30328_22_gram247_left_eq box30328_22_gram247_right_eq box30328_22_gram248_checked box30328_22_gram249_checked

def box30328_22_gram245 : Tree 12 := .split 10 0x71b0b3a072a0a3703120a0b5b0a5b052a0512150 0 7 (105357406632722) box30328_22_gram246 box30328_22_gram247
private theorem box30328_22_gram245_checked : box30328_22_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram244_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram245_run box30328_22_gram245_left_eq box30328_22_gram245_right_eq box30328_22_gram246_checked box30328_22_gram247_checked

private def box30328_22_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram244_right.bind (run row30328Orientation.signs 7 0xb052a051a1b0b2a0a0b5b0a5b052))).map Grid.toRows)
private def box30328_22_gram250_run0 : Option (Grid 12) := box30328_22_gram250_run0Rows.map Grid.ofRows
private theorem box30328_22_gram250_run0_eq : (box30328_22_gram244_right.bind (run row30328Orientation.signs 7 0xb052a051a1b0b2a0a0b5b0a5b052)) = box30328_22_gram250_run0 := by decide +kernel

private theorem box30328_22_gram250_run : box30328_22_gram244_right.bind (run row30328Orientation.signs 7 0xb052a051a1b0b2a0a0b5b0a5b052) = box30328_22_gram250_run0 :=
  box30328_22_gram250_run0_eq

private def box30328_22_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram250_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram250_left : Option (Grid 12) := box30328_22_gram250_leftRows.map Grid.ofRows
private theorem box30328_22_gram250_left_eq : splitChild? row30328Orientation.signs box30328_22_gram250_run0 0 0 0 7 (105357406632722) false = box30328_22_gram250_left := by decide +kernel

private def box30328_22_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram250_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram250_right : Option (Grid 12) := box30328_22_gram250_rightRows.map Grid.ofRows
private theorem box30328_22_gram250_right_eq : splitChild? row30328Orientation.signs box30328_22_gram250_run0 0 0 0 7 (105357406632722) true = box30328_22_gram250_right := by decide +kernel

private def box30328_22_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram250_left.bind (run row30328Orientation.signs 6 0x53b7b37071b0b3a032a0a370))).map Grid.toRows)
private def box30328_22_gram251_run0 : Option (Grid 12) := box30328_22_gram251_run0Rows.map Grid.ofRows
private theorem box30328_22_gram251_run0_eq : (box30328_22_gram250_left.bind (run row30328Orientation.signs 6 0x53b7b37071b0b3a032a0a370)) = box30328_22_gram251_run0 := by decide +kernel

private theorem box30328_22_gram251_run : box30328_22_gram250_left.bind (run row30328Orientation.signs 6 0x53b7b37071b0b3a032a0a370) = box30328_22_gram251_run0 :=
  box30328_22_gram251_run0_eq

private def box30328_22_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram251_run0 0 0 5 7 (-176700886271219) false).map Grid.toRows)
private def box30328_22_gram251_left : Option (Grid 12) := box30328_22_gram251_leftRows.map Grid.ofRows
private theorem box30328_22_gram251_left_eq : splitChild? row30328Orientation.signs box30328_22_gram251_run0 0 0 5 7 (-176700886271219) false = box30328_22_gram251_left := by decide +kernel

private def box30328_22_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram251_run0 0 0 5 7 (-176700886271219) true).map Grid.toRows)
private def box30328_22_gram251_right : Option (Grid 12) := box30328_22_gram251_rightRows.map Grid.ofRows
private theorem box30328_22_gram251_right_eq : splitChild? row30328Orientation.signs box30328_22_gram251_run0 0 0 5 7 (-176700886271219) true = box30328_22_gram251_right := by decide +kernel

private def box30328_22_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram251_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram252_run0 : Option (Grid 12) := box30328_22_gram252_run0Rows.map Grid.ofRows
private theorem box30328_22_gram252_run0_eq : (box30328_22_gram251_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram252_run0 := by decide +kernel

private theorem box30328_22_gram252_run : box30328_22_gram251_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram252_run0 :=
  box30328_22_gram252_run0_eq

def box30328_22_gram252 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram252_checked : box30328_22_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram251_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram252_run (by decide +kernel)

private def box30328_22_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram251_right.bind (run row30328Orientation.signs 32 0x652060b8b0a5658380738762b0528052605272a08670637063b853b782b6a2b5b3a580738753825365a26052a051a6b0a1b086a065a0b2a0b370531053b7a2b5a0b5b1a5b0a5a853a672657263726072b052a051a1b0b2a072a032a0b37031708230a8b7a3b731b7a2b572b5a0b571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_22_gram253_run0 : Option (Grid 12) := box30328_22_gram253_run0Rows.map Grid.ofRows
private theorem box30328_22_gram253_run0_eq : (box30328_22_gram251_right.bind (run row30328Orientation.signs 32 0x652060b8b0a5658380738762b0528052605272a08670637063b853b782b6a2b5b3a580738753825365a26052a051a6b0a1b086a065a0b2a0b370531053b7a2b5a0b5b1a5b0a5a853a672657263726072b052a051a1b0b2a072a032a0b37031708230a8b7a3b731b7a2b572b5a0b571a5b0a5ba75807387535370)) = box30328_22_gram253_run0 := by decide +kernel

private def box30328_22_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram253_run0.bind (run row30328Orientation.signs 29 0x652060b8b0a5658380738762b0528052605272a08670637063b853b782b6a2b5b3a580738753825365a26052a051a6b0a1b086a065a0b2a0b370))).map Grid.toRows)
private def box30328_22_gram253_run32 : Option (Grid 12) := box30328_22_gram253_run32Rows.map Grid.ofRows
private theorem box30328_22_gram253_run32_eq : (box30328_22_gram253_run0.bind (run row30328Orientation.signs 29 0x652060b8b0a5658380738762b0528052605272a08670637063b853b782b6a2b5b3a580738753825365a26052a051a6b0a1b086a065a0b2a0b370)) = box30328_22_gram253_run32 := by decide +kernel

private theorem box30328_22_gram253_run : box30328_22_gram251_right.bind (run row30328Orientation.signs 61 0x652060b8b0a5658380738762b0528052605272a08670637063b853b782b6a2b5b3a580738753825365a26052a051a6b0a1b086a065a0b2a0b370531053b7a2b5a0b5b1a5b0a5a853a672657263726072b052a051a1b0b2a072a032a0b37031708230a8b7a3b731b7a2b572b5a0b571a5b0a5ba75807387535370) = box30328_22_gram253_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x652060b8b0a5658380738762b0528052605272a08670637063b853b782b6a2b5b3a580738753825365a26052a051a6b0a1b086a065a0b2a0b370531053b7a2b5a0b5b1a5b0a5a853a672657263726072b052a051a1b0b2a072a032a0b37031708230a8b7a3b731b7a2b572b5a0b571a5b0a5ba75807387535370 box30328_22_gram253_run0_eq (box30328_22_gram253_run32_eq)

def box30328_22_gram253 : Tree 12 := .close 61 0x652060b8b0a5658380738762b0528052605272a08670637063b853b782b6a2b5b3a580738753825365a26052a051a6b0a1b086a065a0b2a0b370531053b7a2b5a0b5b1a5b0a5a853a672657263726072b052a051a1b0b2a072a032a0b37031708230a8b7a3b731b7a2b572b5a0b571a5b0a5ba75807387535370
private theorem box30328_22_gram253_checked : box30328_22_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram251_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram253_run (by decide +kernel)

def box30328_22_gram251 : Tree 12 := .split 6 0x53b7b37071b0b3a032a0a370 5 7 (-176700886271219) box30328_22_gram252 box30328_22_gram253
private theorem box30328_22_gram251_checked : box30328_22_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram250_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram251_run box30328_22_gram251_left_eq box30328_22_gram251_right_eq box30328_22_gram252_checked box30328_22_gram253_checked

private def box30328_22_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram250_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram254_run0 : Option (Grid 12) := box30328_22_gram254_run0Rows.map Grid.ofRows
private theorem box30328_22_gram254_run0_eq : (box30328_22_gram250_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram254_run0 := by decide +kernel

private theorem box30328_22_gram254_run : box30328_22_gram250_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram254_run0 :=
  box30328_22_gram254_run0_eq

def box30328_22_gram254 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram254_checked : box30328_22_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram250_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram254_run (by decide +kernel)

def box30328_22_gram250 : Tree 12 := .split 7 0xb052a051a1b0b2a0a0b5b0a5b052 0 7 (105357406632722) box30328_22_gram251 box30328_22_gram254
private theorem box30328_22_gram250_checked : box30328_22_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram244_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram250_run box30328_22_gram250_left_eq box30328_22_gram250_right_eq box30328_22_gram251_checked box30328_22_gram254_checked

def box30328_22_gram244 : Tree 12 := .split 27 0x72b571a5a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (150992513048507) box30328_22_gram245 box30328_22_gram250
private theorem box30328_22_gram244_checked : box30328_22_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram242_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram244_run box30328_22_gram244_left_eq box30328_22_gram244_right_eq box30328_22_gram245_checked box30328_22_gram250_checked

def box30328_22_gram242 : Tree 12 := .split 0 0x0 5 7 (-187146056203559) box30328_22_gram243 box30328_22_gram244
theorem box30328_22_gram242_checked : box30328_22_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram212_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram242_run box30328_22_gram242_left_eq box30328_22_gram242_right_eq box30328_22_gram243_checked box30328_22_gram244_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
