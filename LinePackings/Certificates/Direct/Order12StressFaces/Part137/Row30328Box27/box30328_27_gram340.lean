module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram339_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_27_gram340_run0 : Option (Grid 12) := box30328_27_gram340_run0Rows.map Grid.ofRows
private theorem box30328_27_gram340_run0_eq : (box30328_27_gram339_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_27_gram340_run0 := by decide +kernel

private theorem box30328_27_gram340_run : box30328_27_gram339_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_27_gram340_run0 :=
  box30328_27_gram340_run0_eq

private def box30328_27_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram340_run0 0 0 0 7 (96003797649717) false).map Grid.toRows)
private def box30328_27_gram340_left : Option (Grid 12) := box30328_27_gram340_leftRows.map Grid.ofRows
private theorem box30328_27_gram340_left_eq : splitChild? row30328Orientation.signs box30328_27_gram340_run0 0 0 0 7 (96003797649717) false = box30328_27_gram340_left := by decide +kernel

private def box30328_27_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram340_run0 0 0 0 7 (96003797649717) true).map Grid.toRows)
private def box30328_27_gram340_right : Option (Grid 12) := box30328_27_gram340_rightRows.map Grid.ofRows
private theorem box30328_27_gram340_right_eq : splitChild? row30328Orientation.signs box30328_27_gram340_run0 0 0 0 7 (96003797649717) true = box30328_27_gram340_right := by decide +kernel

private theorem box30328_27_gram341_run : box30328_27_gram340_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram340_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram340_left

private def box30328_27_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram340_left 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram341_left : Option (Grid 12) := box30328_27_gram341_leftRows.map Grid.ofRows
private theorem box30328_27_gram341_left_eq : splitChild? row30328Orientation.signs box30328_27_gram340_left 0 0 5 7 (-148230337958779) false = box30328_27_gram341_left := by decide +kernel

private def box30328_27_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram340_left 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram341_right : Option (Grid 12) := box30328_27_gram341_rightRows.map Grid.ofRows
private theorem box30328_27_gram341_right_eq : splitChild? row30328Orientation.signs box30328_27_gram340_left 0 0 5 7 (-148230337958779) true = box30328_27_gram341_right := by decide +kernel

private def box30328_27_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram341_left.bind (run row30328Orientation.signs 32 0x60756583538285726372537260726052873275b065b0321082b672b582738653637253726072b071507165b071b075a053a072a032a0317053a7a2b5b1a58675b275a17587656572a3723172a0726072b0713270532071207210a2b572b5b1a571a5b275a175b052a051a1207120b2107210a0b7b0a772b571a5b052a0513270a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram342_run0 : Option (Grid 12) := box30328_27_gram342_run0Rows.map Grid.ofRows
private theorem box30328_27_gram342_run0_eq : (box30328_27_gram341_left.bind (run row30328Orientation.signs 32 0x60756583538285726372537260726052873275b065b0321082b672b582738653637253726072b071507165b071b075a053a072a032a0317053a7a2b5b1a58675b275a17587656572a3723172a0726072b0713270532071207210a2b572b5b1a571a5b275a175b052a051a1207120b2107210a0b7b0a772b571a5b052a0513270a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75)) = box30328_27_gram342_run0 := by decide +kernel

private def box30328_27_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram342_run0.bind (run row30328Orientation.signs 32 0x60756583538285726372537260726052873275b065b0321082b672b582738653637253726072b071507165b071b075a053a072a032a0317053a7a2b5b1a58675b275a17587656572a3723172a0726072b071327053207120))).map Grid.toRows)
private def box30328_27_gram342_run32 : Option (Grid 12) := box30328_27_gram342_run32Rows.map Grid.ofRows
private theorem box30328_27_gram342_run32_eq : (box30328_27_gram342_run0.bind (run row30328Orientation.signs 32 0x60756583538285726372537260726052873275b065b0321082b672b582738653637253726072b071507165b071b075a053a072a032a0317053a7a2b5b1a58675b275a17587656572a3723172a0726072b071327053207120)) = box30328_27_gram342_run32 := by decide +kernel

private def box30328_27_gram342_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram342_run32.bind (run row30328Orientation.signs 12 0x60756583538285726372537260726052873275b065b03210))).map Grid.toRows)
private def box30328_27_gram342_run64 : Option (Grid 12) := box30328_27_gram342_run64Rows.map Grid.ofRows
private theorem box30328_27_gram342_run64_eq : (box30328_27_gram342_run32.bind (run row30328Orientation.signs 12 0x60756583538285726372537260726052873275b065b03210)) = box30328_27_gram342_run64 := by decide +kernel

private theorem box30328_27_gram342_run : box30328_27_gram341_left.bind (run row30328Orientation.signs 76 0x60756583538285726372537260726052873275b065b0321082b672b582738653637253726072b071507165b071b075a053a072a032a0317053a7a2b5b1a58675b275a17587656572a3723172a0726072b0713270532071207210a2b572b5b1a571a5b275a175b052a051a1207120b2107210a0b7b0a772b571a5b052a0513270a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75) = box30328_27_gram342_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x60756583538285726372537260726052873275b065b0321082b672b582738653637253726072b071507165b071b075a053a072a032a0317053a7a2b5b1a58675b275a17587656572a3723172a0726072b0713270532071207210a2b572b5b1a571a5b275a175b052a051a1207120b2107210a0b7b0a772b571a5b052a0513270a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75 box30328_27_gram342_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x60756583538285726372537260726052873275b065b0321082b672b582738653637253726072b071507165b071b075a053a072a032a0317053a7a2b5b1a58675b275a17587656572a3723172a0726072b071327053207120 box30328_27_gram342_run32_eq (box30328_27_gram342_run64_eq))

def box30328_27_gram342 : Tree 12 := .close 76 0x60756583538285726372537260726052873275b065b0321082b672b582738653637253726072b071507165b071b075a053a072a032a0317053a7a2b5b1a58675b275a17587656572a3723172a0726072b0713270532071207210a2b572b5b1a571a5b275a175b052a051a1207120b2107210a0b7b0a772b571a5b052a0513270a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75
private theorem box30328_27_gram342_checked : box30328_27_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram341_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram342_run (by decide +kernel)

private def box30328_27_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram341_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75))).map Grid.toRows)
private def box30328_27_gram343_run0 : Option (Grid 12) := box30328_27_gram343_run0Rows.map Grid.ofRows
private theorem box30328_27_gram343_run0_eq : (box30328_27_gram341_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75)) = box30328_27_gram343_run0 := by decide +kernel

private theorem box30328_27_gram343_run : box30328_27_gram341_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75) = box30328_27_gram343_run0 :=
  box30328_27_gram343_run0_eq

def box30328_27_gram343 : Tree 12 := .close 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75
private theorem box30328_27_gram343_checked : box30328_27_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram341_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram343_run (by decide +kernel)

def box30328_27_gram341 : Tree 12 := .split 0 0x0 5 7 (-148230337958779) box30328_27_gram342 box30328_27_gram343
private theorem box30328_27_gram341_checked : box30328_27_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram340_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram341_run box30328_27_gram341_left_eq box30328_27_gram341_right_eq box30328_27_gram342_checked box30328_27_gram343_checked

private def box30328_27_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram340_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_27_gram344_run0 : Option (Grid 12) := box30328_27_gram344_run0Rows.map Grid.ofRows
private theorem box30328_27_gram344_run0_eq : (box30328_27_gram340_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_27_gram344_run0 := by decide +kernel

private theorem box30328_27_gram344_run : box30328_27_gram340_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_27_gram344_run0 :=
  box30328_27_gram344_run0_eq

private def box30328_27_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram344_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram344_left : Option (Grid 12) := box30328_27_gram344_leftRows.map Grid.ofRows
private theorem box30328_27_gram344_left_eq : splitChild? row30328Orientation.signs box30328_27_gram344_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram344_left := by decide +kernel

private def box30328_27_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram344_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram344_right : Option (Grid 12) := box30328_27_gram344_rightRows.map Grid.ofRows
private theorem box30328_27_gram344_right_eq : splitChild? row30328Orientation.signs box30328_27_gram344_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram344_right := by decide +kernel

private def box30328_27_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram344_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram345_run0 : Option (Grid 12) := box30328_27_gram345_run0Rows.map Grid.ofRows
private theorem box30328_27_gram345_run0_eq : (box30328_27_gram344_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_27_gram345_run0 := by decide +kernel

private theorem box30328_27_gram345_run : box30328_27_gram344_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_27_gram345_run0 :=
  box30328_27_gram345_run0_eq

private def box30328_27_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram345_run0 0 0 0 5 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram345_left : Option (Grid 12) := box30328_27_gram345_leftRows.map Grid.ofRows
private theorem box30328_27_gram345_left_eq : splitChild? row30328Orientation.signs box30328_27_gram345_run0 0 0 0 5 (129890654105473) false = box30328_27_gram345_left := by decide +kernel

private def box30328_27_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram345_run0 0 0 0 5 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram345_right : Option (Grid 12) := box30328_27_gram345_rightRows.map Grid.ofRows
private theorem box30328_27_gram345_right_eq : splitChild? row30328Orientation.signs box30328_27_gram345_run0 0 0 0 5 (129890654105473) true = box30328_27_gram345_right := by decide +kernel

private def box30328_27_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram345_left.bind (run row30328Orientation.signs 3 0x72a0a0512150))).map Grid.toRows)
private def box30328_27_gram346_run0 : Option (Grid 12) := box30328_27_gram346_run0Rows.map Grid.ofRows
private theorem box30328_27_gram346_run0_eq : (box30328_27_gram345_left.bind (run row30328Orientation.signs 3 0x72a0a0512150)) = box30328_27_gram346_run0 := by decide +kernel

private theorem box30328_27_gram346_run : box30328_27_gram345_left.bind (run row30328Orientation.signs 3 0x72a0a0512150) = box30328_27_gram346_run0 :=
  box30328_27_gram346_run0_eq

private def box30328_27_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram346_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram346_left : Option (Grid 12) := box30328_27_gram346_leftRows.map Grid.ofRows
private theorem box30328_27_gram346_left_eq : splitChild? row30328Orientation.signs box30328_27_gram346_run0 0 0 0 7 (107299416468302) false = box30328_27_gram346_left := by decide +kernel

private def box30328_27_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram346_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram346_right : Option (Grid 12) := box30328_27_gram346_rightRows.map Grid.ofRows
private theorem box30328_27_gram346_right_eq : splitChild? row30328Orientation.signs box30328_27_gram346_run0 0 0 0 7 (107299416468302) true = box30328_27_gram346_right := by decide +kernel

private def box30328_27_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram346_left.bind (run row30328Orientation.signs 10 0x51707150712072b5b271721071a5a17271207210))).map Grid.toRows)
private def box30328_27_gram347_run0 : Option (Grid 12) := box30328_27_gram347_run0Rows.map Grid.ofRows
private theorem box30328_27_gram347_run0_eq : (box30328_27_gram346_left.bind (run row30328Orientation.signs 10 0x51707150712072b5b271721071a5a17271207210)) = box30328_27_gram347_run0 := by decide +kernel

private theorem box30328_27_gram347_run : box30328_27_gram346_left.bind (run row30328Orientation.signs 10 0x51707150712072b5b271721071a5a17271207210) = box30328_27_gram347_run0 :=
  box30328_27_gram347_run0_eq

def box30328_27_gram347 : Tree 12 := .close 10 0x51707150712072b5b271721071a5a17271207210
private theorem box30328_27_gram347_checked : box30328_27_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram346_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram347_run (by decide +kernel)

private def box30328_27_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram346_right.bind (run row30328Orientation.signs 32 0x652060b880b665838073876286a0a85382538053a672a3728052a8b753b7b07387538253637282305320b310321053b7b0738073b3a03170a3723172a0726072b052b271a0513270721071a5a172721071a5a17272a071203120a073a0727230))).map Grid.toRows)
private def box30328_27_gram348_run0 : Option (Grid 12) := box30328_27_gram348_run0Rows.map Grid.ofRows
private theorem box30328_27_gram348_run0_eq : (box30328_27_gram346_right.bind (run row30328Orientation.signs 32 0x652060b880b665838073876286a0a85382538053a672a3728052a8b753b7b07387538253637282305320b310321053b7b0738073b3a03170a3723172a0726072b052b271a0513270721071a5a172721071a5a17272a071203120a073a0727230)) = box30328_27_gram348_run0 := by decide +kernel

private def box30328_27_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram348_run0.bind (run row30328Orientation.signs 16 0x652060b880b665838073876286a0a85382538053a672a3728052a8b753b7b073))).map Grid.toRows)
private def box30328_27_gram348_run32 : Option (Grid 12) := box30328_27_gram348_run32Rows.map Grid.ofRows
private theorem box30328_27_gram348_run32_eq : (box30328_27_gram348_run0.bind (run row30328Orientation.signs 16 0x652060b880b665838073876286a0a85382538053a672a3728052a8b753b7b073)) = box30328_27_gram348_run32 := by decide +kernel

private theorem box30328_27_gram348_run : box30328_27_gram346_right.bind (run row30328Orientation.signs 48 0x652060b880b665838073876286a0a85382538053a672a3728052a8b753b7b07387538253637282305320b310321053b7b0738073b3a03170a3723172a0726072b052b271a0513270721071a5a172721071a5a17272a071203120a073a0727230) = box30328_27_gram348_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x652060b880b665838073876286a0a85382538053a672a3728052a8b753b7b07387538253637282305320b310321053b7b0738073b3a03170a3723172a0726072b052b271a0513270721071a5a172721071a5a17272a071203120a073a0727230 box30328_27_gram348_run0_eq (box30328_27_gram348_run32_eq)

def box30328_27_gram348 : Tree 12 := .close 48 0x652060b880b665838073876286a0a85382538053a672a3728052a8b753b7b07387538253637282305320b310321053b7b0738073b3a03170a3723172a0726072b052b271a0513270721071a5a172721071a5a17272a071203120a073a0727230
private theorem box30328_27_gram348_checked : box30328_27_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram346_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram348_run (by decide +kernel)

def box30328_27_gram346 : Tree 12 := .split 3 0x72a0a0512150 0 7 (107299416468302) box30328_27_gram347 box30328_27_gram348
private theorem box30328_27_gram346_checked : box30328_27_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram345_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram346_run box30328_27_gram346_left_eq box30328_27_gram346_right_eq box30328_27_gram347_checked box30328_27_gram348_checked

private def box30328_27_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram345_right.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150))).map Grid.toRows)
private def box30328_27_gram349_run0 : Option (Grid 12) := box30328_27_gram349_run0Rows.map Grid.ofRows
private theorem box30328_27_gram349_run0_eq : (box30328_27_gram345_right.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150)) = box30328_27_gram349_run0 := by decide +kernel

private theorem box30328_27_gram349_run : box30328_27_gram345_right.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150) = box30328_27_gram349_run0 :=
  box30328_27_gram349_run0_eq

private def box30328_27_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram349_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram349_left : Option (Grid 12) := box30328_27_gram349_leftRows.map Grid.ofRows
private theorem box30328_27_gram349_left_eq : splitChild? row30328Orientation.signs box30328_27_gram349_run0 0 0 0 7 (107299416468302) false = box30328_27_gram349_left := by decide +kernel

private def box30328_27_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram349_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram349_right : Option (Grid 12) := box30328_27_gram349_rightRows.map Grid.ofRows
private theorem box30328_27_gram349_right_eq : splitChild? row30328Orientation.signs box30328_27_gram349_run0 0 0 0 7 (107299416468302) true = box30328_27_gram349_right := by decide +kernel

private def box30328_27_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram349_left.bind (run row30328Orientation.signs 32 0x8065658380738563865353826372876260527632653263b882b66583865382536572637286a072a080a382738073a853a25363a2a672a37253103210a8b753b7a2b5b2758765657265b0b3a03170a3723172a0726072b071a0513270a12071207210a0b7b0a772b571a5a172b052b27171203120721072b571a5a172b271721071a5a17272a07120))).map Grid.toRows)
private def box30328_27_gram350_run0 : Option (Grid 12) := box30328_27_gram350_run0Rows.map Grid.ofRows
private theorem box30328_27_gram350_run0_eq : (box30328_27_gram349_left.bind (run row30328Orientation.signs 32 0x8065658380738563865353826372876260527632653263b882b66583865382536572637286a072a080a382738073a853a25363a2a672a37253103210a8b753b7a2b5b2758765657265b0b3a03170a3723172a0726072b071a0513270a12071207210a0b7b0a772b571a5a172b052b27171203120721072b571a5a172b271721071a5a17272a07120)) = box30328_27_gram350_run0 := by decide +kernel

private def box30328_27_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram350_run0.bind (run row30328Orientation.signs 32 0x8065658380738563865353826372876260527632653263b882b66583865382536572637286a072a080a382738073a853a25363a2a672a37253103210a8b753b7a2b5b27587656572))).map Grid.toRows)
private def box30328_27_gram350_run32 : Option (Grid 12) := box30328_27_gram350_run32Rows.map Grid.ofRows
private theorem box30328_27_gram350_run32_eq : (box30328_27_gram350_run0.bind (run row30328Orientation.signs 32 0x8065658380738563865353826372876260527632653263b882b66583865382536572637286a072a080a382738073a853a25363a2a672a37253103210a8b753b7a2b5b27587656572)) = box30328_27_gram350_run32 := by decide +kernel

private def box30328_27_gram350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram350_run32.bind (run row30328Orientation.signs 4 0x8065658380738563))).map Grid.toRows)
private def box30328_27_gram350_run64 : Option (Grid 12) := box30328_27_gram350_run64Rows.map Grid.ofRows
private theorem box30328_27_gram350_run64_eq : (box30328_27_gram350_run32.bind (run row30328Orientation.signs 4 0x8065658380738563)) = box30328_27_gram350_run64 := by decide +kernel

private theorem box30328_27_gram350_run : box30328_27_gram349_left.bind (run row30328Orientation.signs 68 0x8065658380738563865353826372876260527632653263b882b66583865382536572637286a072a080a382738073a853a25363a2a672a37253103210a8b753b7a2b5b2758765657265b0b3a03170a3723172a0726072b071a0513270a12071207210a0b7b0a772b571a5a172b052b27171203120721072b571a5a172b271721071a5a17272a07120) = box30328_27_gram350_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x8065658380738563865353826372876260527632653263b882b66583865382536572637286a072a080a382738073a853a25363a2a672a37253103210a8b753b7a2b5b2758765657265b0b3a03170a3723172a0726072b071a0513270a12071207210a0b7b0a772b571a5a172b052b27171203120721072b571a5a172b271721071a5a17272a07120 box30328_27_gram350_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x8065658380738563865353826372876260527632653263b882b66583865382536572637286a072a080a382738073a853a25363a2a672a37253103210a8b753b7a2b5b27587656572 box30328_27_gram350_run32_eq (box30328_27_gram350_run64_eq))

def box30328_27_gram350 : Tree 12 := .close 68 0x8065658380738563865353826372876260527632653263b882b66583865382536572637286a072a080a382738073a853a25363a2a672a37253103210a8b753b7a2b5b2758765657265b0b3a03170a3723172a0726072b071a0513270a12071207210a0b7b0a772b571a5a172b052b27171203120721072b571a5a172b271721071a5a17272a07120
private theorem box30328_27_gram350_checked : box30328_27_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram349_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram350_run (by decide +kernel)

private def box30328_27_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram349_right.bind (run row30328Orientation.signs 32 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a032a071a5a372a172a072a05172a032a071a5a372a172a072a05172a032a071a5a372a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a07272a071203120a0736372a07232707230))).map Grid.toRows)
private def box30328_27_gram351_run0 : Option (Grid 12) := box30328_27_gram351_run0Rows.map Grid.ofRows
private theorem box30328_27_gram351_run0_eq : (box30328_27_gram349_right.bind (run row30328Orientation.signs 32 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a032a071a5a372a172a072a05172a032a071a5a372a172a072a05172a032a071a5a372a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a07272a071203120a0736372a07232707230)) = box30328_27_gram351_run0 := by decide +kernel

private def box30328_27_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram351_run0.bind (run row30328Orientation.signs 32 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a032a071a5a372a172a072a05172a032a071a5a372))).map Grid.toRows)
private def box30328_27_gram351_run32 : Option (Grid 12) := box30328_27_gram351_run32Rows.map Grid.ofRows
private theorem box30328_27_gram351_run32_eq : (box30328_27_gram351_run0.bind (run row30328Orientation.signs 32 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a032a071a5a372a172a072a05172a032a071a5a372)) = box30328_27_gram351_run32 := by decide +kernel

private def box30328_27_gram351_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram351_run32.bind (run row30328Orientation.signs 6 0x71a5b073a372a172a072b052))).map Grid.toRows)
private def box30328_27_gram351_run64 : Option (Grid 12) := box30328_27_gram351_run64Rows.map Grid.ofRows
private theorem box30328_27_gram351_run64_eq : (box30328_27_gram351_run32.bind (run row30328Orientation.signs 6 0x71a5b073a372a172a072b052)) = box30328_27_gram351_run64 := by decide +kernel

private theorem box30328_27_gram351_run : box30328_27_gram349_right.bind (run row30328Orientation.signs 70 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a032a071a5a372a172a072a05172a032a071a5a372a172a072a05172a032a071a5a372a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a07272a071203120a0736372a07232707230) = box30328_27_gram351_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a032a071a5a372a172a072a05172a032a071a5a372a172a072a05172a032a071a5a372a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a07272a071203120a0736372a07232707230 box30328_27_gram351_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a032a071a5a372a172a072a05172a032a071a5a372 box30328_27_gram351_run32_eq (box30328_27_gram351_run64_eq))

private def box30328_27_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram351_run64 0 0 5 7 (-158351945938245) false).map Grid.toRows)
private def box30328_27_gram351_left : Option (Grid 12) := box30328_27_gram351_leftRows.map Grid.ofRows
private theorem box30328_27_gram351_left_eq : splitChild? row30328Orientation.signs box30328_27_gram351_run64 0 0 5 7 (-158351945938245) false = box30328_27_gram351_left := by decide +kernel

private def box30328_27_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram351_run64 0 0 5 7 (-158351945938245) true).map Grid.toRows)
private def box30328_27_gram351_right : Option (Grid 12) := box30328_27_gram351_rightRows.map Grid.ofRows
private theorem box30328_27_gram351_right_eq : splitChild? row30328Orientation.signs box30328_27_gram351_run64 0 0 5 7 (-158351945938245) true = box30328_27_gram351_right := by decide +kernel

private def box30328_27_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram351_left.bind (run row30328Orientation.signs 32 0x6073605263b865838653637265325310321063b853b786a0637031708073a8538753a6723172607271b0b3a072a032a05310a8b7a3b753b7a0b5b07387533172b052b3a0b2a072a032a0531053b7a0b571a5ba75b073a372a1723172b052b271a051b3a072a032a0))).map Grid.toRows)
private def box30328_27_gram352_run0 : Option (Grid 12) := box30328_27_gram352_run0Rows.map Grid.ofRows
private theorem box30328_27_gram352_run0_eq : (box30328_27_gram351_left.bind (run row30328Orientation.signs 32 0x6073605263b865838653637265325310321063b853b786a0637031708073a8538753a6723172607271b0b3a072a032a05310a8b7a3b753b7a0b5b07387533172b052b3a0b2a072a032a0531053b7a0b571a5ba75b073a372a1723172b052b271a051b3a072a032a0)) = box30328_27_gram352_run0 := by decide +kernel

private def box30328_27_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram352_run0.bind (run row30328Orientation.signs 20 0x6073605263b865838653637265325310321063b853b786a0637031708073a8538753a67231726072))).map Grid.toRows)
private def box30328_27_gram352_run32 : Option (Grid 12) := box30328_27_gram352_run32Rows.map Grid.ofRows
private theorem box30328_27_gram352_run32_eq : (box30328_27_gram352_run0.bind (run row30328Orientation.signs 20 0x6073605263b865838653637265325310321063b853b786a0637031708073a8538753a67231726072)) = box30328_27_gram352_run32 := by decide +kernel

private theorem box30328_27_gram352_run : box30328_27_gram351_left.bind (run row30328Orientation.signs 52 0x6073605263b865838653637265325310321063b853b786a0637031708073a8538753a6723172607271b0b3a072a032a05310a8b7a3b753b7a0b5b07387533172b052b3a0b2a072a032a0531053b7a0b571a5ba75b073a372a1723172b052b271a051b3a072a032a0) = box30328_27_gram352_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x6073605263b865838653637265325310321063b853b786a0637031708073a8538753a6723172607271b0b3a072a032a05310a8b7a3b753b7a0b5b07387533172b052b3a0b2a072a032a0531053b7a0b571a5ba75b073a372a1723172b052b271a051b3a072a032a0 box30328_27_gram352_run0_eq (box30328_27_gram352_run32_eq)

def box30328_27_gram352 : Tree 12 := .close 52 0x6073605263b865838653637265325310321063b853b786a0637031708073a8538753a6723172607271b0b3a072a032a05310a8b7a3b753b7a0b5b07387533172b052b3a0b2a072a032a0531053b7a0b571a5ba75b073a372a1723172b052b271a051b3a072a032a0
private theorem box30328_27_gram352_checked : box30328_27_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram351_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram352_run (by decide +kernel)

private def box30328_27_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram351_right.bind (run row30328Orientation.signs 32 0x653263b8b3a565838653a372637286505310321063b853b786738073875363a265726072b3a0637031705310721053b731b7a0b765a7b3a7b0a7a2b572b5b1a571a5ba75b275a1756072b3a0))).map Grid.toRows)
private def box30328_27_gram353_run0 : Option (Grid 12) := box30328_27_gram353_run0Rows.map Grid.ofRows
private theorem box30328_27_gram353_run0_eq : (box30328_27_gram351_right.bind (run row30328Orientation.signs 32 0x653263b8b3a565838653a372637286505310321063b853b786738073875363a265726072b3a0637031705310721053b731b7a0b765a7b3a7b0a7a2b572b5b1a571a5ba75b275a1756072b3a0)) = box30328_27_gram353_run0 := by decide +kernel

private def box30328_27_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram353_run0.bind (run row30328Orientation.signs 6 0x653263b8b3a565838653a372))).map Grid.toRows)
private def box30328_27_gram353_run32 : Option (Grid 12) := box30328_27_gram353_run32Rows.map Grid.ofRows
private theorem box30328_27_gram353_run32_eq : (box30328_27_gram353_run0.bind (run row30328Orientation.signs 6 0x653263b8b3a565838653a372)) = box30328_27_gram353_run32 := by decide +kernel

private theorem box30328_27_gram353_run : box30328_27_gram351_right.bind (run row30328Orientation.signs 38 0x653263b8b3a565838653a372637286505310321063b853b786738073875363a265726072b3a0637031705310721053b731b7a0b765a7b3a7b0a7a2b572b5b1a571a5ba75b275a1756072b3a0) = box30328_27_gram353_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x653263b8b3a565838653a372637286505310321063b853b786738073875363a265726072b3a0637031705310721053b731b7a0b765a7b3a7b0a7a2b572b5b1a571a5ba75b275a1756072b3a0 box30328_27_gram353_run0_eq (box30328_27_gram353_run32_eq)

def box30328_27_gram353 : Tree 12 := .close 38 0x653263b8b3a565838653a372637286505310321063b853b786738073875363a265726072b3a0637031705310721053b731b7a0b765a7b3a7b0a7a2b572b5b1a571a5ba75b275a1756072b3a0
private theorem box30328_27_gram353_checked : box30328_27_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram351_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram353_run (by decide +kernel)

def box30328_27_gram351 : Tree 12 := .split 70 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a032a071a5a372a172a072a05172a032a071a5a372a172a072a05172a032a071a5a372a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a07272a071203120a0736372a07232707230 5 7 (-158351945938245) box30328_27_gram352 box30328_27_gram353
private theorem box30328_27_gram351_checked : box30328_27_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram349_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram351_run box30328_27_gram351_left_eq box30328_27_gram351_right_eq box30328_27_gram352_checked box30328_27_gram353_checked

def box30328_27_gram349 : Tree 12 := .split 5 0x72a0a0b5b052a0512150 0 7 (107299416468302) box30328_27_gram350 box30328_27_gram351
private theorem box30328_27_gram349_checked : box30328_27_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram345_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram349_run box30328_27_gram349_left_eq box30328_27_gram349_right_eq box30328_27_gram350_checked box30328_27_gram351_checked

def box30328_27_gram345 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (129890654105473) box30328_27_gram346 box30328_27_gram349
private theorem box30328_27_gram345_checked : box30328_27_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram344_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram345_run box30328_27_gram345_left_eq box30328_27_gram345_right_eq box30328_27_gram346_checked box30328_27_gram349_checked

private def box30328_27_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram344_right.bind (run row30328Orientation.signs 32 0xa0b7b052b2a6a67272a072b5a051a120a0b7b2a6a672b05272a0b2a6a672a05172a0a120a0b772b5b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0b2a6a672a05172b5a0b5b05265a7a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram354_run0 : Option (Grid 12) := box30328_27_gram354_run0Rows.map Grid.ofRows
private theorem box30328_27_gram354_run0_eq : (box30328_27_gram344_right.bind (run row30328Orientation.signs 32 0xa0b7b052b2a6a67272a072b5a051a120a0b7b2a6a672b05272a0b2a6a672a05172a0a120a0b772b5b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0b2a6a672a05172b5a0b5b05265a7a1b5b2a5ba75)) = box30328_27_gram354_run0 := by decide +kernel

private def box30328_27_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram354_run0.bind (run row30328Orientation.signs 11 0xa0b7b052b2a6a67272a072b5a051a120a0b7b2a6a672))).map Grid.toRows)
private def box30328_27_gram354_run32 : Option (Grid 12) := box30328_27_gram354_run32Rows.map Grid.ofRows
private theorem box30328_27_gram354_run32_eq : (box30328_27_gram354_run0.bind (run row30328Orientation.signs 11 0xa0b7b052b2a6a67272a072b5a051a120a0b7b2a6a672)) = box30328_27_gram354_run32 := by decide +kernel

private theorem box30328_27_gram354_run : box30328_27_gram344_right.bind (run row30328Orientation.signs 43 0xa0b7b052b2a6a67272a072b5a051a120a0b7b2a6a672b05272a0b2a6a672a05172a0a120a0b772b5b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0b2a6a672a05172b5a0b5b05265a7a1b5b2a5ba75) = box30328_27_gram354_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0xa0b7b052b2a6a67272a072b5a051a120a0b7b2a6a672b05272a0b2a6a672a05172a0a120a0b772b5b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0b2a6a672a05172b5a0b5b05265a7a1b5b2a5ba75 box30328_27_gram354_run0_eq (box30328_27_gram354_run32_eq)

private def box30328_27_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram354_run32 0 0 0 5 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram354_left : Option (Grid 12) := box30328_27_gram354_leftRows.map Grid.ofRows
private theorem box30328_27_gram354_left_eq : splitChild? row30328Orientation.signs box30328_27_gram354_run32 0 0 0 5 (129890654105473) false = box30328_27_gram354_left := by decide +kernel

private def box30328_27_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram354_run32 0 0 0 5 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram354_right : Option (Grid 12) := box30328_27_gram354_rightRows.map Grid.ofRows
private theorem box30328_27_gram354_right_eq : splitChild? row30328Orientation.signs box30328_27_gram354_run32 0 0 0 5 (129890654105473) true = box30328_27_gram354_right := by decide +kernel

private def box30328_27_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram354_left.bind (run row30328Orientation.signs 12 0xb0a7b075b052a051a120b210a0b7b0a7b052a0512150a120))).map Grid.toRows)
private def box30328_27_gram355_run0 : Option (Grid 12) := box30328_27_gram355_run0Rows.map Grid.ofRows
private theorem box30328_27_gram355_run0_eq : (box30328_27_gram354_left.bind (run row30328Orientation.signs 12 0xb0a7b075b052a051a120b210a0b7b0a7b052a0512150a120)) = box30328_27_gram355_run0 := by decide +kernel

private theorem box30328_27_gram355_run : box30328_27_gram354_left.bind (run row30328Orientation.signs 12 0xb0a7b075b052a051a120b210a0b7b0a7b052a0512150a120) = box30328_27_gram355_run0 :=
  box30328_27_gram355_run0_eq

def box30328_27_gram355 : Tree 12 := .close 12 0xb0a7b075b052a051a120b210a0b7b0a7b052a0512150a120
private theorem box30328_27_gram355_checked : box30328_27_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram354_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram355_run (by decide +kernel)

private def box30328_27_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram354_right.bind (run row30328Orientation.signs 32 0x765353826532321063b882b68653825382a032a03170b310531053b731b7a2b5b1a58675b275a17582738073a8536572a372637271b0b3a072a032a0531063b8a8b753b731b7b0a7a2b5b1a571a58675b27587656572a372a051b3a072a032a0a370a1207120a0b7a2b572b5b052a051a120b210a0b7b3a7b0a7b052a051a1203120b210a0b7b0a7b052a0512150a120))).map Grid.toRows)
private def box30328_27_gram356_run0 : Option (Grid 12) := box30328_27_gram356_run0Rows.map Grid.ofRows
private theorem box30328_27_gram356_run0_eq : (box30328_27_gram354_right.bind (run row30328Orientation.signs 32 0x765353826532321063b882b68653825382a032a03170b310531053b731b7a2b5b1a58675b275a17582738073a8536572a372637271b0b3a072a032a0531063b8a8b753b731b7b0a7a2b5b1a571a58675b27587656572a372a051b3a072a032a0a370a1207120a0b7a2b572b5b052a051a120b210a0b7b3a7b0a7b052a051a1203120b210a0b7b0a7b052a0512150a120)) = box30328_27_gram356_run0 := by decide +kernel

private def box30328_27_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram356_run0.bind (run row30328Orientation.signs 32 0x765353826532321063b882b68653825382a032a03170b310531053b731b7a2b5b1a58675b275a17582738073a8536572a372637271b0b3a072a032a0531063b8a8b753b731b7b0a7a2b5b1a571a58675))).map Grid.toRows)
private def box30328_27_gram356_run32 : Option (Grid 12) := box30328_27_gram356_run32Rows.map Grid.ofRows
private theorem box30328_27_gram356_run32_eq : (box30328_27_gram356_run0.bind (run row30328Orientation.signs 32 0x765353826532321063b882b68653825382a032a03170b310531053b731b7a2b5b1a58675b275a17582738073a8536572a372637271b0b3a072a032a0531063b8a8b753b731b7b0a7a2b5b1a571a58675)) = box30328_27_gram356_run32 := by decide +kernel

private def box30328_27_gram356_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram356_run32.bind (run row30328Orientation.signs 8 0x765353826532321063b882b686538253))).map Grid.toRows)
private def box30328_27_gram356_run64 : Option (Grid 12) := box30328_27_gram356_run64Rows.map Grid.ofRows
private theorem box30328_27_gram356_run64_eq : (box30328_27_gram356_run32.bind (run row30328Orientation.signs 8 0x765353826532321063b882b686538253)) = box30328_27_gram356_run64 := by decide +kernel

private theorem box30328_27_gram356_run : box30328_27_gram354_right.bind (run row30328Orientation.signs 72 0x765353826532321063b882b68653825382a032a03170b310531053b731b7a2b5b1a58675b275a17582738073a8536572a372637271b0b3a072a032a0531063b8a8b753b731b7b0a7a2b5b1a571a58675b27587656572a372a051b3a072a032a0a370a1207120a0b7a2b572b5b052a051a120b210a0b7b3a7b0a7b052a051a1203120b210a0b7b0a7b052a0512150a120) = box30328_27_gram356_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x765353826532321063b882b68653825382a032a03170b310531053b731b7a2b5b1a58675b275a17582738073a8536572a372637271b0b3a072a032a0531063b8a8b753b731b7b0a7a2b5b1a571a58675b27587656572a372a051b3a072a032a0a370a1207120a0b7a2b572b5b052a051a120b210a0b7b3a7b0a7b052a051a1203120b210a0b7b0a7b052a0512150a120 box30328_27_gram356_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x765353826532321063b882b68653825382a032a03170b310531053b731b7a2b5b1a58675b275a17582738073a8536572a372637271b0b3a072a032a0531063b8a8b753b731b7b0a7a2b5b1a571a58675 box30328_27_gram356_run32_eq (box30328_27_gram356_run64_eq))

def box30328_27_gram356 : Tree 12 := .close 72 0x765353826532321063b882b68653825382a032a03170b310531053b731b7a2b5b1a58675b275a17582738073a8536572a372637271b0b3a072a032a0531063b8a8b753b731b7b0a7a2b5b1a571a58675b27587656572a372a051b3a072a032a0a370a1207120a0b7a2b572b5b052a051a120b210a0b7b3a7b0a7b052a051a1203120b210a0b7b0a7b052a0512150a120
private theorem box30328_27_gram356_checked : box30328_27_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram354_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram356_run (by decide +kernel)

def box30328_27_gram354 : Tree 12 := .split 43 0xa0b7b052b2a6a67272a072b5a051a120a0b7b2a6a672b05272a0b2a6a672a05172a0a120a0b772b5b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0b2a6a672a05172b5a0b5b05265a7a1b5b2a5ba75 0 5 (129890654105473) box30328_27_gram355 box30328_27_gram356
private theorem box30328_27_gram354_checked : box30328_27_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram344_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram354_run box30328_27_gram354_left_eq box30328_27_gram354_right_eq box30328_27_gram355_checked box30328_27_gram356_checked

def box30328_27_gram344 : Tree 12 := .split 1 0x7230 5 7 (-148230337958779) box30328_27_gram345 box30328_27_gram354
private theorem box30328_27_gram344_checked : box30328_27_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram340_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram344_run box30328_27_gram344_left_eq box30328_27_gram344_right_eq box30328_27_gram345_checked box30328_27_gram354_checked

def box30328_27_gram340 : Tree 12 := .split 1 0x2150 0 7 (96003797649717) box30328_27_gram341 box30328_27_gram344
theorem box30328_27_gram340_checked : box30328_27_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram339_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram340_run box30328_27_gram340_left_eq box30328_27_gram340_right_eq box30328_27_gram341_checked box30328_27_gram344_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
