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
private def box30328_13_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram335_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_13_gram351_run0 : Option (Grid 12) := box30328_13_gram351_run0Rows.map Grid.ofRows
private theorem box30328_13_gram351_run0_eq : (box30328_13_gram335_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_13_gram351_run0 := by decide +kernel

private theorem box30328_13_gram351_run : box30328_13_gram335_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_13_gram351_run0 :=
  box30328_13_gram351_run0_eq

private def box30328_13_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram351_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram351_left : Option (Grid 12) := box30328_13_gram351_leftRows.map Grid.ofRows
private theorem box30328_13_gram351_left_eq : splitChild? row30328Orientation.signs box30328_13_gram351_run0 0 0 0 7 (136710626180799) false = box30328_13_gram351_left := by decide +kernel

private def box30328_13_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram351_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram351_right : Option (Grid 12) := box30328_13_gram351_rightRows.map Grid.ofRows
private theorem box30328_13_gram351_right_eq : splitChild? row30328Orientation.signs box30328_13_gram351_run0 0 0 0 7 (136710626180799) true = box30328_13_gram351_right := by decide +kernel

private def box30328_13_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram351_left.bind (run row30328Orientation.signs 4 0x637272a032707250))).map Grid.toRows)
private def box30328_13_gram352_run0 : Option (Grid 12) := box30328_13_gram352_run0Rows.map Grid.ofRows
private theorem box30328_13_gram352_run0_eq : (box30328_13_gram351_left.bind (run row30328Orientation.signs 4 0x637272a032707250)) = box30328_13_gram352_run0 := by decide +kernel

private theorem box30328_13_gram352_run : box30328_13_gram351_left.bind (run row30328Orientation.signs 4 0x637272a032707250) = box30328_13_gram352_run0 :=
  box30328_13_gram352_run0_eq

private def box30328_13_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram352_run0 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram352_left : Option (Grid 12) := box30328_13_gram352_leftRows.map Grid.ofRows
private theorem box30328_13_gram352_left_eq : splitChild? row30328Orientation.signs box30328_13_gram352_run0 0 0 5 7 (-140561289538332) false = box30328_13_gram352_left := by decide +kernel

private def box30328_13_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram352_run0 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram352_right : Option (Grid 12) := box30328_13_gram352_rightRows.map Grid.ofRows
private theorem box30328_13_gram352_right_eq : splitChild? row30328Orientation.signs box30328_13_gram352_run0 0 0 5 7 (-140561289538332) true = box30328_13_gram352_right := by decide +kernel

private def box30328_13_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram352_left.bind (run row30328Orientation.signs 22 0xa0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_13_gram353_run0 : Option (Grid 12) := box30328_13_gram353_run0Rows.map Grid.ofRows
private theorem box30328_13_gram353_run0_eq : (box30328_13_gram352_left.bind (run row30328Orientation.signs 22 0xa0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_13_gram353_run0 := by decide +kernel

private theorem box30328_13_gram353_run : box30328_13_gram352_left.bind (run row30328Orientation.signs 22 0xa0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_13_gram353_run0 :=
  box30328_13_gram353_run0_eq

private def box30328_13_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram353_run0 0 0 0 5 (148321177565173) false).map Grid.toRows)
private def box30328_13_gram353_left : Option (Grid 12) := box30328_13_gram353_leftRows.map Grid.ofRows
private theorem box30328_13_gram353_left_eq : splitChild? row30328Orientation.signs box30328_13_gram353_run0 0 0 0 5 (148321177565173) false = box30328_13_gram353_left := by decide +kernel

private def box30328_13_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram353_run0 0 0 0 5 (148321177565173) true).map Grid.toRows)
private def box30328_13_gram353_right : Option (Grid 12) := box30328_13_gram353_rightRows.map Grid.ofRows
private theorem box30328_13_gram353_right_eq : splitChild? row30328Orientation.signs box30328_13_gram353_run0 0 0 0 5 (148321177565173) true = box30328_13_gram353_right := by decide +kernel

private def box30328_13_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram353_left.bind (run row30328Orientation.signs 32 0x87628732763263b882b672638653653263b8637286a0a8538253a372823053103210a8b78073875331707130531053b731726072b3a072a032a0a0b571a5a672a372b052a051a1b0b2a072a032a07130a0b5b073a3723172b052a051a1b0b3a0b2a072a032a071303120a0b571a5a372b052a1b0b2a072a032a02150))).map Grid.toRows)
private def box30328_13_gram354_run0 : Option (Grid 12) := box30328_13_gram354_run0Rows.map Grid.ofRows
private theorem box30328_13_gram354_run0_eq : (box30328_13_gram353_left.bind (run row30328Orientation.signs 32 0x87628732763263b882b672638653653263b8637286a0a8538253a372823053103210a8b78073875331707130531053b731726072b3a072a032a0a0b571a5a672a372b052a051a1b0b2a072a032a07130a0b5b073a3723172b052a051a1b0b3a0b2a072a032a071303120a0b571a5a372b052a1b0b2a072a032a02150)) = box30328_13_gram354_run0 := by decide +kernel

private def box30328_13_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram354_run0.bind (run row30328Orientation.signs 30 0x87628732763263b882b672638653653263b8637286a0a8538253a372823053103210a8b78073875331707130531053b731726072b3a072a032a0a0b5))).map Grid.toRows)
private def box30328_13_gram354_run32 : Option (Grid 12) := box30328_13_gram354_run32Rows.map Grid.ofRows
private theorem box30328_13_gram354_run32_eq : (box30328_13_gram354_run0.bind (run row30328Orientation.signs 30 0x87628732763263b882b672638653653263b8637286a0a8538253a372823053103210a8b78073875331707130531053b731726072b3a072a032a0a0b5)) = box30328_13_gram354_run32 := by decide +kernel

private theorem box30328_13_gram354_run : box30328_13_gram353_left.bind (run row30328Orientation.signs 62 0x87628732763263b882b672638653653263b8637286a0a8538253a372823053103210a8b78073875331707130531053b731726072b3a072a032a0a0b571a5a672a372b052a051a1b0b2a072a032a07130a0b5b073a3723172b052a051a1b0b3a0b2a072a032a071303120a0b571a5a372b052a1b0b2a072a032a02150) = box30328_13_gram354_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x87628732763263b882b672638653653263b8637286a0a8538253a372823053103210a8b78073875331707130531053b731726072b3a072a032a0a0b571a5a672a372b052a051a1b0b2a072a032a07130a0b5b073a3723172b052a051a1b0b3a0b2a072a032a071303120a0b571a5a372b052a1b0b2a072a032a02150 box30328_13_gram354_run0_eq (box30328_13_gram354_run32_eq)

def box30328_13_gram354 : Tree 12 := .close 62 0x87628732763263b882b672638653653263b8637286a0a8538253a372823053103210a8b78073875331707130531053b731726072b3a072a032a0a0b571a5a672a372b052a051a1b0b2a072a032a07130a0b5b073a3723172b052a051a1b0b3a0b2a072a032a071303120a0b571a5a372b052a1b0b2a072a032a02150
private theorem box30328_13_gram354_checked : box30328_13_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram353_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram354_run (by decide +kernel)

private def box30328_13_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram353_right.bind (run row30328Orientation.signs 21 0xa8b780738753531053b73172b3a032a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a0a0b5b0a52150))).map Grid.toRows)
private def box30328_13_gram355_run0 : Option (Grid 12) := box30328_13_gram355_run0Rows.map Grid.ofRows
private theorem box30328_13_gram355_run0_eq : (box30328_13_gram353_right.bind (run row30328Orientation.signs 21 0xa8b780738753531053b73172b3a032a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a0a0b5b0a52150)) = box30328_13_gram355_run0 := by decide +kernel

private theorem box30328_13_gram355_run : box30328_13_gram353_right.bind (run row30328Orientation.signs 21 0xa8b780738753531053b73172b3a032a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a0a0b5b0a52150) = box30328_13_gram355_run0 :=
  box30328_13_gram355_run0_eq

private def box30328_13_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram355_run0 0 0 0 7 (125100074796425) false).map Grid.toRows)
private def box30328_13_gram355_left : Option (Grid 12) := box30328_13_gram355_leftRows.map Grid.ofRows
private theorem box30328_13_gram355_left_eq : splitChild? row30328Orientation.signs box30328_13_gram355_run0 0 0 0 7 (125100074796425) false = box30328_13_gram355_left := by decide +kernel

private def box30328_13_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram355_run0 0 0 0 7 (125100074796425) true).map Grid.toRows)
private def box30328_13_gram355_right : Option (Grid 12) := box30328_13_gram355_rightRows.map Grid.ofRows
private theorem box30328_13_gram355_right_eq : splitChild? row30328Orientation.signs box30328_13_gram355_run0 0 0 0 7 (125100074796425) true = box30328_13_gram355_right := by decide +kernel

private def box30328_13_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram355_left.bind (run row30328Orientation.signs 22 0x60b880b68073876286a082b68073a85387538253a37286a0823053103210b073a853a672607272a031707130))).map Grid.toRows)
private def box30328_13_gram356_run0 : Option (Grid 12) := box30328_13_gram356_run0Rows.map Grid.ofRows
private theorem box30328_13_gram356_run0_eq : (box30328_13_gram355_left.bind (run row30328Orientation.signs 22 0x60b880b68073876286a082b68073a85387538253a37286a0823053103210b073a853a672607272a031707130)) = box30328_13_gram356_run0 := by decide +kernel

private theorem box30328_13_gram356_run : box30328_13_gram355_left.bind (run row30328Orientation.signs 22 0x60b880b68073876286a082b68073a85387538253a37286a0823053103210b073a853a672607272a031707130) = box30328_13_gram356_run0 :=
  box30328_13_gram356_run0_eq

def box30328_13_gram356 : Tree 12 := .close 22 0x60b880b68073876286a082b68073a85387538253a37286a0823053103210b073a853a672607272a031707130
private theorem box30328_13_gram356_checked : box30328_13_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram355_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram356_run (by decide +kernel)

private def box30328_13_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram355_right.bind (run row30328Orientation.signs 30 0x876287b072a0876086508730652060b882b680b680738253605287b086a065a053103210b0a5a0738073a853a6726572607231707250823072307130))).map Grid.toRows)
private def box30328_13_gram357_run0 : Option (Grid 12) := box30328_13_gram357_run0Rows.map Grid.ofRows
private theorem box30328_13_gram357_run0_eq : (box30328_13_gram355_right.bind (run row30328Orientation.signs 30 0x876287b072a0876086508730652060b882b680b680738253605287b086a065a053103210b0a5a0738073a853a6726572607231707250823072307130)) = box30328_13_gram357_run0 := by decide +kernel

private theorem box30328_13_gram357_run : box30328_13_gram355_right.bind (run row30328Orientation.signs 30 0x876287b072a0876086508730652060b882b680b680738253605287b086a065a053103210b0a5a0738073a853a6726572607231707250823072307130) = box30328_13_gram357_run0 :=
  box30328_13_gram357_run0_eq

def box30328_13_gram357 : Tree 12 := .close 30 0x876287b072a0876086508730652060b882b680b680738253605287b086a065a053103210b0a5a0738073a853a6726572607231707250823072307130
private theorem box30328_13_gram357_checked : box30328_13_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram355_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram357_run (by decide +kernel)

def box30328_13_gram355 : Tree 12 := .split 21 0xa8b780738753531053b73172b3a032a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a0a0b5b0a52150 0 7 (125100074796425) box30328_13_gram356 box30328_13_gram357
private theorem box30328_13_gram355_checked : box30328_13_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram353_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram355_run box30328_13_gram355_left_eq box30328_13_gram355_right_eq box30328_13_gram356_checked box30328_13_gram357_checked

def box30328_13_gram353 : Tree 12 := .split 22 0xa0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (148321177565173) box30328_13_gram354 box30328_13_gram355
private theorem box30328_13_gram353_checked : box30328_13_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram352_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram353_run box30328_13_gram353_left_eq box30328_13_gram353_right_eq box30328_13_gram354_checked box30328_13_gram355_checked

private def box30328_13_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram352_right.bind (run row30328Orientation.signs 7 0x807365b765a7b3a7b0a787b5ba75))).map Grid.toRows)
private def box30328_13_gram358_run0 : Option (Grid 12) := box30328_13_gram358_run0Rows.map Grid.ofRows
private theorem box30328_13_gram358_run0_eq : (box30328_13_gram352_right.bind (run row30328Orientation.signs 7 0x807365b765a7b3a7b0a787b5ba75)) = box30328_13_gram358_run0 := by decide +kernel

private theorem box30328_13_gram358_run : box30328_13_gram352_right.bind (run row30328Orientation.signs 7 0x807365b765a7b3a7b0a787b5ba75) = box30328_13_gram358_run0 :=
  box30328_13_gram358_run0_eq

private def box30328_13_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram358_run0 0 0 0 5 (148321177565173) false).map Grid.toRows)
private def box30328_13_gram358_left : Option (Grid 12) := box30328_13_gram358_leftRows.map Grid.ofRows
private theorem box30328_13_gram358_left_eq : splitChild? row30328Orientation.signs box30328_13_gram358_run0 0 0 0 5 (148321177565173) false = box30328_13_gram358_left := by decide +kernel

private def box30328_13_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram358_run0 0 0 0 5 (148321177565173) true).map Grid.toRows)
private def box30328_13_gram358_right : Option (Grid 12) := box30328_13_gram358_rightRows.map Grid.ofRows
private theorem box30328_13_gram358_right_eq : splitChild? row30328Orientation.signs box30328_13_gram358_run0 0 0 0 5 (148321177565173) true = box30328_13_gram358_right := by decide +kernel

private def box30328_13_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram358_left.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150))).map Grid.toRows)
private def box30328_13_gram359_run0 : Option (Grid 12) := box30328_13_gram359_run0Rows.map Grid.ofRows
private theorem box30328_13_gram359_run0_eq : (box30328_13_gram358_left.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150)) = box30328_13_gram359_run0 := by decide +kernel

private theorem box30328_13_gram359_run : box30328_13_gram358_left.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150) = box30328_13_gram359_run0 :=
  box30328_13_gram359_run0_eq

private def box30328_13_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram359_run0 0 0 0 7 (125100074796425) false).map Grid.toRows)
private def box30328_13_gram359_left : Option (Grid 12) := box30328_13_gram359_leftRows.map Grid.ofRows
private theorem box30328_13_gram359_left_eq : splitChild? row30328Orientation.signs box30328_13_gram359_run0 0 0 0 7 (125100074796425) false = box30328_13_gram359_left := by decide +kernel

private def box30328_13_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram359_run0 0 0 0 7 (125100074796425) true).map Grid.toRows)
private def box30328_13_gram359_right : Option (Grid 12) := box30328_13_gram359_rightRows.map Grid.ofRows
private theorem box30328_13_gram359_right_eq : splitChild? row30328Orientation.signs box30328_13_gram359_run0 0 0 0 7 (125100074796425) true = box30328_13_gram359_right := by decide +kernel

private def box30328_13_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram359_left.bind (run row30328Orientation.signs 32 0x876565838763637253728732653272a032a082508230531063b853b7a0b782b6a2b572b58675b2756572a3723172b052b271a051b3a072a032a0a1b7a0b7b0a771a5a372a172b052b27172a032707120))).map Grid.toRows)
private def box30328_13_gram360_run0 : Option (Grid 12) := box30328_13_gram360_run0Rows.map Grid.ofRows
private theorem box30328_13_gram360_run0_eq : (box30328_13_gram359_left.bind (run row30328Orientation.signs 32 0x876565838763637253728732653272a032a082508230531063b853b7a0b782b6a2b572b58675b2756572a3723172b052b271a051b3a072a032a0a1b7a0b7b0a771a5a372a172b052b27172a032707120)) = box30328_13_gram360_run0 := by decide +kernel

private def box30328_13_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram360_run0.bind (run row30328Orientation.signs 8 0x876565838763637253728732653272a0))).map Grid.toRows)
private def box30328_13_gram360_run32 : Option (Grid 12) := box30328_13_gram360_run32Rows.map Grid.ofRows
private theorem box30328_13_gram360_run32_eq : (box30328_13_gram360_run0.bind (run row30328Orientation.signs 8 0x876565838763637253728732653272a0)) = box30328_13_gram360_run32 := by decide +kernel

private theorem box30328_13_gram360_run : box30328_13_gram359_left.bind (run row30328Orientation.signs 40 0x876565838763637253728732653272a032a082508230531063b853b7a0b782b6a2b572b58675b2756572a3723172b052b271a051b3a072a032a0a1b7a0b7b0a771a5a372a172b052b27172a032707120) = box30328_13_gram360_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x876565838763637253728732653272a032a082508230531063b853b7a0b782b6a2b572b58675b2756572a3723172b052b271a051b3a072a032a0a1b7a0b7b0a771a5a372a172b052b27172a032707120 box30328_13_gram360_run0_eq (box30328_13_gram360_run32_eq)

def box30328_13_gram360 : Tree 12 := .close 40 0x876565838763637253728732653272a032a082508230531063b853b7a0b782b6a2b572b58675b2756572a3723172b052b271a051b3a072a032a0a1b7a0b7b0a771a5a372a172b052b27172a032707120
private theorem box30328_13_gram360_checked : box30328_13_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram359_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram360_run (by decide +kernel)

private def box30328_13_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram359_right.bind (run row30328Orientation.signs 32 0x8076768586758765658380738763637260728732653272a032a0873063b853a782b680b6a2b5b3a58675b27587656572a372a0726072b05272a032a05320b210b0a7a073a372a07232707230))).map Grid.toRows)
private def box30328_13_gram361_run0 : Option (Grid 12) := box30328_13_gram361_run0Rows.map Grid.ofRows
private theorem box30328_13_gram361_run0_eq : (box30328_13_gram359_right.bind (run row30328Orientation.signs 32 0x8076768586758765658380738763637260728732653272a032a0873063b853a782b680b6a2b5b3a58675b27587656572a372a0726072b05272a032a05320b210b0a7a073a372a07232707230)) = box30328_13_gram361_run0 := by decide +kernel

private def box30328_13_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram361_run0.bind (run row30328Orientation.signs 6 0x807676858675876565838073))).map Grid.toRows)
private def box30328_13_gram361_run32 : Option (Grid 12) := box30328_13_gram361_run32Rows.map Grid.ofRows
private theorem box30328_13_gram361_run32_eq : (box30328_13_gram361_run0.bind (run row30328Orientation.signs 6 0x807676858675876565838073)) = box30328_13_gram361_run32 := by decide +kernel

private theorem box30328_13_gram361_run : box30328_13_gram359_right.bind (run row30328Orientation.signs 38 0x8076768586758765658380738763637260728732653272a032a0873063b853a782b680b6a2b5b3a58675b27587656572a372a0726072b05272a032a05320b210b0a7a073a372a07232707230) = box30328_13_gram361_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x8076768586758765658380738763637260728732653272a032a0873063b853a782b680b6a2b5b3a58675b27587656572a372a0726072b05272a032a05320b210b0a7a073a372a07232707230 box30328_13_gram361_run0_eq (box30328_13_gram361_run32_eq)

def box30328_13_gram361 : Tree 12 := .close 38 0x8076768586758765658380738763637260728732653272a032a0873063b853a782b680b6a2b5b3a58675b27587656572a372a0726072b05272a032a05320b210b0a7a073a372a07232707230
private theorem box30328_13_gram361_checked : box30328_13_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram359_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram361_run (by decide +kernel)

def box30328_13_gram359 : Tree 12 := .split 9 0x71a572a0a1b7a0b5b05271203120b2102150 0 7 (125100074796425) box30328_13_gram360 box30328_13_gram361
private theorem box30328_13_gram359_checked : box30328_13_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram358_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram359_run box30328_13_gram359_left_eq box30328_13_gram359_right_eq box30328_13_gram360_checked box30328_13_gram361_checked

private def box30328_13_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram358_right.bind (run row30328Orientation.signs 32 0xa3b753b7a0b5b0733172b052b3a0b2a072a0a0b571a5b073a172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a07130a0b5b0a5a3723172b052b2a072a032a071303120a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_13_gram362_run0 : Option (Grid 12) := box30328_13_gram362_run0Rows.map Grid.ofRows
private theorem box30328_13_gram362_run0_eq : (box30328_13_gram358_right.bind (run row30328Orientation.signs 32 0xa3b753b7a0b5b0733172b052b3a0b2a072a0a0b571a5b073a172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a07130a0b5b0a5a3723172b052b2a072a032a071303120a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b052b2512150)) = box30328_13_gram362_run0 := by decide +kernel

private def box30328_13_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram362_run0.bind (run row30328Orientation.signs 32 0xa3b753b7a0b5b0733172b052b3a0b2a072a0a0b571a5b073a172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a0))).map Grid.toRows)
private def box30328_13_gram362_run32 : Option (Grid 12) := box30328_13_gram362_run32Rows.map Grid.ofRows
private theorem box30328_13_gram362_run32_eq : (box30328_13_gram362_run0.bind (run row30328Orientation.signs 32 0xa3b753b7a0b5b0733172b052b3a0b2a072a0a0b571a5b073a172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a0)) = box30328_13_gram362_run32 := by decide +kernel

private def box30328_13_gram362_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram362_run32.bind (run row30328Orientation.signs 32 0xa3b753b7a0b5b0733172b052b3a0b2a072a0a0b571a5b073a172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a0))).map Grid.toRows)
private def box30328_13_gram362_run64 : Option (Grid 12) := box30328_13_gram362_run64Rows.map Grid.ofRows
private theorem box30328_13_gram362_run64_eq : (box30328_13_gram362_run32.bind (run row30328Orientation.signs 32 0xa3b753b7a0b5b0733172b052b3a0b2a072a0a0b571a5b073a172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a0)) = box30328_13_gram362_run64 := by decide +kernel

private def box30328_13_gram362_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram362_run64.bind (run row30328Orientation.signs 20 0xa3b753b7a0b5b0733172b052b3a0b2a072a0a0b571a5b073a172b052b3a0b2a072a032a07130a3b7))).map Grid.toRows)
private def box30328_13_gram362_run96 : Option (Grid 12) := box30328_13_gram362_run96Rows.map Grid.ofRows
private theorem box30328_13_gram362_run96_eq : (box30328_13_gram362_run64.bind (run row30328Orientation.signs 20 0xa3b753b7a0b5b0733172b052b3a0b2a072a0a0b571a5b073a172b052b3a0b2a072a032a07130a3b7)) = box30328_13_gram362_run96 := by decide +kernel

private theorem box30328_13_gram362_run : box30328_13_gram358_right.bind (run row30328Orientation.signs 116 0xa3b753b7a0b5b0733172b052b3a0b2a072a0a0b571a5b073a172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a07130a0b5b0a5a3723172b052b2a072a032a071303120a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b052b2512150) = box30328_13_gram362_run96 :=
  run_from_eq row30328Orientation.signs 32 84 0xa3b753b7a0b5b0733172b052b3a0b2a072a0a0b571a5b073a172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a07130a0b5b0a5a3723172b052b2a072a032a071303120a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b052b2512150 box30328_13_gram362_run0_eq (run_from_eq row30328Orientation.signs 32 52 0xa3b753b7a0b5b0733172b052b3a0b2a072a0a0b571a5b073a172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a0 box30328_13_gram362_run32_eq (run_from_eq row30328Orientation.signs 32 20 0xa3b753b7a0b5b0733172b052b3a0b2a072a0a0b571a5b073a172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a0 box30328_13_gram362_run64_eq (box30328_13_gram362_run96_eq)))

private def box30328_13_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram362_run96 0 0 0 7 (125100074796425) false).map Grid.toRows)
private def box30328_13_gram362_left : Option (Grid 12) := box30328_13_gram362_leftRows.map Grid.ofRows
private theorem box30328_13_gram362_left_eq : splitChild? row30328Orientation.signs box30328_13_gram362_run96 0 0 0 7 (125100074796425) false = box30328_13_gram362_left := by decide +kernel

private def box30328_13_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram362_run96 0 0 0 7 (125100074796425) true).map Grid.toRows)
private def box30328_13_gram362_right : Option (Grid 12) := box30328_13_gram362_rightRows.map Grid.ofRows
private theorem box30328_13_gram362_right_eq : splitChild? row30328Orientation.signs box30328_13_gram362_run96 0 0 0 7 (125100074796425) true = box30328_13_gram362_right := by decide +kernel

private def box30328_13_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram362_left.bind (run row30328Orientation.signs 32 0x852082b680b6b073807360738653825365726072b052b27182a072a032a0b370637082307130b310531063b8a8b7a0b753a7b0a7a2b572b5b3a5b1a571a58675b275a1758765a8536572a372a17231726072b052b27172a032a071305310))).map Grid.toRows)
private def box30328_13_gram363_run0 : Option (Grid 12) := box30328_13_gram363_run0Rows.map Grid.ofRows
private theorem box30328_13_gram363_run0_eq : (box30328_13_gram362_left.bind (run row30328Orientation.signs 32 0x852082b680b6b073807360738653825365726072b052b27182a072a032a0b370637082307130b310531063b8a8b7a0b753a7b0a7a2b572b5b3a5b1a571a58675b275a1758765a8536572a372a17231726072b052b27172a032a071305310)) = box30328_13_gram363_run0 := by decide +kernel

private def box30328_13_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram363_run0.bind (run row30328Orientation.signs 15 0x852082b680b6b073807360738653825365726072b052b27182a072a032a0))).map Grid.toRows)
private def box30328_13_gram363_run32 : Option (Grid 12) := box30328_13_gram363_run32Rows.map Grid.ofRows
private theorem box30328_13_gram363_run32_eq : (box30328_13_gram363_run0.bind (run row30328Orientation.signs 15 0x852082b680b6b073807360738653825365726072b052b27182a072a032a0)) = box30328_13_gram363_run32 := by decide +kernel

private theorem box30328_13_gram363_run : box30328_13_gram362_left.bind (run row30328Orientation.signs 47 0x852082b680b6b073807360738653825365726072b052b27182a072a032a0b370637082307130b310531063b8a8b7a0b753a7b0a7a2b572b5b3a5b1a571a58675b275a1758765a8536572a372a17231726072b052b27172a032a071305310) = box30328_13_gram363_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x852082b680b6b073807360738653825365726072b052b27182a072a032a0b370637082307130b310531063b8a8b7a0b753a7b0a7a2b572b5b3a5b1a571a58675b275a1758765a8536572a372a17231726072b052b27172a032a071305310 box30328_13_gram363_run0_eq (box30328_13_gram363_run32_eq)

def box30328_13_gram363 : Tree 12 := .close 47 0x852082b680b6b073807360738653825365726072b052b27182a072a032a0b370637082307130b310531063b8a8b7a0b753a7b0a7a2b572b5b3a5b1a571a58675b275a1758765a8536572a372a17231726072b052b27172a032a071305310
private theorem box30328_13_gram363_checked : box30328_13_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram362_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram363_run (by decide +kernel)

private def box30328_13_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram362_right.bind (run row30328Orientation.signs 25 0x65838563865363727632653272a032a063b853b7a2b5b3a58675b2756572a372a07272a032a05310a073a372317232707230))).map Grid.toRows)
private def box30328_13_gram364_run0 : Option (Grid 12) := box30328_13_gram364_run0Rows.map Grid.ofRows
private theorem box30328_13_gram364_run0_eq : (box30328_13_gram362_right.bind (run row30328Orientation.signs 25 0x65838563865363727632653272a032a063b853b7a2b5b3a58675b2756572a372a07272a032a05310a073a372317232707230)) = box30328_13_gram364_run0 := by decide +kernel

private theorem box30328_13_gram364_run : box30328_13_gram362_right.bind (run row30328Orientation.signs 25 0x65838563865363727632653272a032a063b853b7a2b5b3a58675b2756572a372a07272a032a05310a073a372317232707230) = box30328_13_gram364_run0 :=
  box30328_13_gram364_run0_eq

def box30328_13_gram364 : Tree 12 := .close 25 0x65838563865363727632653272a032a063b853b7a2b5b3a58675b2756572a372a07272a032a05310a073a372317232707230
private theorem box30328_13_gram364_checked : box30328_13_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram362_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram364_run (by decide +kernel)

def box30328_13_gram362 : Tree 12 := .split 116 0xa3b753b7a0b5b0733172b052b3a0b2a072a0a0b571a5b073a172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a07130a0b5b0a5a3723172b052b2a072a032a071303120a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b052b2512150 0 7 (125100074796425) box30328_13_gram363 box30328_13_gram364
private theorem box30328_13_gram362_checked : box30328_13_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram358_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram362_run box30328_13_gram362_left_eq box30328_13_gram362_right_eq box30328_13_gram363_checked box30328_13_gram364_checked

def box30328_13_gram358 : Tree 12 := .split 7 0x807365b765a7b3a7b0a787b5ba75 0 5 (148321177565173) box30328_13_gram359 box30328_13_gram362
private theorem box30328_13_gram358_checked : box30328_13_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram352_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram358_run box30328_13_gram358_left_eq box30328_13_gram358_right_eq box30328_13_gram359_checked box30328_13_gram362_checked

def box30328_13_gram352 : Tree 12 := .split 4 0x637272a032707250 5 7 (-140561289538332) box30328_13_gram353 box30328_13_gram358
private theorem box30328_13_gram352_checked : box30328_13_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram351_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram352_run box30328_13_gram352_left_eq box30328_13_gram352_right_eq box30328_13_gram353_checked box30328_13_gram358_checked

private def box30328_13_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram351_right.bind (run row30328Orientation.signs 18 0xa07272a05320b076a072605272a032706572a07272a06372a07272a0a073807332707230))).map Grid.toRows)
private def box30328_13_gram365_run0 : Option (Grid 12) := box30328_13_gram365_run0Rows.map Grid.ofRows
private theorem box30328_13_gram365_run0_eq : (box30328_13_gram351_right.bind (run row30328Orientation.signs 18 0xa07272a05320b076a072605272a032706572a07272a06372a07272a0a073807332707230)) = box30328_13_gram365_run0 := by decide +kernel

private theorem box30328_13_gram365_run : box30328_13_gram351_right.bind (run row30328Orientation.signs 18 0xa07272a05320b076a072605272a032706572a07272a06372a07272a0a073807332707230) = box30328_13_gram365_run0 :=
  box30328_13_gram365_run0_eq

private def box30328_13_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram365_run0 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram365_left : Option (Grid 12) := box30328_13_gram365_leftRows.map Grid.ofRows
private theorem box30328_13_gram365_left_eq : splitChild? row30328Orientation.signs box30328_13_gram365_run0 0 0 5 7 (-140561289538332) false = box30328_13_gram365_left := by decide +kernel

private def box30328_13_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram365_run0 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram365_right : Option (Grid 12) := box30328_13_gram365_rightRows.map Grid.ofRows
private theorem box30328_13_gram365_right_eq : splitChild? row30328Orientation.signs box30328_13_gram365_run0 0 0 5 7 (-140561289538332) true = box30328_13_gram365_right := by decide +kernel

private def box30328_13_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram365_left.bind (run row30328Orientation.signs 21 0xb0868073b05287b086b086a0b2a0a0b58073a672b0526052a8b087b0b2a0a8b7b2a7b0a5ba75b0756572))).map Grid.toRows)
private def box30328_13_gram366_run0 : Option (Grid 12) := box30328_13_gram366_run0Rows.map Grid.ofRows
private theorem box30328_13_gram366_run0_eq : (box30328_13_gram365_left.bind (run row30328Orientation.signs 21 0xb0868073b05287b086b086a0b2a0a0b58073a672b0526052a8b087b0b2a0a8b7b2a7b0a5ba75b0756572)) = box30328_13_gram366_run0 := by decide +kernel

private theorem box30328_13_gram366_run : box30328_13_gram365_left.bind (run row30328Orientation.signs 21 0xb0868073b05287b086b086a0b2a0a0b58073a672b0526052a8b087b0b2a0a8b7b2a7b0a5ba75b0756572) = box30328_13_gram366_run0 :=
  box30328_13_gram366_run0_eq

def box30328_13_gram366 : Tree 12 := .close 21 0xb0868073b05287b086b086a0b2a0a0b58073a672b0526052a8b087b0b2a0a8b7b2a7b0a5ba75b0756572
private theorem box30328_13_gram366_checked : box30328_13_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram365_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram366_run (by decide +kernel)

private def box30328_13_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram365_right.bind (run row30328Orientation.signs 32 0x8653538285726372537253803270726087307630652063b853a782b66073805286a0b3a0b2a063b882b6a0b5b0526052a8b086a0b3a0b2a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a063703270))).map Grid.toRows)
private def box30328_13_gram367_run0 : Option (Grid 12) := box30328_13_gram367_run0Rows.map Grid.ofRows
private theorem box30328_13_gram367_run0_eq : (box30328_13_gram365_right.bind (run row30328Orientation.signs 32 0x8653538285726372537253803270726087307630652063b853a782b66073805286a0b3a0b2a063b882b6a0b5b0526052a8b086a0b3a0b2a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a063703270)) = box30328_13_gram367_run0 := by decide +kernel

private def box30328_13_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram367_run0.bind (run row30328Orientation.signs 22 0x8653538285726372537253803270726087307630652063b853a782b66073805286a0b3a0b2a063b882b6a0b5))).map Grid.toRows)
private def box30328_13_gram367_run32 : Option (Grid 12) := box30328_13_gram367_run32Rows.map Grid.ofRows
private theorem box30328_13_gram367_run32_eq : (box30328_13_gram367_run0.bind (run row30328Orientation.signs 22 0x8653538285726372537253803270726087307630652063b853a782b66073805286a0b3a0b2a063b882b6a0b5)) = box30328_13_gram367_run32 := by decide +kernel

private theorem box30328_13_gram367_run : box30328_13_gram365_right.bind (run row30328Orientation.signs 54 0x8653538285726372537253803270726087307630652063b853a782b66073805286a0b3a0b2a063b882b6a0b5b0526052a8b086a0b3a0b2a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a063703270) = box30328_13_gram367_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x8653538285726372537253803270726087307630652063b853a782b66073805286a0b3a0b2a063b882b6a0b5b0526052a8b086a0b3a0b2a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a063703270 box30328_13_gram367_run0_eq (box30328_13_gram367_run32_eq)

def box30328_13_gram367 : Tree 12 := .close 54 0x8653538285726372537253803270726087307630652063b853a782b66073805286a0b3a0b2a063b882b6a0b5b0526052a8b086a0b3a0b2a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a063703270
private theorem box30328_13_gram367_checked : box30328_13_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram365_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram367_run (by decide +kernel)

def box30328_13_gram365 : Tree 12 := .split 18 0xa07272a05320b076a072605272a032706572a07272a06372a07272a0a073807332707230 5 7 (-140561289538332) box30328_13_gram366 box30328_13_gram367
private theorem box30328_13_gram365_checked : box30328_13_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram351_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram365_run box30328_13_gram365_left_eq box30328_13_gram365_right_eq box30328_13_gram366_checked box30328_13_gram367_checked

def box30328_13_gram351 : Tree 12 := .split 1 0xa052 0 7 (136710626180799) box30328_13_gram352 box30328_13_gram365
theorem box30328_13_gram351_checked : box30328_13_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram335_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram351_run box30328_13_gram351_left_eq box30328_13_gram351_right_eq box30328_13_gram352_checked box30328_13_gram365_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
