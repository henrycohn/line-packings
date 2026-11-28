module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_21_gram224_run : box30328_21_gram198_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram198_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram198_right

private def box30328_21_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram198_right 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram224_left : Option (Grid 12) := box30328_21_gram224_leftRows.map Grid.ofRows
private theorem box30328_21_gram224_left_eq : splitChild? row30328Orientation.signs box30328_21_gram198_right 0 0 5 7 (-186837611313986) false = box30328_21_gram224_left := by decide +kernel

private def box30328_21_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram198_right 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram224_right : Option (Grid 12) := box30328_21_gram224_rightRows.map Grid.ofRows
private theorem box30328_21_gram224_right_eq : splitChild? row30328Orientation.signs box30328_21_gram198_right 0 0 5 7 (-186837611313986) true = box30328_21_gram224_right := by decide +kernel

private def box30328_21_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram224_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram225_run0 : Option (Grid 12) := box30328_21_gram225_run0Rows.map Grid.ofRows
private theorem box30328_21_gram225_run0_eq : (box30328_21_gram224_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram225_run0 := by decide +kernel

private theorem box30328_21_gram225_run : box30328_21_gram224_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram225_run0 :=
  box30328_21_gram225_run0_eq

def box30328_21_gram225 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram225_checked : box30328_21_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram224_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram225_run (by decide +kernel)

private def box30328_21_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram224_right.bind (run row30328Orientation.signs 25 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram226_run0 : Option (Grid 12) := box30328_21_gram226_run0Rows.map Grid.ofRows
private theorem box30328_21_gram226_run0_eq : (box30328_21_gram224_right.bind (run row30328Orientation.signs 25 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_21_gram226_run0 := by decide +kernel

private theorem box30328_21_gram226_run : box30328_21_gram224_right.bind (run row30328Orientation.signs 25 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_21_gram226_run0 :=
  box30328_21_gram226_run0_eq

private def box30328_21_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram226_run0 0 0 0 5 (150695091889019) false).map Grid.toRows)
private def box30328_21_gram226_left : Option (Grid 12) := box30328_21_gram226_leftRows.map Grid.ofRows
private theorem box30328_21_gram226_left_eq : splitChild? row30328Orientation.signs box30328_21_gram226_run0 0 0 0 5 (150695091889019) false = box30328_21_gram226_left := by decide +kernel

private def box30328_21_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram226_run0 0 0 0 5 (150695091889019) true).map Grid.toRows)
private def box30328_21_gram226_right : Option (Grid 12) := box30328_21_gram226_rightRows.map Grid.ofRows
private theorem box30328_21_gram226_right_eq : splitChild? row30328Orientation.signs box30328_21_gram226_run0 0 0 0 5 (150695091889019) true = box30328_21_gram226_right := by decide +kernel

private def box30328_21_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram226_left.bind (run row30328Orientation.signs 10 0xa1b0b3a072a0a3703120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_21_gram227_run0 : Option (Grid 12) := box30328_21_gram227_run0Rows.map Grid.ofRows
private theorem box30328_21_gram227_run0_eq : (box30328_21_gram226_left.bind (run row30328Orientation.signs 10 0xa1b0b3a072a0a3703120a0b5b0a5b052a0512150)) = box30328_21_gram227_run0 := by decide +kernel

private theorem box30328_21_gram227_run : box30328_21_gram226_left.bind (run row30328Orientation.signs 10 0xa1b0b3a072a0a3703120a0b5b0a5b052a0512150) = box30328_21_gram227_run0 :=
  box30328_21_gram227_run0_eq

private def box30328_21_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram227_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram227_left : Option (Grid 12) := box30328_21_gram227_leftRows.map Grid.ofRows
private theorem box30328_21_gram227_left_eq : splitChild? row30328Orientation.signs box30328_21_gram227_run0 0 0 0 7 (104969822908416) false = box30328_21_gram227_left := by decide +kernel

private def box30328_21_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram227_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram227_right : Option (Grid 12) := box30328_21_gram227_rightRows.map Grid.ofRows
private theorem box30328_21_gram227_right_eq : splitChild? row30328Orientation.signs box30328_21_gram227_run0 0 0 0 7 (104969822908416) true = box30328_21_gram227_right := by decide +kernel

private def box30328_21_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram227_left.bind (run row30328Orientation.signs 32 0x87627632825087308520728682766385658380737263865382535382876280528732653272a063b882b68653a253653265b063b886a065a0a8538253a672a3726372607272a08230a8b780738753a253a37253103210317053b731b771b072a0b370))).map Grid.toRows)
private def box30328_21_gram228_run0 : Option (Grid 12) := box30328_21_gram228_run0Rows.map Grid.ofRows
private theorem box30328_21_gram228_run0_eq : (box30328_21_gram227_left.bind (run row30328Orientation.signs 32 0x87627632825087308520728682766385658380737263865382535382876280528732653272a063b882b68653a253653265b063b886a065a0a8538253a672a3726372607272a08230a8b780738753a253a37253103210317053b731b771b072a0b370)) = box30328_21_gram228_run0 := by decide +kernel

private def box30328_21_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram228_run0.bind (run row30328Orientation.signs 17 0x87627632825087308520728682766385658380737263865382535382876280528732))).map Grid.toRows)
private def box30328_21_gram228_run32 : Option (Grid 12) := box30328_21_gram228_run32Rows.map Grid.ofRows
private theorem box30328_21_gram228_run32_eq : (box30328_21_gram228_run0.bind (run row30328Orientation.signs 17 0x87627632825087308520728682766385658380737263865382535382876280528732)) = box30328_21_gram228_run32 := by decide +kernel

private theorem box30328_21_gram228_run : box30328_21_gram227_left.bind (run row30328Orientation.signs 49 0x87627632825087308520728682766385658380737263865382535382876280528732653272a063b882b68653a253653265b063b886a065a0a8538253a672a3726372607272a08230a8b780738753a253a37253103210317053b731b771b072a0b370) = box30328_21_gram228_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x87627632825087308520728682766385658380737263865382535382876280528732653272a063b882b68653a253653265b063b886a065a0a8538253a672a3726372607272a08230a8b780738753a253a37253103210317053b731b771b072a0b370 box30328_21_gram228_run0_eq (box30328_21_gram228_run32_eq)

def box30328_21_gram228 : Tree 12 := .close 49 0x87627632825087308520728682766385658380737263865382535382876280528732653272a063b882b68653a253653265b063b886a065a0a8538253a672a3726372607272a08230a8b780738753a253a37253103210317053b731b771b072a0b370
private theorem box30328_21_gram228_checked : box30328_21_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram227_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram228_run (by decide +kernel)

private def box30328_21_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram227_right.bind (run row30328Orientation.signs 12 0x317232a0a37232a0a37232a0a37232a0a37232a0b3707230))).map Grid.toRows)
private def box30328_21_gram229_run0 : Option (Grid 12) := box30328_21_gram229_run0Rows.map Grid.ofRows
private theorem box30328_21_gram229_run0_eq : (box30328_21_gram227_right.bind (run row30328Orientation.signs 12 0x317232a0a37232a0a37232a0a37232a0a37232a0b3707230)) = box30328_21_gram229_run0 := by decide +kernel

private theorem box30328_21_gram229_run : box30328_21_gram227_right.bind (run row30328Orientation.signs 12 0x317232a0a37232a0a37232a0a37232a0a37232a0b3707230) = box30328_21_gram229_run0 :=
  box30328_21_gram229_run0_eq

private def box30328_21_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram229_run0 0 0 5 7 (-176330577913592) false).map Grid.toRows)
private def box30328_21_gram229_left : Option (Grid 12) := box30328_21_gram229_leftRows.map Grid.ofRows
private theorem box30328_21_gram229_left_eq : splitChild? row30328Orientation.signs box30328_21_gram229_run0 0 0 5 7 (-176330577913592) false = box30328_21_gram229_left := by decide +kernel

private def box30328_21_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram229_run0 0 0 5 7 (-176330577913592) true).map Grid.toRows)
private def box30328_21_gram229_right : Option (Grid 12) := box30328_21_gram229_rightRows.map Grid.ofRows
private theorem box30328_21_gram229_right_eq : splitChild? row30328Orientation.signs box30328_21_gram229_run0 0 0 5 7 (-176330577913592) true = box30328_21_gram229_right := by decide +kernel

private def box30328_21_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram229_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram230_run0 : Option (Grid 12) := box30328_21_gram230_run0Rows.map Grid.ofRows
private theorem box30328_21_gram230_run0_eq : (box30328_21_gram229_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram230_run0 := by decide +kernel

private theorem box30328_21_gram230_run : box30328_21_gram229_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram230_run0 :=
  box30328_21_gram230_run0_eq

def box30328_21_gram230 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram230_checked : box30328_21_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram229_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram230_run (by decide +kernel)

private def box30328_21_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram229_right.bind (run row30328Orientation.signs 31 0x652060b8658380735382867263728762805263b882b6825386a072a08230531032108073a8538753a6726052317053b7a8b572b5a0b571a5b0a5ba756572))).map Grid.toRows)
private def box30328_21_gram231_run0 : Option (Grid 12) := box30328_21_gram231_run0Rows.map Grid.ofRows
private theorem box30328_21_gram231_run0_eq : (box30328_21_gram229_right.bind (run row30328Orientation.signs 31 0x652060b8658380735382867263728762805263b882b6825386a072a08230531032108073a8538753a6726052317053b7a8b572b5a0b571a5b0a5ba756572)) = box30328_21_gram231_run0 := by decide +kernel

private theorem box30328_21_gram231_run : box30328_21_gram229_right.bind (run row30328Orientation.signs 31 0x652060b8658380735382867263728762805263b882b6825386a072a08230531032108073a8538753a6726052317053b7a8b572b5a0b571a5b0a5ba756572) = box30328_21_gram231_run0 :=
  box30328_21_gram231_run0_eq

def box30328_21_gram231 : Tree 12 := .close 31 0x652060b8658380735382867263728762805263b882b6825386a072a08230531032108073a8538753a6726052317053b7a8b572b5a0b571a5b0a5ba756572
private theorem box30328_21_gram231_checked : box30328_21_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram229_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram231_run (by decide +kernel)

def box30328_21_gram229 : Tree 12 := .split 12 0x317232a0a37232a0a37232a0a37232a0a37232a0b3707230 5 7 (-176330577913592) box30328_21_gram230 box30328_21_gram231
private theorem box30328_21_gram229_checked : box30328_21_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram227_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram229_run box30328_21_gram229_left_eq box30328_21_gram229_right_eq box30328_21_gram230_checked box30328_21_gram231_checked

def box30328_21_gram227 : Tree 12 := .split 10 0xa1b0b3a072a0a3703120a0b5b0a5b052a0512150 0 7 (104969822908416) box30328_21_gram228 box30328_21_gram229
private theorem box30328_21_gram227_checked : box30328_21_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram226_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram227_run box30328_21_gram227_left_eq box30328_21_gram227_right_eq box30328_21_gram228_checked box30328_21_gram229_checked

private def box30328_21_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram226_right.bind (run row30328Orientation.signs 20 0xb3a0a372b052a051a1b0b2a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_21_gram232_run0 : Option (Grid 12) := box30328_21_gram232_run0Rows.map Grid.ofRows
private theorem box30328_21_gram232_run0_eq : (box30328_21_gram226_right.bind (run row30328Orientation.signs 20 0xb3a0a372b052a051a1b0b2a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_21_gram232_run0 := by decide +kernel

private theorem box30328_21_gram232_run : box30328_21_gram226_right.bind (run row30328Orientation.signs 20 0xb3a0a372b052a051a1b0b2a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_21_gram232_run0 :=
  box30328_21_gram232_run0_eq

private def box30328_21_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram232_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram232_left : Option (Grid 12) := box30328_21_gram232_leftRows.map Grid.ofRows
private theorem box30328_21_gram232_left_eq : splitChild? row30328Orientation.signs box30328_21_gram232_run0 0 0 0 7 (104969822908416) false = box30328_21_gram232_left := by decide +kernel

private def box30328_21_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram232_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram232_right : Option (Grid 12) := box30328_21_gram232_rightRows.map Grid.ofRows
private theorem box30328_21_gram232_right_eq : splitChild? row30328Orientation.signs box30328_21_gram232_run0 0 0 0 7 (104969822908416) true = box30328_21_gram232_right := by decide +kernel

private def box30328_21_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram232_left.bind (run row30328Orientation.signs 2 0x71b0b370))).map Grid.toRows)
private def box30328_21_gram233_run0 : Option (Grid 12) := box30328_21_gram233_run0Rows.map Grid.ofRows
private theorem box30328_21_gram233_run0_eq : (box30328_21_gram232_left.bind (run row30328Orientation.signs 2 0x71b0b370)) = box30328_21_gram233_run0 := by decide +kernel

private theorem box30328_21_gram233_run : box30328_21_gram232_left.bind (run row30328Orientation.signs 2 0x71b0b370) = box30328_21_gram233_run0 :=
  box30328_21_gram233_run0_eq

private def box30328_21_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram233_run0 0 0 5 7 (-176330577913592) false).map Grid.toRows)
private def box30328_21_gram233_left : Option (Grid 12) := box30328_21_gram233_leftRows.map Grid.ofRows
private theorem box30328_21_gram233_left_eq : splitChild? row30328Orientation.signs box30328_21_gram233_run0 0 0 5 7 (-176330577913592) false = box30328_21_gram233_left := by decide +kernel

private def box30328_21_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram233_run0 0 0 5 7 (-176330577913592) true).map Grid.toRows)
private def box30328_21_gram233_right : Option (Grid 12) := box30328_21_gram233_rightRows.map Grid.ofRows
private theorem box30328_21_gram233_right_eq : splitChild? row30328Orientation.signs box30328_21_gram233_run0 0 0 5 7 (-176330577913592) true = box30328_21_gram233_right := by decide +kernel

private def box30328_21_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram233_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram234_run0 : Option (Grid 12) := box30328_21_gram234_run0Rows.map Grid.ofRows
private theorem box30328_21_gram234_run0_eq : (box30328_21_gram233_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram234_run0 := by decide +kernel

private theorem box30328_21_gram234_run : box30328_21_gram233_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram234_run0 :=
  box30328_21_gram234_run0_eq

def box30328_21_gram234 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram234_checked : box30328_21_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram233_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram234_run (by decide +kernel)

private def box30328_21_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram233_right.bind (run row30328Orientation.signs 32 0x80b6b0866085658380738762b0526052653286b0b2a072a032a08670637063b882b680b6a0b5b3a5b0a580738753a2538253a372b0526052a051a1b086a065a05310321053b7a2b58073a8538753a6726572a37263726072b2a082a072a032a0b37031708230a8b7a3b753b731b7a2b572b5a0b571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_21_gram235_run0 : Option (Grid 12) := box30328_21_gram235_run0Rows.map Grid.ofRows
private theorem box30328_21_gram235_run0_eq : (box30328_21_gram233_right.bind (run row30328Orientation.signs 32 0x80b6b0866085658380738762b0526052653286b0b2a072a032a08670637063b882b680b6a0b5b3a5b0a580738753a2538253a372b0526052a051a1b086a065a05310321053b7a2b58073a8538753a6726572a37263726072b2a082a072a032a0b37031708230a8b7a3b753b731b7a2b572b5a0b571a5b0a5ba758073a85387535370)) = box30328_21_gram235_run0 := by decide +kernel

private def box30328_21_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram235_run0.bind (run row30328Orientation.signs 32 0x80b6b0866085658380738762b0526052653286b0b2a072a032a08670637063b882b680b6a0b5b3a5b0a580738753a2538253a372b0526052a051a1b086a065a05310))).map Grid.toRows)
private def box30328_21_gram235_run32 : Option (Grid 12) := box30328_21_gram235_run32Rows.map Grid.ofRows
private theorem box30328_21_gram235_run32_eq : (box30328_21_gram235_run0.bind (run row30328Orientation.signs 32 0x80b6b0866085658380738762b0526052653286b0b2a072a032a08670637063b882b680b6a0b5b3a5b0a580738753a2538253a372b0526052a051a1b086a065a05310)) = box30328_21_gram235_run32 := by decide +kernel

private def box30328_21_gram235_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram235_run32.bind (run row30328Orientation.signs 1 0x80b6))).map Grid.toRows)
private def box30328_21_gram235_run64 : Option (Grid 12) := box30328_21_gram235_run64Rows.map Grid.ofRows
private theorem box30328_21_gram235_run64_eq : (box30328_21_gram235_run32.bind (run row30328Orientation.signs 1 0x80b6)) = box30328_21_gram235_run64 := by decide +kernel

private theorem box30328_21_gram235_run : box30328_21_gram233_right.bind (run row30328Orientation.signs 65 0x80b6b0866085658380738762b0526052653286b0b2a072a032a08670637063b882b680b6a0b5b3a5b0a580738753a2538253a372b0526052a051a1b086a065a05310321053b7a2b58073a8538753a6726572a37263726072b2a082a072a032a0b37031708230a8b7a3b753b731b7a2b572b5a0b571a5b0a5ba758073a85387535370) = box30328_21_gram235_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x80b6b0866085658380738762b0526052653286b0b2a072a032a08670637063b882b680b6a0b5b3a5b0a580738753a2538253a372b0526052a051a1b086a065a05310321053b7a2b58073a8538753a6726572a37263726072b2a082a072a032a0b37031708230a8b7a3b753b731b7a2b572b5a0b571a5b0a5ba758073a85387535370 box30328_21_gram235_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x80b6b0866085658380738762b0526052653286b0b2a072a032a08670637063b882b680b6a0b5b3a5b0a580738753a2538253a372b0526052a051a1b086a065a05310 box30328_21_gram235_run32_eq (box30328_21_gram235_run64_eq))

def box30328_21_gram235 : Tree 12 := .close 65 0x80b6b0866085658380738762b0526052653286b0b2a072a032a08670637063b882b680b6a0b5b3a5b0a580738753a2538253a372b0526052a051a1b086a065a05310321053b7a2b58073a8538753a6726572a37263726072b2a082a072a032a0b37031708230a8b7a3b753b731b7a2b572b5a0b571a5b0a5ba758073a85387535370
private theorem box30328_21_gram235_checked : box30328_21_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram233_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram235_run (by decide +kernel)

def box30328_21_gram233 : Tree 12 := .split 2 0x71b0b370 5 7 (-176330577913592) box30328_21_gram234 box30328_21_gram235
private theorem box30328_21_gram233_checked : box30328_21_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram232_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram233_run box30328_21_gram233_left_eq box30328_21_gram233_right_eq box30328_21_gram234_checked box30328_21_gram235_checked

private def box30328_21_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram232_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram236_run0 : Option (Grid 12) := box30328_21_gram236_run0Rows.map Grid.ofRows
private theorem box30328_21_gram236_run0_eq : (box30328_21_gram232_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram236_run0 := by decide +kernel

private theorem box30328_21_gram236_run : box30328_21_gram232_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram236_run0 :=
  box30328_21_gram236_run0_eq

def box30328_21_gram236 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram236_checked : box30328_21_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram232_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram236_run (by decide +kernel)

def box30328_21_gram232 : Tree 12 := .split 20 0xb3a0a372b052a051a1b0b2a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (104969822908416) box30328_21_gram233 box30328_21_gram236
private theorem box30328_21_gram232_checked : box30328_21_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram226_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram232_run box30328_21_gram232_left_eq box30328_21_gram232_right_eq box30328_21_gram233_checked box30328_21_gram236_checked

def box30328_21_gram226 : Tree 12 := .split 25 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (150695091889019) box30328_21_gram227 box30328_21_gram232
private theorem box30328_21_gram226_checked : box30328_21_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram224_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram226_run box30328_21_gram226_left_eq box30328_21_gram226_right_eq box30328_21_gram227_checked box30328_21_gram232_checked

def box30328_21_gram224 : Tree 12 := .split 0 0x0 5 7 (-186837611313986) box30328_21_gram225 box30328_21_gram226
theorem box30328_21_gram224_checked : box30328_21_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram198_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram224_run box30328_21_gram224_left_eq box30328_21_gram224_right_eq box30328_21_gram225_checked box30328_21_gram226_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
