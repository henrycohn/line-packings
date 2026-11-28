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
private def box30328_24_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram293_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_24_gram299_run0 : Option (Grid 12) := box30328_24_gram299_run0Rows.map Grid.ofRows
private theorem box30328_24_gram299_run0_eq : (box30328_24_gram293_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_24_gram299_run0 := by decide +kernel

private theorem box30328_24_gram299_run : box30328_24_gram293_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_24_gram299_run0 :=
  box30328_24_gram299_run0_eq

private def box30328_24_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram299_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram299_left : Option (Grid 12) := box30328_24_gram299_leftRows.map Grid.ofRows
private theorem box30328_24_gram299_left_eq : splitChild? row30328Orientation.signs box30328_24_gram299_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram299_left := by decide +kernel

private def box30328_24_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram299_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram299_right : Option (Grid 12) := box30328_24_gram299_rightRows.map Grid.ofRows
private theorem box30328_24_gram299_right_eq : splitChild? row30328Orientation.signs box30328_24_gram299_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram299_right := by decide +kernel

private def box30328_24_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram299_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram300_run0 : Option (Grid 12) := box30328_24_gram300_run0Rows.map Grid.ofRows
private theorem box30328_24_gram300_run0_eq : (box30328_24_gram299_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_24_gram300_run0 := by decide +kernel

private theorem box30328_24_gram300_run : box30328_24_gram299_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_24_gram300_run0 :=
  box30328_24_gram300_run0_eq

private def box30328_24_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram300_run0 0 0 0 5 (151587809946824) false).map Grid.toRows)
private def box30328_24_gram300_left : Option (Grid 12) := box30328_24_gram300_leftRows.map Grid.ofRows
private theorem box30328_24_gram300_left_eq : splitChild? row30328Orientation.signs box30328_24_gram300_run0 0 0 0 5 (151587809946824) false = box30328_24_gram300_left := by decide +kernel

private def box30328_24_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram300_run0 0 0 0 5 (151587809946824) true).map Grid.toRows)
private def box30328_24_gram300_right : Option (Grid 12) := box30328_24_gram300_rightRows.map Grid.ofRows
private theorem box30328_24_gram300_right_eq : splitChild? row30328Orientation.signs box30328_24_gram300_run0 0 0 0 5 (151587809946824) true = box30328_24_gram300_right := by decide +kernel

private def box30328_24_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram300_left.bind (run row30328Orientation.signs 32 0xa372317232a0a37272a032a0a05172b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a0712072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_24_gram301_run0 : Option (Grid 12) := box30328_24_gram301_run0Rows.map Grid.ofRows
private theorem box30328_24_gram301_run0_eq : (box30328_24_gram300_left.bind (run row30328Orientation.signs 32 0xa372317232a0a37272a032a0a05172b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a0712072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_24_gram301_run0 := by decide +kernel

private def box30328_24_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram301_run0.bind (run row30328Orientation.signs 32 0xa372317232a0a37272a032a0a05172b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a0712072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051))).map Grid.toRows)
private def box30328_24_gram301_run32 : Option (Grid 12) := box30328_24_gram301_run32Rows.map Grid.ofRows
private theorem box30328_24_gram301_run32_eq : (box30328_24_gram301_run0.bind (run row30328Orientation.signs 32 0xa372317232a0a37272a032a0a05172b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a0712072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051)) = box30328_24_gram301_run32 := by decide +kernel

private def box30328_24_gram301_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram301_run32.bind (run row30328Orientation.signs 5 0xa372317232a0a37272a0))).map Grid.toRows)
private def box30328_24_gram301_run64 : Option (Grid 12) := box30328_24_gram301_run64Rows.map Grid.ofRows
private theorem box30328_24_gram301_run64_eq : (box30328_24_gram301_run32.bind (run row30328Orientation.signs 5 0xa372317232a0a37272a0)) = box30328_24_gram301_run64 := by decide +kernel

private theorem box30328_24_gram301_run : box30328_24_gram300_left.bind (run row30328Orientation.signs 69 0xa372317232a0a37272a032a0a05172b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a0712072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_24_gram301_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0xa372317232a0a37272a032a0a05172b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a0712072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_24_gram301_run0_eq (run_from_eq row30328Orientation.signs 32 5 0xa372317232a0a37272a032a0a05172b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a0712072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051 box30328_24_gram301_run32_eq (box30328_24_gram301_run64_eq))

private def box30328_24_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram301_run64 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram301_left : Option (Grid 12) := box30328_24_gram301_leftRows.map Grid.ofRows
private theorem box30328_24_gram301_left_eq : splitChild? row30328Orientation.signs box30328_24_gram301_run64 0 0 0 7 (106133392324145) false = box30328_24_gram301_left := by decide +kernel

private def box30328_24_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram301_run64 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram301_right : Option (Grid 12) := box30328_24_gram301_rightRows.map Grid.ofRows
private theorem box30328_24_gram301_right_eq : splitChild? row30328Orientation.signs box30328_24_gram301_run64 0 0 0 7 (106133392324145) true = box30328_24_gram301_right := by decide +kernel

private def box30328_24_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram301_left.bind (run row30328Orientation.signs 25 0x852082b680b6867380736072876263b882b68673825363b8867382738753637272a0b370b31053103210a072b07171b03170))).map Grid.toRows)
private def box30328_24_gram302_run0 : Option (Grid 12) := box30328_24_gram302_run0Rows.map Grid.ofRows
private theorem box30328_24_gram302_run0_eq : (box30328_24_gram301_left.bind (run row30328Orientation.signs 25 0x852082b680b6867380736072876263b882b68673825363b8867382738753637272a0b370b31053103210a072b07171b03170)) = box30328_24_gram302_run0 := by decide +kernel

private theorem box30328_24_gram302_run : box30328_24_gram301_left.bind (run row30328Orientation.signs 25 0x852082b680b6867380736072876263b882b68673825363b8867382738753637272a0b370b31053103210a072b07171b03170) = box30328_24_gram302_run0 :=
  box30328_24_gram302_run0_eq

def box30328_24_gram302 : Tree 12 := .close 25 0x852082b680b6867380736072876263b882b68673825363b8867382738753637272a0b370b31053103210a072b07171b03170
private theorem box30328_24_gram302_checked : box30328_24_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram301_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram302_run (by decide +kernel)

private def box30328_24_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram301_right.bind (run row30328Orientation.signs 32 0x7320728632767685638572858675658372638253538287328532653263b882b6867287328730805272a082b686a0a853a2538253a672a3726372607272a08230a8b780738753a253a37253103210b3a031707230))).map Grid.toRows)
private def box30328_24_gram303_run0 : Option (Grid 12) := box30328_24_gram303_run0Rows.map Grid.ofRows
private theorem box30328_24_gram303_run0_eq : (box30328_24_gram301_right.bind (run row30328Orientation.signs 32 0x7320728632767685638572858675658372638253538287328532653263b882b6867287328730805272a082b686a0a853a2538253a672a3726372607272a08230a8b780738753a253a37253103210b3a031707230)) = box30328_24_gram303_run0 := by decide +kernel

private def box30328_24_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram303_run0.bind (run row30328Orientation.signs 10 0x7320728632767685638572858675658372638253))).map Grid.toRows)
private def box30328_24_gram303_run32 : Option (Grid 12) := box30328_24_gram303_run32Rows.map Grid.ofRows
private theorem box30328_24_gram303_run32_eq : (box30328_24_gram303_run0.bind (run row30328Orientation.signs 10 0x7320728632767685638572858675658372638253)) = box30328_24_gram303_run32 := by decide +kernel

private theorem box30328_24_gram303_run : box30328_24_gram301_right.bind (run row30328Orientation.signs 42 0x7320728632767685638572858675658372638253538287328532653263b882b6867287328730805272a082b686a0a853a2538253a672a3726372607272a08230a8b780738753a253a37253103210b3a031707230) = box30328_24_gram303_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x7320728632767685638572858675658372638253538287328532653263b882b6867287328730805272a082b686a0a853a2538253a672a3726372607272a08230a8b780738753a253a37253103210b3a031707230 box30328_24_gram303_run0_eq (box30328_24_gram303_run32_eq)

def box30328_24_gram303 : Tree 12 := .close 42 0x7320728632767685638572858675658372638253538287328532653263b882b6867287328730805272a082b686a0a853a2538253a672a3726372607272a08230a8b780738753a253a37253103210b3a031707230
private theorem box30328_24_gram303_checked : box30328_24_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram301_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram303_run (by decide +kernel)

def box30328_24_gram301 : Tree 12 := .split 69 0xa372317232a0a37272a032a0a05172b5a0b571a5b0a5a372a172b052b271a051a1b071b072a032a0712072b5a0b571a5a372b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (106133392324145) box30328_24_gram302 box30328_24_gram303
private theorem box30328_24_gram301_checked : box30328_24_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram300_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram301_run box30328_24_gram301_left_eq box30328_24_gram301_right_eq box30328_24_gram302_checked box30328_24_gram303_checked

private def box30328_24_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram300_right.bind (run row30328Orientation.signs 32 0xa372b052b2a072a032a0a051a1b0a37072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a072b5a0b5b052a051a1b0b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_24_gram304_run0 : Option (Grid 12) := box30328_24_gram304_run0Rows.map Grid.ofRows
private theorem box30328_24_gram304_run0_eq : (box30328_24_gram300_right.bind (run row30328Orientation.signs 32 0xa372b052b2a072a032a0a051a1b0a37072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a072b5a0b5b052a051a1b0b2a0a0b5b0a5b0522150)) = box30328_24_gram304_run0 := by decide +kernel

private def box30328_24_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram304_run0.bind (run row30328Orientation.signs 4 0xa372b052b2a072a0))).map Grid.toRows)
private def box30328_24_gram304_run32 : Option (Grid 12) := box30328_24_gram304_run32Rows.map Grid.ofRows
private theorem box30328_24_gram304_run32_eq : (box30328_24_gram304_run0.bind (run row30328Orientation.signs 4 0xa372b052b2a072a0)) = box30328_24_gram304_run32 := by decide +kernel

private theorem box30328_24_gram304_run : box30328_24_gram300_right.bind (run row30328Orientation.signs 36 0xa372b052b2a072a032a0a051a1b0a37072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a072b5a0b5b052a051a1b0b2a0a0b5b0a5b0522150) = box30328_24_gram304_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0xa372b052b2a072a032a0a051a1b0a37072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a072b5a0b5b052a051a1b0b2a0a0b5b0a5b0522150 box30328_24_gram304_run0_eq (box30328_24_gram304_run32_eq)

private def box30328_24_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram304_run32 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram304_left : Option (Grid 12) := box30328_24_gram304_leftRows.map Grid.ofRows
private theorem box30328_24_gram304_left_eq : splitChild? row30328Orientation.signs box30328_24_gram304_run32 0 0 0 7 (106133392324145) false = box30328_24_gram304_left := by decide +kernel

private def box30328_24_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram304_run32 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram304_right : Option (Grid 12) := box30328_24_gram304_rightRows.map Grid.ofRows
private theorem box30328_24_gram304_right_eq : splitChild? row30328Orientation.signs box30328_24_gram304_run32 0 0 0 7 (106133392324145) true = box30328_24_gram304_right := by decide +kernel

private def box30328_24_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram304_left.bind (run row30328Orientation.signs 32 0x7063605263b86587b3878765865353826532873063b882b6867380738762805263b882b68673825363b8867382738753b3a072a0637053103210a372327031703172a0726072b052b27171b072a032a0))).map Grid.toRows)
private def box30328_24_gram305_run0 : Option (Grid 12) := box30328_24_gram305_run0Rows.map Grid.ofRows
private theorem box30328_24_gram305_run0_eq : (box30328_24_gram304_left.bind (run row30328Orientation.signs 32 0x7063605263b86587b3878765865353826532873063b882b6867380738762805263b882b68673825363b8867382738753b3a072a0637053103210a372327031703172a0726072b052b27171b072a032a0)) = box30328_24_gram305_run0 := by decide +kernel

private def box30328_24_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram305_run0.bind (run row30328Orientation.signs 8 0x7063605263b86587b387876586535382))).map Grid.toRows)
private def box30328_24_gram305_run32 : Option (Grid 12) := box30328_24_gram305_run32Rows.map Grid.ofRows
private theorem box30328_24_gram305_run32_eq : (box30328_24_gram305_run0.bind (run row30328Orientation.signs 8 0x7063605263b86587b387876586535382)) = box30328_24_gram305_run32 := by decide +kernel

private theorem box30328_24_gram305_run : box30328_24_gram304_left.bind (run row30328Orientation.signs 40 0x7063605263b86587b3878765865353826532873063b882b6867380738762805263b882b68673825363b8867382738753b3a072a0637053103210a372327031703172a0726072b052b27171b072a032a0) = box30328_24_gram305_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x7063605263b86587b3878765865353826532873063b882b6867380738762805263b882b68673825363b8867382738753b3a072a0637053103210a372327031703172a0726072b052b27171b072a032a0 box30328_24_gram305_run0_eq (box30328_24_gram305_run32_eq)

def box30328_24_gram305 : Tree 12 := .close 40 0x7063605263b86587b3878765865353826532873063b882b6867380738762805263b882b68673825363b8867382738753b3a072a0637053103210a372327031703172a0726072b052b27171b072a032a0
private theorem box30328_24_gram305_checked : box30328_24_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram304_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram305_run (by decide +kernel)

private def box30328_24_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram304_right.bind (run row30328Orientation.signs 9 0xa37232a0a37232a0a37232a0a37232a07230))).map Grid.toRows)
private def box30328_24_gram306_run0 : Option (Grid 12) := box30328_24_gram306_run0Rows.map Grid.ofRows
private theorem box30328_24_gram306_run0_eq : (box30328_24_gram304_right.bind (run row30328Orientation.signs 9 0xa37232a0a37232a0a37232a0a37232a07230)) = box30328_24_gram306_run0 := by decide +kernel

private theorem box30328_24_gram306_run : box30328_24_gram304_right.bind (run row30328Orientation.signs 9 0xa37232a0a37232a0a37232a0a37232a07230) = box30328_24_gram306_run0 :=
  box30328_24_gram306_run0_eq

private def box30328_24_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram306_run0 0 0 5 7 (-156812767873248) false).map Grid.toRows)
private def box30328_24_gram306_left : Option (Grid 12) := box30328_24_gram306_leftRows.map Grid.ofRows
private theorem box30328_24_gram306_left_eq : splitChild? row30328Orientation.signs box30328_24_gram306_run0 0 0 5 7 (-156812767873248) false = box30328_24_gram306_left := by decide +kernel

private def box30328_24_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram306_run0 0 0 5 7 (-156812767873248) true).map Grid.toRows)
private def box30328_24_gram306_right : Option (Grid 12) := box30328_24_gram306_rightRows.map Grid.ofRows
private theorem box30328_24_gram306_right_eq : splitChild? row30328Orientation.signs box30328_24_gram306_run0 0 0 5 7 (-156812767873248) true = box30328_24_gram306_right := by decide +kernel

private def box30328_24_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram306_left.bind (run row30328Orientation.signs 32 0x7063605263b865878765865387326532637087305310321063b882b680b6605286a0b3703170a67265723172b0526052a051a8b0a1b0b3a0b2a0a8b572b5a0b571a5b0a5ba758073a85387536572a3725370327072507150))).map Grid.toRows)
private def box30328_24_gram307_run0 : Option (Grid 12) := box30328_24_gram307_run0Rows.map Grid.ofRows
private theorem box30328_24_gram307_run0_eq : (box30328_24_gram306_left.bind (run row30328Orientation.signs 32 0x7063605263b865878765865387326532637087305310321063b882b680b6605286a0b3703170a67265723172b0526052a051a8b0a1b0b3a0b2a0a8b572b5a0b571a5b0a5ba758073a85387536572a3725370327072507150)) = box30328_24_gram307_run0 := by decide +kernel

private def box30328_24_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram307_run0.bind (run row30328Orientation.signs 12 0x7063605263b8658787658653873265326370873053103210))).map Grid.toRows)
private def box30328_24_gram307_run32 : Option (Grid 12) := box30328_24_gram307_run32Rows.map Grid.ofRows
private theorem box30328_24_gram307_run32_eq : (box30328_24_gram307_run0.bind (run row30328Orientation.signs 12 0x7063605263b8658787658653873265326370873053103210)) = box30328_24_gram307_run32 := by decide +kernel

private theorem box30328_24_gram307_run : box30328_24_gram306_left.bind (run row30328Orientation.signs 44 0x7063605263b865878765865387326532637087305310321063b882b680b6605286a0b3703170a67265723172b0526052a051a8b0a1b0b3a0b2a0a8b572b5a0b571a5b0a5ba758073a85387536572a3725370327072507150) = box30328_24_gram307_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x7063605263b865878765865387326532637087305310321063b882b680b6605286a0b3703170a67265723172b0526052a051a8b0a1b0b3a0b2a0a8b572b5a0b571a5b0a5ba758073a85387536572a3725370327072507150 box30328_24_gram307_run0_eq (box30328_24_gram307_run32_eq)

def box30328_24_gram307 : Tree 12 := .close 44 0x7063605263b865878765865387326532637087305310321063b882b680b6605286a0b3703170a67265723172b0526052a051a8b0a1b0b3a0b2a0a8b572b5a0b571a5b0a5ba758073a85387536572a3725370327072507150
private theorem box30328_24_gram307_checked : box30328_24_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram306_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram307_run (by decide +kernel)

private def box30328_24_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram306_right.bind (run row30328Orientation.signs 32 0x768087608730763063b860b880738653876280526052653272a0867063b882b6a2b58673807387538253a051a1b082a0b370637082305310321063b8a8b7b0a586738073a853875363a26052b3a0b2a063703170531053b7a2b5a0b5b1a56572a37231726072b052a051a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b571a5b0a5ba75b3a0))).map Grid.toRows)
private def box30328_24_gram308_run0 : Option (Grid 12) := box30328_24_gram308_run0Rows.map Grid.ofRows
private theorem box30328_24_gram308_run0_eq : (box30328_24_gram306_right.bind (run row30328Orientation.signs 32 0x768087608730763063b860b880738653876280526052653272a0867063b882b6a2b58673807387538253a051a1b082a0b370637082305310321063b8a8b7b0a586738073a853875363a26052b3a0b2a063703170531053b7a2b5a0b5b1a56572a37231726072b052a051a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b571a5b0a5ba75b3a0)) = box30328_24_gram308_run0 := by decide +kernel

private def box30328_24_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram308_run0.bind (run row30328Orientation.signs 32 0x768087608730763063b860b880738653876280526052653272a0867063b882b6a2b58673807387538253a051a1b082a0b370637082305310321063b8a8b7b0a586738073a853875363a2))).map Grid.toRows)
private def box30328_24_gram308_run32 : Option (Grid 12) := box30328_24_gram308_run32Rows.map Grid.ofRows
private theorem box30328_24_gram308_run32_eq : (box30328_24_gram308_run0.bind (run row30328Orientation.signs 32 0x768087608730763063b860b880738653876280526052653272a0867063b882b6a2b58673807387538253a051a1b082a0b370637082305310321063b8a8b7b0a586738073a853875363a2)) = box30328_24_gram308_run32 := by decide +kernel

private def box30328_24_gram308_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram308_run32.bind (run row30328Orientation.signs 5 0x768087608730763063b8))).map Grid.toRows)
private def box30328_24_gram308_run64 : Option (Grid 12) := box30328_24_gram308_run64Rows.map Grid.ofRows
private theorem box30328_24_gram308_run64_eq : (box30328_24_gram308_run32.bind (run row30328Orientation.signs 5 0x768087608730763063b8)) = box30328_24_gram308_run64 := by decide +kernel

private theorem box30328_24_gram308_run : box30328_24_gram306_right.bind (run row30328Orientation.signs 69 0x768087608730763063b860b880738653876280526052653272a0867063b882b6a2b58673807387538253a051a1b082a0b370637082305310321063b8a8b7b0a586738073a853875363a26052b3a0b2a063703170531053b7a2b5a0b5b1a56572a37231726072b052a051a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b571a5b0a5ba75b3a0) = box30328_24_gram308_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x768087608730763063b860b880738653876280526052653272a0867063b882b6a2b58673807387538253a051a1b082a0b370637082305310321063b8a8b7b0a586738073a853875363a26052b3a0b2a063703170531053b7a2b5a0b5b1a56572a37231726072b052a051a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b571a5b0a5ba75b3a0 box30328_24_gram308_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x768087608730763063b860b880738653876280526052653272a0867063b882b6a2b58673807387538253a051a1b082a0b370637082305310321063b8a8b7b0a586738073a853875363a2 box30328_24_gram308_run32_eq (box30328_24_gram308_run64_eq))

def box30328_24_gram308 : Tree 12 := .close 69 0x768087608730763063b860b880738653876280526052653272a0867063b882b6a2b58673807387538253a051a1b082a0b370637082305310321063b8a8b7b0a586738073a853875363a26052b3a0b2a063703170531053b7a2b5a0b5b1a56572a37231726072b052a051a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b571a5b0a5ba75b3a0
private theorem box30328_24_gram308_checked : box30328_24_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram306_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram308_run (by decide +kernel)

def box30328_24_gram306 : Tree 12 := .split 9 0xa37232a0a37232a0a37232a0a37232a07230 5 7 (-156812767873248) box30328_24_gram307 box30328_24_gram308
private theorem box30328_24_gram306_checked : box30328_24_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram304_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram306_run box30328_24_gram306_left_eq box30328_24_gram306_right_eq box30328_24_gram307_checked box30328_24_gram308_checked

def box30328_24_gram304 : Tree 12 := .split 36 0xa372b052b2a072a032a0a051a1b0a37072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a072b5a0b5b052a051a1b0b2a0a0b5b0a5b0522150 0 7 (106133392324145) box30328_24_gram305 box30328_24_gram306
private theorem box30328_24_gram304_checked : box30328_24_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram300_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram304_run box30328_24_gram304_left_eq box30328_24_gram304_right_eq box30328_24_gram305_checked box30328_24_gram306_checked

def box30328_24_gram300 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (151587809946824) box30328_24_gram301 box30328_24_gram304
private theorem box30328_24_gram300_checked : box30328_24_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram299_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram300_run box30328_24_gram300_left_eq box30328_24_gram300_right_eq box30328_24_gram301_checked box30328_24_gram304_checked

private def box30328_24_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram299_right.bind (run row30328Orientation.signs 4 0x65a7b3a7b2a5ba75))).map Grid.toRows)
private def box30328_24_gram309_run0 : Option (Grid 12) := box30328_24_gram309_run0Rows.map Grid.ofRows
private theorem box30328_24_gram309_run0_eq : (box30328_24_gram299_right.bind (run row30328Orientation.signs 4 0x65a7b3a7b2a5ba75)) = box30328_24_gram309_run0 := by decide +kernel

private theorem box30328_24_gram309_run : box30328_24_gram299_right.bind (run row30328Orientation.signs 4 0x65a7b3a7b2a5ba75) = box30328_24_gram309_run0 :=
  box30328_24_gram309_run0_eq

private def box30328_24_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram309_run0 0 0 0 5 (151587809946824) false).map Grid.toRows)
private def box30328_24_gram309_left : Option (Grid 12) := box30328_24_gram309_leftRows.map Grid.ofRows
private theorem box30328_24_gram309_left_eq : splitChild? row30328Orientation.signs box30328_24_gram309_run0 0 0 0 5 (151587809946824) false = box30328_24_gram309_left := by decide +kernel

private def box30328_24_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram309_run0 0 0 0 5 (151587809946824) true).map Grid.toRows)
private def box30328_24_gram309_right : Option (Grid 12) := box30328_24_gram309_rightRows.map Grid.ofRows
private theorem box30328_24_gram309_right_eq : splitChild? row30328Orientation.signs box30328_24_gram309_run0 0 0 0 5 (151587809946824) true = box30328_24_gram309_right := by decide +kernel

private def box30328_24_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram309_left.bind (run row30328Orientation.signs 9 0xb2a6a67272b5b2a6a67272a072b5a0b52150))).map Grid.toRows)
private def box30328_24_gram310_run0 : Option (Grid 12) := box30328_24_gram310_run0Rows.map Grid.ofRows
private theorem box30328_24_gram310_run0_eq : (box30328_24_gram309_left.bind (run row30328Orientation.signs 9 0xb2a6a67272b5b2a6a67272a072b5a0b52150)) = box30328_24_gram310_run0 := by decide +kernel

private theorem box30328_24_gram310_run : box30328_24_gram309_left.bind (run row30328Orientation.signs 9 0xb2a6a67272b5b2a6a67272a072b5a0b52150) = box30328_24_gram310_run0 :=
  box30328_24_gram310_run0_eq

private def box30328_24_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram310_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram310_left : Option (Grid 12) := box30328_24_gram310_leftRows.map Grid.ofRows
private theorem box30328_24_gram310_left_eq : splitChild? row30328Orientation.signs box30328_24_gram310_run0 0 0 0 7 (106133392324145) false = box30328_24_gram310_left := by decide +kernel

private def box30328_24_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram310_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram310_right : Option (Grid 12) := box30328_24_gram310_rightRows.map Grid.ofRows
private theorem box30328_24_gram310_right_eq : splitChild? row30328Orientation.signs box30328_24_gram310_run0 0 0 0 7 (106133392324145) true = box30328_24_gram310_right := by decide +kernel

private def box30328_24_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram310_left.bind (run row30328Orientation.signs 14 0x7150712050b7b0a772b571a5a075b052a051a120b210a0b7b0a7b052))).map Grid.toRows)
private def box30328_24_gram311_run0 : Option (Grid 12) := box30328_24_gram311_run0Rows.map Grid.ofRows
private theorem box30328_24_gram311_run0_eq : (box30328_24_gram310_left.bind (run row30328Orientation.signs 14 0x7150712050b7b0a772b571a5a075b052a051a120b210a0b7b0a7b052)) = box30328_24_gram311_run0 := by decide +kernel

private theorem box30328_24_gram311_run : box30328_24_gram310_left.bind (run row30328Orientation.signs 14 0x7150712050b7b0a772b571a5a075b052a051a120b210a0b7b0a7b052) = box30328_24_gram311_run0 :=
  box30328_24_gram311_run0_eq

def box30328_24_gram311 : Tree 12 := .close 14 0x7150712050b7b0a772b571a5a075b052a051a120b210a0b7b0a7b052
private theorem box30328_24_gram311_checked : box30328_24_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram310_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram311_run (by decide +kernel)

private def box30328_24_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram310_right.bind (run row30328Orientation.signs 32 0x765353826532825082305310321063b882b6807386536572637272a032a0b3703170b310531063b853b7a0b7b0a7a2b572b5b1a571a5867587656572a3723172b052a051a1b071b0b3a072a032a0a370b210b0a7b1a571a5a051a120a0b7b05271203120b210b0a7a0737230))).map Grid.toRows)
private def box30328_24_gram312_run0 : Option (Grid 12) := box30328_24_gram312_run0Rows.map Grid.ofRows
private theorem box30328_24_gram312_run0_eq : (box30328_24_gram310_right.bind (run row30328Orientation.signs 32 0x765353826532825082305310321063b882b6807386536572637272a032a0b3703170b310531063b853b7a0b7b0a7a2b572b5b1a571a5867587656572a3723172b052a051a1b071b0b3a072a032a0a370b210b0a7b1a571a5a051a120a0b7b05271203120b210b0a7a0737230)) = box30328_24_gram312_run0 := by decide +kernel

private def box30328_24_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram312_run0.bind (run row30328Orientation.signs 22 0x765353826532825082305310321063b882b6807386536572637272a032a0b3703170b310531063b853b7a0b7))).map Grid.toRows)
private def box30328_24_gram312_run32 : Option (Grid 12) := box30328_24_gram312_run32Rows.map Grid.ofRows
private theorem box30328_24_gram312_run32_eq : (box30328_24_gram312_run0.bind (run row30328Orientation.signs 22 0x765353826532825082305310321063b882b6807386536572637272a032a0b3703170b310531063b853b7a0b7)) = box30328_24_gram312_run32 := by decide +kernel

private theorem box30328_24_gram312_run : box30328_24_gram310_right.bind (run row30328Orientation.signs 54 0x765353826532825082305310321063b882b6807386536572637272a032a0b3703170b310531063b853b7a0b7b0a7a2b572b5b1a571a5867587656572a3723172b052a051a1b071b0b3a072a032a0a370b210b0a7b1a571a5a051a120a0b7b05271203120b210b0a7a0737230) = box30328_24_gram312_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x765353826532825082305310321063b882b6807386536572637272a032a0b3703170b310531063b853b7a0b7b0a7a2b572b5b1a571a5867587656572a3723172b052a051a1b071b0b3a072a032a0a370b210b0a7b1a571a5a051a120a0b7b05271203120b210b0a7a0737230 box30328_24_gram312_run0_eq (box30328_24_gram312_run32_eq)

def box30328_24_gram312 : Tree 12 := .close 54 0x765353826532825082305310321063b882b6807386536572637272a032a0b3703170b310531063b853b7a0b7b0a7a2b572b5b1a571a5867587656572a3723172b052a051a1b071b0b3a072a032a0a370b210b0a7b1a571a5a051a120a0b7b05271203120b210b0a7a0737230
private theorem box30328_24_gram312_checked : box30328_24_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram310_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram312_run (by decide +kernel)

def box30328_24_gram310 : Tree 12 := .split 9 0xb2a6a67272b5b2a6a67272a072b5a0b52150 0 7 (106133392324145) box30328_24_gram311 box30328_24_gram312
private theorem box30328_24_gram310_checked : box30328_24_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram309_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram310_run box30328_24_gram310_left_eq box30328_24_gram310_right_eq box30328_24_gram311_checked box30328_24_gram312_checked

private def box30328_24_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram309_right.bind (run row30328Orientation.signs 3 0x72a0a0b52150))).map Grid.toRows)
private def box30328_24_gram313_run0 : Option (Grid 12) := box30328_24_gram313_run0Rows.map Grid.ofRows
private theorem box30328_24_gram313_run0_eq : (box30328_24_gram309_right.bind (run row30328Orientation.signs 3 0x72a0a0b52150)) = box30328_24_gram313_run0 := by decide +kernel

private theorem box30328_24_gram313_run : box30328_24_gram309_right.bind (run row30328Orientation.signs 3 0x72a0a0b52150) = box30328_24_gram313_run0 :=
  box30328_24_gram313_run0_eq

private def box30328_24_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram313_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram313_left : Option (Grid 12) := box30328_24_gram313_leftRows.map Grid.ofRows
private theorem box30328_24_gram313_left_eq : splitChild? row30328Orientation.signs box30328_24_gram313_run0 0 0 0 7 (106133392324145) false = box30328_24_gram313_left := by decide +kernel

private def box30328_24_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram313_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram313_right : Option (Grid 12) := box30328_24_gram313_rightRows.map Grid.ofRows
private theorem box30328_24_gram313_right_eq : splitChild? row30328Orientation.signs box30328_24_gram313_run0 0 0 0 7 (106133392324145) true = box30328_24_gram313_right := by decide +kernel

private def box30328_24_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram313_left.bind (run row30328Orientation.signs 16 0xb052b2a772a0a0b7b052b2a772a0a0b7b052b2a772a0a0b772b5b052b210b0a7))).map Grid.toRows)
private def box30328_24_gram314_run0 : Option (Grid 12) := box30328_24_gram314_run0Rows.map Grid.ofRows
private theorem box30328_24_gram314_run0_eq : (box30328_24_gram313_left.bind (run row30328Orientation.signs 16 0xb052b2a772a0a0b7b052b2a772a0a0b7b052b2a772a0a0b772b5b052b210b0a7)) = box30328_24_gram314_run0 := by decide +kernel

private theorem box30328_24_gram314_run : box30328_24_gram313_left.bind (run row30328Orientation.signs 16 0xb052b2a772a0a0b7b052b2a772a0a0b7b052b2a772a0a0b772b5b052b210b0a7) = box30328_24_gram314_run0 :=
  box30328_24_gram314_run0_eq

private def box30328_24_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram314_run0 0 0 5 7 (-136175542232478) false).map Grid.toRows)
private def box30328_24_gram314_left : Option (Grid 12) := box30328_24_gram314_leftRows.map Grid.ofRows
private theorem box30328_24_gram314_left_eq : splitChild? row30328Orientation.signs box30328_24_gram314_run0 0 0 5 7 (-136175542232478) false = box30328_24_gram314_left := by decide +kernel

private def box30328_24_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram314_run0 0 0 5 7 (-136175542232478) true).map Grid.toRows)
private def box30328_24_gram314_right : Option (Grid 12) := box30328_24_gram314_rightRows.map Grid.ofRows
private theorem box30328_24_gram314_right_eq : splitChild? row30328Orientation.signs box30328_24_gram314_run0 0 0 5 7 (-136175542232478) true = box30328_24_gram314_right := by decide +kernel

private def box30328_24_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram314_left.bind (run row30328Orientation.signs 32 0x765353826572763282a032a0536063b8a8b782b6a2b58073a85386536572a37263725372607272a032a0b370a370b3105310b21063b8a0b7b0a7a2b572b5b1a58675b275876565723172b052a051a1b0b3a0b2a0a370327071207210a0b772b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75))).map Grid.toRows)
private def box30328_24_gram315_run0 : Option (Grid 12) := box30328_24_gram315_run0Rows.map Grid.ofRows
private theorem box30328_24_gram315_run0_eq : (box30328_24_gram314_left.bind (run row30328Orientation.signs 32 0x765353826572763282a032a0536063b8a8b782b6a2b58073a85386536572a37263725372607272a032a0b370a370b3105310b21063b8a0b7b0a7a2b572b5b1a58675b275876565723172b052a051a1b0b3a0b2a0a370327071207210a0b772b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75)) = box30328_24_gram315_run0 := by decide +kernel

private def box30328_24_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram315_run0.bind (run row30328Orientation.signs 25 0x765353826572763282a032a0536063b8a8b782b6a2b58073a85386536572a37263725372607272a032a0b370a370b3105310))).map Grid.toRows)
private def box30328_24_gram315_run32 : Option (Grid 12) := box30328_24_gram315_run32Rows.map Grid.ofRows
private theorem box30328_24_gram315_run32_eq : (box30328_24_gram315_run0.bind (run row30328Orientation.signs 25 0x765353826572763282a032a0536063b8a8b782b6a2b58073a85386536572a37263725372607272a032a0b370a370b3105310)) = box30328_24_gram315_run32 := by decide +kernel

private theorem box30328_24_gram315_run : box30328_24_gram314_left.bind (run row30328Orientation.signs 57 0x765353826572763282a032a0536063b8a8b782b6a2b58073a85386536572a37263725372607272a032a0b370a370b3105310b21063b8a0b7b0a7a2b572b5b1a58675b275876565723172b052a051a1b0b3a0b2a0a370327071207210a0b772b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75) = box30328_24_gram315_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x765353826572763282a032a0536063b8a8b782b6a2b58073a85386536572a37263725372607272a032a0b370a370b3105310b21063b8a0b7b0a7a2b572b5b1a58675b275876565723172b052a051a1b0b3a0b2a0a370327071207210a0b772b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75 box30328_24_gram315_run0_eq (box30328_24_gram315_run32_eq)

def box30328_24_gram315 : Tree 12 := .close 57 0x765353826572763282a032a0536063b8a8b782b6a2b58073a85386536572a37263725372607272a032a0b370a370b3105310b21063b8a0b7b0a7a2b572b5b1a58675b275876565723172b052a051a1b0b3a0b2a0a370327071207210a0b772b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75
private theorem box30328_24_gram315_checked : box30328_24_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram314_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram315_run (by decide +kernel)

private def box30328_24_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram314_right.bind (run row30328Orientation.signs 10 0x70b5b0a5b075a075b052a051a120a0b7b2a7ba75))).map Grid.toRows)
private def box30328_24_gram316_run0 : Option (Grid 12) := box30328_24_gram316_run0Rows.map Grid.ofRows
private theorem box30328_24_gram316_run0_eq : (box30328_24_gram314_right.bind (run row30328Orientation.signs 10 0x70b5b0a5b075a075b052a051a120a0b7b2a7ba75)) = box30328_24_gram316_run0 := by decide +kernel

private theorem box30328_24_gram316_run : box30328_24_gram314_right.bind (run row30328Orientation.signs 10 0x70b5b0a5b075a075b052a051a120a0b7b2a7ba75) = box30328_24_gram316_run0 :=
  box30328_24_gram316_run0_eq

def box30328_24_gram316 : Tree 12 := .close 10 0x70b5b0a5b075a075b052a051a120a0b7b2a7ba75
private theorem box30328_24_gram316_checked : box30328_24_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram314_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram316_run (by decide +kernel)

def box30328_24_gram314 : Tree 12 := .split 16 0xb052b2a772a0a0b7b052b2a772a0a0b7b052b2a772a0a0b772b5b052b210b0a7 5 7 (-136175542232478) box30328_24_gram315 box30328_24_gram316
private theorem box30328_24_gram314_checked : box30328_24_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram313_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram314_run box30328_24_gram314_left_eq box30328_24_gram314_right_eq box30328_24_gram315_checked box30328_24_gram316_checked

private def box30328_24_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram313_right.bind (run row30328Orientation.signs 9 0xb2a772a0a0b5b0a5a0736372b05232707230))).map Grid.toRows)
private def box30328_24_gram317_run0 : Option (Grid 12) := box30328_24_gram317_run0Rows.map Grid.ofRows
private theorem box30328_24_gram317_run0_eq : (box30328_24_gram313_right.bind (run row30328Orientation.signs 9 0xb2a772a0a0b5b0a5a0736372b05232707230)) = box30328_24_gram317_run0 := by decide +kernel

private theorem box30328_24_gram317_run : box30328_24_gram313_right.bind (run row30328Orientation.signs 9 0xb2a772a0a0b5b0a5a0736372b05232707230) = box30328_24_gram317_run0 :=
  box30328_24_gram317_run0_eq

private def box30328_24_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram317_run0 0 0 5 7 (-136175542232478) false).map Grid.toRows)
private def box30328_24_gram317_left : Option (Grid 12) := box30328_24_gram317_leftRows.map Grid.ofRows
private theorem box30328_24_gram317_left_eq : splitChild? row30328Orientation.signs box30328_24_gram317_run0 0 0 5 7 (-136175542232478) false = box30328_24_gram317_left := by decide +kernel

private def box30328_24_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram317_run0 0 0 5 7 (-136175542232478) true).map Grid.toRows)
private def box30328_24_gram317_right : Option (Grid 12) := box30328_24_gram317_rightRows.map Grid.ofRows
private theorem box30328_24_gram317_right_eq : splitChild? row30328Orientation.signs box30328_24_gram317_run0 0 0 5 7 (-136175542232478) true = box30328_24_gram317_right := by decide +kernel

private def box30328_24_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram317_left.bind (run row30328Orientation.signs 32 0x765353826532825063b882b680b68273b07380738753865365326370b3105310321063b8b1a58675a17565726072b052b3a072a0317071a5a3723172a072a051a1b071b0a2b572b571a5b275b052a1b0b2a072a032707120b3a7a0b5b0a5ba75b052))).map Grid.toRows)
private def box30328_24_gram318_run0 : Option (Grid 12) := box30328_24_gram318_run0Rows.map Grid.ofRows
private theorem box30328_24_gram318_run0_eq : (box30328_24_gram317_left.bind (run row30328Orientation.signs 32 0x765353826532825063b882b680b68273b07380738753865365326370b3105310321063b8b1a58675a17565726072b052b3a072a0317071a5a3723172a072a051a1b071b0a2b572b571a5b275b052a1b0b2a072a032707120b3a7a0b5b0a5ba75b052)) = box30328_24_gram318_run0 := by decide +kernel

private def box30328_24_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram318_run0.bind (run row30328Orientation.signs 17 0x765353826532825063b882b680b68273b07380738753865365326370b31053103210))).map Grid.toRows)
private def box30328_24_gram318_run32 : Option (Grid 12) := box30328_24_gram318_run32Rows.map Grid.ofRows
private theorem box30328_24_gram318_run32_eq : (box30328_24_gram318_run0.bind (run row30328Orientation.signs 17 0x765353826532825063b882b680b68273b07380738753865365326370b31053103210)) = box30328_24_gram318_run32 := by decide +kernel

private theorem box30328_24_gram318_run : box30328_24_gram317_left.bind (run row30328Orientation.signs 49 0x765353826532825063b882b680b68273b07380738753865365326370b3105310321063b8b1a58675a17565726072b052b3a072a0317071a5a3723172a072a051a1b071b0a2b572b571a5b275b052a1b0b2a072a032707120b3a7a0b5b0a5ba75b052) = box30328_24_gram318_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x765353826532825063b882b680b68273b07380738753865365326370b3105310321063b8b1a58675a17565726072b052b3a072a0317071a5a3723172a072a051a1b071b0a2b572b571a5b275b052a1b0b2a072a032707120b3a7a0b5b0a5ba75b052 box30328_24_gram318_run0_eq (box30328_24_gram318_run32_eq)

def box30328_24_gram318 : Tree 12 := .close 49 0x765353826532825063b882b680b68273b07380738753865365326370b3105310321063b8b1a58675a17565726072b052b3a072a0317071a5a3723172a072a051a1b071b0a2b572b571a5b275b052a1b0b2a072a032707120b3a7a0b5b0a5ba75b052
private theorem box30328_24_gram318_checked : box30328_24_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram317_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram318_run (by decide +kernel)

private def box30328_24_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram317_right.bind (run row30328Orientation.signs 32 0x87658763865387327632653282a072a032a063708730763063b853b7a0b7a2b5b2758673a3726072b0528052a051b3a082a072a032a0a3706370a12063b8a8b7a0b782b6a2b572b58675b275876580736572b0526052b3a0b2a072a065b7a0b7b3a7b0a7a2b572b5ba75a372b0523270))).map Grid.toRows)
private def box30328_24_gram319_run0 : Option (Grid 12) := box30328_24_gram319_run0Rows.map Grid.ofRows
private theorem box30328_24_gram319_run0_eq : (box30328_24_gram317_right.bind (run row30328Orientation.signs 32 0x87658763865387327632653282a072a032a063708730763063b853b7a0b7a2b5b2758673a3726072b0528052a051b3a082a072a032a0a3706370a12063b8a8b7a0b782b6a2b572b58675b275876580736572b0526052b3a0b2a072a065b7a0b7b3a7b0a7a2b572b5ba75a372b0523270)) = box30328_24_gram319_run0 := by decide +kernel

private def box30328_24_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram319_run0.bind (run row30328Orientation.signs 24 0x87658763865387327632653282a072a032a063708730763063b853b7a0b7a2b5b2758673a3726072b0528052a051b3a0))).map Grid.toRows)
private def box30328_24_gram319_run32 : Option (Grid 12) := box30328_24_gram319_run32Rows.map Grid.ofRows
private theorem box30328_24_gram319_run32_eq : (box30328_24_gram319_run0.bind (run row30328Orientation.signs 24 0x87658763865387327632653282a072a032a063708730763063b853b7a0b7a2b5b2758673a3726072b0528052a051b3a0)) = box30328_24_gram319_run32 := by decide +kernel

private theorem box30328_24_gram319_run : box30328_24_gram317_right.bind (run row30328Orientation.signs 56 0x87658763865387327632653282a072a032a063708730763063b853b7a0b7a2b5b2758673a3726072b0528052a051b3a082a072a032a0a3706370a12063b8a8b7a0b782b6a2b572b58675b275876580736572b0526052b3a0b2a072a065b7a0b7b3a7b0a7a2b572b5ba75a372b0523270) = box30328_24_gram319_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x87658763865387327632653282a072a032a063708730763063b853b7a0b7a2b5b2758673a3726072b0528052a051b3a082a072a032a0a3706370a12063b8a8b7a0b782b6a2b572b58675b275876580736572b0526052b3a0b2a072a065b7a0b7b3a7b0a7a2b572b5ba75a372b0523270 box30328_24_gram319_run0_eq (box30328_24_gram319_run32_eq)

def box30328_24_gram319 : Tree 12 := .close 56 0x87658763865387327632653282a072a032a063708730763063b853b7a0b7a2b5b2758673a3726072b0528052a051b3a082a072a032a0a3706370a12063b8a8b7a0b782b6a2b572b58675b275876580736572b0526052b3a0b2a072a065b7a0b7b3a7b0a7a2b572b5ba75a372b0523270
private theorem box30328_24_gram319_checked : box30328_24_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram317_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram319_run (by decide +kernel)

def box30328_24_gram317 : Tree 12 := .split 9 0xb2a772a0a0b5b0a5a0736372b05232707230 5 7 (-136175542232478) box30328_24_gram318 box30328_24_gram319
private theorem box30328_24_gram317_checked : box30328_24_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram313_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram317_run box30328_24_gram317_left_eq box30328_24_gram317_right_eq box30328_24_gram318_checked box30328_24_gram319_checked

def box30328_24_gram313 : Tree 12 := .split 3 0x72a0a0b52150 0 7 (106133392324145) box30328_24_gram314 box30328_24_gram317
private theorem box30328_24_gram313_checked : box30328_24_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram309_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram313_run box30328_24_gram313_left_eq box30328_24_gram313_right_eq box30328_24_gram314_checked box30328_24_gram317_checked

def box30328_24_gram309 : Tree 12 := .split 4 0x65a7b3a7b2a5ba75 0 5 (151587809946824) box30328_24_gram310 box30328_24_gram313
private theorem box30328_24_gram309_checked : box30328_24_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram299_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram309_run box30328_24_gram309_left_eq box30328_24_gram309_right_eq box30328_24_gram310_checked box30328_24_gram313_checked

def box30328_24_gram299 : Tree 12 := .split 1 0xa073 5 7 (-146494155052863) box30328_24_gram300 box30328_24_gram309
theorem box30328_24_gram299_checked : box30328_24_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram293_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram299_run box30328_24_gram299_left_eq box30328_24_gram299_right_eq box30328_24_gram300_checked box30328_24_gram309_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
