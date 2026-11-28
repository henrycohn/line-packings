module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram92_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_7_gram102_run0 : Option (Grid 12) := box30328_7_gram102_run0Rows.map Grid.ofRows
private theorem box30328_7_gram102_run0_eq : (box30328_7_gram92_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_7_gram102_run0 := by decide +kernel

private theorem box30328_7_gram102_run : box30328_7_gram92_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_7_gram102_run0 :=
  box30328_7_gram102_run0_eq

private def box30328_7_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram102_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram102_left : Option (Grid 12) := box30328_7_gram102_leftRows.map Grid.ofRows
private theorem box30328_7_gram102_left_eq : splitChild? row30328Orientation.signs box30328_7_gram102_run0 0 0 0 7 (87828585099816) false = box30328_7_gram102_left := by decide +kernel

private def box30328_7_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram102_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram102_right : Option (Grid 12) := box30328_7_gram102_rightRows.map Grid.ofRows
private theorem box30328_7_gram102_right_eq : splitChild? row30328Orientation.signs box30328_7_gram102_run0 0 0 0 7 (87828585099816) true = box30328_7_gram102_right := by decide +kernel

private theorem box30328_7_gram103_run : box30328_7_gram102_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram102_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram102_left

private def box30328_7_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram102_left 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram103_left : Option (Grid 12) := box30328_7_gram103_leftRows.map Grid.ofRows
private theorem box30328_7_gram103_left_eq : splitChild? row30328Orientation.signs box30328_7_gram102_left 0 0 5 7 (-182710436419843) false = box30328_7_gram103_left := by decide +kernel

private def box30328_7_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram102_left 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram103_right : Option (Grid 12) := box30328_7_gram103_rightRows.map Grid.ofRows
private theorem box30328_7_gram103_right_eq : splitChild? row30328Orientation.signs box30328_7_gram102_left 0 0 5 7 (-182710436419843) true = box30328_7_gram103_right := by decide +kernel

private def box30328_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram103_left.bind (run row30328Orientation.signs 32 0x9184987291728172873287b032a082b680b69276865397a263b89276a25397a2a372637286ba53b792a6a853a253a672a372a6b065b071b0b2a072a032a0ba70b370ba50531053b7a372a0726072b052b071a051a1b071b0b2a072a032a0ba70b370317031b765b2a372a072b052b271b071a051a1b071b0b3a072a032a0ba7072b571a5a372a072b052b271b071a051a1b072a032a0a37071a5b0a5a072b052a05172a0a8b572b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram104_run0 : Option (Grid 12) := box30328_7_gram104_run0Rows.map Grid.ofRows
private theorem box30328_7_gram104_run0_eq : (box30328_7_gram103_left.bind (run row30328Orientation.signs 32 0x9184987291728172873287b032a082b680b69276865397a263b89276a25397a2a372637286ba53b792a6a853a253a672a372a6b065b071b0b2a072a032a0ba70b370ba50531053b7a372a0726072b052b071a051a1b071b0b2a072a032a0ba70b370317031b765b2a372a072b052b271b071a051a1b071b0b3a072a032a0ba7072b571a5a372a072b052b271b071a051a1b072a032a0a37071a5b0a5a072b052a05172a0a8b572b5a1b5a0b5b2a5ba75)) = box30328_7_gram104_run0 := by decide +kernel

private def box30328_7_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram104_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873287b032a082b680b69276865397a263b89276a25397a2a372637286ba53b792a6a853a253a672a372a6b065b071b0b2a072a032a0ba70b370ba50531053b7a372a0726072b052b071a051a1b071b0b2a072a032a0ba70b370317031b765b2a372a072b052b271))).map Grid.toRows)
private def box30328_7_gram104_run32 : Option (Grid 12) := box30328_7_gram104_run32Rows.map Grid.ofRows
private theorem box30328_7_gram104_run32_eq : (box30328_7_gram104_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873287b032a082b680b69276865397a263b89276a25397a2a372637286ba53b792a6a853a253a672a372a6b065b071b0b2a072a032a0ba70b370ba50531053b7a372a0726072b052b071a051a1b071b0b2a072a032a0ba70b370317031b765b2a372a072b052b271)) = box30328_7_gram104_run32 := by decide +kernel

private def box30328_7_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram104_run32.bind (run row30328Orientation.signs 24 0x9184987291728172873287b032a082b680b69276865397a263b89276a25397a2a372637286ba53b792a6a853a253a672))).map Grid.toRows)
private def box30328_7_gram104_run64 : Option (Grid 12) := box30328_7_gram104_run64Rows.map Grid.ofRows
private theorem box30328_7_gram104_run64_eq : (box30328_7_gram104_run32.bind (run row30328Orientation.signs 24 0x9184987291728172873287b032a082b680b69276865397a263b89276a25397a2a372637286ba53b792a6a853a253a672)) = box30328_7_gram104_run64 := by decide +kernel

private theorem box30328_7_gram104_run : box30328_7_gram103_left.bind (run row30328Orientation.signs 88 0x9184987291728172873287b032a082b680b69276865397a263b89276a25397a2a372637286ba53b792a6a853a253a672a372a6b065b071b0b2a072a032a0ba70b370ba50531053b7a372a0726072b052b071a051a1b071b0b2a072a032a0ba70b370317031b765b2a372a072b052b271b071a051a1b071b0b3a072a032a0ba7072b571a5a372a072b052b271b071a051a1b072a032a0a37071a5b0a5a072b052a05172a0a8b572b5a1b5a0b5b2a5ba75) = box30328_7_gram104_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x9184987291728172873287b032a082b680b69276865397a263b89276a25397a2a372637286ba53b792a6a853a253a672a372a6b065b071b0b2a072a032a0ba70b370ba50531053b7a372a0726072b052b071a051a1b071b0b2a072a032a0ba70b370317031b765b2a372a072b052b271b071a051a1b071b0b3a072a032a0ba7072b571a5a372a072b052b271b071a051a1b072a032a0a37071a5b0a5a072b052a05172a0a8b572b5a1b5a0b5b2a5ba75 box30328_7_gram104_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x9184987291728172873287b032a082b680b69276865397a263b89276a25397a2a372637286ba53b792a6a853a253a672a372a6b065b071b0b2a072a032a0ba70b370ba50531053b7a372a0726072b052b071a051a1b071b0b2a072a032a0ba70b370317031b765b2a372a072b052b271 box30328_7_gram104_run32_eq (box30328_7_gram104_run64_eq))

def box30328_7_gram104 : Tree 12 := .close 88 0x9184987291728172873287b032a082b680b69276865397a263b89276a25397a2a372637286ba53b792a6a853a253a672a372a6b065b071b0b2a072a032a0ba70b370ba50531053b7a372a0726072b052b071a051a1b071b0b2a072a032a0ba70b370317031b765b2a372a072b052b271b071a051a1b071b0b3a072a032a0ba7072b571a5a372a072b052b271b071a051a1b072a032a0a37071a5b0a5a072b052a05172a0a8b572b5a1b5a0b5b2a5ba75
private theorem box30328_7_gram104_checked : box30328_7_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram103_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram104_run (by decide +kernel)

private def box30328_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram103_right.bind (run row30328Orientation.signs 32 0x4061604164314031431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a05187b0a6b076b0a1b071b097a072a032a0ba70b370a270b17031702170b31031b792a672b571a5b3a290a2a372a0726072b052b271b071a051a1b071b072a0a6703270b17071207210b0a792a672b571a5a672a172a0726072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_7_gram105_run0 : Option (Grid 12) := box30328_7_gram105_run0Rows.map Grid.ofRows
private theorem box30328_7_gram105_run0_eq : (box30328_7_gram103_right.bind (run row30328Orientation.signs 32 0x4061604164314031431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a05187b0a6b076b0a1b071b097a072a032a0ba70b370a270b17031702170b31031b792a672b571a5b3a290a2a372a0726072b052b271b071a051a1b071b072a0a6703270b17071207210b0a792a672b571a5a672a172a0726072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_7_gram105_run0 := by decide +kernel

private def box30328_7_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram105_run0.bind (run row30328Orientation.signs 32 0x4061604164314031431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a05187b0a6b076b0a1b071b097a072a032a0ba70b370a270b17031702170b31031b792a672b571a5b3a290a2a372a072))).map Grid.toRows)
private def box30328_7_gram105_run32 : Option (Grid 12) := box30328_7_gram105_run32Rows.map Grid.ofRows
private theorem box30328_7_gram105_run32_eq : (box30328_7_gram105_run0.bind (run row30328Orientation.signs 32 0x4061604164314031431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a05187b0a6b076b0a1b071b097a072a032a0ba70b370a270b17031702170b31031b792a672b571a5b3a290a2a372a072)) = box30328_7_gram105_run32 := by decide +kernel

private def box30328_7_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram105_run32.bind (run row30328Orientation.signs 15 0x4061604164314031431064a961a940a963b843b831b790a69076867397a2))).map Grid.toRows)
private def box30328_7_gram105_run64 : Option (Grid 12) := box30328_7_gram105_run64Rows.map Grid.ofRows
private theorem box30328_7_gram105_run64_eq : (box30328_7_gram105_run32.bind (run row30328Orientation.signs 15 0x4061604164314031431064a961a940a963b843b831b790a69076867397a2)) = box30328_7_gram105_run64 := by decide +kernel

private theorem box30328_7_gram105_run : box30328_7_gram103_right.bind (run row30328Orientation.signs 79 0x4061604164314031431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a05187b0a6b076b0a1b071b097a072a032a0ba70b370a270b17031702170b31031b792a672b571a5b3a290a2a372a0726072b052b271b071a051a1b071b072a0a6703270b17071207210b0a792a672b571a5a672a172a0726072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_7_gram105_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x4061604164314031431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a05187b0a6b076b0a1b071b097a072a032a0ba70b370a270b17031702170b31031b792a672b571a5b3a290a2a372a0726072b052b271b071a051a1b071b072a0a6703270b17071207210b0a792a672b571a5a672a172a0726072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_7_gram105_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x4061604164314031431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a05187b0a6b076b0a1b071b097a072a032a0ba70b370a270b17031702170b31031b792a672b571a5b3a290a2a372a072 box30328_7_gram105_run32_eq (box30328_7_gram105_run64_eq))

def box30328_7_gram105 : Tree 12 := .close 79 0x4061604164314031431064a961a940a963b843b831b790a69076867397a290a2a672637291726172a0726072a451a05187b0a6b076b0a1b071b097a072a032a0ba70b370a270b17031702170b31031b792a672b571a5b3a290a2a372a0726072b052b271b071a051a1b071b072a0a6703270b17071207210b0a792a672b571a5a672a172a0726072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_7_gram105_checked : box30328_7_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram103_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram105_run (by decide +kernel)

def box30328_7_gram103 : Tree 12 := .split 0 0x0 5 7 (-182710436419843) box30328_7_gram104 box30328_7_gram105
private theorem box30328_7_gram103_checked : box30328_7_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram102_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram103_run box30328_7_gram103_left_eq box30328_7_gram103_right_eq box30328_7_gram104_checked box30328_7_gram105_checked

private theorem box30328_7_gram106_run : box30328_7_gram102_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram102_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram102_right

private def box30328_7_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram102_right 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram106_left : Option (Grid 12) := box30328_7_gram106_leftRows.map Grid.ofRows
private theorem box30328_7_gram106_left_eq : splitChild? row30328Orientation.signs box30328_7_gram102_right 0 0 5 7 (-182710436419843) false = box30328_7_gram106_left := by decide +kernel

private def box30328_7_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram102_right 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram106_right : Option (Grid 12) := box30328_7_gram106_rightRows.map Grid.ofRows
private theorem box30328_7_gram106_right_eq : splitChild? row30328Orientation.signs box30328_7_gram102_right 0 0 5 7 (-182710436419843) true = box30328_7_gram106_right := by decide +kernel

private def box30328_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram106_left.bind (run row30328Orientation.signs 14 0x72b571a5a1b0b2a0b052a0513270a8b572b5a1b5a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_7_gram107_run0 : Option (Grid 12) := box30328_7_gram107_run0Rows.map Grid.ofRows
private theorem box30328_7_gram107_run0_eq : (box30328_7_gram106_left.bind (run row30328Orientation.signs 14 0x72b571a5a1b0b2a0b052a0513270a8b572b5a1b5a0b5b2a5b0a5ba75)) = box30328_7_gram107_run0 := by decide +kernel

private theorem box30328_7_gram107_run : box30328_7_gram106_left.bind (run row30328Orientation.signs 14 0x72b571a5a1b0b2a0b052a0513270a8b572b5a1b5a0b5b2a5b0a5ba75) = box30328_7_gram107_run0 :=
  box30328_7_gram107_run0_eq

private def box30328_7_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram107_run0 0 0 0 5 (146547105933030) false).map Grid.toRows)
private def box30328_7_gram107_left : Option (Grid 12) := box30328_7_gram107_leftRows.map Grid.ofRows
private theorem box30328_7_gram107_left_eq : splitChild? row30328Orientation.signs box30328_7_gram107_run0 0 0 0 5 (146547105933030) false = box30328_7_gram107_left := by decide +kernel

private def box30328_7_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram107_run0 0 0 0 5 (146547105933030) true).map Grid.toRows)
private def box30328_7_gram107_right : Option (Grid 12) := box30328_7_gram107_rightRows.map Grid.ofRows
private theorem box30328_7_gram107_right_eq : splitChild? row30328Orientation.signs box30328_7_gram107_run0 0 0 0 5 (146547105933030) true = box30328_7_gram107_right := by decide +kernel

private def box30328_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram107_left.bind (run row30328Orientation.signs 32 0x63b887b3b3a086baa853a37253b7a6b0b3a032a0a372605265b032a031a2a372605265b032a0a372605265b0a1b071b072a032a0ba50a0b5b0a5a372b052a051))).map Grid.toRows)
private def box30328_7_gram108_run0 : Option (Grid 12) := box30328_7_gram108_run0Rows.map Grid.ofRows
private theorem box30328_7_gram108_run0_eq : (box30328_7_gram107_left.bind (run row30328Orientation.signs 32 0x63b887b3b3a086baa853a37253b7a6b0b3a032a0a372605265b032a031a2a372605265b032a0a372605265b0a1b071b072a032a0ba50a0b5b0a5a372b052a051)) = box30328_7_gram108_run0 := by decide +kernel

private theorem box30328_7_gram108_run : box30328_7_gram107_left.bind (run row30328Orientation.signs 32 0x63b887b3b3a086baa853a37253b7a6b0b3a032a0a372605265b032a031a2a372605265b032a0a372605265b0a1b071b072a032a0ba50a0b5b0a5a372b052a051) = box30328_7_gram108_run0 :=
  box30328_7_gram108_run0_eq

private def box30328_7_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram108_run0 0 0 0 7 (99572289266459) false).map Grid.toRows)
private def box30328_7_gram108_left : Option (Grid 12) := box30328_7_gram108_leftRows.map Grid.ofRows
private theorem box30328_7_gram108_left_eq : splitChild? row30328Orientation.signs box30328_7_gram108_run0 0 0 0 7 (99572289266459) false = box30328_7_gram108_left := by decide +kernel

private def box30328_7_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram108_run0 0 0 0 7 (99572289266459) true).map Grid.toRows)
private def box30328_7_gram108_right : Option (Grid 12) := box30328_7_gram108_rightRows.map Grid.ofRows
private theorem box30328_7_gram108_right_eq : splitChild? row30328Orientation.signs box30328_7_gram108_run0 0 0 0 7 (99572289266459) true = box30328_7_gram108_right := by decide +kernel

private def box30328_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram108_left.bind (run row30328Orientation.signs 20 0x6073605263b865838653637265b032a0531053b7a0b5b07365b2a3726072b2a072a0ba70b3703170))).map Grid.toRows)
private def box30328_7_gram109_run0 : Option (Grid 12) := box30328_7_gram109_run0Rows.map Grid.ofRows
private theorem box30328_7_gram109_run0_eq : (box30328_7_gram108_left.bind (run row30328Orientation.signs 20 0x6073605263b865838653637265b032a0531053b7a0b5b07365b2a3726072b2a072a0ba70b3703170)) = box30328_7_gram109_run0 := by decide +kernel

private theorem box30328_7_gram109_run : box30328_7_gram108_left.bind (run row30328Orientation.signs 20 0x6073605263b865838653637265b032a0531053b7a0b5b07365b2a3726072b2a072a0ba70b3703170) = box30328_7_gram109_run0 :=
  box30328_7_gram109_run0_eq

def box30328_7_gram109 : Tree 12 := .close 20 0x6073605263b865838653637265b032a0531053b7a0b5b07365b2a3726072b2a072a0ba70b3703170
private theorem box30328_7_gram109_checked : box30328_7_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram108_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram109_run (by decide +kernel)

private def box30328_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram108_right.bind (run row30328Orientation.signs 22 0x826565838563865382536352653232a063b853b782b66583867382738753a253a3726372b370537072507230))).map Grid.toRows)
private def box30328_7_gram110_run0 : Option (Grid 12) := box30328_7_gram110_run0Rows.map Grid.ofRows
private theorem box30328_7_gram110_run0_eq : (box30328_7_gram108_right.bind (run row30328Orientation.signs 22 0x826565838563865382536352653232a063b853b782b66583867382738753a253a3726372b370537072507230)) = box30328_7_gram110_run0 := by decide +kernel

private theorem box30328_7_gram110_run : box30328_7_gram108_right.bind (run row30328Orientation.signs 22 0x826565838563865382536352653232a063b853b782b66583867382738753a253a3726372b370537072507230) = box30328_7_gram110_run0 :=
  box30328_7_gram110_run0_eq

def box30328_7_gram110 : Tree 12 := .close 22 0x826565838563865382536352653232a063b853b782b66583867382738753a253a3726372b370537072507230
private theorem box30328_7_gram110_checked : box30328_7_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram108_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram110_run (by decide +kernel)

def box30328_7_gram108 : Tree 12 := .split 32 0x63b887b3b3a086baa853a37253b7a6b0b3a032a0a372605265b032a031a2a372605265b032a0a372605265b0a1b071b072a032a0ba50a0b5b0a5a372b052a051 0 7 (99572289266459) box30328_7_gram109 box30328_7_gram110
private theorem box30328_7_gram108_checked : box30328_7_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram107_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram108_run box30328_7_gram108_left_eq box30328_7_gram108_right_eq box30328_7_gram109_checked box30328_7_gram110_checked

private def box30328_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram107_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram111_run0 : Option (Grid 12) := box30328_7_gram111_run0Rows.map Grid.ofRows
private theorem box30328_7_gram111_run0_eq : (box30328_7_gram107_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram111_run0 := by decide +kernel

private theorem box30328_7_gram111_run : box30328_7_gram107_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram111_run0 :=
  box30328_7_gram111_run0_eq

def box30328_7_gram111 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram111_checked : box30328_7_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram107_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram111_run (by decide +kernel)

def box30328_7_gram107 : Tree 12 := .split 14 0x72b571a5a1b0b2a0b052a0513270a8b572b5a1b5a0b5b2a5b0a5ba75 0 5 (146547105933030) box30328_7_gram108 box30328_7_gram111
private theorem box30328_7_gram107_checked : box30328_7_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram106_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram107_run box30328_7_gram107_left_eq box30328_7_gram107_right_eq box30328_7_gram108_checked box30328_7_gram111_checked

private def box30328_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram106_right.bind (run row30328Orientation.signs 32 0xa372a072b052a051a1b0b2a072a032a0a372a072a051a1b072a032a0317053b731b7b073a372a07271b0b3a072b571a5b0a5a372a072b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram112_run0 : Option (Grid 12) := box30328_7_gram112_run0Rows.map Grid.ofRows
private theorem box30328_7_gram112_run0_eq : (box30328_7_gram106_right.bind (run row30328Orientation.signs 32 0xa372a072b052a051a1b0b2a072a032a0a372a072a051a1b072a032a0317053b731b7b073a372a07271b0b3a072b571a5b0a5a372a072b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_7_gram112_run0 := by decide +kernel

private def box30328_7_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram112_run0.bind (run row30328Orientation.signs 16 0xa372a072b052a051a1b0b2a072a032a0a372a072a051a1b072a032a0317053b7))).map Grid.toRows)
private def box30328_7_gram112_run32 : Option (Grid 12) := box30328_7_gram112_run32Rows.map Grid.ofRows
private theorem box30328_7_gram112_run32_eq : (box30328_7_gram112_run0.bind (run row30328Orientation.signs 16 0xa372a072b052a051a1b0b2a072a032a0a372a072a051a1b072a032a0317053b7)) = box30328_7_gram112_run32 := by decide +kernel

private theorem box30328_7_gram112_run : box30328_7_gram106_right.bind (run row30328Orientation.signs 48 0xa372a072b052a051a1b0b2a072a032a0a372a072a051a1b072a032a0317053b731b7b073a372a07271b0b3a072b571a5b0a5a372a072b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_7_gram112_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0xa372a072b052a051a1b0b2a072a032a0a372a072a051a1b072a032a0317053b731b7b073a372a07271b0b3a072b571a5b0a5a372a072b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_7_gram112_run0_eq (box30328_7_gram112_run32_eq)

private def box30328_7_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram112_run32 0 0 0 5 (146547105933030) false).map Grid.toRows)
private def box30328_7_gram112_left : Option (Grid 12) := box30328_7_gram112_leftRows.map Grid.ofRows
private theorem box30328_7_gram112_left_eq : splitChild? row30328Orientation.signs box30328_7_gram112_run32 0 0 0 5 (146547105933030) false = box30328_7_gram112_left := by decide +kernel

private def box30328_7_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram112_run32 0 0 0 5 (146547105933030) true).map Grid.toRows)
private def box30328_7_gram112_right : Option (Grid 12) := box30328_7_gram112_rightRows.map Grid.ofRows
private theorem box30328_7_gram112_right_eq : splitChild? row30328Orientation.signs box30328_7_gram112_run32 0 0 0 5 (146547105933030) true = box30328_7_gram112_right := by decide +kernel

private def box30328_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram112_left.bind (run row30328Orientation.signs 32 0x432142a943b89276b483a25397a243a2a372a432b3a072a032a042a99276a25397a2a372a072a43272a032a04296a253a372a07232a0531043b892a6a253a672a372a072a6b072a032a0b37053203120421032106072b052a0512150))).map Grid.toRows)
private def box30328_7_gram113_run0 : Option (Grid 12) := box30328_7_gram113_run0Rows.map Grid.ofRows
private theorem box30328_7_gram113_run0_eq : (box30328_7_gram112_left.bind (run row30328Orientation.signs 32 0x432142a943b89276b483a25397a243a2a372a432b3a072a032a042a99276a25397a2a372a072a43272a032a04296a253a372a07232a0531043b892a6a253a672a372a072a6b072a032a0b37053203120421032106072b052a0512150)) = box30328_7_gram113_run0 := by decide +kernel

private def box30328_7_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram113_run0.bind (run row30328Orientation.signs 14 0x432142a943b89276b483a25397a243a2a372a432b3a072a032a042a9))).map Grid.toRows)
private def box30328_7_gram113_run32 : Option (Grid 12) := box30328_7_gram113_run32Rows.map Grid.ofRows
private theorem box30328_7_gram113_run32_eq : (box30328_7_gram113_run0.bind (run row30328Orientation.signs 14 0x432142a943b89276b483a25397a243a2a372a432b3a072a032a042a9)) = box30328_7_gram113_run32 := by decide +kernel

private theorem box30328_7_gram113_run : box30328_7_gram112_left.bind (run row30328Orientation.signs 46 0x432142a943b89276b483a25397a243a2a372a432b3a072a032a042a99276a25397a2a372a072a43272a032a04296a253a372a07232a0531043b892a6a253a672a372a072a6b072a032a0b37053203120421032106072b052a0512150) = box30328_7_gram113_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x432142a943b89276b483a25397a243a2a372a432b3a072a032a042a99276a25397a2a372a072a43272a032a04296a253a372a07232a0531043b892a6a253a672a372a072a6b072a032a0b37053203120421032106072b052a0512150 box30328_7_gram113_run0_eq (box30328_7_gram113_run32_eq)

def box30328_7_gram113 : Tree 12 := .close 46 0x432142a943b89276b483a25397a243a2a372a432b3a072a032a042a99276a25397a2a372a072a43272a032a04296a253a372a07232a0531043b892a6a253a672a372a072a6b072a032a0b37053203120421032106072b052a0512150
private theorem box30328_7_gram113_checked : box30328_7_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram112_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram113_run (by decide +kernel)

private def box30328_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram112_right.bind (run row30328Orientation.signs 32 0x2185826581946583867382735382987263729172817287628732653271b072a032a063b882b692a6b0a5a253825397a2a672a372a051a6b086a072a032a053b792a6a0b5b0a58073a8538753a253a672a3726372a1726072b052b271a051a6b0a1b071b072a032a0b3708230a8b753b7a0b5b0a580738753a253a3726072b052b271a051a1b071b072a032a0b37021505310))).map Grid.toRows)
private def box30328_7_gram114_run0 : Option (Grid 12) := box30328_7_gram114_run0Rows.map Grid.ofRows
private theorem box30328_7_gram114_run0_eq : (box30328_7_gram112_right.bind (run row30328Orientation.signs 32 0x2185826581946583867382735382987263729172817287628732653271b072a032a063b882b692a6b0a5a253825397a2a672a372a051a6b086a072a032a053b792a6a0b5b0a58073a8538753a253a672a3726372a1726072b052b271a051a6b0a1b071b072a032a0b3708230a8b753b7a0b5b0a580738753a253a3726072b052b271a051a1b071b072a032a0b37021505310)) = box30328_7_gram114_run0 := by decide +kernel

private def box30328_7_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram114_run0.bind (run row30328Orientation.signs 32 0x2185826581946583867382735382987263729172817287628732653271b072a032a063b882b692a6b0a5a253825397a2a672a372a051a6b086a072a032a053b792a6a0b5b0a58073a8538753a253a672a372))).map Grid.toRows)
private def box30328_7_gram114_run32 : Option (Grid 12) := box30328_7_gram114_run32Rows.map Grid.ofRows
private theorem box30328_7_gram114_run32_eq : (box30328_7_gram114_run0.bind (run row30328Orientation.signs 32 0x2185826581946583867382735382987263729172817287628732653271b072a032a063b882b692a6b0a5a253825397a2a672a372a051a6b086a072a032a053b792a6a0b5b0a58073a8538753a253a672a372)) = box30328_7_gram114_run32 := by decide +kernel

private def box30328_7_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram114_run32.bind (run row30328Orientation.signs 9 0x218582658194658386738273538298726372))).map Grid.toRows)
private def box30328_7_gram114_run64 : Option (Grid 12) := box30328_7_gram114_run64Rows.map Grid.ofRows
private theorem box30328_7_gram114_run64_eq : (box30328_7_gram114_run32.bind (run row30328Orientation.signs 9 0x218582658194658386738273538298726372)) = box30328_7_gram114_run64 := by decide +kernel

private theorem box30328_7_gram114_run : box30328_7_gram112_right.bind (run row30328Orientation.signs 73 0x2185826581946583867382735382987263729172817287628732653271b072a032a063b882b692a6b0a5a253825397a2a672a372a051a6b086a072a032a053b792a6a0b5b0a58073a8538753a253a672a3726372a1726072b052b271a051a6b0a1b071b072a032a0b3708230a8b753b7a0b5b0a580738753a253a3726072b052b271a051a1b071b072a032a0b37021505310) = box30328_7_gram114_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x2185826581946583867382735382987263729172817287628732653271b072a032a063b882b692a6b0a5a253825397a2a672a372a051a6b086a072a032a053b792a6a0b5b0a58073a8538753a253a672a3726372a1726072b052b271a051a6b0a1b071b072a032a0b3708230a8b753b7a0b5b0a580738753a253a3726072b052b271a051a1b071b072a032a0b37021505310 box30328_7_gram114_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x2185826581946583867382735382987263729172817287628732653271b072a032a063b882b692a6b0a5a253825397a2a672a372a051a6b086a072a032a053b792a6a0b5b0a58073a8538753a253a672a372 box30328_7_gram114_run32_eq (box30328_7_gram114_run64_eq))

def box30328_7_gram114 : Tree 12 := .close 73 0x2185826581946583867382735382987263729172817287628732653271b072a032a063b882b692a6b0a5a253825397a2a672a372a051a6b086a072a032a053b792a6a0b5b0a58073a8538753a253a672a3726372a1726072b052b271a051a6b0a1b071b072a032a0b3708230a8b753b7a0b5b0a580738753a253a3726072b052b271a051a1b071b072a032a0b37021505310
private theorem box30328_7_gram114_checked : box30328_7_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram112_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram114_run (by decide +kernel)

def box30328_7_gram112 : Tree 12 := .split 48 0xa372a072b052a051a1b0b2a072a032a0a372a072a051a1b072a032a0317053b731b7b073a372a07271b0b3a072b571a5b0a5a372a072b052a051a1b0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (146547105933030) box30328_7_gram113 box30328_7_gram114
private theorem box30328_7_gram112_checked : box30328_7_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram106_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram112_run box30328_7_gram112_left_eq box30328_7_gram112_right_eq box30328_7_gram113_checked box30328_7_gram114_checked

def box30328_7_gram106 : Tree 12 := .split 0 0x0 5 7 (-182710436419843) box30328_7_gram107 box30328_7_gram112
private theorem box30328_7_gram106_checked : box30328_7_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram102_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram106_run box30328_7_gram106_left_eq box30328_7_gram106_right_eq box30328_7_gram107_checked box30328_7_gram112_checked

def box30328_7_gram102 : Tree 12 := .split 3 0xb052a0512150 0 7 (87828585099816) box30328_7_gram103 box30328_7_gram106
theorem box30328_7_gram102_checked : box30328_7_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram92_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram102_run box30328_7_gram102_left_eq box30328_7_gram102_right_eq box30328_7_gram103_checked box30328_7_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
