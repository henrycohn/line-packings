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
private def box30328_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram92_left.bind (run row30328Orientation.signs 5 0x3120b0524251a0512150))).map Grid.toRows)
private def box30328_7_gram93_run0 : Option (Grid 12) := box30328_7_gram93_run0Rows.map Grid.ofRows
private theorem box30328_7_gram93_run0_eq : (box30328_7_gram92_left.bind (run row30328Orientation.signs 5 0x3120b0524251a0512150)) = box30328_7_gram93_run0 := by decide +kernel

private theorem box30328_7_gram93_run : box30328_7_gram92_left.bind (run row30328Orientation.signs 5 0x3120b0524251a0512150) = box30328_7_gram93_run0 :=
  box30328_7_gram93_run0_eq

private def box30328_7_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram93_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram93_left : Option (Grid 12) := box30328_7_gram93_leftRows.map Grid.ofRows
private theorem box30328_7_gram93_left_eq : splitChild? row30328Orientation.signs box30328_7_gram93_run0 0 0 0 7 (87828585099816) false = box30328_7_gram93_left := by decide +kernel

private def box30328_7_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram93_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram93_right : Option (Grid 12) := box30328_7_gram93_rightRows.map Grid.ofRows
private theorem box30328_7_gram93_right_eq : splitChild? row30328Orientation.signs box30328_7_gram93_run0 0 0 0 7 (87828585099816) true = box30328_7_gram93_right := by decide +kernel

private theorem box30328_7_gram94_run : box30328_7_gram93_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram93_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram93_left

private def box30328_7_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram93_left 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram94_left : Option (Grid 12) := box30328_7_gram94_leftRows.map Grid.ofRows
private theorem box30328_7_gram94_left_eq : splitChild? row30328Orientation.signs box30328_7_gram93_left 0 0 5 7 (-182710436419843) false = box30328_7_gram94_left := by decide +kernel

private def box30328_7_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram93_left 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram94_right : Option (Grid 12) := box30328_7_gram94_rightRows.map Grid.ofRows
private theorem box30328_7_gram94_right_eq : splitChild? row30328Orientation.signs box30328_7_gram93_left 0 0 5 7 (-182710436419843) true = box30328_7_gram94_right := by decide +kernel

private def box30328_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram94_left.bind (run row30328Orientation.signs 32 0x654343a25382a3726372763285326532a43254a143614251643164a942a961a963b831b792b682b68653a253a672a372637291726172a43254a1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a086ba43b853b792a64296a85390a2a372a07260726052b071a6b065b071b065a072a032a0ba70b370a270b170317053b731b790a792a6a8b572b571a5a672a372a0726072b052b271b071a05171b0b3a072a032a0ba70a670a370a12071a5b0a5a0726072b052a05172a072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram95_run0 : Option (Grid 12) := box30328_7_gram95_run0Rows.map Grid.ofRows
private theorem box30328_7_gram95_run0_eq : (box30328_7_gram94_left.bind (run row30328Orientation.signs 32 0x654343a25382a3726372763285326532a43254a143614251643164a942a961a963b831b792b682b68653a253a672a372637291726172a43254a1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a086ba43b853b792a64296a85390a2a372a07260726052b071a6b065b071b065a072a032a0ba70b370a270b170317053b731b790a792a6a8b572b571a5a672a372a0726072b052b271b071a05171b0b3a072a032a0ba70a670a370a12071a5b0a5a0726072b052a05172a072b5a1b5a0b5b2a5ba75)) = box30328_7_gram95_run0 := by decide +kernel

private def box30328_7_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram95_run0.bind (run row30328Orientation.signs 32 0x654343a25382a3726372763285326532a43254a143614251643164a942a961a963b831b792b682b68653a253a672a372637291726172a43254a1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a086ba43b853b792a64296a85390a2a372a07260726052b071a6b065b071b065a072a032a0ba70b370a270b170317053b731b790a7))).map Grid.toRows)
private def box30328_7_gram95_run32 : Option (Grid 12) := box30328_7_gram95_run32Rows.map Grid.ofRows
private theorem box30328_7_gram95_run32_eq : (box30328_7_gram95_run0.bind (run row30328Orientation.signs 32 0x654343a25382a3726372763285326532a43254a143614251643164a942a961a963b831b792b682b68653a253a672a372637291726172a43254a1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a086ba43b853b792a64296a85390a2a372a07260726052b071a6b065b071b065a072a032a0ba70b370a270b170317053b731b790a7)) = box30328_7_gram95_run32 := by decide +kernel

private def box30328_7_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram95_run32.bind (run row30328Orientation.signs 32 0x654343a25382a3726372763285326532a43254a143614251643164a942a961a963b831b792b682b68653a253a672a372637291726172a43254a1a451a6b076b065b0a1b0))).map Grid.toRows)
private def box30328_7_gram95_run64 : Option (Grid 12) := box30328_7_gram95_run64Rows.map Grid.ofRows
private theorem box30328_7_gram95_run64_eq : (box30328_7_gram95_run32.bind (run row30328Orientation.signs 32 0x654343a25382a3726372763285326532a43254a143614251643164a942a961a963b831b792b682b68653a253a672a372637291726172a43254a1a451a6b076b065b0a1b0)) = box30328_7_gram95_run64 := by decide +kernel

private def box30328_7_gram95_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram95_run64.bind (run row30328Orientation.signs 2 0x654343a2))).map Grid.toRows)
private def box30328_7_gram95_run96 : Option (Grid 12) := box30328_7_gram95_run96Rows.map Grid.ofRows
private theorem box30328_7_gram95_run96_eq : (box30328_7_gram95_run64.bind (run row30328Orientation.signs 2 0x654343a2)) = box30328_7_gram95_run96 := by decide +kernel

private theorem box30328_7_gram95_run : box30328_7_gram94_left.bind (run row30328Orientation.signs 98 0x654343a25382a3726372763285326532a43254a143614251643164a942a961a963b831b792b682b68653a253a672a372637291726172a43254a1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a086ba43b853b792a64296a85390a2a372a07260726052b071a6b065b071b065a072a032a0ba70b370a270b170317053b731b790a792a6a8b572b571a5a672a372a0726072b052b271b071a05171b0b3a072a032a0ba70a670a370a12071a5b0a5a0726072b052a05172a072b5a1b5a0b5b2a5ba75) = box30328_7_gram95_run96 :=
  run_from_eq row30328Orientation.signs 32 66 0x654343a25382a3726372763285326532a43254a143614251643164a942a961a963b831b792b682b68653a253a672a372637291726172a43254a1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a086ba43b853b792a64296a85390a2a372a07260726052b071a6b065b071b065a072a032a0ba70b370a270b170317053b731b790a792a6a8b572b571a5a672a372a0726072b052b271b071a05171b0b3a072a032a0ba70a670a370a12071a5b0a5a0726072b052a05172a072b5a1b5a0b5b2a5ba75 box30328_7_gram95_run0_eq (run_from_eq row30328Orientation.signs 32 34 0x654343a25382a3726372763285326532a43254a143614251643164a942a961a963b831b792b682b68653a253a672a372637291726172a43254a1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a086ba43b853b792a64296a85390a2a372a07260726052b071a6b065b071b065a072a032a0ba70b370a270b170317053b731b790a7 box30328_7_gram95_run32_eq (run_from_eq row30328Orientation.signs 32 2 0x654343a25382a3726372763285326532a43254a143614251643164a942a961a963b831b792b682b68653a253a672a372637291726172a43254a1a451a6b076b065b0a1b0 box30328_7_gram95_run64_eq (box30328_7_gram95_run96_eq)))

def box30328_7_gram95 : Tree 12 := .close 98 0x654343a25382a3726372763285326532a43254a143614251643164a942a961a963b831b792b682b68653a253a672a372637291726172a43254a1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a086ba43b853b792a64296a85390a2a372a07260726052b071a6b065b071b065a072a032a0ba70b370a270b170317053b731b790a792a6a8b572b571a5a672a372a0726072b052b271b071a05171b0b3a072a032a0ba70a670a370a12071a5b0a5a0726072b052a05172a072b5a1b5a0b5b2a5ba75
private theorem box30328_7_gram95_checked : box30328_7_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram94_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram95_run (by decide +kernel)

private def box30328_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram94_right.bind (run row30328Orientation.signs 17 0x50b7b0a770a5b075a075a072b052a051a1b0b2a07210a0b7b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_7_gram96_run0 : Option (Grid 12) := box30328_7_gram96_run0Rows.map Grid.ofRows
private theorem box30328_7_gram96_run0_eq : (box30328_7_gram94_right.bind (run row30328Orientation.signs 17 0x50b7b0a770a5b075a075a072b052a051a1b0b2a07210a0b7b0a772b5b2a571a5ba75)) = box30328_7_gram96_run0 := by decide +kernel

private theorem box30328_7_gram96_run : box30328_7_gram94_right.bind (run row30328Orientation.signs 17 0x50b7b0a770a5b075a075a072b052a051a1b0b2a07210a0b7b0a772b5b2a571a5ba75) = box30328_7_gram96_run0 :=
  box30328_7_gram96_run0_eq

def box30328_7_gram96 : Tree 12 := .close 17 0x50b7b0a770a5b075a075a072b052a051a1b0b2a07210a0b7b0a772b5b2a571a5ba75
private theorem box30328_7_gram96_checked : box30328_7_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram94_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram96_run (by decide +kernel)

def box30328_7_gram94 : Tree 12 := .split 0 0x0 5 7 (-182710436419843) box30328_7_gram95 box30328_7_gram96
private theorem box30328_7_gram94_checked : box30328_7_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram93_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram94_run box30328_7_gram94_left_eq box30328_7_gram94_right_eq box30328_7_gram95_checked box30328_7_gram96_checked

private def box30328_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram93_right.bind (run row30328Orientation.signs 8 0x72a0a07272a0a07272a0a07272a07230))).map Grid.toRows)
private def box30328_7_gram97_run0 : Option (Grid 12) := box30328_7_gram97_run0Rows.map Grid.ofRows
private theorem box30328_7_gram97_run0_eq : (box30328_7_gram93_right.bind (run row30328Orientation.signs 8 0x72a0a07272a0a07272a0a07272a07230)) = box30328_7_gram97_run0 := by decide +kernel

private theorem box30328_7_gram97_run : box30328_7_gram93_right.bind (run row30328Orientation.signs 8 0x72a0a07272a0a07272a0a07272a07230) = box30328_7_gram97_run0 :=
  box30328_7_gram97_run0_eq

private def box30328_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram97_run0 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram97_left : Option (Grid 12) := box30328_7_gram97_leftRows.map Grid.ofRows
private theorem box30328_7_gram97_left_eq : splitChild? row30328Orientation.signs box30328_7_gram97_run0 0 0 5 7 (-182710436419843) false = box30328_7_gram97_left := by decide +kernel

private def box30328_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram97_run0 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram97_right : Option (Grid 12) := box30328_7_gram97_rightRows.map Grid.ofRows
private theorem box30328_7_gram97_right_eq : splitChild? row30328Orientation.signs box30328_7_gram97_run0 0 0 5 7 (-182710436419843) true = box30328_7_gram97_right := by decide +kernel

private def box30328_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram97_left.bind (run row30328Orientation.signs 32 0x92a6321043b831b771b0b370b31031b7b073b3a071a5a672a372a072a051a1b071b072a072b571a5b073b052a051a1b0b3a0b2a0a0b5b073b052a051a1b0b3a0b2a03270b073b3a072a0a370a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram98_run0 : Option (Grid 12) := box30328_7_gram98_run0Rows.map Grid.ofRows
private theorem box30328_7_gram98_run0_eq : (box30328_7_gram97_left.bind (run row30328Orientation.signs 32 0x92a6321043b831b771b0b370b31031b7b073b3a071a5a672a372a072a051a1b071b072a072b571a5b073b052a051a1b0b3a0b2a0a0b5b073b052a051a1b0b3a0b2a03270b073b3a072a0a370a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_7_gram98_run0 := by decide +kernel

private def box30328_7_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram98_run0.bind (run row30328Orientation.signs 13 0x92a6321043b831b771b0b370b31031b7b073b3a071a5a672a372))).map Grid.toRows)
private def box30328_7_gram98_run32 : Option (Grid 12) := box30328_7_gram98_run32Rows.map Grid.ofRows
private theorem box30328_7_gram98_run32_eq : (box30328_7_gram98_run0.bind (run row30328Orientation.signs 13 0x92a6321043b831b771b0b370b31031b7b073b3a071a5a672a372)) = box30328_7_gram98_run32 := by decide +kernel

private theorem box30328_7_gram98_run : box30328_7_gram97_left.bind (run row30328Orientation.signs 45 0x92a6321043b831b771b0b370b31031b7b073b3a071a5a672a372a072a051a1b071b072a072b571a5b073b052a051a1b0b3a0b2a0a0b5b073b052a051a1b0b3a0b2a03270b073b3a072a0a370a0b5b0a5b052a051a1b5b2a5ba75) = box30328_7_gram98_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x92a6321043b831b771b0b370b31031b7b073b3a071a5a672a372a072a051a1b071b072a072b571a5b073b052a051a1b0b3a0b2a0a0b5b073b052a051a1b0b3a0b2a03270b073b3a072a0a370a0b5b0a5b052a051a1b5b2a5ba75 box30328_7_gram98_run0_eq (box30328_7_gram98_run32_eq)

private def box30328_7_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram98_run32 0 0 0 7 (99572289266459) false).map Grid.toRows)
private def box30328_7_gram98_left : Option (Grid 12) := box30328_7_gram98_leftRows.map Grid.ofRows
private theorem box30328_7_gram98_left_eq : splitChild? row30328Orientation.signs box30328_7_gram98_run32 0 0 0 7 (99572289266459) false = box30328_7_gram98_left := by decide +kernel

private def box30328_7_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram98_run32 0 0 0 7 (99572289266459) true).map Grid.toRows)
private def box30328_7_gram98_right : Option (Grid 12) := box30328_7_gram98_rightRows.map Grid.ofRows
private theorem box30328_7_gram98_right_eq : splitChild? row30328Orientation.signs box30328_7_gram98_run32 0 0 0 7 (99572289266459) true = box30328_7_gram98_right := by decide +kernel

private def box30328_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram98_left.bind (run row30328Orientation.signs 32 0x61a991767685619491846583865397a298729172817261728732a632653264a963b882b69276865397a2a43265b0b2a072a086ba63b892a64296a853a253a3726372a0726072a6b072a086ba64a953b792a6a853a25365a2a672a372a0726072a432a6b071b072a0ba70b3704210321053b74296a8b5b073a372a072607272a0b3703170))).map Grid.toRows)
private def box30328_7_gram99_run0 : Option (Grid 12) := box30328_7_gram99_run0Rows.map Grid.ofRows
private theorem box30328_7_gram99_run0_eq : (box30328_7_gram98_left.bind (run row30328Orientation.signs 32 0x61a991767685619491846583865397a298729172817261728732a632653264a963b882b69276865397a2a43265b0b2a072a086ba63b892a64296a853a253a3726372a0726072a6b072a086ba64a953b792a6a853a25365a2a672a372a0726072a432a6b071b072a0ba70b3704210321053b74296a8b5b073a372a072607272a0b3703170)) = box30328_7_gram99_run0 := by decide +kernel

private def box30328_7_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram99_run0.bind (run row30328Orientation.signs 32 0x61a991767685619491846583865397a298729172817261728732a632653264a963b882b69276865397a2a43265b0b2a072a086ba63b892a64296a853a253a3726372a072))).map Grid.toRows)
private def box30328_7_gram99_run32 : Option (Grid 12) := box30328_7_gram99_run32Rows.map Grid.ofRows
private theorem box30328_7_gram99_run32_eq : (box30328_7_gram99_run0.bind (run row30328Orientation.signs 32 0x61a991767685619491846583865397a298729172817261728732a632653264a963b882b69276865397a2a43265b0b2a072a086ba63b892a64296a853a253a3726372a072)) = box30328_7_gram99_run32 := by decide +kernel

private def box30328_7_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram99_run32.bind (run row30328Orientation.signs 2 0x61a99176))).map Grid.toRows)
private def box30328_7_gram99_run64 : Option (Grid 12) := box30328_7_gram99_run64Rows.map Grid.ofRows
private theorem box30328_7_gram99_run64_eq : (box30328_7_gram99_run32.bind (run row30328Orientation.signs 2 0x61a99176)) = box30328_7_gram99_run64 := by decide +kernel

private theorem box30328_7_gram99_run : box30328_7_gram98_left.bind (run row30328Orientation.signs 66 0x61a991767685619491846583865397a298729172817261728732a632653264a963b882b69276865397a2a43265b0b2a072a086ba63b892a64296a853a253a3726372a0726072a6b072a086ba64a953b792a6a853a25365a2a672a372a0726072a432a6b071b072a0ba70b3704210321053b74296a8b5b073a372a072607272a0b3703170) = box30328_7_gram99_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x61a991767685619491846583865397a298729172817261728732a632653264a963b882b69276865397a2a43265b0b2a072a086ba63b892a64296a853a253a3726372a0726072a6b072a086ba64a953b792a6a853a25365a2a672a372a0726072a432a6b071b072a0ba70b3704210321053b74296a8b5b073a372a072607272a0b3703170 box30328_7_gram99_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x61a991767685619491846583865397a298729172817261728732a632653264a963b882b69276865397a2a43265b0b2a072a086ba63b892a64296a853a253a3726372a072 box30328_7_gram99_run32_eq (box30328_7_gram99_run64_eq))

def box30328_7_gram99 : Tree 12 := .close 66 0x61a991767685619491846583865397a298729172817261728732a632653264a963b882b69276865397a2a43265b0b2a072a086ba63b892a64296a853a253a3726372a0726072a6b072a086ba64a953b792a6a853a25365a2a672a372a0726072a432a6b071b072a0ba70b3704210321053b74296a8b5b073a372a072607272a0b3703170
private theorem box30328_7_gram99_checked : box30328_7_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram98_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram99_run (by decide +kernel)

private def box30328_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram98_right.bind (run row30328Orientation.signs 32 0x7063605263b86583865365b086a063b8a853a3726372a072607286a072a0a853a25365a2a672a372a0726072a6b072a03210a8b753b787b3b0738073a072607272a0b37031707230))).map Grid.toRows)
private def box30328_7_gram100_run0 : Option (Grid 12) := box30328_7_gram100_run0Rows.map Grid.ofRows
private theorem box30328_7_gram100_run0_eq : (box30328_7_gram98_right.bind (run row30328Orientation.signs 32 0x7063605263b86583865365b086a063b8a853a3726372a072607286a072a0a853a25365a2a672a372a0726072a6b072a03210a8b753b787b3b0738073a072607272a0b37031707230)) = box30328_7_gram100_run0 := by decide +kernel

private def box30328_7_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram100_run0.bind (run row30328Orientation.signs 4 0x7063605263b86583))).map Grid.toRows)
private def box30328_7_gram100_run32 : Option (Grid 12) := box30328_7_gram100_run32Rows.map Grid.ofRows
private theorem box30328_7_gram100_run32_eq : (box30328_7_gram100_run0.bind (run row30328Orientation.signs 4 0x7063605263b86583)) = box30328_7_gram100_run32 := by decide +kernel

private theorem box30328_7_gram100_run : box30328_7_gram98_right.bind (run row30328Orientation.signs 36 0x7063605263b86583865365b086a063b8a853a3726372a072607286a072a0a853a25365a2a672a372a0726072a6b072a03210a8b753b787b3b0738073a072607272a0b37031707230) = box30328_7_gram100_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x7063605263b86583865365b086a063b8a853a3726372a072607286a072a0a853a25365a2a672a372a0726072a6b072a03210a8b753b787b3b0738073a072607272a0b37031707230 box30328_7_gram100_run0_eq (box30328_7_gram100_run32_eq)

def box30328_7_gram100 : Tree 12 := .close 36 0x7063605263b86583865365b086a063b8a853a3726372a072607286a072a0a853a25365a2a672a372a0726072a6b072a03210a8b753b787b3b0738073a072607272a0b37031707230
private theorem box30328_7_gram100_checked : box30328_7_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram98_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram100_run (by decide +kernel)

def box30328_7_gram98 : Tree 12 := .split 45 0x92a6321043b831b771b0b370b31031b7b073b3a071a5a672a372a072a051a1b071b072a072b571a5b073b052a051a1b0b3a0b2a0a0b5b073b052a051a1b0b3a0b2a03270b073b3a072a0a370a0b5b0a5b052a051a1b5b2a5ba75 0 7 (99572289266459) box30328_7_gram99 box30328_7_gram100
private theorem box30328_7_gram98_checked : box30328_7_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram97_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram98_run box30328_7_gram98_left_eq box30328_7_gram98_right_eq box30328_7_gram99_checked box30328_7_gram100_checked

private def box30328_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram97_right.bind (run row30328Orientation.signs 32 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a0532063b882b687a380a38673a853a2538253a672a3726372a072607272a032a063b8a8b787b365a38673827380738753a253a3726372a072a6b072a0b3705320321053b787b3b073a072607272a0b3703170b31031b772b571a5b073a072b052a051a1b071b0b3a0b2a072b5b073a372a072b052b271a051a1b071b0b3a072a0327072b5b073b3a2a372a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram101_run0 : Option (Grid 12) := box30328_7_gram101_run0Rows.map Grid.ofRows
private theorem box30328_7_gram101_run0_eq : (box30328_7_gram97_right.bind (run row30328Orientation.signs 32 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a0532063b882b687a380a38673a853a2538253a672a3726372a072607272a032a063b8a8b787b365a38673827380738753a253a3726372a072a6b072a0b3705320321053b787b3b073a072607272a0b3703170b31031b772b571a5b073a072b052a051a1b071b0b3a0b2a072b5b073a372a072b052b271a051a1b071b0b3a072a0327072b5b073b3a2a372a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75)) = box30328_7_gram101_run0 := by decide +kernel

private def box30328_7_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram101_run0.bind (run row30328Orientation.signs 32 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a0532063b882b687a380a38673a853a2538253a672a3726372a072607272a032a063b8a8b787b365a38673827380738753a253a3726372a072a6b072a0b3705320321053b787b3b073a072607272a0b3703170b31031b772b571a5b073a072b052a051a1b071b0))).map Grid.toRows)
private def box30328_7_gram101_run32 : Option (Grid 12) := box30328_7_gram101_run32Rows.map Grid.ofRows
private theorem box30328_7_gram101_run32_eq : (box30328_7_gram101_run0.bind (run row30328Orientation.signs 32 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a0532063b882b687a380a38673a853a2538253a672a3726372a072607272a032a063b8a8b787b365a38673827380738753a253a3726372a072a6b072a0b3705320321053b787b3b073a072607272a0b3703170b31031b772b571a5b073a072b052a051a1b071b0)) = box30328_7_gram101_run32 := by decide +kernel

private def box30328_7_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram101_run32.bind (run row30328Orientation.signs 32 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a0532063b882b687a380a38673a853a2538253a672a3726372a072607272a032a063b8a8b787b3))).map Grid.toRows)
private def box30328_7_gram101_run64 : Option (Grid 12) := box30328_7_gram101_run64Rows.map Grid.ofRows
private theorem box30328_7_gram101_run64_eq : (box30328_7_gram101_run32.bind (run row30328Orientation.signs 32 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a0532063b882b687a380a38673a853a2538253a672a3726372a072607272a032a063b8a8b787b3)) = box30328_7_gram101_run64 := by decide +kernel

private def box30328_7_gram101_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram101_run64.bind (run row30328Orientation.signs 3 0x207672b56085))).map Grid.toRows)
private def box30328_7_gram101_run96 : Option (Grid 12) := box30328_7_gram101_run96Rows.map Grid.ofRows
private theorem box30328_7_gram101_run96_eq : (box30328_7_gram101_run64.bind (run row30328Orientation.signs 3 0x207672b56085)) = box30328_7_gram101_run96 := by decide +kernel

private theorem box30328_7_gram101_run : box30328_7_gram97_right.bind (run row30328Orientation.signs 99 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a0532063b882b687a380a38673a853a2538253a672a3726372a072607272a032a063b8a8b787b365a38673827380738753a253a3726372a072a6b072a0b3705320321053b787b3b073a072607272a0b3703170b31031b772b571a5b073a072b052a051a1b071b0b3a0b2a072b5b073a372a072b052b271a051a1b071b0b3a072a0327072b5b073b3a2a372a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75) = box30328_7_gram101_run96 :=
  run_from_eq row30328Orientation.signs 32 67 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a0532063b882b687a380a38673a853a2538253a672a3726372a072607272a032a063b8a8b787b365a38673827380738753a253a3726372a072a6b072a0b3705320321053b787b3b073a072607272a0b3703170b31031b772b571a5b073a072b052a051a1b071b0b3a0b2a072b5b073a372a072b052b271a051a1b071b0b3a072a0327072b5b073b3a2a372a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75 box30328_7_gram101_run0_eq (run_from_eq row30328Orientation.signs 32 35 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a0532063b882b687a380a38673a853a2538253a672a3726372a072607272a032a063b8a8b787b365a38673827380738753a253a3726372a072a6b072a0b3705320321053b787b3b073a072607272a0b3703170b31031b772b571a5b073a072b052a051a1b071b0 box30328_7_gram101_run32_eq (run_from_eq row30328Orientation.signs 32 3 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a0532063b882b687a380a38673a853a2538253a672a3726372a072607272a032a063b8a8b787b3 box30328_7_gram101_run64_eq (box30328_7_gram101_run96_eq)))

def box30328_7_gram101 : Tree 12 := .close 99 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a0532063b882b687a380a38673a853a2538253a672a3726372a072607272a032a063b8a8b787b365a38673827380738753a253a3726372a072a6b072a0b3705320321053b787b3b073a072607272a0b3703170b31031b772b571a5b073a072b052a051a1b071b0b3a0b2a072b5b073a372a072b052b271a051a1b071b0b3a072a0327072b5b073b3a2a372a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75
private theorem box30328_7_gram101_checked : box30328_7_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram97_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram101_run (by decide +kernel)

def box30328_7_gram97 : Tree 12 := .split 8 0x72a0a07272a0a07272a0a07272a07230 5 7 (-182710436419843) box30328_7_gram98 box30328_7_gram101
private theorem box30328_7_gram97_checked : box30328_7_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram93_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram97_run box30328_7_gram97_left_eq box30328_7_gram97_right_eq box30328_7_gram98_checked box30328_7_gram101_checked

def box30328_7_gram93 : Tree 12 := .split 5 0x3120b0524251a0512150 0 7 (87828585099816) box30328_7_gram94 box30328_7_gram97
theorem box30328_7_gram93_checked : box30328_7_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram92_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram93_run box30328_7_gram93_left_eq box30328_7_gram93_right_eq box30328_7_gram94_checked box30328_7_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
