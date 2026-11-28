module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram96_right.bind (run row30328Orientation.signs 5 0xb0524251a05140512150))).map Grid.toRows)
private def box30328_9_gram112_run0 : Option (Grid 12) := box30328_9_gram112_run0Rows.map Grid.ofRows
private theorem box30328_9_gram112_run0_eq : (box30328_9_gram96_right.bind (run row30328Orientation.signs 5 0xb0524251a05140512150)) = box30328_9_gram112_run0 := by decide +kernel

private theorem box30328_9_gram112_run : box30328_9_gram96_right.bind (run row30328Orientation.signs 5 0xb0524251a05140512150) = box30328_9_gram112_run0 :=
  box30328_9_gram112_run0_eq

private def box30328_9_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram112_run0 0 0 0 7 (88640651402743) false).map Grid.toRows)
private def box30328_9_gram112_left : Option (Grid 12) := box30328_9_gram112_leftRows.map Grid.ofRows
private theorem box30328_9_gram112_left_eq : splitChild? row30328Orientation.signs box30328_9_gram112_run0 0 0 0 7 (88640651402743) false = box30328_9_gram112_left := by decide +kernel

private def box30328_9_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram112_run0 0 0 0 7 (88640651402743) true).map Grid.toRows)
private def box30328_9_gram112_right : Option (Grid 12) := box30328_9_gram112_rightRows.map Grid.ofRows
private theorem box30328_9_gram112_right_eq : splitChild? row30328Orientation.signs box30328_9_gram112_run0 0 0 0 7 (88640651402743) true = box30328_9_gram112_right := by decide +kernel

private theorem box30328_9_gram113_run : box30328_9_gram112_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram112_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram112_left

private def box30328_9_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram112_left 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram113_left : Option (Grid 12) := box30328_9_gram113_leftRows.map Grid.ofRows
private theorem box30328_9_gram113_left_eq : splitChild? row30328Orientation.signs box30328_9_gram112_left 0 0 5 7 (-183278791363246) false = box30328_9_gram113_left := by decide +kernel

private def box30328_9_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram112_left 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram113_right : Option (Grid 12) := box30328_9_gram113_rightRows.map Grid.ofRows
private theorem box30328_9_gram113_right_eq : splitChild? row30328Orientation.signs box30328_9_gram112_left 0 0 5 7 (-183278791363246) true = box30328_9_gram113_right := by decide +kernel

private def box30328_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram113_left.bind (run row30328Orientation.signs 32 0x64a9a43292a6429664a9a4324296a672a37232a064a9a372a432a6b072a032a0ba704296a372a0726072b052b2a072a032a0ba7043b853b792a6a672a372b071a051a6b0a1b071b072a032a0ba70b370a372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70317031b7a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a37072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram114_run0 : Option (Grid 12) := box30328_9_gram114_run0Rows.map Grid.ofRows
private theorem box30328_9_gram114_run0_eq : (box30328_9_gram113_left.bind (run row30328Orientation.signs 32 0x64a9a43292a6429664a9a4324296a672a37232a064a9a372a432a6b072a032a0ba704296a372a0726072b052b2a072a032a0ba7043b853b792a6a672a372b071a051a6b0a1b071b072a032a0ba70b370a372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70317031b7a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a37072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75)) = box30328_9_gram114_run0 := by decide +kernel

private def box30328_9_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram114_run0.bind (run row30328Orientation.signs 32 0x64a9a43292a6429664a9a4324296a672a37232a064a9a372a432a6b072a032a0ba704296a372a0726072b052b2a072a032a0ba7043b853b792a6a672a372b071a051a6b0a1b071b072a032a0ba70b370a372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70317031b7a372))).map Grid.toRows)
private def box30328_9_gram114_run32 : Option (Grid 12) := box30328_9_gram114_run32Rows.map Grid.ofRows
private theorem box30328_9_gram114_run32_eq : (box30328_9_gram114_run0.bind (run row30328Orientation.signs 32 0x64a9a43292a6429664a9a4324296a672a37232a064a9a372a432a6b072a032a0ba704296a372a0726072b052b2a072a032a0ba7043b853b792a6a672a372b071a051a6b0a1b071b072a032a0ba70b370a372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70317031b7a372)) = box30328_9_gram114_run32 := by decide +kernel

private def box30328_9_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram114_run32.bind (run row30328Orientation.signs 24 0x64a9a43292a6429664a9a4324296a672a37232a064a9a372a432a6b072a032a0ba704296a372a0726072b052b2a072a0))).map Grid.toRows)
private def box30328_9_gram114_run64 : Option (Grid 12) := box30328_9_gram114_run64Rows.map Grid.ofRows
private theorem box30328_9_gram114_run64_eq : (box30328_9_gram114_run32.bind (run row30328Orientation.signs 24 0x64a9a43292a6429664a9a4324296a672a37232a064a9a372a432a6b072a032a0ba704296a372a0726072b052b2a072a0)) = box30328_9_gram114_run64 := by decide +kernel

private theorem box30328_9_gram114_run : box30328_9_gram113_left.bind (run row30328Orientation.signs 88 0x64a9a43292a6429664a9a4324296a672a37232a064a9a372a432a6b072a032a0ba704296a372a0726072b052b2a072a032a0ba7043b853b792a6a672a372b071a051a6b0a1b071b072a032a0ba70b370a372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70317031b7a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a37072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75) = box30328_9_gram114_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x64a9a43292a6429664a9a4324296a672a37232a064a9a372a432a6b072a032a0ba704296a372a0726072b052b2a072a032a0ba7043b853b792a6a672a372b071a051a6b0a1b071b072a032a0ba70b370a372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70317031b7a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a37072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75 box30328_9_gram114_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x64a9a43292a6429664a9a4324296a672a37232a064a9a372a432a6b072a032a0ba704296a372a0726072b052b2a072a032a0ba7043b853b792a6a672a372b071a051a6b0a1b071b072a032a0ba70b370a372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70317031b7a372 box30328_9_gram114_run32_eq (box30328_9_gram114_run64_eq))

private def box30328_9_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram114_run64 0 0 0 5 (147137857037959) false).map Grid.toRows)
private def box30328_9_gram114_left : Option (Grid 12) := box30328_9_gram114_leftRows.map Grid.ofRows
private theorem box30328_9_gram114_left_eq : splitChild? row30328Orientation.signs box30328_9_gram114_run64 0 0 0 5 (147137857037959) false = box30328_9_gram114_left := by decide +kernel

private def box30328_9_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram114_run64 0 0 0 5 (147137857037959) true).map Grid.toRows)
private def box30328_9_gram114_right : Option (Grid 12) := box30328_9_gram114_rightRows.map Grid.ofRows
private theorem box30328_9_gram114_right_eq : splitChild? row30328Orientation.signs box30328_9_gram114_run64 0 0 0 5 (147137857037959) true = box30328_9_gram114_right := by decide +kernel

private def box30328_9_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram114_left.bind (run row30328Orientation.signs 32 0x645065406410541064a961a940a6a496917697a260a2a67264726172607274b142a14261a64165b0a1b072a0a460b150741064a961a992b6a0b5b0a5a253a672a372a172917261726072a432a6b071b0b9a097a072a032a0ba70ba50421090a7429690a2a372b052a05132a021505310))).map Grid.toRows)
private def box30328_9_gram115_run0 : Option (Grid 12) := box30328_9_gram115_run0Rows.map Grid.ofRows
private theorem box30328_9_gram115_run0_eq : (box30328_9_gram114_left.bind (run row30328Orientation.signs 32 0x645065406410541064a961a940a6a496917697a260a2a67264726172607274b142a14261a64165b0a1b072a0a460b150741064a961a992b6a0b5b0a5a253a672a372a172917261726072a432a6b071b0b9a097a072a032a0ba70ba50421090a7429690a2a372b052a05132a021505310)) = box30328_9_gram115_run0 := by decide +kernel

private def box30328_9_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram115_run0.bind (run row30328Orientation.signs 24 0x645065406410541064a961a940a6a496917697a260a2a67264726172607274b142a14261a64165b0a1b072a0a460b150))).map Grid.toRows)
private def box30328_9_gram115_run32 : Option (Grid 12) := box30328_9_gram115_run32Rows.map Grid.ofRows
private theorem box30328_9_gram115_run32_eq : (box30328_9_gram115_run0.bind (run row30328Orientation.signs 24 0x645065406410541064a961a940a6a496917697a260a2a67264726172607274b142a14261a64165b0a1b072a0a460b150)) = box30328_9_gram115_run32 := by decide +kernel

private theorem box30328_9_gram115_run : box30328_9_gram114_left.bind (run row30328Orientation.signs 56 0x645065406410541064a961a940a6a496917697a260a2a67264726172607274b142a14261a64165b0a1b072a0a460b150741064a961a992b6a0b5b0a5a253a672a372a172917261726072a432a6b071b0b9a097a072a032a0ba70ba50421090a7429690a2a372b052a05132a021505310) = box30328_9_gram115_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x645065406410541064a961a940a6a496917697a260a2a67264726172607274b142a14261a64165b0a1b072a0a460b150741064a961a992b6a0b5b0a5a253a672a372a172917261726072a432a6b071b0b9a097a072a032a0ba70ba50421090a7429690a2a372b052a05132a021505310 box30328_9_gram115_run0_eq (box30328_9_gram115_run32_eq)

def box30328_9_gram115 : Tree 12 := .close 56 0x645065406410541064a961a940a6a496917697a260a2a67264726172607274b142a14261a64165b0a1b072a0a460b150741064a961a992b6a0b5b0a5a253a672a372a172917261726072a432a6b071b0b9a097a072a032a0ba70ba50421090a7429690a2a372b052a05132a021505310
private theorem box30328_9_gram115_checked : box30328_9_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram114_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram115_run (by decide +kernel)

private def box30328_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram114_right.bind (run row30328Orientation.signs 32 0x42a34263645353824382653254a142a132a0a46064a942a963b882b69276a0b58653a253825365b297a2a3726372a1726072a432a6b071b086a0b2a072a032a0ba70421063b84296a0b5b0a5867382738073a8538753a2536372b052a051405121505310))).map Grid.toRows)
private def box30328_9_gram116_run0 : Option (Grid 12) := box30328_9_gram116_run0Rows.map Grid.ofRows
private theorem box30328_9_gram116_run0_eq : (box30328_9_gram114_right.bind (run row30328Orientation.signs 32 0x42a34263645353824382653254a142a132a0a46064a942a963b882b69276a0b58653a253825365b297a2a3726372a1726072a432a6b071b086a0b2a072a032a0ba70421063b84296a0b5b0a5867382738073a8538753a2536372b052a051405121505310)) = box30328_9_gram116_run0 := by decide +kernel

private def box30328_9_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram116_run0.bind (run row30328Orientation.signs 18 0x42a34263645353824382653254a142a132a0a46064a942a963b882b69276a0b58653a253))).map Grid.toRows)
private def box30328_9_gram116_run32 : Option (Grid 12) := box30328_9_gram116_run32Rows.map Grid.ofRows
private theorem box30328_9_gram116_run32_eq : (box30328_9_gram116_run0.bind (run row30328Orientation.signs 18 0x42a34263645353824382653254a142a132a0a46064a942a963b882b69276a0b58653a253)) = box30328_9_gram116_run32 := by decide +kernel

private theorem box30328_9_gram116_run : box30328_9_gram114_right.bind (run row30328Orientation.signs 50 0x42a34263645353824382653254a142a132a0a46064a942a963b882b69276a0b58653a253825365b297a2a3726372a1726072a432a6b071b086a0b2a072a032a0ba70421063b84296a0b5b0a5867382738073a8538753a2536372b052a051405121505310) = box30328_9_gram116_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x42a34263645353824382653254a142a132a0a46064a942a963b882b69276a0b58653a253825365b297a2a3726372a1726072a432a6b071b086a0b2a072a032a0ba70421063b84296a0b5b0a5867382738073a8538753a2536372b052a051405121505310 box30328_9_gram116_run0_eq (box30328_9_gram116_run32_eq)

def box30328_9_gram116 : Tree 12 := .close 50 0x42a34263645353824382653254a142a132a0a46064a942a963b882b69276a0b58653a253825365b297a2a3726372a1726072a432a6b071b086a0b2a072a032a0ba70421063b84296a0b5b0a5867382738073a8538753a2536372b052a051405121505310
private theorem box30328_9_gram116_checked : box30328_9_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram114_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram116_run (by decide +kernel)

def box30328_9_gram114 : Tree 12 := .split 88 0x64a9a43292a6429664a9a4324296a672a37232a064a9a372a432a6b072a032a0ba704296a372a0726072b052b2a072a032a0ba7043b853b792a6a672a372b071a051a6b0a1b071b072a032a0ba70b370a372a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba70317031b7a372a072b052b271b071a051a1b071b0b3a072a032a0ba70a37072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75 0 5 (147137857037959) box30328_9_gram115 box30328_9_gram116
private theorem box30328_9_gram114_checked : box30328_9_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram114_run box30328_9_gram114_left_eq box30328_9_gram114_right_eq box30328_9_gram115_checked box30328_9_gram116_checked

private def box30328_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram113_right.bind (run row30328Orientation.signs 32 0x327672b56385b265658386536572637276b072a032a0a270531053b731b786b56572a372a0726072b052b071a051a1b071b065a0b3a0b2a072a032a0ba70a670a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a072b571a5b0a5a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_9_gram117_run0 : Option (Grid 12) := box30328_9_gram117_run0Rows.map Grid.ofRows
private theorem box30328_9_gram117_run0_eq : (box30328_9_gram113_right.bind (run row30328Orientation.signs 32 0x327672b56385b265658386536572637276b072a032a0a270531053b731b786b56572a372a0726072b052b071a051a1b071b065a0b3a0b2a072a032a0ba70a670a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a072b571a5b0a5a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_9_gram117_run0 := by decide +kernel

private def box30328_9_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram117_run0.bind (run row30328Orientation.signs 29 0x327672b56385b265658386536572637276b072a032a0a270531053b731b786b56572a372a0726072b052b071a051a1b071b065a0b3a0b2a072a0))).map Grid.toRows)
private def box30328_9_gram117_run32 : Option (Grid 12) := box30328_9_gram117_run32Rows.map Grid.ofRows
private theorem box30328_9_gram117_run32_eq : (box30328_9_gram117_run0.bind (run row30328Orientation.signs 29 0x327672b56385b265658386536572637276b072a032a0a270531053b731b786b56572a372a0726072b052b071a051a1b071b065a0b3a0b2a072a0)) = box30328_9_gram117_run32 := by decide +kernel

private theorem box30328_9_gram117_run : box30328_9_gram113_right.bind (run row30328Orientation.signs 61 0x327672b56385b265658386536572637276b072a032a0a270531053b731b786b56572a372a0726072b052b071a051a1b071b065a0b3a0b2a072a032a0ba70a670a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a072b571a5b0a5a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_9_gram117_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x327672b56385b265658386536572637276b072a032a0a270531053b731b786b56572a372a0726072b052b071a051a1b071b065a0b3a0b2a072a032a0ba70a670a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a072b571a5b0a5a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_9_gram117_run0_eq (box30328_9_gram117_run32_eq)

def box30328_9_gram117 : Tree 12 := .close 61 0x327672b56385b265658386536572637276b072a032a0a270531053b731b786b56572a372a0726072b052b071a051a1b071b065a0b3a0b2a072a032a0ba70a670a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a072b571a5b0a5a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_9_gram117_checked : box30328_9_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram113_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram117_run (by decide +kernel)

def box30328_9_gram113 : Tree 12 := .split 0 0x0 5 7 (-183278791363246) box30328_9_gram114 box30328_9_gram117
private theorem box30328_9_gram113_checked : box30328_9_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram112_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram113_run box30328_9_gram113_left_eq box30328_9_gram113_right_eq box30328_9_gram114_checked box30328_9_gram117_checked

private theorem box30328_9_gram118_run : box30328_9_gram112_right.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram112_right :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram112_right

private def box30328_9_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram112_right 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram118_left : Option (Grid 12) := box30328_9_gram118_leftRows.map Grid.ofRows
private theorem box30328_9_gram118_left_eq : splitChild? row30328Orientation.signs box30328_9_gram112_right 0 0 5 7 (-183278791363246) false = box30328_9_gram118_left := by decide +kernel

private def box30328_9_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram112_right 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram118_right : Option (Grid 12) := box30328_9_gram118_rightRows.map Grid.ofRows
private theorem box30328_9_gram118_right_eq : splitChild? row30328Orientation.signs box30328_9_gram112_right 0 0 5 7 (-183278791363246) true = box30328_9_gram118_right := by decide +kernel

private def box30328_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram118_left.bind (run row30328Orientation.signs 10 0xb2a0a1b0a370b052a051a1b5a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_9_gram119_run0 : Option (Grid 12) := box30328_9_gram119_run0Rows.map Grid.ofRows
private theorem box30328_9_gram119_run0_eq : (box30328_9_gram118_left.bind (run row30328Orientation.signs 10 0xb2a0a1b0a370b052a051a1b5a0b5b2a5b0a5ba75)) = box30328_9_gram119_run0 := by decide +kernel

private theorem box30328_9_gram119_run : box30328_9_gram118_left.bind (run row30328Orientation.signs 10 0xb2a0a1b0a370b052a051a1b5a0b5b2a5b0a5ba75) = box30328_9_gram119_run0 :=
  box30328_9_gram119_run0_eq

private def box30328_9_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram119_run0 0 0 0 5 (147137857037959) false).map Grid.toRows)
private def box30328_9_gram119_left : Option (Grid 12) := box30328_9_gram119_leftRows.map Grid.ofRows
private theorem box30328_9_gram119_left_eq : splitChild? row30328Orientation.signs box30328_9_gram119_run0 0 0 0 5 (147137857037959) false = box30328_9_gram119_left := by decide +kernel

private def box30328_9_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram119_run0 0 0 0 5 (147137857037959) true).map Grid.toRows)
private def box30328_9_gram119_right : Option (Grid 12) := box30328_9_gram119_rightRows.map Grid.ofRows
private theorem box30328_9_gram119_right_eq : splitChild? row30328Orientation.signs box30328_9_gram119_run0 0 0 0 5 (147137857037959) true = box30328_9_gram119_right := by decide +kernel

private def box30328_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram119_left.bind (run row30328Orientation.signs 15 0xb3a032a0a37232a0a37272b571a5a1b072a0a0b5b0a5b052a05132a02150))).map Grid.toRows)
private def box30328_9_gram120_run0 : Option (Grid 12) := box30328_9_gram120_run0Rows.map Grid.ofRows
private theorem box30328_9_gram120_run0_eq : (box30328_9_gram119_left.bind (run row30328Orientation.signs 15 0xb3a032a0a37232a0a37272b571a5a1b072a0a0b5b0a5b052a05132a02150)) = box30328_9_gram120_run0 := by decide +kernel

private theorem box30328_9_gram120_run : box30328_9_gram119_left.bind (run row30328Orientation.signs 15 0xb3a032a0a37232a0a37272b571a5a1b072a0a0b5b0a5b052a05132a02150) = box30328_9_gram120_run0 :=
  box30328_9_gram120_run0_eq

private def box30328_9_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram120_run0 0 0 0 7 (100340092529786) false).map Grid.toRows)
private def box30328_9_gram120_left : Option (Grid 12) := box30328_9_gram120_leftRows.map Grid.ofRows
private theorem box30328_9_gram120_left_eq : splitChild? row30328Orientation.signs box30328_9_gram120_run0 0 0 0 7 (100340092529786) false = box30328_9_gram120_left := by decide +kernel

private def box30328_9_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram120_run0 0 0 0 7 (100340092529786) true).map Grid.toRows)
private def box30328_9_gram120_right : Option (Grid 12) := box30328_9_gram120_rightRows.map Grid.ofRows
private theorem box30328_9_gram120_right_eq : splitChild? row30328Orientation.signs box30328_9_gram120_run0 0 0 0 7 (100340092529786) true = box30328_9_gram120_right := by decide +kernel

private def box30328_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram120_left.bind (run row30328Orientation.signs 32 0x805282b68073865363728762653272a032a063b882b6a253825386708230321087b380738753a3726372b37031505310321053b7b073607272a0b37031703120))).map Grid.toRows)
private def box30328_9_gram121_run0 : Option (Grid 12) := box30328_9_gram121_run0Rows.map Grid.ofRows
private theorem box30328_9_gram121_run0_eq : (box30328_9_gram120_left.bind (run row30328Orientation.signs 32 0x805282b68073865363728762653272a032a063b882b6a253825386708230321087b380738753a3726372b37031505310321053b7b073607272a0b37031703120)) = box30328_9_gram121_run0 := by decide +kernel

private theorem box30328_9_gram121_run : box30328_9_gram120_left.bind (run row30328Orientation.signs 32 0x805282b68073865363728762653272a032a063b882b6a253825386708230321087b380738753a3726372b37031505310321053b7b073607272a0b37031703120) = box30328_9_gram121_run0 :=
  box30328_9_gram121_run0_eq

def box30328_9_gram121 : Tree 12 := .close 32 0x805282b68073865363728762653272a032a063b882b6a253825386708230321087b380738753a3726372b37031505310321053b7b073607272a0b37031703120
private theorem box30328_9_gram121_checked : box30328_9_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram120_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram121_run (by decide +kernel)

private def box30328_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram120_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram122_run0 : Option (Grid 12) := box30328_9_gram122_run0Rows.map Grid.ofRows
private theorem box30328_9_gram122_run0_eq : (box30328_9_gram120_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram122_run0 := by decide +kernel

private theorem box30328_9_gram122_run : box30328_9_gram120_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram122_run0 :=
  box30328_9_gram122_run0_eq

def box30328_9_gram122 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram122_checked : box30328_9_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram120_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram122_run (by decide +kernel)

def box30328_9_gram120 : Tree 12 := .split 15 0xb3a032a0a37232a0a37272b571a5a1b072a0a0b5b0a5b052a05132a02150 0 7 (100340092529786) box30328_9_gram121 box30328_9_gram122
private theorem box30328_9_gram120_checked : box30328_9_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram119_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram120_run box30328_9_gram120_left_eq box30328_9_gram120_right_eq box30328_9_gram121_checked box30328_9_gram122_checked

private def box30328_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram119_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram123_run0 : Option (Grid 12) := box30328_9_gram123_run0Rows.map Grid.ofRows
private theorem box30328_9_gram123_run0_eq : (box30328_9_gram119_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram123_run0 := by decide +kernel

private theorem box30328_9_gram123_run : box30328_9_gram119_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram123_run0 :=
  box30328_9_gram123_run0_eq

def box30328_9_gram123 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram123_checked : box30328_9_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram119_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram123_run (by decide +kernel)

def box30328_9_gram119 : Tree 12 := .split 10 0xb2a0a1b0a370b052a051a1b5a0b5b2a5b0a5ba75 0 5 (147137857037959) box30328_9_gram120 box30328_9_gram123
private theorem box30328_9_gram119_checked : box30328_9_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram118_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram119_run box30328_9_gram119_left_eq box30328_9_gram119_right_eq box30328_9_gram120_checked box30328_9_gram123_checked

private def box30328_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram118_right.bind (run row30328Orientation.signs 32 0x53b7a372b052a051a1b0b2a032a0b3703170b073a3723172a072b052a051a1b071b0b3a0b2a072a032a0a372a07272a0327072b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram124_run0 : Option (Grid 12) := box30328_9_gram124_run0Rows.map Grid.ofRows
private theorem box30328_9_gram124_run0_eq : (box30328_9_gram118_right.bind (run row30328Orientation.signs 32 0x53b7a372b052a051a1b0b2a032a0b3703170b073a3723172a072b052a051a1b071b0b3a0b2a072a032a0a372a07272a0327072b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_9_gram124_run0 := by decide +kernel

private def box30328_9_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram124_run0.bind (run row30328Orientation.signs 14 0x53b7a372b052a051a1b0b2a032a0b3703170b073a3723172a072b052))).map Grid.toRows)
private def box30328_9_gram124_run32 : Option (Grid 12) := box30328_9_gram124_run32Rows.map Grid.ofRows
private theorem box30328_9_gram124_run32_eq : (box30328_9_gram124_run0.bind (run row30328Orientation.signs 14 0x53b7a372b052a051a1b0b2a032a0b3703170b073a3723172a072b052)) = box30328_9_gram124_run32 := by decide +kernel

private theorem box30328_9_gram124_run : box30328_9_gram118_right.bind (run row30328Orientation.signs 46 0x53b7a372b052a051a1b0b2a032a0b3703170b073a3723172a072b052a051a1b071b0b3a0b2a072a032a0a372a07272a0327072b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_9_gram124_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x53b7a372b052a051a1b0b2a032a0b3703170b073a3723172a072b052a051a1b071b0b3a0b2a072a032a0a372a07272a0327072b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_9_gram124_run0_eq (box30328_9_gram124_run32_eq)

private def box30328_9_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram124_run32 0 0 0 5 (147137857037959) false).map Grid.toRows)
private def box30328_9_gram124_left : Option (Grid 12) := box30328_9_gram124_leftRows.map Grid.ofRows
private theorem box30328_9_gram124_left_eq : splitChild? row30328Orientation.signs box30328_9_gram124_run32 0 0 0 5 (147137857037959) false = box30328_9_gram124_left := by decide +kernel

private def box30328_9_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram124_run32 0 0 0 5 (147137857037959) true).map Grid.toRows)
private def box30328_9_gram124_right : Option (Grid 12) := box30328_9_gram124_rightRows.map Grid.ofRows
private theorem box30328_9_gram124_right_eq : splitChild? row30328Orientation.signs box30328_9_gram124_run32 0 0 0 5 (147137857037959) true = box30328_9_gram124_right := by decide +kernel

private def box30328_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram124_left.bind (run row30328Orientation.signs 32 0x716474a2647261727462a4327432423132a064a942a943b8b48374a243a2a072a43242a9a253a372a432b3a072a032a042a992a6a253a432a6b032a04296a253a672a37272a032a064a992a6a0726072a432a6b072a032a04296a253a372a072607272a032a064a992a6a253a672a372a072a432a6b072a032a04296a253a372a072607272a032a092a6a253a672a372a072a6b05310321043b8607272a0b37031204210b052a0512150))).map Grid.toRows)
private def box30328_9_gram125_run0 : Option (Grid 12) := box30328_9_gram125_run0Rows.map Grid.ofRows
private theorem box30328_9_gram125_run0_eq : (box30328_9_gram124_left.bind (run row30328Orientation.signs 32 0x716474a2647261727462a4327432423132a064a942a943b8b48374a243a2a072a43242a9a253a372a432b3a072a032a042a992a6a253a432a6b032a04296a253a672a37272a032a064a992a6a0726072a432a6b072a032a04296a253a372a072607272a032a064a992a6a253a672a372a072a432a6b072a032a04296a253a372a072607272a032a092a6a253a672a372a072a6b05310321043b8607272a0b37031204210b052a0512150)) = box30328_9_gram125_run0 := by decide +kernel

private def box30328_9_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram125_run0.bind (run row30328Orientation.signs 32 0x716474a2647261727462a4327432423132a064a942a943b8b48374a243a2a072a43242a9a253a372a432b3a072a032a042a992a6a253a432a6b032a04296a253a672a37272a032a064a992a6a0726072a432a6b072a032a04296a253a372a072607272a032a064a992a6))).map Grid.toRows)
private def box30328_9_gram125_run32 : Option (Grid 12) := box30328_9_gram125_run32Rows.map Grid.ofRows
private theorem box30328_9_gram125_run32_eq : (box30328_9_gram125_run0.bind (run row30328Orientation.signs 32 0x716474a2647261727462a4327432423132a064a942a943b8b48374a243a2a072a43242a9a253a372a432b3a072a032a042a992a6a253a432a6b032a04296a253a672a37272a032a064a992a6a0726072a432a6b072a032a04296a253a372a072607272a032a064a992a6)) = box30328_9_gram125_run32 := by decide +kernel

private def box30328_9_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram125_run32.bind (run row30328Orientation.signs 21 0x716474a2647261727462a4327432423132a064a942a943b8b48374a243a2a072a43242a9a253a372a432))).map Grid.toRows)
private def box30328_9_gram125_run64 : Option (Grid 12) := box30328_9_gram125_run64Rows.map Grid.ofRows
private theorem box30328_9_gram125_run64_eq : (box30328_9_gram125_run32.bind (run row30328Orientation.signs 21 0x716474a2647261727462a4327432423132a064a942a943b8b48374a243a2a072a43242a9a253a372a432)) = box30328_9_gram125_run64 := by decide +kernel

private theorem box30328_9_gram125_run : box30328_9_gram124_left.bind (run row30328Orientation.signs 85 0x716474a2647261727462a4327432423132a064a942a943b8b48374a243a2a072a43242a9a253a372a432b3a072a032a042a992a6a253a432a6b032a04296a253a672a37272a032a064a992a6a0726072a432a6b072a032a04296a253a372a072607272a032a064a992a6a253a672a372a072a432a6b072a032a04296a253a372a072607272a032a092a6a253a672a372a072a6b05310321043b8607272a0b37031204210b052a0512150) = box30328_9_gram125_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x716474a2647261727462a4327432423132a064a942a943b8b48374a243a2a072a43242a9a253a372a432b3a072a032a042a992a6a253a432a6b032a04296a253a672a37272a032a064a992a6a0726072a432a6b072a032a04296a253a372a072607272a032a064a992a6a253a672a372a072a432a6b072a032a04296a253a372a072607272a032a092a6a253a672a372a072a6b05310321043b8607272a0b37031204210b052a0512150 box30328_9_gram125_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x716474a2647261727462a4327432423132a064a942a943b8b48374a243a2a072a43242a9a253a372a432b3a072a032a042a992a6a253a432a6b032a04296a253a672a37272a032a064a992a6a0726072a432a6b072a032a04296a253a372a072607272a032a064a992a6 box30328_9_gram125_run32_eq (box30328_9_gram125_run64_eq))

def box30328_9_gram125 : Tree 12 := .close 85 0x716474a2647261727462a4327432423132a064a942a943b8b48374a243a2a072a43242a9a253a372a432b3a072a032a042a992a6a253a432a6b032a04296a253a672a37272a032a064a992a6a0726072a432a6b072a032a04296a253a372a072607272a032a064a992a6a253a672a372a072a432a6b072a032a04296a253a372a072607272a032a092a6a253a672a372a072a6b05310321043b8607272a0b37031204210b052a0512150
private theorem box30328_9_gram125_checked : box30328_9_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram124_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram125_run (by decide +kernel)

private def box30328_9_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram124_right.bind (run row30328Orientation.signs 32 0x852082b68073865387626532657163b882b6825386a032a0823053b7a0b5a853a253a672a372637261726072b052a051a1b071b0b2a072a032a0b370a8b753b7a0b5b0a580738753a372b052b271a051a1b071b072a032a0b37021505310))).map Grid.toRows)
private def box30328_9_gram126_run0 : Option (Grid 12) := box30328_9_gram126_run0Rows.map Grid.ofRows
private theorem box30328_9_gram126_run0_eq : (box30328_9_gram124_right.bind (run row30328Orientation.signs 32 0x852082b68073865387626532657163b882b6825386a032a0823053b7a0b5a853a253a672a372637261726072b052a051a1b071b0b2a072a032a0b370a8b753b7a0b5b0a580738753a372b052b271a051a1b071b072a032a0b37021505310)) = box30328_9_gram126_run0 := by decide +kernel

private def box30328_9_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram126_run0.bind (run row30328Orientation.signs 15 0x852082b68073865387626532657163b882b6825386a032a0823053b7a0b5))).map Grid.toRows)
private def box30328_9_gram126_run32 : Option (Grid 12) := box30328_9_gram126_run32Rows.map Grid.ofRows
private theorem box30328_9_gram126_run32_eq : (box30328_9_gram126_run0.bind (run row30328Orientation.signs 15 0x852082b68073865387626532657163b882b6825386a032a0823053b7a0b5)) = box30328_9_gram126_run32 := by decide +kernel

private theorem box30328_9_gram126_run : box30328_9_gram124_right.bind (run row30328Orientation.signs 47 0x852082b68073865387626532657163b882b6825386a032a0823053b7a0b5a853a253a672a372637261726072b052a051a1b071b0b2a072a032a0b370a8b753b7a0b5b0a580738753a372b052b271a051a1b071b072a032a0b37021505310) = box30328_9_gram126_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x852082b68073865387626532657163b882b6825386a032a0823053b7a0b5a853a253a672a372637261726072b052a051a1b071b0b2a072a032a0b370a8b753b7a0b5b0a580738753a372b052b271a051a1b071b072a032a0b37021505310 box30328_9_gram126_run0_eq (box30328_9_gram126_run32_eq)

def box30328_9_gram126 : Tree 12 := .close 47 0x852082b68073865387626532657163b882b6825386a032a0823053b7a0b5a853a253a672a372637261726072b052a051a1b071b0b2a072a032a0b370a8b753b7a0b5b0a580738753a372b052b271a051a1b071b072a032a0b37021505310
private theorem box30328_9_gram126_checked : box30328_9_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram124_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram126_run (by decide +kernel)

def box30328_9_gram124 : Tree 12 := .split 46 0x53b7a372b052a051a1b0b2a032a0b3703170b073a3723172a072b052a051a1b071b0b3a0b2a072a032a0a372a07272a0327072b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (147137857037959) box30328_9_gram125 box30328_9_gram126
private theorem box30328_9_gram124_checked : box30328_9_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram118_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram124_run box30328_9_gram124_left_eq box30328_9_gram124_right_eq box30328_9_gram125_checked box30328_9_gram126_checked

def box30328_9_gram118 : Tree 12 := .split 0 0x0 5 7 (-183278791363246) box30328_9_gram119 box30328_9_gram124
private theorem box30328_9_gram118_checked : box30328_9_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram112_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram118_run box30328_9_gram118_left_eq box30328_9_gram118_right_eq box30328_9_gram119_checked box30328_9_gram124_checked

def box30328_9_gram112 : Tree 12 := .split 5 0xb0524251a05140512150 0 7 (88640651402743) box30328_9_gram113 box30328_9_gram118
theorem box30328_9_gram112_checked : box30328_9_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram96_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram112_run box30328_9_gram112_left_eq box30328_9_gram112_right_eq box30328_9_gram113_checked box30328_9_gram118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
