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
private def box30328_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram96_left.bind (run row30328Orientation.signs 4 0x31204210a0512150))).map Grid.toRows)
private def box30328_9_gram97_run0 : Option (Grid 12) := box30328_9_gram97_run0Rows.map Grid.ofRows
private theorem box30328_9_gram97_run0_eq : (box30328_9_gram96_left.bind (run row30328Orientation.signs 4 0x31204210a0512150)) = box30328_9_gram97_run0 := by decide +kernel

private theorem box30328_9_gram97_run : box30328_9_gram96_left.bind (run row30328Orientation.signs 4 0x31204210a0512150) = box30328_9_gram97_run0 :=
  box30328_9_gram97_run0_eq

private def box30328_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram97_run0 0 0 0 7 (88640651402743) false).map Grid.toRows)
private def box30328_9_gram97_left : Option (Grid 12) := box30328_9_gram97_leftRows.map Grid.ofRows
private theorem box30328_9_gram97_left_eq : splitChild? row30328Orientation.signs box30328_9_gram97_run0 0 0 0 7 (88640651402743) false = box30328_9_gram97_left := by decide +kernel

private def box30328_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram97_run0 0 0 0 7 (88640651402743) true).map Grid.toRows)
private def box30328_9_gram97_right : Option (Grid 12) := box30328_9_gram97_rightRows.map Grid.ofRows
private theorem box30328_9_gram97_right_eq : splitChild? row30328Orientation.signs box30328_9_gram97_run0 0 0 0 7 (88640651402743) true = box30328_9_gram97_right := by decide +kernel

private theorem box30328_9_gram98_run : box30328_9_gram97_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram97_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram97_left

private def box30328_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram97_left 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram98_left : Option (Grid 12) := box30328_9_gram98_leftRows.map Grid.ofRows
private theorem box30328_9_gram98_left_eq : splitChild? row30328Orientation.signs box30328_9_gram97_left 0 0 5 7 (-183278791363246) false = box30328_9_gram98_left := by decide +kernel

private def box30328_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram97_left 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram98_right : Option (Grid 12) := box30328_9_gram98_rightRows.map Grid.ofRows
private theorem box30328_9_gram98_right_eq : splitChild? row30328Orientation.signs box30328_9_gram97_left 0 0 5 7 (-183278791363246) true = box30328_9_gram98_right := by decide +kernel

private def box30328_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram98_left.bind (run row30328Orientation.signs 32 0x71969176918497a29872917281726172873232a061a992b682b68653a25397a2a37263729172a1b071b0b9a0321086ba53b792a6a85397a290a2a372a6b065b0b2a072a032a0b370317053b731b792a6a8b5a672a372a0726072b071a6b071b0b3a072a032a0ba7090a772b571a5a0726072b052b271b071a05171b0a370a120721071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram99_run0 : Option (Grid 12) := box30328_9_gram99_run0Rows.map Grid.ofRows
private theorem box30328_9_gram99_run0_eq : (box30328_9_gram98_left.bind (run row30328Orientation.signs 32 0x71969176918497a29872917281726172873232a061a992b682b68653a25397a2a37263729172a1b071b0b9a0321086ba53b792a6a85397a290a2a372a6b065b0b2a072a032a0b370317053b731b792a6a8b5a672a372a0726072b071a6b071b0b3a072a032a0ba7090a772b571a5a0726072b052b271b071a05171b0a370a120721071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_9_gram99_run0 := by decide +kernel

private def box30328_9_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram99_run0.bind (run row30328Orientation.signs 32 0x71969176918497a29872917281726172873232a061a992b682b68653a25397a2a37263729172a1b071b0b9a0321086ba53b792a6a85397a290a2a372a6b065b0b2a072a032a0b370317053b731b792a6a8b5a672))).map Grid.toRows)
private def box30328_9_gram99_run32 : Option (Grid 12) := box30328_9_gram99_run32Rows.map Grid.ofRows
private theorem box30328_9_gram99_run32_eq : (box30328_9_gram99_run0.bind (run row30328Orientation.signs 32 0x71969176918497a29872917281726172873232a061a992b682b68653a25397a2a37263729172a1b071b0b9a0321086ba53b792a6a85397a290a2a372a6b065b0b2a072a032a0b370317053b731b792a6a8b5a672)) = box30328_9_gram99_run32 := by decide +kernel

private def box30328_9_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram99_run32.bind (run row30328Orientation.signs 10 0x71969176918497a29872917281726172873232a0))).map Grid.toRows)
private def box30328_9_gram99_run64 : Option (Grid 12) := box30328_9_gram99_run64Rows.map Grid.ofRows
private theorem box30328_9_gram99_run64_eq : (box30328_9_gram99_run32.bind (run row30328Orientation.signs 10 0x71969176918497a29872917281726172873232a0)) = box30328_9_gram99_run64 := by decide +kernel

private theorem box30328_9_gram99_run : box30328_9_gram98_left.bind (run row30328Orientation.signs 74 0x71969176918497a29872917281726172873232a061a992b682b68653a25397a2a37263729172a1b071b0b9a0321086ba53b792a6a85397a290a2a372a6b065b0b2a072a032a0b370317053b731b792a6a8b5a672a372a0726072b071a6b071b0b3a072a032a0ba7090a772b571a5a0726072b052b271b071a05171b0a370a120721071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_9_gram99_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x71969176918497a29872917281726172873232a061a992b682b68653a25397a2a37263729172a1b071b0b9a0321086ba53b792a6a85397a290a2a372a6b065b0b2a072a032a0b370317053b731b792a6a8b5a672a372a0726072b071a6b071b0b3a072a032a0ba7090a772b571a5a0726072b052b271b071a05171b0a370a120721071a5b0a5a072b052a05172b5a1b5b2a5ba75 box30328_9_gram99_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x71969176918497a29872917281726172873232a061a992b682b68653a25397a2a37263729172a1b071b0b9a0321086ba53b792a6a85397a290a2a372a6b065b0b2a072a032a0b370317053b731b792a6a8b5a672 box30328_9_gram99_run32_eq (box30328_9_gram99_run64_eq))

def box30328_9_gram99 : Tree 12 := .close 74 0x71969176918497a29872917281726172873232a061a992b682b68653a25397a2a37263729172a1b071b0b9a0321086ba53b792a6a85397a290a2a372a6b065b0b2a072a032a0b370317053b731b792a6a8b5a672a372a0726072b071a6b071b0b3a072a032a0ba7090a772b571a5a0726072b052b271b071a05171b0a370a120721071a5b0a5a072b052a05172b5a1b5b2a5ba75
private theorem box30328_9_gram99_checked : box30328_9_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram98_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram99_run (by decide +kernel)

private def box30328_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram98_right.bind (run row30328Orientation.signs 23 0xa075a0725071a051705171b0a270b1707210b0a772b571a5a172b052b271a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_9_gram100_run0 : Option (Grid 12) := box30328_9_gram100_run0Rows.map Grid.ofRows
private theorem box30328_9_gram100_run0_eq : (box30328_9_gram98_right.bind (run row30328Orientation.signs 23 0xa075a0725071a051705171b0a270b1707210b0a772b571a5a172b052b271a0517120721072b5a1b5b2a571a5ba75)) = box30328_9_gram100_run0 := by decide +kernel

private theorem box30328_9_gram100_run : box30328_9_gram98_right.bind (run row30328Orientation.signs 23 0xa075a0725071a051705171b0a270b1707210b0a772b571a5a172b052b271a0517120721072b5a1b5b2a571a5ba75) = box30328_9_gram100_run0 :=
  box30328_9_gram100_run0_eq

def box30328_9_gram100 : Tree 12 := .close 23 0xa075a0725071a051705171b0a270b1707210b0a772b571a5a172b052b271a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_9_gram100_checked : box30328_9_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram98_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram100_run (by decide +kernel)

def box30328_9_gram98 : Tree 12 := .split 0 0x0 5 7 (-183278791363246) box30328_9_gram99 box30328_9_gram100
private theorem box30328_9_gram98_checked : box30328_9_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram97_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram98_run box30328_9_gram98_left_eq box30328_9_gram98_right_eq box30328_9_gram99_checked box30328_9_gram100_checked

private def box30328_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram97_right.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07230))).map Grid.toRows)
private def box30328_9_gram101_run0 : Option (Grid 12) := box30328_9_gram101_run0Rows.map Grid.ofRows
private theorem box30328_9_gram101_run0_eq : (box30328_9_gram97_right.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07230)) = box30328_9_gram101_run0 := by decide +kernel

private theorem box30328_9_gram101_run : box30328_9_gram97_right.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07230) = box30328_9_gram101_run0 :=
  box30328_9_gram101_run0_eq

private def box30328_9_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram101_run0 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram101_left : Option (Grid 12) := box30328_9_gram101_leftRows.map Grid.ofRows
private theorem box30328_9_gram101_left_eq : splitChild? row30328Orientation.signs box30328_9_gram101_run0 0 0 5 7 (-183278791363246) false = box30328_9_gram101_left := by decide +kernel

private def box30328_9_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram101_run0 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram101_right : Option (Grid 12) := box30328_9_gram101_rightRows.map Grid.ofRows
private theorem box30328_9_gram101_right_eq : splitChild? row30328Orientation.signs box30328_9_gram101_run0 0 0 5 7 (-183278791363246) true = box30328_9_gram101_right := by decide +kernel

private def box30328_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram101_left.bind (run row30328Orientation.signs 32 0x43b871b0b37031b7b07371b0b3a0a37274b172a0321031b771a5b073a051a1b071b0b3a072b5a0b571a5b073a372b052b3a0b2a072a0327072b5a0b5b073b052a051a1b0b3a0b2a072a0a370a0b5b073b052a051a1b0b3a0b2a0a370b052a051a1b0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram102_run0 : Option (Grid 12) := box30328_9_gram102_run0Rows.map Grid.ofRows
private theorem box30328_9_gram102_run0_eq : (box30328_9_gram101_left.bind (run row30328Orientation.signs 32 0x43b871b0b37031b7b07371b0b3a0a37274b172a0321031b771a5b073a051a1b071b0b3a072b5a0b571a5b073a372b052b3a0b2a072a0327072b5a0b5b073b052a051a1b0b3a0b2a072a0a370a0b5b073b052a051a1b0b3a0b2a0a370b052a051a1b0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_9_gram102_run0 := by decide +kernel

private def box30328_9_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram102_run0.bind (run row30328Orientation.signs 29 0x43b871b0b37031b7b07371b0b3a0a37274b172a0321031b771a5b073a051a1b071b0b3a072b5a0b571a5b073a372b052b3a0b2a072a0327072b5))).map Grid.toRows)
private def box30328_9_gram102_run32 : Option (Grid 12) := box30328_9_gram102_run32Rows.map Grid.ofRows
private theorem box30328_9_gram102_run32_eq : (box30328_9_gram102_run0.bind (run row30328Orientation.signs 29 0x43b871b0b37031b7b07371b0b3a0a37274b172a0321031b771a5b073a051a1b071b0b3a072b5a0b571a5b073a372b052b3a0b2a072a0327072b5)) = box30328_9_gram102_run32 := by decide +kernel

private theorem box30328_9_gram102_run : box30328_9_gram101_left.bind (run row30328Orientation.signs 61 0x43b871b0b37031b7b07371b0b3a0a37274b172a0321031b771a5b073a051a1b071b0b3a072b5a0b571a5b073a372b052b3a0b2a072a0327072b5a0b5b073b052a051a1b0b3a0b2a072a0a370a0b5b073b052a051a1b0b3a0b2a0a370b052a051a1b0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_9_gram102_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x43b871b0b37031b7b07371b0b3a0a37274b172a0321031b771a5b073a051a1b071b0b3a072b5a0b571a5b073a372b052b3a0b2a072a0327072b5a0b5b073b052a051a1b0b3a0b2a072a0a370a0b5b073b052a051a1b0b3a0b2a0a370b052a051a1b0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75 box30328_9_gram102_run0_eq (box30328_9_gram102_run32_eq)

private def box30328_9_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram102_run32 0 0 0 7 (100340092529786) false).map Grid.toRows)
private def box30328_9_gram102_left : Option (Grid 12) := box30328_9_gram102_leftRows.map Grid.ofRows
private theorem box30328_9_gram102_left_eq : splitChild? row30328Orientation.signs box30328_9_gram102_run32 0 0 0 7 (100340092529786) false = box30328_9_gram102_left := by decide +kernel

private def box30328_9_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram102_run32 0 0 0 7 (100340092529786) true).map Grid.toRows)
private def box30328_9_gram102_right : Option (Grid 12) := box30328_9_gram102_rightRows.map Grid.ofRows
private theorem box30328_9_gram102_right_eq : splitChild? row30328Orientation.signs box30328_9_gram102_run32 0 0 0 7 (100340092529786) true = box30328_9_gram102_right := by decide +kernel

private def box30328_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram102_left.bind (run row30328Orientation.signs 32 0x64a9429643a2a4324031421064a9429643a2a432403164a9429643a2a43264a94296a43264a992a64296a432a6b064a94296a372a0726072a43272a064a94296a43264a992a64296a43264a94296a372a432a6b064a992a64296a253a672a372a0726072a432a6b072a0ba7053b792a64296a253a372a0726072a6b072a0b370321053b792a6b073a672a072607272a0b3703170))).map Grid.toRows)
private def box30328_9_gram103_run0 : Option (Grid 12) := box30328_9_gram103_run0Rows.map Grid.ofRows
private theorem box30328_9_gram103_run0_eq : (box30328_9_gram102_left.bind (run row30328Orientation.signs 32 0x64a9429643a2a4324031421064a9429643a2a432403164a9429643a2a43264a94296a43264a992a64296a432a6b064a94296a372a0726072a43272a064a94296a43264a992a64296a43264a94296a372a432a6b064a992a64296a253a672a372a0726072a432a6b072a0ba7053b792a64296a253a372a0726072a6b072a0b370321053b792a6b073a672a072607272a0b3703170)) = box30328_9_gram103_run0 := by decide +kernel

private def box30328_9_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram103_run0.bind (run row30328Orientation.signs 32 0x64a9429643a2a4324031421064a9429643a2a432403164a9429643a2a43264a94296a43264a992a64296a432a6b064a94296a372a0726072a43272a064a94296a43264a992a64296a43264a94296a372a432a6b0))).map Grid.toRows)
private def box30328_9_gram103_run32 : Option (Grid 12) := box30328_9_gram103_run32Rows.map Grid.ofRows
private theorem box30328_9_gram103_run32_eq : (box30328_9_gram103_run0.bind (run row30328Orientation.signs 32 0x64a9429643a2a4324031421064a9429643a2a432403164a9429643a2a43264a94296a43264a992a64296a432a6b064a94296a372a0726072a43272a064a94296a43264a992a64296a43264a94296a372a432a6b0)) = box30328_9_gram103_run32 := by decide +kernel

private def box30328_9_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram103_run32.bind (run row30328Orientation.signs 10 0x64a9429643a2a4324031421064a9429643a2a432))).map Grid.toRows)
private def box30328_9_gram103_run64 : Option (Grid 12) := box30328_9_gram103_run64Rows.map Grid.ofRows
private theorem box30328_9_gram103_run64_eq : (box30328_9_gram103_run32.bind (run row30328Orientation.signs 10 0x64a9429643a2a4324031421064a9429643a2a432)) = box30328_9_gram103_run64 := by decide +kernel

private theorem box30328_9_gram103_run : box30328_9_gram102_left.bind (run row30328Orientation.signs 74 0x64a9429643a2a4324031421064a9429643a2a432403164a9429643a2a43264a94296a43264a992a64296a432a6b064a94296a372a0726072a43272a064a94296a43264a992a64296a43264a94296a372a432a6b064a992a64296a253a672a372a0726072a432a6b072a0ba7053b792a64296a253a372a0726072a6b072a0b370321053b792a6b073a672a072607272a0b3703170) = box30328_9_gram103_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x64a9429643a2a4324031421064a9429643a2a432403164a9429643a2a43264a94296a43264a992a64296a432a6b064a94296a372a0726072a43272a064a94296a43264a992a64296a43264a94296a372a432a6b064a992a64296a253a672a372a0726072a432a6b072a0ba7053b792a64296a253a372a0726072a6b072a0b370321053b792a6b073a672a072607272a0b3703170 box30328_9_gram103_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x64a9429643a2a4324031421064a9429643a2a432403164a9429643a2a43264a94296a43264a992a64296a432a6b064a94296a372a0726072a43272a064a94296a43264a992a64296a43264a94296a372a432a6b0 box30328_9_gram103_run32_eq (box30328_9_gram103_run64_eq))

private def box30328_9_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram103_run64 0 0 0 5 (123738974783873) false).map Grid.toRows)
private def box30328_9_gram103_left : Option (Grid 12) := box30328_9_gram103_leftRows.map Grid.ofRows
private theorem box30328_9_gram103_left_eq : splitChild? row30328Orientation.signs box30328_9_gram103_run64 0 0 0 5 (123738974783873) false = box30328_9_gram103_left := by decide +kernel

private def box30328_9_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram103_run64 0 0 0 5 (123738974783873) true).map Grid.toRows)
private def box30328_9_gram103_right : Option (Grid 12) := box30328_9_gram103_rightRows.map Grid.ofRows
private theorem box30328_9_gram103_right_eq : splitChild? row30328Orientation.signs box30328_9_gram103_run64 0 0 0 5 (123738974783873) true = box30328_9_gram103_right := by decide +kernel

private def box30328_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram103_left.bind (run row30328Orientation.signs 32 0x716474a2a47274627432423172a0743064a942a943b892a6b483a25343a2a672a372a072a43242314031a6b072a0ba70b37053203120421032104296a2536172b052a05121505320))).map Grid.toRows)
private def box30328_9_gram104_run0 : Option (Grid 12) := box30328_9_gram104_run0Rows.map Grid.ofRows
private theorem box30328_9_gram104_run0_eq : (box30328_9_gram103_left.bind (run row30328Orientation.signs 32 0x716474a2a47274627432423172a0743064a942a943b892a6b483a25343a2a672a372a072a43242314031a6b072a0ba70b37053203120421032104296a2536172b052a05121505320)) = box30328_9_gram104_run0 := by decide +kernel

private def box30328_9_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram104_run0.bind (run row30328Orientation.signs 4 0x716474a2a4727462))).map Grid.toRows)
private def box30328_9_gram104_run32 : Option (Grid 12) := box30328_9_gram104_run32Rows.map Grid.ofRows
private theorem box30328_9_gram104_run32_eq : (box30328_9_gram104_run0.bind (run row30328Orientation.signs 4 0x716474a2a4727462)) = box30328_9_gram104_run32 := by decide +kernel

private theorem box30328_9_gram104_run : box30328_9_gram103_left.bind (run row30328Orientation.signs 36 0x716474a2a47274627432423172a0743064a942a943b892a6b483a25343a2a672a372a072a43242314031a6b072a0ba70b37053203120421032104296a2536172b052a05121505320) = box30328_9_gram104_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x716474a2a47274627432423172a0743064a942a943b892a6b483a25343a2a672a372a072a43242314031a6b072a0ba70b37053203120421032104296a2536172b052a05121505320 box30328_9_gram104_run0_eq (box30328_9_gram104_run32_eq)

def box30328_9_gram104 : Tree 12 := .close 36 0x716474a2a47274627432423172a0743064a942a943b892a6b483a25343a2a672a372a072a43242314031a6b072a0ba70b37053203120421032104296a2536172b052a05121505320
private theorem box30328_9_gram104_checked : box30328_9_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram103_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram104_run (by decide +kernel)

private def box30328_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram103_right.bind (run row30328Orientation.signs 32 0x42a742b6b48343a26472a37274627432423164a943b84296b4837483a25343a2a372a4324231a6b0321064a943b853b792a6429687b3b483a25343a2a372a0726072a432a6b072a0ba70b37031204210321064a94296b052a432a05121504210))).map Grid.toRows)
private def box30328_9_gram105_run0 : Option (Grid 12) := box30328_9_gram105_run0Rows.map Grid.ofRows
private theorem box30328_9_gram105_run0_eq : (box30328_9_gram103_right.bind (run row30328Orientation.signs 32 0x42a742b6b48343a26472a37274627432423164a943b84296b4837483a25343a2a372a4324231a6b0321064a943b853b792a6429687b3b483a25343a2a372a0726072a432a6b072a0ba70b37031204210321064a94296b052a432a05121504210)) = box30328_9_gram105_run0 := by decide +kernel

private def box30328_9_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram105_run0.bind (run row30328Orientation.signs 16 0x42a742b6b48343a26472a37274627432423164a943b84296b4837483a25343a2))).map Grid.toRows)
private def box30328_9_gram105_run32 : Option (Grid 12) := box30328_9_gram105_run32Rows.map Grid.ofRows
private theorem box30328_9_gram105_run32_eq : (box30328_9_gram105_run0.bind (run row30328Orientation.signs 16 0x42a742b6b48343a26472a37274627432423164a943b84296b4837483a25343a2)) = box30328_9_gram105_run32 := by decide +kernel

private theorem box30328_9_gram105_run : box30328_9_gram103_right.bind (run row30328Orientation.signs 48 0x42a742b6b48343a26472a37274627432423164a943b84296b4837483a25343a2a372a4324231a6b0321064a943b853b792a6429687b3b483a25343a2a372a0726072a432a6b072a0ba70b37031204210321064a94296b052a432a05121504210) = box30328_9_gram105_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x42a742b6b48343a26472a37274627432423164a943b84296b4837483a25343a2a372a4324231a6b0321064a943b853b792a6429687b3b483a25343a2a372a0726072a432a6b072a0ba70b37031204210321064a94296b052a432a05121504210 box30328_9_gram105_run0_eq (box30328_9_gram105_run32_eq)

def box30328_9_gram105 : Tree 12 := .close 48 0x42a742b6b48343a26472a37274627432423164a943b84296b4837483a25343a2a372a4324231a6b0321064a943b853b792a6429687b3b483a25343a2a372a0726072a432a6b072a0ba70b37031204210321064a94296b052a432a05121504210
private theorem box30328_9_gram105_checked : box30328_9_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram103_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram105_run (by decide +kernel)

def box30328_9_gram103 : Tree 12 := .split 74 0x64a9429643a2a4324031421064a9429643a2a432403164a9429643a2a43264a94296a43264a992a64296a432a6b064a94296a372a0726072a43272a064a94296a43264a992a64296a43264a94296a372a432a6b064a992a64296a253a672a372a0726072a432a6b072a0ba7053b792a64296a253a372a0726072a6b072a0b370321053b792a6b073a672a072607272a0b3703170 0 5 (123738974783873) box30328_9_gram104 box30328_9_gram105
private theorem box30328_9_gram103_checked : box30328_9_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram102_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram103_run box30328_9_gram103_left_eq box30328_9_gram103_right_eq box30328_9_gram104_checked box30328_9_gram105_checked

private def box30328_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram102_right.bind (run row30328Orientation.signs 32 0x64a992a6429643a26572a372a432a6b065b064a94296a25343a2a372a0726072a43264a963b892a6429672b5a25343a2a372a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a992a6429672b5a072a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a9429672b56072a432b2a064a992a6429672b5a253a372a6b086a0b2a064a992a6a072a432a6b04296a853a2538253a672a372a072607253b792a672b587b365a2a6b0b2a0b37082303210b0738073a672a072607231707230))).map Grid.toRows)
private def box30328_9_gram106_run0 : Option (Grid 12) := box30328_9_gram106_run0Rows.map Grid.ofRows
private theorem box30328_9_gram106_run0_eq : (box30328_9_gram102_right.bind (run row30328Orientation.signs 32 0x64a992a6429643a26572a372a432a6b065b064a94296a25343a2a372a0726072a43264a963b892a6429672b5a25343a2a372a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a992a6429672b5a072a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a9429672b56072a432b2a064a992a6429672b5a253a372a6b086a0b2a064a992a6a072a432a6b04296a853a2538253a672a372a072607253b792a672b587b365a2a6b0b2a0b37082303210b0738073a672a072607231707230)) = box30328_9_gram106_run0 := by decide +kernel

private def box30328_9_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram106_run0.bind (run row30328Orientation.signs 32 0x64a992a6429643a26572a372a432a6b065b064a94296a25343a2a372a0726072a43264a963b892a6429672b5a25343a2a372a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a992a6429672b5a072a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a9429672b56072a432b2a064a992a6429672b5a253a372a6b0))).map Grid.toRows)
private def box30328_9_gram106_run32 : Option (Grid 12) := box30328_9_gram106_run32Rows.map Grid.ofRows
private theorem box30328_9_gram106_run32_eq : (box30328_9_gram106_run0.bind (run row30328Orientation.signs 32 0x64a992a6429643a26572a372a432a6b065b064a94296a25343a2a372a0726072a43264a963b892a6429672b5a25343a2a372a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a992a6429672b5a072a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a9429672b56072a432b2a064a992a6429672b5a253a372a6b0)) = box30328_9_gram106_run32 := by decide +kernel

private def box30328_9_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram106_run32.bind (run row30328Orientation.signs 32 0x64a992a6429643a26572a372a432a6b065b064a94296a25343a2a372a0726072a43264a963b892a6429672b5a25343a2a372a432a6b0b2a064a992a64296a253a672a372a0726072a432))).map Grid.toRows)
private def box30328_9_gram106_run64 : Option (Grid 12) := box30328_9_gram106_run64Rows.map Grid.ofRows
private theorem box30328_9_gram106_run64_eq : (box30328_9_gram106_run32.bind (run row30328Orientation.signs 32 0x64a992a6429643a26572a372a432a6b065b064a94296a25343a2a372a0726072a43264a963b892a6429672b5a25343a2a372a432a6b0b2a064a992a64296a253a672a372a0726072a432)) = box30328_9_gram106_run64 := by decide +kernel

private def box30328_9_gram106_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram106_run64.bind (run row30328Orientation.signs 5 0x64a992a6429643a26572))).map Grid.toRows)
private def box30328_9_gram106_run96 : Option (Grid 12) := box30328_9_gram106_run96Rows.map Grid.ofRows
private theorem box30328_9_gram106_run96_eq : (box30328_9_gram106_run64.bind (run row30328Orientation.signs 5 0x64a992a6429643a26572)) = box30328_9_gram106_run96 := by decide +kernel

private theorem box30328_9_gram106_run : box30328_9_gram102_right.bind (run row30328Orientation.signs 101 0x64a992a6429643a26572a372a432a6b065b064a94296a25343a2a372a0726072a43264a963b892a6429672b5a25343a2a372a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a992a6429672b5a072a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a9429672b56072a432b2a064a992a6429672b5a253a372a6b086a0b2a064a992a6a072a432a6b04296a853a2538253a672a372a072607253b792a672b587b365a2a6b0b2a0b37082303210b0738073a672a072607231707230) = box30328_9_gram106_run96 :=
  run_from_eq row30328Orientation.signs 32 69 0x64a992a6429643a26572a372a432a6b065b064a94296a25343a2a372a0726072a43264a963b892a6429672b5a25343a2a372a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a992a6429672b5a072a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a9429672b56072a432b2a064a992a6429672b5a253a372a6b086a0b2a064a992a6a072a432a6b04296a853a2538253a672a372a072607253b792a672b587b365a2a6b0b2a0b37082303210b0738073a672a072607231707230 box30328_9_gram106_run0_eq (run_from_eq row30328Orientation.signs 32 37 0x64a992a6429643a26572a372a432a6b065b064a94296a25343a2a372a0726072a43264a963b892a6429672b5a25343a2a372a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a992a6429672b5a072a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a9429672b56072a432b2a064a992a6429672b5a253a372a6b0 box30328_9_gram106_run32_eq (run_from_eq row30328Orientation.signs 32 5 0x64a992a6429643a26572a372a432a6b065b064a94296a25343a2a372a0726072a43264a963b892a6429672b5a25343a2a372a432a6b0b2a064a992a64296a253a672a372a0726072a432 box30328_9_gram106_run64_eq (box30328_9_gram106_run96_eq)))

private def box30328_9_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram106_run96 0 0 0 5 (123738974783873) false).map Grid.toRows)
private def box30328_9_gram106_left : Option (Grid 12) := box30328_9_gram106_leftRows.map Grid.ofRows
private theorem box30328_9_gram106_left_eq : splitChild? row30328Orientation.signs box30328_9_gram106_run96 0 0 0 5 (123738974783873) false = box30328_9_gram106_left := by decide +kernel

private def box30328_9_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram106_run96 0 0 0 5 (123738974783873) true).map Grid.toRows)
private def box30328_9_gram106_right : Option (Grid 12) := box30328_9_gram106_rightRows.map Grid.ofRows
private theorem box30328_9_gram106_right_eq : splitChild? row30328Orientation.signs box30328_9_gram106_run96 0 0 0 5 (123738974783873) true = box30328_9_gram106_right := by decide +kernel

private def box30328_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram106_left.bind (run row30328Orientation.signs 16 0x42a34263a25343826431423131204210321063b882b686536372617286502150))).map Grid.toRows)
private def box30328_9_gram107_run0 : Option (Grid 12) := box30328_9_gram107_run0Rows.map Grid.ofRows
private theorem box30328_9_gram107_run0_eq : (box30328_9_gram106_left.bind (run row30328Orientation.signs 16 0x42a34263a25343826431423131204210321063b882b686536372617286502150)) = box30328_9_gram107_run0 := by decide +kernel

private theorem box30328_9_gram107_run : box30328_9_gram106_left.bind (run row30328Orientation.signs 16 0x42a34263a25343826431423131204210321063b882b686536372617286502150) = box30328_9_gram107_run0 :=
  box30328_9_gram107_run0_eq

def box30328_9_gram107 : Tree 12 := .close 16 0x42a34263a25343826431423131204210321063b882b686536372617286502150
private theorem box30328_9_gram107_checked : box30328_9_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram106_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram107_run (by decide +kernel)

private def box30328_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram106_right.bind (run row30328Orientation.signs 32 0x6432436163416431423164a963b843b842b6b483865343a265726472a3726172a43263414231a6b065b072a064a963b843b853b74296b4838673a25343a26472a37263726172a07260728732a4324231a6b074b071b072a0b37031204210321064a963b882b692a642967483a25343a2a672a072b052a432a051405186502150))).map Grid.toRows)
private def box30328_9_gram108_run0 : Option (Grid 12) := box30328_9_gram108_run0Rows.map Grid.ofRows
private theorem box30328_9_gram108_run0_eq : (box30328_9_gram106_right.bind (run row30328Orientation.signs 32 0x6432436163416431423164a963b843b842b6b483865343a265726472a3726172a43263414231a6b065b072a064a963b843b853b74296b4838673a25343a26472a37263726172a07260728732a4324231a6b074b071b072a0b37031204210321064a963b882b692a642967483a25343a2a672a072b052a432a051405186502150)) = box30328_9_gram108_run0 := by decide +kernel

private def box30328_9_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram108_run0.bind (run row30328Orientation.signs 32 0x6432436163416431423164a963b843b842b6b483865343a265726472a3726172a43263414231a6b065b072a064a963b843b853b74296b4838673a25343a26472))).map Grid.toRows)
private def box30328_9_gram108_run32 : Option (Grid 12) := box30328_9_gram108_run32Rows.map Grid.ofRows
private theorem box30328_9_gram108_run32_eq : (box30328_9_gram108_run0.bind (run row30328Orientation.signs 32 0x6432436163416431423164a963b843b842b6b483865343a265726472a3726172a43263414231a6b065b072a064a963b843b853b74296b4838673a25343a26472)) = box30328_9_gram108_run32 := by decide +kernel

private theorem box30328_9_gram108_run : box30328_9_gram106_right.bind (run row30328Orientation.signs 64 0x6432436163416431423164a963b843b842b6b483865343a265726472a3726172a43263414231a6b065b072a064a963b843b853b74296b4838673a25343a26472a37263726172a07260728732a4324231a6b074b071b072a0b37031204210321064a963b882b692a642967483a25343a2a672a072b052a432a051405186502150) = box30328_9_gram108_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x6432436163416431423164a963b843b842b6b483865343a265726472a3726172a43263414231a6b065b072a064a963b843b853b74296b4838673a25343a26472a37263726172a07260728732a4324231a6b074b071b072a0b37031204210321064a963b882b692a642967483a25343a2a672a072b052a432a051405186502150 box30328_9_gram108_run0_eq (box30328_9_gram108_run32_eq)

def box30328_9_gram108 : Tree 12 := .close 64 0x6432436163416431423164a963b843b842b6b483865343a265726472a3726172a43263414231a6b065b072a064a963b843b853b74296b4838673a25343a26472a37263726172a07260728732a4324231a6b074b071b072a0b37031204210321064a963b882b692a642967483a25343a2a672a072b052a432a051405186502150
private theorem box30328_9_gram108_checked : box30328_9_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram106_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram108_run (by decide +kernel)

def box30328_9_gram106 : Tree 12 := .split 101 0x64a992a6429643a26572a372a432a6b065b064a94296a25343a2a372a0726072a43264a963b892a6429672b5a25343a2a372a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a992a6429672b5a072a432a6b0b2a064a992a64296a253a672a372a0726072a432a6b064a9429672b56072a432b2a064a992a6429672b5a253a372a6b086a0b2a064a992a6a072a432a6b04296a853a2538253a672a372a072607253b792a672b587b365a2a6b0b2a0b37082303210b0738073a672a072607231707230 0 5 (123738974783873) box30328_9_gram107 box30328_9_gram108
private theorem box30328_9_gram106_checked : box30328_9_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram102_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram106_run box30328_9_gram106_left_eq box30328_9_gram106_right_eq box30328_9_gram107_checked box30328_9_gram108_checked

def box30328_9_gram102 : Tree 12 := .split 61 0x43b871b0b37031b7b07371b0b3a0a37274b172a0321031b771a5b073a051a1b071b0b3a072b5a0b571a5b073a372b052b3a0b2a072a0327072b5a0b5b073b052a051a1b0b3a0b2a072a0a370a0b5b073b052a051a1b0b3a0b2a0a370b052a051a1b0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 7 (100340092529786) box30328_9_gram103 box30328_9_gram106
private theorem box30328_9_gram102_checked : box30328_9_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram101_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram102_run box30328_9_gram102_left_eq box30328_9_gram102_right_eq box30328_9_gram103_checked box30328_9_gram106_checked

private def box30328_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram101_right.bind (run row30328Orientation.signs 32 0x63b882b680a38673a853a25365a2a672a3726372a0726072873272a0a8b78753a2538253a372a07272a082305320321080738753a253a372a072b2a072a032a031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b3a072a03270b073b3a2a372a07272a03270a07272a0a072b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram109_run0 : Option (Grid 12) := box30328_9_gram109_run0Rows.map Grid.ofRows
private theorem box30328_9_gram109_run0_eq : (box30328_9_gram101_right.bind (run row30328Orientation.signs 32 0x63b882b680a38673a853a25365a2a672a3726372a0726072873272a0a8b78753a2538253a372a07272a082305320321080738753a253a372a072b2a072a032a031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b3a072a03270b073b3a2a372a07272a03270a07272a0a072b052a051712072b5a1b5b2a5ba75)) = box30328_9_gram109_run0 := by decide +kernel

private def box30328_9_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram109_run0.bind (run row30328Orientation.signs 32 0x63b882b680a38673a853a25365a2a672a3726372a0726072873272a0a8b78753a2538253a372a07272a082305320321080738753a253a372a072b2a072a032a031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5))).map Grid.toRows)
private def box30328_9_gram109_run32 : Option (Grid 12) := box30328_9_gram109_run32Rows.map Grid.ofRows
private theorem box30328_9_gram109_run32_eq : (box30328_9_gram109_run0.bind (run row30328Orientation.signs 32 0x63b882b680a38673a853a25365a2a672a3726372a0726072873272a0a8b78753a2538253a372a07272a082305320321080738753a253a372a072b2a072a032a031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5)) = box30328_9_gram109_run32 := by decide +kernel

private def box30328_9_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram109_run32.bind (run row30328Orientation.signs 32 0x63b882b680a38673a853a25365a2a672a3726372a0726072873272a0a8b78753a2538253a372a07272a082305320321080738753a253a372a072b2a072a032a031705320321053b731b7b073a372a072a051))).map Grid.toRows)
private def box30328_9_gram109_run64 : Option (Grid 12) := box30328_9_gram109_run64Rows.map Grid.ofRows
private theorem box30328_9_gram109_run64_eq : (box30328_9_gram109_run32.bind (run row30328Orientation.signs 32 0x63b882b680a38673a853a25365a2a672a3726372a0726072873272a0a8b78753a2538253a372a07272a082305320321080738753a253a372a072b2a072a032a031705320321053b731b7b073a372a072a051)) = box30328_9_gram109_run64 := by decide +kernel

private def box30328_9_gram109_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram109_run64.bind (run row30328Orientation.signs 9 0x63b882b680a38673a853a25365a2a672a372))).map Grid.toRows)
private def box30328_9_gram109_run96 : Option (Grid 12) := box30328_9_gram109_run96Rows.map Grid.ofRows
private theorem box30328_9_gram109_run96_eq : (box30328_9_gram109_run64.bind (run row30328Orientation.signs 9 0x63b882b680a38673a853a25365a2a672a372)) = box30328_9_gram109_run96 := by decide +kernel

private theorem box30328_9_gram109_run : box30328_9_gram101_right.bind (run row30328Orientation.signs 105 0x63b882b680a38673a853a25365a2a672a3726372a0726072873272a0a8b78753a2538253a372a07272a082305320321080738753a253a372a072b2a072a032a031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b3a072a03270b073b3a2a372a07272a03270a07272a0a072b052a051712072b5a1b5b2a5ba75) = box30328_9_gram109_run96 :=
  run_from_eq row30328Orientation.signs 32 73 0x63b882b680a38673a853a25365a2a672a3726372a0726072873272a0a8b78753a2538253a372a07272a082305320321080738753a253a372a072b2a072a032a031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b3a072a03270b073b3a2a372a07272a03270a07272a0a072b052a051712072b5a1b5b2a5ba75 box30328_9_gram109_run0_eq (run_from_eq row30328Orientation.signs 32 41 0x63b882b680a38673a853a25365a2a672a3726372a0726072873272a0a8b78753a2538253a372a07272a082305320321080738753a253a372a072b2a072a032a031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5 box30328_9_gram109_run32_eq (run_from_eq row30328Orientation.signs 32 9 0x63b882b680a38673a853a25365a2a672a3726372a0726072873272a0a8b78753a2538253a372a07272a082305320321080738753a253a372a072b2a072a032a031705320321053b731b7b073a372a072a051 box30328_9_gram109_run64_eq (box30328_9_gram109_run96_eq)))

private def box30328_9_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram109_run96 0 0 0 7 (100340092529786) false).map Grid.toRows)
private def box30328_9_gram109_left : Option (Grid 12) := box30328_9_gram109_leftRows.map Grid.ofRows
private theorem box30328_9_gram109_left_eq : splitChild? row30328Orientation.signs box30328_9_gram109_run96 0 0 0 7 (100340092529786) false = box30328_9_gram109_left := by decide +kernel

private def box30328_9_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram109_run96 0 0 0 7 (100340092529786) true).map Grid.toRows)
private def box30328_9_gram109_right : Option (Grid 12) := box30328_9_gram109_rightRows.map Grid.ofRows
private theorem box30328_9_gram109_right_eq : splitChild? row30328Orientation.signs box30328_9_gram109_run96 0 0 0 7 (100340092529786) true = box30328_9_gram109_right := by decide +kernel

private def box30328_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram109_left.bind (run row30328Orientation.signs 16 0xb086608580656583807386536572637260728762b07165b086a072a032a0a670))).map Grid.toRows)
private def box30328_9_gram110_run0 : Option (Grid 12) := box30328_9_gram110_run0Rows.map Grid.ofRows
private theorem box30328_9_gram110_run0_eq : (box30328_9_gram109_left.bind (run row30328Orientation.signs 16 0xb086608580656583807386536572637260728762b07165b086a072a032a0a670)) = box30328_9_gram110_run0 := by decide +kernel

private theorem box30328_9_gram110_run : box30328_9_gram109_left.bind (run row30328Orientation.signs 16 0xb086608580656583807386536572637260728762b07165b086a072a032a0a670) = box30328_9_gram110_run0 :=
  box30328_9_gram110_run0_eq

def box30328_9_gram110 : Tree 12 := .close 16 0xb086608580656583807386536572637260728762b07165b086a072a032a0a670
private theorem box30328_9_gram110_checked : box30328_9_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram109_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram110_run (by decide +kernel)

private def box30328_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram109_right.bind (run row30328Orientation.signs 7 0x80b6608565838073876265b086a0))).map Grid.toRows)
private def box30328_9_gram111_run0 : Option (Grid 12) := box30328_9_gram111_run0Rows.map Grid.ofRows
private theorem box30328_9_gram111_run0_eq : (box30328_9_gram109_right.bind (run row30328Orientation.signs 7 0x80b6608565838073876265b086a0)) = box30328_9_gram111_run0 := by decide +kernel

private theorem box30328_9_gram111_run : box30328_9_gram109_right.bind (run row30328Orientation.signs 7 0x80b6608565838073876265b086a0) = box30328_9_gram111_run0 :=
  box30328_9_gram111_run0_eq

def box30328_9_gram111 : Tree 12 := .close 7 0x80b6608565838073876265b086a0
private theorem box30328_9_gram111_checked : box30328_9_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram109_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram111_run (by decide +kernel)

def box30328_9_gram109 : Tree 12 := .split 105 0x63b882b680a38673a853a25365a2a672a3726372a0726072873272a0a8b78753a2538253a372a07272a082305320321080738753a253a372a072b2a072a032a031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b571a5b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b3a072a03270b073b3a2a372a07272a03270a07272a0a072b052a051712072b5a1b5b2a5ba75 0 7 (100340092529786) box30328_9_gram110 box30328_9_gram111
private theorem box30328_9_gram109_checked : box30328_9_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram101_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram109_run box30328_9_gram109_left_eq box30328_9_gram109_right_eq box30328_9_gram110_checked box30328_9_gram111_checked

def box30328_9_gram101 : Tree 12 := .split 6 0x72a0a07272a0a07272a07230 5 7 (-183278791363246) box30328_9_gram102 box30328_9_gram109
private theorem box30328_9_gram101_checked : box30328_9_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram97_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram101_run box30328_9_gram101_left_eq box30328_9_gram101_right_eq box30328_9_gram102_checked box30328_9_gram109_checked

def box30328_9_gram97 : Tree 12 := .split 4 0x31204210a0512150 0 7 (88640651402743) box30328_9_gram98 box30328_9_gram101
theorem box30328_9_gram97_checked : box30328_9_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram96_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram97_run box30328_9_gram97_left_eq box30328_9_gram97_right_eq box30328_9_gram98_checked box30328_9_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
