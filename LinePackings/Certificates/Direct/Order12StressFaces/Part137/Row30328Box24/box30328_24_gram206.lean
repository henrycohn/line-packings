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
private def box30328_24_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram188_right.bind (run row30328Orientation.signs 32 0x317053b731b7b3a0ba70a372a0726072b071a05171b072a032a0a37072b571a5a172a072b052b271b071a05171b072a0a1203120b0a772b571a5a072b052b271a05171b072a0a12072b5a072b052b27171b072a0b0a771a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram206_run0 : Option (Grid 12) := box30328_24_gram206_run0Rows.map Grid.ofRows
private theorem box30328_24_gram206_run0_eq : (box30328_24_gram188_right.bind (run row30328Orientation.signs 32 0x317053b731b7b3a0ba70a372a0726072b071a05171b072a032a0a37072b571a5a172a072b052b271b071a05171b072a0a1203120b0a772b571a5a072b052b271a05171b072a0a12072b5a072b052b27171b072a0b0a771a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75)) = box30328_24_gram206_run0 := by decide +kernel

private def box30328_24_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram206_run0.bind (run row30328Orientation.signs 22 0x317053b731b7b3a0ba70a372a0726072b071a05171b072a032a0a37072b571a5a172a072b052b271b071a051))).map Grid.toRows)
private def box30328_24_gram206_run32 : Option (Grid 12) := box30328_24_gram206_run32Rows.map Grid.ofRows
private theorem box30328_24_gram206_run32_eq : (box30328_24_gram206_run0.bind (run row30328Orientation.signs 22 0x317053b731b7b3a0ba70a372a0726072b071a05171b072a032a0a37072b571a5a172a072b052b271b071a051)) = box30328_24_gram206_run32 := by decide +kernel

private theorem box30328_24_gram206_run : box30328_24_gram188_right.bind (run row30328Orientation.signs 54 0x317053b731b7b3a0ba70a372a0726072b071a05171b072a032a0a37072b571a5a172a072b052b271b071a05171b072a0a1203120b0a772b571a5a072b052b271a05171b072a0a12072b5a072b052b27171b072a0b0a771a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75) = box30328_24_gram206_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x317053b731b7b3a0ba70a372a0726072b071a05171b072a032a0a37072b571a5a172a072b052b271b071a05171b072a0a1203120b0a772b571a5a072b052b271a05171b072a0a12072b5a072b052b27171b072a0b0a771a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75 box30328_24_gram206_run0_eq (box30328_24_gram206_run32_eq)

private def box30328_24_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram206_run32 0 0 0 5 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram206_left : Option (Grid 12) := box30328_24_gram206_leftRows.map Grid.ofRows
private theorem box30328_24_gram206_left_eq : splitChild? row30328Orientation.signs box30328_24_gram206_run32 0 0 0 5 (128860601135484) false = box30328_24_gram206_left := by decide +kernel

private def box30328_24_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram206_run32 0 0 0 5 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram206_right : Option (Grid 12) := box30328_24_gram206_rightRows.map Grid.ofRows
private theorem box30328_24_gram206_right_eq : splitChild? row30328Orientation.signs box30328_24_gram206_run32 0 0 0 5 (128860601135484) true = box30328_24_gram206_right := by decide +kernel

private def box30328_24_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram206_left.bind (run row30328Orientation.signs 32 0x61a99184987291726172876281528732a63276328130a12063b882b680b692a68653825397a26052a6b065b063b892a6658386738273a253a672a3726372a0726072b071a6b0ba7053207120721032108765b052a05165b0a1502150))).map Grid.toRows)
private def box30328_24_gram207_run0 : Option (Grid 12) := box30328_24_gram207_run0Rows.map Grid.ofRows
private theorem box30328_24_gram207_run0_eq : (box30328_24_gram206_left.bind (run row30328Orientation.signs 32 0x61a99184987291726172876281528732a63276328130a12063b882b680b692a68653825397a26052a6b065b063b892a6658386738273a253a672a3726372a0726072b071a6b0ba7053207120721032108765b052a05165b0a1502150)) = box30328_24_gram207_run0 := by decide +kernel

private def box30328_24_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram207_run0.bind (run row30328Orientation.signs 14 0x61a99184987291726172876281528732a63276328130a12063b882b6))).map Grid.toRows)
private def box30328_24_gram207_run32 : Option (Grid 12) := box30328_24_gram207_run32Rows.map Grid.ofRows
private theorem box30328_24_gram207_run32_eq : (box30328_24_gram207_run0.bind (run row30328Orientation.signs 14 0x61a99184987291726172876281528732a63276328130a12063b882b6)) = box30328_24_gram207_run32 := by decide +kernel

private theorem box30328_24_gram207_run : box30328_24_gram206_left.bind (run row30328Orientation.signs 46 0x61a99184987291726172876281528732a63276328130a12063b882b680b692a68653825397a26052a6b065b063b892a6658386738273a253a672a3726372a0726072b071a6b0ba7053207120721032108765b052a05165b0a1502150) = box30328_24_gram207_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x61a99184987291726172876281528732a63276328130a12063b882b680b692a68653825397a26052a6b065b063b892a6658386738273a253a672a3726372a0726072b071a6b0ba7053207120721032108765b052a05165b0a1502150 box30328_24_gram207_run0_eq (box30328_24_gram207_run32_eq)

def box30328_24_gram207 : Tree 12 := .close 46 0x61a99184987291726172876281528732a63276328130a12063b882b680b692a68653825397a26052a6b065b063b892a6658386738273a253a672a3726372a0726072b071a6b0ba7053207120721032108765b052a05165b0a1502150
private theorem box30328_24_gram207_checked : box30328_24_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram206_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram207_run (by decide +kernel)

private def box30328_24_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram206_right.bind (run row30328Orientation.signs 32 0x86ba92a6876565b0a85360726052b07171b072a0a8b78765a672a372a072b071a6b065b071b072a05310a0726072b07171b072a0ba7031203210b052a051a1502150))).map Grid.toRows)
private def box30328_24_gram208_run0 : Option (Grid 12) := box30328_24_gram208_run0Rows.map Grid.ofRows
private theorem box30328_24_gram208_run0_eq : (box30328_24_gram206_right.bind (run row30328Orientation.signs 32 0x86ba92a6876565b0a85360726052b07171b072a0a8b78765a672a372a072b071a6b065b071b072a05310a0726072b07171b072a0ba7031203210b052a051a1502150)) = box30328_24_gram208_run0 := by decide +kernel

private def box30328_24_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram208_run0.bind (run row30328Orientation.signs 1 0x86ba))).map Grid.toRows)
private def box30328_24_gram208_run32 : Option (Grid 12) := box30328_24_gram208_run32Rows.map Grid.ofRows
private theorem box30328_24_gram208_run32_eq : (box30328_24_gram208_run0.bind (run row30328Orientation.signs 1 0x86ba)) = box30328_24_gram208_run32 := by decide +kernel

private theorem box30328_24_gram208_run : box30328_24_gram206_right.bind (run row30328Orientation.signs 33 0x86ba92a6876565b0a85360726052b07171b072a0a8b78765a672a372a072b071a6b065b071b072a05310a0726072b07171b072a0ba7031203210b052a051a1502150) = box30328_24_gram208_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x86ba92a6876565b0a85360726052b07171b072a0a8b78765a672a372a072b071a6b065b071b072a05310a0726072b07171b072a0ba7031203210b052a051a1502150 box30328_24_gram208_run0_eq (box30328_24_gram208_run32_eq)

private def box30328_24_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram208_run32 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram208_left : Option (Grid 12) := box30328_24_gram208_leftRows.map Grid.ofRows
private theorem box30328_24_gram208_left_eq : splitChild? row30328Orientation.signs box30328_24_gram208_run32 0 0 0 7 (83406183512805) false = box30328_24_gram208_left := by decide +kernel

private def box30328_24_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram208_run32 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram208_right : Option (Grid 12) := box30328_24_gram208_rightRows.map Grid.ofRows
private theorem box30328_24_gram208_right_eq : splitChild? row30328Orientation.signs box30328_24_gram208_run32 0 0 0 7 (83406183512805) true = box30328_24_gram208_right := by decide +kernel

private def box30328_24_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram208_left.bind (run row30328Orientation.signs 26 0x918498729172873287b071b097a072a08130321082b680b692a6865390a265726372a0726072b271b071a6b072a0ba70a2703170))).map Grid.toRows)
private def box30328_24_gram209_run0 : Option (Grid 12) := box30328_24_gram209_run0Rows.map Grid.ofRows
private theorem box30328_24_gram209_run0_eq : (box30328_24_gram208_left.bind (run row30328Orientation.signs 26 0x918498729172873287b071b097a072a08130321082b680b692a6865390a265726372a0726072b271b071a6b072a0ba70a2703170)) = box30328_24_gram209_run0 := by decide +kernel

private theorem box30328_24_gram209_run : box30328_24_gram208_left.bind (run row30328Orientation.signs 26 0x918498729172873287b071b097a072a08130321082b680b692a6865390a265726372a0726072b271b071a6b072a0ba70a2703170) = box30328_24_gram209_run0 :=
  box30328_24_gram209_run0_eq

def box30328_24_gram209 : Tree 12 := .close 26 0x918498729172873287b071b097a072a08130321082b680b692a6865390a265726372a0726072b271b071a6b072a0ba70a2703170
private theorem box30328_24_gram209_checked : box30328_24_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram208_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram209_run (by decide +kernel)

private def box30328_24_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram208_right.bind (run row30328Orientation.signs 32 0x765363825382637276328532653265877286537682767685638587656583865382535382637287328532653272a063b882b68653a2538253a3726372a07286a072a063b882a380a38273a853a253a37286a0531032108073b3703170))).map Grid.toRows)
private def box30328_24_gram210_run0 : Option (Grid 12) := box30328_24_gram210_run0Rows.map Grid.ofRows
private theorem box30328_24_gram210_run0_eq : (box30328_24_gram208_right.bind (run row30328Orientation.signs 32 0x765363825382637276328532653265877286537682767685638587656583865382535382637287328532653272a063b882b68653a2538253a3726372a07286a072a063b882a380a38273a853a253a37286a0531032108073b3703170)) = box30328_24_gram210_run0 := by decide +kernel

private def box30328_24_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram210_run0.bind (run row30328Orientation.signs 14 0x76536382538263727632853265326587728653768276768563858765))).map Grid.toRows)
private def box30328_24_gram210_run32 : Option (Grid 12) := box30328_24_gram210_run32Rows.map Grid.ofRows
private theorem box30328_24_gram210_run32_eq : (box30328_24_gram210_run0.bind (run row30328Orientation.signs 14 0x76536382538263727632853265326587728653768276768563858765)) = box30328_24_gram210_run32 := by decide +kernel

private theorem box30328_24_gram210_run : box30328_24_gram208_right.bind (run row30328Orientation.signs 46 0x765363825382637276328532653265877286537682767685638587656583865382535382637287328532653272a063b882b68653a2538253a3726372a07286a072a063b882a380a38273a853a253a37286a0531032108073b3703170) = box30328_24_gram210_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x765363825382637276328532653265877286537682767685638587656583865382535382637287328532653272a063b882b68653a2538253a3726372a07286a072a063b882a380a38273a853a253a37286a0531032108073b3703170 box30328_24_gram210_run0_eq (box30328_24_gram210_run32_eq)

def box30328_24_gram210 : Tree 12 := .close 46 0x765363825382637276328532653265877286537682767685638587656583865382535382637287328532653272a063b882b68653a2538253a3726372a07286a072a063b882a380a38273a853a253a37286a0531032108073b3703170
private theorem box30328_24_gram210_checked : box30328_24_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram208_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram210_run (by decide +kernel)

def box30328_24_gram208 : Tree 12 := .split 33 0x86ba92a6876565b0a85360726052b07171b072a0a8b78765a672a372a072b071a6b065b071b072a05310a0726072b07171b072a0ba7031203210b052a051a1502150 0 7 (83406183512805) box30328_24_gram209 box30328_24_gram210
private theorem box30328_24_gram208_checked : box30328_24_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram206_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram208_run box30328_24_gram208_left_eq box30328_24_gram208_right_eq box30328_24_gram209_checked box30328_24_gram210_checked

def box30328_24_gram206 : Tree 12 := .split 54 0x317053b731b7b3a0ba70a372a0726072b071a05171b072a032a0a37072b571a5a172a072b052b271b071a05171b072a0a1203120b0a772b571a5a072b052b271a05171b072a0a12072b5a072b052b27171b072a0b0a771a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75 0 5 (128860601135484) box30328_24_gram207 box30328_24_gram208
theorem box30328_24_gram206_checked : box30328_24_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram188_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram206_run box30328_24_gram206_left_eq box30328_24_gram206_right_eq box30328_24_gram207_checked box30328_24_gram208_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
