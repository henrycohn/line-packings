module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram150_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_17_gram151_run0 : Option (Grid 12) := box30328_17_gram151_run0Rows.map Grid.ofRows
private theorem box30328_17_gram151_run0_eq : (box30328_17_gram150_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_17_gram151_run0 := by decide +kernel

private theorem box30328_17_gram151_run : box30328_17_gram150_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_17_gram151_run0 :=
  box30328_17_gram151_run0_eq

private def box30328_17_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram151_run0 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram151_left : Option (Grid 12) := box30328_17_gram151_leftRows.map Grid.ofRows
private theorem box30328_17_gram151_left_eq : splitChild? row30328Orientation.signs box30328_17_gram151_run0 0 0 5 7 (-185622415560506) false = box30328_17_gram151_left := by decide +kernel

private def box30328_17_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram151_run0 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram151_right : Option (Grid 12) := box30328_17_gram151_rightRows.map Grid.ofRows
private theorem box30328_17_gram151_right_eq : splitChild? row30328Orientation.signs box30328_17_gram151_run0 0 0 5 7 (-185622415560506) true = box30328_17_gram151_right := by decide +kernel

private def box30328_17_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram151_left.bind (run row30328Orientation.signs 8 0xa0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram152_run0 : Option (Grid 12) := box30328_17_gram152_run0Rows.map Grid.ofRows
private theorem box30328_17_gram152_run0_eq : (box30328_17_gram151_left.bind (run row30328Orientation.signs 8 0xa0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_17_gram152_run0 := by decide +kernel

private theorem box30328_17_gram152_run : box30328_17_gram151_left.bind (run row30328Orientation.signs 8 0xa0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_17_gram152_run0 :=
  box30328_17_gram152_run0_eq

private def box30328_17_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram152_run0 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram152_left : Option (Grid 12) := box30328_17_gram152_leftRows.map Grid.ofRows
private theorem box30328_17_gram152_left_eq : splitChild? row30328Orientation.signs box30328_17_gram152_run0 0 0 0 7 (103422215487222) false = box30328_17_gram152_left := by decide +kernel

private def box30328_17_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram152_run0 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram152_right : Option (Grid 12) := box30328_17_gram152_rightRows.map Grid.ofRows
private theorem box30328_17_gram152_right_eq : splitChild? row30328Orientation.signs box30328_17_gram152_run0 0 0 0 7 (103422215487222) true = box30328_17_gram152_right := by decide +kernel

private def box30328_17_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram152_left.bind (run row30328Orientation.signs 17 0xb073b37071a5b073b3a0a370a072b052a051a1b0b2a072a0b073a072b3a072a0a370))).map Grid.toRows)
private def box30328_17_gram153_run0 : Option (Grid 12) := box30328_17_gram153_run0Rows.map Grid.ofRows
private theorem box30328_17_gram153_run0_eq : (box30328_17_gram152_left.bind (run row30328Orientation.signs 17 0xb073b37071a5b073b3a0a370a072b052a051a1b0b2a072a0b073a072b3a072a0a370)) = box30328_17_gram153_run0 := by decide +kernel

private theorem box30328_17_gram153_run : box30328_17_gram152_left.bind (run row30328Orientation.signs 17 0xb073b37071a5b073b3a0a370a072b052a051a1b0b2a072a0b073a072b3a072a0a370) = box30328_17_gram153_run0 :=
  box30328_17_gram153_run0_eq

private def box30328_17_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram153_run0 0 0 0 5 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram153_left : Option (Grid 12) := box30328_17_gram153_leftRows.map Grid.ofRows
private theorem box30328_17_gram153_left_eq : splitChild? row30328Orientation.signs box30328_17_gram153_run0 0 0 0 5 (126464569001375) false = box30328_17_gram153_left := by decide +kernel

private def box30328_17_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram153_run0 0 0 0 5 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram153_right : Option (Grid 12) := box30328_17_gram153_rightRows.map Grid.ofRows
private theorem box30328_17_gram153_right_eq : splitChild? row30328Orientation.signs box30328_17_gram153_run0 0 0 0 5 (126464569001375) true = box30328_17_gram153_right := by decide +kernel

private def box30328_17_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram153_left.bind (run row30328Orientation.signs 8 0x6072a1b0b3703120b052a051b2502150))).map Grid.toRows)
private def box30328_17_gram154_run0 : Option (Grid 12) := box30328_17_gram154_run0Rows.map Grid.ofRows
private theorem box30328_17_gram154_run0_eq : (box30328_17_gram153_left.bind (run row30328Orientation.signs 8 0x6072a1b0b3703120b052a051b2502150)) = box30328_17_gram154_run0 := by decide +kernel

private theorem box30328_17_gram154_run : box30328_17_gram153_left.bind (run row30328Orientation.signs 8 0x6072a1b0b3703120b052a051b2502150) = box30328_17_gram154_run0 :=
  box30328_17_gram154_run0_eq

private def box30328_17_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram154_run0 0 0 5 7 (-196367610930707) false).map Grid.toRows)
private def box30328_17_gram154_left : Option (Grid 12) := box30328_17_gram154_leftRows.map Grid.ofRows
private theorem box30328_17_gram154_left_eq : splitChild? row30328Orientation.signs box30328_17_gram154_run0 0 0 5 7 (-196367610930707) false = box30328_17_gram154_left := by decide +kernel

private def box30328_17_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram154_run0 0 0 5 7 (-196367610930707) true).map Grid.toRows)
private def box30328_17_gram154_right : Option (Grid 12) := box30328_17_gram154_rightRows.map Grid.ofRows
private theorem box30328_17_gram154_right_eq : splitChild? row30328Orientation.signs box30328_17_gram154_run0 0 0 5 7 (-196367610930707) true = box30328_17_gram154_right := by decide +kernel

private def box30328_17_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram154_left.bind (run row30328Orientation.signs 32 0xa2939263a25393a25382a372937293629271976163b892a672869376827691848653a253825397a253829872a672a3728732a63265328132815063b882b680b672b56583865397a2b2a063b892a6a2538253a3726372a6b065b08230321086ba71a58073a853875365a2a6726572a37261726072a6b0a1b03170321053b731b772b5a0b571a5ba75))).map Grid.toRows)
private def box30328_17_gram155_run0 : Option (Grid 12) := box30328_17_gram155_run0Rows.map Grid.ofRows
private theorem box30328_17_gram155_run0_eq : (box30328_17_gram154_left.bind (run row30328Orientation.signs 32 0xa2939263a25393a25382a372937293629271976163b892a672869376827691848653a253825397a253829872a672a3728732a63265328132815063b882b680b672b56583865397a2b2a063b892a6a2538253a3726372a6b065b08230321086ba71a58073a853875365a2a6726572a37261726072a6b0a1b03170321053b731b772b5a0b571a5ba75)) = box30328_17_gram155_run0 := by decide +kernel

private def box30328_17_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram155_run0.bind (run row30328Orientation.signs 32 0xa2939263a25393a25382a372937293629271976163b892a672869376827691848653a253825397a253829872a672a3728732a63265328132815063b882b680b672b56583865397a2))).map Grid.toRows)
private def box30328_17_gram155_run32 : Option (Grid 12) := box30328_17_gram155_run32Rows.map Grid.ofRows
private theorem box30328_17_gram155_run32_eq : (box30328_17_gram155_run0.bind (run row30328Orientation.signs 32 0xa2939263a25393a25382a372937293629271976163b892a672869376827691848653a253825397a253829872a672a3728732a63265328132815063b882b680b672b56583865397a2)) = box30328_17_gram155_run32 := by decide +kernel

private def box30328_17_gram155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram155_run32.bind (run row30328Orientation.signs 4 0xa2939263a25393a2))).map Grid.toRows)
private def box30328_17_gram155_run64 : Option (Grid 12) := box30328_17_gram155_run64Rows.map Grid.ofRows
private theorem box30328_17_gram155_run64_eq : (box30328_17_gram155_run32.bind (run row30328Orientation.signs 4 0xa2939263a25393a2)) = box30328_17_gram155_run64 := by decide +kernel

private theorem box30328_17_gram155_run : box30328_17_gram154_left.bind (run row30328Orientation.signs 68 0xa2939263a25393a25382a372937293629271976163b892a672869376827691848653a253825397a253829872a672a3728732a63265328132815063b882b680b672b56583865397a2b2a063b892a6a2538253a3726372a6b065b08230321086ba71a58073a853875365a2a6726572a37261726072a6b0a1b03170321053b731b772b5a0b571a5ba75) = box30328_17_gram155_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0xa2939263a25393a25382a372937293629271976163b892a672869376827691848653a253825397a253829872a672a3728732a63265328132815063b882b680b672b56583865397a2b2a063b892a6a2538253a3726372a6b065b08230321086ba71a58073a853875365a2a6726572a37261726072a6b0a1b03170321053b731b772b5a0b571a5ba75 box30328_17_gram155_run0_eq (run_from_eq row30328Orientation.signs 32 4 0xa2939263a25393a25382a372937293629271976163b892a672869376827691848653a253825397a253829872a672a3728732a63265328132815063b882b680b672b56583865397a2 box30328_17_gram155_run32_eq (box30328_17_gram155_run64_eq))

def box30328_17_gram155 : Tree 12 := .close 68 0xa2939263a25393a25382a372937293629271976163b892a672869376827691848653a253825397a253829872a672a3728732a63265328132815063b882b680b672b56583865397a2b2a063b892a6a2538253a3726372a6b065b08230321086ba71a58073a853875365a2a6726572a37261726072a6b0a1b03170321053b731b772b5a0b571a5ba75
private theorem box30328_17_gram155_checked : box30328_17_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram154_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram155_run (by decide +kernel)

private def box30328_17_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram154_right.bind (run row30328Orientation.signs 26 0x865353626352653263b865838653637265b086a065a032108073a8538753a672a072607231707210a3b753b731b772b571a5ba75))).map Grid.toRows)
private def box30328_17_gram156_run0 : Option (Grid 12) := box30328_17_gram156_run0Rows.map Grid.ofRows
private theorem box30328_17_gram156_run0_eq : (box30328_17_gram154_right.bind (run row30328Orientation.signs 26 0x865353626352653263b865838653637265b086a065a032108073a8538753a672a072607231707210a3b753b731b772b571a5ba75)) = box30328_17_gram156_run0 := by decide +kernel

private theorem box30328_17_gram156_run : box30328_17_gram154_right.bind (run row30328Orientation.signs 26 0x865353626352653263b865838653637265b086a065a032108073a8538753a672a072607231707210a3b753b731b772b571a5ba75) = box30328_17_gram156_run0 :=
  box30328_17_gram156_run0_eq

def box30328_17_gram156 : Tree 12 := .close 26 0x865353626352653263b865838653637265b086a065a032108073a8538753a672a072607231707210a3b753b731b772b571a5ba75
private theorem box30328_17_gram156_checked : box30328_17_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram154_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram156_run (by decide +kernel)

def box30328_17_gram154 : Tree 12 := .split 8 0x6072a1b0b3703120b052a051b2502150 5 7 (-196367610930707) box30328_17_gram155 box30328_17_gram156
private theorem box30328_17_gram154_checked : box30328_17_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram153_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram154_run box30328_17_gram154_left_eq box30328_17_gram154_right_eq box30328_17_gram155_checked box30328_17_gram156_checked

private def box30328_17_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram153_right.bind (run row30328Orientation.signs 9 0x31b76072a1b0b3703120b052a051b2502150))).map Grid.toRows)
private def box30328_17_gram157_run0 : Option (Grid 12) := box30328_17_gram157_run0Rows.map Grid.ofRows
private theorem box30328_17_gram157_run0_eq : (box30328_17_gram153_right.bind (run row30328Orientation.signs 9 0x31b76072a1b0b3703120b052a051b2502150)) = box30328_17_gram157_run0 := by decide +kernel

private theorem box30328_17_gram157_run : box30328_17_gram153_right.bind (run row30328Orientation.signs 9 0x31b76072a1b0b3703120b052a051b2502150) = box30328_17_gram157_run0 :=
  box30328_17_gram157_run0_eq

private def box30328_17_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram157_run0 0 0 5 7 (-196367610930707) false).map Grid.toRows)
private def box30328_17_gram157_left : Option (Grid 12) := box30328_17_gram157_leftRows.map Grid.ofRows
private theorem box30328_17_gram157_left_eq : splitChild? row30328Orientation.signs box30328_17_gram157_run0 0 0 5 7 (-196367610930707) false = box30328_17_gram157_left := by decide +kernel

private def box30328_17_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram157_run0 0 0 5 7 (-196367610930707) true).map Grid.toRows)
private def box30328_17_gram157_right : Option (Grid 12) := box30328_17_gram157_rightRows.map Grid.ofRows
private theorem box30328_17_gram157_right_eq : splitChild? row30328Orientation.signs box30328_17_gram157_run0 0 0 5 7 (-196367610930707) true = box30328_17_gram157_right := by decide +kernel

private def box30328_17_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram157_left.bind (run row30328Orientation.signs 18 0x7063605263b86583637286b086a03210b075a0758073a8538753a6725370317072507150))).map Grid.toRows)
private def box30328_17_gram158_run0 : Option (Grid 12) := box30328_17_gram158_run0Rows.map Grid.ofRows
private theorem box30328_17_gram158_run0_eq : (box30328_17_gram157_left.bind (run row30328Orientation.signs 18 0x7063605263b86583637286b086a03210b075a0758073a8538753a6725370317072507150)) = box30328_17_gram158_run0 := by decide +kernel

private theorem box30328_17_gram158_run : box30328_17_gram157_left.bind (run row30328Orientation.signs 18 0x7063605263b86583637286b086a03210b075a0758073a8538753a6725370317072507150) = box30328_17_gram158_run0 :=
  box30328_17_gram158_run0_eq

def box30328_17_gram158 : Tree 12 := .close 18 0x7063605263b86583637286b086a03210b075a0758073a8538753a6725370317072507150
private theorem box30328_17_gram158_checked : box30328_17_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram157_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram158_run (by decide +kernel)

private def box30328_17_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram157_right.bind (run row30328Orientation.signs 32 0x807680736073865387626052873263b882b665838653825363a26372a6b065b086a065a0823032108073a8538753a672a3726072a6b072a032a03170a3b753b731b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_17_gram159_run0 : Option (Grid 12) := box30328_17_gram159_run0Rows.map Grid.ofRows
private theorem box30328_17_gram159_run0_eq : (box30328_17_gram157_right.bind (run row30328Orientation.signs 32 0x807680736073865387626052873263b882b665838653825363a26372a6b065b086a065a0823032108073a8538753a672a3726072a6b072a032a03170a3b753b731b772b5a0b571a5b0a5ba75)) = box30328_17_gram159_run0 := by decide +kernel

private def box30328_17_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram159_run0.bind (run row30328Orientation.signs 6 0x807680736073865387626052))).map Grid.toRows)
private def box30328_17_gram159_run32 : Option (Grid 12) := box30328_17_gram159_run32Rows.map Grid.ofRows
private theorem box30328_17_gram159_run32_eq : (box30328_17_gram159_run0.bind (run row30328Orientation.signs 6 0x807680736073865387626052)) = box30328_17_gram159_run32 := by decide +kernel

private theorem box30328_17_gram159_run : box30328_17_gram157_right.bind (run row30328Orientation.signs 38 0x807680736073865387626052873263b882b665838653825363a26372a6b065b086a065a0823032108073a8538753a672a3726072a6b072a032a03170a3b753b731b772b5a0b571a5b0a5ba75) = box30328_17_gram159_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x807680736073865387626052873263b882b665838653825363a26372a6b065b086a065a0823032108073a8538753a672a3726072a6b072a032a03170a3b753b731b772b5a0b571a5b0a5ba75 box30328_17_gram159_run0_eq (box30328_17_gram159_run32_eq)

def box30328_17_gram159 : Tree 12 := .close 38 0x807680736073865387626052873263b882b665838653825363a26372a6b065b086a065a0823032108073a8538753a672a3726072a6b072a032a03170a3b753b731b772b5a0b571a5b0a5ba75
private theorem box30328_17_gram159_checked : box30328_17_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram157_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram159_run (by decide +kernel)

def box30328_17_gram157 : Tree 12 := .split 9 0x31b76072a1b0b3703120b052a051b2502150 5 7 (-196367610930707) box30328_17_gram158 box30328_17_gram159
private theorem box30328_17_gram157_checked : box30328_17_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram153_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram157_run box30328_17_gram157_left_eq box30328_17_gram157_right_eq box30328_17_gram158_checked box30328_17_gram159_checked

def box30328_17_gram153 : Tree 12 := .split 17 0xb073b37071a5b073b3a0a370a072b052a051a1b0b2a072a0b073a072b3a072a0a370 0 5 (126464569001375) box30328_17_gram154 box30328_17_gram157
private theorem box30328_17_gram153_checked : box30328_17_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram152_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram153_run box30328_17_gram153_left_eq box30328_17_gram153_right_eq box30328_17_gram154_checked box30328_17_gram157_checked

private def box30328_17_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram152_right.bind (run row30328Orientation.signs 24 0x65a2a6b0a372a072607272b5b073b2a0b370b073b052a051a1b0b3a0b2a0b0738073b3a2a3726372a072327072507230))).map Grid.toRows)
private def box30328_17_gram160_run0 : Option (Grid 12) := box30328_17_gram160_run0Rows.map Grid.ofRows
private theorem box30328_17_gram160_run0_eq : (box30328_17_gram152_right.bind (run row30328Orientation.signs 24 0x65a2a6b0a372a072607272b5b073b2a0b370b073b052a051a1b0b3a0b2a0b0738073b3a2a3726372a072327072507230)) = box30328_17_gram160_run0 := by decide +kernel

private theorem box30328_17_gram160_run : box30328_17_gram152_right.bind (run row30328Orientation.signs 24 0x65a2a6b0a372a072607272b5b073b2a0b370b073b052a051a1b0b3a0b2a0b0738073b3a2a3726372a072327072507230) = box30328_17_gram160_run0 :=
  box30328_17_gram160_run0_eq

private def box30328_17_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram160_run0 0 0 0 5 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram160_left : Option (Grid 12) := box30328_17_gram160_leftRows.map Grid.ofRows
private theorem box30328_17_gram160_left_eq : splitChild? row30328Orientation.signs box30328_17_gram160_run0 0 0 0 5 (126464569001375) false = box30328_17_gram160_left := by decide +kernel

private def box30328_17_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram160_run0 0 0 0 5 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram160_right : Option (Grid 12) := box30328_17_gram160_rightRows.map Grid.ofRows
private theorem box30328_17_gram160_right_eq : splitChild? row30328Orientation.signs box30328_17_gram160_run0 0 0 0 5 (126464569001375) true = box30328_17_gram160_right := by decide +kernel

private def box30328_17_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram160_left.bind (run row30328Orientation.signs 32 0x6320327672b576856385b26565836073856386535382873232a063708250652063b882b680b68276807360738653a3728732653287b032a06370873063b882b680b68653a372a0726072605265b032a0637063b853b772b5b3708650b2506572b052a05165b0))).map Grid.toRows)
private def box30328_17_gram161_run0 : Option (Grid 12) := box30328_17_gram161_run0Rows.map Grid.ofRows
private theorem box30328_17_gram161_run0_eq : (box30328_17_gram160_left.bind (run row30328Orientation.signs 32 0x6320327672b576856385b26565836073856386535382873232a063708250652063b882b680b68276807360738653a3728732653287b032a06370873063b882b680b68653a372a0726072605265b032a0637063b853b772b5b3708650b2506572b052a05165b0)) = box30328_17_gram161_run0 := by decide +kernel

private def box30328_17_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram161_run0.bind (run row30328Orientation.signs 19 0x6320327672b576856385b26565836073856386535382873232a063708250652063b882b680b6))).map Grid.toRows)
private def box30328_17_gram161_run32 : Option (Grid 12) := box30328_17_gram161_run32Rows.map Grid.ofRows
private theorem box30328_17_gram161_run32_eq : (box30328_17_gram161_run0.bind (run row30328Orientation.signs 19 0x6320327672b576856385b26565836073856386535382873232a063708250652063b882b680b6)) = box30328_17_gram161_run32 := by decide +kernel

private theorem box30328_17_gram161_run : box30328_17_gram160_left.bind (run row30328Orientation.signs 51 0x6320327672b576856385b26565836073856386535382873232a063708250652063b882b680b68276807360738653a3728732653287b032a06370873063b882b680b68653a372a0726072605265b032a0637063b853b772b5b3708650b2506572b052a05165b0) = box30328_17_gram161_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x6320327672b576856385b26565836073856386535382873232a063708250652063b882b680b68276807360738653a3728732653287b032a06370873063b882b680b68653a372a0726072605265b032a0637063b853b772b5b3708650b2506572b052a05165b0 box30328_17_gram161_run0_eq (box30328_17_gram161_run32_eq)

def box30328_17_gram161 : Tree 12 := .close 51 0x6320327672b576856385b26565836073856386535382873232a063708250652063b882b680b68276807360738653a3728732653287b032a06370873063b882b680b68653a372a0726072605265b032a0637063b853b772b5b3708650b2506572b052a05165b0
private theorem box30328_17_gram161_checked : box30328_17_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram160_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram161_run (by decide +kernel)

private def box30328_17_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram160_right.bind (run row30328Orientation.signs 32 0x763063b8607386726052873263b882b665838653825365b065a032a0637063b853b7a3726052a6b086a0b37082308073a8538753a6726572a072b05232a053707250))).map Grid.toRows)
private def box30328_17_gram162_run0 : Option (Grid 12) := box30328_17_gram162_run0Rows.map Grid.ofRows
private theorem box30328_17_gram162_run0_eq : (box30328_17_gram160_right.bind (run row30328Orientation.signs 32 0x763063b8607386726052873263b882b665838653825365b065a032a0637063b853b7a3726052a6b086a0b37082308073a8538753a6726572a072b05232a053707250)) = box30328_17_gram162_run0 := by decide +kernel

private def box30328_17_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram162_run0.bind (run row30328Orientation.signs 1 0x7630))).map Grid.toRows)
private def box30328_17_gram162_run32 : Option (Grid 12) := box30328_17_gram162_run32Rows.map Grid.ofRows
private theorem box30328_17_gram162_run32_eq : (box30328_17_gram162_run0.bind (run row30328Orientation.signs 1 0x7630)) = box30328_17_gram162_run32 := by decide +kernel

private theorem box30328_17_gram162_run : box30328_17_gram160_right.bind (run row30328Orientation.signs 33 0x763063b8607386726052873263b882b665838653825365b065a032a0637063b853b7a3726052a6b086a0b37082308073a8538753a6726572a072b05232a053707250) = box30328_17_gram162_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x763063b8607386726052873263b882b665838653825365b065a032a0637063b853b7a3726052a6b086a0b37082308073a8538753a6726572a072b05232a053707250 box30328_17_gram162_run0_eq (box30328_17_gram162_run32_eq)

def box30328_17_gram162 : Tree 12 := .close 33 0x763063b8607386726052873263b882b665838653825365b065a032a0637063b853b7a3726052a6b086a0b37082308073a8538753a6726572a072b05232a053707250
private theorem box30328_17_gram162_checked : box30328_17_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram160_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram162_run (by decide +kernel)

def box30328_17_gram160 : Tree 12 := .split 24 0x65a2a6b0a372a072607272b5b073b2a0b370b073b052a051a1b0b3a0b2a0b0738073b3a2a3726372a072327072507230 0 5 (126464569001375) box30328_17_gram161 box30328_17_gram162
private theorem box30328_17_gram160_checked : box30328_17_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram152_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram160_run box30328_17_gram160_left_eq box30328_17_gram160_right_eq box30328_17_gram161_checked box30328_17_gram162_checked

def box30328_17_gram152 : Tree 12 := .split 8 0xa0b5b0a5b052a051a8b5a1b5b2a5ba75 0 7 (103422215487222) box30328_17_gram153 box30328_17_gram160
private theorem box30328_17_gram152_checked : box30328_17_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram151_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram152_run box30328_17_gram152_left_eq box30328_17_gram152_right_eq box30328_17_gram153_checked box30328_17_gram160_checked

private def box30328_17_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram151_right.bind (run row30328Orientation.signs 8 0x72a0a0b571a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram163_run0 : Option (Grid 12) := box30328_17_gram163_run0Rows.map Grid.ofRows
private theorem box30328_17_gram163_run0_eq : (box30328_17_gram151_right.bind (run row30328Orientation.signs 8 0x72a0a0b571a5b052a051a1b5b2a5ba75)) = box30328_17_gram163_run0 := by decide +kernel

private theorem box30328_17_gram163_run : box30328_17_gram151_right.bind (run row30328Orientation.signs 8 0x72a0a0b571a5b052a051a1b5b2a5ba75) = box30328_17_gram163_run0 :=
  box30328_17_gram163_run0_eq

private def box30328_17_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram163_run0 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram163_left : Option (Grid 12) := box30328_17_gram163_leftRows.map Grid.ofRows
private theorem box30328_17_gram163_left_eq : splitChild? row30328Orientation.signs box30328_17_gram163_run0 0 0 0 7 (103422215487222) false = box30328_17_gram163_left := by decide +kernel

private def box30328_17_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram163_run0 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram163_right : Option (Grid 12) := box30328_17_gram163_rightRows.map Grid.ofRows
private theorem box30328_17_gram163_right_eq : splitChild? row30328Orientation.signs box30328_17_gram163_run0 0 0 0 7 (103422215487222) true = box30328_17_gram163_right := by decide +kernel

private def box30328_17_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram163_left.bind (run row30328Orientation.signs 32 0x87328760865076208520652060b882b680b68073865365726372876265b086a063b882b680a3a853825365a2a672a372a0726072b07171b086a072a082a38073a8538753a253a37272a0823053203210a8b787b380738753b37031705320321053b731b7a0726072b071a051a1b071b0b3a072a0a37072b571a5a672a172a072b052b271b071a051a1b071b072a072b571a5b073a172a072b052b271a051a1b071b0b3a072a0a370312072b571a5b073a172a072b052b27171b0b3a072a0a370b073b3a2a372a07272a0327071207210))).map Grid.toRows)
private def box30328_17_gram164_run0 : Option (Grid 12) := box30328_17_gram164_run0Rows.map Grid.ofRows
private theorem box30328_17_gram164_run0_eq : (box30328_17_gram163_left.bind (run row30328Orientation.signs 32 0x87328760865076208520652060b882b680b68073865365726372876265b086a063b882b680a3a853825365a2a672a372a0726072b07171b086a072a082a38073a8538753a253a37272a0823053203210a8b787b380738753b37031705320321053b731b7a0726072b071a051a1b071b0b3a072a0a37072b571a5a672a172a072b052b271b071a051a1b071b072a072b571a5b073a172a072b052b271a051a1b071b0b3a072a0a370312072b571a5b073a172a072b052b27171b0b3a072a0a370b073b3a2a372a07272a0327071207210)) = box30328_17_gram164_run0 := by decide +kernel

private def box30328_17_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram164_run0.bind (run row30328Orientation.signs 32 0x87328760865076208520652060b882b680b68073865365726372876265b086a063b882b680a3a853825365a2a672a372a0726072b07171b086a072a082a38073a8538753a253a37272a0823053203210a8b787b380738753b37031705320321053b731b7a0726072b071a051a1b071b0b3a072a0a37072b571a5a672a172a072b052b271b071a051a1b071b072a072b5))).map Grid.toRows)
private def box30328_17_gram164_run32 : Option (Grid 12) := box30328_17_gram164_run32Rows.map Grid.ofRows
private theorem box30328_17_gram164_run32_eq : (box30328_17_gram164_run0.bind (run row30328Orientation.signs 32 0x87328760865076208520652060b882b680b68073865365726372876265b086a063b882b680a3a853825365a2a672a372a0726072b07171b086a072a082a38073a8538753a253a37272a0823053203210a8b787b380738753b37031705320321053b731b7a0726072b071a051a1b071b0b3a072a0a37072b571a5a672a172a072b052b271b071a051a1b071b072a072b5)) = box30328_17_gram164_run32 := by decide +kernel

private def box30328_17_gram164_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram164_run32.bind (run row30328Orientation.signs 32 0x87328760865076208520652060b882b680b68073865365726372876265b086a063b882b680a3a853825365a2a672a372a0726072b07171b086a072a082a38073a8538753a253a37272a0823053203210))).map Grid.toRows)
private def box30328_17_gram164_run64 : Option (Grid 12) := box30328_17_gram164_run64Rows.map Grid.ofRows
private theorem box30328_17_gram164_run64_eq : (box30328_17_gram164_run32.bind (run row30328Orientation.signs 32 0x87328760865076208520652060b882b680b68073865365726372876265b086a063b882b680a3a853825365a2a672a372a0726072b07171b086a072a082a38073a8538753a253a37272a0823053203210)) = box30328_17_gram164_run64 := by decide +kernel

private def box30328_17_gram164_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram164_run64.bind (run row30328Orientation.signs 8 0x87328760865076208520652060b882b6))).map Grid.toRows)
private def box30328_17_gram164_run96 : Option (Grid 12) := box30328_17_gram164_run96Rows.map Grid.ofRows
private theorem box30328_17_gram164_run96_eq : (box30328_17_gram164_run64.bind (run row30328Orientation.signs 8 0x87328760865076208520652060b882b6)) = box30328_17_gram164_run96 := by decide +kernel

private theorem box30328_17_gram164_run : box30328_17_gram163_left.bind (run row30328Orientation.signs 104 0x87328760865076208520652060b882b680b68073865365726372876265b086a063b882b680a3a853825365a2a672a372a0726072b07171b086a072a082a38073a8538753a253a37272a0823053203210a8b787b380738753b37031705320321053b731b7a0726072b071a051a1b071b0b3a072a0a37072b571a5a672a172a072b052b271b071a051a1b071b072a072b571a5b073a172a072b052b271a051a1b071b0b3a072a0a370312072b571a5b073a172a072b052b27171b0b3a072a0a370b073b3a2a372a07272a0327071207210) = box30328_17_gram164_run96 :=
  run_from_eq row30328Orientation.signs 32 72 0x87328760865076208520652060b882b680b68073865365726372876265b086a063b882b680a3a853825365a2a672a372a0726072b07171b086a072a082a38073a8538753a253a37272a0823053203210a8b787b380738753b37031705320321053b731b7a0726072b071a051a1b071b0b3a072a0a37072b571a5a672a172a072b052b271b071a051a1b071b072a072b571a5b073a172a072b052b271a051a1b071b0b3a072a0a370312072b571a5b073a172a072b052b27171b0b3a072a0a370b073b3a2a372a07272a0327071207210 box30328_17_gram164_run0_eq (run_from_eq row30328Orientation.signs 32 40 0x87328760865076208520652060b882b680b68073865365726372876265b086a063b882b680a3a853825365a2a672a372a0726072b07171b086a072a082a38073a8538753a253a37272a0823053203210a8b787b380738753b37031705320321053b731b7a0726072b071a051a1b071b0b3a072a0a37072b571a5a672a172a072b052b271b071a051a1b071b072a072b5 box30328_17_gram164_run32_eq (run_from_eq row30328Orientation.signs 32 8 0x87328760865076208520652060b882b680b68073865365726372876265b086a063b882b680a3a853825365a2a672a372a0726072b07171b086a072a082a38073a8538753a253a37272a0823053203210 box30328_17_gram164_run64_eq (box30328_17_gram164_run96_eq)))

def box30328_17_gram164 : Tree 12 := .close 104 0x87328760865076208520652060b882b680b68073865365726372876265b086a063b882b680a3a853825365a2a672a372a0726072b07171b086a072a082a38073a8538753a253a37272a0823053203210a8b787b380738753b37031705320321053b731b7a0726072b071a051a1b071b0b3a072a0a37072b571a5a672a172a072b052b271b071a051a1b071b072a072b571a5b073a172a072b052b271a051a1b071b0b3a072a0a370312072b571a5b073a172a072b052b27171b0b3a072a0a370b073b3a2a372a07272a0327071207210
private theorem box30328_17_gram164_checked : box30328_17_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram163_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram164_run (by decide +kernel)

private def box30328_17_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram163_right.bind (run row30328Orientation.signs 32 0x65a2a253a37272a082305320321080738753317053b731b771b071a5b0736072b052a051a1b0b3a0b2a0a372a072b052a051a1b0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a03120b073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_17_gram165_run0 : Option (Grid 12) := box30328_17_gram165_run0Rows.map Grid.ofRows
private theorem box30328_17_gram165_run0_eq : (box30328_17_gram163_right.bind (run row30328Orientation.signs 32 0x65a2a253a37272a082305320321080738753317053b731b771b071a5b0736072b052a051a1b0b3a0b2a0a372a072b052a051a1b0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a03120b073b3a2a372a07232707230)) = box30328_17_gram165_run0 := by decide +kernel

private def box30328_17_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram165_run0.bind (run row30328Orientation.signs 13 0x65a2a253a37272a082305320321080738753317053b731b771b0))).map Grid.toRows)
private def box30328_17_gram165_run32 : Option (Grid 12) := box30328_17_gram165_run32Rows.map Grid.ofRows
private theorem box30328_17_gram165_run32_eq : (box30328_17_gram165_run0.bind (run row30328Orientation.signs 13 0x65a2a253a37272a082305320321080738753317053b731b771b0)) = box30328_17_gram165_run32 := by decide +kernel

private theorem box30328_17_gram165_run : box30328_17_gram163_right.bind (run row30328Orientation.signs 45 0x65a2a253a37272a082305320321080738753317053b731b771b071a5b0736072b052a051a1b0b3a0b2a0a372a072b052a051a1b0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a03120b073b3a2a372a07232707230) = box30328_17_gram165_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x65a2a253a37272a082305320321080738753317053b731b771b071a5b0736072b052a051a1b0b3a0b2a0a372a072b052a051a1b0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a03120b073b3a2a372a07232707230 box30328_17_gram165_run0_eq (box30328_17_gram165_run32_eq)

private def box30328_17_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram165_run32 0 0 0 5 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram165_left : Option (Grid 12) := box30328_17_gram165_leftRows.map Grid.ofRows
private theorem box30328_17_gram165_left_eq : splitChild? row30328Orientation.signs box30328_17_gram165_run32 0 0 0 5 (126464569001375) false = box30328_17_gram165_left := by decide +kernel

private def box30328_17_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram165_run32 0 0 0 5 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram165_right : Option (Grid 12) := box30328_17_gram165_rightRows.map Grid.ofRows
private theorem box30328_17_gram165_right_eq : splitChild? row30328Orientation.signs box30328_17_gram165_run32 0 0 0 5 (126464569001375) true = box30328_17_gram165_right := by decide +kernel

private def box30328_17_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram165_left.bind (run row30328Orientation.signs 32 0x76b576836583637287628732653272a086505320321063b882b6a25382538053a372a072865053203120721032108073875365726072a05165b072a021505320))).map Grid.toRows)
private def box30328_17_gram166_run0 : Option (Grid 12) := box30328_17_gram166_run0Rows.map Grid.ofRows
private theorem box30328_17_gram166_run0_eq : (box30328_17_gram165_left.bind (run row30328Orientation.signs 32 0x76b576836583637287628732653272a086505320321063b882b6a25382538053a372a072865053203120721032108073875365726072a05165b072a021505320)) = box30328_17_gram166_run0 := by decide +kernel

private theorem box30328_17_gram166_run : box30328_17_gram165_left.bind (run row30328Orientation.signs 32 0x76b576836583637287628732653272a086505320321063b882b6a25382538053a372a072865053203120721032108073875365726072a05165b072a021505320) = box30328_17_gram166_run0 :=
  box30328_17_gram166_run0_eq

def box30328_17_gram166 : Tree 12 := .close 32 0x76b576836583637287628732653272a086505320321063b882b6a25382538053a372a072865053203120721032108073875365726072a05165b072a021505320
private theorem box30328_17_gram166_checked : box30328_17_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram165_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram166_run (by decide +kernel)

private def box30328_17_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram165_right.bind (run row30328Orientation.signs 31 0x652060b880b6658386738073876263b882b686a0a853a372637272a0a8b78753a2538253a672a372a07260725310321087b372a0b3703120b052a0512150))).map Grid.toRows)
private def box30328_17_gram167_run0 : Option (Grid 12) := box30328_17_gram167_run0Rows.map Grid.ofRows
private theorem box30328_17_gram167_run0_eq : (box30328_17_gram165_right.bind (run row30328Orientation.signs 31 0x652060b880b6658386738073876263b882b686a0a853a372637272a0a8b78753a2538253a672a372a07260725310321087b372a0b3703120b052a0512150)) = box30328_17_gram167_run0 := by decide +kernel

private theorem box30328_17_gram167_run : box30328_17_gram165_right.bind (run row30328Orientation.signs 31 0x652060b880b6658386738073876263b882b686a0a853a372637272a0a8b78753a2538253a672a372a07260725310321087b372a0b3703120b052a0512150) = box30328_17_gram167_run0 :=
  box30328_17_gram167_run0_eq

def box30328_17_gram167 : Tree 12 := .close 31 0x652060b880b6658386738073876263b882b686a0a853a372637272a0a8b78753a2538253a672a372a07260725310321087b372a0b3703120b052a0512150
private theorem box30328_17_gram167_checked : box30328_17_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram165_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram167_run (by decide +kernel)

def box30328_17_gram165 : Tree 12 := .split 45 0x65a2a253a37272a082305320321080738753317053b731b771b071a5b0736072b052a051a1b0b3a0b2a0a372a072b052a051a1b0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a03120b073b3a2a372a07232707230 0 5 (126464569001375) box30328_17_gram166 box30328_17_gram167
private theorem box30328_17_gram165_checked : box30328_17_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram163_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram165_run box30328_17_gram165_left_eq box30328_17_gram165_right_eq box30328_17_gram166_checked box30328_17_gram167_checked

def box30328_17_gram163 : Tree 12 := .split 8 0x72a0a0b571a5b052a051a1b5b2a5ba75 0 7 (103422215487222) box30328_17_gram164 box30328_17_gram165
private theorem box30328_17_gram163_checked : box30328_17_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram151_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram163_run box30328_17_gram163_left_eq box30328_17_gram163_right_eq box30328_17_gram164_checked box30328_17_gram165_checked

def box30328_17_gram151 : Tree 12 := .split 1 0x2150 5 7 (-185622415560506) box30328_17_gram152 box30328_17_gram163
theorem box30328_17_gram151_checked : box30328_17_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram150_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram151_run box30328_17_gram151_left_eq box30328_17_gram151_right_eq box30328_17_gram152_checked box30328_17_gram163_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
