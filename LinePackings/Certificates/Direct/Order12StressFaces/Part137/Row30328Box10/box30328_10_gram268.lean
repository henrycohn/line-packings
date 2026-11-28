module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_10_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram267_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_10_gram268_run0 : Option (Grid 12) := box30328_10_gram268_run0Rows.map Grid.ofRows
private theorem box30328_10_gram268_run0_eq : (box30328_10_gram267_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_10_gram268_run0 := by decide +kernel

private theorem box30328_10_gram268_run : box30328_10_gram267_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_10_gram268_run0 :=
  box30328_10_gram268_run0_eq

private def box30328_10_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram268_run0 0 0 0 5 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram268_left : Option (Grid 12) := box30328_10_gram268_leftRows.map Grid.ofRows
private theorem box30328_10_gram268_left_eq : splitChild? row30328Orientation.signs box30328_10_gram268_run0 0 0 0 5 (135756195730783) false = box30328_10_gram268_left := by decide +kernel

private def box30328_10_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram268_run0 0 0 0 5 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram268_right : Option (Grid 12) := box30328_10_gram268_rightRows.map Grid.ofRows
private theorem box30328_10_gram268_right_eq : splitChild? row30328Orientation.signs box30328_10_gram268_run0 0 0 0 5 (135756195730783) true = box30328_10_gram268_right := by decide +kernel

private def box30328_10_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram268_left.bind (run row30328Orientation.signs 1 0xb052))).map Grid.toRows)
private def box30328_10_gram269_run0 : Option (Grid 12) := box30328_10_gram269_run0Rows.map Grid.ofRows
private theorem box30328_10_gram269_run0_eq : (box30328_10_gram268_left.bind (run row30328Orientation.signs 1 0xb052)) = box30328_10_gram269_run0 := by decide +kernel

private theorem box30328_10_gram269_run : box30328_10_gram268_left.bind (run row30328Orientation.signs 1 0xb052) = box30328_10_gram269_run0 :=
  box30328_10_gram269_run0_eq

private def box30328_10_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram269_run0 0 0 0 7 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram269_left : Option (Grid 12) := box30328_10_gram269_leftRows.map Grid.ofRows
private theorem box30328_10_gram269_left_eq : splitChild? row30328Orientation.signs box30328_10_gram269_run0 0 0 0 7 (135756195730783) false = box30328_10_gram269_left := by decide +kernel

private def box30328_10_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram269_run0 0 0 0 7 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram269_right : Option (Grid 12) := box30328_10_gram269_rightRows.map Grid.ofRows
private theorem box30328_10_gram269_right_eq : splitChild? row30328Orientation.signs box30328_10_gram269_run0 0 0 0 7 (135756195730783) true = box30328_10_gram269_right := by decide +kernel

private theorem box30328_10_gram270_run : box30328_10_gram269_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram269_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram269_left

private def box30328_10_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram269_left 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram270_left : Option (Grid 12) := box30328_10_gram270_leftRows.map Grid.ofRows
private theorem box30328_10_gram270_left_eq : splitChild? row30328Orientation.signs box30328_10_gram269_left 0 0 5 7 (-183565563210422) false = box30328_10_gram270_left := by decide +kernel

private def box30328_10_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram269_left 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram270_right : Option (Grid 12) := box30328_10_gram270_rightRows.map Grid.ofRows
private theorem box30328_10_gram270_right_eq : splitChild? row30328Orientation.signs box30328_10_gram269_left 0 0 5 7 (-183565563210422) true = box30328_10_gram270_right := by decide +kernel

private def box30328_10_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram270_left.bind (run row30328Orientation.signs 32 0x76206073706360526370763063b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a051a6b0a1b0b3a0b2a0b0736572a072b0526052a051b3a072b5a1b5b2a5b0a5ba756572a3726372a07232707250))).map Grid.toRows)
private def box30328_10_gram271_run0 : Option (Grid 12) := box30328_10_gram271_run0Rows.map Grid.ofRows
private theorem box30328_10_gram271_run0_eq : (box30328_10_gram270_left.bind (run row30328Orientation.signs 32 0x76206073706360526370763063b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a051a6b0a1b0b3a0b2a0b0736572a072b0526052a051b3a072b5a1b5b2a5b0a5ba756572a3726372a07232707250)) = box30328_10_gram271_run0 := by decide +kernel

private def box30328_10_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram271_run0.bind (run row30328Orientation.signs 15 0x76206073706360526370763063b88653657265b0865063b853b772b565a2))).map Grid.toRows)
private def box30328_10_gram271_run32 : Option (Grid 12) := box30328_10_gram271_run32Rows.map Grid.ofRows
private theorem box30328_10_gram271_run32_eq : (box30328_10_gram271_run0.bind (run row30328Orientation.signs 15 0x76206073706360526370763063b88653657265b0865063b853b772b565a2)) = box30328_10_gram271_run32 := by decide +kernel

private theorem box30328_10_gram271_run : box30328_10_gram270_left.bind (run row30328Orientation.signs 47 0x76206073706360526370763063b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a051a6b0a1b0b3a0b2a0b0736572a072b0526052a051b3a072b5a1b5b2a5b0a5ba756572a3726372a07232707250) = box30328_10_gram271_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x76206073706360526370763063b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a051a6b0a1b0b3a0b2a0b0736572a072b0526052a051b3a072b5a1b5b2a5b0a5ba756572a3726372a07232707250 box30328_10_gram271_run0_eq (box30328_10_gram271_run32_eq)

def box30328_10_gram271 : Tree 12 := .close 47 0x76206073706360526370763063b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a051a6b0a1b0b3a0b2a0b0736572a072b0526052a051b3a072b5a1b5b2a5b0a5ba756572a3726372a07232707250
private theorem box30328_10_gram271_checked : box30328_10_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram270_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram271_run (by decide +kernel)

private def box30328_10_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram270_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0a0b5b073b3a2a372b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram272_run0 : Option (Grid 12) := box30328_10_gram272_run0Rows.map Grid.ofRows
private theorem box30328_10_gram272_run0_eq : (box30328_10_gram270_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0a0b5b073b3a2a372b052327072b5a1b5b2a5ba75)) = box30328_10_gram272_run0 := by decide +kernel

private theorem box30328_10_gram272_run : box30328_10_gram270_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0a0b5b073b3a2a372b052327072b5a1b5b2a5ba75) = box30328_10_gram272_run0 :=
  box30328_10_gram272_run0_eq

private def box30328_10_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram272_run0 0 0 0 5 (124078931581473) false).map Grid.toRows)
private def box30328_10_gram272_left : Option (Grid 12) := box30328_10_gram272_leftRows.map Grid.ofRows
private theorem box30328_10_gram272_left_eq : splitChild? row30328Orientation.signs box30328_10_gram272_run0 0 0 0 5 (124078931581473) false = box30328_10_gram272_left := by decide +kernel

private def box30328_10_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram272_run0 0 0 0 5 (124078931581473) true).map Grid.toRows)
private def box30328_10_gram272_right : Option (Grid 12) := box30328_10_gram272_rightRows.map Grid.ofRows
private theorem box30328_10_gram272_right_eq : splitChild? row30328Orientation.signs box30328_10_gram272_run0 0 0 0 5 (124078931581473) true = box30328_10_gram272_right := by decide +kernel

private def box30328_10_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram272_left.bind (run row30328Orientation.signs 32 0x86535362635285326532321063b882b6658363728650315082305320321063b853b772b531a580536572a372a1726072b37086505310b210321053b731b772b571a5b0736572a1726072b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a03270b250b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a071203120b210a0b5a372b052a051327072502150))).map Grid.toRows)
private def box30328_10_gram273_run0 : Option (Grid 12) := box30328_10_gram273_run0Rows.map Grid.ofRows
private theorem box30328_10_gram273_run0_eq : (box30328_10_gram272_left.bind (run row30328Orientation.signs 32 0x86535362635285326532321063b882b6658363728650315082305320321063b853b772b531a580536572a372a1726072b37086505310b210321053b731b772b571a5b0736572a1726072b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a03270b250b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a071203120b210a0b5a372b052a051327072502150)) = box30328_10_gram273_run0 := by decide +kernel

private def box30328_10_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram273_run0.bind (run row30328Orientation.signs 32 0x86535362635285326532321063b882b6658363728650315082305320321063b853b772b531a580536572a372a1726072b37086505310b210321053b731b772b571a5b0736572a1726072b3a0b250))).map Grid.toRows)
private def box30328_10_gram273_run32 : Option (Grid 12) := box30328_10_gram273_run32Rows.map Grid.ofRows
private theorem box30328_10_gram273_run32_eq : (box30328_10_gram273_run0.bind (run row30328Orientation.signs 32 0x86535362635285326532321063b882b6658363728650315082305320321063b853b772b531a580536572a372a1726072b37086505310b210321053b731b772b571a5b0736572a1726072b3a0b250)) = box30328_10_gram273_run32 := by decide +kernel

private def box30328_10_gram273_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram273_run32.bind (run row30328Orientation.signs 7 0x86535362635285326532321063b8))).map Grid.toRows)
private def box30328_10_gram273_run64 : Option (Grid 12) := box30328_10_gram273_run64Rows.map Grid.ofRows
private theorem box30328_10_gram273_run64_eq : (box30328_10_gram273_run32.bind (run row30328Orientation.signs 7 0x86535362635285326532321063b8)) = box30328_10_gram273_run64 := by decide +kernel

private theorem box30328_10_gram273_run : box30328_10_gram272_left.bind (run row30328Orientation.signs 71 0x86535362635285326532321063b882b6658363728650315082305320321063b853b772b531a580536572a372a1726072b37086505310b210321053b731b772b571a5b0736572a1726072b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a03270b250b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a071203120b210a0b5a372b052a051327072502150) = box30328_10_gram273_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x86535362635285326532321063b882b6658363728650315082305320321063b853b772b531a580536572a372a1726072b37086505310b210321053b731b772b571a5b0736572a1726072b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a03270b250b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a071203120b210a0b5a372b052a051327072502150 box30328_10_gram273_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x86535362635285326532321063b882b6658363728650315082305320321063b853b772b531a580536572a372a1726072b37086505310b210321053b731b772b571a5b0736572a1726072b3a0b250 box30328_10_gram273_run32_eq (box30328_10_gram273_run64_eq))

def box30328_10_gram273 : Tree 12 := .close 71 0x86535362635285326532321063b882b6658363728650315082305320321063b853b772b531a580536572a372a1726072b37086505310b210321053b731b772b571a5b0736572a1726072b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a03270b250b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a071203120b210a0b5a372b052a051327072502150
private theorem box30328_10_gram273_checked : box30328_10_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram272_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram273_run (by decide +kernel)

private def box30328_10_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram272_right.bind (run row30328Orientation.signs 32 0x80b68073876286526052865082b66583867380738753825363725310321063b88650315080738753317260528230531072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073b052a051a1b0b3a0b210b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052327072502150))).map Grid.toRows)
private def box30328_10_gram274_run0 : Option (Grid 12) := box30328_10_gram274_run0Rows.map Grid.ofRows
private theorem box30328_10_gram274_run0_eq : (box30328_10_gram272_right.bind (run row30328Orientation.signs 32 0x80b68073876286526052865082b66583867380738753825363725310321063b88650315080738753317260528230531072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073b052a051a1b0b3a0b210b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052327072502150)) = box30328_10_gram274_run0 := by decide +kernel

private def box30328_10_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram274_run0.bind (run row30328Orientation.signs 31 0x80b68073876286526052865082b66583867380738753825363725310321063b88650315080738753317260528230531072b56572317232a0b25053b772b5))).map Grid.toRows)
private def box30328_10_gram274_run32 : Option (Grid 12) := box30328_10_gram274_run32Rows.map Grid.ofRows
private theorem box30328_10_gram274_run32_eq : (box30328_10_gram274_run0.bind (run row30328Orientation.signs 31 0x80b68073876286526052865082b66583867380738753825363725310321063b88650315080738753317260528230531072b56572317232a0b25053b772b5)) = box30328_10_gram274_run32 := by decide +kernel

private theorem box30328_10_gram274_run : box30328_10_gram272_right.bind (run row30328Orientation.signs 63 0x80b68073876286526052865082b66583867380738753825363725310321063b88650315080738753317260528230531072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073b052a051a1b0b3a0b210b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052327072502150) = box30328_10_gram274_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x80b68073876286526052865082b66583867380738753825363725310321063b88650315080738753317260528230531072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073b052a051a1b0b3a0b210b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052327072502150 box30328_10_gram274_run0_eq (box30328_10_gram274_run32_eq)

def box30328_10_gram274 : Tree 12 := .close 63 0x80b68073876286526052865082b66583867380738753825363725310321063b88650315080738753317260528230531072b56572317232a0b25053b772b571a5b073a372a051a1b0b3a072a032a0b250a0b5b073b052a051a1b0b3a0b210b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052327072502150
private theorem box30328_10_gram274_checked : box30328_10_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram272_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram274_run (by decide +kernel)

def box30328_10_gram272 : Tree 12 := .split 14 0xb073b3a0b073b3a0a0b5b073b3a2a372b052327072b5a1b5b2a5ba75 0 5 (124078931581473) box30328_10_gram273 box30328_10_gram274
private theorem box30328_10_gram272_checked : box30328_10_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram270_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram272_run box30328_10_gram272_left_eq box30328_10_gram272_right_eq box30328_10_gram273_checked box30328_10_gram274_checked

def box30328_10_gram270 : Tree 12 := .split 0 0x0 5 7 (-183565563210422) box30328_10_gram271 box30328_10_gram272
private theorem box30328_10_gram270_checked : box30328_10_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram269_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram270_run box30328_10_gram270_left_eq box30328_10_gram270_right_eq box30328_10_gram271_checked box30328_10_gram272_checked

private def box30328_10_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram269_right.bind (run row30328Orientation.signs 32 0x60b8b08780b6b073807360738763706387b0b3a087308630763063b880b6b0736073b052b3a0b2a06370865063b8b073b0526052b3a0b2a08650b2a7b0a5a07380736572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_10_gram275_run0 : Option (Grid 12) := box30328_10_gram275_run0Rows.map Grid.ofRows
private theorem box30328_10_gram275_run0_eq : (box30328_10_gram269_right.bind (run row30328Orientation.signs 32 0x60b8b08780b6b073807360738763706387b0b3a087308630763063b880b6b0736073b052b3a0b2a06370865063b8b073b0526052b3a0b2a08650b2a7b0a5a07380736572a3726372a0726072327072507230)) = box30328_10_gram275_run0 := by decide +kernel

private def box30328_10_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram275_run0.bind (run row30328Orientation.signs 9 0x60b8b08780b6b073807360738763706387b0))).map Grid.toRows)
private def box30328_10_gram275_run32 : Option (Grid 12) := box30328_10_gram275_run32Rows.map Grid.ofRows
private theorem box30328_10_gram275_run32_eq : (box30328_10_gram275_run0.bind (run row30328Orientation.signs 9 0x60b8b08780b6b073807360738763706387b0)) = box30328_10_gram275_run32 := by decide +kernel

private theorem box30328_10_gram275_run : box30328_10_gram269_right.bind (run row30328Orientation.signs 41 0x60b8b08780b6b073807360738763706387b0b3a087308630763063b880b6b0736073b052b3a0b2a06370865063b8b073b0526052b3a0b2a08650b2a7b0a5a07380736572a3726372a0726072327072507230) = box30328_10_gram275_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x60b8b08780b6b073807360738763706387b0b3a087308630763063b880b6b0736073b052b3a0b2a06370865063b8b073b0526052b3a0b2a08650b2a7b0a5a07380736572a3726372a0726072327072507230 box30328_10_gram275_run0_eq (box30328_10_gram275_run32_eq)

def box30328_10_gram275 : Tree 12 := .close 41 0x60b8b08780b6b073807360738763706387b0b3a087308630763063b880b6b0736073b052b3a0b2a06370865063b8b073b0526052b3a0b2a08650b2a7b0a5a07380736572a3726372a0726072327072507230
private theorem box30328_10_gram275_checked : box30328_10_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram269_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram275_run (by decide +kernel)

def box30328_10_gram269 : Tree 12 := .split 1 0xb052 0 7 (135756195730783) box30328_10_gram270 box30328_10_gram275
private theorem box30328_10_gram269_checked : box30328_10_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram268_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram269_run box30328_10_gram269_left_eq box30328_10_gram269_right_eq box30328_10_gram270_checked box30328_10_gram275_checked

private def box30328_10_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram268_right.bind (run row30328Orientation.signs 2 0x327072b5))).map Grid.toRows)
private def box30328_10_gram276_run0 : Option (Grid 12) := box30328_10_gram276_run0Rows.map Grid.ofRows
private theorem box30328_10_gram276_run0_eq : (box30328_10_gram268_right.bind (run row30328Orientation.signs 2 0x327072b5)) = box30328_10_gram276_run0 := by decide +kernel

private theorem box30328_10_gram276_run : box30328_10_gram268_right.bind (run row30328Orientation.signs 2 0x327072b5) = box30328_10_gram276_run0 :=
  box30328_10_gram276_run0_eq

private def box30328_10_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram276_run0 0 0 0 7 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram276_left : Option (Grid 12) := box30328_10_gram276_leftRows.map Grid.ofRows
private theorem box30328_10_gram276_left_eq : splitChild? row30328Orientation.signs box30328_10_gram276_run0 0 0 0 7 (135756195730783) false = box30328_10_gram276_left := by decide +kernel

private def box30328_10_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram276_run0 0 0 0 7 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram276_right : Option (Grid 12) := box30328_10_gram276_rightRows.map Grid.ofRows
private theorem box30328_10_gram276_right_eq : splitChild? row30328Orientation.signs box30328_10_gram276_run0 0 0 0 7 (135756195730783) true = box30328_10_gram276_right := by decide +kernel

private def box30328_10_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram276_left.bind (run row30328Orientation.signs 6 0xa37232a0a0b5a372b0527250))).map Grid.toRows)
private def box30328_10_gram277_run0 : Option (Grid 12) := box30328_10_gram277_run0Rows.map Grid.ofRows
private theorem box30328_10_gram277_run0_eq : (box30328_10_gram276_left.bind (run row30328Orientation.signs 6 0xa37232a0a0b5a372b0527250)) = box30328_10_gram277_run0 := by decide +kernel

private theorem box30328_10_gram277_run : box30328_10_gram276_left.bind (run row30328Orientation.signs 6 0xa37232a0a0b5a372b0527250) = box30328_10_gram277_run0 :=
  box30328_10_gram277_run0_eq

private def box30328_10_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram277_run0 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram277_left : Option (Grid 12) := box30328_10_gram277_leftRows.map Grid.ofRows
private theorem box30328_10_gram277_left_eq : splitChild? row30328Orientation.signs box30328_10_gram277_run0 0 0 5 7 (-183565563210422) false = box30328_10_gram277_left := by decide +kernel

private def box30328_10_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram277_run0 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram277_right : Option (Grid 12) := box30328_10_gram277_rightRows.map Grid.ofRows
private theorem box30328_10_gram277_right_eq : splitChild? row30328Orientation.signs box30328_10_gram277_run0 0 0 5 7 (-183565563210422) true = box30328_10_gram277_right := by decide +kernel

private def box30328_10_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram277_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram278_run0 : Option (Grid 12) := box30328_10_gram278_run0Rows.map Grid.ofRows
private theorem box30328_10_gram278_run0_eq : (box30328_10_gram277_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram278_run0 := by decide +kernel

private theorem box30328_10_gram278_run : box30328_10_gram277_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram278_run0 :=
  box30328_10_gram278_run0_eq

def box30328_10_gram278 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram278_checked : box30328_10_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram277_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram278_run (by decide +kernel)

private def box30328_10_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram277_right.bind (run row30328Orientation.signs 25 0x53b772b571a56052a1b0b3a0b2a0b0736572a372b3a072b5a0b5a372b052b2a032a0a0b5a372b052b2a032a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_10_gram279_run0 : Option (Grid 12) := box30328_10_gram279_run0Rows.map Grid.ofRows
private theorem box30328_10_gram279_run0_eq : (box30328_10_gram277_right.bind (run row30328Orientation.signs 25 0x53b772b571a56052a1b0b3a0b2a0b0736572a372b3a072b5a0b5a372b052b2a032a0a0b5a372b052b2a032a0a0b5b0a5ba75)) = box30328_10_gram279_run0 := by decide +kernel

private theorem box30328_10_gram279_run : box30328_10_gram277_right.bind (run row30328Orientation.signs 25 0x53b772b571a56052a1b0b3a0b2a0b0736572a372b3a072b5a0b5a372b052b2a032a0a0b5a372b052b2a032a0a0b5b0a5ba75) = box30328_10_gram279_run0 :=
  box30328_10_gram279_run0_eq

private def box30328_10_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram279_run0 0 0 0 5 (147433459880093) false).map Grid.toRows)
private def box30328_10_gram279_left : Option (Grid 12) := box30328_10_gram279_leftRows.map Grid.ofRows
private theorem box30328_10_gram279_left_eq : splitChild? row30328Orientation.signs box30328_10_gram279_run0 0 0 0 5 (147433459880093) false = box30328_10_gram279_left := by decide +kernel

private def box30328_10_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram279_run0 0 0 0 5 (147433459880093) true).map Grid.toRows)
private def box30328_10_gram279_right : Option (Grid 12) := box30328_10_gram279_rightRows.map Grid.ofRows
private theorem box30328_10_gram279_right_eq : splitChild? row30328Orientation.signs box30328_10_gram279_run0 0 0 0 5 (147433459880093) true = box30328_10_gram279_right := by decide +kernel

private def box30328_10_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram279_left.bind (run row30328Orientation.signs 32 0x763063b88652605265a0865082b66583825332a08650531063b880738753a253a37263723172605265a032a08650531080738753a6726572a372317265a032a08230531072b580738753a3723172a6b0b2a032a031205310a0b53172b052a05132a02150))).map Grid.toRows)
private def box30328_10_gram280_run0 : Option (Grid 12) := box30328_10_gram280_run0Rows.map Grid.ofRows
private theorem box30328_10_gram280_run0_eq : (box30328_10_gram279_left.bind (run row30328Orientation.signs 32 0x763063b88652605265a0865082b66583825332a08650531063b880738753a253a37263723172605265a032a08650531080738753a6726572a372317265a032a08230531072b580738753a3723172a6b0b2a032a031205310a0b53172b052a05132a02150)) = box30328_10_gram280_run0 := by decide +kernel

private def box30328_10_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram280_run0.bind (run row30328Orientation.signs 18 0x763063b88652605265a0865082b66583825332a08650531063b880738753a253a3726372))).map Grid.toRows)
private def box30328_10_gram280_run32 : Option (Grid 12) := box30328_10_gram280_run32Rows.map Grid.ofRows
private theorem box30328_10_gram280_run32_eq : (box30328_10_gram280_run0.bind (run row30328Orientation.signs 18 0x763063b88652605265a0865082b66583825332a08650531063b880738753a253a3726372)) = box30328_10_gram280_run32 := by decide +kernel

private theorem box30328_10_gram280_run : box30328_10_gram279_left.bind (run row30328Orientation.signs 50 0x763063b88652605265a0865082b66583825332a08650531063b880738753a253a37263723172605265a032a08650531080738753a6726572a372317265a032a08230531072b580738753a3723172a6b0b2a032a031205310a0b53172b052a05132a02150) = box30328_10_gram280_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x763063b88652605265a0865082b66583825332a08650531063b880738753a253a37263723172605265a032a08650531080738753a6726572a372317265a032a08230531072b580738753a3723172a6b0b2a032a031205310a0b53172b052a05132a02150 box30328_10_gram280_run0_eq (box30328_10_gram280_run32_eq)

def box30328_10_gram280 : Tree 12 := .close 50 0x763063b88652605265a0865082b66583825332a08650531063b880738753a253a37263723172605265a032a08650531080738753a6726572a372317265a032a08230531072b580738753a3723172a6b0b2a032a031205310a0b53172b052a05132a02150
private theorem box30328_10_gram280_checked : box30328_10_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram279_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram280_run (by decide +kernel)

private def box30328_10_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram279_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram281_run0 : Option (Grid 12) := box30328_10_gram281_run0Rows.map Grid.ofRows
private theorem box30328_10_gram281_run0_eq : (box30328_10_gram279_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram281_run0 := by decide +kernel

private theorem box30328_10_gram281_run : box30328_10_gram279_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram281_run0 :=
  box30328_10_gram281_run0_eq

def box30328_10_gram281 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram281_checked : box30328_10_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram279_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram281_run (by decide +kernel)

def box30328_10_gram279 : Tree 12 := .split 25 0x53b772b571a56052a1b0b3a0b2a0b0736572a372b3a072b5a0b5a372b052b2a032a0a0b5a372b052b2a032a0a0b5b0a5ba75 0 5 (147433459880093) box30328_10_gram280 box30328_10_gram281
private theorem box30328_10_gram279_checked : box30328_10_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram277_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram279_run box30328_10_gram279_left_eq box30328_10_gram279_right_eq box30328_10_gram280_checked box30328_10_gram281_checked

def box30328_10_gram277 : Tree 12 := .split 6 0xa37232a0a0b5a372b0527250 5 7 (-183565563210422) box30328_10_gram278 box30328_10_gram279
private theorem box30328_10_gram277_checked : box30328_10_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram276_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram277_run box30328_10_gram277_left_eq box30328_10_gram277_right_eq box30328_10_gram278_checked box30328_10_gram279_checked

private def box30328_10_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram276_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram282_run0 : Option (Grid 12) := box30328_10_gram282_run0Rows.map Grid.ofRows
private theorem box30328_10_gram282_run0_eq : (box30328_10_gram276_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram282_run0 := by decide +kernel

private theorem box30328_10_gram282_run : box30328_10_gram276_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram282_run0 :=
  box30328_10_gram282_run0_eq

def box30328_10_gram282 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram282_checked : box30328_10_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram276_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram282_run (by decide +kernel)

def box30328_10_gram276 : Tree 12 := .split 2 0x327072b5 0 7 (135756195730783) box30328_10_gram277 box30328_10_gram282
private theorem box30328_10_gram276_checked : box30328_10_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram268_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram276_run box30328_10_gram276_left_eq box30328_10_gram276_right_eq box30328_10_gram277_checked box30328_10_gram282_checked

def box30328_10_gram268 : Tree 12 := .split 2 0xb2a5ba75 0 5 (135756195730783) box30328_10_gram269 box30328_10_gram276
theorem box30328_10_gram268_checked : box30328_10_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram267_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram268_run box30328_10_gram268_left_eq box30328_10_gram268_right_eq box30328_10_gram269_checked box30328_10_gram276_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
