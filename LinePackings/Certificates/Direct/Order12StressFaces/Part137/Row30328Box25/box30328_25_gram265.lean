module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram245_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram265_run0 : Option (Grid 12) := box30328_25_gram265_run0Rows.map Grid.ofRows
private theorem box30328_25_gram265_run0_eq : (box30328_25_gram245_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_25_gram265_run0 := by decide +kernel

private theorem box30328_25_gram265_run : box30328_25_gram245_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_25_gram265_run0 :=
  box30328_25_gram265_run0_eq

private def box30328_25_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram265_run0 0 0 0 7 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram265_left : Option (Grid 12) := box30328_25_gram265_leftRows.map Grid.ofRows
private theorem box30328_25_gram265_left_eq : splitChild? row30328Orientation.signs box30328_25_gram265_run0 0 0 0 7 (106521794291261) false = box30328_25_gram265_left := by decide +kernel

private def box30328_25_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram265_run0 0 0 0 7 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram265_right : Option (Grid 12) := box30328_25_gram265_rightRows.map Grid.ofRows
private theorem box30328_25_gram265_right_eq : splitChild? row30328Orientation.signs box30328_25_gram265_run0 0 0 0 7 (106521794291261) true = box30328_25_gram265_right := by decide +kernel

private theorem box30328_25_gram266_run : box30328_25_gram265_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram265_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram265_left

private def box30328_25_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram265_left 0 0 0 5 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram266_left : Option (Grid 12) := box30328_25_gram266_leftRows.map Grid.ofRows
private theorem box30328_25_gram266_left_eq : splitChild? row30328Orientation.signs box30328_25_gram265_left 0 0 0 5 (129203739988456) false = box30328_25_gram266_left := by decide +kernel

private def box30328_25_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram265_left 0 0 0 5 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram266_right : Option (Grid 12) := box30328_25_gram266_rightRows.map Grid.ofRows
private theorem box30328_25_gram266_right_eq : splitChild? row30328Orientation.signs box30328_25_gram265_left 0 0 0 5 (129203739988456) true = box30328_25_gram266_right := by decide +kernel

private def box30328_25_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram266_left.bind (run row30328Orientation.signs 22 0xb370b073b3a0a372a0723270721072b571a5a172b052b271a0513120721071a5b0a5a17271207210a0512150))).map Grid.toRows)
private def box30328_25_gram267_run0 : Option (Grid 12) := box30328_25_gram267_run0Rows.map Grid.ofRows
private theorem box30328_25_gram267_run0_eq : (box30328_25_gram266_left.bind (run row30328Orientation.signs 22 0xb370b073b3a0a372a0723270721072b571a5a172b052b271a0513120721071a5b0a5a17271207210a0512150)) = box30328_25_gram267_run0 := by decide +kernel

private theorem box30328_25_gram267_run : box30328_25_gram266_left.bind (run row30328Orientation.signs 22 0xb370b073b3a0a372a0723270721072b571a5a172b052b271a0513120721071a5b0a5a17271207210a0512150) = box30328_25_gram267_run0 :=
  box30328_25_gram267_run0_eq

private def box30328_25_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram267_run0 0 0 5 7 (-177828829693727) false).map Grid.toRows)
private def box30328_25_gram267_left : Option (Grid 12) := box30328_25_gram267_leftRows.map Grid.ofRows
private theorem box30328_25_gram267_left_eq : splitChild? row30328Orientation.signs box30328_25_gram267_run0 0 0 5 7 (-177828829693727) false = box30328_25_gram267_left := by decide +kernel

private def box30328_25_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram267_run0 0 0 5 7 (-177828829693727) true).map Grid.toRows)
private def box30328_25_gram267_right : Option (Grid 12) := box30328_25_gram267_rightRows.map Grid.ofRows
private theorem box30328_25_gram267_right_eq : splitChild? row30328Orientation.signs box30328_25_gram267_run0 0 0 5 7 (-177828829693727) true = box30328_25_gram267_right := by decide +kernel

private def box30328_25_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram267_left.bind (run row30328Orientation.signs 32 0x8063638286726352805260528732763263b860b882b665838673827380738762873263b882b682536372b07186a08230532032108073a8538753a672a0726072317071207210a3b753b731b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_25_gram268_run0 : Option (Grid 12) := box30328_25_gram268_run0Rows.map Grid.ofRows
private theorem box30328_25_gram268_run0_eq : (box30328_25_gram267_left.bind (run row30328Orientation.signs 32 0x8063638286726352805260528732763263b860b882b665838673827380738762873263b882b682536372b07186a08230532032108073a8538753a672a0726072317071207210a3b753b731b7a8b572b571a5ba75)) = box30328_25_gram268_run0 := by decide +kernel

private def box30328_25_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram268_run0.bind (run row30328Orientation.signs 10 0x8063638286726352805260528732763263b860b8))).map Grid.toRows)
private def box30328_25_gram268_run32 : Option (Grid 12) := box30328_25_gram268_run32Rows.map Grid.ofRows
private theorem box30328_25_gram268_run32_eq : (box30328_25_gram268_run0.bind (run row30328Orientation.signs 10 0x8063638286726352805260528732763263b860b8)) = box30328_25_gram268_run32 := by decide +kernel

private theorem box30328_25_gram268_run : box30328_25_gram267_left.bind (run row30328Orientation.signs 42 0x8063638286726352805260528732763263b860b882b665838673827380738762873263b882b682536372b07186a08230532032108073a8538753a672a0726072317071207210a3b753b731b7a8b572b571a5ba75) = box30328_25_gram268_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x8063638286726352805260528732763263b860b882b665838673827380738762873263b882b682536372b07186a08230532032108073a8538753a672a0726072317071207210a3b753b731b7a8b572b571a5ba75 box30328_25_gram268_run0_eq (box30328_25_gram268_run32_eq)

def box30328_25_gram268 : Tree 12 := .close 42 0x8063638286726352805260528732763263b860b882b665838673827380738762873263b882b682536372b07186a08230532032108073a8538753a672a0726072317071207210a3b753b731b7a8b572b571a5ba75
private theorem box30328_25_gram268_checked : box30328_25_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram267_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram268_run (by decide +kernel)

private def box30328_25_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram267_right.bind (run row30328Orientation.signs 23 0x82b6b265658386538253637265b08650823053203210807387536072b271b07131707120721053b731b772b571a5))).map Grid.toRows)
private def box30328_25_gram269_run0 : Option (Grid 12) := box30328_25_gram269_run0Rows.map Grid.ofRows
private theorem box30328_25_gram269_run0_eq : (box30328_25_gram267_right.bind (run row30328Orientation.signs 23 0x82b6b265658386538253637265b08650823053203210807387536072b271b07131707120721053b731b772b571a5)) = box30328_25_gram269_run0 := by decide +kernel

private theorem box30328_25_gram269_run : box30328_25_gram267_right.bind (run row30328Orientation.signs 23 0x82b6b265658386538253637265b08650823053203210807387536072b271b07131707120721053b731b772b571a5) = box30328_25_gram269_run0 :=
  box30328_25_gram269_run0_eq

def box30328_25_gram269 : Tree 12 := .close 23 0x82b6b265658386538253637265b08650823053203210807387536072b271b07131707120721053b731b772b571a5
private theorem box30328_25_gram269_checked : box30328_25_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram267_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram269_run (by decide +kernel)

def box30328_25_gram267 : Tree 12 := .split 22 0xb370b073b3a0a372a0723270721072b571a5a172b052b271a0513120721071a5b0a5a17271207210a0512150 5 7 (-177828829693727) box30328_25_gram268 box30328_25_gram269
private theorem box30328_25_gram267_checked : box30328_25_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram266_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram267_run box30328_25_gram267_left_eq box30328_25_gram267_right_eq box30328_25_gram268_checked box30328_25_gram269_checked

private def box30328_25_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram266_right.bind (run row30328Orientation.signs 32 0xb370b073b37071b0b3a0b073a372a072b3a072a032a0b073a372a072a051b3a072a0327072b5a372a172a072b052b271a05172a0327072b5a0b5a172b052b271a05171b072a03120a0b571a5b0a5a172b052b271a051a1b071b072a0a0b571a5b0a5a172b052a051a1b0b2a072a07120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_25_gram270_run0 : Option (Grid 12) := box30328_25_gram270_run0Rows.map Grid.ofRows
private theorem box30328_25_gram270_run0_eq : (box30328_25_gram266_right.bind (run row30328Orientation.signs 32 0xb370b073b37071b0b3a0b073a372a072b3a072a032a0b073a372a072a051b3a072a0327072b5a372a172a072b052b271a05172a0327072b5a0b5a172b052b271a05171b072a03120a0b571a5b0a5a172b052b271a051a1b071b072a0a0b571a5b0a5a172b052a051a1b0b2a072a07120a0b5b0a5b052a0512150)) = box30328_25_gram270_run0 := by decide +kernel

private def box30328_25_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram270_run0.bind (run row30328Orientation.signs 29 0xb370b073b37071b0b3a0b073a372a072b3a072a032a0b073a372a072a051b3a072a0327072b5a372a172a072b052b271a05172a0327072b5a0b5))).map Grid.toRows)
private def box30328_25_gram270_run32 : Option (Grid 12) := box30328_25_gram270_run32Rows.map Grid.ofRows
private theorem box30328_25_gram270_run32_eq : (box30328_25_gram270_run0.bind (run row30328Orientation.signs 29 0xb370b073b37071b0b3a0b073a372a072b3a072a032a0b073a372a072a051b3a072a0327072b5a372a172a072b052b271a05172a0327072b5a0b5)) = box30328_25_gram270_run32 := by decide +kernel

private theorem box30328_25_gram270_run : box30328_25_gram266_right.bind (run row30328Orientation.signs 61 0xb370b073b37071b0b3a0b073a372a072b3a072a032a0b073a372a072a051b3a072a0327072b5a372a172a072b052b271a05172a0327072b5a0b5a172b052b271a05171b072a03120a0b571a5b0a5a172b052b271a051a1b071b072a0a0b571a5b0a5a172b052a051a1b0b2a072a07120a0b5b0a5b052a0512150) = box30328_25_gram270_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0xb370b073b37071b0b3a0b073a372a072b3a072a032a0b073a372a072a051b3a072a0327072b5a372a172a072b052b271a05172a0327072b5a0b5a172b052b271a05171b072a03120a0b571a5b0a5a172b052b271a051a1b071b072a0a0b571a5b0a5a172b052a051a1b0b2a072a07120a0b5b0a5b052a0512150 box30328_25_gram270_run0_eq (box30328_25_gram270_run32_eq)

private def box30328_25_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram270_run32 0 0 5 7 (-177828829693727) false).map Grid.toRows)
private def box30328_25_gram270_left : Option (Grid 12) := box30328_25_gram270_leftRows.map Grid.ofRows
private theorem box30328_25_gram270_left_eq : splitChild? row30328Orientation.signs box30328_25_gram270_run32 0 0 5 7 (-177828829693727) false = box30328_25_gram270_left := by decide +kernel

private def box30328_25_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram270_run32 0 0 5 7 (-177828829693727) true).map Grid.toRows)
private def box30328_25_gram270_right : Option (Grid 12) := box30328_25_gram270_rightRows.map Grid.ofRows
private theorem box30328_25_gram270_right_eq : splitChild? row30328Orientation.signs box30328_25_gram270_run32 0 0 5 7 (-177828829693727) true = box30328_25_gram270_right := by decide +kernel

private def box30328_25_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram270_left.bind (run row30328Orientation.signs 32 0x706360526370763063b865878765658360738653538260528732653263b882b66583865365726372653272a063b8a2538253a372637286a0823032108073a8538753a672607272a03170a3b753b731b7a8b572b5a0b571a5ba75))).map Grid.toRows)
private def box30328_25_gram271_run0 : Option (Grid 12) := box30328_25_gram271_run0Rows.map Grid.ofRows
private theorem box30328_25_gram271_run0_eq : (box30328_25_gram270_left.bind (run row30328Orientation.signs 32 0x706360526370763063b865878765658360738653538260528732653263b882b66583865365726372653272a063b8a2538253a372637286a0823032108073a8538753a672607272a03170a3b753b731b7a8b572b5a0b571a5ba75)) = box30328_25_gram271_run0 := by decide +kernel

private def box30328_25_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram271_run0.bind (run row30328Orientation.signs 13 0x706360526370763063b865878765658360738653538260528732))).map Grid.toRows)
private def box30328_25_gram271_run32 : Option (Grid 12) := box30328_25_gram271_run32Rows.map Grid.ofRows
private theorem box30328_25_gram271_run32_eq : (box30328_25_gram271_run0.bind (run row30328Orientation.signs 13 0x706360526370763063b865878765658360738653538260528732)) = box30328_25_gram271_run32 := by decide +kernel

private theorem box30328_25_gram271_run : box30328_25_gram270_left.bind (run row30328Orientation.signs 45 0x706360526370763063b865878765658360738653538260528732653263b882b66583865365726372653272a063b8a2538253a372637286a0823032108073a8538753a672607272a03170a3b753b731b7a8b572b5a0b571a5ba75) = box30328_25_gram271_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x706360526370763063b865878765658360738653538260528732653263b882b66583865365726372653272a063b8a2538253a372637286a0823032108073a8538753a672607272a03170a3b753b731b7a8b572b5a0b571a5ba75 box30328_25_gram271_run0_eq (box30328_25_gram271_run32_eq)

def box30328_25_gram271 : Tree 12 := .close 45 0x706360526370763063b865878765658360738653538260528732653263b882b66583865365726372653272a063b8a2538253a372637286a0823032108073a8538753a672607272a03170a3b753b731b7a8b572b5a0b571a5ba75
private theorem box30328_25_gram271_checked : box30328_25_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram270_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram271_run (by decide +kernel)

private def box30328_25_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram270_right.bind (run row30328Orientation.signs 32 0x80b6b0868076608576836583867380736372876260528732653272a063b882b66583a253825363a26572a3726372a6b086a08230531032108073a8538753a672a0726072b071317071207210a3b753b731b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_25_gram272_run0 : Option (Grid 12) := box30328_25_gram272_run0Rows.map Grid.ofRows
private theorem box30328_25_gram272_run0_eq : (box30328_25_gram270_right.bind (run row30328Orientation.signs 32 0x80b6b0868076608576836583867380736372876260528732653272a063b882b66583a253825363a26572a3726372a6b086a08230531032108073a8538753a672a0726072b071317071207210a3b753b731b7a8b572b571a5ba75)) = box30328_25_gram272_run0 := by decide +kernel

private def box30328_25_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram272_run0.bind (run row30328Orientation.signs 13 0x80b6b08680766085768365838673807363728762605287326532))).map Grid.toRows)
private def box30328_25_gram272_run32 : Option (Grid 12) := box30328_25_gram272_run32Rows.map Grid.ofRows
private theorem box30328_25_gram272_run32_eq : (box30328_25_gram272_run0.bind (run row30328Orientation.signs 13 0x80b6b08680766085768365838673807363728762605287326532)) = box30328_25_gram272_run32 := by decide +kernel

private theorem box30328_25_gram272_run : box30328_25_gram270_right.bind (run row30328Orientation.signs 45 0x80b6b0868076608576836583867380736372876260528732653272a063b882b66583a253825363a26572a3726372a6b086a08230531032108073a8538753a672a0726072b071317071207210a3b753b731b7a8b572b571a5ba75) = box30328_25_gram272_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x80b6b0868076608576836583867380736372876260528732653272a063b882b66583a253825363a26572a3726372a6b086a08230531032108073a8538753a672a0726072b071317071207210a3b753b731b7a8b572b571a5ba75 box30328_25_gram272_run0_eq (box30328_25_gram272_run32_eq)

def box30328_25_gram272 : Tree 12 := .close 45 0x80b6b0868076608576836583867380736372876260528732653272a063b882b66583a253825363a26572a3726372a6b086a08230531032108073a8538753a672a0726072b071317071207210a3b753b731b7a8b572b571a5ba75
private theorem box30328_25_gram272_checked : box30328_25_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram270_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram272_run (by decide +kernel)

def box30328_25_gram270 : Tree 12 := .split 61 0xb370b073b37071b0b3a0b073a372a072b3a072a032a0b073a372a072a051b3a072a0327072b5a372a172a072b052b271a05172a0327072b5a0b5a172b052b271a05171b072a03120a0b571a5b0a5a172b052b271a051a1b071b072a0a0b571a5b0a5a172b052a051a1b0b2a072a07120a0b5b0a5b052a0512150 5 7 (-177828829693727) box30328_25_gram271 box30328_25_gram272
private theorem box30328_25_gram270_checked : box30328_25_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram266_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram270_run box30328_25_gram270_left_eq box30328_25_gram270_right_eq box30328_25_gram271_checked box30328_25_gram272_checked

def box30328_25_gram266 : Tree 12 := .split 0 0x0 0 5 (129203739988456) box30328_25_gram267 box30328_25_gram270
private theorem box30328_25_gram266_checked : box30328_25_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram265_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram266_run box30328_25_gram266_left_eq box30328_25_gram266_right_eq box30328_25_gram267_checked box30328_25_gram270_checked

private def box30328_25_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram265_right.bind (run row30328Orientation.signs 13 0x3270a372a07272a03270a07272a0b0a5a0736372a07232707230))).map Grid.toRows)
private def box30328_25_gram273_run0 : Option (Grid 12) := box30328_25_gram273_run0Rows.map Grid.ofRows
private theorem box30328_25_gram273_run0_eq : (box30328_25_gram265_right.bind (run row30328Orientation.signs 13 0x3270a372a07272a03270a07272a0b0a5a0736372a07232707230)) = box30328_25_gram273_run0 := by decide +kernel

private theorem box30328_25_gram273_run : box30328_25_gram265_right.bind (run row30328Orientation.signs 13 0x3270a372a07272a03270a07272a0b0a5a0736372a07232707230) = box30328_25_gram273_run0 :=
  box30328_25_gram273_run0_eq

private def box30328_25_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram273_run0 0 0 0 5 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram273_left : Option (Grid 12) := box30328_25_gram273_leftRows.map Grid.ofRows
private theorem box30328_25_gram273_left_eq : splitChild? row30328Orientation.signs box30328_25_gram273_run0 0 0 0 5 (129203739988456) false = box30328_25_gram273_left := by decide +kernel

private def box30328_25_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram273_run0 0 0 0 5 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram273_right : Option (Grid 12) := box30328_25_gram273_rightRows.map Grid.ofRows
private theorem box30328_25_gram273_right_eq : splitChild? row30328Orientation.signs box30328_25_gram273_run0 0 0 0 5 (129203739988456) true = box30328_25_gram273_right := by decide +kernel

private def box30328_25_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram273_left.bind (run row30328Orientation.signs 32 0xb3706370b250b073b370b073b052a051b3a0b210b073a372a172a0726072b052b271a051b3a072a032a0a12071a5b073a372a172a072a051b3a072a0a12071203120b052a0512150))).map Grid.toRows)
private def box30328_25_gram274_run0 : Option (Grid 12) := box30328_25_gram274_run0Rows.map Grid.ofRows
private theorem box30328_25_gram274_run0_eq : (box30328_25_gram273_left.bind (run row30328Orientation.signs 32 0xb3706370b250b073b370b073b052a051b3a0b210b073a372a172a0726072b052b271a051b3a072a032a0a12071a5b073a372a172a072a051b3a072a0a12071203120b052a0512150)) = box30328_25_gram274_run0 := by decide +kernel

private def box30328_25_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram274_run0.bind (run row30328Orientation.signs 4 0xb3706370b250b073))).map Grid.toRows)
private def box30328_25_gram274_run32 : Option (Grid 12) := box30328_25_gram274_run32Rows.map Grid.ofRows
private theorem box30328_25_gram274_run32_eq : (box30328_25_gram274_run0.bind (run row30328Orientation.signs 4 0xb3706370b250b073)) = box30328_25_gram274_run32 := by decide +kernel

private theorem box30328_25_gram274_run : box30328_25_gram273_left.bind (run row30328Orientation.signs 36 0xb3706370b250b073b370b073b052a051b3a0b210b073a372a172a0726072b052b271a051b3a072a032a0a12071a5b073a372a172a072a051b3a072a0a12071203120b052a0512150) = box30328_25_gram274_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0xb3706370b250b073b370b073b052a051b3a0b210b073a372a172a0726072b052b271a051b3a072a032a0a12071a5b073a372a172a072a051b3a072a0a12071203120b052a0512150 box30328_25_gram274_run0_eq (box30328_25_gram274_run32_eq)

private def box30328_25_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram274_run32 0 0 5 7 (-177828829693727) false).map Grid.toRows)
private def box30328_25_gram274_left : Option (Grid 12) := box30328_25_gram274_leftRows.map Grid.ofRows
private theorem box30328_25_gram274_left_eq : splitChild? row30328Orientation.signs box30328_25_gram274_run32 0 0 5 7 (-177828829693727) false = box30328_25_gram274_left := by decide +kernel

private def box30328_25_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram274_run32 0 0 5 7 (-177828829693727) true).map Grid.toRows)
private def box30328_25_gram274_right : Option (Grid 12) := box30328_25_gram274_rightRows.map Grid.ofRows
private theorem box30328_25_gram274_right_eq : splitChild? row30328Orientation.signs box30328_25_gram274_run32 0 0 5 7 (-177828829693727) true = box30328_25_gram274_right := by decide +kernel

private def box30328_25_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram274_left.bind (run row30328Orientation.signs 32 0x8520827672b576858675b265658380735382805263708730652032108276317687656583607386538052637087306520612063b882b660738653805265b06370652063b882b6607386538253321063b8317286a06370823032108073a8538753a6726572a37261723172a0726072321053b731b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_25_gram275_run0 : Option (Grid 12) := box30328_25_gram275_run0Rows.map Grid.ofRows
private theorem box30328_25_gram275_run0_eq : (box30328_25_gram274_left.bind (run row30328Orientation.signs 32 0x8520827672b576858675b265658380735382805263708730652032108276317687656583607386538052637087306520612063b882b660738653805265b06370652063b882b6607386538253321063b8317286a06370823032108073a8538753a6726572a37261723172a0726072321053b731b7a8b572b571a5ba75)) = box30328_25_gram275_run0 := by decide +kernel

private def box30328_25_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram275_run0.bind (run row30328Orientation.signs 30 0x8520827672b576858675b265658380735382805263708730652032108276317687656583607386538052637087306520612063b882b6607386538052))).map Grid.toRows)
private def box30328_25_gram275_run32 : Option (Grid 12) := box30328_25_gram275_run32Rows.map Grid.ofRows
private theorem box30328_25_gram275_run32_eq : (box30328_25_gram275_run0.bind (run row30328Orientation.signs 30 0x8520827672b576858675b265658380735382805263708730652032108276317687656583607386538052637087306520612063b882b6607386538052)) = box30328_25_gram275_run32 := by decide +kernel

private theorem box30328_25_gram275_run : box30328_25_gram274_left.bind (run row30328Orientation.signs 62 0x8520827672b576858675b265658380735382805263708730652032108276317687656583607386538052637087306520612063b882b660738653805265b06370652063b882b6607386538253321063b8317286a06370823032108073a8538753a6726572a37261723172a0726072321053b731b7a8b572b571a5ba75) = box30328_25_gram275_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x8520827672b576858675b265658380735382805263708730652032108276317687656583607386538052637087306520612063b882b660738653805265b06370652063b882b6607386538253321063b8317286a06370823032108073a8538753a6726572a37261723172a0726072321053b731b7a8b572b571a5ba75 box30328_25_gram275_run0_eq (box30328_25_gram275_run32_eq)

def box30328_25_gram275 : Tree 12 := .close 62 0x8520827672b576858675b265658380735382805263708730652032108276317687656583607386538052637087306520612063b882b660738653805265b06370652063b882b6607386538253321063b8317286a06370823032108073a8538753a6726572a37261723172a0726072321053b731b7a8b572b571a5ba75
private theorem box30328_25_gram275_checked : box30328_25_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram274_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram275_run (by decide +kernel)

private def box30328_25_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram274_right.bind (run row30328Orientation.signs 31 0x856385626352653263b882b665838253637286a05310321063b8867382738073a8538753a672a07260723170531072103210a3b753b731b7a8b571a5ba75))).map Grid.toRows)
private def box30328_25_gram276_run0 : Option (Grid 12) := box30328_25_gram276_run0Rows.map Grid.ofRows
private theorem box30328_25_gram276_run0_eq : (box30328_25_gram274_right.bind (run row30328Orientation.signs 31 0x856385626352653263b882b665838253637286a05310321063b8867382738073a8538753a672a07260723170531072103210a3b753b731b7a8b571a5ba75)) = box30328_25_gram276_run0 := by decide +kernel

private theorem box30328_25_gram276_run : box30328_25_gram274_right.bind (run row30328Orientation.signs 31 0x856385626352653263b882b665838253637286a05310321063b8867382738073a8538753a672a07260723170531072103210a3b753b731b7a8b571a5ba75) = box30328_25_gram276_run0 :=
  box30328_25_gram276_run0_eq

def box30328_25_gram276 : Tree 12 := .close 31 0x856385626352653263b882b665838253637286a05310321063b8867382738073a8538753a672a07260723170531072103210a3b753b731b7a8b571a5ba75
private theorem box30328_25_gram276_checked : box30328_25_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram274_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram276_run (by decide +kernel)

def box30328_25_gram274 : Tree 12 := .split 36 0xb3706370b250b073b370b073b052a051b3a0b210b073a372a172a0726072b052b271a051b3a072a032a0a12071a5b073a372a172a072a051b3a072a0a12071203120b052a0512150 5 7 (-177828829693727) box30328_25_gram275 box30328_25_gram276
private theorem box30328_25_gram274_checked : box30328_25_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram273_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram274_run box30328_25_gram274_left_eq box30328_25_gram274_right_eq box30328_25_gram275_checked box30328_25_gram276_checked

private def box30328_25_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram273_right.bind (run row30328Orientation.signs 32 0xb370b073a051a1b0b3a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a072b052a051b3a0b2a072a0b0a5a372a172a072b052a051b2a072a071a5b0a5a172b052a051a12071203120a072327072502150))).map Grid.toRows)
private def box30328_25_gram277_run0 : Option (Grid 12) := box30328_25_gram277_run0Rows.map Grid.ofRows
private theorem box30328_25_gram277_run0_eq : (box30328_25_gram273_right.bind (run row30328Orientation.signs 32 0xb370b073a051a1b0b3a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a072b052a051b3a0b2a072a0b0a5a372a172a072b052a051b2a072a071a5b0a5a172b052a051a12071203120a072327072502150)) = box30328_25_gram277_run0 := by decide +kernel

private def box30328_25_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram277_run0.bind (run row30328Orientation.signs 10 0xb370b073a051a1b0b3a0b073a372a072b052a051))).map Grid.toRows)
private def box30328_25_gram277_run32 : Option (Grid 12) := box30328_25_gram277_run32Rows.map Grid.ofRows
private theorem box30328_25_gram277_run32_eq : (box30328_25_gram277_run0.bind (run row30328Orientation.signs 10 0xb370b073a051a1b0b3a0b073a372a072b052a051)) = box30328_25_gram277_run32 := by decide +kernel

private theorem box30328_25_gram277_run : box30328_25_gram273_right.bind (run row30328Orientation.signs 42 0xb370b073a051a1b0b3a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a072b052a051b3a0b2a072a0b0a5a372a172a072b052a051b2a072a071a5b0a5a172b052a051a12071203120a072327072502150) = box30328_25_gram277_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0xb370b073a051a1b0b3a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a072b052a051b3a0b2a072a0b0a5a372a172a072b052a051b2a072a071a5b0a5a172b052a051a12071203120a072327072502150 box30328_25_gram277_run0_eq (box30328_25_gram277_run32_eq)

private def box30328_25_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram277_run32 0 0 5 7 (-177828829693727) false).map Grid.toRows)
private def box30328_25_gram277_left : Option (Grid 12) := box30328_25_gram277_leftRows.map Grid.ofRows
private theorem box30328_25_gram277_left_eq : splitChild? row30328Orientation.signs box30328_25_gram277_run32 0 0 5 7 (-177828829693727) false = box30328_25_gram277_left := by decide +kernel

private def box30328_25_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram277_run32 0 0 5 7 (-177828829693727) true).map Grid.toRows)
private def box30328_25_gram277_right : Option (Grid 12) := box30328_25_gram277_rightRows.map Grid.ofRows
private theorem box30328_25_gram277_right_eq : splitChild? row30328Orientation.signs box30328_25_gram277_run32 0 0 5 7 (-177828829693727) true = box30328_25_gram277_right := by decide +kernel

private def box30328_25_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram277_left.bind (run row30328Orientation.signs 32 0x708676858765658380736073856370638653538287628052605287327632853265326370763063b8827665836073865382536372605287326532321063b882b6658386a063703170823053b78073a853875363a2a37231726052a6b0b2a032a0b37053b7a8b5a0b571a5b0a5ba75a6726572a3726072327072507150))).map Grid.toRows)
private def box30328_25_gram278_run0 : Option (Grid 12) := box30328_25_gram278_run0Rows.map Grid.ofRows
private theorem box30328_25_gram278_run0_eq : (box30328_25_gram277_left.bind (run row30328Orientation.signs 32 0x708676858765658380736073856370638653538287628052605287327632853265326370763063b8827665836073865382536372605287326532321063b882b6658386a063703170823053b78073a853875363a2a37231726052a6b0b2a032a0b37053b7a8b5a0b571a5b0a5ba75a6726572a3726072327072507150)) = box30328_25_gram278_run0 := by decide +kernel

private def box30328_25_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram278_run0.bind (run row30328Orientation.signs 30 0x708676858765658380736073856370638653538287628052605287327632853265326370763063b88276658360738653825363726052873265323210))).map Grid.toRows)
private def box30328_25_gram278_run32 : Option (Grid 12) := box30328_25_gram278_run32Rows.map Grid.ofRows
private theorem box30328_25_gram278_run32_eq : (box30328_25_gram278_run0.bind (run row30328Orientation.signs 30 0x708676858765658380736073856370638653538287628052605287327632853265326370763063b88276658360738653825363726052873265323210)) = box30328_25_gram278_run32 := by decide +kernel

private theorem box30328_25_gram278_run : box30328_25_gram277_left.bind (run row30328Orientation.signs 62 0x708676858765658380736073856370638653538287628052605287327632853265326370763063b8827665836073865382536372605287326532321063b882b6658386a063703170823053b78073a853875363a2a37231726052a6b0b2a032a0b37053b7a8b5a0b571a5b0a5ba75a6726572a3726072327072507150) = box30328_25_gram278_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x708676858765658380736073856370638653538287628052605287327632853265326370763063b8827665836073865382536372605287326532321063b882b6658386a063703170823053b78073a853875363a2a37231726052a6b0b2a032a0b37053b7a8b5a0b571a5b0a5ba75a6726572a3726072327072507150 box30328_25_gram278_run0_eq (box30328_25_gram278_run32_eq)

def box30328_25_gram278 : Tree 12 := .close 62 0x708676858765658380736073856370638653538287628052605287327632853265326370763063b8827665836073865382536372605287326532321063b882b6658386a063703170823053b78073a853875363a2a37231726052a6b0b2a032a0b37053b7a8b5a0b571a5b0a5ba75a6726572a3726072327072507150
private theorem box30328_25_gram278_checked : box30328_25_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram277_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram278_run (by decide +kernel)

private def box30328_25_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram277_right.bind (run row30328Orientation.signs 26 0x7063605263b865838653637265325310321063b886a031708073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75))).map Grid.toRows)
private def box30328_25_gram279_run0 : Option (Grid 12) := box30328_25_gram279_run0Rows.map Grid.ofRows
private theorem box30328_25_gram279_run0_eq : (box30328_25_gram277_right.bind (run row30328Orientation.signs 26 0x7063605263b865838653637265325310321063b886a031708073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75)) = box30328_25_gram279_run0 := by decide +kernel

private theorem box30328_25_gram279_run : box30328_25_gram277_right.bind (run row30328Orientation.signs 26 0x7063605263b865838653637265325310321063b886a031708073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75) = box30328_25_gram279_run0 :=
  box30328_25_gram279_run0_eq

def box30328_25_gram279 : Tree 12 := .close 26 0x7063605263b865838653637265325310321063b886a031708073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75
private theorem box30328_25_gram279_checked : box30328_25_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram277_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram279_run (by decide +kernel)

def box30328_25_gram277 : Tree 12 := .split 42 0xb370b073a051a1b0b3a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a072b052a051b3a0b2a072a0b0a5a372a172a072b052a051b2a072a071a5b0a5a172b052a051a12071203120a072327072502150 5 7 (-177828829693727) box30328_25_gram278 box30328_25_gram279
private theorem box30328_25_gram277_checked : box30328_25_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram273_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram277_run box30328_25_gram277_left_eq box30328_25_gram277_right_eq box30328_25_gram278_checked box30328_25_gram279_checked

def box30328_25_gram273 : Tree 12 := .split 13 0x3270a372a07272a03270a07272a0b0a5a0736372a07232707230 0 5 (129203739988456) box30328_25_gram274 box30328_25_gram277
private theorem box30328_25_gram273_checked : box30328_25_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram265_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram273_run box30328_25_gram273_left_eq box30328_25_gram273_right_eq box30328_25_gram274_checked box30328_25_gram277_checked

def box30328_25_gram265 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 7 (106521794291261) box30328_25_gram266 box30328_25_gram273
theorem box30328_25_gram265_checked : box30328_25_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram245_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram265_run box30328_25_gram265_left_eq box30328_25_gram265_right_eq box30328_25_gram266_checked box30328_25_gram273_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
