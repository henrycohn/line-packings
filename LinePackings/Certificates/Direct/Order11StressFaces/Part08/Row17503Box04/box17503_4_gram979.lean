module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram979_run : box17503_4_gram978_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram978_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram978_left

private def box17503_4_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram978_left 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram979_left : Option (Grid 11) := box17503_4_gram979_leftRows.map Grid.ofRows
private theorem box17503_4_gram979_left_eq : splitChild? row17503Orientation.signs box17503_4_gram978_left 0 0 1 8 (121934801418028) false = box17503_4_gram979_left := by decide +kernel

private def box17503_4_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram978_left 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram979_right : Option (Grid 11) := box17503_4_gram979_rightRows.map Grid.ofRows
private theorem box17503_4_gram979_right_eq : splitChild? row17503Orientation.signs box17503_4_gram978_left 0 0 1 8 (121934801418028) true = box17503_4_gram979_right := by decide +kernel

private def box17503_4_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram979_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram980_run0 : Option (Grid 11) := box17503_4_gram980_run0Rows.map Grid.ofRows
private theorem box17503_4_gram980_run0_eq : (box17503_4_gram979_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram980_run0 := by decide +kernel

private theorem box17503_4_gram980_run : box17503_4_gram979_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram980_run0 :=
  box17503_4_gram980_run0_eq

private def box17503_4_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram980_run0 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram980_left : Option (Grid 11) := box17503_4_gram980_leftRows.map Grid.ofRows
private theorem box17503_4_gram980_left_eq : splitChild? row17503Orientation.signs box17503_4_gram980_run0 0 0 1 10 (183551131428281) false = box17503_4_gram980_left := by decide +kernel

private def box17503_4_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram980_run0 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram980_right : Option (Grid 11) := box17503_4_gram980_rightRows.map Grid.ofRows
private theorem box17503_4_gram980_right_eq : splitChild? row17503Orientation.signs box17503_4_gram980_run0 0 0 1 10 (183551131428281) true = box17503_4_gram980_right := by decide +kernel

private def box17503_4_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram980_left.bind (run row17503Orientation.signs 7 0x51a454a191a451a454a151a4a081))).map Grid.toRows)
private def box17503_4_gram981_run0 : Option (Grid 11) := box17503_4_gram981_run0Rows.map Grid.ofRows
private theorem box17503_4_gram981_run0_eq : (box17503_4_gram980_left.bind (run row17503Orientation.signs 7 0x51a454a191a451a454a151a4a081)) = box17503_4_gram981_run0 := by decide +kernel

private theorem box17503_4_gram981_run : box17503_4_gram980_left.bind (run row17503Orientation.signs 7 0x51a454a191a451a454a151a4a081) = box17503_4_gram981_run0 :=
  box17503_4_gram981_run0_eq

private def box17503_4_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram981_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram981_left : Option (Grid 11) := box17503_4_gram981_leftRows.map Grid.ofRows
private theorem box17503_4_gram981_left_eq : splitChild? row17503Orientation.signs box17503_4_gram981_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram981_left := by decide +kernel

private def box17503_4_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram981_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram981_right : Option (Grid 11) := box17503_4_gram981_rightRows.map Grid.ofRows
private theorem box17503_4_gram981_right_eq : splitChild? row17503Orientation.signs box17503_4_gram981_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram981_right := by decide +kernel

private def box17503_4_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram981_left.bind (run row17503Orientation.signs 8 0x321021a0a28591a4a98182a0a28591a4605254a1a98182a0a25053a851a850a891a484a1a981a381))).map Grid.toRows)
private def box17503_4_gram982_run0 : Option (Grid 11) := box17503_4_gram982_run0Rows.map Grid.ofRows
private theorem box17503_4_gram982_run0_eq : (box17503_4_gram981_left.bind (run row17503Orientation.signs 8 0x321021a0a28591a4a98182a0a28591a4605254a1a98182a0a25053a851a850a891a484a1a981a381)) = box17503_4_gram982_run0 := by decide +kernel

private def box17503_4_gram982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram982_run0.bind (run row17503Orientation.signs 8 0x321021a0a28591a4a98182a0a28591a4605254a1a98182a0))).map Grid.toRows)
private def box17503_4_gram982_run8 : Option (Grid 11) := box17503_4_gram982_run8Rows.map Grid.ofRows
private theorem box17503_4_gram982_run8_eq : (box17503_4_gram982_run0.bind (run row17503Orientation.signs 8 0x321021a0a28591a4a98182a0a28591a4605254a1a98182a0)) = box17503_4_gram982_run8 := by decide +kernel

private def box17503_4_gram982_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram982_run8.bind (run row17503Orientation.signs 4 0x321021a0a28591a4))).map Grid.toRows)
private def box17503_4_gram982_run16 : Option (Grid 11) := box17503_4_gram982_run16Rows.map Grid.ofRows
private theorem box17503_4_gram982_run16_eq : (box17503_4_gram982_run8.bind (run row17503Orientation.signs 4 0x321021a0a28591a4)) = box17503_4_gram982_run16 := by decide +kernel

private theorem box17503_4_gram982_run : box17503_4_gram981_left.bind (run row17503Orientation.signs 20 0x321021a0a28591a4a98182a0a28591a4605254a1a98182a0a25053a851a850a891a484a1a981a381) = box17503_4_gram982_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321021a0a28591a4a98182a0a28591a4605254a1a98182a0a25053a851a850a891a484a1a981a381 box17503_4_gram982_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a0a28591a4a98182a0a28591a4605254a1a98182a0 box17503_4_gram982_run8_eq (box17503_4_gram982_run16_eq))

private def box17503_4_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram982_run16 0 0 1 8 (109529425110978) false).map Grid.toRows)
private def box17503_4_gram982_left : Option (Grid 11) := box17503_4_gram982_leftRows.map Grid.ofRows
private theorem box17503_4_gram982_left_eq : splitChild? row17503Orientation.signs box17503_4_gram982_run16 0 0 1 8 (109529425110978) false = box17503_4_gram982_left := by decide +kernel

private def box17503_4_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram982_run16 0 0 1 8 (109529425110978) true).map Grid.toRows)
private def box17503_4_gram982_right : Option (Grid 11) := box17503_4_gram982_rightRows.map Grid.ofRows
private theorem box17503_4_gram982_right_eq : splitChild? row17503Orientation.signs box17503_4_gram982_run16 0 0 1 8 (109529425110978) true = box17503_4_gram982_right := by decide +kernel

private def box17503_4_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram982_left.bind (run row17503Orientation.signs 8 0x321032a921a991a4a94393814381a9209184908492a39083a943906284a192a1a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_4_gram983_run0 : Option (Grid 11) := box17503_4_gram983_run0Rows.map Grid.ofRows
private theorem box17503_4_gram983_run0_eq : (box17503_4_gram982_left.bind (run row17503Orientation.signs 8 0x321032a921a991a4a94393814381a9209184908492a39083a943906284a192a1a981a38193814381a08140818031)) = box17503_4_gram983_run0 := by decide +kernel

private def box17503_4_gram983_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram983_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a4a94393814381a9209184908492a39083a943906284a1))).map Grid.toRows)
private def box17503_4_gram983_run8 : Option (Grid 11) := box17503_4_gram983_run8Rows.map Grid.ofRows
private theorem box17503_4_gram983_run8_eq : (box17503_4_gram983_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a4a94393814381a9209184908492a39083a943906284a1)) = box17503_4_gram983_run8 := by decide +kernel

private def box17503_4_gram983_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram983_run8.bind (run row17503Orientation.signs 7 0x321032a921a991a4a94393814381))).map Grid.toRows)
private def box17503_4_gram983_run16 : Option (Grid 11) := box17503_4_gram983_run16Rows.map Grid.ofRows
private theorem box17503_4_gram983_run16_eq : (box17503_4_gram983_run8.bind (run row17503Orientation.signs 7 0x321032a921a991a4a94393814381)) = box17503_4_gram983_run16 := by decide +kernel

private theorem box17503_4_gram983_run : box17503_4_gram982_left.bind (run row17503Orientation.signs 23 0x321032a921a991a4a94393814381a9209184908492a39083a943906284a192a1a981a38193814381a08140818031) = box17503_4_gram983_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a991a4a94393814381a9209184908492a39083a943906284a192a1a981a38193814381a08140818031 box17503_4_gram983_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a991a4a94393814381a9209184908492a39083a943906284a1 box17503_4_gram983_run8_eq (box17503_4_gram983_run16_eq))

def box17503_4_gram983 : Tree 11 := .close 23 0x321032a921a991a4a94393814381a9209184908492a39083a943906284a192a1a981a38193814381a08140818031
private theorem box17503_4_gram983_checked : box17503_4_gram983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram982_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram983_run (by decide +kernel)

private def box17503_4_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram982_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a9439381438191a8a985954384a1a38193814381))).map Grid.toRows)
private def box17503_4_gram984_run0 : Option (Grid 11) := box17503_4_gram984_run0Rows.map Grid.ofRows
private theorem box17503_4_gram984_run0_eq : (box17503_4_gram982_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a9439381438191a8a985954384a1a38193814381)) = box17503_4_gram984_run0 := by decide +kernel

private def box17503_4_gram984_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram984_run0.bind (run row17503Orientation.signs 7 0x321032a921a993a891a4a9439381))).map Grid.toRows)
private def box17503_4_gram984_run8 : Option (Grid 11) := box17503_4_gram984_run8Rows.map Grid.ofRows
private theorem box17503_4_gram984_run8_eq : (box17503_4_gram984_run0.bind (run row17503Orientation.signs 7 0x321032a921a993a891a4a9439381)) = box17503_4_gram984_run8 := by decide +kernel

private theorem box17503_4_gram984_run : box17503_4_gram982_right.bind (run row17503Orientation.signs 15 0x321032a921a993a891a4a9439381438191a8a985954384a1a38193814381) = box17503_4_gram984_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a891a4a9439381438191a8a985954384a1a38193814381 box17503_4_gram984_run0_eq (box17503_4_gram984_run8_eq)

def box17503_4_gram984 : Tree 11 := .close 15 0x321032a921a993a891a4a9439381438191a8a985954384a1a38193814381
private theorem box17503_4_gram984_checked : box17503_4_gram984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram982_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram984_run (by decide +kernel)

def box17503_4_gram982 : Tree 11 := .split 20 0x321021a0a28591a4a98182a0a28591a4605254a1a98182a0a25053a851a850a891a484a1a981a381 1 8 (109529425110978) box17503_4_gram983 box17503_4_gram984
private theorem box17503_4_gram982_checked : box17503_4_gram982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram981_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram982_run box17503_4_gram982_left_eq box17503_4_gram982_right_eq box17503_4_gram983_checked box17503_4_gram984_checked

private def box17503_4_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram981_right.bind (run row17503Orientation.signs 8 0x9062a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a3819381a081))).map Grid.toRows)
private def box17503_4_gram985_run0 : Option (Grid 11) := box17503_4_gram985_run0Rows.map Grid.ofRows
private theorem box17503_4_gram985_run0_eq : (box17503_4_gram981_right.bind (run row17503Orientation.signs 8 0x9062a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a3819381a081)) = box17503_4_gram985_run0 := by decide +kernel

private def box17503_4_gram985_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram985_run0.bind (run row17503Orientation.signs 8 0x9062a285928582a0a2859543605254a1438182a0))).map Grid.toRows)
private def box17503_4_gram985_run8 : Option (Grid 11) := box17503_4_gram985_run8Rows.map Grid.ofRows
private theorem box17503_4_gram985_run8_eq : (box17503_4_gram985_run0.bind (run row17503Orientation.signs 8 0x9062a285928582a0a2859543605254a1438182a0)) = box17503_4_gram985_run8 := by decide +kernel

private def box17503_4_gram985_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram985_run8.bind (run row17503Orientation.signs 2 0x9062a285))).map Grid.toRows)
private def box17503_4_gram985_run16 : Option (Grid 11) := box17503_4_gram985_run16Rows.map Grid.ofRows
private theorem box17503_4_gram985_run16_eq : (box17503_4_gram985_run8.bind (run row17503Orientation.signs 2 0x9062a285)) = box17503_4_gram985_run16 := by decide +kernel

private theorem box17503_4_gram985_run : box17503_4_gram981_right.bind (run row17503Orientation.signs 18 0x9062a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a3819381a081) = box17503_4_gram985_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9062a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a3819381a081 box17503_4_gram985_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9062a285928582a0a2859543605254a1438182a0 box17503_4_gram985_run8_eq (box17503_4_gram985_run16_eq))

private def box17503_4_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram985_run16 0 0 1 8 (109529425110978) false).map Grid.toRows)
private def box17503_4_gram985_left : Option (Grid 11) := box17503_4_gram985_leftRows.map Grid.ofRows
private theorem box17503_4_gram985_left_eq : splitChild? row17503Orientation.signs box17503_4_gram985_run16 0 0 1 8 (109529425110978) false = box17503_4_gram985_left := by decide +kernel

private def box17503_4_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram985_run16 0 0 1 8 (109529425110978) true).map Grid.toRows)
private def box17503_4_gram985_right : Option (Grid 11) := box17503_4_gram985_rightRows.map Grid.ofRows
private theorem box17503_4_gram985_right_eq : splitChild? row17503Orientation.signs box17503_4_gram985_run16 0 0 1 8 (109529425110978) true = box17503_4_gram985_right := by decide +kernel

private def box17503_4_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram985_left.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a9209285918490849083954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_4_gram986_run0 : Option (Grid 11) := box17503_4_gram986_run0Rows.map Grid.ofRows
private theorem box17503_4_gram986_run0_eq : (box17503_4_gram985_left.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a9209285918490849083954384a140a193814381a0818031)) = box17503_4_gram986_run0 := by decide +kernel

private def box17503_4_gram986_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram986_run0.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a920928591849084))).map Grid.toRows)
private def box17503_4_gram986_run8 : Option (Grid 11) := box17503_4_gram986_run8Rows.map Grid.ofRows
private theorem box17503_4_gram986_run8_eq : (box17503_4_gram986_run0.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a920928591849084)) = box17503_4_gram986_run8 := by decide +kernel

private def box17503_4_gram986_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram986_run8.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_4_gram986_run16 : Option (Grid 11) := box17503_4_gram986_run16Rows.map Grid.ofRows
private theorem box17503_4_gram986_run16_eq : (box17503_4_gram986_run8.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_4_gram986_run16 := by decide +kernel

private theorem box17503_4_gram986_run : box17503_4_gram985_left.bind (run row17503Orientation.signs 18 0x905292a19081a94121a09180a9209285918490849083954384a140a193814381a0818031) = box17503_4_gram986_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905292a19081a94121a09180a9209285918490849083954384a140a193814381a0818031 box17503_4_gram986_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a19081a94121a09180a920928591849084 box17503_4_gram986_run8_eq (box17503_4_gram986_run16_eq))

def box17503_4_gram986 : Tree 11 := .close 18 0x905292a19081a94121a09180a9209285918490849083954384a140a193814381a0818031
private theorem box17503_4_gram986_checked : box17503_4_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram985_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram986_run (by decide +kernel)

private def box17503_4_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram985_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a2859285a943954354a19381438182a021a051a8918484a1a981a381a0818031))).map Grid.toRows)
private def box17503_4_gram987_run0 : Option (Grid 11) := box17503_4_gram987_run0Rows.map Grid.ofRows
private theorem box17503_4_gram987_run0_eq : (box17503_4_gram985_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a2859285a943954354a19381438182a021a051a8918484a1a981a381a0818031)) = box17503_4_gram987_run0 := by decide +kernel

private def box17503_4_gram987_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram987_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a2859285a943954354a19381438182a0))).map Grid.toRows)
private def box17503_4_gram987_run8 : Option (Grid 11) := box17503_4_gram987_run8Rows.map Grid.ofRows
private theorem box17503_4_gram987_run8_eq : (box17503_4_gram987_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a2859285a943954354a19381438182a0)) = box17503_4_gram987_run8 := by decide +kernel

private def box17503_4_gram987_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram987_run8.bind (run row17503Orientation.signs 6 0x321032a921a993a8a298a985))).map Grid.toRows)
private def box17503_4_gram987_run16 : Option (Grid 11) := box17503_4_gram987_run16Rows.map Grid.ofRows
private theorem box17503_4_gram987_run16_eq : (box17503_4_gram987_run8.bind (run row17503Orientation.signs 6 0x321032a921a993a8a298a985)) = box17503_4_gram987_run16 := by decide +kernel

private theorem box17503_4_gram987_run : box17503_4_gram985_right.bind (run row17503Orientation.signs 22 0x321032a921a993a8a298a985a2859285a943954354a19381438182a021a051a8918484a1a981a381a0818031) = box17503_4_gram987_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a993a8a298a985a2859285a943954354a19381438182a021a051a8918484a1a981a381a0818031 box17503_4_gram987_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a993a8a298a985a2859285a943954354a19381438182a0 box17503_4_gram987_run8_eq (box17503_4_gram987_run16_eq))

def box17503_4_gram987 : Tree 11 := .close 22 0x321032a921a993a8a298a985a2859285a943954354a19381438182a021a051a8918484a1a981a381a0818031
private theorem box17503_4_gram987_checked : box17503_4_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram985_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram987_run (by decide +kernel)

def box17503_4_gram985 : Tree 11 := .split 18 0x9062a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a3819381a081 1 8 (109529425110978) box17503_4_gram986 box17503_4_gram987
private theorem box17503_4_gram985_checked : box17503_4_gram985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram981_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram985_run box17503_4_gram985_left_eq box17503_4_gram985_right_eq box17503_4_gram986_checked box17503_4_gram987_checked

def box17503_4_gram981 : Tree 11 := .split 7 0x51a454a191a451a454a151a4a081 8 10 (-81023708771913) box17503_4_gram982 box17503_4_gram985
private theorem box17503_4_gram981_checked : box17503_4_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram980_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram981_run box17503_4_gram981_left_eq box17503_4_gram981_right_eq box17503_4_gram982_checked box17503_4_gram985_checked

private def box17503_4_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram980_right.bind (run row17503Orientation.signs 8 0x54a354a1438153a851a891a451a484a140a1a381a041a031))).map Grid.toRows)
private def box17503_4_gram988_run0 : Option (Grid 11) := box17503_4_gram988_run0Rows.map Grid.ofRows
private theorem box17503_4_gram988_run0_eq : (box17503_4_gram980_right.bind (run row17503Orientation.signs 8 0x54a354a1438153a851a891a451a484a140a1a381a041a031)) = box17503_4_gram988_run0 := by decide +kernel

private def box17503_4_gram988_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram988_run0.bind (run row17503Orientation.signs 4 0x54a354a1438153a8))).map Grid.toRows)
private def box17503_4_gram988_run8 : Option (Grid 11) := box17503_4_gram988_run8Rows.map Grid.ofRows
private theorem box17503_4_gram988_run8_eq : (box17503_4_gram988_run0.bind (run row17503Orientation.signs 4 0x54a354a1438153a8)) = box17503_4_gram988_run8 := by decide +kernel

private theorem box17503_4_gram988_run : box17503_4_gram980_right.bind (run row17503Orientation.signs 12 0x54a354a1438153a851a891a451a484a140a1a381a041a031) = box17503_4_gram988_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x54a354a1438153a851a891a451a484a140a1a381a041a031 box17503_4_gram988_run0_eq (box17503_4_gram988_run8_eq)

private def box17503_4_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram988_run8 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram988_left : Option (Grid 11) := box17503_4_gram988_leftRows.map Grid.ofRows
private theorem box17503_4_gram988_left_eq : splitChild? row17503Orientation.signs box17503_4_gram988_run8 0 0 8 10 (-81023708771913) false = box17503_4_gram988_left := by decide +kernel

private def box17503_4_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram988_run8 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram988_right : Option (Grid 11) := box17503_4_gram988_rightRows.map Grid.ofRows
private theorem box17503_4_gram988_right_eq : splitChild? row17503Orientation.signs box17503_4_gram988_run8 0 0 8 10 (-81023708771913) true = box17503_4_gram988_right := by decide +kernel

private def box17503_4_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram988_left.bind (run row17503Orientation.signs 8 0x605250a891a490a47183504387a184a1a981))).map Grid.toRows)
private def box17503_4_gram989_run0 : Option (Grid 11) := box17503_4_gram989_run0Rows.map Grid.ofRows
private theorem box17503_4_gram989_run0_eq : (box17503_4_gram988_left.bind (run row17503Orientation.signs 8 0x605250a891a490a47183504387a184a1a981)) = box17503_4_gram989_run0 := by decide +kernel

private def box17503_4_gram989_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram989_run0.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_4_gram989_run8 : Option (Grid 11) := box17503_4_gram989_run8Rows.map Grid.ofRows
private theorem box17503_4_gram989_run8_eq : (box17503_4_gram989_run0.bind (run row17503Orientation.signs 1 0x6052)) = box17503_4_gram989_run8 := by decide +kernel

private theorem box17503_4_gram989_run : box17503_4_gram988_left.bind (run row17503Orientation.signs 9 0x605250a891a490a47183504387a184a1a981) = box17503_4_gram989_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x605250a891a490a47183504387a184a1a981 box17503_4_gram989_run0_eq (box17503_4_gram989_run8_eq)

private def box17503_4_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram989_run8 0 0 1 8 (109529425110978) false).map Grid.toRows)
private def box17503_4_gram989_left : Option (Grid 11) := box17503_4_gram989_leftRows.map Grid.ofRows
private theorem box17503_4_gram989_left_eq : splitChild? row17503Orientation.signs box17503_4_gram989_run8 0 0 1 8 (109529425110978) false = box17503_4_gram989_left := by decide +kernel

private def box17503_4_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram989_run8 0 0 1 8 (109529425110978) true).map Grid.toRows)
private def box17503_4_gram989_right : Option (Grid 11) := box17503_4_gram989_rightRows.map Grid.ofRows
private theorem box17503_4_gram989_right_eq : splitChild? row17503Orientation.signs box17503_4_gram989_run8 0 0 1 8 (109529425110978) true = box17503_4_gram989_right := by decide +kernel

private def box17503_4_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram989_left.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a9439381438182a0a250215095a891a850a8a98591a495a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram990_run0 : Option (Grid 11) := box17503_4_gram990_run0Rows.map Grid.ofRows
private theorem box17503_4_gram990_run0_eq : (box17503_4_gram989_left.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a9439381438182a0a250215095a891a850a8a98591a495a3a94384a1a38193814381a0818031)) = box17503_4_gram990_run0 := by decide +kernel

private def box17503_4_gram990_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram990_run0.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a9439381438182a0a250215095a891a850a8a98591a4))).map Grid.toRows)
private def box17503_4_gram990_run8 : Option (Grid 11) := box17503_4_gram990_run8Rows.map Grid.ofRows
private theorem box17503_4_gram990_run8_eq : (box17503_4_gram990_run0.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a9439381438182a0a250215095a891a850a8a98591a4)) = box17503_4_gram990_run8 := by decide +kernel

private def box17503_4_gram990_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram990_run8.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a94393814381))).map Grid.toRows)
private def box17503_4_gram990_run16 : Option (Grid 11) := box17503_4_gram990_run16Rows.map Grid.ofRows
private theorem box17503_4_gram990_run16_eq : (box17503_4_gram990_run8.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a94393814381)) = box17503_4_gram990_run16 := by decide +kernel

private def box17503_4_gram990_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram990_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_4_gram990_run24 : Option (Grid 11) := box17503_4_gram990_run24Rows.map Grid.ofRows
private theorem box17503_4_gram990_run24_eq : (box17503_4_gram990_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_4_gram990_run24 := by decide +kernel

private theorem box17503_4_gram990_run : box17503_4_gram989_left.bind (run row17503Orientation.signs 26 0x321032a993a82198a285928591a4a9439381438182a0a250215095a891a850a8a98591a495a3a94384a1a38193814381a0818031) = box17503_4_gram990_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a993a82198a285928591a4a9439381438182a0a250215095a891a850a8a98591a495a3a94384a1a38193814381a0818031 box17503_4_gram990_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a993a82198a285928591a4a9439381438182a0a250215095a891a850a8a98591a4 box17503_4_gram990_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a993a82198a285928591a4a94393814381 box17503_4_gram990_run16_eq (box17503_4_gram990_run24_eq)))

def box17503_4_gram990 : Tree 11 := .close 26 0x321032a993a82198a285928591a4a9439381438182a0a250215095a891a850a8a98591a495a3a94384a1a38193814381a0818031
private theorem box17503_4_gram990_checked : box17503_4_gram990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram989_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram990_run (by decide +kernel)

private def box17503_4_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram989_right.bind (run row17503Orientation.signs 8 0x20966094608484a392a3a253905284a193819081927192316480a250215095a853a891a851a850a886a7a98591a451a495a354a37183a94387a140a19781a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram991_run0 : Option (Grid 11) := box17503_4_gram991_run0Rows.map Grid.ofRows
private theorem box17503_4_gram991_run0_eq : (box17503_4_gram989_right.bind (run row17503Orientation.signs 8 0x20966094608484a392a3a253905284a193819081927192316480a250215095a853a891a851a850a886a7a98591a451a495a354a37183a94387a140a19781a38193814381a0818031)) = box17503_4_gram991_run0 := by decide +kernel

private def box17503_4_gram991_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram991_run0.bind (run row17503Orientation.signs 8 0x20966094608484a392a3a253905284a193819081927192316480a250215095a853a891a851a850a886a7a98591a451a495a354a37183a943))).map Grid.toRows)
private def box17503_4_gram991_run8 : Option (Grid 11) := box17503_4_gram991_run8Rows.map Grid.ofRows
private theorem box17503_4_gram991_run8_eq : (box17503_4_gram991_run0.bind (run row17503Orientation.signs 8 0x20966094608484a392a3a253905284a193819081927192316480a250215095a853a891a851a850a886a7a98591a451a495a354a37183a943)) = box17503_4_gram991_run8 := by decide +kernel

private def box17503_4_gram991_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram991_run8.bind (run row17503Orientation.signs 8 0x20966094608484a392a3a253905284a193819081927192316480a250215095a853a891a851a850a8))).map Grid.toRows)
private def box17503_4_gram991_run16 : Option (Grid 11) := box17503_4_gram991_run16Rows.map Grid.ofRows
private theorem box17503_4_gram991_run16_eq : (box17503_4_gram991_run8.bind (run row17503Orientation.signs 8 0x20966094608484a392a3a253905284a193819081927192316480a250215095a853a891a851a850a8)) = box17503_4_gram991_run16 := by decide +kernel

private def box17503_4_gram991_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram991_run16.bind (run row17503Orientation.signs 8 0x20966094608484a392a3a253905284a19381908192719231))).map Grid.toRows)
private def box17503_4_gram991_run24 : Option (Grid 11) := box17503_4_gram991_run24Rows.map Grid.ofRows
private theorem box17503_4_gram991_run24_eq : (box17503_4_gram991_run16.bind (run row17503Orientation.signs 8 0x20966094608484a392a3a253905284a19381908192719231)) = box17503_4_gram991_run24 := by decide +kernel

private def box17503_4_gram991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram991_run24.bind (run row17503Orientation.signs 4 0x20966094608484a3))).map Grid.toRows)
private def box17503_4_gram991_run32 : Option (Grid 11) := box17503_4_gram991_run32Rows.map Grid.ofRows
private theorem box17503_4_gram991_run32_eq : (box17503_4_gram991_run24.bind (run row17503Orientation.signs 4 0x20966094608484a3)) = box17503_4_gram991_run32 := by decide +kernel

private theorem box17503_4_gram991_run : box17503_4_gram989_right.bind (run row17503Orientation.signs 36 0x20966094608484a392a3a253905284a193819081927192316480a250215095a853a891a851a850a886a7a98591a451a495a354a37183a94387a140a19781a38193814381a0818031) = box17503_4_gram991_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x20966094608484a392a3a253905284a193819081927192316480a250215095a853a891a851a850a886a7a98591a451a495a354a37183a94387a140a19781a38193814381a0818031 box17503_4_gram991_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x20966094608484a392a3a253905284a193819081927192316480a250215095a853a891a851a850a886a7a98591a451a495a354a37183a943 box17503_4_gram991_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x20966094608484a392a3a253905284a193819081927192316480a250215095a853a891a851a850a8 box17503_4_gram991_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x20966094608484a392a3a253905284a19381908192719231 box17503_4_gram991_run24_eq (box17503_4_gram991_run32_eq))))

def box17503_4_gram991 : Tree 11 := .close 36 0x20966094608484a392a3a253905284a193819081927192316480a250215095a853a891a851a850a886a7a98591a451a495a354a37183a94387a140a19781a38193814381a0818031
private theorem box17503_4_gram991_checked : box17503_4_gram991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram989_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram991_run (by decide +kernel)

def box17503_4_gram989 : Tree 11 := .split 9 0x605250a891a490a47183504387a184a1a981 1 8 (109529425110978) box17503_4_gram990 box17503_4_gram991
private theorem box17503_4_gram989_checked : box17503_4_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram988_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram989_run box17503_4_gram989_left_eq box17503_4_gram989_right_eq box17503_4_gram990_checked box17503_4_gram991_checked

private def box17503_4_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram988_right.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a25053a850a850a4a081))).map Grid.toRows)
private def box17503_4_gram992_run0 : Option (Grid 11) := box17503_4_gram992_run0Rows.map Grid.ofRows
private theorem box17503_4_gram992_run0_eq : (box17503_4_gram988_right.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a25053a850a850a4a081)) = box17503_4_gram992_run0 := by decide +kernel

private def box17503_4_gram992_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram992_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_4_gram992_run8 : Option (Grid 11) := box17503_4_gram992_run8Rows.map Grid.ofRows
private theorem box17503_4_gram992_run8_eq : (box17503_4_gram992_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_4_gram992_run8 := by decide +kernel

private theorem box17503_4_gram992_run : box17503_4_gram988_right.bind (run row17503Orientation.signs 9 0xa28591a4a98182a0a25053a850a850a4a081) = box17503_4_gram992_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28591a4a98182a0a25053a850a850a4a081 box17503_4_gram992_run0_eq (box17503_4_gram992_run8_eq)

private def box17503_4_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram992_run8 0 0 1 8 (109529425110978) false).map Grid.toRows)
private def box17503_4_gram992_left : Option (Grid 11) := box17503_4_gram992_leftRows.map Grid.ofRows
private theorem box17503_4_gram992_left_eq : splitChild? row17503Orientation.signs box17503_4_gram992_run8 0 0 1 8 (109529425110978) false = box17503_4_gram992_left := by decide +kernel

private def box17503_4_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram992_run8 0 0 1 8 (109529425110978) true).map Grid.toRows)
private def box17503_4_gram992_right : Option (Grid 11) := box17503_4_gram992_rightRows.map Grid.ofRows
private theorem box17503_4_gram992_right_eq : splitChild? row17503Orientation.signs box17503_4_gram992_run8 0 0 1 8 (109529425110978) true = box17503_4_gram992_right := by decide +kernel

private def box17503_4_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram992_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285928591a4a94395439381438182a053a8918454a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram993_run0 : Option (Grid 11) := box17503_4_gram993_run0Rows.map Grid.ofRows
private theorem box17503_4_gram993_run0_eq : (box17503_4_gram992_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285928591a4a94395439381438182a053a8918454a384a1a3814381a0818031)) = box17503_4_gram993_run0 := by decide +kernel

private def box17503_4_gram993_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram993_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285928591a4a94395439381438182a0))).map Grid.toRows)
private def box17503_4_gram993_run8 : Option (Grid 11) := box17503_4_gram993_run8Rows.map Grid.ofRows
private theorem box17503_4_gram993_run8_eq : (box17503_4_gram993_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285928591a4a94395439381438182a0)) = box17503_4_gram993_run8 := by decide +kernel

private def box17503_4_gram993_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram993_run8.bind (run row17503Orientation.signs 5 0x312032a921a993a8a985))).map Grid.toRows)
private def box17503_4_gram993_run16 : Option (Grid 11) := box17503_4_gram993_run16Rows.map Grid.ofRows
private theorem box17503_4_gram993_run16_eq : (box17503_4_gram993_run8.bind (run row17503Orientation.signs 5 0x312032a921a993a8a985)) = box17503_4_gram993_run16 := by decide +kernel

private theorem box17503_4_gram993_run : box17503_4_gram992_left.bind (run row17503Orientation.signs 21 0x312032a921a993a8a985a285928591a4a94395439381438182a053a8918454a384a1a3814381a0818031) = box17503_4_gram993_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032a921a993a8a985a285928591a4a94395439381438182a053a8918454a384a1a3814381a0818031 box17503_4_gram993_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a993a8a985a285928591a4a94395439381438182a0 box17503_4_gram993_run8_eq (box17503_4_gram993_run16_eq))

def box17503_4_gram993 : Tree 11 := .close 21 0x312032a921a993a8a985a285928591a4a94395439381438182a053a8918454a384a1a3814381a0818031
private theorem box17503_4_gram993_checked : box17503_4_gram993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram992_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram993_run (by decide +kernel)

private def box17503_4_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram992_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a9439381438182a091a8a98591a495a3a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram994_run0 : Option (Grid 11) := box17503_4_gram994_run0Rows.map Grid.ofRows
private theorem box17503_4_gram994_run0_eq : (box17503_4_gram992_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a9439381438182a091a8a98591a495a3a94384a1a981a38193814381a0818031)) = box17503_4_gram994_run0 := by decide +kernel

private def box17503_4_gram994_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram994_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a9439381438182a091a8a98591a495a3))).map Grid.toRows)
private def box17503_4_gram994_run8 : Option (Grid 11) := box17503_4_gram994_run8Rows.map Grid.ofRows
private theorem box17503_4_gram994_run8_eq : (box17503_4_gram994_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a9439381438182a091a8a98591a495a3)) = box17503_4_gram994_run8 := by decide +kernel

private def box17503_4_gram994_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram994_run8.bind (run row17503Orientation.signs 6 0x321032a921a993a8a28591a4))).map Grid.toRows)
private def box17503_4_gram994_run16 : Option (Grid 11) := box17503_4_gram994_run16Rows.map Grid.ofRows
private theorem box17503_4_gram994_run16_eq : (box17503_4_gram994_run8.bind (run row17503Orientation.signs 6 0x321032a921a993a8a28591a4)) = box17503_4_gram994_run16 := by decide +kernel

private theorem box17503_4_gram994_run : box17503_4_gram992_right.bind (run row17503Orientation.signs 22 0x321032a921a993a8a28591a4a9439381438182a091a8a98591a495a3a94384a1a981a38193814381a0818031) = box17503_4_gram994_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a993a8a28591a4a9439381438182a091a8a98591a495a3a94384a1a981a38193814381a0818031 box17503_4_gram994_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a993a8a28591a4a9439381438182a091a8a98591a495a3 box17503_4_gram994_run8_eq (box17503_4_gram994_run16_eq))

def box17503_4_gram994 : Tree 11 := .close 22 0x321032a921a993a8a28591a4a9439381438182a091a8a98591a495a3a94384a1a981a38193814381a0818031
private theorem box17503_4_gram994_checked : box17503_4_gram994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram992_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram994_run (by decide +kernel)

def box17503_4_gram992 : Tree 11 := .split 9 0xa28591a4a98182a0a25053a850a850a4a081 1 8 (109529425110978) box17503_4_gram993 box17503_4_gram994
private theorem box17503_4_gram992_checked : box17503_4_gram992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram988_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram992_run box17503_4_gram992_left_eq box17503_4_gram992_right_eq box17503_4_gram993_checked box17503_4_gram994_checked

def box17503_4_gram988 : Tree 11 := .split 12 0x54a354a1438153a851a891a451a484a140a1a381a041a031 8 10 (-81023708771913) box17503_4_gram989 box17503_4_gram992
private theorem box17503_4_gram988_checked : box17503_4_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram980_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram988_run box17503_4_gram988_left_eq box17503_4_gram988_right_eq box17503_4_gram989_checked box17503_4_gram992_checked

def box17503_4_gram980 : Tree 11 := .split 1 0x8031 1 10 (183551131428281) box17503_4_gram981 box17503_4_gram988
private theorem box17503_4_gram980_checked : box17503_4_gram980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram979_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram980_run box17503_4_gram980_left_eq box17503_4_gram980_right_eq box17503_4_gram981_checked box17503_4_gram988_checked

private def box17503_4_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram979_right.bind (run row17503Orientation.signs 8 0x53a851a44381a3717183518387a18031))).map Grid.toRows)
private def box17503_4_gram995_run0 : Option (Grid 11) := box17503_4_gram995_run0Rows.map Grid.ofRows
private theorem box17503_4_gram995_run0_eq : (box17503_4_gram979_right.bind (run row17503Orientation.signs 8 0x53a851a44381a3717183518387a18031)) = box17503_4_gram995_run0 := by decide +kernel

private theorem box17503_4_gram995_run : box17503_4_gram979_right.bind (run row17503Orientation.signs 8 0x53a851a44381a3717183518387a18031) = box17503_4_gram995_run0 :=
  box17503_4_gram995_run0_eq

private def box17503_4_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram995_run0 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram995_left : Option (Grid 11) := box17503_4_gram995_leftRows.map Grid.ofRows
private theorem box17503_4_gram995_left_eq : splitChild? row17503Orientation.signs box17503_4_gram995_run0 0 0 1 10 (183551131428281) false = box17503_4_gram995_left := by decide +kernel

private def box17503_4_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram995_run0 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram995_right : Option (Grid 11) := box17503_4_gram995_rightRows.map Grid.ofRows
private theorem box17503_4_gram995_right_eq : splitChild? row17503Orientation.signs box17503_4_gram995_run0 0 0 1 10 (183551131428281) true = box17503_4_gram995_right := by decide +kernel

private def box17503_4_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram995_left.bind (run row17503Orientation.signs 8 0x504354a1a981438151a891a451a484a154a140a1a981))).map Grid.toRows)
private def box17503_4_gram996_run0 : Option (Grid 11) := box17503_4_gram996_run0Rows.map Grid.ofRows
private theorem box17503_4_gram996_run0_eq : (box17503_4_gram995_left.bind (run row17503Orientation.signs 8 0x504354a1a981438151a891a451a484a154a140a1a981)) = box17503_4_gram996_run0 := by decide +kernel

private def box17503_4_gram996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram996_run0.bind (run row17503Orientation.signs 3 0x504354a1a981))).map Grid.toRows)
private def box17503_4_gram996_run8 : Option (Grid 11) := box17503_4_gram996_run8Rows.map Grid.ofRows
private theorem box17503_4_gram996_run8_eq : (box17503_4_gram996_run0.bind (run row17503Orientation.signs 3 0x504354a1a981)) = box17503_4_gram996_run8 := by decide +kernel

private theorem box17503_4_gram996_run : box17503_4_gram995_left.bind (run row17503Orientation.signs 11 0x504354a1a981438151a891a451a484a154a140a1a981) = box17503_4_gram996_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x504354a1a981438151a891a451a484a154a140a1a981 box17503_4_gram996_run0_eq (box17503_4_gram996_run8_eq)

private def box17503_4_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram996_run8 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram996_left : Option (Grid 11) := box17503_4_gram996_leftRows.map Grid.ofRows
private theorem box17503_4_gram996_left_eq : splitChild? row17503Orientation.signs box17503_4_gram996_run8 0 0 8 10 (-81023708771913) false = box17503_4_gram996_left := by decide +kernel

private def box17503_4_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram996_run8 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram996_right : Option (Grid 11) := box17503_4_gram996_rightRows.map Grid.ofRows
private theorem box17503_4_gram996_right_eq : splitChild? row17503Orientation.signs box17503_4_gram996_run8 0 0 8 10 (-81023708771913) true = box17503_4_gram996_right := by decide +kernel

private def box17503_4_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram996_left.bind (run row17503Orientation.signs 8 0x931091a4905293819271a94192319031215095a891a451a454a397819381a94191a8a98591a495a3a94393814381a37153a891a851a850a891a4718387a184a1a981a081))).map Grid.toRows)
private def box17503_4_gram997_run0 : Option (Grid 11) := box17503_4_gram997_run0Rows.map Grid.ofRows
private theorem box17503_4_gram997_run0_eq : (box17503_4_gram996_left.bind (run row17503Orientation.signs 8 0x931091a4905293819271a94192319031215095a891a451a454a397819381a94191a8a98591a495a3a94393814381a37153a891a851a850a891a4718387a184a1a981a081)) = box17503_4_gram997_run0 := by decide +kernel

private def box17503_4_gram997_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram997_run0.bind (run row17503Orientation.signs 8 0x931091a4905293819271a94192319031215095a891a451a454a397819381a94191a8a98591a495a3a94393814381a37153a891a8))).map Grid.toRows)
private def box17503_4_gram997_run8 : Option (Grid 11) := box17503_4_gram997_run8Rows.map Grid.ofRows
private theorem box17503_4_gram997_run8_eq : (box17503_4_gram997_run0.bind (run row17503Orientation.signs 8 0x931091a4905293819271a94192319031215095a891a451a454a397819381a94191a8a98591a495a3a94393814381a37153a891a8)) = box17503_4_gram997_run8 := by decide +kernel

private def box17503_4_gram997_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram997_run8.bind (run row17503Orientation.signs 8 0x931091a4905293819271a94192319031215095a891a451a454a397819381a94191a8a985))).map Grid.toRows)
private def box17503_4_gram997_run16 : Option (Grid 11) := box17503_4_gram997_run16Rows.map Grid.ofRows
private theorem box17503_4_gram997_run16_eq : (box17503_4_gram997_run8.bind (run row17503Orientation.signs 8 0x931091a4905293819271a94192319031215095a891a451a454a397819381a94191a8a985)) = box17503_4_gram997_run16 := by decide +kernel

private def box17503_4_gram997_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram997_run16.bind (run row17503Orientation.signs 8 0x931091a4905293819271a94192319031215095a8))).map Grid.toRows)
private def box17503_4_gram997_run24 : Option (Grid 11) := box17503_4_gram997_run24Rows.map Grid.ofRows
private theorem box17503_4_gram997_run24_eq : (box17503_4_gram997_run16.bind (run row17503Orientation.signs 8 0x931091a4905293819271a94192319031215095a8)) = box17503_4_gram997_run24 := by decide +kernel

private def box17503_4_gram997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram997_run24.bind (run row17503Orientation.signs 2 0x931091a4))).map Grid.toRows)
private def box17503_4_gram997_run32 : Option (Grid 11) := box17503_4_gram997_run32Rows.map Grid.ofRows
private theorem box17503_4_gram997_run32_eq : (box17503_4_gram997_run24.bind (run row17503Orientation.signs 2 0x931091a4)) = box17503_4_gram997_run32 := by decide +kernel

private theorem box17503_4_gram997_run : box17503_4_gram996_left.bind (run row17503Orientation.signs 34 0x931091a4905293819271a94192319031215095a891a451a454a397819381a94191a8a98591a495a3a94393814381a37153a891a851a850a891a4718387a184a1a981a081) = box17503_4_gram997_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x931091a4905293819271a94192319031215095a891a451a454a397819381a94191a8a98591a495a3a94393814381a37153a891a851a850a891a4718387a184a1a981a081 box17503_4_gram997_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x931091a4905293819271a94192319031215095a891a451a454a397819381a94191a8a98591a495a3a94393814381a37153a891a8 box17503_4_gram997_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x931091a4905293819271a94192319031215095a891a451a454a397819381a94191a8a985 box17503_4_gram997_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x931091a4905293819271a94192319031215095a8 box17503_4_gram997_run24_eq (box17503_4_gram997_run32_eq))))

def box17503_4_gram997 : Tree 11 := .close 34 0x931091a4905293819271a94192319031215095a891a451a454a397819381a94191a8a98591a495a3a94393814381a37153a891a851a850a891a4718387a184a1a981a081
private theorem box17503_4_gram997_checked : box17503_4_gram997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram996_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram997_run (by decide +kernel)

private def box17503_4_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram996_right.bind (run row17503Orientation.signs 8 0x903184a591a454a1938151a454a153a891a851a8))).map Grid.toRows)
private def box17503_4_gram998_run0 : Option (Grid 11) := box17503_4_gram998_run0Rows.map Grid.ofRows
private theorem box17503_4_gram998_run0_eq : (box17503_4_gram996_right.bind (run row17503Orientation.signs 8 0x903184a591a454a1938151a454a153a891a851a8)) = box17503_4_gram998_run0 := by decide +kernel

private def box17503_4_gram998_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram998_run0.bind (run row17503Orientation.signs 2 0x903184a5))).map Grid.toRows)
private def box17503_4_gram998_run8 : Option (Grid 11) := box17503_4_gram998_run8Rows.map Grid.ofRows
private theorem box17503_4_gram998_run8_eq : (box17503_4_gram998_run0.bind (run row17503Orientation.signs 2 0x903184a5)) = box17503_4_gram998_run8 := by decide +kernel

private theorem box17503_4_gram998_run : box17503_4_gram996_right.bind (run row17503Orientation.signs 10 0x903184a591a454a1938151a454a153a891a851a8) = box17503_4_gram998_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x903184a591a454a1938151a454a153a891a851a8 box17503_4_gram998_run0_eq (box17503_4_gram998_run8_eq)

private def box17503_4_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram998_run8 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram998_left : Option (Grid 11) := box17503_4_gram998_leftRows.map Grid.ofRows
private theorem box17503_4_gram998_left_eq : splitChild? row17503Orientation.signs box17503_4_gram998_run8 0 0 1 8 (134340177725078) false = box17503_4_gram998_left := by decide +kernel

private def box17503_4_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram998_run8 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram998_right : Option (Grid 11) := box17503_4_gram998_rightRows.map Grid.ofRows
private theorem box17503_4_gram998_right_eq : splitChild? row17503Orientation.signs box17503_4_gram998_run8 0 0 1 8 (134340177725078) true = box17503_4_gram998_right := by decide +kernel

private def box17503_4_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram998_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a943438182a0a25050a8a98595a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram999_run0 : Option (Grid 11) := box17503_4_gram999_run0Rows.map Grid.ofRows
private theorem box17503_4_gram999_run0_eq : (box17503_4_gram998_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a943438182a0a25050a8a98595a3a94384a1a38193814381a0818031)) = box17503_4_gram999_run0 := by decide +kernel

private def box17503_4_gram999_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram999_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a943438182a0a25050a8a985))).map Grid.toRows)
private def box17503_4_gram999_run8 : Option (Grid 11) := box17503_4_gram999_run8Rows.map Grid.ofRows
private theorem box17503_4_gram999_run8_eq : (box17503_4_gram999_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a943438182a0a25050a8a985)) = box17503_4_gram999_run8 := by decide +kernel

private def box17503_4_gram999_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram999_run8.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_4_gram999_run16 : Option (Grid 11) := box17503_4_gram999_run16Rows.map Grid.ofRows
private theorem box17503_4_gram999_run16_eq : (box17503_4_gram999_run8.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_4_gram999_run16 := by decide +kernel

private theorem box17503_4_gram999_run : box17503_4_gram998_left.bind (run row17503Orientation.signs 20 0x321032a921a993a8a28591a4a943438182a0a25050a8a98595a3a94384a1a38193814381a0818031) = box17503_4_gram999_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a8a28591a4a943438182a0a25050a8a98595a3a94384a1a38193814381a0818031 box17503_4_gram999_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a8a28591a4a943438182a0a25050a8a985 box17503_4_gram999_run8_eq (box17503_4_gram999_run16_eq))

def box17503_4_gram999 : Tree 11 := .close 20 0x321032a921a993a8a28591a4a943438182a0a25050a8a98595a3a94384a1a38193814381a0818031
private theorem box17503_4_gram999_checked : box17503_4_gram999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram998_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram999_run (by decide +kernel)

private def box17503_4_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram998_right.bind (run row17503Orientation.signs 8 0x918091a4a94390529381438190819231215095a893a891a851a850a8a98591a451a495a384a354a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1000_run0 : Option (Grid 11) := box17503_4_gram1000_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1000_run0_eq : (box17503_4_gram998_right.bind (run row17503Orientation.signs 8 0x918091a4a94390529381438190819231215095a893a891a851a850a8a98591a451a495a384a354a3a94384a1a38193814381a0818031)) = box17503_4_gram1000_run0 := by decide +kernel

private def box17503_4_gram1000_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1000_run0.bind (run row17503Orientation.signs 8 0x918091a4a94390529381438190819231215095a893a891a851a850a8a98591a451a495a384a3))).map Grid.toRows)
private def box17503_4_gram1000_run8 : Option (Grid 11) := box17503_4_gram1000_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1000_run8_eq : (box17503_4_gram1000_run0.bind (run row17503Orientation.signs 8 0x918091a4a94390529381438190819231215095a893a891a851a850a8a98591a451a495a384a3)) = box17503_4_gram1000_run8 := by decide +kernel

private def box17503_4_gram1000_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1000_run8.bind (run row17503Orientation.signs 8 0x918091a4a94390529381438190819231215095a893a8))).map Grid.toRows)
private def box17503_4_gram1000_run16 : Option (Grid 11) := box17503_4_gram1000_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1000_run16_eq : (box17503_4_gram1000_run8.bind (run row17503Orientation.signs 8 0x918091a4a94390529381438190819231215095a893a8)) = box17503_4_gram1000_run16 := by decide +kernel

private def box17503_4_gram1000_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1000_run16.bind (run row17503Orientation.signs 3 0x918091a4a943))).map Grid.toRows)
private def box17503_4_gram1000_run24 : Option (Grid 11) := box17503_4_gram1000_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1000_run24_eq : (box17503_4_gram1000_run16.bind (run row17503Orientation.signs 3 0x918091a4a943)) = box17503_4_gram1000_run24 := by decide +kernel

private theorem box17503_4_gram1000_run : box17503_4_gram998_right.bind (run row17503Orientation.signs 27 0x918091a4a94390529381438190819231215095a893a891a851a850a8a98591a451a495a384a354a3a94384a1a38193814381a0818031) = box17503_4_gram1000_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x918091a4a94390529381438190819231215095a893a891a851a850a8a98591a451a495a384a354a3a94384a1a38193814381a0818031 box17503_4_gram1000_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x918091a4a94390529381438190819231215095a893a891a851a850a8a98591a451a495a384a3 box17503_4_gram1000_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x918091a4a94390529381438190819231215095a893a8 box17503_4_gram1000_run16_eq (box17503_4_gram1000_run24_eq)))

def box17503_4_gram1000 : Tree 11 := .close 27 0x918091a4a94390529381438190819231215095a893a891a851a850a8a98591a451a495a384a354a3a94384a1a38193814381a0818031
private theorem box17503_4_gram1000_checked : box17503_4_gram1000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram998_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1000_run (by decide +kernel)

def box17503_4_gram998 : Tree 11 := .split 10 0x903184a591a454a1938151a454a153a891a851a8 1 8 (134340177725078) box17503_4_gram999 box17503_4_gram1000
private theorem box17503_4_gram998_checked : box17503_4_gram998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram996_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram998_run box17503_4_gram998_left_eq box17503_4_gram998_right_eq box17503_4_gram999_checked box17503_4_gram1000_checked

def box17503_4_gram996 : Tree 11 := .split 11 0x504354a1a981438151a891a451a484a154a140a1a981 8 10 (-81023708771913) box17503_4_gram997 box17503_4_gram998
private theorem box17503_4_gram996_checked : box17503_4_gram996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram995_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram996_run box17503_4_gram996_left_eq box17503_4_gram996_right_eq box17503_4_gram997_checked box17503_4_gram998_checked

private def box17503_4_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram995_right.bind (run row17503Orientation.signs 8 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a451a495a384a354a3a943605293814381a37191a850a886a791a450a454a3718387a184a154a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_4_gram1001_run0 : Option (Grid 11) := box17503_4_gram1001_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1001_run0_eq : (box17503_4_gram995_right.bind (run row17503Orientation.signs 8 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a451a495a384a354a3a943605293814381a37191a850a886a791a450a454a3718387a184a154a140a1a981a081a371a031)) = box17503_4_gram1001_run0 := by decide +kernel

private def box17503_4_gram1001_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1001_run0.bind (run row17503Orientation.signs 8 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a451a495a384a354a3a943605293814381a37191a850a886a791a450a454a37183))).map Grid.toRows)
private def box17503_4_gram1001_run8 : Option (Grid 11) := box17503_4_gram1001_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1001_run8_eq : (box17503_4_gram1001_run0.bind (run row17503Orientation.signs 8 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a451a495a384a354a3a943605293814381a37191a850a886a791a450a454a37183)) = box17503_4_gram1001_run8 := by decide +kernel

private def box17503_4_gram1001_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1001_run8.bind (run row17503Orientation.signs 8 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a451a495a384a354a3a943605293814381))).map Grid.toRows)
private def box17503_4_gram1001_run16 : Option (Grid 11) := box17503_4_gram1001_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1001_run16_eq : (box17503_4_gram1001_run8.bind (run row17503Orientation.signs 8 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a451a495a384a354a3a943605293814381)) = box17503_4_gram1001_run16 := by decide +kernel

private def box17503_4_gram1001_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1001_run16.bind (run row17503Orientation.signs 8 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a4))).map Grid.toRows)
private def box17503_4_gram1001_run24 : Option (Grid 11) := box17503_4_gram1001_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1001_run24_eq : (box17503_4_gram1001_run16.bind (run row17503Orientation.signs 8 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a4)) = box17503_4_gram1001_run24 := by decide +kernel

private def box17503_4_gram1001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1001_run24.bind (run row17503Orientation.signs 8 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a943978193814381))).map Grid.toRows)
private def box17503_4_gram1001_run32 : Option (Grid 11) := box17503_4_gram1001_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1001_run32_eq : (box17503_4_gram1001_run24.bind (run row17503Orientation.signs 8 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a943978193814381)) = box17503_4_gram1001_run32 := by decide +kernel

private def box17503_4_gram1001_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1001_run32.bind (run row17503Orientation.signs 8 0x54205098429695a354a3a9439052938192719761903121506120))).map Grid.toRows)
private def box17503_4_gram1001_run40 : Option (Grid 11) := box17503_4_gram1001_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1001_run40_eq : (box17503_4_gram1001_run32.bind (run row17503Orientation.signs 8 0x54205098429695a354a3a9439052938192719761903121506120)) = box17503_4_gram1001_run40 := by decide +kernel

private def box17503_4_gram1001_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1001_run40.bind (run row17503Orientation.signs 5 0x54205098429695a354a3))).map Grid.toRows)
private def box17503_4_gram1001_run48 : Option (Grid 11) := box17503_4_gram1001_run48Rows.map Grid.ofRows
private theorem box17503_4_gram1001_run48_eq : (box17503_4_gram1001_run40.bind (run row17503Orientation.signs 5 0x54205098429695a354a3)) = box17503_4_gram1001_run48 := by decide +kernel

private theorem box17503_4_gram1001_run : box17503_4_gram995_right.bind (run row17503Orientation.signs 53 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a451a495a384a354a3a943605293814381a37191a850a886a791a450a454a3718387a184a154a140a1a981a081a371a031) = box17503_4_gram1001_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a451a495a384a354a3a943605293814381a37191a850a886a791a450a454a3718387a184a154a140a1a981a081a371a031 box17503_4_gram1001_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a451a495a384a354a3a943605293814381a37191a850a886a791a450a454a37183 box17503_4_gram1001_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a451a495a384a354a3a943605293814381 box17503_4_gram1001_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a4 box17503_4_gram1001_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a943978193814381 box17503_4_gram1001_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x54205098429695a354a3a9439052938192719761903121506120 box17503_4_gram1001_run40_eq (box17503_4_gram1001_run48_eq))))))

def box17503_4_gram1001 : Tree 11 := .close 53 0x54205098429695a354a3a943905293819271976190312150612095a8519891a46194a94397819381438142516480215053a891a85198a98591a451a495a384a354a3a943605293814381a37191a850a886a791a450a454a3718387a184a154a140a1a981a081a371a031
private theorem box17503_4_gram1001_checked : box17503_4_gram1001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram995_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1001_run (by decide +kernel)

def box17503_4_gram995 : Tree 11 := .split 8 0x53a851a44381a3717183518387a18031 1 10 (183551131428281) box17503_4_gram996 box17503_4_gram1001
private theorem box17503_4_gram995_checked : box17503_4_gram995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram979_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram995_run box17503_4_gram995_left_eq box17503_4_gram995_right_eq box17503_4_gram996_checked box17503_4_gram1001_checked

def box17503_4_gram979 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram980 box17503_4_gram995
theorem box17503_4_gram979_checked : box17503_4_gram979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram978_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram979_run box17503_4_gram979_left_eq box17503_4_gram979_right_eq box17503_4_gram980_checked box17503_4_gram995_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
