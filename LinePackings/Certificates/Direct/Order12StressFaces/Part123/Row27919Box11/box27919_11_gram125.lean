module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

/-! # Gram checks for row 27919 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram111_right.bind (run row27919Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27919_11_gram125_run0 : Option (Grid 12) := box27919_11_gram125_run0Rows.map Grid.ofRows
private theorem box27919_11_gram125_run0_eq : (box27919_11_gram111_right.bind (run row27919Orientation.signs 2 0x85415471)) = box27919_11_gram125_run0 := by decide +kernel

private theorem box27919_11_gram125_run : box27919_11_gram111_right.bind (run row27919Orientation.signs 2 0x85415471) = box27919_11_gram125_run0 :=
  box27919_11_gram125_run0_eq

private def box27919_11_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram125_run0 0 0 3 7 (82504667171045) false).map Grid.toRows)
private def box27919_11_gram125_left : Option (Grid 12) := box27919_11_gram125_leftRows.map Grid.ofRows
private theorem box27919_11_gram125_left_eq : splitChild? row27919Orientation.signs box27919_11_gram125_run0 0 0 3 7 (82504667171045) false = box27919_11_gram125_left := by decide +kernel

private def box27919_11_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram125_run0 0 0 3 7 (82504667171045) true).map Grid.toRows)
private def box27919_11_gram125_right : Option (Grid 12) := box27919_11_gram125_rightRows.map Grid.ofRows
private theorem box27919_11_gram125_right_eq : splitChild? row27919Orientation.signs box27919_11_gram125_run0 0 0 3 7 (82504667171045) true = box27919_11_gram125_right := by decide +kernel

private def box27919_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram125_left.bind (run row27919Orientation.signs 7 0x9783987543759783857397535371))).map Grid.toRows)
private def box27919_11_gram126_run0 : Option (Grid 12) := box27919_11_gram126_run0Rows.map Grid.ofRows
private theorem box27919_11_gram126_run0_eq : (box27919_11_gram125_left.bind (run row27919Orientation.signs 7 0x9783987543759783857397535371)) = box27919_11_gram126_run0 := by decide +kernel

private theorem box27919_11_gram126_run : box27919_11_gram125_left.bind (run row27919Orientation.signs 7 0x9783987543759783857397535371) = box27919_11_gram126_run0 :=
  box27919_11_gram126_run0_eq

private def box27919_11_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram126_run0 0 0 1 7 (-81468816110441) false).map Grid.toRows)
private def box27919_11_gram126_left : Option (Grid 12) := box27919_11_gram126_leftRows.map Grid.ofRows
private theorem box27919_11_gram126_left_eq : splitChild? row27919Orientation.signs box27919_11_gram126_run0 0 0 1 7 (-81468816110441) false = box27919_11_gram126_left := by decide +kernel

private def box27919_11_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram126_run0 0 0 1 7 (-81468816110441) true).map Grid.toRows)
private def box27919_11_gram126_right : Option (Grid 12) := box27919_11_gram126_rightRows.map Grid.ofRows
private theorem box27919_11_gram126_right_eq : splitChild? row27919Orientation.signs box27919_11_gram126_run0 0 0 1 7 (-81468816110441) true = box27919_11_gram126_right := by decide +kernel

private def box27919_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram126_left.bind (run row27919Orientation.signs 6 0x321084712130321081732173))).map Grid.toRows)
private def box27919_11_gram127_run0 : Option (Grid 12) := box27919_11_gram127_run0Rows.map Grid.ofRows
private theorem box27919_11_gram127_run0_eq : (box27919_11_gram126_left.bind (run row27919Orientation.signs 6 0x321084712130321081732173)) = box27919_11_gram127_run0 := by decide +kernel

private theorem box27919_11_gram127_run : box27919_11_gram126_left.bind (run row27919Orientation.signs 6 0x321084712130321081732173) = box27919_11_gram127_run0 :=
  box27919_11_gram127_run0_eq

private def box27919_11_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram127_run0 0 0 3 7 (76803797494450) false).map Grid.toRows)
private def box27919_11_gram127_left : Option (Grid 12) := box27919_11_gram127_leftRows.map Grid.ofRows
private theorem box27919_11_gram127_left_eq : splitChild? row27919Orientation.signs box27919_11_gram127_run0 0 0 3 7 (76803797494450) false = box27919_11_gram127_left := by decide +kernel

private def box27919_11_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram127_run0 0 0 3 7 (76803797494450) true).map Grid.toRows)
private def box27919_11_gram127_right : Option (Grid 12) := box27919_11_gram127_rightRows.map Grid.ofRows
private theorem box27919_11_gram127_right_eq : splitChild? row27919Orientation.signs box27919_11_gram127_run0 0 0 3 7 (76803797494450) true = box27919_11_gram127_right := by decide +kernel

private def box27919_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram127_left.bind (run row27919Orientation.signs 2 0x97839873))).map Grid.toRows)
private def box27919_11_gram128_run0 : Option (Grid 12) := box27919_11_gram128_run0Rows.map Grid.ofRows
private theorem box27919_11_gram128_run0_eq : (box27919_11_gram127_left.bind (run row27919Orientation.signs 2 0x97839873)) = box27919_11_gram128_run0 := by decide +kernel

private theorem box27919_11_gram128_run : box27919_11_gram127_left.bind (run row27919Orientation.signs 2 0x97839873) = box27919_11_gram128_run0 :=
  box27919_11_gram128_run0_eq

private def box27919_11_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram128_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27919_11_gram128_left : Option (Grid 12) := box27919_11_gram128_leftRows.map Grid.ofRows
private theorem box27919_11_gram128_left_eq : splitChild? row27919Orientation.signs box27919_11_gram128_run0 0 0 1 7 (-87066100680975) false = box27919_11_gram128_left := by decide +kernel

private def box27919_11_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram128_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27919_11_gram128_right : Option (Grid 12) := box27919_11_gram128_rightRows.map Grid.ofRows
private theorem box27919_11_gram128_right_eq : splitChild? row27919Orientation.signs box27919_11_gram128_run0 0 0 1 7 (-87066100680975) true = box27919_11_gram128_right := by decide +kernel

private def box27919_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram128_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a754a793a593a753a253a543a352a540a395a295a095a5939253a543a062a3526052a391a291a041218052875087a574a1748573827391739073507397539253a7915341403132705287a194857382739173807397539453547153714371827132717031))).map Grid.toRows)
private def box27919_11_gram129_run0 : Option (Grid 12) := box27919_11_gram129_run0Rows.map Grid.ofRows
private theorem box27919_11_gram129_run0_eq : (box27919_11_gram128_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a754a793a593a753a253a543a352a540a395a295a095a5939253a543a062a3526052a391a291a041218052875087a574a1748573827391739073507397539253a7915341403132705287a194857382739173807397539453547153714371827132717031)) = box27919_11_gram129_run0 := by decide +kernel

private def box27919_11_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram129_run0.bind (run row27919Orientation.signs 21 0x32a5a395a574a754a793a593a753a253a543a352a540a395a295a095a5939253a543a062a3526052a391))).map Grid.toRows)
private def box27919_11_gram129_run32 : Option (Grid 12) := box27919_11_gram129_run32Rows.map Grid.ofRows
private theorem box27919_11_gram129_run32_eq : (box27919_11_gram129_run0.bind (run row27919Orientation.signs 21 0x32a5a395a574a754a793a593a753a253a543a352a540a395a295a095a5939253a543a062a3526052a391)) = box27919_11_gram129_run32 := by decide +kernel

private theorem box27919_11_gram129_run : box27919_11_gram128_left.bind (run row27919Orientation.signs 53 0x32a5a395a574a754a793a593a753a253a543a352a540a395a295a095a5939253a543a062a3526052a391a291a041218052875087a574a1748573827391739073507397539253a7915341403132705287a194857382739173807397539453547153714371827132717031) = box27919_11_gram129_run32 :=
  run_from_eq row27919Orientation.signs 32 21 0x32a5a395a574a754a793a593a753a253a543a352a540a395a295a095a5939253a543a062a3526052a391a291a041218052875087a574a1748573827391739073507397539253a7915341403132705287a194857382739173807397539453547153714371827132717031 box27919_11_gram129_run0_eq (box27919_11_gram129_run32_eq)

def box27919_11_gram129 : Tree 12 := .close 53 0x32a5a395a574a754a793a593a753a253a543a352a540a395a295a095a5939253a543a062a3526052a391a291a041218052875087a574a1748573827391739073507397539253a7915341403132705287a194857382739173807397539453547153714371827132717031
private theorem box27919_11_gram129_checked : box27919_11_gram129.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram128_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram129_run (by decide +kernel)

private def box27919_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram128_right.bind (run row27919Orientation.signs 32 0x32a5a395a574a754a793a593a753a543a352a395a295a574a5939253a352a791a574a274a1745273a7914231218082703270a19491738073975394535471537143717031))).map Grid.toRows)
private def box27919_11_gram130_run0 : Option (Grid 12) := box27919_11_gram130_run0Rows.map Grid.ofRows
private theorem box27919_11_gram130_run0_eq : (box27919_11_gram128_right.bind (run row27919Orientation.signs 32 0x32a5a395a574a754a793a593a753a543a352a395a295a574a5939253a352a791a574a274a1745273a7914231218082703270a19491738073975394535471537143717031)) = box27919_11_gram130_run0 := by decide +kernel

private def box27919_11_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram130_run0.bind (run row27919Orientation.signs 2 0x32a5a395))).map Grid.toRows)
private def box27919_11_gram130_run32 : Option (Grid 12) := box27919_11_gram130_run32Rows.map Grid.ofRows
private theorem box27919_11_gram130_run32_eq : (box27919_11_gram130_run0.bind (run row27919Orientation.signs 2 0x32a5a395)) = box27919_11_gram130_run32 := by decide +kernel

private theorem box27919_11_gram130_run : box27919_11_gram128_right.bind (run row27919Orientation.signs 34 0x32a5a395a574a754a793a593a753a543a352a395a295a574a5939253a352a791a574a274a1745273a7914231218082703270a19491738073975394535471537143717031) = box27919_11_gram130_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0x32a5a395a574a754a793a593a753a543a352a395a295a574a5939253a352a791a574a274a1745273a7914231218082703270a19491738073975394535471537143717031 box27919_11_gram130_run0_eq (box27919_11_gram130_run32_eq)

def box27919_11_gram130 : Tree 12 := .close 34 0x32a5a395a574a754a793a593a753a543a352a395a295a574a5939253a352a791a574a274a1745273a7914231218082703270a19491738073975394535471537143717031
private theorem box27919_11_gram130_checked : box27919_11_gram130.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram128_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram130_run (by decide +kernel)

def box27919_11_gram128 : Tree 12 := .split 2 0x97839873 1 7 (-87066100680975) box27919_11_gram129 box27919_11_gram130
private theorem box27919_11_gram128_checked : box27919_11_gram128.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram127_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram128_run box27919_11_gram128_left_eq box27919_11_gram128_right_eq box27919_11_gram129_checked box27919_11_gram130_checked

private def box27919_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram127_right.bind (run row27919Orientation.signs 7 0x4280978398738273807332717031))).map Grid.toRows)
private def box27919_11_gram131_run0 : Option (Grid 12) := box27919_11_gram131_run0Rows.map Grid.ofRows
private theorem box27919_11_gram131_run0_eq : (box27919_11_gram127_right.bind (run row27919Orientation.signs 7 0x4280978398738273807332717031)) = box27919_11_gram131_run0 := by decide +kernel

private theorem box27919_11_gram131_run : box27919_11_gram127_right.bind (run row27919Orientation.signs 7 0x4280978398738273807332717031) = box27919_11_gram131_run0 :=
  box27919_11_gram131_run0_eq

private def box27919_11_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram131_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27919_11_gram131_left : Option (Grid 12) := box27919_11_gram131_leftRows.map Grid.ofRows
private theorem box27919_11_gram131_left_eq : splitChild? row27919Orientation.signs box27919_11_gram131_run0 0 0 1 7 (-87066100680975) false = box27919_11_gram131_left := by decide +kernel

private def box27919_11_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram131_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27919_11_gram131_right : Option (Grid 12) := box27919_11_gram131_rightRows.map Grid.ofRows
private theorem box27919_11_gram131_right_eq : splitChild? row27919Orientation.signs box27919_11_gram131_run0 0 0 1 7 (-87066100680975) true = box27919_11_gram131_right := by decide +kernel

private def box27919_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram131_left.bind (run row27919Orientation.signs 32 0x90a490737092a062a2816081827194a0a8902130972061a892a532a5a395a095a174a893a793a593a543a062a352a840a74061b8a395a295a095a574a0626052a742a891a791a2914271a04194702130528750876184a174a791827153414031218092703270a19485739173817390738073507397539453925354715371437132717031))).map Grid.toRows)
private def box27919_11_gram132_run0 : Option (Grid 12) := box27919_11_gram132_run0Rows.map Grid.ofRows
private theorem box27919_11_gram132_run0_eq : (box27919_11_gram131_left.bind (run row27919Orientation.signs 32 0x90a490737092a062a2816081827194a0a8902130972061a892a532a5a395a095a174a893a793a593a543a062a352a840a74061b8a395a295a095a574a0626052a742a891a791a2914271a04194702130528750876184a174a791827153414031218092703270a19485739173817390738073507397539453925354715371437132717031)) = box27919_11_gram132_run0 := by decide +kernel

private def box27919_11_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram132_run0.bind (run row27919Orientation.signs 32 0x90a490737092a062a2816081827194a0a8902130972061a892a532a5a395a095a174a893a793a593a543a062a352a840a74061b8a395a295a095a574a0626052a742a891))).map Grid.toRows)
private def box27919_11_gram132_run32 : Option (Grid 12) := box27919_11_gram132_run32Rows.map Grid.ofRows
private theorem box27919_11_gram132_run32_eq : (box27919_11_gram132_run0.bind (run row27919Orientation.signs 32 0x90a490737092a062a2816081827194a0a8902130972061a892a532a5a395a095a174a893a793a593a543a062a352a840a74061b8a395a295a095a574a0626052a742a891)) = box27919_11_gram132_run32 := by decide +kernel

private def box27919_11_gram132_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram132_run32.bind (run row27919Orientation.signs 2 0x90a49073))).map Grid.toRows)
private def box27919_11_gram132_run64 : Option (Grid 12) := box27919_11_gram132_run64Rows.map Grid.ofRows
private theorem box27919_11_gram132_run64_eq : (box27919_11_gram132_run32.bind (run row27919Orientation.signs 2 0x90a49073)) = box27919_11_gram132_run64 := by decide +kernel

private theorem box27919_11_gram132_run : box27919_11_gram131_left.bind (run row27919Orientation.signs 66 0x90a490737092a062a2816081827194a0a8902130972061a892a532a5a395a095a174a893a793a593a543a062a352a840a74061b8a395a295a095a574a0626052a742a891a791a2914271a04194702130528750876184a174a791827153414031218092703270a19485739173817390738073507397539453925354715371437132717031) = box27919_11_gram132_run64 :=
  run_from_eq row27919Orientation.signs 32 34 0x90a490737092a062a2816081827194a0a8902130972061a892a532a5a395a095a174a893a793a593a543a062a352a840a74061b8a395a295a095a574a0626052a742a891a791a2914271a04194702130528750876184a174a791827153414031218092703270a19485739173817390738073507397539453925354715371437132717031 box27919_11_gram132_run0_eq (run_from_eq row27919Orientation.signs 32 2 0x90a490737092a062a2816081827194a0a8902130972061a892a532a5a395a095a174a893a793a593a543a062a352a840a74061b8a395a295a095a574a0626052a742a891 box27919_11_gram132_run32_eq (box27919_11_gram132_run64_eq))

def box27919_11_gram132 : Tree 12 := .close 66 0x90a490737092a062a2816081827194a0a8902130972061a892a532a5a395a095a174a893a793a593a543a062a352a840a74061b8a395a295a095a574a0626052a742a891a791a2914271a04194702130528750876184a174a791827153414031218092703270a19485739173817390738073507397539453925354715371437132717031
private theorem box27919_11_gram132_checked : box27919_11_gram132.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram131_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram132_run (by decide +kernel)

private def box27919_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram131_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a174a793a593a193a543a352a395a295a574a593a352a742a791a29142712180a574a17492738273a79132705287a19485739173807397539453925354715371437182717031))).map Grid.toRows)
private def box27919_11_gram133_run0 : Option (Grid 12) := box27919_11_gram133_run0Rows.map Grid.ofRows
private theorem box27919_11_gram133_run0_eq : (box27919_11_gram131_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a174a793a593a193a543a352a395a295a574a593a352a742a791a29142712180a574a17492738273a79132705287a19485739173807397539453925354715371437182717031)) = box27919_11_gram133_run0 := by decide +kernel

private def box27919_11_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram133_run0.bind (run row27919Orientation.signs 8 0x321021a992a532a5a395a174a793a593))).map Grid.toRows)
private def box27919_11_gram133_run32 : Option (Grid 12) := box27919_11_gram133_run32Rows.map Grid.ofRows
private theorem box27919_11_gram133_run32_eq : (box27919_11_gram133_run0.bind (run row27919Orientation.signs 8 0x321021a992a532a5a395a174a793a593)) = box27919_11_gram133_run32 := by decide +kernel

private theorem box27919_11_gram133_run : box27919_11_gram131_right.bind (run row27919Orientation.signs 40 0x321021a992a532a5a395a174a793a593a193a543a352a395a295a574a593a352a742a791a29142712180a574a17492738273a79132705287a19485739173807397539453925354715371437182717031) = box27919_11_gram133_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0x321021a992a532a5a395a174a793a593a193a543a352a395a295a574a593a352a742a791a29142712180a574a17492738273a79132705287a19485739173807397539453925354715371437182717031 box27919_11_gram133_run0_eq (box27919_11_gram133_run32_eq)

def box27919_11_gram133 : Tree 12 := .close 40 0x321021a992a532a5a395a174a793a593a193a543a352a395a295a574a593a352a742a791a29142712180a574a17492738273a79132705287a19485739173807397539453925354715371437182717031
private theorem box27919_11_gram133_checked : box27919_11_gram133.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram131_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram133_run (by decide +kernel)

def box27919_11_gram131 : Tree 12 := .split 7 0x4280978398738273807332717031 1 7 (-87066100680975) box27919_11_gram132 box27919_11_gram133
private theorem box27919_11_gram131_checked : box27919_11_gram131.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram127_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram131_run box27919_11_gram131_left_eq box27919_11_gram131_right_eq box27919_11_gram132_checked box27919_11_gram133_checked

def box27919_11_gram127 : Tree 12 := .split 6 0x321084712130321081732173 3 7 (76803797494450) box27919_11_gram128 box27919_11_gram131
private theorem box27919_11_gram127_checked : box27919_11_gram127.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram126_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram127_run box27919_11_gram127_left_eq box27919_11_gram127_right_eq box27919_11_gram128_checked box27919_11_gram131_checked

private def box27919_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram126_right.bind (run row27919Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27919_11_gram134_run0 : Option (Grid 12) := box27919_11_gram134_run0Rows.map Grid.ofRows
private theorem box27919_11_gram134_run0_eq : (box27919_11_gram126_right.bind (run row27919Orientation.signs 1 0x7031)) = box27919_11_gram134_run0 := by decide +kernel

private theorem box27919_11_gram134_run : box27919_11_gram126_right.bind (run row27919Orientation.signs 1 0x7031) = box27919_11_gram134_run0 :=
  box27919_11_gram134_run0_eq

private def box27919_11_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram134_run0 0 0 3 7 (76803797494450) false).map Grid.toRows)
private def box27919_11_gram134_left : Option (Grid 12) := box27919_11_gram134_leftRows.map Grid.ofRows
private theorem box27919_11_gram134_left_eq : splitChild? row27919Orientation.signs box27919_11_gram134_run0 0 0 3 7 (76803797494450) false = box27919_11_gram134_left := by decide +kernel

private def box27919_11_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram134_run0 0 0 3 7 (76803797494450) true).map Grid.toRows)
private def box27919_11_gram134_right : Option (Grid 12) := box27919_11_gram134_rightRows.map Grid.ofRows
private theorem box27919_11_gram134_right_eq : splitChild? row27919Orientation.signs box27919_11_gram134_run0 0 0 3 7 (76803797494450) true = box27919_11_gram134_right := by decide +kernel

private def box27919_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram134_left.bind (run row27919Orientation.signs 2 0x97839873))).map Grid.toRows)
private def box27919_11_gram135_run0 : Option (Grid 12) := box27919_11_gram135_run0Rows.map Grid.ofRows
private theorem box27919_11_gram135_run0_eq : (box27919_11_gram134_left.bind (run row27919Orientation.signs 2 0x97839873)) = box27919_11_gram135_run0 := by decide +kernel

private theorem box27919_11_gram135_run : box27919_11_gram134_left.bind (run row27919Orientation.signs 2 0x97839873) = box27919_11_gram135_run0 :=
  box27919_11_gram135_run0_eq

private def box27919_11_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram135_run0 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27919_11_gram135_left : Option (Grid 12) := box27919_11_gram135_leftRows.map Grid.ofRows
private theorem box27919_11_gram135_left_eq : splitChild? row27919Orientation.signs box27919_11_gram135_run0 0 0 1 7 (-75871531539907) false = box27919_11_gram135_left := by decide +kernel

private def box27919_11_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram135_run0 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27919_11_gram135_right : Option (Grid 12) := box27919_11_gram135_rightRows.map Grid.ofRows
private theorem box27919_11_gram135_right_eq : splitChild? row27919Orientation.signs box27919_11_gram135_run0 0 0 1 7 (-75871531539907) true = box27919_11_gram135_right := by decide +kernel

private def box27919_11_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram135_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a274a174a793a593a193a753a543a352a395a574a274a5939253a352a79142712180a574a17482735273a791423121803270a1949173217380739753945354715371437132717031))).map Grid.toRows)
private def box27919_11_gram136_run0 : Option (Grid 12) := box27919_11_gram136_run0Rows.map Grid.ofRows
private theorem box27919_11_gram136_run0_eq : (box27919_11_gram135_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a274a174a793a593a193a753a543a352a395a574a274a5939253a352a79142712180a574a17482735273a791423121803270a1949173217380739753945354715371437132717031)) = box27919_11_gram136_run0 := by decide +kernel

private def box27919_11_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram136_run0.bind (run row27919Orientation.signs 10 0x321021a992a532a5a395a574a274a174a793a593))).map Grid.toRows)
private def box27919_11_gram136_run32 : Option (Grid 12) := box27919_11_gram136_run32Rows.map Grid.ofRows
private theorem box27919_11_gram136_run32_eq : (box27919_11_gram136_run0.bind (run row27919Orientation.signs 10 0x321021a992a532a5a395a574a274a174a793a593)) = box27919_11_gram136_run32 := by decide +kernel

private theorem box27919_11_gram136_run : box27919_11_gram135_left.bind (run row27919Orientation.signs 42 0x321021a992a532a5a395a574a274a174a793a593a193a753a543a352a395a574a274a5939253a352a79142712180a574a17482735273a791423121803270a1949173217380739753945354715371437132717031) = box27919_11_gram136_run32 :=
  run_from_eq row27919Orientation.signs 32 10 0x321021a992a532a5a395a574a274a174a793a593a193a753a543a352a395a574a274a5939253a352a79142712180a574a17482735273a791423121803270a1949173217380739753945354715371437132717031 box27919_11_gram136_run0_eq (box27919_11_gram136_run32_eq)

def box27919_11_gram136 : Tree 12 := .close 42 0x321021a992a532a5a395a574a274a174a793a593a193a753a543a352a395a574a274a5939253a352a79142712180a574a17482735273a791423121803270a1949173217380739753945354715371437132717031
private theorem box27919_11_gram136_checked : box27919_11_gram136.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram135_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram136_run (by decide +kernel)

private def box27919_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram135_right.bind (run row27919Orientation.signs 24 0x732032a5a395a574a793a593a753a253a543a352a395a5745273a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_11_gram137_run0 : Option (Grid 12) := box27919_11_gram137_run0Rows.map Grid.ofRows
private theorem box27919_11_gram137_run0_eq : (box27919_11_gram135_right.bind (run row27919Orientation.signs 24 0x732032a5a395a574a793a593a753a253a543a352a395a5745273a79153413270a1949173975394535471537143717031)) = box27919_11_gram137_run0 := by decide +kernel

private theorem box27919_11_gram137_run : box27919_11_gram135_right.bind (run row27919Orientation.signs 24 0x732032a5a395a574a793a593a753a253a543a352a395a5745273a79153413270a1949173975394535471537143717031) = box27919_11_gram137_run0 :=
  box27919_11_gram137_run0_eq

def box27919_11_gram137 : Tree 12 := .close 24 0x732032a5a395a574a793a593a753a253a543a352a395a5745273a79153413270a1949173975394535471537143717031
private theorem box27919_11_gram137_checked : box27919_11_gram137.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram135_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram137_run (by decide +kernel)

def box27919_11_gram135 : Tree 12 := .split 2 0x97839873 1 7 (-75871531539907) box27919_11_gram136 box27919_11_gram137
private theorem box27919_11_gram135_checked : box27919_11_gram135.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram134_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram135_run box27919_11_gram135_left_eq box27919_11_gram135_right_eq box27919_11_gram136_checked box27919_11_gram137_checked

private def box27919_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram134_right.bind (run row27919Orientation.signs 7 0x4231213097839873437132713270))).map Grid.toRows)
private def box27919_11_gram138_run0 : Option (Grid 12) := box27919_11_gram138_run0Rows.map Grid.ofRows
private theorem box27919_11_gram138_run0_eq : (box27919_11_gram134_right.bind (run row27919Orientation.signs 7 0x4231213097839873437132713270)) = box27919_11_gram138_run0 := by decide +kernel

private theorem box27919_11_gram138_run : box27919_11_gram134_right.bind (run row27919Orientation.signs 7 0x4231213097839873437132713270) = box27919_11_gram138_run0 :=
  box27919_11_gram138_run0_eq

private def box27919_11_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram138_run0 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27919_11_gram138_left : Option (Grid 12) := box27919_11_gram138_leftRows.map Grid.ofRows
private theorem box27919_11_gram138_left_eq : splitChild? row27919Orientation.signs box27919_11_gram138_run0 0 0 1 7 (-75871531539907) false = box27919_11_gram138_left := by decide +kernel

private def box27919_11_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram138_run0 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27919_11_gram138_right : Option (Grid 12) := box27919_11_gram138_rightRows.map Grid.ofRows
private theorem box27919_11_gram138_right_eq : splitChild? row27919Orientation.signs box27919_11_gram138_run0 0 0 1 7 (-75871531539907) true = box27919_11_gram138_right := by decide +kernel

private def box27919_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram138_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a193a753a543a352a395a295a574a274a593a352a7912180a574a174927382735273a7913270a1949173807397539453925354715371437132717031))).map Grid.toRows)
private def box27919_11_gram139_run0 : Option (Grid 12) := box27919_11_gram139_run0Rows.map Grid.ofRows
private theorem box27919_11_gram139_run0_eq : (box27919_11_gram138_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a193a753a543a352a395a295a574a274a593a352a7912180a574a174927382735273a7913270a1949173807397539453925354715371437132717031)) = box27919_11_gram139_run0 := by decide +kernel

private def box27919_11_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram139_run0.bind (run row27919Orientation.signs 7 0x321021a992a532a5a395a574a174))).map Grid.toRows)
private def box27919_11_gram139_run32 : Option (Grid 12) := box27919_11_gram139_run32Rows.map Grid.ofRows
private theorem box27919_11_gram139_run32_eq : (box27919_11_gram139_run0.bind (run row27919Orientation.signs 7 0x321021a992a532a5a395a574a174)) = box27919_11_gram139_run32 := by decide +kernel

private theorem box27919_11_gram139_run : box27919_11_gram138_left.bind (run row27919Orientation.signs 39 0x321021a992a532a5a395a574a174a793a593a193a753a543a352a395a295a574a274a593a352a7912180a574a174927382735273a7913270a1949173807397539453925354715371437132717031) = box27919_11_gram139_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0x321021a992a532a5a395a574a174a793a593a193a753a543a352a395a295a574a274a593a352a7912180a574a174927382735273a7913270a1949173807397539453925354715371437132717031 box27919_11_gram139_run0_eq (box27919_11_gram139_run32_eq)

def box27919_11_gram139 : Tree 12 := .close 39 0x321021a992a532a5a395a574a174a793a593a193a753a543a352a395a295a574a274a593a352a7912180a574a174927382735273a7913270a1949173807397539453925354715371437132717031
private theorem box27919_11_gram139_checked : box27919_11_gram139.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram138_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram139_run (by decide +kernel)

private def box27919_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram138_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a193a753a543a3522180a395a295a574a2749273827352739253a7913270a194917380739753945354715371437142717031))).map Grid.toRows)
private def box27919_11_gram140_run0 : Option (Grid 12) := box27919_11_gram140_run0Rows.map Grid.ofRows
private theorem box27919_11_gram140_run0_eq : (box27919_11_gram138_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a193a753a543a3522180a395a295a574a2749273827352739253a7913270a194917380739753945354715371437142717031)) = box27919_11_gram140_run0 := by decide +kernel

private def box27919_11_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram140_run0.bind (run row27919Orientation.signs 2 0x321021a9))).map Grid.toRows)
private def box27919_11_gram140_run32 : Option (Grid 12) := box27919_11_gram140_run32Rows.map Grid.ofRows
private theorem box27919_11_gram140_run32_eq : (box27919_11_gram140_run0.bind (run row27919Orientation.signs 2 0x321021a9)) = box27919_11_gram140_run32 := by decide +kernel

private theorem box27919_11_gram140_run : box27919_11_gram138_right.bind (run row27919Orientation.signs 34 0x321021a992a532a5a395a574a174a793a593a193a753a543a3522180a395a295a574a2749273827352739253a7913270a194917380739753945354715371437142717031) = box27919_11_gram140_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0x321021a992a532a5a395a574a174a793a593a193a753a543a3522180a395a295a574a2749273827352739253a7913270a194917380739753945354715371437142717031 box27919_11_gram140_run0_eq (box27919_11_gram140_run32_eq)

def box27919_11_gram140 : Tree 12 := .close 34 0x321021a992a532a5a395a574a174a793a593a193a753a543a3522180a395a295a574a2749273827352739253a7913270a194917380739753945354715371437142717031
private theorem box27919_11_gram140_checked : box27919_11_gram140.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram138_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram140_run (by decide +kernel)

def box27919_11_gram138 : Tree 12 := .split 7 0x4231213097839873437132713270 1 7 (-75871531539907) box27919_11_gram139 box27919_11_gram140
private theorem box27919_11_gram138_checked : box27919_11_gram138.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram134_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram138_run box27919_11_gram138_left_eq box27919_11_gram138_right_eq box27919_11_gram139_checked box27919_11_gram140_checked

def box27919_11_gram134 : Tree 12 := .split 1 0x7031 3 7 (76803797494450) box27919_11_gram135 box27919_11_gram138
private theorem box27919_11_gram134_checked : box27919_11_gram134.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram126_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram134_run box27919_11_gram134_left_eq box27919_11_gram134_right_eq box27919_11_gram135_checked box27919_11_gram138_checked

def box27919_11_gram126 : Tree 12 := .split 7 0x9783987543759783857397535371 1 7 (-81468816110441) box27919_11_gram127 box27919_11_gram134
private theorem box27919_11_gram126_checked : box27919_11_gram126.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram125_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram126_run box27919_11_gram126_left_eq box27919_11_gram126_right_eq box27919_11_gram127_checked box27919_11_gram134_checked

private def box27919_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram125_right.bind (run row27919Orientation.signs 10 0x4350321050212130987597838573975353713271))).map Grid.toRows)
private def box27919_11_gram141_run0 : Option (Grid 12) := box27919_11_gram141_run0Rows.map Grid.ofRows
private theorem box27919_11_gram141_run0_eq : (box27919_11_gram125_right.bind (run row27919Orientation.signs 10 0x4350321050212130987597838573975353713271)) = box27919_11_gram141_run0 := by decide +kernel

private theorem box27919_11_gram141_run : box27919_11_gram125_right.bind (run row27919Orientation.signs 10 0x4350321050212130987597838573975353713271) = box27919_11_gram141_run0 :=
  box27919_11_gram141_run0_eq

private def box27919_11_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram141_run0 0 0 1 7 (-81468816110441) false).map Grid.toRows)
private def box27919_11_gram141_left : Option (Grid 12) := box27919_11_gram141_leftRows.map Grid.ofRows
private theorem box27919_11_gram141_left_eq : splitChild? row27919Orientation.signs box27919_11_gram141_run0 0 0 1 7 (-81468816110441) false = box27919_11_gram141_left := by decide +kernel

private def box27919_11_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram141_run0 0 0 1 7 (-81468816110441) true).map Grid.toRows)
private def box27919_11_gram141_right : Option (Grid 12) := box27919_11_gram141_rightRows.map Grid.ofRows
private theorem box27919_11_gram141_right_eq : splitChild? row27919Orientation.signs box27919_11_gram141_run0 0 0 1 7 (-81468816110441) true = box27919_11_gram141_right := by decide +kernel

private def box27919_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram141_left.bind (run row27919Orientation.signs 10 0x3210213032102130321021304253437182713271))).map Grid.toRows)
private def box27919_11_gram142_run0 : Option (Grid 12) := box27919_11_gram142_run0Rows.map Grid.ofRows
private theorem box27919_11_gram142_run0_eq : (box27919_11_gram141_left.bind (run row27919Orientation.signs 10 0x3210213032102130321021304253437182713271)) = box27919_11_gram142_run0 := by decide +kernel

private theorem box27919_11_gram142_run : box27919_11_gram141_left.bind (run row27919Orientation.signs 10 0x3210213032102130321021304253437182713271) = box27919_11_gram142_run0 :=
  box27919_11_gram142_run0_eq

private def box27919_11_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram142_run0 0 0 3 7 (88205536847640) false).map Grid.toRows)
private def box27919_11_gram142_left : Option (Grid 12) := box27919_11_gram142_leftRows.map Grid.ofRows
private theorem box27919_11_gram142_left_eq : splitChild? row27919Orientation.signs box27919_11_gram142_run0 0 0 3 7 (88205536847640) false = box27919_11_gram142_left := by decide +kernel

private def box27919_11_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram142_run0 0 0 3 7 (88205536847640) true).map Grid.toRows)
private def box27919_11_gram142_right : Option (Grid 12) := box27919_11_gram142_rightRows.map Grid.ofRows
private theorem box27919_11_gram142_right_eq : splitChild? row27919Orientation.signs box27919_11_gram142_run0 0 0 3 7 (88205536847640) true = box27919_11_gram142_right := by decide +kernel

private def box27919_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram142_left.bind (run row27919Orientation.signs 6 0x957391739783827397535371))).map Grid.toRows)
private def box27919_11_gram143_run0 : Option (Grid 12) := box27919_11_gram143_run0Rows.map Grid.ofRows
private theorem box27919_11_gram143_run0_eq : (box27919_11_gram142_left.bind (run row27919Orientation.signs 6 0x957391739783827397535371)) = box27919_11_gram143_run0 := by decide +kernel

private theorem box27919_11_gram143_run : box27919_11_gram142_left.bind (run row27919Orientation.signs 6 0x957391739783827397535371) = box27919_11_gram143_run0 :=
  box27919_11_gram143_run0_eq

private def box27919_11_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram143_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27919_11_gram143_left : Option (Grid 12) := box27919_11_gram143_leftRows.map Grid.ofRows
private theorem box27919_11_gram143_left_eq : splitChild? row27919Orientation.signs box27919_11_gram143_run0 0 0 1 7 (-87066100680975) false = box27919_11_gram143_left := by decide +kernel

private def box27919_11_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram143_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27919_11_gram143_right : Option (Grid 12) := box27919_11_gram143_rightRows.map Grid.ofRows
private theorem box27919_11_gram143_right_eq : splitChild? row27919Orientation.signs box27919_11_gram143_run0 0 0 1 7 (-87066100680975) true = box27919_11_gram143_right := by decide +kernel

private def box27919_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram143_left.bind (run row27919Orientation.signs 32 0x21a8a2b6ba84a174a893a793a352a842b281a890a590a395b475b1758273a543a062a352a291b7814271213032105287a395b175a3946084a574a174a742a791a29184714271a0419431403150212130b785a194987385739173817390738073945392535471537143718271527132717031))).map Grid.toRows)
private def box27919_11_gram144_run0 : Option (Grid 12) := box27919_11_gram144_run0Rows.map Grid.ofRows
private theorem box27919_11_gram144_run0_eq : (box27919_11_gram143_left.bind (run row27919Orientation.signs 32 0x21a8a2b6ba84a174a893a793a352a842b281a890a590a395b475b1758273a543a062a352a291b7814271213032105287a395b175a3946084a574a174a742a791a29184714271a0419431403150212130b785a194987385739173817390738073945392535471537143718271527132717031)) = box27919_11_gram144_run0 := by decide +kernel

private def box27919_11_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram144_run0.bind (run row27919Orientation.signs 25 0x21a8a2b6ba84a174a893a793a352a842b281a890a590a395b475b1758273a543a062a352a291b7814271213032105287a395))).map Grid.toRows)
private def box27919_11_gram144_run32 : Option (Grid 12) := box27919_11_gram144_run32Rows.map Grid.ofRows
private theorem box27919_11_gram144_run32_eq : (box27919_11_gram144_run0.bind (run row27919Orientation.signs 25 0x21a8a2b6ba84a174a893a793a352a842b281a890a590a395b475b1758273a543a062a352a291b7814271213032105287a395)) = box27919_11_gram144_run32 := by decide +kernel

private theorem box27919_11_gram144_run : box27919_11_gram143_left.bind (run row27919Orientation.signs 57 0x21a8a2b6ba84a174a893a793a352a842b281a890a590a395b475b1758273a543a062a352a291b7814271213032105287a395b175a3946084a574a174a742a791a29184714271a0419431403150212130b785a194987385739173817390738073945392535471537143718271527132717031) = box27919_11_gram144_run32 :=
  run_from_eq row27919Orientation.signs 32 25 0x21a8a2b6ba84a174a893a793a352a842b281a890a590a395b475b1758273a543a062a352a291b7814271213032105287a395b175a3946084a574a174a742a791a29184714271a0419431403150212130b785a194987385739173817390738073945392535471537143718271527132717031 box27919_11_gram144_run0_eq (box27919_11_gram144_run32_eq)

def box27919_11_gram144 : Tree 12 := .close 57 0x21a8a2b6ba84a174a893a793a352a842b281a890a590a395b475b1758273a543a062a352a291b7814271213032105287a395b175a3946084a574a174a742a791a29184714271a0419431403150212130b785a194987385739173817390738073945392535471537143718271527132717031
private theorem box27919_11_gram144_checked : box27919_11_gram144.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram143_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram144_run (by decide +kernel)

private def box27919_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram143_right.bind (run row27919Orientation.signs 32 0x21a992a5a574a174a793a19392739173a253a592a352a721a74021309720329792a5a395a295a095a174a793a593a543a062a35252875087a395a295a3946084a5749273a742a791a2918571847142714031218092703270a1945273917381739073807397539453925394715471537143717031))).map Grid.toRows)
private def box27919_11_gram145_run0 : Option (Grid 12) := box27919_11_gram145_run0Rows.map Grid.ofRows
private theorem box27919_11_gram145_run0_eq : (box27919_11_gram143_right.bind (run row27919Orientation.signs 32 0x21a992a5a574a174a793a19392739173a253a592a352a721a74021309720329792a5a395a295a095a174a793a593a543a062a35252875087a395a295a3946084a5749273a742a791a2918571847142714031218092703270a1945273917381739073807397539453925394715471537143717031)) = box27919_11_gram145_run0 := by decide +kernel

private def box27919_11_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram145_run0.bind (run row27919Orientation.signs 26 0x21a992a5a574a174a793a19392739173a253a592a352a721a74021309720329792a5a395a295a095a174a793a593a543a062a352))).map Grid.toRows)
private def box27919_11_gram145_run32 : Option (Grid 12) := box27919_11_gram145_run32Rows.map Grid.ofRows
private theorem box27919_11_gram145_run32_eq : (box27919_11_gram145_run0.bind (run row27919Orientation.signs 26 0x21a992a5a574a174a793a19392739173a253a592a352a721a74021309720329792a5a395a295a095a174a793a593a543a062a352)) = box27919_11_gram145_run32 := by decide +kernel

private theorem box27919_11_gram145_run : box27919_11_gram143_right.bind (run row27919Orientation.signs 58 0x21a992a5a574a174a793a19392739173a253a592a352a721a74021309720329792a5a395a295a095a174a793a593a543a062a35252875087a395a295a3946084a5749273a742a791a2918571847142714031218092703270a1945273917381739073807397539453925394715471537143717031) = box27919_11_gram145_run32 :=
  run_from_eq row27919Orientation.signs 32 26 0x21a992a5a574a174a793a19392739173a253a592a352a721a74021309720329792a5a395a295a095a174a793a593a543a062a35252875087a395a295a3946084a5749273a742a791a2918571847142714031218092703270a1945273917381739073807397539453925394715471537143717031 box27919_11_gram145_run0_eq (box27919_11_gram145_run32_eq)

def box27919_11_gram145 : Tree 12 := .close 58 0x21a992a5a574a174a793a19392739173a253a592a352a721a74021309720329792a5a395a295a095a174a793a593a543a062a35252875087a395a295a3946084a5749273a742a791a2918571847142714031218092703270a1945273917381739073807397539453925394715471537143717031
private theorem box27919_11_gram145_checked : box27919_11_gram145.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram143_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram145_run (by decide +kernel)

def box27919_11_gram143 : Tree 12 := .split 6 0x957391739783827397535371 1 7 (-87066100680975) box27919_11_gram144 box27919_11_gram145
private theorem box27919_11_gram143_checked : box27919_11_gram143.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram142_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram143_run box27919_11_gram143_left_eq box27919_11_gram143_right_eq box27919_11_gram144_checked box27919_11_gram145_checked

private def box27919_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram142_right.bind (run row27919Orientation.signs 32 0xb162b1526152b281b26165b861b8528785b6b18686736573827365b26182b15276325271b2616180632032106387b17582736173b7536082763260816371213063203210b397b7536182615260526582b3978273b753213032102130321021305287b78597838573817380735073537132717031))).map Grid.toRows)
private def box27919_11_gram146_run0 : Option (Grid 12) := box27919_11_gram146_run0Rows.map Grid.ofRows
private theorem box27919_11_gram146_run0_eq : (box27919_11_gram142_right.bind (run row27919Orientation.signs 32 0xb162b1526152b281b26165b861b8528785b6b18686736573827365b26182b15276325271b2616180632032106387b17582736173b7536082763260816371213063203210b397b7536182615260526582b3978273b753213032102130321021305287b78597838573817380735073537132717031)) = box27919_11_gram146_run0 := by decide +kernel

private def box27919_11_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram146_run0.bind (run row27919Orientation.signs 26 0xb162b1526152b281b26165b861b8528785b6b18686736573827365b26182b15276325271b2616180632032106387b17582736173))).map Grid.toRows)
private def box27919_11_gram146_run32 : Option (Grid 12) := box27919_11_gram146_run32Rows.map Grid.ofRows
private theorem box27919_11_gram146_run32_eq : (box27919_11_gram146_run0.bind (run row27919Orientation.signs 26 0xb162b1526152b281b26165b861b8528785b6b18686736573827365b26182b15276325271b2616180632032106387b17582736173)) = box27919_11_gram146_run32 := by decide +kernel

private theorem box27919_11_gram146_run : box27919_11_gram142_right.bind (run row27919Orientation.signs 58 0xb162b1526152b281b26165b861b8528785b6b18686736573827365b26182b15276325271b2616180632032106387b17582736173b7536082763260816371213063203210b397b7536182615260526582b3978273b753213032102130321021305287b78597838573817380735073537132717031) = box27919_11_gram146_run32 :=
  run_from_eq row27919Orientation.signs 32 26 0xb162b1526152b281b26165b861b8528785b6b18686736573827365b26182b15276325271b2616180632032106387b17582736173b7536082763260816371213063203210b397b7536182615260526582b3978273b753213032102130321021305287b78597838573817380735073537132717031 box27919_11_gram146_run0_eq (box27919_11_gram146_run32_eq)

def box27919_11_gram146 : Tree 12 := .close 58 0xb162b1526152b281b26165b861b8528785b6b18686736573827365b26182b15276325271b2616180632032106387b17582736173b7536082763260816371213063203210b397b7536182615260526582b3978273b753213032102130321021305287b78597838573817380735073537132717031
private theorem box27919_11_gram146_checked : box27919_11_gram146.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram142_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram146_run (by decide +kernel)

def box27919_11_gram142 : Tree 12 := .split 10 0x3210213032102130321021304253437182713271 3 7 (88205536847640) box27919_11_gram143 box27919_11_gram146
private theorem box27919_11_gram142_checked : box27919_11_gram142.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram141_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram142_run box27919_11_gram142_left_eq box27919_11_gram142_right_eq box27919_11_gram143_checked box27919_11_gram146_checked

private def box27919_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram141_right.bind (run row27919Orientation.signs 3 0x425354714371))).map Grid.toRows)
private def box27919_11_gram147_run0 : Option (Grid 12) := box27919_11_gram147_run0Rows.map Grid.ofRows
private theorem box27919_11_gram147_run0_eq : (box27919_11_gram141_right.bind (run row27919Orientation.signs 3 0x425354714371)) = box27919_11_gram147_run0 := by decide +kernel

private theorem box27919_11_gram147_run : box27919_11_gram141_right.bind (run row27919Orientation.signs 3 0x425354714371) = box27919_11_gram147_run0 :=
  box27919_11_gram147_run0_eq

private def box27919_11_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram147_run0 0 0 3 7 (88205536847640) false).map Grid.toRows)
private def box27919_11_gram147_left : Option (Grid 12) := box27919_11_gram147_leftRows.map Grid.ofRows
private theorem box27919_11_gram147_left_eq : splitChild? row27919Orientation.signs box27919_11_gram147_run0 0 0 3 7 (88205536847640) false = box27919_11_gram147_left := by decide +kernel

private def box27919_11_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram147_run0 0 0 3 7 (88205536847640) true).map Grid.toRows)
private def box27919_11_gram147_right : Option (Grid 12) := box27919_11_gram147_rightRows.map Grid.ofRows
private theorem box27919_11_gram147_right_eq : splitChild? row27919Orientation.signs box27919_11_gram147_run0 0 0 3 7 (88205536847640) true = box27919_11_gram147_right := by decide +kernel

private def box27919_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram147_left.bind (run row27919Orientation.signs 5 0x95739173327097837031))).map Grid.toRows)
private def box27919_11_gram148_run0 : Option (Grid 12) := box27919_11_gram148_run0Rows.map Grid.ofRows
private theorem box27919_11_gram148_run0_eq : (box27919_11_gram147_left.bind (run row27919Orientation.signs 5 0x95739173327097837031)) = box27919_11_gram148_run0 := by decide +kernel

private theorem box27919_11_gram148_run : box27919_11_gram147_left.bind (run row27919Orientation.signs 5 0x95739173327097837031) = box27919_11_gram148_run0 :=
  box27919_11_gram148_run0_eq

private def box27919_11_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram148_run0 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27919_11_gram148_left : Option (Grid 12) := box27919_11_gram148_leftRows.map Grid.ofRows
private theorem box27919_11_gram148_left_eq : splitChild? row27919Orientation.signs box27919_11_gram148_run0 0 0 1 7 (-75871531539907) false = box27919_11_gram148_left := by decide +kernel

private def box27919_11_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram148_run0 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27919_11_gram148_right : Option (Grid 12) := box27919_11_gram148_rightRows.map Grid.ofRows
private theorem box27919_11_gram148_right_eq : splitChild? row27919Orientation.signs box27919_11_gram148_run0 0 0 1 7 (-75871531539907) true = box27919_11_gram148_right := by decide +kernel

private def box27919_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram148_left.bind (run row27919Orientation.signs 32 0x91a2a192a2812130329792a5a174a893a793a593a543a352a395a574a2749273a742a791a291a28182714271a841218092703270a8b95287a19498738573827391738173907380739753945392539471547153714371827132717031))).map Grid.toRows)
private def box27919_11_gram149_run0 : Option (Grid 12) := box27919_11_gram149_run0Rows.map Grid.ofRows
private theorem box27919_11_gram149_run0_eq : (box27919_11_gram148_left.bind (run row27919Orientation.signs 32 0x91a2a192a2812130329792a5a174a893a793a593a543a352a395a574a2749273a742a791a291a28182714271a841218092703270a8b95287a19498738573827391738173907380739753945392539471547153714371827132717031)) = box27919_11_gram149_run0 := by decide +kernel

private def box27919_11_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram149_run0.bind (run row27919Orientation.signs 14 0x91a2a192a2812130329792a5a174a893a793a593a543a352a395a574))).map Grid.toRows)
private def box27919_11_gram149_run32 : Option (Grid 12) := box27919_11_gram149_run32Rows.map Grid.ofRows
private theorem box27919_11_gram149_run32_eq : (box27919_11_gram149_run0.bind (run row27919Orientation.signs 14 0x91a2a192a2812130329792a5a174a893a793a593a543a352a395a574)) = box27919_11_gram149_run32 := by decide +kernel

private theorem box27919_11_gram149_run : box27919_11_gram148_left.bind (run row27919Orientation.signs 46 0x91a2a192a2812130329792a5a174a893a793a593a543a352a395a574a2749273a742a791a291a28182714271a841218092703270a8b95287a19498738573827391738173907380739753945392539471547153714371827132717031) = box27919_11_gram149_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x91a2a192a2812130329792a5a174a893a793a593a543a352a395a574a2749273a742a791a291a28182714271a841218092703270a8b95287a19498738573827391738173907380739753945392539471547153714371827132717031 box27919_11_gram149_run0_eq (box27919_11_gram149_run32_eq)

def box27919_11_gram149 : Tree 12 := .close 46 0x91a2a192a2812130329792a5a174a893a793a593a543a352a395a574a2749273a742a791a291a28182714271a841218092703270a8b95287a19498738573827391738173907380739753945392539471547153714371827132717031
private theorem box27919_11_gram149_checked : box27919_11_gram149.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram148_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram149_run (by decide +kernel)

private def box27919_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram148_right.bind (run row27919Orientation.signs 29 0x42a992a5a27494a3a793a593a543a352a29142712180a395a574a174927382735273a7913270a194917380739753945392535471537143717031))).map Grid.toRows)
private def box27919_11_gram150_run0 : Option (Grid 12) := box27919_11_gram150_run0Rows.map Grid.ofRows
private theorem box27919_11_gram150_run0_eq : (box27919_11_gram148_right.bind (run row27919Orientation.signs 29 0x42a992a5a27494a3a793a593a543a352a29142712180a395a574a174927382735273a7913270a194917380739753945392535471537143717031)) = box27919_11_gram150_run0 := by decide +kernel

private theorem box27919_11_gram150_run : box27919_11_gram148_right.bind (run row27919Orientation.signs 29 0x42a992a5a27494a3a793a593a543a352a29142712180a395a574a174927382735273a7913270a194917380739753945392535471537143717031) = box27919_11_gram150_run0 :=
  box27919_11_gram150_run0_eq

def box27919_11_gram150 : Tree 12 := .close 29 0x42a992a5a27494a3a793a593a543a352a29142712180a395a574a174927382735273a7913270a194917380739753945392535471537143717031
private theorem box27919_11_gram150_checked : box27919_11_gram150.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram148_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram150_run (by decide +kernel)

def box27919_11_gram148 : Tree 12 := .split 5 0x95739173327097837031 1 7 (-75871531539907) box27919_11_gram149 box27919_11_gram150
private theorem box27919_11_gram148_checked : box27919_11_gram148.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram147_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram148_run box27919_11_gram148_left_eq box27919_11_gram148_right_eq box27919_11_gram149_checked box27919_11_gram150_checked

private def box27919_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram147_right.bind (run row27919Orientation.signs 32 0x9074709294a092a5a574a062a2816081a890a790a590a190a740529792a5a174a543a0436182a062a352a791608161a8a395a295a574a1749273a543a852a352a891a7918271a841a03121803210a395a295a574a274a1749273a7918271a1942180321061b89475618495739173907384718271427140314280218050975287978398738573827381738073975392535371437132717031))).map Grid.toRows)
private def box27919_11_gram151_run0 : Option (Grid 12) := box27919_11_gram151_run0Rows.map Grid.ofRows
private theorem box27919_11_gram151_run0_eq : (box27919_11_gram147_right.bind (run row27919Orientation.signs 32 0x9074709294a092a5a574a062a2816081a890a790a590a190a740529792a5a174a543a0436182a062a352a791608161a8a395a295a574a1749273a543a852a352a891a7918271a841a03121803210a395a295a574a274a1749273a7918271a1942180321061b89475618495739173907384718271427140314280218050975287978398738573827381738073975392535371437132717031)) = box27919_11_gram151_run0 := by decide +kernel

private def box27919_11_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram151_run0.bind (run row27919Orientation.signs 32 0x9074709294a092a5a574a062a2816081a890a790a590a190a740529792a5a174a543a0436182a062a352a791608161a8a395a295a574a1749273a543a852a352a891a7918271a841a03121803210a395a295a574a274a174))).map Grid.toRows)
private def box27919_11_gram151_run32 : Option (Grid 12) := box27919_11_gram151_run32Rows.map Grid.ofRows
private theorem box27919_11_gram151_run32_eq : (box27919_11_gram151_run0.bind (run row27919Orientation.signs 32 0x9074709294a092a5a574a062a2816081a890a790a590a190a740529792a5a174a543a0436182a062a352a791608161a8a395a295a574a1749273a543a852a352a891a7918271a841a03121803210a395a295a574a274a174)) = box27919_11_gram151_run32 := by decide +kernel

private def box27919_11_gram151_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram151_run32.bind (run row27919Orientation.signs 12 0x9074709294a092a5a574a062a2816081a890a790a590a190))).map Grid.toRows)
private def box27919_11_gram151_run64 : Option (Grid 12) := box27919_11_gram151_run64Rows.map Grid.ofRows
private theorem box27919_11_gram151_run64_eq : (box27919_11_gram151_run32.bind (run row27919Orientation.signs 12 0x9074709294a092a5a574a062a2816081a890a790a590a190)) = box27919_11_gram151_run64 := by decide +kernel

private theorem box27919_11_gram151_run : box27919_11_gram147_right.bind (run row27919Orientation.signs 76 0x9074709294a092a5a574a062a2816081a890a790a590a190a740529792a5a174a543a0436182a062a352a791608161a8a395a295a574a1749273a543a852a352a891a7918271a841a03121803210a395a295a574a274a1749273a7918271a1942180321061b89475618495739173907384718271427140314280218050975287978398738573827381738073975392535371437132717031) = box27919_11_gram151_run64 :=
  run_from_eq row27919Orientation.signs 32 44 0x9074709294a092a5a574a062a2816081a890a790a590a190a740529792a5a174a543a0436182a062a352a791608161a8a395a295a574a1749273a543a852a352a891a7918271a841a03121803210a395a295a574a274a1749273a7918271a1942180321061b89475618495739173907384718271427140314280218050975287978398738573827381738073975392535371437132717031 box27919_11_gram151_run0_eq (run_from_eq row27919Orientation.signs 32 12 0x9074709294a092a5a574a062a2816081a890a790a590a190a740529792a5a174a543a0436182a062a352a791608161a8a395a295a574a1749273a543a852a352a891a7918271a841a03121803210a395a295a574a274a174 box27919_11_gram151_run32_eq (box27919_11_gram151_run64_eq))

def box27919_11_gram151 : Tree 12 := .close 76 0x9074709294a092a5a574a062a2816081a890a790a590a190a740529792a5a174a543a0436182a062a352a791608161a8a395a295a574a1749273a543a852a352a891a7918271a841a03121803210a395a295a574a274a1749273a7918271a1942180321061b89475618495739173907384718271427140314280218050975287978398738573827381738073975392535371437132717031
private theorem box27919_11_gram151_checked : box27919_11_gram151.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram147_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram151_run (by decide +kernel)

def box27919_11_gram147 : Tree 12 := .split 3 0x425354714371 3 7 (88205536847640) box27919_11_gram148 box27919_11_gram151
private theorem box27919_11_gram147_checked : box27919_11_gram147.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram141_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram147_run box27919_11_gram147_left_eq box27919_11_gram147_right_eq box27919_11_gram148_checked box27919_11_gram151_checked

def box27919_11_gram141 : Tree 12 := .split 10 0x4350321050212130987597838573975353713271 1 7 (-81468816110441) box27919_11_gram142 box27919_11_gram147
private theorem box27919_11_gram141_checked : box27919_11_gram141.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram125_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram141_run box27919_11_gram141_left_eq box27919_11_gram141_right_eq box27919_11_gram142_checked box27919_11_gram147_checked

def box27919_11_gram125 : Tree 12 := .split 2 0x85415471 3 7 (82504667171045) box27919_11_gram126 box27919_11_gram141
theorem box27919_11_gram125_checked : box27919_11_gram125.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram111_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram125_run box27919_11_gram125_left_eq box27919_11_gram125_right_eq box27919_11_gram126_checked box27919_11_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
