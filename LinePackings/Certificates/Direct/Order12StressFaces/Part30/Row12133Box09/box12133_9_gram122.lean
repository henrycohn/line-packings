module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

/-! # Gram checks for row 12133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram82_right.bind (run row12133Orientation.signs 2 0xba84b498))).map Grid.toRows)
private def box12133_9_gram122_run0 : Option (Grid 12) := box12133_9_gram122_run0Rows.map Grid.ofRows
private theorem box12133_9_gram122_run0_eq : (box12133_9_gram82_right.bind (run row12133Orientation.signs 2 0xba84b498)) = box12133_9_gram122_run0 := by decide +kernel

private theorem box12133_9_gram122_run : box12133_9_gram82_right.bind (run row12133Orientation.signs 2 0xba84b498) = box12133_9_gram122_run0 :=
  box12133_9_gram122_run0_eq

private def box12133_9_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram122_run0 0 0 1 10 (46338011280154) false).map Grid.toRows)
private def box12133_9_gram122_left : Option (Grid 12) := box12133_9_gram122_leftRows.map Grid.ofRows
private theorem box12133_9_gram122_left_eq : splitChild? row12133Orientation.signs box12133_9_gram122_run0 0 0 1 10 (46338011280154) false = box12133_9_gram122_left := by decide +kernel

private def box12133_9_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram122_run0 0 0 1 10 (46338011280154) true).map Grid.toRows)
private def box12133_9_gram122_right : Option (Grid 12) := box12133_9_gram122_rightRows.map Grid.ofRows
private theorem box12133_9_gram122_right_eq : splitChild? row12133Orientation.signs box12133_9_gram122_run0 0 0 1 10 (46338011280154) true = box12133_9_gram122_right := by decide +kernel

private def box12133_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram122_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_9_gram123_run0 : Option (Grid 12) := box12133_9_gram123_run0Rows.map Grid.ofRows
private theorem box12133_9_gram123_run0_eq : (box12133_9_gram122_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_9_gram123_run0 := by decide +kernel

private theorem box12133_9_gram123_run : box12133_9_gram122_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_9_gram123_run0 :=
  box12133_9_gram123_run0_eq

private def box12133_9_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram123_run0 0 0 1 8 (140016987361936) false).map Grid.toRows)
private def box12133_9_gram123_left : Option (Grid 12) := box12133_9_gram123_leftRows.map Grid.ofRows
private theorem box12133_9_gram123_left_eq : splitChild? row12133Orientation.signs box12133_9_gram123_run0 0 0 1 8 (140016987361936) false = box12133_9_gram123_left := by decide +kernel

private def box12133_9_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram123_run0 0 0 1 8 (140016987361936) true).map Grid.toRows)
private def box12133_9_gram123_right : Option (Grid 12) := box12133_9_gram123_rightRows.map Grid.ofRows
private theorem box12133_9_gram123_right_eq : splitChild? row12133Orientation.signs box12133_9_gram123_run0 0 0 1 8 (140016987361936) true = box12133_9_gram123_right := by decide +kernel

private def box12133_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram123_left.bind (run row12133Orientation.signs 24 0xb0626032b2a1ba71ba21b7212130a210321021b772b6b243b7a1ba41a041b73132404210b1989184b084438140818031))).map Grid.toRows)
private def box12133_9_gram124_run0 : Option (Grid 12) := box12133_9_gram124_run0Rows.map Grid.ofRows
private theorem box12133_9_gram124_run0_eq : (box12133_9_gram123_left.bind (run row12133Orientation.signs 24 0xb0626032b2a1ba71ba21b7212130a210321021b772b6b243b7a1ba41a041b73132404210b1989184b084438140818031)) = box12133_9_gram124_run0 := by decide +kernel

private theorem box12133_9_gram124_run : box12133_9_gram123_left.bind (run row12133Orientation.signs 24 0xb0626032b2a1ba71ba21b7212130a210321021b772b6b243b7a1ba41a041b73132404210b1989184b084438140818031) = box12133_9_gram124_run0 :=
  box12133_9_gram124_run0_eq

def box12133_9_gram124 : Tree 12 := .close 24 0xb0626032b2a1ba71ba21b7212130a210321021b772b6b243b7a1ba41a041b73132404210b1989184b084438140818031
private theorem box12133_9_gram124_checked : box12133_9_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram123_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram124_run (by decide +kernel)

private def box12133_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram123_right.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
private def box12133_9_gram125_run0 : Option (Grid 12) := box12133_9_gram125_run0Rows.map Grid.ofRows
private theorem box12133_9_gram125_run0_eq : (box12133_9_gram123_right.bind (run row12133Orientation.signs 1 0x4081)) = box12133_9_gram125_run0 := by decide +kernel

private theorem box12133_9_gram125_run : box12133_9_gram123_right.bind (run row12133Orientation.signs 1 0x4081) = box12133_9_gram125_run0 :=
  box12133_9_gram125_run0_eq

private def box12133_9_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram125_run0 0 0 4 8 (80779089740227) false).map Grid.toRows)
private def box12133_9_gram125_left : Option (Grid 12) := box12133_9_gram125_leftRows.map Grid.ofRows
private theorem box12133_9_gram125_left_eq : splitChild? row12133Orientation.signs box12133_9_gram125_run0 0 0 4 8 (80779089740227) false = box12133_9_gram125_left := by decide +kernel

private def box12133_9_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram125_run0 0 0 4 8 (80779089740227) true).map Grid.toRows)
private def box12133_9_gram125_right : Option (Grid 12) := box12133_9_gram125_rightRows.map Grid.ofRows
private theorem box12133_9_gram125_right_eq : splitChild? row12133Orientation.signs box12133_9_gram125_run0 0 0 4 8 (80779089740227) true = box12133_9_gram125_right := by decide +kernel

private def box12133_9_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram125_left.bind (run row12133Orientation.signs 27 0xb13232b1b2312130321021b772b6b27172b6b7a6b7a1b2a1ba71ba51ba41b731b384b1845183b580b4985398b198ba849384b0844381))).map Grid.toRows)
private def box12133_9_gram126_run0 : Option (Grid 12) := box12133_9_gram126_run0Rows.map Grid.ofRows
private theorem box12133_9_gram126_run0_eq : (box12133_9_gram125_left.bind (run row12133Orientation.signs 27 0xb13232b1b2312130321021b772b6b27172b6b7a6b7a1b2a1ba71ba51ba41b731b384b1845183b580b4985398b198ba849384b0844381)) = box12133_9_gram126_run0 := by decide +kernel

private theorem box12133_9_gram126_run : box12133_9_gram125_left.bind (run row12133Orientation.signs 27 0xb13232b1b2312130321021b772b6b27172b6b7a6b7a1b2a1ba71ba51ba41b731b384b1845183b580b4985398b198ba849384b0844381) = box12133_9_gram126_run0 :=
  box12133_9_gram126_run0_eq

def box12133_9_gram126 : Tree 12 := .close 27 0xb13232b1b2312130321021b772b6b27172b6b7a6b7a1b2a1ba71ba51ba41b731b384b1845183b580b4985398b198ba849384b0844381
private theorem box12133_9_gram126_checked : box12133_9_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram125_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram126_run (by decide +kernel)

private def box12133_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram125_right.bind (run row12133Orientation.signs 18 0xb3212130321021b772b6b384b243b7a1ba71ba41b73132404210b498b198918443814081))).map Grid.toRows)
private def box12133_9_gram127_run0 : Option (Grid 12) := box12133_9_gram127_run0Rows.map Grid.ofRows
private theorem box12133_9_gram127_run0_eq : (box12133_9_gram125_right.bind (run row12133Orientation.signs 18 0xb3212130321021b772b6b384b243b7a1ba71ba41b73132404210b498b198918443814081)) = box12133_9_gram127_run0 := by decide +kernel

private theorem box12133_9_gram127_run : box12133_9_gram125_right.bind (run row12133Orientation.signs 18 0xb3212130321021b772b6b384b243b7a1ba71ba41b73132404210b498b198918443814081) = box12133_9_gram127_run0 :=
  box12133_9_gram127_run0_eq

def box12133_9_gram127 : Tree 12 := .close 18 0xb3212130321021b772b6b384b243b7a1ba71ba41b73132404210b498b198918443814081
private theorem box12133_9_gram127_checked : box12133_9_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram125_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram127_run (by decide +kernel)

def box12133_9_gram125 : Tree 12 := .split 1 0x4081 4 8 (80779089740227) box12133_9_gram126 box12133_9_gram127
private theorem box12133_9_gram125_checked : box12133_9_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram123_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram125_run box12133_9_gram125_left_eq box12133_9_gram125_right_eq box12133_9_gram126_checked box12133_9_gram127_checked

def box12133_9_gram123 : Tree 12 := .split 1 0x42a1 1 8 (140016987361936) box12133_9_gram124 box12133_9_gram125
private theorem box12133_9_gram123_checked : box12133_9_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram122_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram123_run box12133_9_gram123_left_eq box12133_9_gram123_right_eq box12133_9_gram124_checked box12133_9_gram125_checked

private def box12133_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram122_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_9_gram128_run0 : Option (Grid 12) := box12133_9_gram128_run0Rows.map Grid.ofRows
private theorem box12133_9_gram128_run0_eq : (box12133_9_gram122_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_9_gram128_run0 := by decide +kernel

private theorem box12133_9_gram128_run : box12133_9_gram122_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_9_gram128_run0 :=
  box12133_9_gram128_run0_eq

private def box12133_9_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram128_run0 0 0 1 8 (140016987361936) false).map Grid.toRows)
private def box12133_9_gram128_left : Option (Grid 12) := box12133_9_gram128_leftRows.map Grid.ofRows
private theorem box12133_9_gram128_left_eq : splitChild? row12133Orientation.signs box12133_9_gram128_run0 0 0 1 8 (140016987361936) false = box12133_9_gram128_left := by decide +kernel

private def box12133_9_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram128_run0 0 0 1 8 (140016987361936) true).map Grid.toRows)
private def box12133_9_gram128_right : Option (Grid 12) := box12133_9_gram128_rightRows.map Grid.ofRows
private theorem box12133_9_gram128_right_eq : splitChild? row12133Orientation.signs box12133_9_gram128_run0 0 0 1 8 (140016987361936) true = box12133_9_gram128_right := by decide +kernel

private def box12133_9_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram128_left.bind (run row12133Orientation.signs 14 0x3240421042a12130324042102130b58032404210b084438140818031))).map Grid.toRows)
private def box12133_9_gram129_run0 : Option (Grid 12) := box12133_9_gram129_run0Rows.map Grid.ofRows
private theorem box12133_9_gram129_run0_eq : (box12133_9_gram128_left.bind (run row12133Orientation.signs 14 0x3240421042a12130324042102130b58032404210b084438140818031)) = box12133_9_gram129_run0 := by decide +kernel

private theorem box12133_9_gram129_run : box12133_9_gram128_left.bind (run row12133Orientation.signs 14 0x3240421042a12130324042102130b58032404210b084438140818031) = box12133_9_gram129_run0 :=
  box12133_9_gram129_run0_eq

private def box12133_9_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram129_run0 0 0 4 8 (80779089740227) false).map Grid.toRows)
private def box12133_9_gram129_left : Option (Grid 12) := box12133_9_gram129_leftRows.map Grid.ofRows
private theorem box12133_9_gram129_left_eq : splitChild? row12133Orientation.signs box12133_9_gram129_run0 0 0 4 8 (80779089740227) false = box12133_9_gram129_left := by decide +kernel

private def box12133_9_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram129_run0 0 0 4 8 (80779089740227) true).map Grid.toRows)
private def box12133_9_gram129_right : Option (Grid 12) := box12133_9_gram129_rightRows.map Grid.ofRows
private theorem box12133_9_gram129_right_eq : splitChild? row12133Orientation.signs box12133_9_gram129_run0 0 0 4 8 (80779089740227) true = box12133_9_gram129_right := by decide +kernel

private def box12133_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram129_left.bind (run row12133Orientation.signs 19 0x312021b772b632b4b384b7a1b7314210b498b198ba85ba84b1849184b24342a14381a8412130))).map Grid.toRows)
private def box12133_9_gram130_run0 : Option (Grid 12) := box12133_9_gram130_run0Rows.map Grid.ofRows
private theorem box12133_9_gram130_run0_eq : (box12133_9_gram129_left.bind (run row12133Orientation.signs 19 0x312021b772b632b4b384b7a1b7314210b498b198ba85ba84b1849184b24342a14381a8412130)) = box12133_9_gram130_run0 := by decide +kernel

private theorem box12133_9_gram130_run : box12133_9_gram129_left.bind (run row12133Orientation.signs 19 0x312021b772b632b4b384b7a1b7314210b498b198ba85ba84b1849184b24342a14381a8412130) = box12133_9_gram130_run0 :=
  box12133_9_gram130_run0_eq

def box12133_9_gram130 : Tree 12 := .close 19 0x312021b772b632b4b384b7a1b7314210b498b198ba85ba84b1849184b24342a14381a8412130
private theorem box12133_9_gram130_checked : box12133_9_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram129_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram130_run (by decide +kernel)

private def box12133_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram129_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba71ba41b731b498b198ba849184))).map Grid.toRows)
private def box12133_9_gram131_run0 : Option (Grid 12) := box12133_9_gram131_run0Rows.map Grid.ofRows
private theorem box12133_9_gram131_run0_eq : (box12133_9_gram129_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba71ba41b731b498b198ba849184)) = box12133_9_gram131_run0 := by decide +kernel

private theorem box12133_9_gram131_run : box12133_9_gram129_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba71ba41b731b498b198ba849184) = box12133_9_gram131_run0 :=
  box12133_9_gram131_run0_eq

def box12133_9_gram131 : Tree 12 := .close 11 0xa072a2b172b1b2a1ba71ba41b731b498b198ba849184
private theorem box12133_9_gram131_checked : box12133_9_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram129_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram131_run (by decide +kernel)

def box12133_9_gram129 : Tree 12 := .split 14 0x3240421042a12130324042102130b58032404210b084438140818031 4 8 (80779089740227) box12133_9_gram130 box12133_9_gram131
private theorem box12133_9_gram129_checked : box12133_9_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram128_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram129_run box12133_9_gram129_left_eq box12133_9_gram129_right_eq box12133_9_gram130_checked box12133_9_gram131_checked

private def box12133_9_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram128_right.bind (run row12133Orientation.signs 7 0x9083b5809384b084438140818031))).map Grid.toRows)
private def box12133_9_gram132_run0 : Option (Grid 12) := box12133_9_gram132_run0Rows.map Grid.ofRows
private theorem box12133_9_gram132_run0_eq : (box12133_9_gram128_right.bind (run row12133Orientation.signs 7 0x9083b5809384b084438140818031)) = box12133_9_gram132_run0 := by decide +kernel

private theorem box12133_9_gram132_run : box12133_9_gram128_right.bind (run row12133Orientation.signs 7 0x9083b5809384b084438140818031) = box12133_9_gram132_run0 :=
  box12133_9_gram132_run0_eq

private def box12133_9_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram132_run0 0 0 4 8 (80779089740227) false).map Grid.toRows)
private def box12133_9_gram132_left : Option (Grid 12) := box12133_9_gram132_leftRows.map Grid.ofRows
private theorem box12133_9_gram132_left_eq : splitChild? row12133Orientation.signs box12133_9_gram132_run0 0 0 4 8 (80779089740227) false = box12133_9_gram132_left := by decide +kernel

private def box12133_9_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram132_run0 0 0 4 8 (80779089740227) true).map Grid.toRows)
private def box12133_9_gram132_right : Option (Grid 12) := box12133_9_gram132_rightRows.map Grid.ofRows
private theorem box12133_9_gram132_right_eq : splitChild? row12133Orientation.signs box12133_9_gram132_run0 0 0 4 8 (80779089740227) true = box12133_9_gram132_right := by decide +kernel

private def box12133_9_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram132_left.bind (run row12133Orientation.signs 28 0xb13232b1b2312130321021b772b6b7a6b7a1b2a1ba51a251a6b751a454b8b5a1ba41b384b1845183b4985398b198ba85ba8493844381a841))).map Grid.toRows)
private def box12133_9_gram133_run0 : Option (Grid 12) := box12133_9_gram133_run0Rows.map Grid.ofRows
private theorem box12133_9_gram133_run0_eq : (box12133_9_gram132_left.bind (run row12133Orientation.signs 28 0xb13232b1b2312130321021b772b6b7a6b7a1b2a1ba51a251a6b751a454b8b5a1ba41b384b1845183b4985398b198ba85ba8493844381a841)) = box12133_9_gram133_run0 := by decide +kernel

private theorem box12133_9_gram133_run : box12133_9_gram132_left.bind (run row12133Orientation.signs 28 0xb13232b1b2312130321021b772b6b7a6b7a1b2a1ba51a251a6b751a454b8b5a1ba41b384b1845183b4985398b198ba85ba8493844381a841) = box12133_9_gram133_run0 :=
  box12133_9_gram133_run0_eq

def box12133_9_gram133 : Tree 12 := .close 28 0xb13232b1b2312130321021b772b6b7a6b7a1b2a1ba51a251a6b751a454b8b5a1ba41b384b1845183b4985398b198ba85ba8493844381a841
private theorem box12133_9_gram133_checked : box12133_9_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram132_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram133_run (by decide +kernel)

private def box12133_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram132_right.bind (run row12133Orientation.signs 32 0x312021a551a4a2b1ba712130321054b8b598519821b772b6b243b7a1b7319580b5403240421054b8b498b1985098ba85ba84b38491849084b04343814081a841))).map Grid.toRows)
private def box12133_9_gram134_run0 : Option (Grid 12) := box12133_9_gram134_run0Rows.map Grid.ofRows
private theorem box12133_9_gram134_run0_eq : (box12133_9_gram132_right.bind (run row12133Orientation.signs 32 0x312021a551a4a2b1ba712130321054b8b598519821b772b6b243b7a1b7319580b5403240421054b8b498b1985098ba85ba84b38491849084b04343814081a841)) = box12133_9_gram134_run0 := by decide +kernel

private theorem box12133_9_gram134_run : box12133_9_gram132_right.bind (run row12133Orientation.signs 32 0x312021a551a4a2b1ba712130321054b8b598519821b772b6b243b7a1b7319580b5403240421054b8b498b1985098ba85ba84b38491849084b04343814081a841) = box12133_9_gram134_run0 :=
  box12133_9_gram134_run0_eq

def box12133_9_gram134 : Tree 12 := .close 32 0x312021a551a4a2b1ba712130321054b8b598519821b772b6b243b7a1b7319580b5403240421054b8b498b1985098ba85ba84b38491849084b04343814081a841
private theorem box12133_9_gram134_checked : box12133_9_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram132_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram134_run (by decide +kernel)

def box12133_9_gram132 : Tree 12 := .split 7 0x9083b5809384b084438140818031 4 8 (80779089740227) box12133_9_gram133 box12133_9_gram134
private theorem box12133_9_gram132_checked : box12133_9_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram128_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram132_run box12133_9_gram132_left_eq box12133_9_gram132_right_eq box12133_9_gram133_checked box12133_9_gram134_checked

def box12133_9_gram128 : Tree 12 := .split 1 0x42a1 1 8 (140016987361936) box12133_9_gram129 box12133_9_gram132
private theorem box12133_9_gram128_checked : box12133_9_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram122_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram128_run box12133_9_gram128_left_eq box12133_9_gram128_right_eq box12133_9_gram129_checked box12133_9_gram132_checked

def box12133_9_gram122 : Tree 12 := .split 2 0xba84b498 1 10 (46338011280154) box12133_9_gram123 box12133_9_gram128
theorem box12133_9_gram122_checked : box12133_9_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram82_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram122_run box12133_9_gram122_left_eq box12133_9_gram122_right_eq box12133_9_gram123_checked box12133_9_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
