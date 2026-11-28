module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.Bounds

/-! # Gram checks for row 30336 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30336_13_gram18_run : box30336_13_gram10_right.bind (run row30336Orientation.signs 0 0x0) = box30336_13_gram10_right :=
  run_from_zero row30336Orientation.signs 0 box30336_13_gram10_right

private def box30336_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram10_right 0 0 7 8 (93328210768593) false).map Grid.toRows)
private def box30336_13_gram18_left : Option (Grid 12) := box30336_13_gram18_leftRows.map Grid.ofRows
private theorem box30336_13_gram18_left_eq : splitChild? row30336Orientation.signs box30336_13_gram10_right 0 0 7 8 (93328210768593) false = box30336_13_gram18_left := by decide +kernel

private def box30336_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram10_right 0 0 7 8 (93328210768593) true).map Grid.toRows)
private def box30336_13_gram18_right : Option (Grid 12) := box30336_13_gram18_rightRows.map Grid.ofRows
private theorem box30336_13_gram18_right_eq : splitChild? row30336Orientation.signs box30336_13_gram10_right 0 0 7 8 (93328210768593) true = box30336_13_gram18_right := by decide +kernel

private def box30336_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram18_left.bind (run row30336Orientation.signs 1 0xa687))).map Grid.toRows)
private def box30336_13_gram19_run0 : Option (Grid 12) := box30336_13_gram19_run0Rows.map Grid.ofRows
private theorem box30336_13_gram19_run0_eq : (box30336_13_gram18_left.bind (run row30336Orientation.signs 1 0xa687)) = box30336_13_gram19_run0 := by decide +kernel

private theorem box30336_13_gram19_run : box30336_13_gram18_left.bind (run row30336Orientation.signs 1 0xa687) = box30336_13_gram19_run0 :=
  box30336_13_gram19_run0_eq

private def box30336_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram19_run0 0 0 4 7 (-82387224324217) false).map Grid.toRows)
private def box30336_13_gram19_left : Option (Grid 12) := box30336_13_gram19_leftRows.map Grid.ofRows
private theorem box30336_13_gram19_left_eq : splitChild? row30336Orientation.signs box30336_13_gram19_run0 0 0 4 7 (-82387224324217) false = box30336_13_gram19_left := by decide +kernel

private def box30336_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram19_run0 0 0 4 7 (-82387224324217) true).map Grid.toRows)
private def box30336_13_gram19_right : Option (Grid 12) := box30336_13_gram19_rightRows.map Grid.ofRows
private theorem box30336_13_gram19_right_eq : splitChild? row30336Orientation.signs box30336_13_gram19_run0 0 0 4 7 (-82387224324217) true = box30336_13_gram19_right := by decide +kernel

private def box30336_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram19_left.bind (run row30336Orientation.signs 22 0xb1a575b4547192a8ba8782a671b4a894a694ba749874a17498a7b487648775b471b491a471a4ba94a974a874))).map Grid.toRows)
private def box30336_13_gram20_run0 : Option (Grid 12) := box30336_13_gram20_run0Rows.map Grid.ofRows
private theorem box30336_13_gram20_run0_eq : (box30336_13_gram19_left.bind (run row30336Orientation.signs 22 0xb1a575b4547192a8ba8782a671b4a894a694ba749874a17498a7b487648775b471b491a471a4ba94a974a874)) = box30336_13_gram20_run0 := by decide +kernel

private theorem box30336_13_gram20_run : box30336_13_gram19_left.bind (run row30336Orientation.signs 22 0xb1a575b4547192a8ba8782a671b4a894a694ba749874a17498a7b487648775b471b491a471a4ba94a974a874) = box30336_13_gram20_run0 :=
  box30336_13_gram20_run0_eq

private def box30336_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram20_run0 0 0 7 8 (82387224324215) false).map Grid.toRows)
private def box30336_13_gram20_left : Option (Grid 12) := box30336_13_gram20_leftRows.map Grid.ofRows
private theorem box30336_13_gram20_left_eq : splitChild? row30336Orientation.signs box30336_13_gram20_run0 0 0 7 8 (82387224324215) false = box30336_13_gram20_left := by decide +kernel

private def box30336_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram20_run0 0 0 7 8 (82387224324215) true).map Grid.toRows)
private def box30336_13_gram20_right : Option (Grid 12) := box30336_13_gram20_rightRows.map Grid.ofRows
private theorem box30336_13_gram20_right_eq : splitChild? row30336Orientation.signs box30336_13_gram20_run0 0 0 7 8 (82387224324215) true = box30336_13_gram20_right := by decide +kernel

private def box30336_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram20_left.bind (run row30336Orientation.signs 32 0x21b9b28782969286928482a372834271b2512130321072a832a821a831b782964296b1a571b492a382a3321021a8a3b731b7b9a7ba87b487b38793878296a89498748174))).map Grid.toRows)
private def box30336_13_gram21_run0 : Option (Grid 12) := box30336_13_gram21_run0Rows.map Grid.ofRows
private theorem box30336_13_gram21_run0_eq : (box30336_13_gram20_left.bind (run row30336Orientation.signs 32 0x21b9b28782969286928482a372834271b2512130321072a832a821a831b782964296b1a571b492a382a3321021a8a3b731b7b9a7ba87b487b38793878296a89498748174)) = box30336_13_gram21_run0 := by decide +kernel

private def box30336_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram21_run0.bind (run row30336Orientation.signs 2 0x21b9b287))).map Grid.toRows)
private def box30336_13_gram21_run32 : Option (Grid 12) := box30336_13_gram21_run32Rows.map Grid.ofRows
private theorem box30336_13_gram21_run32_eq : (box30336_13_gram21_run0.bind (run row30336Orientation.signs 2 0x21b9b287)) = box30336_13_gram21_run32 := by decide +kernel

private theorem box30336_13_gram21_run : box30336_13_gram20_left.bind (run row30336Orientation.signs 34 0x21b9b28782969286928482a372834271b2512130321072a832a821a831b782964296b1a571b492a382a3321021a8a3b731b7b9a7ba87b487b38793878296a89498748174) = box30336_13_gram21_run32 :=
  run_from_eq row30336Orientation.signs 32 2 0x21b9b28782969286928482a372834271b2512130321072a832a821a831b782964296b1a571b492a382a3321021a8a3b731b7b9a7ba87b487b38793878296a89498748174 box30336_13_gram21_run0_eq (box30336_13_gram21_run32_eq)

def box30336_13_gram21 : Tree 12 := .close 34 0x21b9b28782969286928482a372834271b2512130321072a832a821a831b782964296b1a571b492a382a3321021a8a3b731b7b9a7ba87b487b38793878296a89498748174
private theorem box30336_13_gram21_checked : box30336_13_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box30336_13_gram21_run (by decide +kernel)

private def box30336_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram20_right.bind (run row30336Orientation.signs 15 0x42a392a872a882a6b1a571b4a694a3b7ba87a687b4876487b387a8749874))).map Grid.toRows)
private def box30336_13_gram22_run0 : Option (Grid 12) := box30336_13_gram22_run0Rows.map Grid.ofRows
private theorem box30336_13_gram22_run0_eq : (box30336_13_gram20_right.bind (run row30336Orientation.signs 15 0x42a392a872a882a6b1a571b4a694a3b7ba87a687b4876487b387a8749874)) = box30336_13_gram22_run0 := by decide +kernel

private theorem box30336_13_gram22_run : box30336_13_gram20_right.bind (run row30336Orientation.signs 15 0x42a392a872a882a6b1a571b4a694a3b7ba87a687b4876487b387a8749874) = box30336_13_gram22_run0 :=
  box30336_13_gram22_run0_eq

private def box30336_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram22_run0 0 0 4 7 (-87857717546406) false).map Grid.toRows)
private def box30336_13_gram22_left : Option (Grid 12) := box30336_13_gram22_leftRows.map Grid.ofRows
private theorem box30336_13_gram22_left_eq : splitChild? row30336Orientation.signs box30336_13_gram22_run0 0 0 4 7 (-87857717546406) false = box30336_13_gram22_left := by decide +kernel

private def box30336_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram22_run0 0 0 4 7 (-87857717546406) true).map Grid.toRows)
private def box30336_13_gram22_right : Option (Grid 12) := box30336_13_gram22_rightRows.map Grid.ofRows
private theorem box30336_13_gram22_right_eq : splitChild? row30336Orientation.signs box30336_13_gram22_run0 0 0 4 7 (-87857717546406) true = box30336_13_gram22_right := by decide +kernel

private def box30336_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram22_left.bind (run row30336Orientation.signs 32 0x7164647261727162764276324271726172512130321063b876a872a832a821a8b698a698649831b7b9a7b6a7618782a6427675b471b471a4a69476946184a974a8749874a17481745471))).map Grid.toRows)
private def box30336_13_gram23_run0 : Option (Grid 12) := box30336_13_gram23_run0Rows.map Grid.ofRows
private theorem box30336_13_gram23_run0_eq : (box30336_13_gram22_left.bind (run row30336Orientation.signs 32 0x7164647261727162764276324271726172512130321063b876a872a832a821a8b698a698649831b7b9a7b6a7618782a6427675b471b471a4a69476946184a974a8749874a17481745471)) = box30336_13_gram23_run0 := by decide +kernel

private def box30336_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram23_run0.bind (run row30336Orientation.signs 5 0x71646472617271627642))).map Grid.toRows)
private def box30336_13_gram23_run32 : Option (Grid 12) := box30336_13_gram23_run32Rows.map Grid.ofRows
private theorem box30336_13_gram23_run32_eq : (box30336_13_gram23_run0.bind (run row30336Orientation.signs 5 0x71646472617271627642)) = box30336_13_gram23_run32 := by decide +kernel

private theorem box30336_13_gram23_run : box30336_13_gram22_left.bind (run row30336Orientation.signs 37 0x7164647261727162764276324271726172512130321063b876a872a832a821a8b698a698649831b7b9a7b6a7618782a6427675b471b471a4a69476946184a974a8749874a17481745471) = box30336_13_gram23_run32 :=
  run_from_eq row30336Orientation.signs 32 5 0x7164647261727162764276324271726172512130321063b876a872a832a821a8b698a698649831b7b9a7b6a7618782a6427675b471b471a4a69476946184a974a8749874a17481745471 box30336_13_gram23_run0_eq (box30336_13_gram23_run32_eq)

def box30336_13_gram23 : Tree 12 := .close 37 0x7164647261727162764276324271726172512130321063b876a872a832a821a8b698a698649831b7b9a7b6a7618782a6427675b471b471a4a69476946184a974a8749874a17481745471
private theorem box30336_13_gram23_checked : box30336_13_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box30336_13_gram23_run (by decide +kernel)

private def box30336_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram22_right.bind (run row30336Orientation.signs 27 0x21a521747283a2637263426342712130321076a863a872a832a821a8a698649831b743878296427671a47694a974a8749874a1748174))).map Grid.toRows)
private def box30336_13_gram24_run0 : Option (Grid 12) := box30336_13_gram24_run0Rows.map Grid.ofRows
private theorem box30336_13_gram24_run0_eq : (box30336_13_gram22_right.bind (run row30336Orientation.signs 27 0x21a521747283a2637263426342712130321076a863a872a832a821a8a698649831b743878296427671a47694a974a8749874a1748174)) = box30336_13_gram24_run0 := by decide +kernel

private theorem box30336_13_gram24_run : box30336_13_gram22_right.bind (run row30336Orientation.signs 27 0x21a521747283a2637263426342712130321076a863a872a832a821a8a698649831b743878296427671a47694a974a8749874a1748174) = box30336_13_gram24_run0 :=
  box30336_13_gram24_run0_eq

def box30336_13_gram24 : Tree 12 := .close 27 0x21a521747283a2637263426342712130321076a863a872a832a821a8a698649831b743878296427671a47694a974a8749874a1748174
private theorem box30336_13_gram24_checked : box30336_13_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box30336_13_gram24_run (by decide +kernel)

def box30336_13_gram22 : Tree 12 := .split 15 0x42a392a872a882a6b1a571b4a694a3b7ba87a687b4876487b387a8749874 4 7 (-87857717546406) box30336_13_gram23 box30336_13_gram24
private theorem box30336_13_gram22_checked : box30336_13_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box30336_13_gram22_run box30336_13_gram22_left_eq box30336_13_gram22_right_eq box30336_13_gram23_checked box30336_13_gram24_checked

def box30336_13_gram20 : Tree 12 := .split 22 0xb1a575b4547192a8ba8782a671b4a894a694ba749874a17498a7b487648775b471b491a471a4ba94a974a874 7 8 (82387224324215) box30336_13_gram21 box30336_13_gram22
private theorem box30336_13_gram20_checked : box30336_13_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box30336_13_gram20_run box30336_13_gram20_left_eq box30336_13_gram20_right_eq box30336_13_gram21_checked box30336_13_gram22_checked

private def box30336_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram19_right.bind (run row30336Orientation.signs 17 0xb1a5a17492a882a671b4a894ba74987482a398a7ba87b487a38771a4ba94a974a874))).map Grid.toRows)
private def box30336_13_gram25_run0 : Option (Grid 12) := box30336_13_gram25_run0Rows.map Grid.ofRows
private theorem box30336_13_gram25_run0_eq : (box30336_13_gram19_right.bind (run row30336Orientation.signs 17 0xb1a5a17492a882a671b4a894ba74987482a398a7ba87b487a38771a4ba94a974a874)) = box30336_13_gram25_run0 := by decide +kernel

private theorem box30336_13_gram25_run : box30336_13_gram19_right.bind (run row30336Orientation.signs 17 0xb1a5a17492a882a671b4a894ba74987482a398a7ba87b487a38771a4ba94a974a874) = box30336_13_gram25_run0 :=
  box30336_13_gram25_run0_eq

private def box30336_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram25_run0 0 0 7 8 (82387224324215) false).map Grid.toRows)
private def box30336_13_gram25_left : Option (Grid 12) := box30336_13_gram25_leftRows.map Grid.ofRows
private theorem box30336_13_gram25_left_eq : splitChild? row30336Orientation.signs box30336_13_gram25_run0 0 0 7 8 (82387224324215) false = box30336_13_gram25_left := by decide +kernel

private def box30336_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram25_run0 0 0 7 8 (82387224324215) true).map Grid.toRows)
private def box30336_13_gram25_right : Option (Grid 12) := box30336_13_gram25_rightRows.map Grid.ofRows
private theorem box30336_13_gram25_right_eq : splitChild? row30336Orientation.signs box30336_13_gram25_run0 0 0 7 8 (82387224324215) true = box30336_13_gram25_right := by decide +kernel

private def box30336_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram25_left.bind (run row30336Orientation.signs 32 0x432121303120321032a8219882964296928692a382a32130321032a821a831b78296b1a571b492a3321021a86498a3b731b7ba87b487b387938743878296a89498748174))).map Grid.toRows)
private def box30336_13_gram26_run0 : Option (Grid 12) := box30336_13_gram26_run0Rows.map Grid.ofRows
private theorem box30336_13_gram26_run0_eq : (box30336_13_gram25_left.bind (run row30336Orientation.signs 32 0x432121303120321032a8219882964296928692a382a32130321032a821a831b78296b1a571b492a3321021a86498a3b731b7ba87b487b387938743878296a89498748174)) = box30336_13_gram26_run0 := by decide +kernel

private def box30336_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram26_run0.bind (run row30336Orientation.signs 2 0x43212130))).map Grid.toRows)
private def box30336_13_gram26_run32 : Option (Grid 12) := box30336_13_gram26_run32Rows.map Grid.ofRows
private theorem box30336_13_gram26_run32_eq : (box30336_13_gram26_run0.bind (run row30336Orientation.signs 2 0x43212130)) = box30336_13_gram26_run32 := by decide +kernel

private theorem box30336_13_gram26_run : box30336_13_gram25_left.bind (run row30336Orientation.signs 34 0x432121303120321032a8219882964296928692a382a32130321032a821a831b78296b1a571b492a3321021a86498a3b731b7ba87b487b387938743878296a89498748174) = box30336_13_gram26_run32 :=
  run_from_eq row30336Orientation.signs 32 2 0x432121303120321032a8219882964296928692a382a32130321032a821a831b78296b1a571b492a3321021a86498a3b731b7ba87b487b387938743878296a89498748174 box30336_13_gram26_run0_eq (box30336_13_gram26_run32_eq)

def box30336_13_gram26 : Tree 12 := .close 34 0x432121303120321032a8219882964296928692a382a32130321032a821a831b78296b1a571b492a3321021a86498a3b731b7ba87b487b387938743878296a89498748174
private theorem box30336_13_gram26_checked : box30336_13_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box30336_13_gram26_run (by decide +kernel)

private def box30336_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram25_right.bind (run row30336Orientation.signs 32 0x32a821a8829692a382a3321032a821a8829692a382a3321021a8829692a382a3321021a8829692a3321021a84287829692a382a3321072a821a88296a174817492a3321021a831b782a6b1a591b471b4a698a3b7ba87a687b487b3879387a87498748174))).map Grid.toRows)
private def box30336_13_gram27_run0 : Option (Grid 12) := box30336_13_gram27_run0Rows.map Grid.ofRows
private theorem box30336_13_gram27_run0_eq : (box30336_13_gram25_right.bind (run row30336Orientation.signs 32 0x32a821a8829692a382a3321032a821a8829692a382a3321021a8829692a382a3321021a8829692a3321021a84287829692a382a3321072a821a88296a174817492a3321021a831b782a6b1a591b471b4a698a3b7ba87a687b487b3879387a87498748174)) = box30336_13_gram27_run0 := by decide +kernel

private def box30336_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram27_run0.bind (run row30336Orientation.signs 18 0x32a821a8829692a382a3321032a821a8829692a382a3321021a8829692a382a3321021a8))).map Grid.toRows)
private def box30336_13_gram27_run32 : Option (Grid 12) := box30336_13_gram27_run32Rows.map Grid.ofRows
private theorem box30336_13_gram27_run32_eq : (box30336_13_gram27_run0.bind (run row30336Orientation.signs 18 0x32a821a8829692a382a3321032a821a8829692a382a3321021a8829692a382a3321021a8)) = box30336_13_gram27_run32 := by decide +kernel

private theorem box30336_13_gram27_run : box30336_13_gram25_right.bind (run row30336Orientation.signs 50 0x32a821a8829692a382a3321032a821a8829692a382a3321021a8829692a382a3321021a8829692a3321021a84287829692a382a3321072a821a88296a174817492a3321021a831b782a6b1a591b471b4a698a3b7ba87a687b487b3879387a87498748174) = box30336_13_gram27_run32 :=
  run_from_eq row30336Orientation.signs 32 18 0x32a821a8829692a382a3321032a821a8829692a382a3321021a8829692a382a3321021a8829692a3321021a84287829692a382a3321072a821a88296a174817492a3321021a831b782a6b1a591b471b4a698a3b7ba87a687b487b3879387a87498748174 box30336_13_gram27_run0_eq (box30336_13_gram27_run32_eq)

private def box30336_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram27_run32 0 0 4 7 (-76916731102028) false).map Grid.toRows)
private def box30336_13_gram27_left : Option (Grid 12) := box30336_13_gram27_leftRows.map Grid.ofRows
private theorem box30336_13_gram27_left_eq : splitChild? row30336Orientation.signs box30336_13_gram27_run32 0 0 4 7 (-76916731102028) false = box30336_13_gram27_left := by decide +kernel

private def box30336_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram27_run32 0 0 4 7 (-76916731102028) true).map Grid.toRows)
private def box30336_13_gram27_right : Option (Grid 12) := box30336_13_gram27_rightRows.map Grid.ofRows
private theorem box30336_13_gram27_right_eq : splitChild? row30336Orientation.signs box30336_13_gram27_run32 0 0 4 7 (-76916731102028) true = box30336_13_gram27_right := by decide +kernel

private def box30336_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram27_left.bind (run row30336Orientation.signs 32 0x42a992a8a298829642969286a2b5928482a3b273b29142712130321072a832a82198a3b731b7b9a7ba87829642969286b1a571b471a4ba74a974a8749874817492a382a33210))).map Grid.toRows)
private def box30336_13_gram28_run0 : Option (Grid 12) := box30336_13_gram28_run0Rows.map Grid.ofRows
private theorem box30336_13_gram28_run0_eq : (box30336_13_gram27_left.bind (run row30336Orientation.signs 32 0x42a992a8a298829642969286a2b5928482a3b273b29142712130321072a832a82198a3b731b7b9a7ba87829642969286b1a571b471a4ba74a974a8749874817492a382a33210)) = box30336_13_gram28_run0 := by decide +kernel

private def box30336_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram28_run0.bind (run row30336Orientation.signs 3 0x42a992a8a298))).map Grid.toRows)
private def box30336_13_gram28_run32 : Option (Grid 12) := box30336_13_gram28_run32Rows.map Grid.ofRows
private theorem box30336_13_gram28_run32_eq : (box30336_13_gram28_run0.bind (run row30336Orientation.signs 3 0x42a992a8a298)) = box30336_13_gram28_run32 := by decide +kernel

private theorem box30336_13_gram28_run : box30336_13_gram27_left.bind (run row30336Orientation.signs 35 0x42a992a8a298829642969286a2b5928482a3b273b29142712130321072a832a82198a3b731b7b9a7ba87829642969286b1a571b471a4ba74a974a8749874817492a382a33210) = box30336_13_gram28_run32 :=
  run_from_eq row30336Orientation.signs 32 3 0x42a992a8a298829642969286a2b5928482a3b273b29142712130321072a832a82198a3b731b7b9a7ba87829642969286b1a571b471a4ba74a974a8749874817492a382a33210 box30336_13_gram28_run0_eq (box30336_13_gram28_run32_eq)

def box30336_13_gram28 : Tree 12 := .close 35 0x42a992a8a298829642969286a2b5928482a3b273b29142712130321072a832a82198a3b731b7b9a7ba87829642969286b1a571b471a4ba74a974a8749874817492a382a33210
private theorem box30336_13_gram28_checked : box30336_13_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box30336_13_gram28_run (by decide +kernel)

private def box30336_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram27_right.bind (run row30336Orientation.signs 18 0x21a5a2632130321063a832a821a8a698a3b731b7829671a4ba74a974a8749874a1748174))).map Grid.toRows)
private def box30336_13_gram29_run0 : Option (Grid 12) := box30336_13_gram29_run0Rows.map Grid.ofRows
private theorem box30336_13_gram29_run0_eq : (box30336_13_gram27_right.bind (run row30336Orientation.signs 18 0x21a5a2632130321063a832a821a8a698a3b731b7829671a4ba74a974a8749874a1748174)) = box30336_13_gram29_run0 := by decide +kernel

private theorem box30336_13_gram29_run : box30336_13_gram27_right.bind (run row30336Orientation.signs 18 0x21a5a2632130321063a832a821a8a698a3b731b7829671a4ba74a974a8749874a1748174) = box30336_13_gram29_run0 :=
  box30336_13_gram29_run0_eq

def box30336_13_gram29 : Tree 12 := .close 18 0x21a5a2632130321063a832a821a8a698a3b731b7829671a4ba74a974a8749874a1748174
private theorem box30336_13_gram29_checked : box30336_13_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box30336_13_gram29_run (by decide +kernel)

def box30336_13_gram27 : Tree 12 := .split 50 0x32a821a8829692a382a3321032a821a8829692a382a3321021a8829692a382a3321021a8829692a3321021a84287829692a382a3321072a821a88296a174817492a3321021a831b782a6b1a591b471b4a698a3b7ba87a687b487b3879387a87498748174 4 7 (-76916731102028) box30336_13_gram28 box30336_13_gram29
private theorem box30336_13_gram27_checked : box30336_13_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box30336_13_gram27_run box30336_13_gram27_left_eq box30336_13_gram27_right_eq box30336_13_gram28_checked box30336_13_gram29_checked

def box30336_13_gram25 : Tree 12 := .split 17 0xb1a5a17492a882a671b4a894ba74987482a398a7ba87b487a38771a4ba94a974a874 7 8 (82387224324215) box30336_13_gram26 box30336_13_gram27
private theorem box30336_13_gram25_checked : box30336_13_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box30336_13_gram25_run box30336_13_gram25_left_eq box30336_13_gram25_right_eq box30336_13_gram26_checked box30336_13_gram27_checked

def box30336_13_gram19 : Tree 12 := .split 1 0xa687 4 7 (-82387224324217) box30336_13_gram20 box30336_13_gram25
private theorem box30336_13_gram19_checked : box30336_13_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box30336_13_gram19_run box30336_13_gram19_left_eq box30336_13_gram19_right_eq box30336_13_gram20_checked box30336_13_gram25_checked

private def box30336_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram18_right.bind (run row30336Orientation.signs 4 0xa69472a8a6876487))).map Grid.toRows)
private def box30336_13_gram30_run0 : Option (Grid 12) := box30336_13_gram30_run0Rows.map Grid.ofRows
private theorem box30336_13_gram30_run0_eq : (box30336_13_gram18_right.bind (run row30336Orientation.signs 4 0xa69472a8a6876487)) = box30336_13_gram30_run0 := by decide +kernel

private theorem box30336_13_gram30_run : box30336_13_gram18_right.bind (run row30336Orientation.signs 4 0xa69472a8a6876487) = box30336_13_gram30_run0 :=
  box30336_13_gram30_run0_eq

private def box30336_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram30_run0 0 0 4 7 (-82387224324217) false).map Grid.toRows)
private def box30336_13_gram30_left : Option (Grid 12) := box30336_13_gram30_leftRows.map Grid.ofRows
private theorem box30336_13_gram30_left_eq : splitChild? row30336Orientation.signs box30336_13_gram30_run0 0 0 4 7 (-82387224324217) false = box30336_13_gram30_left := by decide +kernel

private def box30336_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram30_run0 0 0 4 7 (-82387224324217) true).map Grid.toRows)
private def box30336_13_gram30_right : Option (Grid 12) := box30336_13_gram30_rightRows.map Grid.ofRows
private theorem box30336_13_gram30_right_eq : splitChild? row30336Orientation.signs box30336_13_gram30_run0 0 0 4 7 (-82387224324217) true = box30336_13_gram30_right := by decide +kernel

private def box30336_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram30_left.bind (run row30336Orientation.signs 15 0xba74a1746174b47182a6b1a571b4a6947694ba74b471648771a4ba94a974))).map Grid.toRows)
private def box30336_13_gram31_run0 : Option (Grid 12) := box30336_13_gram31_run0Rows.map Grid.ofRows
private theorem box30336_13_gram31_run0_eq : (box30336_13_gram30_left.bind (run row30336Orientation.signs 15 0xba74a1746174b47182a6b1a571b4a6947694ba74b471648771a4ba94a974)) = box30336_13_gram31_run0 := by decide +kernel

private theorem box30336_13_gram31_run : box30336_13_gram30_left.bind (run row30336Orientation.signs 15 0xba74a1746174b47182a6b1a571b4a6947694ba74b471648771a4ba94a974) = box30336_13_gram31_run0 :=
  box30336_13_gram31_run0_eq

private def box30336_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram31_run0 0 0 7 8 (104269197212971) false).map Grid.toRows)
private def box30336_13_gram31_left : Option (Grid 12) := box30336_13_gram31_leftRows.map Grid.ofRows
private theorem box30336_13_gram31_left_eq : splitChild? row30336Orientation.signs box30336_13_gram31_run0 0 0 7 8 (104269197212971) false = box30336_13_gram31_left := by decide +kernel

private def box30336_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram31_run0 0 0 7 8 (104269197212971) true).map Grid.toRows)
private def box30336_13_gram31_right : Option (Grid 12) := box30336_13_gram31_rightRows.map Grid.ofRows
private theorem box30336_13_gram31_right_eq : splitChild? row30336Orientation.signs box30336_13_gram31_run0 0 0 7 8 (104269197212971) true = box30336_13_gram31_right := by decide +kernel

private def box30336_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram31_left.bind (run row30336Orientation.signs 8 0x63b8b69172a8a3b7b9a7ba87b487b387))).map Grid.toRows)
private def box30336_13_gram32_run0 : Option (Grid 12) := box30336_13_gram32_run0Rows.map Grid.ofRows
private theorem box30336_13_gram32_run0_eq : (box30336_13_gram31_left.bind (run row30336Orientation.signs 8 0x63b8b69172a8a3b7b9a7ba87b487b387)) = box30336_13_gram32_run0 := by decide +kernel

private theorem box30336_13_gram32_run : box30336_13_gram31_left.bind (run row30336Orientation.signs 8 0x63b8b69172a8a3b7b9a7ba87b487b387) = box30336_13_gram32_run0 :=
  box30336_13_gram32_run0_eq

private def box30336_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram32_run0 0 0 4 7 (-87857717546406) false).map Grid.toRows)
private def box30336_13_gram32_left : Option (Grid 12) := box30336_13_gram32_leftRows.map Grid.ofRows
private theorem box30336_13_gram32_left_eq : splitChild? row30336Orientation.signs box30336_13_gram32_run0 0 0 4 7 (-87857717546406) false = box30336_13_gram32_left := by decide +kernel

private def box30336_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram32_run0 0 0 4 7 (-87857717546406) true).map Grid.toRows)
private def box30336_13_gram32_right : Option (Grid 12) := box30336_13_gram32_rightRows.map Grid.ofRows
private theorem box30336_13_gram32_right_eq : splitChild? row30336Orientation.signs box30336_13_gram32_run0 0 0 4 7 (-87857717546406) true = box30336_13_gram32_right := by decide +kernel

private def box30336_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram32_left.bind (run row30336Orientation.signs 24 0x21a5a174a263216361322130321063b8a3b731b7b6a732a62176b1a571b471a4a69476946184ba74a97481746174b471))).map Grid.toRows)
private def box30336_13_gram33_run0 : Option (Grid 12) := box30336_13_gram33_run0Rows.map Grid.ofRows
private theorem box30336_13_gram33_run0_eq : (box30336_13_gram32_left.bind (run row30336Orientation.signs 24 0x21a5a174a263216361322130321063b8a3b731b7b6a732a62176b1a571b471a4a69476946184ba74a97481746174b471)) = box30336_13_gram33_run0 := by decide +kernel

private theorem box30336_13_gram33_run : box30336_13_gram32_left.bind (run row30336Orientation.signs 24 0x21a5a174a263216361322130321063b8a3b731b7b6a732a62176b1a571b471a4a69476946184ba74a97481746174b471) = box30336_13_gram33_run0 :=
  box30336_13_gram33_run0_eq

def box30336_13_gram33 : Tree 12 := .close 24 0x21a5a174a263216361322130321063b8a3b731b7b6a732a62176b1a571b471a4a69476946184ba74a97481746174b471
private theorem box30336_13_gram33_checked : box30336_13_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box30336_13_gram33_run (by decide +kernel)

private def box30336_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram32_right.bind (run row30336Orientation.signs 21 0xb271b2617261b2512130312072a832a8a3b731b7b6a7ba8782a62176b1a571a4a694ba74a974a8746174))).map Grid.toRows)
private def box30336_13_gram34_run0 : Option (Grid 12) := box30336_13_gram34_run0Rows.map Grid.ofRows
private theorem box30336_13_gram34_run0_eq : (box30336_13_gram32_right.bind (run row30336Orientation.signs 21 0xb271b2617261b2512130312072a832a8a3b731b7b6a7ba8782a62176b1a571a4a694ba74a974a8746174)) = box30336_13_gram34_run0 := by decide +kernel

private theorem box30336_13_gram34_run : box30336_13_gram32_right.bind (run row30336Orientation.signs 21 0xb271b2617261b2512130312072a832a8a3b731b7b6a7ba8782a62176b1a571a4a694ba74a974a8746174) = box30336_13_gram34_run0 :=
  box30336_13_gram34_run0_eq

def box30336_13_gram34 : Tree 12 := .close 21 0xb271b2617261b2512130312072a832a8a3b731b7b6a7ba8782a62176b1a571a4a694ba74a974a8746174
private theorem box30336_13_gram34_checked : box30336_13_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box30336_13_gram34_run (by decide +kernel)

def box30336_13_gram32 : Tree 12 := .split 8 0x63b8b69172a8a3b7b9a7ba87b487b387 4 7 (-87857717546406) box30336_13_gram33 box30336_13_gram34
private theorem box30336_13_gram32_checked : box30336_13_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box30336_13_gram32_run box30336_13_gram32_left_eq box30336_13_gram32_right_eq box30336_13_gram33_checked box30336_13_gram34_checked

private def box30336_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram31_right.bind (run row30336Orientation.signs 32 0x432121303120321031b732a6437642762176b1a5a694769461847263a63242712130321063b8a3b743b731b7b6a7ba87b687a6876487b38772862176768461848174))).map Grid.toRows)
private def box30336_13_gram35_run0 : Option (Grid 12) := box30336_13_gram35_run0Rows.map Grid.ofRows
private theorem box30336_13_gram35_run0_eq : (box30336_13_gram31_right.bind (run row30336Orientation.signs 32 0x432121303120321031b732a6437642762176b1a5a694769461847263a63242712130321063b8a3b743b731b7b6a7ba87b687a6876487b38772862176768461848174)) = box30336_13_gram35_run0 := by decide +kernel

private def box30336_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram35_run0.bind (run row30336Orientation.signs 1 0x4321))).map Grid.toRows)
private def box30336_13_gram35_run32 : Option (Grid 12) := box30336_13_gram35_run32Rows.map Grid.ofRows
private theorem box30336_13_gram35_run32_eq : (box30336_13_gram35_run0.bind (run row30336Orientation.signs 1 0x4321)) = box30336_13_gram35_run32 := by decide +kernel

private theorem box30336_13_gram35_run : box30336_13_gram31_right.bind (run row30336Orientation.signs 33 0x432121303120321031b732a6437642762176b1a5a694769461847263a63242712130321063b8a3b743b731b7b6a7ba87b687a6876487b38772862176768461848174) = box30336_13_gram35_run32 :=
  run_from_eq row30336Orientation.signs 32 1 0x432121303120321031b732a6437642762176b1a5a694769461847263a63242712130321063b8a3b743b731b7b6a7ba87b687a6876487b38772862176768461848174 box30336_13_gram35_run0_eq (box30336_13_gram35_run32_eq)

def box30336_13_gram35 : Tree 12 := .close 33 0x432121303120321031b732a6437642762176b1a5a694769461847263a63242712130321063b8a3b743b731b7b6a7ba87b687a6876487b38772862176768461848174
private theorem box30336_13_gram35_checked : box30336_13_gram35.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box30336_13_gram35_run (by decide +kernel)

def box30336_13_gram31 : Tree 12 := .split 15 0xba74a1746174b47182a6b1a571b4a6947694ba74b471648771a4ba94a974 7 8 (104269197212971) box30336_13_gram32 box30336_13_gram35
private theorem box30336_13_gram31_checked : box30336_13_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box30336_13_gram31_run box30336_13_gram31_left_eq box30336_13_gram31_right_eq box30336_13_gram32_checked box30336_13_gram35_checked

private def box30336_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram30_right.bind (run row30336Orientation.signs 4 0x618471a4ba94a974))).map Grid.toRows)
private def box30336_13_gram36_run0 : Option (Grid 12) := box30336_13_gram36_run0Rows.map Grid.ofRows
private theorem box30336_13_gram36_run0_eq : (box30336_13_gram30_right.bind (run row30336Orientation.signs 4 0x618471a4ba94a974)) = box30336_13_gram36_run0 := by decide +kernel

private theorem box30336_13_gram36_run : box30336_13_gram30_right.bind (run row30336Orientation.signs 4 0x618471a4ba94a974) = box30336_13_gram36_run0 :=
  box30336_13_gram36_run0_eq

private def box30336_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram36_run0 0 0 7 8 (104269197212971) false).map Grid.toRows)
private def box30336_13_gram36_left : Option (Grid 12) := box30336_13_gram36_leftRows.map Grid.ofRows
private theorem box30336_13_gram36_left_eq : splitChild? row30336Orientation.signs box30336_13_gram36_run0 0 0 7 8 (104269197212971) false = box30336_13_gram36_left := by decide +kernel

private def box30336_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram36_run0 0 0 7 8 (104269197212971) true).map Grid.toRows)
private def box30336_13_gram36_right : Option (Grid 12) := box30336_13_gram36_rightRows.map Grid.ofRows
private theorem box30336_13_gram36_right_eq : splitChild? row30336Orientation.signs box30336_13_gram36_run0 0 0 7 8 (104269197212971) true = box30336_13_gram36_right := by decide +kernel

private def box30336_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram36_left.bind (run row30336Orientation.signs 32 0x21a52174a2637291427121303120321063a872a832a882a64286a2b52174b2a382a372a342a3a263a6322130321063a84286217482a342a3a632321063a872a882a642969286217482a342a3a632321063a892a872a882a642969286217482a342a3a632321092a872a842969286217482a342a3321092a872a842969286217482a342a3321092a872a842969286217682a3321092a872a8217682a3321072a82176a174617482a3321031b743872176b1a571b49874617476a863a872a8a3b798a7ba87b487b38782a6a874))).map Grid.toRows)
private def box30336_13_gram37_run0 : Option (Grid 12) := box30336_13_gram37_run0Rows.map Grid.ofRows
private theorem box30336_13_gram37_run0_eq : (box30336_13_gram36_left.bind (run row30336Orientation.signs 32 0x21a52174a2637291427121303120321063a872a832a882a64286a2b52174b2a382a372a342a3a263a6322130321063a84286217482a342a3a632321063a872a882a642969286217482a342a3a632321063a892a872a882a642969286217482a342a3a632321092a872a842969286217482a342a3321092a872a842969286217482a342a3321092a872a842969286217682a3321092a872a8217682a3321072a82176a174617482a3321031b743872176b1a571b49874617476a863a872a8a3b798a7ba87b487b38782a6a874)) = box30336_13_gram37_run0 := by decide +kernel

private def box30336_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram37_run0.bind (run row30336Orientation.signs 32 0x21a52174a2637291427121303120321063a872a832a882a64286a2b52174b2a382a372a342a3a263a6322130321063a84286217482a342a3a632321063a872a882a642969286217482a342a3a632321063a892a872a882a642969286217482a342a3a632321092a872a842969286217482a342a3321092a872a842969286217482a342a3321092a872a84296))).map Grid.toRows)
private def box30336_13_gram37_run32 : Option (Grid 12) := box30336_13_gram37_run32Rows.map Grid.ofRows
private theorem box30336_13_gram37_run32_eq : (box30336_13_gram37_run0.bind (run row30336Orientation.signs 32 0x21a52174a2637291427121303120321063a872a832a882a64286a2b52174b2a382a372a342a3a263a6322130321063a84286217482a342a3a632321063a872a882a642969286217482a342a3a632321063a892a872a882a642969286217482a342a3a632321092a872a842969286217482a342a3321092a872a842969286217482a342a3321092a872a84296)) = box30336_13_gram37_run32 := by decide +kernel

private def box30336_13_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram37_run32.bind (run row30336Orientation.signs 32 0x21a52174a2637291427121303120321063a872a832a882a64286a2b52174b2a382a372a342a3a263a6322130321063a84286217482a342a3a632321063a872a882a642969286217482a342a3))).map Grid.toRows)
private def box30336_13_gram37_run64 : Option (Grid 12) := box30336_13_gram37_run64Rows.map Grid.ofRows
private theorem box30336_13_gram37_run64_eq : (box30336_13_gram37_run32.bind (run row30336Orientation.signs 32 0x21a52174a2637291427121303120321063a872a832a882a64286a2b52174b2a382a372a342a3a263a6322130321063a84286217482a342a3a632321063a872a882a642969286217482a342a3)) = box30336_13_gram37_run64 := by decide +kernel

private def box30336_13_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram37_run64.bind (run row30336Orientation.signs 6 0x21a52174a263729142712130))).map Grid.toRows)
private def box30336_13_gram37_run96 : Option (Grid 12) := box30336_13_gram37_run96Rows.map Grid.ofRows
private theorem box30336_13_gram37_run96_eq : (box30336_13_gram37_run64.bind (run row30336Orientation.signs 6 0x21a52174a263729142712130)) = box30336_13_gram37_run96 := by decide +kernel

private theorem box30336_13_gram37_run : box30336_13_gram36_left.bind (run row30336Orientation.signs 102 0x21a52174a2637291427121303120321063a872a832a882a64286a2b52174b2a382a372a342a3a263a6322130321063a84286217482a342a3a632321063a872a882a642969286217482a342a3a632321063a892a872a882a642969286217482a342a3a632321092a872a842969286217482a342a3321092a872a842969286217482a342a3321092a872a842969286217682a3321092a872a8217682a3321072a82176a174617482a3321031b743872176b1a571b49874617476a863a872a8a3b798a7ba87b487b38782a6a874) = box30336_13_gram37_run96 :=
  run_from_eq row30336Orientation.signs 32 70 0x21a52174a2637291427121303120321063a872a832a882a64286a2b52174b2a382a372a342a3a263a6322130321063a84286217482a342a3a632321063a872a882a642969286217482a342a3a632321063a892a872a882a642969286217482a342a3a632321092a872a842969286217482a342a3321092a872a842969286217482a342a3321092a872a842969286217682a3321092a872a8217682a3321072a82176a174617482a3321031b743872176b1a571b49874617476a863a872a8a3b798a7ba87b487b38782a6a874 box30336_13_gram37_run0_eq (run_from_eq row30336Orientation.signs 32 38 0x21a52174a2637291427121303120321063a872a832a882a64286a2b52174b2a382a372a342a3a263a6322130321063a84286217482a342a3a632321063a872a882a642969286217482a342a3a632321063a892a872a882a642969286217482a342a3a632321092a872a842969286217482a342a3321092a872a842969286217482a342a3321092a872a84296 box30336_13_gram37_run32_eq (run_from_eq row30336Orientation.signs 32 6 0x21a52174a2637291427121303120321063a872a832a882a64286a2b52174b2a382a372a342a3a263a6322130321063a84286217482a342a3a632321063a872a882a642969286217482a342a3 box30336_13_gram37_run64_eq (box30336_13_gram37_run96_eq)))

def box30336_13_gram37 : Tree 12 := .close 102 0x21a52174a2637291427121303120321063a872a832a882a64286a2b52174b2a382a372a342a3a263a6322130321063a84286217482a342a3a632321063a872a882a642969286217482a342a3a632321063a892a872a882a642969286217482a342a3a632321092a872a842969286217482a342a3321092a872a842969286217482a342a3321092a872a842969286217682a3321092a872a8217682a3321072a82176a174617482a3321031b743872176b1a571b49874617476a863a872a8a3b798a7ba87b487b38782a6a874
private theorem box30336_13_gram37_checked : box30336_13_gram37.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box30336_13_gram37_run (by decide +kernel)

private def box30336_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram36_right.bind (run row30336Orientation.signs 19 0x32a642a363b8b6a363b8a3b731b7b6a771b4a6947694ba7472a843b7ba87a687b4876487b387))).map Grid.toRows)
private def box30336_13_gram38_run0 : Option (Grid 12) := box30336_13_gram38_run0Rows.map Grid.ofRows
private theorem box30336_13_gram38_run0_eq : (box30336_13_gram36_right.bind (run row30336Orientation.signs 19 0x32a642a363b8b6a363b8a3b731b7b6a771b4a6947694ba7472a843b7ba87a687b4876487b387)) = box30336_13_gram38_run0 := by decide +kernel

private theorem box30336_13_gram38_run : box30336_13_gram36_right.bind (run row30336Orientation.signs 19 0x32a642a363b8b6a363b8a3b731b7b6a771b4a6947694ba7472a843b7ba87a687b4876487b387) = box30336_13_gram38_run0 :=
  box30336_13_gram38_run0_eq

private def box30336_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram38_run0 0 0 4 7 (-76916731102028) false).map Grid.toRows)
private def box30336_13_gram38_left : Option (Grid 12) := box30336_13_gram38_leftRows.map Grid.ofRows
private theorem box30336_13_gram38_left_eq : splitChild? row30336Orientation.signs box30336_13_gram38_run0 0 0 4 7 (-76916731102028) false = box30336_13_gram38_left := by decide +kernel

private def box30336_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram38_run0 0 0 4 7 (-76916731102028) true).map Grid.toRows)
private def box30336_13_gram38_right : Option (Grid 12) := box30336_13_gram38_rightRows.map Grid.ofRows
private theorem box30336_13_gram38_right_eq : splitChild? row30336Orientation.signs box30336_13_gram38_run0 0 0 4 7 (-76916731102028) true = box30336_13_gram38_right := by decide +kernel

private def box30336_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram38_left.bind (run row30336Orientation.signs 32 0x312032a62176a2b5a6947694ba746174b2a3a2637263a632321063b8a3b731b7b6a7b487648732a62176b1a571b471a4a69476946184ba74a974a1748174617472632130))).map Grid.toRows)
private def box30336_13_gram39_run0 : Option (Grid 12) := box30336_13_gram39_run0Rows.map Grid.ofRows
private theorem box30336_13_gram39_run0_eq : (box30336_13_gram38_left.bind (run row30336Orientation.signs 32 0x312032a62176a2b5a6947694ba746174b2a3a2637263a632321063b8a3b731b7b6a7b487648732a62176b1a571b471a4a69476946184ba74a974a1748174617472632130)) = box30336_13_gram39_run0 := by decide +kernel

private def box30336_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram39_run0.bind (run row30336Orientation.signs 2 0x312032a6))).map Grid.toRows)
private def box30336_13_gram39_run32 : Option (Grid 12) := box30336_13_gram39_run32Rows.map Grid.ofRows
private theorem box30336_13_gram39_run32_eq : (box30336_13_gram39_run0.bind (run row30336Orientation.signs 2 0x312032a6)) = box30336_13_gram39_run32 := by decide +kernel

private theorem box30336_13_gram39_run : box30336_13_gram38_left.bind (run row30336Orientation.signs 34 0x312032a62176a2b5a6947694ba746174b2a3a2637263a632321063b8a3b731b7b6a7b487648732a62176b1a571b471a4a69476946184ba74a974a1748174617472632130) = box30336_13_gram39_run32 :=
  run_from_eq row30336Orientation.signs 32 2 0x312032a62176a2b5a6947694ba746174b2a3a2637263a632321063b8a3b731b7b6a7b487648732a62176b1a571b471a4a69476946184ba74a974a1748174617472632130 box30336_13_gram39_run0_eq (box30336_13_gram39_run32_eq)

def box30336_13_gram39 : Tree 12 := .close 34 0x312032a62176a2b5a6947694ba746174b2a3a2637263a632321063b8a3b731b7b6a7b487648732a62176b1a571b471a4a69476946184ba74a974a1748174617472632130
private theorem box30336_13_gram39_checked : box30336_13_gram39.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box30336_13_gram39_run (by decide +kernel)

private def box30336_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram38_right.bind (run row30336Orientation.signs 32 0x432121303120321031b732a62176a2b5b1a571b4ba746174b2a3a26372634263a632321063b8a3b743b731b7b6a7b487438742762176b1a571a47694ba74a174617472632130))).map Grid.toRows)
private def box30336_13_gram40_run0 : Option (Grid 12) := box30336_13_gram40_run0Rows.map Grid.ofRows
private theorem box30336_13_gram40_run0_eq : (box30336_13_gram38_right.bind (run row30336Orientation.signs 32 0x432121303120321031b732a62176a2b5b1a571b4ba746174b2a3a26372634263a632321063b8a3b743b731b7b6a7b487438742762176b1a571a47694ba74a174617472632130)) = box30336_13_gram40_run0 := by decide +kernel

private def box30336_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram40_run0.bind (run row30336Orientation.signs 3 0x432121303120))).map Grid.toRows)
private def box30336_13_gram40_run32 : Option (Grid 12) := box30336_13_gram40_run32Rows.map Grid.ofRows
private theorem box30336_13_gram40_run32_eq : (box30336_13_gram40_run0.bind (run row30336Orientation.signs 3 0x432121303120)) = box30336_13_gram40_run32 := by decide +kernel

private theorem box30336_13_gram40_run : box30336_13_gram38_right.bind (run row30336Orientation.signs 35 0x432121303120321031b732a62176a2b5b1a571b4ba746174b2a3a26372634263a632321063b8a3b743b731b7b6a7b487438742762176b1a571a47694ba74a174617472632130) = box30336_13_gram40_run32 :=
  run_from_eq row30336Orientation.signs 32 3 0x432121303120321031b732a62176a2b5b1a571b4ba746174b2a3a26372634263a632321063b8a3b743b731b7b6a7b487438742762176b1a571a47694ba74a174617472632130 box30336_13_gram40_run0_eq (box30336_13_gram40_run32_eq)

def box30336_13_gram40 : Tree 12 := .close 35 0x432121303120321031b732a62176a2b5b1a571b4ba746174b2a3a26372634263a632321063b8a3b743b731b7b6a7b487438742762176b1a571a47694ba74a174617472632130
private theorem box30336_13_gram40_checked : box30336_13_gram40.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box30336_13_gram40_run (by decide +kernel)

def box30336_13_gram38 : Tree 12 := .split 19 0x32a642a363b8b6a363b8a3b731b7b6a771b4a6947694ba7472a843b7ba87a687b4876487b387 4 7 (-76916731102028) box30336_13_gram39 box30336_13_gram40
private theorem box30336_13_gram38_checked : box30336_13_gram38.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box30336_13_gram38_run box30336_13_gram38_left_eq box30336_13_gram38_right_eq box30336_13_gram39_checked box30336_13_gram40_checked

def box30336_13_gram36 : Tree 12 := .split 4 0x618471a4ba94a974 7 8 (104269197212971) box30336_13_gram37 box30336_13_gram38
private theorem box30336_13_gram36_checked : box30336_13_gram36.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box30336_13_gram36_run box30336_13_gram36_left_eq box30336_13_gram36_right_eq box30336_13_gram37_checked box30336_13_gram38_checked

def box30336_13_gram30 : Tree 12 := .split 4 0xa69472a8a6876487 4 7 (-82387224324217) box30336_13_gram31 box30336_13_gram36
private theorem box30336_13_gram30_checked : box30336_13_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box30336_13_gram30_run box30336_13_gram30_left_eq box30336_13_gram30_right_eq box30336_13_gram31_checked box30336_13_gram36_checked

def box30336_13_gram18 : Tree 12 := .split 0 0x0 7 8 (93328210768593) box30336_13_gram19 box30336_13_gram30
theorem box30336_13_gram18_checked : box30336_13_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_13_gram18_run box30336_13_gram18_left_eq box30336_13_gram18_right_eq box30336_13_gram19_checked box30336_13_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
