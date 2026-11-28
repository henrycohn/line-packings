module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27662_7_start : Option (Grid 12) := box27662_7_startRows.map Grid.ofRows
private theorem box27662_7_start_eq : (some (angleStart row27662Pattern row27662Cuts (206373934487043, 206743370393976))) = box27662_7_start := by decide +kernel

private def box27662_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_start.bind (run row27662Orientation.signs 8 0x92b7b576b27697b476b2a152a0524390))).map Grid.toRows)
private def box27662_7_gram0_run0 : Option (Grid 12) := box27662_7_gram0_run0Rows.map Grid.ofRows
private theorem box27662_7_gram0_run0_eq : (box27662_7_start.bind (run row27662Orientation.signs 8 0x92b7b576b27697b476b2a152a0524390)) = box27662_7_gram0_run0 := by decide +kernel

private theorem box27662_7_gram0_run : box27662_7_start.bind (run row27662Orientation.signs 8 0x92b7b576b27697b476b2a152a0524390) = box27662_7_gram0_run0 :=
  box27662_7_gram0_run0_eq

private def box27662_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram0_run0 0 0 1 7 (-113944985933378) false).map Grid.toRows)
private def box27662_7_gram0_left : Option (Grid 12) := box27662_7_gram0_leftRows.map Grid.ofRows
private theorem box27662_7_gram0_left_eq : splitChild? row27662Orientation.signs box27662_7_gram0_run0 0 0 1 7 (-113944985933378) false = box27662_7_gram0_left := by decide +kernel

private def box27662_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram0_run0 0 0 1 7 (-113944985933378) true).map Grid.toRows)
private def box27662_7_gram0_right : Option (Grid 12) := box27662_7_gram0_rightRows.map Grid.ofRows
private theorem box27662_7_gram0_right_eq : splitChild? row27662Orientation.signs box27662_7_gram0_run0 0 0 1 7 (-113944985933378) true = box27662_7_gram0_right := by decide +kernel

private def box27662_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram0_left.bind (run row27662Orientation.signs 32 0xb19391b2b3a2b1a2b281a281a2319231ba2121303210a17521a3b193a283917332a1b38173212130321032a8b1a821b7a287b18771a5a1759174ba82b172a7818271))).map Grid.toRows)
private def box27662_7_gram1_run0 : Option (Grid 12) := box27662_7_gram1_run0Rows.map Grid.ofRows
private theorem box27662_7_gram1_run0_eq : (box27662_7_gram0_left.bind (run row27662Orientation.signs 32 0xb19391b2b3a2b1a2b281a281a2319231ba2121303210a17521a3b193a283917332a1b38173212130321032a8b1a821b7a287b18771a5a1759174ba82b172a7818271)) = box27662_7_gram1_run0 := by decide +kernel

private def box27662_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram1_run0.bind (run row27662Orientation.signs 1 0xb193))).map Grid.toRows)
private def box27662_7_gram1_run32 : Option (Grid 12) := box27662_7_gram1_run32Rows.map Grid.ofRows
private theorem box27662_7_gram1_run32_eq : (box27662_7_gram1_run0.bind (run row27662Orientation.signs 1 0xb193)) = box27662_7_gram1_run32 := by decide +kernel

private theorem box27662_7_gram1_run : box27662_7_gram0_left.bind (run row27662Orientation.signs 33 0xb19391b2b3a2b1a2b281a281a2319231ba2121303210a17521a3b193a283917332a1b38173212130321032a8b1a821b7a287b18771a5a1759174ba82b172a7818271) = box27662_7_gram1_run32 :=
  run_from_eq row27662Orientation.signs 32 1 0xb19391b2b3a2b1a2b281a281a2319231ba2121303210a17521a3b193a283917332a1b38173212130321032a8b1a821b7a287b18771a5a1759174ba82b172a7818271 box27662_7_gram1_run0_eq (box27662_7_gram1_run32_eq)

def box27662_7_gram1 : Tree 12 := .close 33 0xb19391b2b3a2b1a2b281a281a2319231ba2121303210a17521a3b193a283917332a1b38173212130321032a8b1a821b7a287b18771a5a1759174ba82b172a7818271
private theorem box27662_7_gram1_checked : box27662_7_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box27662_7_gram1_run (by decide +kernel)

private def box27662_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram0_right.bind (run row27662Orientation.signs 1 0x9574))).map Grid.toRows)
private def box27662_7_gram2_run0 : Option (Grid 12) := box27662_7_gram2_run0Rows.map Grid.ofRows
private theorem box27662_7_gram2_run0_eq : (box27662_7_gram0_right.bind (run row27662Orientation.signs 1 0x9574)) = box27662_7_gram2_run0 := by decide +kernel

private theorem box27662_7_gram2_run : box27662_7_gram0_right.bind (run row27662Orientation.signs 1 0x9574) = box27662_7_gram2_run0 :=
  box27662_7_gram2_run0_eq

private def box27662_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram2_run0 0 0 3 7 (116139792878994) false).map Grid.toRows)
private def box27662_7_gram2_left : Option (Grid 12) := box27662_7_gram2_leftRows.map Grid.ofRows
private theorem box27662_7_gram2_left_eq : splitChild? row27662Orientation.signs box27662_7_gram2_run0 0 0 3 7 (116139792878994) false = box27662_7_gram2_left := by decide +kernel

private def box27662_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram2_run0 0 0 3 7 (116139792878994) true).map Grid.toRows)
private def box27662_7_gram2_right : Option (Grid 12) := box27662_7_gram2_rightRows.map Grid.ofRows
private theorem box27662_7_gram2_right_eq : splitChild? row27662Orientation.signs box27662_7_gram2_run0 0 0 3 7 (116139792878994) true = box27662_7_gram2_right := by decide +kernel

private def box27662_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram2_left.bind (run row27662Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27662_7_gram3_run0 : Option (Grid 12) := box27662_7_gram3_run0Rows.map Grid.ofRows
private theorem box27662_7_gram3_run0_eq : (box27662_7_gram2_left.bind (run row27662Orientation.signs 1 0xb387)) = box27662_7_gram3_run0 := by decide +kernel

private theorem box27662_7_gram3_run : box27662_7_gram2_left.bind (run row27662Orientation.signs 1 0xb387) = box27662_7_gram3_run0 :=
  box27662_7_gram3_run0_eq

private def box27662_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram3_run0 0 0 1 7 (-67545793703079) false).map Grid.toRows)
private def box27662_7_gram3_left : Option (Grid 12) := box27662_7_gram3_leftRows.map Grid.ofRows
private theorem box27662_7_gram3_left_eq : splitChild? row27662Orientation.signs box27662_7_gram3_run0 0 0 1 7 (-67545793703079) false = box27662_7_gram3_left := by decide +kernel

private def box27662_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram3_run0 0 0 1 7 (-67545793703079) true).map Grid.toRows)
private def box27662_7_gram3_right : Option (Grid 12) := box27662_7_gram3_rightRows.map Grid.ofRows
private theorem box27662_7_gram3_right_eq : splitChild? row27662Orientation.signs box27662_7_gram3_run0 0 0 1 7 (-67545793703079) true = box27662_7_gram3_right := by decide +kernel

private def box27662_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram3_left.bind (run row27662Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27662_7_gram4_run0 : Option (Grid 12) := box27662_7_gram4_run0Rows.map Grid.ofRows
private theorem box27662_7_gram4_run0_eq : (box27662_7_gram3_left.bind (run row27662Orientation.signs 1 0x5471)) = box27662_7_gram4_run0 := by decide +kernel

private theorem box27662_7_gram4_run : box27662_7_gram3_left.bind (run row27662Orientation.signs 1 0x5471) = box27662_7_gram4_run0 :=
  box27662_7_gram4_run0_eq

private def box27662_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram4_run0 0 0 3 7 (70838004121503) false).map Grid.toRows)
private def box27662_7_gram4_left : Option (Grid 12) := box27662_7_gram4_leftRows.map Grid.ofRows
private theorem box27662_7_gram4_left_eq : splitChild? row27662Orientation.signs box27662_7_gram4_run0 0 0 3 7 (70838004121503) false = box27662_7_gram4_left := by decide +kernel

private def box27662_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram4_run0 0 0 3 7 (70838004121503) true).map Grid.toRows)
private def box27662_7_gram4_right : Option (Grid 12) := box27662_7_gram4_rightRows.map Grid.ofRows
private theorem box27662_7_gram4_right_eq : splitChild? row27662Orientation.signs box27662_7_gram4_run0 0 0 3 7 (70838004121503) true = box27662_7_gram4_right := by decide +kernel

private def box27662_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram4_left.bind (run row27662Orientation.signs 12 0x807380437043403143b9b4a873a8b3a7a475a783ba73a753))).map Grid.toRows)
private def box27662_7_gram5_run0 : Option (Grid 12) := box27662_7_gram5_run0Rows.map Grid.ofRows
private theorem box27662_7_gram5_run0_eq : (box27662_7_gram4_left.bind (run row27662Orientation.signs 12 0x807380437043403143b9b4a873a8b3a7a475a783ba73a753)) = box27662_7_gram5_run0 := by decide +kernel

private theorem box27662_7_gram5_run : box27662_7_gram4_left.bind (run row27662Orientation.signs 12 0x807380437043403143b9b4a873a8b3a7a475a783ba73a753) = box27662_7_gram5_run0 :=
  box27662_7_gram5_run0_eq

def box27662_7_gram5 : Tree 12 := .close 12 0x807380437043403143b9b4a873a8b3a7a475a783ba73a753
private theorem box27662_7_gram5_checked : box27662_7_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27662_7_gram5_run (by decide +kernel)

private theorem box27662_7_gram6_run : box27662_7_gram4_right.bind (run row27662Orientation.signs 0 0x0) = box27662_7_gram4_right :=
  run_from_zero row27662Orientation.signs 0 box27662_7_gram4_right

private def box27662_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram4_right 0 0 1 7 (-90745389818229) false).map Grid.toRows)
private def box27662_7_gram6_left : Option (Grid 12) := box27662_7_gram6_leftRows.map Grid.ofRows
private theorem box27662_7_gram6_left_eq : splitChild? row27662Orientation.signs box27662_7_gram4_right 0 0 1 7 (-90745389818229) false = box27662_7_gram6_left := by decide +kernel

private def box27662_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram4_right 0 0 1 7 (-90745389818229) true).map Grid.toRows)
private def box27662_7_gram6_right : Option (Grid 12) := box27662_7_gram6_rightRows.map Grid.ofRows
private theorem box27662_7_gram6_right_eq : splitChild? row27662Orientation.signs box27662_7_gram4_right 0 0 1 7 (-90745389818229) true = box27662_7_gram6_right := by decide +kernel

private def box27662_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram6_left.bind (run row27662Orientation.signs 19 0x32108273a753532195402130321021303210502121303210b187b19391732173547182713271))).map Grid.toRows)
private def box27662_7_gram7_run0 : Option (Grid 12) := box27662_7_gram7_run0Rows.map Grid.ofRows
private theorem box27662_7_gram7_run0_eq : (box27662_7_gram6_left.bind (run row27662Orientation.signs 19 0x32108273a753532195402130321021303210502121303210b187b19391732173547182713271)) = box27662_7_gram7_run0 := by decide +kernel

private theorem box27662_7_gram7_run : box27662_7_gram6_left.bind (run row27662Orientation.signs 19 0x32108273a753532195402130321021303210502121303210b187b19391732173547182713271) = box27662_7_gram7_run0 :=
  box27662_7_gram7_run0_eq

private def box27662_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram7_run0 0 0 3 7 (93488898500248) false).map Grid.toRows)
private def box27662_7_gram7_left : Option (Grid 12) := box27662_7_gram7_leftRows.map Grid.ofRows
private theorem box27662_7_gram7_left_eq : splitChild? row27662Orientation.signs box27662_7_gram7_run0 0 0 3 7 (93488898500248) false = box27662_7_gram7_left := by decide +kernel

private def box27662_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram7_run0 0 0 3 7 (93488898500248) true).map Grid.toRows)
private def box27662_7_gram7_right : Option (Grid 12) := box27662_7_gram7_rightRows.map Grid.ofRows
private theorem box27662_7_gram7_right_eq : splitChild? row27662Orientation.signs box27662_7_gram7_run0 0 0 3 7 (93488898500248) true = box27662_7_gram7_right := by decide +kernel

private def box27662_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram7_left.bind (run row27662Orientation.signs 23 0xa7b1b7a1ba81a781a751a1b8b7a8ba75b593b193b541b5a8b1a885a7b3a7b1a7b497a175a783ba739573a7539753))).map Grid.toRows)
private def box27662_7_gram8_run0 : Option (Grid 12) := box27662_7_gram8_run0Rows.map Grid.ofRows
private theorem box27662_7_gram8_run0_eq : (box27662_7_gram7_left.bind (run row27662Orientation.signs 23 0xa7b1b7a1ba81a781a751a1b8b7a8ba75b593b193b541b5a8b1a885a7b3a7b1a7b497a175a783ba739573a7539753)) = box27662_7_gram8_run0 := by decide +kernel

private theorem box27662_7_gram8_run : box27662_7_gram7_left.bind (run row27662Orientation.signs 23 0xa7b1b7a1ba81a781a751a1b8b7a8ba75b593b193b541b5a8b1a885a7b3a7b1a7b497a175a783ba739573a7539753) = box27662_7_gram8_run0 :=
  box27662_7_gram8_run0_eq

def box27662_7_gram8 : Tree 12 := .close 23 0xa7b1b7a1ba81a781a751a1b8b7a8ba75b593b193b541b5a8b1a885a7b3a7b1a7b497a175a783ba739573a7539753
private theorem box27662_7_gram8_checked : box27662_7_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box27662_7_gram8_run (by decide +kernel)

private def box27662_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram7_right.bind (run row27662Orientation.signs 32 0xb295b26565a3b593928398738273b35263526532527197417321532195409830213063203210b5a8ba7395738573917321738073504360528532713270325032a78143713271))).map Grid.toRows)
private def box27662_7_gram9_run0 : Option (Grid 12) := box27662_7_gram9_run0Rows.map Grid.ofRows
private theorem box27662_7_gram9_run0_eq : (box27662_7_gram7_right.bind (run row27662Orientation.signs 32 0xb295b26565a3b593928398738273b35263526532527197417321532195409830213063203210b5a8ba7395738573917321738073504360528532713270325032a78143713271)) = box27662_7_gram9_run0 := by decide +kernel

private def box27662_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram9_run0.bind (run row27662Orientation.signs 3 0xb295b26565a3))).map Grid.toRows)
private def box27662_7_gram9_run32 : Option (Grid 12) := box27662_7_gram9_run32Rows.map Grid.ofRows
private theorem box27662_7_gram9_run32_eq : (box27662_7_gram9_run0.bind (run row27662Orientation.signs 3 0xb295b26565a3)) = box27662_7_gram9_run32 := by decide +kernel

private theorem box27662_7_gram9_run : box27662_7_gram7_right.bind (run row27662Orientation.signs 35 0xb295b26565a3b593928398738273b35263526532527197417321532195409830213063203210b5a8ba7395738573917321738073504360528532713270325032a78143713271) = box27662_7_gram9_run32 :=
  run_from_eq row27662Orientation.signs 32 3 0xb295b26565a3b593928398738273b35263526532527197417321532195409830213063203210b5a8ba7395738573917321738073504360528532713270325032a78143713271 box27662_7_gram9_run0_eq (box27662_7_gram9_run32_eq)

def box27662_7_gram9 : Tree 12 := .close 35 0xb295b26565a3b593928398738273b35263526532527197417321532195409830213063203210b5a8ba7395738573917321738073504360528532713270325032a78143713271
private theorem box27662_7_gram9_checked : box27662_7_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box27662_7_gram9_run (by decide +kernel)

def box27662_7_gram7 : Tree 12 := .split 19 0x32108273a753532195402130321021303210502121303210b187b19391732173547182713271 3 7 (93488898500248) box27662_7_gram8 box27662_7_gram9
private theorem box27662_7_gram7_checked : box27662_7_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27662_7_gram7_run box27662_7_gram7_left_eq box27662_7_gram7_right_eq box27662_7_gram8_checked box27662_7_gram9_checked

private def box27662_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram6_right.bind (run row27662Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27662_7_gram10_run0 : Option (Grid 12) := box27662_7_gram10_run0Rows.map Grid.ofRows
private theorem box27662_7_gram10_run0_eq : (box27662_7_gram6_right.bind (run row27662Orientation.signs 2 0x85415471)) = box27662_7_gram10_run0 := by decide +kernel

private theorem box27662_7_gram10_run : box27662_7_gram6_right.bind (run row27662Orientation.signs 2 0x85415471) = box27662_7_gram10_run0 :=
  box27662_7_gram10_run0_eq

private def box27662_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram10_run0 0 0 3 7 (93488898500248) false).map Grid.toRows)
private def box27662_7_gram10_left : Option (Grid 12) := box27662_7_gram10_leftRows.map Grid.ofRows
private theorem box27662_7_gram10_left_eq : splitChild? row27662Orientation.signs box27662_7_gram10_run0 0 0 3 7 (93488898500248) false = box27662_7_gram10_left := by decide +kernel

private def box27662_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram10_run0 0 0 3 7 (93488898500248) true).map Grid.toRows)
private def box27662_7_gram10_right : Option (Grid 12) := box27662_7_gram10_rightRows.map Grid.ofRows
private theorem box27662_7_gram10_right_eq : splitChild? row27662Orientation.signs box27662_7_gram10_run0 0 0 3 7 (93488898500248) true = box27662_7_gram10_right := by decide +kernel

private def box27662_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram10_left.bind (run row27662Orientation.signs 22 0x70434371405143505087708354738073804370435043403143b9b4a8b3a7a475a783ba738573a75353717031))).map Grid.toRows)
private def box27662_7_gram11_run0 : Option (Grid 12) := box27662_7_gram11_run0Rows.map Grid.ofRows
private theorem box27662_7_gram11_run0_eq : (box27662_7_gram10_left.bind (run row27662Orientation.signs 22 0x70434371405143505087708354738073804370435043403143b9b4a8b3a7a475a783ba738573a75353717031)) = box27662_7_gram11_run0 := by decide +kernel

private theorem box27662_7_gram11_run : box27662_7_gram10_left.bind (run row27662Orientation.signs 22 0x70434371405143505087708354738073804370435043403143b9b4a8b3a7a475a783ba738573a75353717031) = box27662_7_gram11_run0 :=
  box27662_7_gram11_run0_eq

def box27662_7_gram11 : Tree 12 := .close 22 0x70434371405143505087708354738073804370435043403143b9b4a8b3a7a475a783ba738573a75353717031
private theorem box27662_7_gram11_checked : box27662_7_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27662_7_gram11_run (by decide +kernel)

private def box27662_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram10_right.bind (run row27662Orientation.signs 20 0x3210b497ba73a75397535321954021303210502121303210213032102130b3979573504343713271))).map Grid.toRows)
private def box27662_7_gram12_run0 : Option (Grid 12) := box27662_7_gram12_run0Rows.map Grid.ofRows
private theorem box27662_7_gram12_run0_eq : (box27662_7_gram10_right.bind (run row27662Orientation.signs 20 0x3210b497ba73a75397535321954021303210502121303210213032102130b3979573504343713271)) = box27662_7_gram12_run0 := by decide +kernel

private theorem box27662_7_gram12_run : box27662_7_gram10_right.bind (run row27662Orientation.signs 20 0x3210b497ba73a75397535321954021303210502121303210213032102130b3979573504343713271) = box27662_7_gram12_run0 :=
  box27662_7_gram12_run0_eq

private def box27662_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram12_run0 0 0 1 7 (-79145591760654) false).map Grid.toRows)
private def box27662_7_gram12_left : Option (Grid 12) := box27662_7_gram12_leftRows.map Grid.ofRows
private theorem box27662_7_gram12_left_eq : splitChild? row27662Orientation.signs box27662_7_gram12_run0 0 0 1 7 (-79145591760654) false = box27662_7_gram12_left := by decide +kernel

private def box27662_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram12_run0 0 0 1 7 (-79145591760654) true).map Grid.toRows)
private def box27662_7_gram12_right : Option (Grid 12) := box27662_7_gram12_rightRows.map Grid.ofRows
private theorem box27662_7_gram12_right_eq : splitChild? row27662Orientation.signs box27662_7_gram12_run0 0 0 1 7 (-79145591760654) true = box27662_7_gram12_right := by decide +kernel

private def box27662_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram12_left.bind (run row27662Orientation.signs 29 0xb295b294925395b295403210b5a8b2a6ba75b475b593a2539253b3525271427142515321502195402130b5a8b574504385715471437152713271))).map Grid.toRows)
private def box27662_7_gram13_run0 : Option (Grid 12) := box27662_7_gram13_run0Rows.map Grid.ofRows
private theorem box27662_7_gram13_run0_eq : (box27662_7_gram12_left.bind (run row27662Orientation.signs 29 0xb295b294925395b295403210b5a8b2a6ba75b475b593a2539253b3525271427142515321502195402130b5a8b574504385715471437152713271)) = box27662_7_gram13_run0 := by decide +kernel

private theorem box27662_7_gram13_run : box27662_7_gram12_left.bind (run row27662Orientation.signs 29 0xb295b294925395b295403210b5a8b2a6ba75b475b593a2539253b3525271427142515321502195402130b5a8b574504385715471437152713271) = box27662_7_gram13_run0 :=
  box27662_7_gram13_run0_eq

def box27662_7_gram13 : Tree 12 := .close 29 0xb295b294925395b295403210b5a8b2a6ba75b475b593a2539253b3525271427142515321502195402130b5a8b574504385715471437152713271
private theorem box27662_7_gram13_checked : box27662_7_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27662_7_gram13_run (by decide +kernel)

private def box27662_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram12_right.bind (run row27662Orientation.signs 5 0x85719840a47580737031))).map Grid.toRows)
private def box27662_7_gram14_run0 : Option (Grid 12) := box27662_7_gram14_run0Rows.map Grid.ofRows
private theorem box27662_7_gram14_run0_eq : (box27662_7_gram12_right.bind (run row27662Orientation.signs 5 0x85719840a47580737031)) = box27662_7_gram14_run0 := by decide +kernel

private theorem box27662_7_gram14_run : box27662_7_gram12_right.bind (run row27662Orientation.signs 5 0x85719840a47580737031) = box27662_7_gram14_run0 :=
  box27662_7_gram14_run0_eq

private def box27662_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram14_run0 0 0 3 7 (104814345689621) false).map Grid.toRows)
private def box27662_7_gram14_left : Option (Grid 12) := box27662_7_gram14_leftRows.map Grid.ofRows
private theorem box27662_7_gram14_left_eq : splitChild? row27662Orientation.signs box27662_7_gram14_run0 0 0 3 7 (104814345689621) false = box27662_7_gram14_left := by decide +kernel

private def box27662_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram14_run0 0 0 3 7 (104814345689621) true).map Grid.toRows)
private def box27662_7_gram14_right : Option (Grid 12) := box27662_7_gram14_rightRows.map Grid.ofRows
private theorem box27662_7_gram14_right_eq : splitChild? row27662Orientation.signs box27662_7_gram14_run0 0 0 3 7 (104814345689621) true = box27662_7_gram14_right := by decide +kernel

private def box27662_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram14_left.bind (run row27662Orientation.signs 9 0x43b9b4a8b3a7a475a783ba73a75353714371))).map Grid.toRows)
private def box27662_7_gram15_run0 : Option (Grid 12) := box27662_7_gram15_run0Rows.map Grid.ofRows
private theorem box27662_7_gram15_run0_eq : (box27662_7_gram14_left.bind (run row27662Orientation.signs 9 0x43b9b4a8b3a7a475a783ba73a75353714371)) = box27662_7_gram15_run0 := by decide +kernel

private theorem box27662_7_gram15_run : box27662_7_gram14_left.bind (run row27662Orientation.signs 9 0x43b9b4a8b3a7a475a783ba73a75353714371) = box27662_7_gram15_run0 :=
  box27662_7_gram15_run0_eq

def box27662_7_gram15 : Tree 12 := .close 9 0x43b9b4a8b3a7a475a783ba73a75353714371
private theorem box27662_7_gram15_checked : box27662_7_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box27662_7_gram15_run (by decide +kernel)

private def box27662_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram14_right.bind (run row27662Orientation.signs 30 0x52b9b5a892b7b2a695a3ba93a9539753a2539253b352a97153715271974195415341a9302130a9b8b5a8a175a08498739573a7539143a04343713271))).map Grid.toRows)
private def box27662_7_gram16_run0 : Option (Grid 12) := box27662_7_gram16_run0Rows.map Grid.ofRows
private theorem box27662_7_gram16_run0_eq : (box27662_7_gram14_right.bind (run row27662Orientation.signs 30 0x52b9b5a892b7b2a695a3ba93a9539753a2539253b352a97153715271974195415341a9302130a9b8b5a8a175a08498739573a7539143a04343713271)) = box27662_7_gram16_run0 := by decide +kernel

private theorem box27662_7_gram16_run : box27662_7_gram14_right.bind (run row27662Orientation.signs 30 0x52b9b5a892b7b2a695a3ba93a9539753a2539253b352a97153715271974195415341a9302130a9b8b5a8a175a08498739573a7539143a04343713271) = box27662_7_gram16_run0 :=
  box27662_7_gram16_run0_eq

def box27662_7_gram16 : Tree 12 := .close 30 0x52b9b5a892b7b2a695a3ba93a9539753a2539253b352a97153715271974195415341a9302130a9b8b5a8a175a08498739573a7539143a04343713271
private theorem box27662_7_gram16_checked : box27662_7_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27662_7_gram16_run (by decide +kernel)

def box27662_7_gram14 : Tree 12 := .split 5 0x85719840a47580737031 3 7 (104814345689621) box27662_7_gram15 box27662_7_gram16
private theorem box27662_7_gram14_checked : box27662_7_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27662_7_gram14_run box27662_7_gram14_left_eq box27662_7_gram14_right_eq box27662_7_gram15_checked box27662_7_gram16_checked

def box27662_7_gram12 : Tree 12 := .split 20 0x3210b497ba73a75397535321954021303210502121303210213032102130b3979573504343713271 1 7 (-79145591760654) box27662_7_gram13 box27662_7_gram14
private theorem box27662_7_gram12_checked : box27662_7_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box27662_7_gram12_run box27662_7_gram12_left_eq box27662_7_gram12_right_eq box27662_7_gram13_checked box27662_7_gram14_checked

def box27662_7_gram10 : Tree 12 := .split 2 0x85415471 3 7 (93488898500248) box27662_7_gram11 box27662_7_gram12
private theorem box27662_7_gram10_checked : box27662_7_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_7_gram10_run box27662_7_gram10_left_eq box27662_7_gram10_right_eq box27662_7_gram11_checked box27662_7_gram12_checked

def box27662_7_gram6 : Tree 12 := .split 0 0x0 1 7 (-90745389818229) box27662_7_gram7 box27662_7_gram10
private theorem box27662_7_gram6_checked : box27662_7_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27662_7_gram6_run box27662_7_gram6_left_eq box27662_7_gram6_right_eq box27662_7_gram7_checked box27662_7_gram10_checked

def box27662_7_gram4 : Tree 12 := .split 1 0x5471 3 7 (70838004121503) box27662_7_gram5 box27662_7_gram6
private theorem box27662_7_gram4_checked : box27662_7_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27662_7_gram4_run box27662_7_gram4_left_eq box27662_7_gram4_right_eq box27662_7_gram5_checked box27662_7_gram6_checked

private def box27662_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram3_right.bind (run row27662Orientation.signs 15 0x715454717154547171545471715454717154547171545471854171545471))).map Grid.toRows)
private def box27662_7_gram17_run0 : Option (Grid 12) := box27662_7_gram17_run0Rows.map Grid.ofRows
private theorem box27662_7_gram17_run0_eq : (box27662_7_gram3_right.bind (run row27662Orientation.signs 15 0x715454717154547171545471715454717154547171545471854171545471)) = box27662_7_gram17_run0 := by decide +kernel

private theorem box27662_7_gram17_run : box27662_7_gram3_right.bind (run row27662Orientation.signs 15 0x715454717154547171545471715454717154547171545471854171545471) = box27662_7_gram17_run0 :=
  box27662_7_gram17_run0_eq

private def box27662_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram17_run0 0 0 3 7 (70838004121503) false).map Grid.toRows)
private def box27662_7_gram17_left : Option (Grid 12) := box27662_7_gram17_leftRows.map Grid.ofRows
private theorem box27662_7_gram17_left_eq : splitChild? row27662Orientation.signs box27662_7_gram17_run0 0 0 3 7 (70838004121503) false = box27662_7_gram17_left := by decide +kernel

private def box27662_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram17_run0 0 0 3 7 (70838004121503) true).map Grid.toRows)
private def box27662_7_gram17_right : Option (Grid 12) := box27662_7_gram17_rightRows.map Grid.ofRows
private theorem box27662_7_gram17_right_eq : splitChild? row27662Orientation.signs box27662_7_gram17_run0 0 0 3 7 (70838004121503) true = box27662_7_gram17_right := by decide +kernel

private def box27662_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram17_left.bind (run row27662Orientation.signs 5 0xa38773a5a783a7535371))).map Grid.toRows)
private def box27662_7_gram18_run0 : Option (Grid 12) := box27662_7_gram18_run0Rows.map Grid.ofRows
private theorem box27662_7_gram18_run0_eq : (box27662_7_gram17_left.bind (run row27662Orientation.signs 5 0xa38773a5a783a7535371)) = box27662_7_gram18_run0 := by decide +kernel

private theorem box27662_7_gram18_run : box27662_7_gram17_left.bind (run row27662Orientation.signs 5 0xa38773a5a783a7535371) = box27662_7_gram18_run0 :=
  box27662_7_gram18_run0_eq

def box27662_7_gram18 : Tree 12 := .close 5 0xa38773a5a783a7535371
private theorem box27662_7_gram18_checked : box27662_7_gram18.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box27662_7_gram18_run (by decide +kernel)

private def box27662_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram17_right.bind (run row27662Orientation.signs 25 0x4371734143b9b4a8b3757154b593ba73a4539543954043b9b5a8b4a8b3a7a475ba73a753a781857184715471537150717031))).map Grid.toRows)
private def box27662_7_gram19_run0 : Option (Grid 12) := box27662_7_gram19_run0Rows.map Grid.ofRows
private theorem box27662_7_gram19_run0_eq : (box27662_7_gram17_right.bind (run row27662Orientation.signs 25 0x4371734143b9b4a8b3757154b593ba73a4539543954043b9b5a8b4a8b3a7a475ba73a753a781857184715471537150717031)) = box27662_7_gram19_run0 := by decide +kernel

private theorem box27662_7_gram19_run : box27662_7_gram17_right.bind (run row27662Orientation.signs 25 0x4371734143b9b4a8b3757154b593ba73a4539543954043b9b5a8b4a8b3a7a475ba73a753a781857184715471537150717031) = box27662_7_gram19_run0 :=
  box27662_7_gram19_run0_eq

def box27662_7_gram19 : Tree 12 := .close 25 0x4371734143b9b4a8b3757154b593ba73a4539543954043b9b5a8b4a8b3a7a475ba73a753a781857184715471537150717031
private theorem box27662_7_gram19_checked : box27662_7_gram19.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box27662_7_gram19_run (by decide +kernel)

def box27662_7_gram17 : Tree 12 := .split 15 0x715454717154547171545471715454717154547171545471854171545471 3 7 (70838004121503) box27662_7_gram18 box27662_7_gram19
private theorem box27662_7_gram17_checked : box27662_7_gram17.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27662_7_gram17_run box27662_7_gram17_left_eq box27662_7_gram17_right_eq box27662_7_gram18_checked box27662_7_gram19_checked

def box27662_7_gram3 : Tree 12 := .split 1 0xb387 1 7 (-67545793703079) box27662_7_gram4 box27662_7_gram17
private theorem box27662_7_gram3_checked : box27662_7_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27662_7_gram3_run box27662_7_gram3_left_eq box27662_7_gram3_right_eq box27662_7_gram4_checked box27662_7_gram17_checked

private def box27662_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram2_right.bind (run row27662Orientation.signs 15 0x32107395b193975395402130321050212130b3973275957354739173a753))).map Grid.toRows)
private def box27662_7_gram20_run0 : Option (Grid 12) := box27662_7_gram20_run0Rows.map Grid.ofRows
private theorem box27662_7_gram20_run0_eq : (box27662_7_gram2_right.bind (run row27662Orientation.signs 15 0x32107395b193975395402130321050212130b3973275957354739173a753)) = box27662_7_gram20_run0 := by decide +kernel

private theorem box27662_7_gram20_run : box27662_7_gram2_right.bind (run row27662Orientation.signs 15 0x32107395b193975395402130321050212130b3973275957354739173a753) = box27662_7_gram20_run0 :=
  box27662_7_gram20_run0_eq

private def box27662_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram20_run0 0 0 1 7 (-67545793703079) false).map Grid.toRows)
private def box27662_7_gram20_left : Option (Grid 12) := box27662_7_gram20_leftRows.map Grid.ofRows
private theorem box27662_7_gram20_left_eq : splitChild? row27662Orientation.signs box27662_7_gram20_run0 0 0 1 7 (-67545793703079) false = box27662_7_gram20_left := by decide +kernel

private def box27662_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_7_gram20_run0 0 0 1 7 (-67545793703079) true).map Grid.toRows)
private def box27662_7_gram20_right : Option (Grid 12) := box27662_7_gram20_rightRows.map Grid.ofRows
private theorem box27662_7_gram20_right_eq : splitChild? row27662Orientation.signs box27662_7_gram20_run0 0 0 1 7 (-67545793703079) true = box27662_7_gram20_right := by decide +kernel

private def box27662_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram20_left.bind (run row27662Orientation.signs 32 0xb2a6b295ba75b28392838273a753a2539253b3525321984021303210b5a8b597b593975395419031ba2185217321532121303210b197a1758273917321738073a253703282713271))).map Grid.toRows)
private def box27662_7_gram21_run0 : Option (Grid 12) := box27662_7_gram21_run0Rows.map Grid.ofRows
private theorem box27662_7_gram21_run0_eq : (box27662_7_gram20_left.bind (run row27662Orientation.signs 32 0xb2a6b295ba75b28392838273a753a2539253b3525321984021303210b5a8b597b593975395419031ba2185217321532121303210b197a1758273917321738073a253703282713271)) = box27662_7_gram21_run0 := by decide +kernel

private def box27662_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram21_run0.bind (run row27662Orientation.signs 4 0xb2a6b295ba75b283))).map Grid.toRows)
private def box27662_7_gram21_run32 : Option (Grid 12) := box27662_7_gram21_run32Rows.map Grid.ofRows
private theorem box27662_7_gram21_run32_eq : (box27662_7_gram21_run0.bind (run row27662Orientation.signs 4 0xb2a6b295ba75b283)) = box27662_7_gram21_run32 := by decide +kernel

private theorem box27662_7_gram21_run : box27662_7_gram20_left.bind (run row27662Orientation.signs 36 0xb2a6b295ba75b28392838273a753a2539253b3525321984021303210b5a8b597b593975395419031ba2185217321532121303210b197a1758273917321738073a253703282713271) = box27662_7_gram21_run32 :=
  run_from_eq row27662Orientation.signs 32 4 0xb2a6b295ba75b28392838273a753a2539253b3525321984021303210b5a8b597b593975395419031ba2185217321532121303210b197a1758273917321738073a253703282713271 box27662_7_gram21_run0_eq (box27662_7_gram21_run32_eq)

def box27662_7_gram21 : Tree 12 := .close 36 0xb2a6b295ba75b28392838273a753a2539253b3525321984021303210b5a8b597b593975395419031ba2185217321532121303210b197a1758273917321738073a253703282713271
private theorem box27662_7_gram21_checked : box27662_7_gram21.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box27662_7_gram21_run (by decide +kernel)

private def box27662_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram20_right.bind (run row27662Orientation.signs 32 0xb975b5939753b3525321954021303210b5a87395ba75b59385715271327140519541502121305310b5a8715491435043ba7185715471437132718541b187a17571545471))).map Grid.toRows)
private def box27662_7_gram22_run0 : Option (Grid 12) := box27662_7_gram22_run0Rows.map Grid.ofRows
private theorem box27662_7_gram22_run0_eq : (box27662_7_gram20_right.bind (run row27662Orientation.signs 32 0xb975b5939753b3525321954021303210b5a87395ba75b59385715271327140519541502121305310b5a8715491435043ba7185715471437132718541b187a17571545471)) = box27662_7_gram22_run0 := by decide +kernel

private def box27662_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_7_gram22_run0.bind (run row27662Orientation.signs 2 0xb975b593))).map Grid.toRows)
private def box27662_7_gram22_run32 : Option (Grid 12) := box27662_7_gram22_run32Rows.map Grid.ofRows
private theorem box27662_7_gram22_run32_eq : (box27662_7_gram22_run0.bind (run row27662Orientation.signs 2 0xb975b593)) = box27662_7_gram22_run32 := by decide +kernel

private theorem box27662_7_gram22_run : box27662_7_gram20_right.bind (run row27662Orientation.signs 34 0xb975b5939753b3525321954021303210b5a87395ba75b59385715271327140519541502121305310b5a8715491435043ba7185715471437132718541b187a17571545471) = box27662_7_gram22_run32 :=
  run_from_eq row27662Orientation.signs 32 2 0xb975b5939753b3525321954021303210b5a87395ba75b59385715271327140519541502121305310b5a8715491435043ba7185715471437132718541b187a17571545471 box27662_7_gram22_run0_eq (box27662_7_gram22_run32_eq)

def box27662_7_gram22 : Tree 12 := .close 34 0xb975b5939753b3525321954021303210b5a87395ba75b59385715271327140519541502121305310b5a8715491435043ba7185715471437132718541b187a17571545471
private theorem box27662_7_gram22_checked : box27662_7_gram22.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box27662_7_gram22_run (by decide +kernel)

def box27662_7_gram20 : Tree 12 := .split 15 0x32107395b193975395402130321050212130b3973275957354739173a753 1 7 (-67545793703079) box27662_7_gram21 box27662_7_gram22
private theorem box27662_7_gram20_checked : box27662_7_gram20.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27662_7_gram20_run box27662_7_gram20_left_eq box27662_7_gram20_right_eq box27662_7_gram21_checked box27662_7_gram22_checked

def box27662_7_gram2 : Tree 12 := .split 1 0x9574 3 7 (116139792878994) box27662_7_gram3 box27662_7_gram20
private theorem box27662_7_gram2_checked : box27662_7_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27662_7_gram2_run box27662_7_gram2_left_eq box27662_7_gram2_right_eq box27662_7_gram3_checked box27662_7_gram20_checked

def box27662_7_gram0 : Tree 12 := .split 8 0x92b7b576b27697b476b2a152a0524390 1 7 (-113944985933378) box27662_7_gram1 box27662_7_gram2
private theorem box27662_7_gram0_checked : box27662_7_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_7_start = true :=
  Tree.checkToFrom_split_eq box27662_7_gram0_run box27662_7_gram0_left_eq box27662_7_gram0_right_eq box27662_7_gram1_checked box27662_7_gram2_checked

def box27662_7 : CoherenceTree 12 := .box box27662_7_gram0

theorem box27662_7_checked : box27662_7.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27662_7_gram0)
    box27662_7_start_eq box27662_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
