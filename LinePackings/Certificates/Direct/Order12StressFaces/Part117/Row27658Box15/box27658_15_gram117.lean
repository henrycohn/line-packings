module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.Bounds

/-! # Gram checks for row 27658 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram65_right.bind (run row27658Orientation.signs 2 0x43505071))).map Grid.toRows)
private def box27658_15_gram117_run0 : Option (Grid 12) := box27658_15_gram117_run0Rows.map Grid.ofRows
private theorem box27658_15_gram117_run0_eq : (box27658_15_gram65_right.bind (run row27658Orientation.signs 2 0x43505071)) = box27658_15_gram117_run0 := by decide +kernel

private theorem box27658_15_gram117_run : box27658_15_gram65_right.bind (run row27658Orientation.signs 2 0x43505071) = box27658_15_gram117_run0 :=
  box27658_15_gram117_run0_eq

private def box27658_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram117_run0 0 0 1 7 (-103826710374963) false).map Grid.toRows)
private def box27658_15_gram117_left : Option (Grid 12) := box27658_15_gram117_leftRows.map Grid.ofRows
private theorem box27658_15_gram117_left_eq : splitChild? row27658Orientation.signs box27658_15_gram117_run0 0 0 1 7 (-103826710374963) false = box27658_15_gram117_left := by decide +kernel

private def box27658_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram117_run0 0 0 1 7 (-103826710374963) true).map Grid.toRows)
private def box27658_15_gram117_right : Option (Grid 12) := box27658_15_gram117_rightRows.map Grid.ofRows
private theorem box27658_15_gram117_right_eq : splitChild? row27658Orientation.signs box27658_15_gram117_run0 0 0 1 7 (-103826710374963) true = box27658_15_gram117_right := by decide +kernel

private def box27658_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram117_left.bind (run row27658Orientation.signs 32 0x9563635232709540731065ba6397b5935273534170314031b62132709740954071307310b296b6a5b695b184b593b193657384739173817361732173507392539053914376326132b28154714371507153417031403132709740954071307310b193b283827352739173217350739053914354714371507140715341703140313270954071307310b384547143718271507170317310))).map Grid.toRows)
private def box27658_15_gram118_run0 : Option (Grid 12) := box27658_15_gram118_run0Rows.map Grid.ofRows
private theorem box27658_15_gram118_run0_eq : (box27658_15_gram117_left.bind (run row27658Orientation.signs 32 0x9563635232709540731065ba6397b5935273534170314031b62132709740954071307310b296b6a5b695b184b593b193657384739173817361732173507392539053914376326132b28154714371507153417031403132709740954071307310b193b283827352739173217350739053914354714371507140715341703140313270954071307310b384547143718271507170317310)) = box27658_15_gram118_run0 := by decide +kernel

private def box27658_15_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram118_run0.bind (run row27658Orientation.signs 32 0x9563635232709540731065ba6397b5935273534170314031b62132709740954071307310b296b6a5b695b184b593b193657384739173817361732173507392539053914376326132b281547143715071534170314031))).map Grid.toRows)
private def box27658_15_gram118_run32 : Option (Grid 12) := box27658_15_gram118_run32Rows.map Grid.ofRows
private theorem box27658_15_gram118_run32_eq : (box27658_15_gram118_run0.bind (run row27658Orientation.signs 32 0x9563635232709540731065ba6397b5935273534170314031b62132709740954071307310b296b6a5b695b184b593b193657384739173817361732173507392539053914376326132b281547143715071534170314031)) = box27658_15_gram118_run32 := by decide +kernel

private def box27658_15_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram118_run32.bind (run row27658Orientation.signs 11 0x9563635232709540731065ba6397b593527353417031))).map Grid.toRows)
private def box27658_15_gram118_run64 : Option (Grid 12) := box27658_15_gram118_run64Rows.map Grid.ofRows
private theorem box27658_15_gram118_run64_eq : (box27658_15_gram118_run32.bind (run row27658Orientation.signs 11 0x9563635232709540731065ba6397b593527353417031)) = box27658_15_gram118_run64 := by decide +kernel

private theorem box27658_15_gram118_run : box27658_15_gram117_left.bind (run row27658Orientation.signs 75 0x9563635232709540731065ba6397b5935273534170314031b62132709740954071307310b296b6a5b695b184b593b193657384739173817361732173507392539053914376326132b28154714371507153417031403132709740954071307310b193b283827352739173217350739053914354714371507140715341703140313270954071307310b384547143718271507170317310) = box27658_15_gram118_run64 :=
  run_from_eq row27658Orientation.signs 32 43 0x9563635232709540731065ba6397b5935273534170314031b62132709740954071307310b296b6a5b695b184b593b193657384739173817361732173507392539053914376326132b28154714371507153417031403132709740954071307310b193b283827352739173217350739053914354714371507140715341703140313270954071307310b384547143718271507170317310 box27658_15_gram118_run0_eq (run_from_eq row27658Orientation.signs 32 11 0x9563635232709540731065ba6397b5935273534170314031b62132709740954071307310b296b6a5b695b184b593b193657384739173817361732173507392539053914376326132b281547143715071534170314031 box27658_15_gram118_run32_eq (box27658_15_gram118_run64_eq))

def box27658_15_gram118 : Tree 12 := .close 75 0x9563635232709540731065ba6397b5935273534170314031b62132709740954071307310b296b6a5b695b184b593b193657384739173817361732173507392539053914376326132b28154714371507153417031403132709740954071307310b193b283827352739173217350739053914354714371507140715341703140313270954071307310b384547143718271507170317310
private theorem box27658_15_gram118_checked : box27658_15_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram117_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram118_run (by decide +kernel)

private def box27658_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram117_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27658_15_gram119_run0 : Option (Grid 12) := box27658_15_gram119_run0Rows.map Grid.ofRows
private theorem box27658_15_gram119_run0_eq : (box27658_15_gram117_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_15_gram119_run0 := by decide +kernel

private theorem box27658_15_gram119_run : box27658_15_gram117_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_15_gram119_run0 :=
  box27658_15_gram119_run0_eq

private def box27658_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram119_run0 0 0 0 7 (103456097360774) false).map Grid.toRows)
private def box27658_15_gram119_left : Option (Grid 12) := box27658_15_gram119_leftRows.map Grid.ofRows
private theorem box27658_15_gram119_left_eq : splitChild? row27658Orientation.signs box27658_15_gram119_run0 0 0 0 7 (103456097360774) false = box27658_15_gram119_left := by decide +kernel

private def box27658_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram119_run0 0 0 0 7 (103456097360774) true).map Grid.toRows)
private def box27658_15_gram119_right : Option (Grid 12) := box27658_15_gram119_rightRows.map Grid.ofRows
private theorem box27658_15_gram119_right_eq : splitChild? row27658Orientation.signs box27658_15_gram119_run0 0 0 0 7 (103456097360774) true = box27658_15_gram119_right := by decide +kernel

private def box27658_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram119_left.bind (run row27658Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27658_15_gram120_run0 : Option (Grid 12) := box27658_15_gram120_run0Rows.map Grid.ofRows
private theorem box27658_15_gram120_run0_eq : (box27658_15_gram119_left.bind (run row27658Orientation.signs 1 0x7310)) = box27658_15_gram120_run0 := by decide +kernel

private theorem box27658_15_gram120_run : box27658_15_gram119_left.bind (run row27658Orientation.signs 1 0x7310) = box27658_15_gram120_run0 :=
  box27658_15_gram120_run0_eq

private def box27658_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram120_run0 0 0 1 7 (-98544543344866) false).map Grid.toRows)
private def box27658_15_gram120_left : Option (Grid 12) := box27658_15_gram120_leftRows.map Grid.ofRows
private theorem box27658_15_gram120_left_eq : splitChild? row27658Orientation.signs box27658_15_gram120_run0 0 0 1 7 (-98544543344866) false = box27658_15_gram120_left := by decide +kernel

private def box27658_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram120_run0 0 0 1 7 (-98544543344866) true).map Grid.toRows)
private def box27658_15_gram120_right : Option (Grid 12) := box27658_15_gram120_rightRows.map Grid.ofRows
private theorem box27658_15_gram120_right_eq : splitChild? row27658Orientation.signs box27658_15_gram120_run0 0 0 1 7 (-98544543344866) true = box27658_15_gram120_right := by decide +kernel

private def box27658_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram120_left.bind (run row27658Orientation.signs 12 0x954090539540534150414031b38486725471437150717310))).map Grid.toRows)
private def box27658_15_gram121_run0 : Option (Grid 12) := box27658_15_gram121_run0Rows.map Grid.ofRows
private theorem box27658_15_gram121_run0_eq : (box27658_15_gram120_left.bind (run row27658Orientation.signs 12 0x954090539540534150414031b38486725471437150717310)) = box27658_15_gram121_run0 := by decide +kernel

private theorem box27658_15_gram121_run : box27658_15_gram120_left.bind (run row27658Orientation.signs 12 0x954090539540534150414031b38486725471437150717310) = box27658_15_gram121_run0 :=
  box27658_15_gram121_run0_eq

private def box27658_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram121_run0 0 0 0 7 (98200402688833) false).map Grid.toRows)
private def box27658_15_gram121_left : Option (Grid 12) := box27658_15_gram121_leftRows.map Grid.ofRows
private theorem box27658_15_gram121_left_eq : splitChild? row27658Orientation.signs box27658_15_gram121_run0 0 0 0 7 (98200402688833) false = box27658_15_gram121_left := by decide +kernel

private def box27658_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram121_run0 0 0 0 7 (98200402688833) true).map Grid.toRows)
private def box27658_15_gram121_right : Option (Grid 12) := box27658_15_gram121_rightRows.map Grid.ofRows
private theorem box27658_15_gram121_right_eq : splitChild? row27658Orientation.signs box27658_15_gram121_run0 0 0 0 7 (98200402688833) true = box27658_15_gram121_right := by decide +kernel

private def box27658_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram121_left.bind (run row27658Orientation.signs 17 0xb593954065bab695b593657350739053534140319540213050737632437132707310))).map Grid.toRows)
private def box27658_15_gram122_run0 : Option (Grid 12) := box27658_15_gram122_run0Rows.map Grid.ofRows
private theorem box27658_15_gram122_run0_eq : (box27658_15_gram121_left.bind (run row27658Orientation.signs 17 0xb593954065bab695b593657350739053534140319540213050737632437132707310)) = box27658_15_gram122_run0 := by decide +kernel

private theorem box27658_15_gram122_run : box27658_15_gram121_left.bind (run row27658Orientation.signs 17 0xb593954065bab695b593657350739053534140319540213050737632437132707310) = box27658_15_gram122_run0 :=
  box27658_15_gram122_run0_eq

private def box27658_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram122_run0 0 0 1 7 (-101185626859915) false).map Grid.toRows)
private def box27658_15_gram122_left : Option (Grid 12) := box27658_15_gram122_leftRows.map Grid.ofRows
private theorem box27658_15_gram122_left_eq : splitChild? row27658Orientation.signs box27658_15_gram122_run0 0 0 1 7 (-101185626859915) false = box27658_15_gram122_left := by decide +kernel

private def box27658_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram122_run0 0 0 1 7 (-101185626859915) true).map Grid.toRows)
private def box27658_15_gram122_right : Option (Grid 12) := box27658_15_gram122_rightRows.map Grid.ofRows
private theorem box27658_15_gram122_right_eq : splitChild? row27658Orientation.signs box27658_15_gram122_run0 0 0 1 7 (-101185626859915) true = box27658_15_gram122_right := by decide +kernel

private def box27658_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram122_left.bind (run row27658Orientation.signs 24 0x635265bab5a6b6a5b6956395b593657352735341954065bab6a5b6956573507390537632547143715071407132707310))).map Grid.toRows)
private def box27658_15_gram123_run0 : Option (Grid 12) := box27658_15_gram123_run0Rows.map Grid.ofRows
private theorem box27658_15_gram123_run0_eq : (box27658_15_gram122_left.bind (run row27658Orientation.signs 24 0x635265bab5a6b6a5b6956395b593657352735341954065bab6a5b6956573507390537632547143715071407132707310)) = box27658_15_gram123_run0 := by decide +kernel

private theorem box27658_15_gram123_run : box27658_15_gram122_left.bind (run row27658Orientation.signs 24 0x635265bab5a6b6a5b6956395b593657352735341954065bab6a5b6956573507390537632547143715071407132707310) = box27658_15_gram123_run0 :=
  box27658_15_gram123_run0_eq

def box27658_15_gram123 : Tree 12 := .close 24 0x635265bab5a6b6a5b6956395b593657352735341954065bab6a5b6956573507390537632547143715071407132707310
private theorem box27658_15_gram123_checked : box27658_15_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram122_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram123_run (by decide +kernel)

private def box27658_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram122_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5b695617565737632613286b18621b790974065bab6a5b6956395b59361526132954065bab6a5b695b593b193b08365735273917390535341403197409540b384547143718271507140712170))).map Grid.toRows)
private def box27658_15_gram124_run0 : Option (Grid 12) := box27658_15_gram124_run0Rows.map Grid.ofRows
private theorem box27658_15_gram124_run0_eq : (box27658_15_gram122_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5b695617565737632613286b18621b790974065bab6a5b6956395b59361526132954065bab6a5b695b593b193b08365735273917390535341403197409540b384547143718271507140712170)) = box27658_15_gram124_run0 := by decide +kernel

private def box27658_15_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram124_run0.bind (run row27658Orientation.signs 9 0xb186b176b6a5b695617565737632613286b1))).map Grid.toRows)
private def box27658_15_gram124_run32 : Option (Grid 12) := box27658_15_gram124_run32Rows.map Grid.ofRows
private theorem box27658_15_gram124_run32_eq : (box27658_15_gram124_run0.bind (run row27658Orientation.signs 9 0xb186b176b6a5b695617565737632613286b1)) = box27658_15_gram124_run32 := by decide +kernel

private theorem box27658_15_gram124_run : box27658_15_gram122_right.bind (run row27658Orientation.signs 41 0xb186b176b6a5b695617565737632613286b18621b790974065bab6a5b6956395b59361526132954065bab6a5b695b593b193b08365735273917390535341403197409540b384547143718271507140712170) = box27658_15_gram124_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0xb186b176b6a5b695617565737632613286b18621b790974065bab6a5b6956395b59361526132954065bab6a5b695b593b193b08365735273917390535341403197409540b384547143718271507140712170 box27658_15_gram124_run0_eq (box27658_15_gram124_run32_eq)

def box27658_15_gram124 : Tree 12 := .close 41 0xb186b176b6a5b695617565737632613286b18621b790974065bab6a5b6956395b59361526132954065bab6a5b695b593b193b08365735273917390535341403197409540b384547143718271507140712170
private theorem box27658_15_gram124_checked : box27658_15_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram122_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram124_run (by decide +kernel)

def box27658_15_gram122 : Tree 12 := .split 17 0xb593954065bab695b593657350739053534140319540213050737632437132707310 1 7 (-101185626859915) box27658_15_gram123 box27658_15_gram124
private theorem box27658_15_gram122_checked : box27658_15_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram121_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram122_run box27658_15_gram122_left_eq box27658_15_gram122_right_eq box27658_15_gram123_checked box27658_15_gram124_checked

private def box27658_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram121_right.bind (run row27658Orientation.signs 28 0x21b8b2a5a265b593b1936573527353419540914065bab695b184b593b2836573847382737632653243715071407132709170217097407310))).map Grid.toRows)
private def box27658_15_gram125_run0 : Option (Grid 12) := box27658_15_gram125_run0Rows.map Grid.ofRows
private theorem box27658_15_gram125_run0_eq : (box27658_15_gram121_right.bind (run row27658Orientation.signs 28 0x21b8b2a5a265b593b1936573527353419540914065bab695b184b593b2836573847382737632653243715071407132709170217097407310)) = box27658_15_gram125_run0 := by decide +kernel

private theorem box27658_15_gram125_run : box27658_15_gram121_right.bind (run row27658Orientation.signs 28 0x21b8b2a5a265b593b1936573527353419540914065bab695b184b593b2836573847382737632653243715071407132709170217097407310) = box27658_15_gram125_run0 :=
  box27658_15_gram125_run0_eq

def box27658_15_gram125 : Tree 12 := .close 28 0x21b8b2a5a265b593b1936573527353419540914065bab695b184b593b2836573847382737632653243715071407132709170217097407310
private theorem box27658_15_gram125_checked : box27658_15_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram121_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram125_run (by decide +kernel)

def box27658_15_gram121 : Tree 12 := .split 12 0x954090539540534150414031b38486725471437150717310 0 7 (98200402688833) box27658_15_gram122 box27658_15_gram125
private theorem box27658_15_gram121_checked : box27658_15_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram120_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram121_run box27658_15_gram121_left_eq box27658_15_gram121_right_eq box27658_15_gram122_checked box27658_15_gram125_checked

private def box27658_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram120_right.bind (run row27658Orientation.signs 9 0x90539540b08353414031b384547143715071))).map Grid.toRows)
private def box27658_15_gram126_run0 : Option (Grid 12) := box27658_15_gram126_run0Rows.map Grid.ofRows
private theorem box27658_15_gram126_run0_eq : (box27658_15_gram120_right.bind (run row27658Orientation.signs 9 0x90539540b08353414031b384547143715071)) = box27658_15_gram126_run0 := by decide +kernel

private theorem box27658_15_gram126_run : box27658_15_gram120_right.bind (run row27658Orientation.signs 9 0x90539540b08353414031b384547143715071) = box27658_15_gram126_run0 :=
  box27658_15_gram126_run0_eq

private def box27658_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram126_run0 0 0 0 7 (98200402688833) false).map Grid.toRows)
private def box27658_15_gram126_left : Option (Grid 12) := box27658_15_gram126_leftRows.map Grid.ofRows
private theorem box27658_15_gram126_left_eq : splitChild? row27658Orientation.signs box27658_15_gram126_run0 0 0 0 7 (98200402688833) false = box27658_15_gram126_left := by decide +kernel

private def box27658_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram126_run0 0 0 0 7 (98200402688833) true).map Grid.toRows)
private def box27658_15_gram126_right : Option (Grid 12) := box27658_15_gram126_rightRows.map Grid.ofRows
private theorem box27658_15_gram126_right_eq : splitChild? row27658Orientation.signs box27658_15_gram126_run0 0 0 0 7 (98200402688833) true = box27658_15_gram126_right := by decide +kernel

private def box27658_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram126_left.bind (run row27658Orientation.signs 32 0xb296b281b621b296b193b621b29691749253b281b621927097409540b1939053b28195409174b1939053974095409174905397409540905395406132827152715071534121702130b384507443714071b2909270327097407310))).map Grid.toRows)
private def box27658_15_gram127_run0 : Option (Grid 12) := box27658_15_gram127_run0Rows.map Grid.ofRows
private theorem box27658_15_gram127_run0_eq : (box27658_15_gram126_left.bind (run row27658Orientation.signs 32 0xb296b281b621b296b193b621b29691749253b281b621927097409540b1939053b28195409174b1939053974095409174905397409540905395406132827152715071534121702130b384507443714071b2909270327097407310)) = box27658_15_gram127_run0 := by decide +kernel

private def box27658_15_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram127_run0.bind (run row27658Orientation.signs 13 0xb296b281b621b296b193b621b29691749253b281b62192709740))).map Grid.toRows)
private def box27658_15_gram127_run32 : Option (Grid 12) := box27658_15_gram127_run32Rows.map Grid.ofRows
private theorem box27658_15_gram127_run32_eq : (box27658_15_gram127_run0.bind (run row27658Orientation.signs 13 0xb296b281b621b296b193b621b29691749253b281b62192709740)) = box27658_15_gram127_run32 := by decide +kernel

private theorem box27658_15_gram127_run : box27658_15_gram126_left.bind (run row27658Orientation.signs 45 0xb296b281b621b296b193b621b29691749253b281b621927097409540b1939053b28195409174b1939053974095409174905397409540905395406132827152715071534121702130b384507443714071b2909270327097407310) = box27658_15_gram127_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0xb296b281b621b296b193b621b29691749253b281b621927097409540b1939053b28195409174b1939053974095409174905397409540905395406132827152715071534121702130b384507443714071b2909270327097407310 box27658_15_gram127_run0_eq (box27658_15_gram127_run32_eq)

private def box27658_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram127_run32 0 0 1 7 (-95903459829818) false).map Grid.toRows)
private def box27658_15_gram127_left : Option (Grid 12) := box27658_15_gram127_leftRows.map Grid.ofRows
private theorem box27658_15_gram127_left_eq : splitChild? row27658Orientation.signs box27658_15_gram127_run32 0 0 1 7 (-95903459829818) false = box27658_15_gram127_left := by decide +kernel

private def box27658_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram127_run32 0 0 1 7 (-95903459829818) true).map Grid.toRows)
private def box27658_15_gram127_right : Option (Grid 12) := box27658_15_gram127_rightRows.map Grid.ofRows
private theorem box27658_15_gram127_right_eq : splitChild? row27658Orientation.signs box27658_15_gram127_run32 0 0 1 7 (-95903459829818) true = box27658_15_gram127_right := by decide +kernel

private def box27658_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram127_left.bind (run row27658Orientation.signs 32 0x956292709740954065bab5a6b6a590536532b62165bab296b6a5b69563959265b593b19391736152b2819740954065bab6959174b593b193917390536532534197409540b384b18490538471547143718271527150714071327021707310))).map Grid.toRows)
private def box27658_15_gram128_run0 : Option (Grid 12) := box27658_15_gram128_run0Rows.map Grid.ofRows
private theorem box27658_15_gram128_run0_eq : (box27658_15_gram127_left.bind (run row27658Orientation.signs 32 0x956292709740954065bab5a6b6a590536532b62165bab296b6a5b69563959265b593b19391736152b2819740954065bab6959174b593b193917390536532534197409540b384b18490538471547143718271527150714071327021707310)) = box27658_15_gram128_run0 := by decide +kernel

private def box27658_15_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram128_run0.bind (run row27658Orientation.signs 15 0x956292709740954065bab5a6b6a590536532b62165bab296b6a5b6956395))).map Grid.toRows)
private def box27658_15_gram128_run32 : Option (Grid 12) := box27658_15_gram128_run32Rows.map Grid.ofRows
private theorem box27658_15_gram128_run32_eq : (box27658_15_gram128_run0.bind (run row27658Orientation.signs 15 0x956292709740954065bab5a6b6a590536532b62165bab296b6a5b6956395)) = box27658_15_gram128_run32 := by decide +kernel

private theorem box27658_15_gram128_run : box27658_15_gram127_left.bind (run row27658Orientation.signs 47 0x956292709740954065bab5a6b6a590536532b62165bab296b6a5b69563959265b593b19391736152b2819740954065bab6959174b593b193917390536532534197409540b384b18490538471547143718271527150714071327021707310) = box27658_15_gram128_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0x956292709740954065bab5a6b6a590536532b62165bab296b6a5b69563959265b593b19391736152b2819740954065bab6959174b593b193917390536532534197409540b384b18490538471547143718271527150714071327021707310 box27658_15_gram128_run0_eq (box27658_15_gram128_run32_eq)

def box27658_15_gram128 : Tree 12 := .close 47 0x956292709740954065bab5a6b6a590536532b62165bab296b6a5b69563959265b593b19391736152b2819740954065bab6959174b593b193917390536532534197409540b384b18490538471547143718271527150714071327021707310
private theorem box27658_15_gram128_checked : box27658_15_gram128.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram127_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram128_run (by decide +kernel)

private def box27658_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram127_right.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a59265a165b59392539562615265326132b621b321954065bab296b6a563959265b593b193925390536152b281b621954065bab2969174b593b1939173925390536532b2815341b621974095409140b296b384b184b193925390536132b2818471547143718271527150714071b6213270917021707310))).map Grid.toRows)
private def box27658_15_gram129_run0 : Option (Grid 12) := box27658_15_gram129_run0Rows.map Grid.ofRows
private theorem box27658_15_gram129_run0_eq : (box27658_15_gram127_right.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a59265a165b59392539562615265326132b621b321954065bab296b6a563959265b593b193925390536152b281b621954065bab2969174b593b1939173925390536532b2815341b621974095409140b296b384b184b193925390536132b2818471547143718271527150714071b6213270917021707310)) = box27658_15_gram129_run0 := by decide +kernel

private def box27658_15_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram129_run0.bind (run row27658Orientation.signs 31 0x21b8b1a6b296b6a59265a165b59392539562615265326132b621b321954065bab296b6a563959265b593b193925390536152b281b621954065bab2969174))).map Grid.toRows)
private def box27658_15_gram129_run32 : Option (Grid 12) := box27658_15_gram129_run32Rows.map Grid.ofRows
private theorem box27658_15_gram129_run32_eq : (box27658_15_gram129_run0.bind (run row27658Orientation.signs 31 0x21b8b1a6b296b6a59265a165b59392539562615265326132b621b321954065bab296b6a563959265b593b193925390536152b281b621954065bab2969174)) = box27658_15_gram129_run32 := by decide +kernel

private theorem box27658_15_gram129_run : box27658_15_gram127_right.bind (run row27658Orientation.signs 63 0x21b8b1a6b296b6a59265a165b59392539562615265326132b621b321954065bab296b6a563959265b593b193925390536152b281b621954065bab2969174b593b1939173925390536532b2815341b621974095409140b296b384b184b193925390536132b2818471547143718271527150714071b6213270917021707310) = box27658_15_gram129_run32 :=
  run_from_eq row27658Orientation.signs 32 31 0x21b8b1a6b296b6a59265a165b59392539562615265326132b621b321954065bab296b6a563959265b593b193925390536152b281b621954065bab2969174b593b1939173925390536532b2815341b621974095409140b296b384b184b193925390536132b2818471547143718271527150714071b6213270917021707310 box27658_15_gram129_run0_eq (box27658_15_gram129_run32_eq)

def box27658_15_gram129 : Tree 12 := .close 63 0x21b8b1a6b296b6a59265a165b59392539562615265326132b621b321954065bab296b6a563959265b593b193925390536152b281b621954065bab2969174b593b1939173925390536532b2815341b621974095409140b296b384b184b193925390536132b2818471547143718271527150714071b6213270917021707310
private theorem box27658_15_gram129_checked : box27658_15_gram129.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram127_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram129_run (by decide +kernel)

def box27658_15_gram127 : Tree 12 := .split 45 0xb296b281b621b296b193b621b29691749253b281b621927097409540b1939053b28195409174b1939053974095409174905397409540905395406132827152715071534121702130b384507443714071b2909270327097407310 1 7 (-95903459829818) box27658_15_gram128 box27658_15_gram129
private theorem box27658_15_gram127_checked : box27658_15_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram126_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram127_run box27658_15_gram127_left_eq box27658_15_gram127_right_eq box27658_15_gram128_checked box27658_15_gram129_checked

private def box27658_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram126_right.bind (run row27658Orientation.signs 23 0x65bab695b593954065bab695b59390539540657350739053534140319540b3845073905376324371507132707310))).map Grid.toRows)
private def box27658_15_gram130_run0 : Option (Grid 12) := box27658_15_gram130_run0Rows.map Grid.ofRows
private theorem box27658_15_gram130_run0_eq : (box27658_15_gram126_right.bind (run row27658Orientation.signs 23 0x65bab695b593954065bab695b59390539540657350739053534140319540b3845073905376324371507132707310)) = box27658_15_gram130_run0 := by decide +kernel

private theorem box27658_15_gram130_run : box27658_15_gram126_right.bind (run row27658Orientation.signs 23 0x65bab695b593954065bab695b59390539540657350739053534140319540b3845073905376324371507132707310) = box27658_15_gram130_run0 :=
  box27658_15_gram130_run0_eq

private def box27658_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram130_run0 0 0 1 7 (-95903459829818) false).map Grid.toRows)
private def box27658_15_gram130_left : Option (Grid 12) := box27658_15_gram130_leftRows.map Grid.ofRows
private theorem box27658_15_gram130_left_eq : splitChild? row27658Orientation.signs box27658_15_gram130_run0 0 0 1 7 (-95903459829818) false = box27658_15_gram130_left := by decide +kernel

private def box27658_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram130_run0 0 0 1 7 (-95903459829818) true).map Grid.toRows)
private def box27658_15_gram130_right : Option (Grid 12) := box27658_15_gram130_rightRows.map Grid.ofRows
private theorem box27658_15_gram130_right_eq : splitChild? row27658Orientation.signs box27658_15_gram130_run0 0 0 1 7 (-95903459829818) true = box27658_15_gram130_right := by decide +kernel

private def box27658_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram130_left.bind (run row27658Orientation.signs 24 0x54939563635265bab6a5b6956395b593657352735341954065bab6956573507390537632547143715071407132707310))).map Grid.toRows)
private def box27658_15_gram131_run0 : Option (Grid 12) := box27658_15_gram131_run0Rows.map Grid.ofRows
private theorem box27658_15_gram131_run0_eq : (box27658_15_gram130_left.bind (run row27658Orientation.signs 24 0x54939563635265bab6a5b6956395b593657352735341954065bab6956573507390537632547143715071407132707310)) = box27658_15_gram131_run0 := by decide +kernel

private theorem box27658_15_gram131_run : box27658_15_gram130_left.bind (run row27658Orientation.signs 24 0x54939563635265bab6a5b6956395b593657352735341954065bab6956573507390537632547143715071407132707310) = box27658_15_gram131_run0 :=
  box27658_15_gram131_run0_eq

def box27658_15_gram131 : Tree 12 := .close 24 0x54939563635265bab6a5b6956395b593657352735341954065bab6956573507390537632547143715071407132707310
private theorem box27658_15_gram131_checked : box27658_15_gram131.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram130_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram131_run (by decide +kernel)

private def box27658_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram130_right.bind (run row27658Orientation.signs 32 0x6352527132702130732065bab5a6639532959265b59395626532b62192709740954065bab296b6a5b6956395b593b1939053615265326132b281827152712170954065bab296b695639591742174b593b19390535071927042709740954065bab6a5b6959174b59365735073905353414231403197409540b384b1849053847154714371507140712170))).map Grid.toRows)
private def box27658_15_gram132_run0 : Option (Grid 12) := box27658_15_gram132_run0Rows.map Grid.ofRows
private theorem box27658_15_gram132_run0_eq : (box27658_15_gram130_right.bind (run row27658Orientation.signs 32 0x6352527132702130732065bab5a6639532959265b59395626532b62192709740954065bab296b6a5b6956395b593b1939053615265326132b281827152712170954065bab296b695639591742174b593b19390535071927042709740954065bab6a5b6959174b59365735073905353414231403197409540b384b1849053847154714371507140712170)) = box27658_15_gram132_run0 := by decide +kernel

private def box27658_15_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram132_run0.bind (run row27658Orientation.signs 32 0x6352527132702130732065bab5a6639532959265b59395626532b62192709740954065bab296b6a5b6956395b593b1939053615265326132b281827152712170954065bab296b6956395))).map Grid.toRows)
private def box27658_15_gram132_run32 : Option (Grid 12) := box27658_15_gram132_run32Rows.map Grid.ofRows
private theorem box27658_15_gram132_run32_eq : (box27658_15_gram132_run0.bind (run row27658Orientation.signs 32 0x6352527132702130732065bab5a6639532959265b59395626532b62192709740954065bab296b6a5b6956395b593b1939053615265326132b281827152712170954065bab296b6956395)) = box27658_15_gram132_run32 := by decide +kernel

private def box27658_15_gram132_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram132_run32.bind (run row27658Orientation.signs 5 0x63525271327021307320))).map Grid.toRows)
private def box27658_15_gram132_run64 : Option (Grid 12) := box27658_15_gram132_run64Rows.map Grid.ofRows
private theorem box27658_15_gram132_run64_eq : (box27658_15_gram132_run32.bind (run row27658Orientation.signs 5 0x63525271327021307320)) = box27658_15_gram132_run64 := by decide +kernel

private theorem box27658_15_gram132_run : box27658_15_gram130_right.bind (run row27658Orientation.signs 69 0x6352527132702130732065bab5a6639532959265b59395626532b62192709740954065bab296b6a5b6956395b593b1939053615265326132b281827152712170954065bab296b695639591742174b593b19390535071927042709740954065bab6a5b6959174b59365735073905353414231403197409540b384b1849053847154714371507140712170) = box27658_15_gram132_run64 :=
  run_from_eq row27658Orientation.signs 32 37 0x6352527132702130732065bab5a6639532959265b59395626532b62192709740954065bab296b6a5b6956395b593b1939053615265326132b281827152712170954065bab296b695639591742174b593b19390535071927042709740954065bab6a5b6959174b59365735073905353414231403197409540b384b1849053847154714371507140712170 box27658_15_gram132_run0_eq (run_from_eq row27658Orientation.signs 32 5 0x6352527132702130732065bab5a6639532959265b59395626532b62192709740954065bab296b6a5b6956395b593b1939053615265326132b281827152712170954065bab296b6956395 box27658_15_gram132_run32_eq (box27658_15_gram132_run64_eq))

def box27658_15_gram132 : Tree 12 := .close 69 0x6352527132702130732065bab5a6639532959265b59395626532b62192709740954065bab296b6a5b6956395b593b1939053615265326132b281827152712170954065bab296b695639591742174b593b19390535071927042709740954065bab6a5b6959174b59365735073905353414231403197409540b384b1849053847154714371507140712170
private theorem box27658_15_gram132_checked : box27658_15_gram132.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram130_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram132_run (by decide +kernel)

def box27658_15_gram130 : Tree 12 := .split 23 0x65bab695b593954065bab695b59390539540657350739053534140319540b3845073905376324371507132707310 1 7 (-95903459829818) box27658_15_gram131 box27658_15_gram132
private theorem box27658_15_gram130_checked : box27658_15_gram130.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram126_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram130_run box27658_15_gram130_left_eq box27658_15_gram130_right_eq box27658_15_gram131_checked box27658_15_gram132_checked

def box27658_15_gram126 : Tree 12 := .split 9 0x90539540b08353414031b384547143715071 0 7 (98200402688833) box27658_15_gram127 box27658_15_gram130
private theorem box27658_15_gram126_checked : box27658_15_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram120_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram126_run box27658_15_gram126_left_eq box27658_15_gram126_right_eq box27658_15_gram127_checked box27658_15_gram130_checked

def box27658_15_gram120 : Tree 12 := .split 1 0x7310 1 7 (-98544543344866) box27658_15_gram121 box27658_15_gram126
private theorem box27658_15_gram120_checked : box27658_15_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram119_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram120_run box27658_15_gram120_left_eq box27658_15_gram120_right_eq box27658_15_gram121_checked box27658_15_gram126_checked

private def box27658_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram119_right.bind (run row27658Orientation.signs 15 0x954090539540905395409053503195405341403176324371507132707310))).map Grid.toRows)
private def box27658_15_gram133_run0 : Option (Grid 12) := box27658_15_gram133_run0Rows.map Grid.ofRows
private theorem box27658_15_gram133_run0_eq : (box27658_15_gram119_right.bind (run row27658Orientation.signs 15 0x954090539540905395409053503195405341403176324371507132707310)) = box27658_15_gram133_run0 := by decide +kernel

private theorem box27658_15_gram133_run : box27658_15_gram119_right.bind (run row27658Orientation.signs 15 0x954090539540905395409053503195405341403176324371507132707310) = box27658_15_gram133_run0 :=
  box27658_15_gram133_run0_eq

private def box27658_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram133_run0 0 0 1 7 (-98544543344866) false).map Grid.toRows)
private def box27658_15_gram133_left : Option (Grid 12) := box27658_15_gram133_leftRows.map Grid.ofRows
private theorem box27658_15_gram133_left_eq : splitChild? row27658Orientation.signs box27658_15_gram133_run0 0 0 1 7 (-98544543344866) false = box27658_15_gram133_left := by decide +kernel

private def box27658_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram133_run0 0 0 1 7 (-98544543344866) true).map Grid.toRows)
private def box27658_15_gram133_right : Option (Grid 12) := box27658_15_gram133_rightRows.map Grid.ofRows
private theorem box27658_15_gram133_right_eq : splitChild? row27658Orientation.signs box27658_15_gram133_run0 0 0 1 7 (-98544543344866) true = box27658_15_gram133_right := by decide +kernel

private def box27658_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram133_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_15_gram134_run0 : Option (Grid 12) := box27658_15_gram134_run0Rows.map Grid.ofRows
private theorem box27658_15_gram134_run0_eq : (box27658_15_gram133_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_15_gram134_run0 := by decide +kernel

private theorem box27658_15_gram134_run : box27658_15_gram133_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_15_gram134_run0 :=
  box27658_15_gram134_run0_eq

def box27658_15_gram134 : Tree 12 := .close 1 0x7210
private theorem box27658_15_gram134_checked : box27658_15_gram134.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram133_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram134_run (by decide +kernel)

private def box27658_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram133_right.bind (run row27658Orientation.signs 31 0xb6a5b695b593659395636352954065bab5a6b6a5b6956395b59390535031954065bab695b5936573527390535341504140319540b3849053547143715071))).map Grid.toRows)
private def box27658_15_gram135_run0 : Option (Grid 12) := box27658_15_gram135_run0Rows.map Grid.ofRows
private theorem box27658_15_gram135_run0_eq : (box27658_15_gram133_right.bind (run row27658Orientation.signs 31 0xb6a5b695b593659395636352954065bab5a6b6a5b6956395b59390535031954065bab695b5936573527390535341504140319540b3849053547143715071)) = box27658_15_gram135_run0 := by decide +kernel

private theorem box27658_15_gram135_run : box27658_15_gram133_right.bind (run row27658Orientation.signs 31 0xb6a5b695b593659395636352954065bab5a6b6a5b6956395b59390535031954065bab695b5936573527390535341504140319540b3849053547143715071) = box27658_15_gram135_run0 :=
  box27658_15_gram135_run0_eq

def box27658_15_gram135 : Tree 12 := .close 31 0xb6a5b695b593659395636352954065bab5a6b6a5b6956395b59390535031954065bab695b5936573527390535341504140319540b3849053547143715071
private theorem box27658_15_gram135_checked : box27658_15_gram135.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram133_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram135_run (by decide +kernel)

def box27658_15_gram133 : Tree 12 := .split 15 0x954090539540905395409053503195405341403176324371507132707310 1 7 (-98544543344866) box27658_15_gram134 box27658_15_gram135
private theorem box27658_15_gram133_checked : box27658_15_gram133.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram119_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram133_run box27658_15_gram133_left_eq box27658_15_gram133_right_eq box27658_15_gram134_checked box27658_15_gram135_checked

def box27658_15_gram119 : Tree 12 := .split 1 0x5471 0 7 (103456097360774) box27658_15_gram120 box27658_15_gram133
private theorem box27658_15_gram119_checked : box27658_15_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram119_run box27658_15_gram119_left_eq box27658_15_gram119_right_eq box27658_15_gram120_checked box27658_15_gram133_checked

def box27658_15_gram117 : Tree 12 := .split 2 0x43505071 1 7 (-103826710374963) box27658_15_gram118 box27658_15_gram119
theorem box27658_15_gram117_checked : box27658_15_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram117_run box27658_15_gram117_left_eq box27658_15_gram117_right_eq box27658_15_gram118_checked box27658_15_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
