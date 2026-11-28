module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

/-! # Gram checks for row 12133 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_2_gram118_run : box12133_2_gram60_right.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram60_right :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram60_right

private def box12133_2_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram60_right 0 0 1 8 (158793572483719) false).map Grid.toRows)
private def box12133_2_gram118_left : Option (Grid 12) := box12133_2_gram118_leftRows.map Grid.ofRows
private theorem box12133_2_gram118_left_eq : splitChild? row12133Orientation.signs box12133_2_gram60_right 0 0 1 8 (158793572483719) false = box12133_2_gram118_left := by decide +kernel

private def box12133_2_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram60_right 0 0 1 8 (158793572483719) true).map Grid.toRows)
private def box12133_2_gram118_right : Option (Grid 12) := box12133_2_gram118_rightRows.map Grid.ofRows
private theorem box12133_2_gram118_right_eq : splitChild? row12133Orientation.signs box12133_2_gram60_right 0 0 1 8 (158793572483719) true = box12133_2_gram118_right := by decide +kernel

private theorem box12133_2_gram119_run : box12133_2_gram118_left.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram118_left :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram118_left

private def box12133_2_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram118_left 0 0 4 8 (55087741612920) false).map Grid.toRows)
private def box12133_2_gram119_left : Option (Grid 12) := box12133_2_gram119_leftRows.map Grid.ofRows
private theorem box12133_2_gram119_left_eq : splitChild? row12133Orientation.signs box12133_2_gram118_left 0 0 4 8 (55087741612920) false = box12133_2_gram119_left := by decide +kernel

private def box12133_2_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram118_left 0 0 4 8 (55087741612920) true).map Grid.toRows)
private def box12133_2_gram119_right : Option (Grid 12) := box12133_2_gram119_rightRows.map Grid.ofRows
private theorem box12133_2_gram119_right_eq : splitChild? row12133Orientation.signs box12133_2_gram118_left 0 0 4 8 (55087741612920) true = box12133_2_gram119_right := by decide +kernel

private def box12133_2_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram119_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_2_gram120_run0 : Option (Grid 12) := box12133_2_gram120_run0Rows.map Grid.ofRows
private theorem box12133_2_gram120_run0_eq : (box12133_2_gram119_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_2_gram120_run0 := by decide +kernel

private theorem box12133_2_gram120_run : box12133_2_gram119_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_2_gram120_run0 :=
  box12133_2_gram120_run0_eq

private def box12133_2_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram120_run0 0 0 1 10 (86682027774670) false).map Grid.toRows)
private def box12133_2_gram120_left : Option (Grid 12) := box12133_2_gram120_leftRows.map Grid.ofRows
private theorem box12133_2_gram120_left_eq : splitChild? row12133Orientation.signs box12133_2_gram120_run0 0 0 1 10 (86682027774670) false = box12133_2_gram120_left := by decide +kernel

private def box12133_2_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram120_run0 0 0 1 10 (86682027774670) true).map Grid.toRows)
private def box12133_2_gram120_right : Option (Grid 12) := box12133_2_gram120_rightRows.map Grid.ofRows
private theorem box12133_2_gram120_right_eq : splitChild? row12133Orientation.signs box12133_2_gram120_run0 0 0 1 10 (86682027774670) true = box12133_2_gram120_right := by decide +kernel

private theorem box12133_2_gram121_run : box12133_2_gram120_left.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram120_left :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram120_left

private def box12133_2_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram120_left 0 0 1 8 (135742263295922) false).map Grid.toRows)
private def box12133_2_gram121_left : Option (Grid 12) := box12133_2_gram121_leftRows.map Grid.ofRows
private theorem box12133_2_gram121_left_eq : splitChild? row12133Orientation.signs box12133_2_gram120_left 0 0 1 8 (135742263295922) false = box12133_2_gram121_left := by decide +kernel

private def box12133_2_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram120_left 0 0 1 8 (135742263295922) true).map Grid.toRows)
private def box12133_2_gram121_right : Option (Grid 12) := box12133_2_gram121_rightRows.map Grid.ofRows
private theorem box12133_2_gram121_right_eq : splitChild? row12133Orientation.signs box12133_2_gram120_left 0 0 1 8 (135742263295922) true = box12133_2_gram121_right := by decide +kernel

private def box12133_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram121_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031))).map Grid.toRows)
private def box12133_2_gram122_run0 : Option (Grid 12) := box12133_2_gram122_run0Rows.map Grid.ofRows
private theorem box12133_2_gram122_run0_eq : (box12133_2_gram121_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031)) = box12133_2_gram122_run0 := by decide +kernel

private theorem box12133_2_gram122_run : box12133_2_gram121_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031) = box12133_2_gram122_run0 :=
  box12133_2_gram122_run0_eq

private def box12133_2_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram122_run0 0 0 4 8 (35420635768403) false).map Grid.toRows)
private def box12133_2_gram122_left : Option (Grid 12) := box12133_2_gram122_leftRows.map Grid.ofRows
private theorem box12133_2_gram122_left_eq : splitChild? row12133Orientation.signs box12133_2_gram122_run0 0 0 4 8 (35420635768403) false = box12133_2_gram122_left := by decide +kernel

private def box12133_2_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram122_run0 0 0 4 8 (35420635768403) true).map Grid.toRows)
private def box12133_2_gram122_right : Option (Grid 12) := box12133_2_gram122_rightRows.map Grid.ofRows
private theorem box12133_2_gram122_right_eq : splitChild? row12133Orientation.signs box12133_2_gram122_run0 0 0 4 8 (35420635768403) true = box12133_2_gram122_right := by decide +kernel

private def box12133_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram122_left.bind (run row12133Orientation.signs 26 0x2130324042a551a954b8ba8551a4b58050a954b8b3989381a941a041b580421051b8b498b198b09893849184908443814081a841))).map Grid.toRows)
private def box12133_2_gram123_run0 : Option (Grid 12) := box12133_2_gram123_run0Rows.map Grid.ofRows
private theorem box12133_2_gram123_run0_eq : (box12133_2_gram122_left.bind (run row12133Orientation.signs 26 0x2130324042a551a954b8ba8551a4b58050a954b8b3989381a941a041b580421051b8b498b198b09893849184908443814081a841)) = box12133_2_gram123_run0 := by decide +kernel

private theorem box12133_2_gram123_run : box12133_2_gram122_left.bind (run row12133Orientation.signs 26 0x2130324042a551a954b8ba8551a4b58050a954b8b3989381a941a041b580421051b8b498b198b09893849184908443814081a841) = box12133_2_gram123_run0 :=
  box12133_2_gram123_run0_eq

private def box12133_2_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram123_run0 0 0 1 10 (74860611466206) false).map Grid.toRows)
private def box12133_2_gram123_left : Option (Grid 12) := box12133_2_gram123_leftRows.map Grid.ofRows
private theorem box12133_2_gram123_left_eq : splitChild? row12133Orientation.signs box12133_2_gram123_run0 0 0 1 10 (74860611466206) false = box12133_2_gram123_left := by decide +kernel

private def box12133_2_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram123_run0 0 0 1 10 (74860611466206) true).map Grid.toRows)
private def box12133_2_gram123_right : Option (Grid 12) := box12133_2_gram123_rightRows.map Grid.ofRows
private theorem box12133_2_gram123_right_eq : splitChild? row12133Orientation.signs box12133_2_gram123_run0 0 0 1 10 (74860611466206) true = box12133_2_gram123_right := by decide +kernel

private def box12133_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram123_left.bind (run row12133Orientation.signs 32 0xa021a2b021b0ba80b1802130a810b210321021bab098ba85a285a08550b2b052b5a1b2a1a2518240b1302130321021ba50a990b842a5ba85b052b5a1b2a1a251425151a950a954b882a5a095ba85b5a154a1ba81a941a841a041))).map Grid.toRows)
private def box12133_2_gram124_run0 : Option (Grid 12) := box12133_2_gram124_run0Rows.map Grid.ofRows
private theorem box12133_2_gram124_run0_eq : (box12133_2_gram123_left.bind (run row12133Orientation.signs 32 0xa021a2b021b0ba80b1802130a810b210321021bab098ba85a285a08550b2b052b5a1b2a1a2518240b1302130321021ba50a990b842a5ba85b052b5a1b2a1a251425151a950a954b882a5a095ba85b5a154a1ba81a941a841a041)) = box12133_2_gram124_run0 := by decide +kernel

private def box12133_2_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram124_run0.bind (run row12133Orientation.signs 13 0xa021a2b021b0ba80b1802130a810b210321021bab098ba85a285))).map Grid.toRows)
private def box12133_2_gram124_run32 : Option (Grid 12) := box12133_2_gram124_run32Rows.map Grid.ofRows
private theorem box12133_2_gram124_run32_eq : (box12133_2_gram124_run0.bind (run row12133Orientation.signs 13 0xa021a2b021b0ba80b1802130a810b210321021bab098ba85a285)) = box12133_2_gram124_run32 := by decide +kernel

private theorem box12133_2_gram124_run : box12133_2_gram123_left.bind (run row12133Orientation.signs 45 0xa021a2b021b0ba80b1802130a810b210321021bab098ba85a285a08550b2b052b5a1b2a1a2518240b1302130321021ba50a990b842a5ba85b052b5a1b2a1a251425151a950a954b882a5a095ba85b5a154a1ba81a941a841a041) = box12133_2_gram124_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0xa021a2b021b0ba80b1802130a810b210321021bab098ba85a285a08550b2b052b5a1b2a1a2518240b1302130321021ba50a990b842a5ba85b052b5a1b2a1a251425151a950a954b882a5a095ba85b5a154a1ba81a941a841a041 box12133_2_gram124_run0_eq (box12133_2_gram124_run32_eq)

def box12133_2_gram124 : Tree 12 := .close 45 0xa021a2b021b0ba80b1802130a810b210321021bab098ba85a285a08550b2b052b5a1b2a1a2518240b1302130321021ba50a990b842a5ba85b052b5a1b2a1a251425151a950a954b882a5a095ba85b5a154a1ba81a941a841a041
private theorem box12133_2_gram124_checked : box12133_2_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram123_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram124_run (by decide +kernel)

private def box12133_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram123_right.bind (run row12133Orientation.signs 14 0x10b3b052b5a1b2a1a25151a950a9a095ba85b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_2_gram125_run0 : Option (Grid 12) := box12133_2_gram125_run0Rows.map Grid.ofRows
private theorem box12133_2_gram125_run0_eq : (box12133_2_gram123_right.bind (run row12133Orientation.signs 14 0x10b3b052b5a1b2a1a25151a950a9a095ba85b5a1ba81a941a841a041)) = box12133_2_gram125_run0 := by decide +kernel

private theorem box12133_2_gram125_run : box12133_2_gram123_right.bind (run row12133Orientation.signs 14 0x10b3b052b5a1b2a1a25151a950a9a095ba85b5a1ba81a941a841a041) = box12133_2_gram125_run0 :=
  box12133_2_gram125_run0_eq

def box12133_2_gram125 : Tree 12 := .close 14 0x10b3b052b5a1b2a1a25151a950a9a095ba85b5a1ba81a941a841a041
private theorem box12133_2_gram125_checked : box12133_2_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram123_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram125_run (by decide +kernel)

def box12133_2_gram123 : Tree 12 := .split 26 0x2130324042a551a954b8ba8551a4b58050a954b8b3989381a941a041b580421051b8b498b198b09893849184908443814081a841 1 10 (74860611466206) box12133_2_gram124 box12133_2_gram125
private theorem box12133_2_gram123_checked : box12133_2_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram122_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram123_run box12133_2_gram123_left_eq box12133_2_gram123_right_eq box12133_2_gram124_checked box12133_2_gram125_checked

private def box12133_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram122_right.bind (run row12133Orientation.signs 32 0xb2a1a251ba212130321021baba8551a4b5a1a251ba41a84051a954b8ba8551a4b1845183a941a041b58054b8b4985398b098938491849084ba814381a0814081a841))).map Grid.toRows)
private def box12133_2_gram126_run0 : Option (Grid 12) := box12133_2_gram126_run0Rows.map Grid.ofRows
private theorem box12133_2_gram126_run0_eq : (box12133_2_gram122_right.bind (run row12133Orientation.signs 32 0xb2a1a251ba212130321021baba8551a4b5a1a251ba41a84051a954b8ba8551a4b1845183a941a041b58054b8b4985398b098938491849084ba814381a0814081a841)) = box12133_2_gram126_run0 := by decide +kernel

private def box12133_2_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram126_run0.bind (run row12133Orientation.signs 1 0xb2a1))).map Grid.toRows)
private def box12133_2_gram126_run32 : Option (Grid 12) := box12133_2_gram126_run32Rows.map Grid.ofRows
private theorem box12133_2_gram126_run32_eq : (box12133_2_gram126_run0.bind (run row12133Orientation.signs 1 0xb2a1)) = box12133_2_gram126_run32 := by decide +kernel

private theorem box12133_2_gram126_run : box12133_2_gram122_right.bind (run row12133Orientation.signs 33 0xb2a1a251ba212130321021baba8551a4b5a1a251ba41a84051a954b8ba8551a4b1845183a941a041b58054b8b4985398b098938491849084ba814381a0814081a841) = box12133_2_gram126_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb2a1a251ba212130321021baba8551a4b5a1a251ba41a84051a954b8ba8551a4b1845183a941a041b58054b8b4985398b098938491849084ba814381a0814081a841 box12133_2_gram126_run0_eq (box12133_2_gram126_run32_eq)

def box12133_2_gram126 : Tree 12 := .close 33 0xb2a1a251ba212130321021baba8551a4b5a1a251ba41a84051a954b8ba8551a4b1845183a941a041b58054b8b4985398b098938491849084ba814381a0814081a841
private theorem box12133_2_gram126_checked : box12133_2_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram122_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram126_run (by decide +kernel)

def box12133_2_gram122 : Tree 12 := .split 10 0xb580b098509890819031b1989384938143818031 4 8 (35420635768403) box12133_2_gram123 box12133_2_gram126
private theorem box12133_2_gram122_checked : box12133_2_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram121_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram122_run box12133_2_gram122_left_eq box12133_2_gram122_right_eq box12133_2_gram123_checked box12133_2_gram126_checked

private def box12133_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram121_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918493818031))).map Grid.toRows)
private def box12133_2_gram127_run0 : Option (Grid 12) := box12133_2_gram127_run0Rows.map Grid.ofRows
private theorem box12133_2_gram127_run0_eq : (box12133_2_gram121_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918493818031)) = box12133_2_gram127_run0 := by decide +kernel

private theorem box12133_2_gram127_run : box12133_2_gram121_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918493818031) = box12133_2_gram127_run0 :=
  box12133_2_gram127_run0_eq

private def box12133_2_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram127_run0 0 0 4 8 (35420635768403) false).map Grid.toRows)
private def box12133_2_gram127_left : Option (Grid 12) := box12133_2_gram127_leftRows.map Grid.ofRows
private theorem box12133_2_gram127_left_eq : splitChild? row12133Orientation.signs box12133_2_gram127_run0 0 0 4 8 (35420635768403) false = box12133_2_gram127_left := by decide +kernel

private def box12133_2_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram127_run0 0 0 4 8 (35420635768403) true).map Grid.toRows)
private def box12133_2_gram127_right : Option (Grid 12) := box12133_2_gram127_rightRows.map Grid.ofRows
private theorem box12133_2_gram127_right_eq : splitChild? row12133Orientation.signs box12133_2_gram127_run0 0 0 4 8 (35420635768403) true = box12133_2_gram127_right := by decide +kernel

private def box12133_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram127_left.bind (run row12133Orientation.signs 28 0xb052b2a1b581a251ba4151a950a9b0985098ba85b5a1b481ba41a941a041903151b8b498b198ba8551a4938491845483ba8143814081a841))).map Grid.toRows)
private def box12133_2_gram128_run0 : Option (Grid 12) := box12133_2_gram128_run0Rows.map Grid.ofRows
private theorem box12133_2_gram128_run0_eq : (box12133_2_gram127_left.bind (run row12133Orientation.signs 28 0xb052b2a1b581a251ba4151a950a9b0985098ba85b5a1b481ba41a941a041903151b8b498b198ba8551a4938491845483ba8143814081a841)) = box12133_2_gram128_run0 := by decide +kernel

private theorem box12133_2_gram128_run : box12133_2_gram127_left.bind (run row12133Orientation.signs 28 0xb052b2a1b581a251ba4151a950a9b0985098ba85b5a1b481ba41a941a041903151b8b498b198ba8551a4938491845483ba8143814081a841) = box12133_2_gram128_run0 :=
  box12133_2_gram128_run0_eq

def box12133_2_gram128 : Tree 12 := .close 28 0xb052b2a1b581a251ba4151a950a9b0985098ba85b5a1b481ba41a941a041903151b8b498b198ba8551a4938491845483ba8143814081a841
private theorem box12133_2_gram128_checked : box12133_2_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram127_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram128_run (by decide +kernel)

private def box12133_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram127_right.bind (run row12133Orientation.signs 24 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841))).map Grid.toRows)
private def box12133_2_gram129_run0 : Option (Grid 12) := box12133_2_gram129_run0Rows.map Grid.ofRows
private theorem box12133_2_gram129_run0_eq : (box12133_2_gram127_right.bind (run row12133Orientation.signs 24 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841)) = box12133_2_gram129_run0 := by decide +kernel

private theorem box12133_2_gram129_run : box12133_2_gram127_right.bind (run row12133Orientation.signs 24 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841) = box12133_2_gram129_run0 :=
  box12133_2_gram129_run0_eq

def box12133_2_gram129 : Tree 12 := .close 24 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841
private theorem box12133_2_gram129_checked : box12133_2_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram127_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram129_run (by decide +kernel)

def box12133_2_gram127 : Tree 12 := .split 11 0xb5805398b098938190819031b1989384918493818031 4 8 (35420635768403) box12133_2_gram128 box12133_2_gram129
private theorem box12133_2_gram127_checked : box12133_2_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram121_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram127_run box12133_2_gram127_left_eq box12133_2_gram127_right_eq box12133_2_gram128_checked box12133_2_gram129_checked

def box12133_2_gram121 : Tree 12 := .split 0 0x0 1 8 (135742263295922) box12133_2_gram122 box12133_2_gram127
private theorem box12133_2_gram121_checked : box12133_2_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram120_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram121_run box12133_2_gram121_left_eq box12133_2_gram121_right_eq box12133_2_gram122_checked box12133_2_gram127_checked

private theorem box12133_2_gram130_run : box12133_2_gram120_right.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram120_right :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram120_right

private def box12133_2_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram120_right 0 0 1 8 (135742263295922) false).map Grid.toRows)
private def box12133_2_gram130_left : Option (Grid 12) := box12133_2_gram130_leftRows.map Grid.ofRows
private theorem box12133_2_gram130_left_eq : splitChild? row12133Orientation.signs box12133_2_gram120_right 0 0 1 8 (135742263295922) false = box12133_2_gram130_left := by decide +kernel

private def box12133_2_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram120_right 0 0 1 8 (135742263295922) true).map Grid.toRows)
private def box12133_2_gram130_right : Option (Grid 12) := box12133_2_gram130_rightRows.map Grid.ofRows
private theorem box12133_2_gram130_right_eq : splitChild? row12133Orientation.signs box12133_2_gram120_right 0 0 1 8 (135742263295922) true = box12133_2_gram130_right := by decide +kernel

private def box12133_2_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram130_left.bind (run row12133Orientation.signs 12 0xb580b09850989081a0419031b19893849381438140818031))).map Grid.toRows)
private def box12133_2_gram131_run0 : Option (Grid 12) := box12133_2_gram131_run0Rows.map Grid.ofRows
private theorem box12133_2_gram131_run0_eq : (box12133_2_gram130_left.bind (run row12133Orientation.signs 12 0xb580b09850989081a0419031b19893849381438140818031)) = box12133_2_gram131_run0 := by decide +kernel

private theorem box12133_2_gram131_run : box12133_2_gram130_left.bind (run row12133Orientation.signs 12 0xb580b09850989081a0419031b19893849381438140818031) = box12133_2_gram131_run0 :=
  box12133_2_gram131_run0_eq

private def box12133_2_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram131_run0 0 0 4 8 (35420635768403) false).map Grid.toRows)
private def box12133_2_gram131_left : Option (Grid 12) := box12133_2_gram131_leftRows.map Grid.ofRows
private theorem box12133_2_gram131_left_eq : splitChild? row12133Orientation.signs box12133_2_gram131_run0 0 0 4 8 (35420635768403) false = box12133_2_gram131_left := by decide +kernel

private def box12133_2_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram131_run0 0 0 4 8 (35420635768403) true).map Grid.toRows)
private def box12133_2_gram131_right : Option (Grid 12) := box12133_2_gram131_rightRows.map Grid.ofRows
private theorem box12133_2_gram131_right_eq : splitChild? row12133Orientation.signs box12133_2_gram131_run0 0 0 4 8 (35420635768403) true = box12133_2_gram131_right := by decide +kernel

private def box12133_2_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram131_left.bind (run row12133Orientation.signs 26 0xb052b2a1ba81b5815081a25151b8b19881a521a5ba8551a454b8b58151a951a4a94151b8b4985498b198b098918490844081a841))).map Grid.toRows)
private def box12133_2_gram132_run0 : Option (Grid 12) := box12133_2_gram132_run0Rows.map Grid.ofRows
private theorem box12133_2_gram132_run0_eq : (box12133_2_gram131_left.bind (run row12133Orientation.signs 26 0xb052b2a1ba81b5815081a25151b8b19881a521a5ba8551a454b8b58151a951a4a94151b8b4985498b198b098918490844081a841)) = box12133_2_gram132_run0 := by decide +kernel

private theorem box12133_2_gram132_run : box12133_2_gram131_left.bind (run row12133Orientation.signs 26 0xb052b2a1ba81b5815081a25151b8b19881a521a5ba8551a454b8b58151a951a4a94151b8b4985498b198b098918490844081a841) = box12133_2_gram132_run0 :=
  box12133_2_gram132_run0_eq

def box12133_2_gram132 : Tree 12 := .close 26 0xb052b2a1ba81b5815081a25151b8b19881a521a5ba8551a454b8b58151a951a4a94151b8b4985498b198b098918490844081a841
private theorem box12133_2_gram132_checked : box12133_2_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram131_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram132_run (by decide +kernel)

private def box12133_2_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram131_right.bind (run row12133Orientation.signs 32 0x841080b990b840b880b4908440b3b052b5a1b2a15081a251ba4151a9ba8551a4b384b1845183a941b580a84054b8b4985398b0985098938491849084ba814381a0814081a841))).map Grid.toRows)
private def box12133_2_gram133_run0 : Option (Grid 12) := box12133_2_gram133_run0Rows.map Grid.ofRows
private theorem box12133_2_gram133_run0_eq : (box12133_2_gram131_right.bind (run row12133Orientation.signs 32 0x841080b990b840b880b4908440b3b052b5a1b2a15081a251ba4151a9ba8551a4b384b1845183a941b580a84054b8b4985398b0985098938491849084ba814381a0814081a841)) = box12133_2_gram133_run0 := by decide +kernel

private def box12133_2_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram133_run0.bind (run row12133Orientation.signs 3 0x841080b990b8))).map Grid.toRows)
private def box12133_2_gram133_run32 : Option (Grid 12) := box12133_2_gram133_run32Rows.map Grid.ofRows
private theorem box12133_2_gram133_run32_eq : (box12133_2_gram133_run0.bind (run row12133Orientation.signs 3 0x841080b990b8)) = box12133_2_gram133_run32 := by decide +kernel

private theorem box12133_2_gram133_run : box12133_2_gram131_right.bind (run row12133Orientation.signs 35 0x841080b990b840b880b4908440b3b052b5a1b2a15081a251ba4151a9ba8551a4b384b1845183a941b580a84054b8b4985398b0985098938491849084ba814381a0814081a841) = box12133_2_gram133_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x841080b990b840b880b4908440b3b052b5a1b2a15081a251ba4151a9ba8551a4b384b1845183a941b580a84054b8b4985398b0985098938491849084ba814381a0814081a841 box12133_2_gram133_run0_eq (box12133_2_gram133_run32_eq)

def box12133_2_gram133 : Tree 12 := .close 35 0x841080b990b840b880b4908440b3b052b5a1b2a15081a251ba4151a9ba8551a4b384b1845183a941b580a84054b8b4985398b0985098938491849084ba814381a0814081a841
private theorem box12133_2_gram133_checked : box12133_2_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram131_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram133_run (by decide +kernel)

def box12133_2_gram131 : Tree 12 := .split 12 0xb580b09850989081a0419031b19893849381438140818031 4 8 (35420635768403) box12133_2_gram132 box12133_2_gram133
private theorem box12133_2_gram131_checked : box12133_2_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram130_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram131_run box12133_2_gram131_left_eq box12133_2_gram131_right_eq box12133_2_gram132_checked box12133_2_gram133_checked

private def box12133_2_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram130_right.bind (run row12133Orientation.signs 12 0xb5805398b09893819081a9419031b1989384918443818031))).map Grid.toRows)
private def box12133_2_gram134_run0 : Option (Grid 12) := box12133_2_gram134_run0Rows.map Grid.ofRows
private theorem box12133_2_gram134_run0_eq : (box12133_2_gram130_right.bind (run row12133Orientation.signs 12 0xb5805398b09893819081a9419031b1989384918443818031)) = box12133_2_gram134_run0 := by decide +kernel

private theorem box12133_2_gram134_run : box12133_2_gram130_right.bind (run row12133Orientation.signs 12 0xb5805398b09893819081a9419031b1989384918443818031) = box12133_2_gram134_run0 :=
  box12133_2_gram134_run0_eq

private def box12133_2_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram134_run0 0 0 4 8 (35420635768403) false).map Grid.toRows)
private def box12133_2_gram134_left : Option (Grid 12) := box12133_2_gram134_leftRows.map Grid.ofRows
private theorem box12133_2_gram134_left_eq : splitChild? row12133Orientation.signs box12133_2_gram134_run0 0 0 4 8 (35420635768403) false = box12133_2_gram134_left := by decide +kernel

private def box12133_2_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram134_run0 0 0 4 8 (35420635768403) true).map Grid.toRows)
private def box12133_2_gram134_right : Option (Grid 12) := box12133_2_gram134_rightRows.map Grid.ofRows
private theorem box12133_2_gram134_right_eq : splitChild? row12133Orientation.signs box12133_2_gram134_run0 0 0 4 8 (35420635768403) true = box12133_2_gram134_right := by decide +kernel

private def box12133_2_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram134_left.bind (run row12133Orientation.signs 23 0x312021ba32b5ba85b584538454a1b2a1b581b4815381a251ba4151a951b8b498b198ba8551a491845483ba81a841))).map Grid.toRows)
private def box12133_2_gram135_run0 : Option (Grid 12) := box12133_2_gram135_run0Rows.map Grid.ofRows
private theorem box12133_2_gram135_run0_eq : (box12133_2_gram134_left.bind (run row12133Orientation.signs 23 0x312021ba32b5ba85b584538454a1b2a1b581b4815381a251ba4151a951b8b498b198ba8551a491845483ba81a841)) = box12133_2_gram135_run0 := by decide +kernel

private theorem box12133_2_gram135_run : box12133_2_gram134_left.bind (run row12133Orientation.signs 23 0x312021ba32b5ba85b584538454a1b2a1b581b4815381a251ba4151a951b8b498b198ba8551a491845483ba81a841) = box12133_2_gram135_run0 :=
  box12133_2_gram135_run0_eq

def box12133_2_gram135 : Tree 12 := .close 23 0x312021ba32b5ba85b584538454a1b2a1b581b4815381a251ba4151a951b8b498b198ba8551a491845483ba81a841
private theorem box12133_2_gram135_checked : box12133_2_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram134_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram135_run (by decide +kernel)

private def box12133_2_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram134_right.bind (run row12133Orientation.signs 29 0xb052b5a1b2a150a1a251ba4151a9b19891a5ba8551a4b184b0845183a941a041b58054b8b4985398b0985098938491849084ba8143814081a841))).map Grid.toRows)
private def box12133_2_gram136_run0 : Option (Grid 12) := box12133_2_gram136_run0Rows.map Grid.ofRows
private theorem box12133_2_gram136_run0_eq : (box12133_2_gram134_right.bind (run row12133Orientation.signs 29 0xb052b5a1b2a150a1a251ba4151a9b19891a5ba8551a4b184b0845183a941a041b58054b8b4985398b0985098938491849084ba8143814081a841)) = box12133_2_gram136_run0 := by decide +kernel

private theorem box12133_2_gram136_run : box12133_2_gram134_right.bind (run row12133Orientation.signs 29 0xb052b5a1b2a150a1a251ba4151a9b19891a5ba8551a4b184b0845183a941a041b58054b8b4985398b0985098938491849084ba8143814081a841) = box12133_2_gram136_run0 :=
  box12133_2_gram136_run0_eq

def box12133_2_gram136 : Tree 12 := .close 29 0xb052b5a1b2a150a1a251ba4151a9b19891a5ba8551a4b184b0845183a941a041b58054b8b4985398b0985098938491849084ba8143814081a841
private theorem box12133_2_gram136_checked : box12133_2_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram134_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram136_run (by decide +kernel)

def box12133_2_gram134 : Tree 12 := .split 12 0xb5805398b09893819081a9419031b1989384918443818031 4 8 (35420635768403) box12133_2_gram135 box12133_2_gram136
private theorem box12133_2_gram134_checked : box12133_2_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram130_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram134_run box12133_2_gram134_left_eq box12133_2_gram134_right_eq box12133_2_gram135_checked box12133_2_gram136_checked

def box12133_2_gram130 : Tree 12 := .split 0 0x0 1 8 (135742263295922) box12133_2_gram131 box12133_2_gram134
private theorem box12133_2_gram130_checked : box12133_2_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram120_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram130_run box12133_2_gram130_left_eq box12133_2_gram130_right_eq box12133_2_gram131_checked box12133_2_gram134_checked

def box12133_2_gram120 : Tree 12 := .split 1 0x9184 1 10 (86682027774670) box12133_2_gram121 box12133_2_gram130
private theorem box12133_2_gram120_checked : box12133_2_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram119_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram120_run box12133_2_gram120_left_eq box12133_2_gram120_right_eq box12133_2_gram121_checked box12133_2_gram130_checked

private def box12133_2_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram119_right.bind (run row12133Orientation.signs 2 0xb4984081))).map Grid.toRows)
private def box12133_2_gram137_run0 : Option (Grid 12) := box12133_2_gram137_run0Rows.map Grid.ofRows
private theorem box12133_2_gram137_run0_eq : (box12133_2_gram119_right.bind (run row12133Orientation.signs 2 0xb4984081)) = box12133_2_gram137_run0 := by decide +kernel

private theorem box12133_2_gram137_run : box12133_2_gram119_right.bind (run row12133Orientation.signs 2 0xb4984081) = box12133_2_gram137_run0 :=
  box12133_2_gram137_run0_eq

private def box12133_2_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram137_run0 0 0 1 10 (86682027774670) false).map Grid.toRows)
private def box12133_2_gram137_left : Option (Grid 12) := box12133_2_gram137_leftRows.map Grid.ofRows
private theorem box12133_2_gram137_left_eq : splitChild? row12133Orientation.signs box12133_2_gram137_run0 0 0 1 10 (86682027774670) false = box12133_2_gram137_left := by decide +kernel

private def box12133_2_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram137_run0 0 0 1 10 (86682027774670) true).map Grid.toRows)
private def box12133_2_gram137_right : Option (Grid 12) := box12133_2_gram137_rightRows.map Grid.ofRows
private theorem box12133_2_gram137_right_eq : splitChild? row12133Orientation.signs box12133_2_gram137_run0 0 0 1 10 (86682027774670) true = box12133_2_gram137_right := by decide +kernel

private def box12133_2_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram137_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_2_gram138_run0 : Option (Grid 12) := box12133_2_gram138_run0Rows.map Grid.ofRows
private theorem box12133_2_gram138_run0_eq : (box12133_2_gram137_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_2_gram138_run0 := by decide +kernel

private theorem box12133_2_gram138_run : box12133_2_gram137_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_2_gram138_run0 :=
  box12133_2_gram138_run0_eq

private def box12133_2_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram138_run0 0 0 1 8 (135742263295922) false).map Grid.toRows)
private def box12133_2_gram138_left : Option (Grid 12) := box12133_2_gram138_leftRows.map Grid.ofRows
private theorem box12133_2_gram138_left_eq : splitChild? row12133Orientation.signs box12133_2_gram138_run0 0 0 1 8 (135742263295922) false = box12133_2_gram138_left := by decide +kernel

private def box12133_2_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram138_run0 0 0 1 8 (135742263295922) true).map Grid.toRows)
private def box12133_2_gram138_right : Option (Grid 12) := box12133_2_gram138_rightRows.map Grid.ofRows
private theorem box12133_2_gram138_right_eq : splitChild? row12133Orientation.signs box12133_2_gram138_run0 0 0 1 8 (135742263295922) true = box12133_2_gram138_right := by decide +kernel

private def box12133_2_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram138_left.bind (run row12133Orientation.signs 32 0x21b02130b120b210321021b772b6b062b7a1b27172b6ba85b7a1b5a1ba71b271519872b6ba8551a4b7a1a84054b8ba8560b3b243ba41a041b731b580a8404210b198ba84b3849184b08443814081a8418031))).map Grid.toRows)
private def box12133_2_gram139_run0 : Option (Grid 12) := box12133_2_gram139_run0Rows.map Grid.ofRows
private theorem box12133_2_gram139_run0_eq : (box12133_2_gram138_left.bind (run row12133Orientation.signs 32 0x21b02130b120b210321021b772b6b062b7a1b27172b6ba85b7a1b5a1ba71b271519872b6ba8551a4b7a1a84054b8ba8560b3b243ba41a041b731b580a8404210b198ba84b3849184b08443814081a8418031)) = box12133_2_gram139_run0 := by decide +kernel

private def box12133_2_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram139_run0.bind (run row12133Orientation.signs 9 0x21b02130b120b210321021b772b6b062b7a1))).map Grid.toRows)
private def box12133_2_gram139_run32 : Option (Grid 12) := box12133_2_gram139_run32Rows.map Grid.ofRows
private theorem box12133_2_gram139_run32_eq : (box12133_2_gram139_run0.bind (run row12133Orientation.signs 9 0x21b02130b120b210321021b772b6b062b7a1)) = box12133_2_gram139_run32 := by decide +kernel

private theorem box12133_2_gram139_run : box12133_2_gram138_left.bind (run row12133Orientation.signs 41 0x21b02130b120b210321021b772b6b062b7a1b27172b6ba85b7a1b5a1ba71b271519872b6ba8551a4b7a1a84054b8ba8560b3b243ba41a041b731b580a8404210b198ba84b3849184b08443814081a8418031) = box12133_2_gram139_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0x21b02130b120b210321021b772b6b062b7a1b27172b6ba85b7a1b5a1ba71b271519872b6ba8551a4b7a1a84054b8ba8560b3b243ba41a041b731b580a8404210b198ba84b3849184b08443814081a8418031 box12133_2_gram139_run0_eq (box12133_2_gram139_run32_eq)

def box12133_2_gram139 : Tree 12 := .close 41 0x21b02130b120b210321021b772b6b062b7a1b27172b6ba85b7a1b5a1ba71b271519872b6ba8551a4b7a1a84054b8ba8560b3b243ba41a041b731b580a8404210b198ba84b3849184b08443814081a8418031
private theorem box12133_2_gram139_checked : box12133_2_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram138_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram139_run (by decide +kernel)

private def box12133_2_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram138_right.bind (run row12133Orientation.signs 32 0xb43242a1a25142512130321021baba8551a4b5a154a1a25154b851a4b5a154b8ba85b5a151a454b8ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_2_gram140_run0 : Option (Grid 12) := box12133_2_gram140_run0Rows.map Grid.ofRows
private theorem box12133_2_gram140_run0_eq : (box12133_2_gram138_right.bind (run row12133Orientation.signs 32 0xb43242a1a25142512130321021baba8551a4b5a154a1a25154b851a4b5a154b8ba85b5a151a454b8ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031)) = box12133_2_gram140_run0 := by decide +kernel

private def box12133_2_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram140_run0.bind (run row12133Orientation.signs 4 0xb43242a1a2514251))).map Grid.toRows)
private def box12133_2_gram140_run32 : Option (Grid 12) := box12133_2_gram140_run32Rows.map Grid.ofRows
private theorem box12133_2_gram140_run32_eq : (box12133_2_gram140_run0.bind (run row12133Orientation.signs 4 0xb43242a1a2514251)) = box12133_2_gram140_run32 := by decide +kernel

private theorem box12133_2_gram140_run : box12133_2_gram138_right.bind (run row12133Orientation.signs 36 0xb43242a1a25142512130321021baba8551a4b5a154a1a25154b851a4b5a154b8ba85b5a151a454b8ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031) = box12133_2_gram140_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xb43242a1a25142512130321021baba8551a4b5a154a1a25154b851a4b5a154b8ba85b5a151a454b8ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031 box12133_2_gram140_run0_eq (box12133_2_gram140_run32_eq)

def box12133_2_gram140 : Tree 12 := .close 36 0xb43242a1a25142512130321021baba8551a4b5a154a1a25154b851a4b5a154b8ba85b5a151a454b8ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031
private theorem box12133_2_gram140_checked : box12133_2_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram138_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram140_run (by decide +kernel)

def box12133_2_gram138 : Tree 12 := .split 2 0x42a1a041 1 8 (135742263295922) box12133_2_gram139 box12133_2_gram140
private theorem box12133_2_gram138_checked : box12133_2_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram137_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram138_run box12133_2_gram138_left_eq box12133_2_gram138_right_eq box12133_2_gram139_checked box12133_2_gram140_checked

private theorem box12133_2_gram141_run : box12133_2_gram137_right.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram137_right :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram137_right

private def box12133_2_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram137_right 0 0 1 8 (135742263295922) false).map Grid.toRows)
private def box12133_2_gram141_left : Option (Grid 12) := box12133_2_gram141_leftRows.map Grid.ofRows
private theorem box12133_2_gram141_left_eq : splitChild? row12133Orientation.signs box12133_2_gram137_right 0 0 1 8 (135742263295922) false = box12133_2_gram141_left := by decide +kernel

private def box12133_2_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram137_right 0 0 1 8 (135742263295922) true).map Grid.toRows)
private def box12133_2_gram141_right : Option (Grid 12) := box12133_2_gram141_rightRows.map Grid.ofRows
private theorem box12133_2_gram141_right_eq : splitChild? row12133Orientation.signs box12133_2_gram137_right 0 0 1 8 (135742263295922) true = box12133_2_gram141_right := by decide +kernel

private def box12133_2_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram141_left.bind (run row12133Orientation.signs 32 0xb731b72121b0b19872b69185b1a451a471b3b062b7a1b271b73154b8ba85b1a4b5a1b2a1a251ba41ba8551a4a84054b860b3a041b580b1985198ba849184b0844081a8418031))).map Grid.toRows)
private def box12133_2_gram142_run0 : Option (Grid 12) := box12133_2_gram142_run0Rows.map Grid.ofRows
private theorem box12133_2_gram142_run0_eq : (box12133_2_gram141_left.bind (run row12133Orientation.signs 32 0xb731b72121b0b19872b69185b1a451a471b3b062b7a1b271b73154b8ba85b1a4b5a1b2a1a251ba41ba8551a4a84054b860b3a041b580b1985198ba849184b0844081a8418031)) = box12133_2_gram142_run0 := by decide +kernel

private def box12133_2_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram142_run0.bind (run row12133Orientation.signs 3 0xb731b72121b0))).map Grid.toRows)
private def box12133_2_gram142_run32 : Option (Grid 12) := box12133_2_gram142_run32Rows.map Grid.ofRows
private theorem box12133_2_gram142_run32_eq : (box12133_2_gram142_run0.bind (run row12133Orientation.signs 3 0xb731b72121b0)) = box12133_2_gram142_run32 := by decide +kernel

private theorem box12133_2_gram142_run : box12133_2_gram141_left.bind (run row12133Orientation.signs 35 0xb731b72121b0b19872b69185b1a451a471b3b062b7a1b271b73154b8ba85b1a4b5a1b2a1a251ba41ba8551a4a84054b860b3a041b580b1985198ba849184b0844081a8418031) = box12133_2_gram142_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb731b72121b0b19872b69185b1a451a471b3b062b7a1b271b73154b8ba85b1a4b5a1b2a1a251ba41ba8551a4a84054b860b3a041b580b1985198ba849184b0844081a8418031 box12133_2_gram142_run0_eq (box12133_2_gram142_run32_eq)

def box12133_2_gram142 : Tree 12 := .close 35 0xb731b72121b0b19872b69185b1a451a471b3b062b7a1b271b73154b8ba85b1a4b5a1b2a1a251ba41ba8551a4a84054b860b3a041b580b1985198ba849184b0844081a8418031
private theorem box12133_2_gram142_checked : box12133_2_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram141_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram142_run (by decide +kernel)

private def box12133_2_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram141_right.bind (run row12133Orientation.signs 18 0x108551a454b8b5a1ba41b1a451a454b8ba855183b580b198ba849184b0844081a8418031))).map Grid.toRows)
private def box12133_2_gram143_run0 : Option (Grid 12) := box12133_2_gram143_run0Rows.map Grid.ofRows
private theorem box12133_2_gram143_run0_eq : (box12133_2_gram141_right.bind (run row12133Orientation.signs 18 0x108551a454b8b5a1ba41b1a451a454b8ba855183b580b198ba849184b0844081a8418031)) = box12133_2_gram143_run0 := by decide +kernel

private theorem box12133_2_gram143_run : box12133_2_gram141_right.bind (run row12133Orientation.signs 18 0x108551a454b8b5a1ba41b1a451a454b8ba855183b580b198ba849184b0844081a8418031) = box12133_2_gram143_run0 :=
  box12133_2_gram143_run0_eq

def box12133_2_gram143 : Tree 12 := .close 18 0x108551a454b8b5a1ba41b1a451a454b8ba855183b580b198ba849184b0844081a8418031
private theorem box12133_2_gram143_checked : box12133_2_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram141_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram143_run (by decide +kernel)

def box12133_2_gram141 : Tree 12 := .split 0 0x0 1 8 (135742263295922) box12133_2_gram142 box12133_2_gram143
private theorem box12133_2_gram141_checked : box12133_2_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram137_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram141_run box12133_2_gram141_left_eq box12133_2_gram141_right_eq box12133_2_gram142_checked box12133_2_gram143_checked

def box12133_2_gram137 : Tree 12 := .split 2 0xb4984081 1 10 (86682027774670) box12133_2_gram138 box12133_2_gram141
private theorem box12133_2_gram137_checked : box12133_2_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram119_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram137_run box12133_2_gram137_left_eq box12133_2_gram137_right_eq box12133_2_gram138_checked box12133_2_gram141_checked

def box12133_2_gram119 : Tree 12 := .split 0 0x0 4 8 (55087741612920) box12133_2_gram120 box12133_2_gram137
private theorem box12133_2_gram119_checked : box12133_2_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram118_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram119_run box12133_2_gram119_left_eq box12133_2_gram119_right_eq box12133_2_gram120_checked box12133_2_gram137_checked

private def box12133_2_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram118_right.bind (run row12133Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box12133_2_gram144_run0 : Option (Grid 12) := box12133_2_gram144_run0Rows.map Grid.ofRows
private theorem box12133_2_gram144_run0_eq : (box12133_2_gram118_right.bind (run row12133Orientation.signs 2 0x84318031)) = box12133_2_gram144_run0 := by decide +kernel

private theorem box12133_2_gram144_run : box12133_2_gram118_right.bind (run row12133Orientation.signs 2 0x84318031) = box12133_2_gram144_run0 :=
  box12133_2_gram144_run0_eq

private def box12133_2_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram144_run0 0 0 4 8 (59782747630889) false).map Grid.toRows)
private def box12133_2_gram144_left : Option (Grid 12) := box12133_2_gram144_leftRows.map Grid.ofRows
private theorem box12133_2_gram144_left_eq : splitChild? row12133Orientation.signs box12133_2_gram144_run0 0 0 4 8 (59782747630889) false = box12133_2_gram144_left := by decide +kernel

private def box12133_2_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram144_run0 0 0 4 8 (59782747630889) true).map Grid.toRows)
private def box12133_2_gram144_right : Option (Grid 12) := box12133_2_gram144_rightRows.map Grid.ofRows
private theorem box12133_2_gram144_right_eq : splitChild? row12133Orientation.signs box12133_2_gram144_run0 0 0 4 8 (59782747630889) true = box12133_2_gram144_right := by decide +kernel

private def box12133_2_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram144_left.bind (run row12133Orientation.signs 15 0x51a454b8b580b0845183803140315398814393814381b498918481434381))).map Grid.toRows)
private def box12133_2_gram145_run0 : Option (Grid 12) := box12133_2_gram145_run0Rows.map Grid.ofRows
private theorem box12133_2_gram145_run0_eq : (box12133_2_gram144_left.bind (run row12133Orientation.signs 15 0x51a454b8b580b0845183803140315398814393814381b498918481434381)) = box12133_2_gram145_run0 := by decide +kernel

private theorem box12133_2_gram145_run : box12133_2_gram144_left.bind (run row12133Orientation.signs 15 0x51a454b8b580b0845183803140315398814393814381b498918481434381) = box12133_2_gram145_run0 :=
  box12133_2_gram145_run0_eq

private def box12133_2_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram145_run0 0 0 1 10 (86682027774670) false).map Grid.toRows)
private def box12133_2_gram145_left : Option (Grid 12) := box12133_2_gram145_leftRows.map Grid.ofRows
private theorem box12133_2_gram145_left_eq : splitChild? row12133Orientation.signs box12133_2_gram145_run0 0 0 1 10 (86682027774670) false = box12133_2_gram145_left := by decide +kernel

private def box12133_2_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram145_run0 0 0 1 10 (86682027774670) true).map Grid.toRows)
private def box12133_2_gram145_right : Option (Grid 12) := box12133_2_gram145_rightRows.map Grid.ofRows
private theorem box12133_2_gram145_right_eq : splitChild? row12133Orientation.signs box12133_2_gram145_run0 0 0 1 10 (86682027774670) true = box12133_2_gram145_right := by decide +kernel

private def box12133_2_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram145_left.bind (run row12133Orientation.signs 6 0x1085519454a1548151a9a941))).map Grid.toRows)
private def box12133_2_gram146_run0 : Option (Grid 12) := box12133_2_gram146_run0Rows.map Grid.ofRows
private theorem box12133_2_gram146_run0_eq : (box12133_2_gram145_left.bind (run row12133Orientation.signs 6 0x1085519454a1548151a9a941)) = box12133_2_gram146_run0 := by decide +kernel

private theorem box12133_2_gram146_run : box12133_2_gram145_left.bind (run row12133Orientation.signs 6 0x1085519454a1548151a9a941) = box12133_2_gram146_run0 :=
  box12133_2_gram146_run0_eq

def box12133_2_gram146 : Tree 12 := .close 6 0x1085519454a1548151a9a941
private theorem box12133_2_gram146_checked : box12133_2_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram145_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram146_run (by decide +kernel)

private def box12133_2_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram145_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941))).map Grid.toRows)
private def box12133_2_gram147_run0 : Option (Grid 12) := box12133_2_gram147_run0Rows.map Grid.ofRows
private theorem box12133_2_gram147_run0_eq : (box12133_2_gram145_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941)) = box12133_2_gram147_run0 := by decide +kernel

private theorem box12133_2_gram147_run : box12133_2_gram145_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941) = box12133_2_gram147_run0 :=
  box12133_2_gram147_run0_eq

def box12133_2_gram147 : Tree 12 := .close 4 0x805151a951a4a941
private theorem box12133_2_gram147_checked : box12133_2_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram145_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram147_run (by decide +kernel)

def box12133_2_gram145 : Tree 12 := .split 15 0x51a454b8b580b0845183803140315398814393814381b498918481434381 1 10 (86682027774670) box12133_2_gram146 box12133_2_gram147
private theorem box12133_2_gram145_checked : box12133_2_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram144_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram145_run box12133_2_gram145_left_eq box12133_2_gram145_right_eq box12133_2_gram146_checked box12133_2_gram147_checked

private def box12133_2_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram144_right.bind (run row12133Orientation.signs 9 0x4031b580b08443b14031b498b19891844381))).map Grid.toRows)
private def box12133_2_gram148_run0 : Option (Grid 12) := box12133_2_gram148_run0Rows.map Grid.ofRows
private theorem box12133_2_gram148_run0_eq : (box12133_2_gram144_right.bind (run row12133Orientation.signs 9 0x4031b580b08443b14031b498b19891844381)) = box12133_2_gram148_run0 := by decide +kernel

private theorem box12133_2_gram148_run : box12133_2_gram144_right.bind (run row12133Orientation.signs 9 0x4031b580b08443b14031b498b19891844381) = box12133_2_gram148_run0 :=
  box12133_2_gram148_run0_eq

private def box12133_2_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram148_run0 0 0 1 10 (86682027774670) false).map Grid.toRows)
private def box12133_2_gram148_left : Option (Grid 12) := box12133_2_gram148_leftRows.map Grid.ofRows
private theorem box12133_2_gram148_left_eq : splitChild? row12133Orientation.signs box12133_2_gram148_run0 0 0 1 10 (86682027774670) false = box12133_2_gram148_left := by decide +kernel

private def box12133_2_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram148_run0 0 0 1 10 (86682027774670) true).map Grid.toRows)
private def box12133_2_gram148_right : Option (Grid 12) := box12133_2_gram148_rightRows.map Grid.ofRows
private theorem box12133_2_gram148_right_eq : splitChild? row12133Orientation.signs box12133_2_gram148_run0 0 0 1 10 (86682027774670) true = box12133_2_gram148_right := by decide +kernel

private theorem box12133_2_gram149_run : box12133_2_gram148_left.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram148_left :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram148_left

private def box12133_2_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram148_left 0 0 1 8 (181844881671515) false).map Grid.toRows)
private def box12133_2_gram149_left : Option (Grid 12) := box12133_2_gram149_leftRows.map Grid.ofRows
private theorem box12133_2_gram149_left_eq : splitChild? row12133Orientation.signs box12133_2_gram148_left 0 0 1 8 (181844881671515) false = box12133_2_gram149_left := by decide +kernel

private def box12133_2_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram148_left 0 0 1 8 (181844881671515) true).map Grid.toRows)
private def box12133_2_gram149_right : Option (Grid 12) := box12133_2_gram149_rightRows.map Grid.ofRows
private theorem box12133_2_gram149_right_eq : splitChild? row12133Orientation.signs box12133_2_gram148_left 0 0 1 8 (181844881671515) true = box12133_2_gram149_right := by decide +kernel

private def box12133_2_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram149_left.bind (run row12133Orientation.signs 9 0xb580b08451835398ba8493844381a8418031))).map Grid.toRows)
private def box12133_2_gram150_run0 : Option (Grid 12) := box12133_2_gram150_run0Rows.map Grid.ofRows
private theorem box12133_2_gram150_run0_eq : (box12133_2_gram149_left.bind (run row12133Orientation.signs 9 0xb580b08451835398ba8493844381a8418031)) = box12133_2_gram150_run0 := by decide +kernel

private theorem box12133_2_gram150_run : box12133_2_gram149_left.bind (run row12133Orientation.signs 9 0xb580b08451835398ba8493844381a8418031) = box12133_2_gram150_run0 :=
  box12133_2_gram150_run0_eq

private def box12133_2_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram150_run0 0 0 4 8 (77102350466422) false).map Grid.toRows)
private def box12133_2_gram150_left : Option (Grid 12) := box12133_2_gram150_leftRows.map Grid.ofRows
private theorem box12133_2_gram150_left_eq : splitChild? row12133Orientation.signs box12133_2_gram150_run0 0 0 4 8 (77102350466422) false = box12133_2_gram150_left := by decide +kernel

private def box12133_2_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram150_run0 0 0 4 8 (77102350466422) true).map Grid.toRows)
private def box12133_2_gram150_right : Option (Grid 12) := box12133_2_gram150_rightRows.map Grid.ofRows
private theorem box12133_2_gram150_right_eq : splitChild? row12133Orientation.signs box12133_2_gram150_run0 0 0 4 8 (77102350466422) true = box12133_2_gram150_right := by decide +kernel

private def box12133_2_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram150_left.bind (run row12133Orientation.signs 16 0xb1a5ba8551a4b184548343b1b5a1ba41b4985398b198ba85b38493849184a841))).map Grid.toRows)
private def box12133_2_gram151_run0 : Option (Grid 12) := box12133_2_gram151_run0Rows.map Grid.ofRows
private theorem box12133_2_gram151_run0_eq : (box12133_2_gram150_left.bind (run row12133Orientation.signs 16 0xb1a5ba8551a4b184548343b1b5a1ba41b4985398b198ba85b38493849184a841)) = box12133_2_gram151_run0 := by decide +kernel

private theorem box12133_2_gram151_run : box12133_2_gram150_left.bind (run row12133Orientation.signs 16 0xb1a5ba8551a4b184548343b1b5a1ba41b4985398b198ba85b38493849184a841) = box12133_2_gram151_run0 :=
  box12133_2_gram151_run0_eq

def box12133_2_gram151 : Tree 12 := .close 16 0xb1a5ba8551a4b184548343b1b5a1ba41b4985398b198ba85b38493849184a841
private theorem box12133_2_gram151_checked : box12133_2_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram150_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram151_run (by decide +kernel)

private def box12133_2_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram150_right.bind (run row12133Orientation.signs 22 0x41bab19891a5ba85a8b4b1a451a45483518343b1b5a1ba41a941b4985398b198ba85b384938491844381a841))).map Grid.toRows)
private def box12133_2_gram152_run0 : Option (Grid 12) := box12133_2_gram152_run0Rows.map Grid.ofRows
private theorem box12133_2_gram152_run0_eq : (box12133_2_gram150_right.bind (run row12133Orientation.signs 22 0x41bab19891a5ba85a8b4b1a451a45483518343b1b5a1ba41a941b4985398b198ba85b384938491844381a841)) = box12133_2_gram152_run0 := by decide +kernel

private theorem box12133_2_gram152_run : box12133_2_gram150_right.bind (run row12133Orientation.signs 22 0x41bab19891a5ba85a8b4b1a451a45483518343b1b5a1ba41a941b4985398b198ba85b384938491844381a841) = box12133_2_gram152_run0 :=
  box12133_2_gram152_run0_eq

def box12133_2_gram152 : Tree 12 := .close 22 0x41bab19891a5ba85a8b4b1a451a45483518343b1b5a1ba41a941b4985398b198ba85b384938491844381a841
private theorem box12133_2_gram152_checked : box12133_2_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram150_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram152_run (by decide +kernel)

def box12133_2_gram150 : Tree 12 := .split 9 0xb580b08451835398ba8493844381a8418031 4 8 (77102350466422) box12133_2_gram151 box12133_2_gram152
private theorem box12133_2_gram150_checked : box12133_2_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram149_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram150_run box12133_2_gram150_left_eq box12133_2_gram150_right_eq box12133_2_gram151_checked box12133_2_gram152_checked

private def box12133_2_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram149_right.bind (run row12133Orientation.signs 23 0x108551a454b8b5a1b580ba8551a4b043ba41403154b8ba94b38443b1a941b580b19851989184b0844081a8418031))).map Grid.toRows)
private def box12133_2_gram153_run0 : Option (Grid 12) := box12133_2_gram153_run0Rows.map Grid.ofRows
private theorem box12133_2_gram153_run0_eq : (box12133_2_gram149_right.bind (run row12133Orientation.signs 23 0x108551a454b8b5a1b580ba8551a4b043ba41403154b8ba94b38443b1a941b580b19851989184b0844081a8418031)) = box12133_2_gram153_run0 := by decide +kernel

private theorem box12133_2_gram153_run : box12133_2_gram149_right.bind (run row12133Orientation.signs 23 0x108551a454b8b5a1b580ba8551a4b043ba41403154b8ba94b38443b1a941b580b19851989184b0844081a8418031) = box12133_2_gram153_run0 :=
  box12133_2_gram153_run0_eq

def box12133_2_gram153 : Tree 12 := .close 23 0x108551a454b8b5a1b580ba8551a4b043ba41403154b8ba94b38443b1a941b580b19851989184b0844081a8418031
private theorem box12133_2_gram153_checked : box12133_2_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram149_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram153_run (by decide +kernel)

def box12133_2_gram149 : Tree 12 := .split 0 0x0 1 8 (181844881671515) box12133_2_gram150 box12133_2_gram153
private theorem box12133_2_gram149_checked : box12133_2_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram148_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram149_run box12133_2_gram149_left_eq box12133_2_gram149_right_eq box12133_2_gram150_checked box12133_2_gram153_checked

private def box12133_2_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram148_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941))).map Grid.toRows)
private def box12133_2_gram154_run0 : Option (Grid 12) := box12133_2_gram154_run0Rows.map Grid.ofRows
private theorem box12133_2_gram154_run0_eq : (box12133_2_gram148_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941)) = box12133_2_gram154_run0 := by decide +kernel

private theorem box12133_2_gram154_run : box12133_2_gram148_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941) = box12133_2_gram154_run0 :=
  box12133_2_gram154_run0_eq

private def box12133_2_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram154_run0 0 0 1 8 (181844881671515) false).map Grid.toRows)
private def box12133_2_gram154_left : Option (Grid 12) := box12133_2_gram154_leftRows.map Grid.ofRows
private theorem box12133_2_gram154_left_eq : splitChild? row12133Orientation.signs box12133_2_gram154_run0 0 0 1 8 (181844881671515) false = box12133_2_gram154_left := by decide +kernel

private def box12133_2_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram154_run0 0 0 1 8 (181844881671515) true).map Grid.toRows)
private def box12133_2_gram154_right : Option (Grid 12) := box12133_2_gram154_rightRows.map Grid.ofRows
private theorem box12133_2_gram154_right_eq : splitChild? row12133Orientation.signs box12133_2_gram154_run0 0 0 1 8 (181844881671515) true = box12133_2_gram154_right := by decide +kernel

private def box12133_2_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram154_left.bind (run row12133Orientation.signs 32 0xa072a2b172b1215051bab7a6ba85b1a45083a8b153b1b5a1ba4151baa6b7b7a6ba85b1a451a4a8b1ba4154b8a6b7b7a6ba85b1a4ba41b580a6b7b7a6ba85b1a4b0845183ba414031b5805398b198ba85b3849384b08443814081a8418031))).map Grid.toRows)
private def box12133_2_gram155_run0 : Option (Grid 12) := box12133_2_gram155_run0Rows.map Grid.ofRows
private theorem box12133_2_gram155_run0_eq : (box12133_2_gram154_left.bind (run row12133Orientation.signs 32 0xa072a2b172b1215051bab7a6ba85b1a45083a8b153b1b5a1ba4151baa6b7b7a6ba85b1a451a4a8b1ba4154b8a6b7b7a6ba85b1a4ba41b580a6b7b7a6ba85b1a4b0845183ba414031b5805398b198ba85b3849384b08443814081a8418031)) = box12133_2_gram155_run0 := by decide +kernel

private def box12133_2_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram155_run0.bind (run row12133Orientation.signs 15 0xa072a2b172b1215051bab7a6ba85b1a45083a8b153b1b5a1ba4151baa6b7))).map Grid.toRows)
private def box12133_2_gram155_run32 : Option (Grid 12) := box12133_2_gram155_run32Rows.map Grid.ofRows
private theorem box12133_2_gram155_run32_eq : (box12133_2_gram155_run0.bind (run row12133Orientation.signs 15 0xa072a2b172b1215051bab7a6ba85b1a45083a8b153b1b5a1ba4151baa6b7)) = box12133_2_gram155_run32 := by decide +kernel

private theorem box12133_2_gram155_run : box12133_2_gram154_left.bind (run row12133Orientation.signs 47 0xa072a2b172b1215051bab7a6ba85b1a45083a8b153b1b5a1ba4151baa6b7b7a6ba85b1a451a4a8b1ba4154b8a6b7b7a6ba85b1a4ba41b580a6b7b7a6ba85b1a4b0845183ba414031b5805398b198ba85b3849384b08443814081a8418031) = box12133_2_gram155_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0xa072a2b172b1215051bab7a6ba85b1a45083a8b153b1b5a1ba4151baa6b7b7a6ba85b1a451a4a8b1ba4154b8a6b7b7a6ba85b1a4ba41b580a6b7b7a6ba85b1a4b0845183ba414031b5805398b198ba85b3849384b08443814081a8418031 box12133_2_gram155_run0_eq (box12133_2_gram155_run32_eq)

def box12133_2_gram155 : Tree 12 := .close 47 0xa072a2b172b1215051bab7a6ba85b1a45083a8b153b1b5a1ba4151baa6b7b7a6ba85b1a451a4a8b1ba4154b8a6b7b7a6ba85b1a4ba41b580a6b7b7a6ba85b1a4b0845183ba414031b5805398b198ba85b3849384b08443814081a8418031
private theorem box12133_2_gram155_checked : box12133_2_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram154_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram155_run (by decide +kernel)

private def box12133_2_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram154_right.bind (run row12133Orientation.signs 20 0xb1a5ba85a8b4b5a4b1a451a4ba4154b8ba85b1a454a1b580b1985198ba859184b0844083a8418031))).map Grid.toRows)
private def box12133_2_gram156_run0 : Option (Grid 12) := box12133_2_gram156_run0Rows.map Grid.ofRows
private theorem box12133_2_gram156_run0_eq : (box12133_2_gram154_right.bind (run row12133Orientation.signs 20 0xb1a5ba85a8b4b5a4b1a451a4ba4154b8ba85b1a454a1b580b1985198ba859184b0844083a8418031)) = box12133_2_gram156_run0 := by decide +kernel

private theorem box12133_2_gram156_run : box12133_2_gram154_right.bind (run row12133Orientation.signs 20 0xb1a5ba85a8b4b5a4b1a451a4ba4154b8ba85b1a454a1b580b1985198ba859184b0844083a8418031) = box12133_2_gram156_run0 :=
  box12133_2_gram156_run0_eq

def box12133_2_gram156 : Tree 12 := .close 20 0xb1a5ba85a8b4b5a4b1a451a4ba4154b8ba85b1a454a1b580b1985198ba859184b0844083a8418031
private theorem box12133_2_gram156_checked : box12133_2_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram154_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram156_run (by decide +kernel)

def box12133_2_gram154 : Tree 12 := .split 3 0x51a4ba94a941 1 8 (181844881671515) box12133_2_gram155 box12133_2_gram156
private theorem box12133_2_gram154_checked : box12133_2_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram148_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram154_run box12133_2_gram154_left_eq box12133_2_gram154_right_eq box12133_2_gram155_checked box12133_2_gram156_checked

def box12133_2_gram148 : Tree 12 := .split 9 0x4031b580b08443b14031b498b19891844381 1 10 (86682027774670) box12133_2_gram149 box12133_2_gram154
private theorem box12133_2_gram148_checked : box12133_2_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram144_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram148_run box12133_2_gram148_left_eq box12133_2_gram148_right_eq box12133_2_gram149_checked box12133_2_gram154_checked

def box12133_2_gram144 : Tree 12 := .split 2 0x84318031 4 8 (59782747630889) box12133_2_gram145 box12133_2_gram148
private theorem box12133_2_gram144_checked : box12133_2_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram118_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram144_run box12133_2_gram144_left_eq box12133_2_gram144_right_eq box12133_2_gram145_checked box12133_2_gram148_checked

def box12133_2_gram118 : Tree 12 := .split 0 0x0 1 8 (158793572483719) box12133_2_gram119 box12133_2_gram144
theorem box12133_2_gram118_checked : box12133_2_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram60_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram118_run box12133_2_gram118_left_eq box12133_2_gram118_right_eq box12133_2_gram119_checked box12133_2_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
