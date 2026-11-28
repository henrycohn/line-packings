module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

/-! # Gram checks for row 12133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_13_gram113_run : box12133_13_gram89_right.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram89_right :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram89_right

private def box12133_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram89_right 0 0 1 8 (142481401950508) false).map Grid.toRows)
private def box12133_13_gram113_left : Option (Grid 12) := box12133_13_gram113_leftRows.map Grid.ofRows
private theorem box12133_13_gram113_left_eq : splitChild? row12133Orientation.signs box12133_13_gram89_right 0 0 1 8 (142481401950508) false = box12133_13_gram113_left := by decide +kernel

private def box12133_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram89_right 0 0 1 8 (142481401950508) true).map Grid.toRows)
private def box12133_13_gram113_right : Option (Grid 12) := box12133_13_gram113_rightRows.map Grid.ofRows
private theorem box12133_13_gram113_right_eq : splitChild? row12133Orientation.signs box12133_13_gram89_right 0 0 1 8 (142481401950508) true = box12133_13_gram113_right := by decide +kernel

private def box12133_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram113_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031))).map Grid.toRows)
private def box12133_13_gram114_run0 : Option (Grid 12) := box12133_13_gram114_run0Rows.map Grid.ofRows
private theorem box12133_13_gram114_run0_eq : (box12133_13_gram113_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031)) = box12133_13_gram114_run0 := by decide +kernel

private theorem box12133_13_gram114_run : box12133_13_gram113_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031) = box12133_13_gram114_run0 :=
  box12133_13_gram114_run0_eq

private def box12133_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram114_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram114_left : Option (Grid 12) := box12133_13_gram114_leftRows.map Grid.ofRows
private theorem box12133_13_gram114_left_eq : splitChild? row12133Orientation.signs box12133_13_gram114_run0 0 0 4 8 (46538611935024) false = box12133_13_gram114_left := by decide +kernel

private def box12133_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram114_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram114_right : Option (Grid 12) := box12133_13_gram114_rightRows.map Grid.ofRows
private theorem box12133_13_gram114_right_eq : splitChild? row12133Orientation.signs box12133_13_gram114_run0 0 0 4 8 (46538611935024) true = box12133_13_gram114_right := by decide +kernel

private def box12133_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram114_left.bind (run row12133Orientation.signs 10 0x54b8b580b498b09891849084ba8143814081a841))).map Grid.toRows)
private def box12133_13_gram115_run0 : Option (Grid 12) := box12133_13_gram115_run0Rows.map Grid.ofRows
private theorem box12133_13_gram115_run0_eq : (box12133_13_gram114_left.bind (run row12133Orientation.signs 10 0x54b8b580b498b09891849084ba8143814081a841)) = box12133_13_gram115_run0 := by decide +kernel

private theorem box12133_13_gram115_run : box12133_13_gram114_left.bind (run row12133Orientation.signs 10 0x54b8b580b498b09891849084ba8143814081a841) = box12133_13_gram115_run0 :=
  box12133_13_gram115_run0_eq

private def box12133_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram115_run0 0 0 1 10 (61671859677311) false).map Grid.toRows)
private def box12133_13_gram115_left : Option (Grid 12) := box12133_13_gram115_leftRows.map Grid.ofRows
private theorem box12133_13_gram115_left_eq : splitChild? row12133Orientation.signs box12133_13_gram115_run0 0 0 1 10 (61671859677311) false = box12133_13_gram115_left := by decide +kernel

private def box12133_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram115_run0 0 0 1 10 (61671859677311) true).map Grid.toRows)
private def box12133_13_gram115_right : Option (Grid 12) := box12133_13_gram115_rightRows.map Grid.ofRows
private theorem box12133_13_gram115_right_eq : splitChild? row12133Orientation.signs box12133_13_gram115_run0 0 0 1 10 (61671859677311) true = box12133_13_gram115_right := by decide +kernel

private def box12133_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram115_left.bind (run row12133Orientation.signs 6 0x3240421021303240421042a1))).map Grid.toRows)
private def box12133_13_gram116_run0 : Option (Grid 12) := box12133_13_gram116_run0Rows.map Grid.ofRows
private theorem box12133_13_gram116_run0_eq : (box12133_13_gram115_left.bind (run row12133Orientation.signs 6 0x3240421021303240421042a1)) = box12133_13_gram116_run0 := by decide +kernel

private theorem box12133_13_gram116_run : box12133_13_gram115_left.bind (run row12133Orientation.signs 6 0x3240421021303240421042a1) = box12133_13_gram116_run0 :=
  box12133_13_gram116_run0_eq

private def box12133_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram116_run0 0 0 1 8 (131401637969664) false).map Grid.toRows)
private def box12133_13_gram116_left : Option (Grid 12) := box12133_13_gram116_leftRows.map Grid.ofRows
private theorem box12133_13_gram116_left_eq : splitChild? row12133Orientation.signs box12133_13_gram116_run0 0 0 1 8 (131401637969664) false = box12133_13_gram116_left := by decide +kernel

private def box12133_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram116_run0 0 0 1 8 (131401637969664) true).map Grid.toRows)
private def box12133_13_gram116_right : Option (Grid 12) := box12133_13_gram116_rightRows.map Grid.ofRows
private theorem box12133_13_gram116_right_eq : splitChild? row12133Orientation.signs box12133_13_gram116_run0 0 0 1 8 (131401637969664) true = box12133_13_gram116_right := by decide +kernel

private def box12133_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram116_left.bind (run row12133Orientation.signs 20 0xba71b731ba21b3212130321021baba85a285ba71b731b58082404210b198b0984081a84180312130))).map Grid.toRows)
private def box12133_13_gram117_run0 : Option (Grid 12) := box12133_13_gram117_run0Rows.map Grid.ofRows
private theorem box12133_13_gram117_run0_eq : (box12133_13_gram116_left.bind (run row12133Orientation.signs 20 0xba71b731ba21b3212130321021baba85a285ba71b731b58082404210b198b0984081a84180312130)) = box12133_13_gram117_run0 := by decide +kernel

private theorem box12133_13_gram117_run : box12133_13_gram116_left.bind (run row12133Orientation.signs 20 0xba71b731ba21b3212130321021baba85a285ba71b731b58082404210b198b0984081a84180312130) = box12133_13_gram117_run0 :=
  box12133_13_gram117_run0_eq

def box12133_13_gram117 : Tree 12 := .close 20 0xba71b731ba21b3212130321021baba85a285ba71b731b58082404210b198b0984081a84180312130
private theorem box12133_13_gram117_checked : box12133_13_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram116_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram117_run (by decide +kernel)

private def box12133_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram116_right.bind (run row12133Orientation.signs 27 0x821082a521b3a2b12130321021bab398ba85a2859381ba71b731b58082404210b198b09893849184908442a190814081a84180312130))).map Grid.toRows)
private def box12133_13_gram118_run0 : Option (Grid 12) := box12133_13_gram118_run0Rows.map Grid.ofRows
private theorem box12133_13_gram118_run0_eq : (box12133_13_gram116_right.bind (run row12133Orientation.signs 27 0x821082a521b3a2b12130321021bab398ba85a2859381ba71b731b58082404210b198b09893849184908442a190814081a84180312130)) = box12133_13_gram118_run0 := by decide +kernel

private theorem box12133_13_gram118_run : box12133_13_gram116_right.bind (run row12133Orientation.signs 27 0x821082a521b3a2b12130321021bab398ba85a2859381ba71b731b58082404210b198b09893849184908442a190814081a84180312130) = box12133_13_gram118_run0 :=
  box12133_13_gram118_run0_eq

def box12133_13_gram118 : Tree 12 := .close 27 0x821082a521b3a2b12130321021bab398ba85a2859381ba71b731b58082404210b198b09893849184908442a190814081a84180312130
private theorem box12133_13_gram118_checked : box12133_13_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram116_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram118_run (by decide +kernel)

def box12133_13_gram116 : Tree 12 := .split 6 0x3240421021303240421042a1 1 8 (131401637969664) box12133_13_gram117 box12133_13_gram118
private theorem box12133_13_gram116_checked : box12133_13_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram115_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram116_run box12133_13_gram116_left_eq box12133_13_gram116_right_eq box12133_13_gram117_checked box12133_13_gram118_checked

private def box12133_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram115_right.bind (run row12133Orientation.signs 9 0x3240421042a121303240421051a442a1a941))).map Grid.toRows)
private def box12133_13_gram119_run0 : Option (Grid 12) := box12133_13_gram119_run0Rows.map Grid.ofRows
private theorem box12133_13_gram119_run0_eq : (box12133_13_gram115_right.bind (run row12133Orientation.signs 9 0x3240421042a121303240421051a442a1a941)) = box12133_13_gram119_run0 := by decide +kernel

private theorem box12133_13_gram119_run : box12133_13_gram115_right.bind (run row12133Orientation.signs 9 0x3240421042a121303240421051a442a1a941) = box12133_13_gram119_run0 :=
  box12133_13_gram119_run0_eq

private def box12133_13_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram119_run0 0 0 1 8 (131401637969664) false).map Grid.toRows)
private def box12133_13_gram119_left : Option (Grid 12) := box12133_13_gram119_leftRows.map Grid.ofRows
private theorem box12133_13_gram119_left_eq : splitChild? row12133Orientation.signs box12133_13_gram119_run0 0 0 1 8 (131401637969664) false = box12133_13_gram119_left := by decide +kernel

private def box12133_13_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram119_run0 0 0 1 8 (131401637969664) true).map Grid.toRows)
private def box12133_13_gram119_right : Option (Grid 12) := box12133_13_gram119_rightRows.map Grid.ofRows
private theorem box12133_13_gram119_right_eq : splitChild? row12133Orientation.signs box12133_13_gram119_run0 0 0 1 8 (131401637969664) true = box12133_13_gram119_right := by decide +kernel

private def box12133_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram119_left.bind (run row12133Orientation.signs 32 0x20b8b29882a5b0626032a2b132b1b2a192a1824021304210321021ba92b8ba85a2858243b5a1ba81b23182403240421051b8b398b198b098ba85938490849381438190814081a84180312130))).map Grid.toRows)
private def box12133_13_gram120_run0 : Option (Grid 12) := box12133_13_gram120_run0Rows.map Grid.ofRows
private theorem box12133_13_gram120_run0_eq : (box12133_13_gram119_left.bind (run row12133Orientation.signs 32 0x20b8b29882a5b0626032a2b132b1b2a192a1824021304210321021ba92b8ba85a2858243b5a1ba81b23182403240421051b8b398b198b098ba85938490849381438190814081a84180312130)) = box12133_13_gram120_run0 := by decide +kernel

private def box12133_13_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram120_run0.bind (run row12133Orientation.signs 6 0x20b8b29882a5b0626032a2b1))).map Grid.toRows)
private def box12133_13_gram120_run32 : Option (Grid 12) := box12133_13_gram120_run32Rows.map Grid.ofRows
private theorem box12133_13_gram120_run32_eq : (box12133_13_gram120_run0.bind (run row12133Orientation.signs 6 0x20b8b29882a5b0626032a2b1)) = box12133_13_gram120_run32 := by decide +kernel

private theorem box12133_13_gram120_run : box12133_13_gram119_left.bind (run row12133Orientation.signs 38 0x20b8b29882a5b0626032a2b132b1b2a192a1824021304210321021ba92b8ba85a2858243b5a1ba81b23182403240421051b8b398b198b098ba85938490849381438190814081a84180312130) = box12133_13_gram120_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0x20b8b29882a5b0626032a2b132b1b2a192a1824021304210321021ba92b8ba85a2858243b5a1ba81b23182403240421051b8b398b198b098ba85938490849381438190814081a84180312130 box12133_13_gram120_run0_eq (box12133_13_gram120_run32_eq)

def box12133_13_gram120 : Tree 12 := .close 38 0x20b8b29882a5b0626032a2b132b1b2a192a1824021304210321021ba92b8ba85a2858243b5a1ba81b23182403240421051b8b398b198b098ba85938490849381438190814081a84180312130
private theorem box12133_13_gram120_checked : box12133_13_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram119_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram120_run (by decide +kernel)

private def box12133_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram119_right.bind (run row12133Orientation.signs 32 0xa08550b2b052a052a2b1b5a1b2312130321021ba50a9ba85b5a1a251a890213051a9b398ba85b5a1ba819381a941a041324051a951b8b198b0985098ba85938491849084438190814081a8418031))).map Grid.toRows)
private def box12133_13_gram121_run0 : Option (Grid 12) := box12133_13_gram121_run0Rows.map Grid.ofRows
private theorem box12133_13_gram121_run0_eq : (box12133_13_gram119_right.bind (run row12133Orientation.signs 32 0xa08550b2b052a052a2b1b5a1b2312130321021ba50a9ba85b5a1a251a890213051a9b398ba85b5a1ba819381a941a041324051a951b8b198b0985098ba85938491849084438190814081a8418031)) = box12133_13_gram121_run0 := by decide +kernel

private def box12133_13_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram121_run0.bind (run row12133Orientation.signs 7 0xa08550b2b052a052a2b1b5a1b231))).map Grid.toRows)
private def box12133_13_gram121_run32 : Option (Grid 12) := box12133_13_gram121_run32Rows.map Grid.ofRows
private theorem box12133_13_gram121_run32_eq : (box12133_13_gram121_run0.bind (run row12133Orientation.signs 7 0xa08550b2b052a052a2b1b5a1b231)) = box12133_13_gram121_run32 := by decide +kernel

private theorem box12133_13_gram121_run : box12133_13_gram119_right.bind (run row12133Orientation.signs 39 0xa08550b2b052a052a2b1b5a1b2312130321021ba50a9ba85b5a1a251a890213051a9b398ba85b5a1ba819381a941a041324051a951b8b198b0985098ba85938491849084438190814081a8418031) = box12133_13_gram121_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0xa08550b2b052a052a2b1b5a1b2312130321021ba50a9ba85b5a1a251a890213051a9b398ba85b5a1ba819381a941a041324051a951b8b198b0985098ba85938491849084438190814081a8418031 box12133_13_gram121_run0_eq (box12133_13_gram121_run32_eq)

def box12133_13_gram121 : Tree 12 := .close 39 0xa08550b2b052a052a2b1b5a1b2312130321021ba50a9ba85b5a1a251a890213051a9b398ba85b5a1ba819381a941a041324051a951b8b198b0985098ba85938491849084438190814081a8418031
private theorem box12133_13_gram121_checked : box12133_13_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram119_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram121_run (by decide +kernel)

def box12133_13_gram119 : Tree 12 := .split 9 0x3240421042a121303240421051a442a1a941 1 8 (131401637969664) box12133_13_gram120 box12133_13_gram121
private theorem box12133_13_gram119_checked : box12133_13_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram115_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram119_run box12133_13_gram119_left_eq box12133_13_gram119_right_eq box12133_13_gram120_checked box12133_13_gram121_checked

def box12133_13_gram115 : Tree 12 := .split 10 0x54b8b580b498b09891849084ba8143814081a841 1 10 (61671859677311) box12133_13_gram116 box12133_13_gram119
private theorem box12133_13_gram115_checked : box12133_13_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram114_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram115_run box12133_13_gram115_left_eq box12133_13_gram115_right_eq box12133_13_gram116_checked box12133_13_gram119_checked

private def box12133_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram114_right.bind (run row12133Orientation.signs 29 0x21b02130b120b210321021b3b062b231324021402130432042b3324042a5421054b860b3b5802130b384b184b08432404210b49842a143814081))).map Grid.toRows)
private def box12133_13_gram122_run0 : Option (Grid 12) := box12133_13_gram122_run0Rows.map Grid.ofRows
private theorem box12133_13_gram122_run0_eq : (box12133_13_gram114_right.bind (run row12133Orientation.signs 29 0x21b02130b120b210321021b3b062b231324021402130432042b3324042a5421054b860b3b5802130b384b184b08432404210b49842a143814081)) = box12133_13_gram122_run0 := by decide +kernel

private theorem box12133_13_gram122_run : box12133_13_gram114_right.bind (run row12133Orientation.signs 29 0x21b02130b120b210321021b3b062b231324021402130432042b3324042a5421054b860b3b5802130b384b184b08432404210b49842a143814081) = box12133_13_gram122_run0 :=
  box12133_13_gram122_run0_eq

def box12133_13_gram122 : Tree 12 := .close 29 0x21b02130b120b210321021b3b062b231324021402130432042b3324042a5421054b860b3b5802130b384b184b08432404210b49842a143814081
private theorem box12133_13_gram122_checked : box12133_13_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram114_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram122_run (by decide +kernel)

def box12133_13_gram114 : Tree 12 := .split 7 0x90819031b1989384938143818031 4 8 (46538611935024) box12133_13_gram115 box12133_13_gram122
private theorem box12133_13_gram114_checked : box12133_13_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram113_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram114_run box12133_13_gram114_left_eq box12133_13_gram114_right_eq box12133_13_gram115_checked box12133_13_gram122_checked

private def box12133_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram113_right.bind (run row12133Orientation.signs 6 0x908190319384918443818031))).map Grid.toRows)
private def box12133_13_gram123_run0 : Option (Grid 12) := box12133_13_gram123_run0Rows.map Grid.ofRows
private theorem box12133_13_gram123_run0_eq : (box12133_13_gram113_right.bind (run row12133Orientation.signs 6 0x908190319384918443818031)) = box12133_13_gram123_run0 := by decide +kernel

private theorem box12133_13_gram123_run : box12133_13_gram113_right.bind (run row12133Orientation.signs 6 0x908190319384918443818031) = box12133_13_gram123_run0 :=
  box12133_13_gram123_run0_eq

private def box12133_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram123_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram123_left : Option (Grid 12) := box12133_13_gram123_leftRows.map Grid.ofRows
private theorem box12133_13_gram123_left_eq : splitChild? row12133Orientation.signs box12133_13_gram123_run0 0 0 4 8 (46538611935024) false = box12133_13_gram123_left := by decide +kernel

private def box12133_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram123_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram123_right : Option (Grid 12) := box12133_13_gram123_rightRows.map Grid.ofRows
private theorem box12133_13_gram123_right_eq : splitChild? row12133Orientation.signs box12133_13_gram123_run0 0 0 4 8 (46538611935024) true = box12133_13_gram123_right := by decide +kernel

private def box12133_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram123_left.bind (run row12133Orientation.signs 12 0x51a454b8b580b0985098b4819031403151b8b19893849184))).map Grid.toRows)
private def box12133_13_gram124_run0 : Option (Grid 12) := box12133_13_gram124_run0Rows.map Grid.ofRows
private theorem box12133_13_gram124_run0_eq : (box12133_13_gram123_left.bind (run row12133Orientation.signs 12 0x51a454b8b580b0985098b4819031403151b8b19893849184)) = box12133_13_gram124_run0 := by decide +kernel

private theorem box12133_13_gram124_run : box12133_13_gram123_left.bind (run row12133Orientation.signs 12 0x51a454b8b580b0985098b4819031403151b8b19893849184) = box12133_13_gram124_run0 :=
  box12133_13_gram124_run0_eq

private def box12133_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram124_run0 0 0 1 10 (61671859677311) false).map Grid.toRows)
private def box12133_13_gram124_left : Option (Grid 12) := box12133_13_gram124_leftRows.map Grid.ofRows
private theorem box12133_13_gram124_left_eq : splitChild? row12133Orientation.signs box12133_13_gram124_run0 0 0 1 10 (61671859677311) false = box12133_13_gram124_left := by decide +kernel

private def box12133_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram124_run0 0 0 1 10 (61671859677311) true).map Grid.toRows)
private def box12133_13_gram124_right : Option (Grid 12) := box12133_13_gram124_rightRows.map Grid.ofRows
private theorem box12133_13_gram124_right_eq : splitChild? row12133Orientation.signs box12133_13_gram124_run0 0 0 1 10 (61671859677311) true = box12133_13_gram124_right := by decide +kernel

private def box12133_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram124_left.bind (run row12133Orientation.signs 3 0x51a942a1a941))).map Grid.toRows)
private def box12133_13_gram125_run0 : Option (Grid 12) := box12133_13_gram125_run0Rows.map Grid.ofRows
private theorem box12133_13_gram125_run0_eq : (box12133_13_gram124_left.bind (run row12133Orientation.signs 3 0x51a942a1a941)) = box12133_13_gram125_run0 := by decide +kernel

private theorem box12133_13_gram125_run : box12133_13_gram124_left.bind (run row12133Orientation.signs 3 0x51a942a1a941) = box12133_13_gram125_run0 :=
  box12133_13_gram125_run0_eq

private def box12133_13_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram125_run0 0 0 1 8 (153561165931352) false).map Grid.toRows)
private def box12133_13_gram125_left : Option (Grid 12) := box12133_13_gram125_leftRows.map Grid.ofRows
private theorem box12133_13_gram125_left_eq : splitChild? row12133Orientation.signs box12133_13_gram125_run0 0 0 1 8 (153561165931352) false = box12133_13_gram125_left := by decide +kernel

private def box12133_13_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram125_run0 0 0 1 8 (153561165931352) true).map Grid.toRows)
private def box12133_13_gram125_right : Option (Grid 12) := box12133_13_gram125_rightRows.map Grid.ofRows
private theorem box12133_13_gram125_right_eq : splitChild? row12133Orientation.signs box12133_13_gram125_run0 0 0 1 8 (153561165931352) true = box12133_13_gram125_right := by decide +kernel

private def box12133_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram125_left.bind (run row12133Orientation.signs 23 0x821082a521a5a2b12130321021baba85b5a1a251a8902130ba85ba81a0413240421051b8b19890814081a8418031))).map Grid.toRows)
private def box12133_13_gram126_run0 : Option (Grid 12) := box12133_13_gram126_run0Rows.map Grid.ofRows
private theorem box12133_13_gram126_run0_eq : (box12133_13_gram125_left.bind (run row12133Orientation.signs 23 0x821082a521a5a2b12130321021baba85b5a1a251a8902130ba85ba81a0413240421051b8b19890814081a8418031)) = box12133_13_gram126_run0 := by decide +kernel

private theorem box12133_13_gram126_run : box12133_13_gram125_left.bind (run row12133Orientation.signs 23 0x821082a521a5a2b12130321021baba85b5a1a251a8902130ba85ba81a0413240421051b8b19890814081a8418031) = box12133_13_gram126_run0 :=
  box12133_13_gram126_run0_eq

def box12133_13_gram126 : Tree 12 := .close 23 0x821082a521a5a2b12130321021baba85b5a1a251a8902130ba85ba81a0413240421051b8b19890814081a8418031
private theorem box12133_13_gram126_checked : box12133_13_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram125_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram126_run (by decide +kernel)

private def box12133_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram125_right.bind (run row12133Orientation.signs 19 0x10b3b052b5a1b2a150a1ba81ba51a251a04151b8b398b1985098ba85918493814081a8418031))).map Grid.toRows)
private def box12133_13_gram127_run0 : Option (Grid 12) := box12133_13_gram127_run0Rows.map Grid.ofRows
private theorem box12133_13_gram127_run0_eq : (box12133_13_gram125_right.bind (run row12133Orientation.signs 19 0x10b3b052b5a1b2a150a1ba81ba51a251a04151b8b398b1985098ba85918493814081a8418031)) = box12133_13_gram127_run0 := by decide +kernel

private theorem box12133_13_gram127_run : box12133_13_gram125_right.bind (run row12133Orientation.signs 19 0x10b3b052b5a1b2a150a1ba81ba51a251a04151b8b398b1985098ba85918493814081a8418031) = box12133_13_gram127_run0 :=
  box12133_13_gram127_run0_eq

def box12133_13_gram127 : Tree 12 := .close 19 0x10b3b052b5a1b2a150a1ba81ba51a251a04151b8b398b1985098ba85918493814081a8418031
private theorem box12133_13_gram127_checked : box12133_13_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram125_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram127_run (by decide +kernel)

def box12133_13_gram125 : Tree 12 := .split 3 0x51a942a1a941 1 8 (153561165931352) box12133_13_gram126 box12133_13_gram127
private theorem box12133_13_gram125_checked : box12133_13_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram124_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram125_run box12133_13_gram125_left_eq box12133_13_gram125_right_eq box12133_13_gram126_checked box12133_13_gram127_checked

private def box12133_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram124_right.bind (run row12133Orientation.signs 7 0xa25151a9ba8551a4a941a841a041))).map Grid.toRows)
private def box12133_13_gram128_run0 : Option (Grid 12) := box12133_13_gram128_run0Rows.map Grid.ofRows
private theorem box12133_13_gram128_run0_eq : (box12133_13_gram124_right.bind (run row12133Orientation.signs 7 0xa25151a9ba8551a4a941a841a041)) = box12133_13_gram128_run0 := by decide +kernel

private theorem box12133_13_gram128_run : box12133_13_gram124_right.bind (run row12133Orientation.signs 7 0xa25151a9ba8551a4a941a841a041) = box12133_13_gram128_run0 :=
  box12133_13_gram128_run0_eq

private def box12133_13_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram128_run0 0 0 1 8 (153561165931352) false).map Grid.toRows)
private def box12133_13_gram128_left : Option (Grid 12) := box12133_13_gram128_leftRows.map Grid.ofRows
private theorem box12133_13_gram128_left_eq : splitChild? row12133Orientation.signs box12133_13_gram128_run0 0 0 1 8 (153561165931352) false = box12133_13_gram128_left := by decide +kernel

private def box12133_13_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram128_run0 0 0 1 8 (153561165931352) true).map Grid.toRows)
private def box12133_13_gram128_right : Option (Grid 12) := box12133_13_gram128_rightRows.map Grid.ofRows
private theorem box12133_13_gram128_right_eq : splitChild? row12133Orientation.signs box12133_13_gram128_run0 0 0 1 8 (153561165931352) true = box12133_13_gram128_right := by decide +kernel

private def box12133_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram128_left.bind (run row12133Orientation.signs 18 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba85b5a1ba8190814081a8418031))).map Grid.toRows)
private def box12133_13_gram129_run0 : Option (Grid 12) := box12133_13_gram129_run0Rows.map Grid.ofRows
private theorem box12133_13_gram129_run0_eq : (box12133_13_gram128_left.bind (run row12133Orientation.signs 18 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba85b5a1ba8190814081a8418031)) = box12133_13_gram129_run0 := by decide +kernel

private theorem box12133_13_gram129_run : box12133_13_gram128_left.bind (run row12133Orientation.signs 18 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba85b5a1ba8190814081a8418031) = box12133_13_gram129_run0 :=
  box12133_13_gram129_run0_eq

def box12133_13_gram129 : Tree 12 := .close 18 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba85b5a1ba8190814081a8418031
private theorem box12133_13_gram129_checked : box12133_13_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram128_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram129_run (by decide +kernel)

private def box12133_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram128_right.bind (run row12133Orientation.signs 26 0xa2b1b2a1ba51a251ba41a2b0b1802130321021ba51b8b198b098a095ba859184b052b2a150a1ba81b581b481a0819081a8418031))).map Grid.toRows)
private def box12133_13_gram130_run0 : Option (Grid 12) := box12133_13_gram130_run0Rows.map Grid.ofRows
private theorem box12133_13_gram130_run0_eq : (box12133_13_gram128_right.bind (run row12133Orientation.signs 26 0xa2b1b2a1ba51a251ba41a2b0b1802130321021ba51b8b198b098a095ba859184b052b2a150a1ba81b581b481a0819081a8418031)) = box12133_13_gram130_run0 := by decide +kernel

private theorem box12133_13_gram130_run : box12133_13_gram128_right.bind (run row12133Orientation.signs 26 0xa2b1b2a1ba51a251ba41a2b0b1802130321021ba51b8b198b098a095ba859184b052b2a150a1ba81b581b481a0819081a8418031) = box12133_13_gram130_run0 :=
  box12133_13_gram130_run0_eq

def box12133_13_gram130 : Tree 12 := .close 26 0xa2b1b2a1ba51a251ba41a2b0b1802130321021ba51b8b198b098a095ba859184b052b2a150a1ba81b581b481a0819081a8418031
private theorem box12133_13_gram130_checked : box12133_13_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram128_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram130_run (by decide +kernel)

def box12133_13_gram128 : Tree 12 := .split 7 0xa25151a9ba8551a4a941a841a041 1 8 (153561165931352) box12133_13_gram129 box12133_13_gram130
private theorem box12133_13_gram128_checked : box12133_13_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram124_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram128_run box12133_13_gram128_left_eq box12133_13_gram128_right_eq box12133_13_gram129_checked box12133_13_gram130_checked

def box12133_13_gram124 : Tree 12 := .split 12 0x51a454b8b580b0985098b4819031403151b8b19893849184 1 10 (61671859677311) box12133_13_gram125 box12133_13_gram128
private theorem box12133_13_gram124_checked : box12133_13_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram123_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram124_run box12133_13_gram124_left_eq box12133_13_gram124_right_eq box12133_13_gram125_checked box12133_13_gram128_checked

private def box12133_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram123_right.bind (run row12133Orientation.signs 17 0x51a454b8ba85b580ba84b384b184b0845183b4985398b1985098938443814081a841))).map Grid.toRows)
private def box12133_13_gram131_run0 : Option (Grid 12) := box12133_13_gram131_run0Rows.map Grid.ofRows
private theorem box12133_13_gram131_run0_eq : (box12133_13_gram123_right.bind (run row12133Orientation.signs 17 0x51a454b8ba85b580ba84b384b184b0845183b4985398b1985098938443814081a841)) = box12133_13_gram131_run0 := by decide +kernel

private theorem box12133_13_gram131_run : box12133_13_gram123_right.bind (run row12133Orientation.signs 17 0x51a454b8ba85b580ba84b384b184b0845183b4985398b1985098938443814081a841) = box12133_13_gram131_run0 :=
  box12133_13_gram131_run0_eq

private def box12133_13_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram131_run0 0 0 1 10 (61671859677311) false).map Grid.toRows)
private def box12133_13_gram131_left : Option (Grid 12) := box12133_13_gram131_leftRows.map Grid.ofRows
private theorem box12133_13_gram131_left_eq : splitChild? row12133Orientation.signs box12133_13_gram131_run0 0 0 1 10 (61671859677311) false = box12133_13_gram131_left := by decide +kernel

private def box12133_13_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram131_run0 0 0 1 10 (61671859677311) true).map Grid.toRows)
private def box12133_13_gram131_right : Option (Grid 12) := box12133_13_gram131_rightRows.map Grid.ofRows
private theorem box12133_13_gram131_right_eq : splitChild? row12133Orientation.signs box12133_13_gram131_run0 0 0 1 10 (61671859677311) true = box12133_13_gram131_right := by decide +kernel

private def box12133_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram131_left.bind (run row12133Orientation.signs 32 0xa152a2b1ba41a2412130321042b321b3b1a2a2512130321021baa2512130321021baba85b5a1a25121303240425142a5ba8551a454b8b5a1ba41ba85ba8454a1a841))).map Grid.toRows)
private def box12133_13_gram132_run0 : Option (Grid 12) := box12133_13_gram132_run0Rows.map Grid.ofRows
private theorem box12133_13_gram132_run0_eq : (box12133_13_gram131_left.bind (run row12133Orientation.signs 32 0xa152a2b1ba41a2412130321042b321b3b1a2a2512130321021baa2512130321021baba85b5a1a25121303240425142a5ba8551a454b8b5a1ba41ba85ba8454a1a841)) = box12133_13_gram132_run0 := by decide +kernel

private def box12133_13_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram132_run0.bind (run row12133Orientation.signs 1 0xa152))).map Grid.toRows)
private def box12133_13_gram132_run32 : Option (Grid 12) := box12133_13_gram132_run32Rows.map Grid.ofRows
private theorem box12133_13_gram132_run32_eq : (box12133_13_gram132_run0.bind (run row12133Orientation.signs 1 0xa152)) = box12133_13_gram132_run32 := by decide +kernel

private theorem box12133_13_gram132_run : box12133_13_gram131_left.bind (run row12133Orientation.signs 33 0xa152a2b1ba41a2412130321042b321b3b1a2a2512130321021baa2512130321021baba85b5a1a25121303240425142a5ba8551a454b8b5a1ba41ba85ba8454a1a841) = box12133_13_gram132_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xa152a2b1ba41a2412130321042b321b3b1a2a2512130321021baa2512130321021baba85b5a1a25121303240425142a5ba8551a454b8b5a1ba41ba85ba8454a1a841 box12133_13_gram132_run0_eq (box12133_13_gram132_run32_eq)

def box12133_13_gram132 : Tree 12 := .close 33 0xa152a2b1ba41a2412130321042b321b3b1a2a2512130321021baa2512130321021baba85b5a1a25121303240425142a5ba8551a454b8b5a1ba41ba85ba8454a1a841
private theorem box12133_13_gram132_checked : box12133_13_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram131_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram132_run (by decide +kernel)

private def box12133_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram131_right.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a2512130321021bab19881a5ba85918551a4b5a1a25154b8ba8551a4b5a1ba41a841))).map Grid.toRows)
private def box12133_13_gram133_run0 : Option (Grid 12) := box12133_13_gram133_run0Rows.map Grid.ofRows
private theorem box12133_13_gram133_run0_eq : (box12133_13_gram131_right.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a2512130321021bab19881a5ba85918551a4b5a1a25154b8ba8551a4b5a1ba41a841)) = box12133_13_gram133_run0 := by decide +kernel

private theorem box12133_13_gram133_run : box12133_13_gram131_right.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a2512130321021bab19881a5ba85918551a4b5a1a25154b8ba8551a4b5a1ba41a841) = box12133_13_gram133_run0 :=
  box12133_13_gram133_run0_eq

def box12133_13_gram133 : Tree 12 := .close 21 0xb052b2a1b5815081a2512130321021bab19881a5ba85918551a4b5a1a25154b8ba8551a4b5a1ba41a841
private theorem box12133_13_gram133_checked : box12133_13_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram131_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram133_run (by decide +kernel)

def box12133_13_gram131 : Tree 12 := .split 17 0x51a454b8ba85b580ba84b384b184b0845183b4985398b1985098938443814081a841 1 10 (61671859677311) box12133_13_gram132 box12133_13_gram133
private theorem box12133_13_gram131_checked : box12133_13_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram123_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram131_run box12133_13_gram131_left_eq box12133_13_gram131_right_eq box12133_13_gram132_checked box12133_13_gram133_checked

def box12133_13_gram123 : Tree 12 := .split 6 0x908190319384918443818031 4 8 (46538611935024) box12133_13_gram124 box12133_13_gram131
private theorem box12133_13_gram123_checked : box12133_13_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram113_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram123_run box12133_13_gram123_left_eq box12133_13_gram123_right_eq box12133_13_gram124_checked box12133_13_gram131_checked

def box12133_13_gram113 : Tree 12 := .split 0 0x0 1 8 (142481401950508) box12133_13_gram114 box12133_13_gram123
theorem box12133_13_gram113_checked : box12133_13_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram113_run box12133_13_gram113_left_eq box12133_13_gram113_right_eq box12133_13_gram114_checked box12133_13_gram123_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
