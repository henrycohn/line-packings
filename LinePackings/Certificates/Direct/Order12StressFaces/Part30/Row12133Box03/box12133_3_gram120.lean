module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

/-! # Gram checks for row 12133 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_3_gram120_run : box12133_3_gram60_right.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram60_right :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram60_right

private def box12133_3_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram60_right 0 0 1 8 (159321850168625) false).map Grid.toRows)
private def box12133_3_gram120_left : Option (Grid 12) := box12133_3_gram120_leftRows.map Grid.ofRows
private theorem box12133_3_gram120_left_eq : splitChild? row12133Orientation.signs box12133_3_gram60_right 0 0 1 8 (159321850168625) false = box12133_3_gram120_left := by decide +kernel

private def box12133_3_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram60_right 0 0 1 8 (159321850168625) true).map Grid.toRows)
private def box12133_3_gram120_right : Option (Grid 12) := box12133_3_gram120_rightRows.map Grid.ofRows
private theorem box12133_3_gram120_right_eq : splitChild? row12133Orientation.signs box12133_3_gram60_right 0 0 1 8 (159321850168625) true = box12133_3_gram120_right := by decide +kernel

private theorem box12133_3_gram121_run : box12133_3_gram120_left.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram120_left :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram120_left

private def box12133_3_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram120_left 0 0 4 8 (56017018513603) false).map Grid.toRows)
private def box12133_3_gram121_left : Option (Grid 12) := box12133_3_gram121_leftRows.map Grid.ofRows
private theorem box12133_3_gram121_left_eq : splitChild? row12133Orientation.signs box12133_3_gram120_left 0 0 4 8 (56017018513603) false = box12133_3_gram121_left := by decide +kernel

private def box12133_3_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram120_left 0 0 4 8 (56017018513603) true).map Grid.toRows)
private def box12133_3_gram121_right : Option (Grid 12) := box12133_3_gram121_rightRows.map Grid.ofRows
private theorem box12133_3_gram121_right_eq : splitChild? row12133Orientation.signs box12133_3_gram120_left 0 0 4 8 (56017018513603) true = box12133_3_gram121_right := by decide +kernel

private def box12133_3_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram121_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_3_gram122_run0 : Option (Grid 12) := box12133_3_gram122_run0Rows.map Grid.ofRows
private theorem box12133_3_gram122_run0_eq : (box12133_3_gram121_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_3_gram122_run0 := by decide +kernel

private theorem box12133_3_gram122_run : box12133_3_gram121_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_3_gram122_run0 :=
  box12133_3_gram122_run0_eq

private def box12133_3_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram122_run0 0 0 1 10 (87492275760242) false).map Grid.toRows)
private def box12133_3_gram122_left : Option (Grid 12) := box12133_3_gram122_leftRows.map Grid.ofRows
private theorem box12133_3_gram122_left_eq : splitChild? row12133Orientation.signs box12133_3_gram122_run0 0 0 1 10 (87492275760242) false = box12133_3_gram122_left := by decide +kernel

private def box12133_3_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram122_run0 0 0 1 10 (87492275760242) true).map Grid.toRows)
private def box12133_3_gram122_right : Option (Grid 12) := box12133_3_gram122_rightRows.map Grid.ofRows
private theorem box12133_3_gram122_right_eq : splitChild? row12133Orientation.signs box12133_3_gram122_run0 0 0 1 10 (87492275760242) true = box12133_3_gram122_right := by decide +kernel

private theorem box12133_3_gram123_run : box12133_3_gram122_left.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram122_left :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram122_left

private def box12133_3_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram122_left 0 0 1 8 (136349961869815) false).map Grid.toRows)
private def box12133_3_gram123_left : Option (Grid 12) := box12133_3_gram123_leftRows.map Grid.ofRows
private theorem box12133_3_gram123_left_eq : splitChild? row12133Orientation.signs box12133_3_gram122_left 0 0 1 8 (136349961869815) false = box12133_3_gram123_left := by decide +kernel

private def box12133_3_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram122_left 0 0 1 8 (136349961869815) true).map Grid.toRows)
private def box12133_3_gram123_right : Option (Grid 12) := box12133_3_gram123_rightRows.map Grid.ofRows
private theorem box12133_3_gram123_right_eq : splitChild? row12133Orientation.signs box12133_3_gram122_left 0 0 1 8 (136349961869815) true = box12133_3_gram123_right := by decide +kernel

private def box12133_3_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram123_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031))).map Grid.toRows)
private def box12133_3_gram124_run0 : Option (Grid 12) := box12133_3_gram124_run0Rows.map Grid.ofRows
private theorem box12133_3_gram124_run0_eq : (box12133_3_gram123_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031)) = box12133_3_gram124_run0 := by decide +kernel

private theorem box12133_3_gram124_run : box12133_3_gram123_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031) = box12133_3_gram124_run0 :=
  box12133_3_gram124_run0_eq

private def box12133_3_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram124_run0 0 0 4 8 (36422641835122) false).map Grid.toRows)
private def box12133_3_gram124_left : Option (Grid 12) := box12133_3_gram124_leftRows.map Grid.ofRows
private theorem box12133_3_gram124_left_eq : splitChild? row12133Orientation.signs box12133_3_gram124_run0 0 0 4 8 (36422641835122) false = box12133_3_gram124_left := by decide +kernel

private def box12133_3_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram124_run0 0 0 4 8 (36422641835122) true).map Grid.toRows)
private def box12133_3_gram124_right : Option (Grid 12) := box12133_3_gram124_rightRows.map Grid.ofRows
private theorem box12133_3_gram124_right_eq : splitChild? row12133Orientation.signs box12133_3_gram124_run0 0 0 4 8 (36422641835122) true = box12133_3_gram124_right := by decide +kernel

private def box12133_3_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram124_left.bind (run row12133Orientation.signs 17 0xba8551a4b58050a954b8a941a041b580421051b8b498b198b098918490844081a841))).map Grid.toRows)
private def box12133_3_gram125_run0 : Option (Grid 12) := box12133_3_gram125_run0Rows.map Grid.ofRows
private theorem box12133_3_gram125_run0_eq : (box12133_3_gram124_left.bind (run row12133Orientation.signs 17 0xba8551a4b58050a954b8a941a041b580421051b8b498b198b098918490844081a841)) = box12133_3_gram125_run0 := by decide +kernel

private theorem box12133_3_gram125_run : box12133_3_gram124_left.bind (run row12133Orientation.signs 17 0xba8551a4b58050a954b8a941a041b580421051b8b498b198b098918490844081a841) = box12133_3_gram125_run0 :=
  box12133_3_gram125_run0_eq

private def box12133_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram125_run0 0 0 1 10 (75714940659642) false).map Grid.toRows)
private def box12133_3_gram125_left : Option (Grid 12) := box12133_3_gram125_leftRows.map Grid.ofRows
private theorem box12133_3_gram125_left_eq : splitChild? row12133Orientation.signs box12133_3_gram125_run0 0 0 1 10 (75714940659642) false = box12133_3_gram125_left := by decide +kernel

private def box12133_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram125_run0 0 0 1 10 (75714940659642) true).map Grid.toRows)
private def box12133_3_gram125_right : Option (Grid 12) := box12133_3_gram125_rightRows.map Grid.ofRows
private theorem box12133_3_gram125_right_eq : splitChild? row12133Orientation.signs box12133_3_gram125_run0 0 0 1 10 (75714940659642) true = box12133_3_gram125_right := by decide +kernel

private def box12133_3_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram125_left.bind (run row12133Orientation.signs 28 0xb3212130b120321021baa2858243b052b2a142512130321021baa285824042a5ba85b5a154a151a950a954b882a5ba85b5a1ba81a941a841))).map Grid.toRows)
private def box12133_3_gram126_run0 : Option (Grid 12) := box12133_3_gram126_run0Rows.map Grid.ofRows
private theorem box12133_3_gram126_run0_eq : (box12133_3_gram125_left.bind (run row12133Orientation.signs 28 0xb3212130b120321021baa2858243b052b2a142512130321021baa285824042a5ba85b5a154a151a950a954b882a5ba85b5a1ba81a941a841)) = box12133_3_gram126_run0 := by decide +kernel

private theorem box12133_3_gram126_run : box12133_3_gram125_left.bind (run row12133Orientation.signs 28 0xb3212130b120321021baa2858243b052b2a142512130321021baa285824042a5ba85b5a154a151a950a954b882a5ba85b5a1ba81a941a841) = box12133_3_gram126_run0 :=
  box12133_3_gram126_run0_eq

def box12133_3_gram126 : Tree 12 := .close 28 0xb3212130b120321021baa2858243b052b2a142512130321021baa285824042a5ba85b5a154a151a950a954b882a5ba85b5a1ba81a941a841
private theorem box12133_3_gram126_checked : box12133_3_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram125_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram126_run (by decide +kernel)

private def box12133_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram125_right.bind (run row12133Orientation.signs 15 0x813080b990b8b052b5a1b2a1a25151a950a9ba85b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_3_gram127_run0 : Option (Grid 12) := box12133_3_gram127_run0Rows.map Grid.ofRows
private theorem box12133_3_gram127_run0_eq : (box12133_3_gram125_right.bind (run row12133Orientation.signs 15 0x813080b990b8b052b5a1b2a1a25151a950a9ba85b5a1ba81a941a841a041)) = box12133_3_gram127_run0 := by decide +kernel

private theorem box12133_3_gram127_run : box12133_3_gram125_right.bind (run row12133Orientation.signs 15 0x813080b990b8b052b5a1b2a1a25151a950a9ba85b5a1ba81a941a841a041) = box12133_3_gram127_run0 :=
  box12133_3_gram127_run0_eq

def box12133_3_gram127 : Tree 12 := .close 15 0x813080b990b8b052b5a1b2a1a25151a950a9ba85b5a1ba81a941a841a041
private theorem box12133_3_gram127_checked : box12133_3_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram125_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram127_run (by decide +kernel)

def box12133_3_gram125 : Tree 12 := .split 17 0xba8551a4b58050a954b8a941a041b580421051b8b498b198b098918490844081a841 1 10 (75714940659642) box12133_3_gram126 box12133_3_gram127
private theorem box12133_3_gram125_checked : box12133_3_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram124_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram125_run box12133_3_gram125_left_eq box12133_3_gram125_right_eq box12133_3_gram126_checked box12133_3_gram127_checked

private def box12133_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram124_right.bind (run row12133Orientation.signs 30 0xb13232b1b2a12130321021baba85b5a1a251ba41a84051a9ba8551a4b384b1845183a941a041a84054b8b498539893849184ba814381a0814081a841))).map Grid.toRows)
private def box12133_3_gram128_run0 : Option (Grid 12) := box12133_3_gram128_run0Rows.map Grid.ofRows
private theorem box12133_3_gram128_run0_eq : (box12133_3_gram124_right.bind (run row12133Orientation.signs 30 0xb13232b1b2a12130321021baba85b5a1a251ba41a84051a9ba8551a4b384b1845183a941a041a84054b8b498539893849184ba814381a0814081a841)) = box12133_3_gram128_run0 := by decide +kernel

private theorem box12133_3_gram128_run : box12133_3_gram124_right.bind (run row12133Orientation.signs 30 0xb13232b1b2a12130321021baba85b5a1a251ba41a84051a9ba8551a4b384b1845183a941a041a84054b8b498539893849184ba814381a0814081a841) = box12133_3_gram128_run0 :=
  box12133_3_gram128_run0_eq

def box12133_3_gram128 : Tree 12 := .close 30 0xb13232b1b2a12130321021baba85b5a1a251ba41a84051a9ba8551a4b384b1845183a941a041a84054b8b498539893849184ba814381a0814081a841
private theorem box12133_3_gram128_checked : box12133_3_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram124_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram128_run (by decide +kernel)

def box12133_3_gram124 : Tree 12 := .split 10 0xb580b098509890819031b1989384938143818031 4 8 (36422641835122) box12133_3_gram125 box12133_3_gram128
private theorem box12133_3_gram124_checked : box12133_3_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram123_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram124_run box12133_3_gram124_left_eq box12133_3_gram124_right_eq box12133_3_gram125_checked box12133_3_gram128_checked

private def box12133_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram123_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918493818031))).map Grid.toRows)
private def box12133_3_gram129_run0 : Option (Grid 12) := box12133_3_gram129_run0Rows.map Grid.ofRows
private theorem box12133_3_gram129_run0_eq : (box12133_3_gram123_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918493818031)) = box12133_3_gram129_run0 := by decide +kernel

private theorem box12133_3_gram129_run : box12133_3_gram123_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918493818031) = box12133_3_gram129_run0 :=
  box12133_3_gram129_run0_eq

private def box12133_3_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram129_run0 0 0 4 8 (36422641835122) false).map Grid.toRows)
private def box12133_3_gram129_left : Option (Grid 12) := box12133_3_gram129_leftRows.map Grid.ofRows
private theorem box12133_3_gram129_left_eq : splitChild? row12133Orientation.signs box12133_3_gram129_run0 0 0 4 8 (36422641835122) false = box12133_3_gram129_left := by decide +kernel

private def box12133_3_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram129_run0 0 0 4 8 (36422641835122) true).map Grid.toRows)
private def box12133_3_gram129_right : Option (Grid 12) := box12133_3_gram129_rightRows.map Grid.ofRows
private theorem box12133_3_gram129_right_eq : splitChild? row12133Orientation.signs box12133_3_gram129_run0 0 0 4 8 (36422641835122) true = box12133_3_gram129_right := by decide +kernel

private def box12133_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram129_left.bind (run row12133Orientation.signs 28 0x10b3b052b2a1b581a25151a950a9b3985098ba859381a941a04190314031b58051b8b198b09851a49384918490845483ba8143814081a841))).map Grid.toRows)
private def box12133_3_gram130_run0 : Option (Grid 12) := box12133_3_gram130_run0Rows.map Grid.ofRows
private theorem box12133_3_gram130_run0_eq : (box12133_3_gram129_left.bind (run row12133Orientation.signs 28 0x10b3b052b2a1b581a25151a950a9b3985098ba859381a941a04190314031b58051b8b198b09851a49384918490845483ba8143814081a841)) = box12133_3_gram130_run0 := by decide +kernel

private theorem box12133_3_gram130_run : box12133_3_gram129_left.bind (run row12133Orientation.signs 28 0x10b3b052b2a1b581a25151a950a9b3985098ba859381a941a04190314031b58051b8b198b09851a49384918490845483ba8143814081a841) = box12133_3_gram130_run0 :=
  box12133_3_gram130_run0_eq

def box12133_3_gram130 : Tree 12 := .close 28 0x10b3b052b2a1b581a25151a950a9b3985098ba859381a941a04190314031b58051b8b198b09851a49384918490845483ba8143814081a841
private theorem box12133_3_gram130_checked : box12133_3_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram129_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram130_run (by decide +kernel)

private def box12133_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram129_right.bind (run row12133Orientation.signs 26 0xb43242512130321021ba54b8ba85b5a154a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b49853989384ba814381a841))).map Grid.toRows)
private def box12133_3_gram131_run0 : Option (Grid 12) := box12133_3_gram131_run0Rows.map Grid.ofRows
private theorem box12133_3_gram131_run0_eq : (box12133_3_gram129_right.bind (run row12133Orientation.signs 26 0xb43242512130321021ba54b8ba85b5a154a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b49853989384ba814381a841)) = box12133_3_gram131_run0 := by decide +kernel

private theorem box12133_3_gram131_run : box12133_3_gram129_right.bind (run row12133Orientation.signs 26 0xb43242512130321021ba54b8ba85b5a154a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b49853989384ba814381a841) = box12133_3_gram131_run0 :=
  box12133_3_gram131_run0_eq

def box12133_3_gram131 : Tree 12 := .close 26 0xb43242512130321021ba54b8ba85b5a154a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b49853989384ba814381a841
private theorem box12133_3_gram131_checked : box12133_3_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram129_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram131_run (by decide +kernel)

def box12133_3_gram129 : Tree 12 := .split 11 0xb5805398b098938190819031b1989384918493818031 4 8 (36422641835122) box12133_3_gram130 box12133_3_gram131
private theorem box12133_3_gram129_checked : box12133_3_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram123_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram129_run box12133_3_gram129_left_eq box12133_3_gram129_right_eq box12133_3_gram130_checked box12133_3_gram131_checked

def box12133_3_gram123 : Tree 12 := .split 0 0x0 1 8 (136349961869815) box12133_3_gram124 box12133_3_gram129
private theorem box12133_3_gram123_checked : box12133_3_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram122_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram123_run box12133_3_gram123_left_eq box12133_3_gram123_right_eq box12133_3_gram124_checked box12133_3_gram129_checked

private theorem box12133_3_gram132_run : box12133_3_gram122_right.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram122_right :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram122_right

private def box12133_3_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram122_right 0 0 1 8 (136349961869815) false).map Grid.toRows)
private def box12133_3_gram132_left : Option (Grid 12) := box12133_3_gram132_leftRows.map Grid.ofRows
private theorem box12133_3_gram132_left_eq : splitChild? row12133Orientation.signs box12133_3_gram122_right 0 0 1 8 (136349961869815) false = box12133_3_gram132_left := by decide +kernel

private def box12133_3_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram122_right 0 0 1 8 (136349961869815) true).map Grid.toRows)
private def box12133_3_gram132_right : Option (Grid 12) := box12133_3_gram132_rightRows.map Grid.ofRows
private theorem box12133_3_gram132_right_eq : splitChild? row12133Orientation.signs box12133_3_gram122_right 0 0 1 8 (136349961869815) true = box12133_3_gram132_right := by decide +kernel

private def box12133_3_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram132_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031))).map Grid.toRows)
private def box12133_3_gram133_run0 : Option (Grid 12) := box12133_3_gram133_run0Rows.map Grid.ofRows
private theorem box12133_3_gram133_run0_eq : (box12133_3_gram132_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031)) = box12133_3_gram133_run0 := by decide +kernel

private theorem box12133_3_gram133_run : box12133_3_gram132_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031) = box12133_3_gram133_run0 :=
  box12133_3_gram133_run0_eq

private def box12133_3_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram133_run0 0 0 4 8 (36422641835122) false).map Grid.toRows)
private def box12133_3_gram133_left : Option (Grid 12) := box12133_3_gram133_leftRows.map Grid.ofRows
private theorem box12133_3_gram133_left_eq : splitChild? row12133Orientation.signs box12133_3_gram133_run0 0 0 4 8 (36422641835122) false = box12133_3_gram133_left := by decide +kernel

private def box12133_3_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram133_run0 0 0 4 8 (36422641835122) true).map Grid.toRows)
private def box12133_3_gram133_right : Option (Grid 12) := box12133_3_gram133_rightRows.map Grid.ofRows
private theorem box12133_3_gram133_right_eq : splitChild? row12133Orientation.signs box12133_3_gram133_run0 0 0 4 8 (36422641835122) true = box12133_3_gram133_right := by decide +kernel

private def box12133_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram133_left.bind (run row12133Orientation.signs 28 0x813080b990b8b052b2a1ba81b58190815081a2518031b19881a5ba8551a454b8b58050a9a941a04151b8b498b198b098918490844081a841))).map Grid.toRows)
private def box12133_3_gram134_run0 : Option (Grid 12) := box12133_3_gram134_run0Rows.map Grid.ofRows
private theorem box12133_3_gram134_run0_eq : (box12133_3_gram133_left.bind (run row12133Orientation.signs 28 0x813080b990b8b052b2a1ba81b58190815081a2518031b19881a5ba8551a454b8b58050a9a941a04151b8b498b198b098918490844081a841)) = box12133_3_gram134_run0 := by decide +kernel

private theorem box12133_3_gram134_run : box12133_3_gram133_left.bind (run row12133Orientation.signs 28 0x813080b990b8b052b2a1ba81b58190815081a2518031b19881a5ba8551a454b8b58050a9a941a04151b8b498b198b098918490844081a841) = box12133_3_gram134_run0 :=
  box12133_3_gram134_run0_eq

def box12133_3_gram134 : Tree 12 := .close 28 0x813080b990b8b052b2a1ba81b58190815081a2518031b19881a5ba8551a454b8b58050a9a941a04151b8b498b198b098918490844081a841
private theorem box12133_3_gram134_checked : box12133_3_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram133_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram134_run (by decide +kernel)

private def box12133_3_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram133_right.bind (run row12133Orientation.signs 32 0x218021308210321021ba82b5ba85b584b5a154a1b2a1a251ba4151a954b8ba8551a4b1845183a941b580a84054b8b4985398b098938491849084ba814381a0814081a841))).map Grid.toRows)
private def box12133_3_gram135_run0 : Option (Grid 12) := box12133_3_gram135_run0Rows.map Grid.ofRows
private theorem box12133_3_gram135_run0_eq : (box12133_3_gram133_right.bind (run row12133Orientation.signs 32 0x218021308210321021ba82b5ba85b584b5a154a1b2a1a251ba4151a954b8ba8551a4b1845183a941b580a84054b8b4985398b098938491849084ba814381a0814081a841)) = box12133_3_gram135_run0 := by decide +kernel

private def box12133_3_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram135_run0.bind (run row12133Orientation.signs 2 0x21802130))).map Grid.toRows)
private def box12133_3_gram135_run32 : Option (Grid 12) := box12133_3_gram135_run32Rows.map Grid.ofRows
private theorem box12133_3_gram135_run32_eq : (box12133_3_gram135_run0.bind (run row12133Orientation.signs 2 0x21802130)) = box12133_3_gram135_run32 := by decide +kernel

private theorem box12133_3_gram135_run : box12133_3_gram133_right.bind (run row12133Orientation.signs 34 0x218021308210321021ba82b5ba85b584b5a154a1b2a1a251ba4151a954b8ba8551a4b1845183a941b580a84054b8b4985398b098938491849084ba814381a0814081a841) = box12133_3_gram135_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x218021308210321021ba82b5ba85b584b5a154a1b2a1a251ba4151a954b8ba8551a4b1845183a941b580a84054b8b4985398b098938491849084ba814381a0814081a841 box12133_3_gram135_run0_eq (box12133_3_gram135_run32_eq)

def box12133_3_gram135 : Tree 12 := .close 34 0x218021308210321021ba82b5ba85b584b5a154a1b2a1a251ba4151a954b8ba8551a4b1845183a941b580a84054b8b4985398b098938491849084ba814381a0814081a841
private theorem box12133_3_gram135_checked : box12133_3_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram133_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram135_run (by decide +kernel)

def box12133_3_gram133 : Tree 12 := .split 10 0xb580b098509890819031b1989384938143818031 4 8 (36422641835122) box12133_3_gram134 box12133_3_gram135
private theorem box12133_3_gram133_checked : box12133_3_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram132_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram133_run box12133_3_gram133_left_eq box12133_3_gram133_right_eq box12133_3_gram134_checked box12133_3_gram135_checked

private def box12133_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram132_right.bind (run row12133Orientation.signs 12 0xb5805398b09893819081a9419031b1989384918443818031))).map Grid.toRows)
private def box12133_3_gram136_run0 : Option (Grid 12) := box12133_3_gram136_run0Rows.map Grid.ofRows
private theorem box12133_3_gram136_run0_eq : (box12133_3_gram132_right.bind (run row12133Orientation.signs 12 0xb5805398b09893819081a9419031b1989384918443818031)) = box12133_3_gram136_run0 := by decide +kernel

private theorem box12133_3_gram136_run : box12133_3_gram132_right.bind (run row12133Orientation.signs 12 0xb5805398b09893819081a9419031b1989384918443818031) = box12133_3_gram136_run0 :=
  box12133_3_gram136_run0_eq

private def box12133_3_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram136_run0 0 0 4 8 (36422641835122) false).map Grid.toRows)
private def box12133_3_gram136_left : Option (Grid 12) := box12133_3_gram136_leftRows.map Grid.ofRows
private theorem box12133_3_gram136_left_eq : splitChild? row12133Orientation.signs box12133_3_gram136_run0 0 0 4 8 (36422641835122) false = box12133_3_gram136_left := by decide +kernel

private def box12133_3_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram136_run0 0 0 4 8 (36422641835122) true).map Grid.toRows)
private def box12133_3_gram136_right : Option (Grid 12) := box12133_3_gram136_rightRows.map Grid.ofRows
private theorem box12133_3_gram136_right_eq : splitChild? row12133Orientation.signs box12133_3_gram136_run0 0 0 4 8 (36422641835122) true = box12133_3_gram136_right := by decide +kernel

private def box12133_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram136_left.bind (run row12133Orientation.signs 28 0xb3212130321021bab39832b5ba859385b5845384548354a1b2a1b5815381a251ba4151a951b8b498b198ba8551a491845483ba814381a841))).map Grid.toRows)
private def box12133_3_gram137_run0 : Option (Grid 12) := box12133_3_gram137_run0Rows.map Grid.ofRows
private theorem box12133_3_gram137_run0_eq : (box12133_3_gram136_left.bind (run row12133Orientation.signs 28 0xb3212130321021bab39832b5ba859385b5845384548354a1b2a1b5815381a251ba4151a951b8b498b198ba8551a491845483ba814381a841)) = box12133_3_gram137_run0 := by decide +kernel

private theorem box12133_3_gram137_run : box12133_3_gram136_left.bind (run row12133Orientation.signs 28 0xb3212130321021bab39832b5ba859385b5845384548354a1b2a1b5815381a251ba4151a951b8b498b198ba8551a491845483ba814381a841) = box12133_3_gram137_run0 :=
  box12133_3_gram137_run0_eq

def box12133_3_gram137 : Tree 12 := .close 28 0xb3212130321021bab39832b5ba859385b5845384548354a1b2a1b5815381a251ba4151a951b8b498b198ba8551a491845483ba814381a841
private theorem box12133_3_gram137_checked : box12133_3_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram136_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram137_run (by decide +kernel)

private def box12133_3_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram136_right.bind (run row12133Orientation.signs 31 0xb08440b3b052b5a1b2a150a1a251ba4151a9b19891a5ba8551a4b384b1845183a941a041b58054b8b4985398b0985098938491849084ba8143814081a841))).map Grid.toRows)
private def box12133_3_gram138_run0 : Option (Grid 12) := box12133_3_gram138_run0Rows.map Grid.ofRows
private theorem box12133_3_gram138_run0_eq : (box12133_3_gram136_right.bind (run row12133Orientation.signs 31 0xb08440b3b052b5a1b2a150a1a251ba4151a9b19891a5ba8551a4b384b1845183a941a041b58054b8b4985398b0985098938491849084ba8143814081a841)) = box12133_3_gram138_run0 := by decide +kernel

private theorem box12133_3_gram138_run : box12133_3_gram136_right.bind (run row12133Orientation.signs 31 0xb08440b3b052b5a1b2a150a1a251ba4151a9b19891a5ba8551a4b384b1845183a941a041b58054b8b4985398b0985098938491849084ba8143814081a841) = box12133_3_gram138_run0 :=
  box12133_3_gram138_run0_eq

def box12133_3_gram138 : Tree 12 := .close 31 0xb08440b3b052b5a1b2a150a1a251ba4151a9b19891a5ba8551a4b384b1845183a941a041b58054b8b4985398b0985098938491849084ba8143814081a841
private theorem box12133_3_gram138_checked : box12133_3_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram136_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram138_run (by decide +kernel)

def box12133_3_gram136 : Tree 12 := .split 12 0xb5805398b09893819081a9419031b1989384918443818031 4 8 (36422641835122) box12133_3_gram137 box12133_3_gram138
private theorem box12133_3_gram136_checked : box12133_3_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram132_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram136_run box12133_3_gram136_left_eq box12133_3_gram136_right_eq box12133_3_gram137_checked box12133_3_gram138_checked

def box12133_3_gram132 : Tree 12 := .split 0 0x0 1 8 (136349961869815) box12133_3_gram133 box12133_3_gram136
private theorem box12133_3_gram132_checked : box12133_3_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram122_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram132_run box12133_3_gram132_left_eq box12133_3_gram132_right_eq box12133_3_gram133_checked box12133_3_gram136_checked

def box12133_3_gram122 : Tree 12 := .split 1 0x9184 1 10 (87492275760242) box12133_3_gram123 box12133_3_gram132
private theorem box12133_3_gram122_checked : box12133_3_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram121_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram122_run box12133_3_gram122_left_eq box12133_3_gram122_right_eq box12133_3_gram123_checked box12133_3_gram132_checked

private def box12133_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram121_right.bind (run row12133Orientation.signs 2 0xb4984081))).map Grid.toRows)
private def box12133_3_gram139_run0 : Option (Grid 12) := box12133_3_gram139_run0Rows.map Grid.ofRows
private theorem box12133_3_gram139_run0_eq : (box12133_3_gram121_right.bind (run row12133Orientation.signs 2 0xb4984081)) = box12133_3_gram139_run0 := by decide +kernel

private theorem box12133_3_gram139_run : box12133_3_gram121_right.bind (run row12133Orientation.signs 2 0xb4984081) = box12133_3_gram139_run0 :=
  box12133_3_gram139_run0_eq

private def box12133_3_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram139_run0 0 0 1 10 (87492275760242) false).map Grid.toRows)
private def box12133_3_gram139_left : Option (Grid 12) := box12133_3_gram139_leftRows.map Grid.ofRows
private theorem box12133_3_gram139_left_eq : splitChild? row12133Orientation.signs box12133_3_gram139_run0 0 0 1 10 (87492275760242) false = box12133_3_gram139_left := by decide +kernel

private def box12133_3_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram139_run0 0 0 1 10 (87492275760242) true).map Grid.toRows)
private def box12133_3_gram139_right : Option (Grid 12) := box12133_3_gram139_rightRows.map Grid.ofRows
private theorem box12133_3_gram139_right_eq : splitChild? row12133Orientation.signs box12133_3_gram139_run0 0 0 1 10 (87492275760242) true = box12133_3_gram139_right := by decide +kernel

private def box12133_3_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram139_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_3_gram140_run0 : Option (Grid 12) := box12133_3_gram140_run0Rows.map Grid.ofRows
private theorem box12133_3_gram140_run0_eq : (box12133_3_gram139_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_3_gram140_run0 := by decide +kernel

private theorem box12133_3_gram140_run : box12133_3_gram139_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_3_gram140_run0 :=
  box12133_3_gram140_run0_eq

private def box12133_3_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram140_run0 0 0 1 8 (136349961869815) false).map Grid.toRows)
private def box12133_3_gram140_left : Option (Grid 12) := box12133_3_gram140_leftRows.map Grid.ofRows
private theorem box12133_3_gram140_left_eq : splitChild? row12133Orientation.signs box12133_3_gram140_run0 0 0 1 8 (136349961869815) false = box12133_3_gram140_left := by decide +kernel

private def box12133_3_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram140_run0 0 0 1 8 (136349961869815) true).map Grid.toRows)
private def box12133_3_gram140_right : Option (Grid 12) := box12133_3_gram140_rightRows.map Grid.ofRows
private theorem box12133_3_gram140_right_eq : splitChild? row12133Orientation.signs box12133_3_gram140_run0 0 0 1 8 (136349961869815) true = box12133_3_gram140_right := by decide +kernel

private def box12133_3_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram140_left.bind (run row12133Orientation.signs 32 0x72b1b731b3212130b120321021b772b6b062b7a1b27172b6ba85b7a1b5a1ba71b2715180519872b6ba8551a4b7a1a84054b85098ba85908460b3b243ba41a041b731b580a8404210b19890b4ba84b3849184b08443814081a8418031))).map Grid.toRows)
private def box12133_3_gram141_run0 : Option (Grid 12) := box12133_3_gram141_run0Rows.map Grid.ofRows
private theorem box12133_3_gram141_run0_eq : (box12133_3_gram140_left.bind (run row12133Orientation.signs 32 0x72b1b731b3212130b120321021b772b6b062b7a1b27172b6ba85b7a1b5a1ba71b2715180519872b6ba8551a4b7a1a84054b85098ba85908460b3b243ba41a041b731b580a8404210b19890b4ba84b3849184b08443814081a8418031)) = box12133_3_gram141_run0 := by decide +kernel

private def box12133_3_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram141_run0.bind (run row12133Orientation.signs 14 0x72b1b731b3212130b120321021b772b6b062b7a1b27172b6ba85b7a1))).map Grid.toRows)
private def box12133_3_gram141_run32 : Option (Grid 12) := box12133_3_gram141_run32Rows.map Grid.ofRows
private theorem box12133_3_gram141_run32_eq : (box12133_3_gram141_run0.bind (run row12133Orientation.signs 14 0x72b1b731b3212130b120321021b772b6b062b7a1b27172b6ba85b7a1)) = box12133_3_gram141_run32 := by decide +kernel

private theorem box12133_3_gram141_run : box12133_3_gram140_left.bind (run row12133Orientation.signs 46 0x72b1b731b3212130b120321021b772b6b062b7a1b27172b6ba85b7a1b5a1ba71b2715180519872b6ba8551a4b7a1a84054b85098ba85908460b3b243ba41a041b731b580a8404210b19890b4ba84b3849184b08443814081a8418031) = box12133_3_gram141_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0x72b1b731b3212130b120321021b772b6b062b7a1b27172b6ba85b7a1b5a1ba71b2715180519872b6ba8551a4b7a1a84054b85098ba85908460b3b243ba41a041b731b580a8404210b19890b4ba84b3849184b08443814081a8418031 box12133_3_gram141_run0_eq (box12133_3_gram141_run32_eq)

def box12133_3_gram141 : Tree 12 := .close 46 0x72b1b731b3212130b120321021b772b6b062b7a1b27172b6ba85b7a1b5a1ba71b2715180519872b6ba8551a4b7a1a84054b85098ba85908460b3b243ba41a041b731b580a8404210b19890b4ba84b3849184b08443814081a8418031
private theorem box12133_3_gram141_checked : box12133_3_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram140_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram141_run (by decide +kernel)

private def box12133_3_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram140_right.bind (run row12133Orientation.signs 32 0xb43242a1a25142512130321021baba8551a4b5a154a1a25154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_3_gram142_run0 : Option (Grid 12) := box12133_3_gram142_run0Rows.map Grid.ofRows
private theorem box12133_3_gram142_run0_eq : (box12133_3_gram140_right.bind (run row12133Orientation.signs 32 0xb43242a1a25142512130321021baba8551a4b5a154a1a25154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031)) = box12133_3_gram142_run0 := by decide +kernel

private def box12133_3_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram142_run0.bind (run row12133Orientation.signs 16 0xb43242a1a25142512130321021baba8551a4b5a154a1a25154b851a4b5a154b8))).map Grid.toRows)
private def box12133_3_gram142_run32 : Option (Grid 12) := box12133_3_gram142_run32Rows.map Grid.ofRows
private theorem box12133_3_gram142_run32_eq : (box12133_3_gram142_run0.bind (run row12133Orientation.signs 16 0xb43242a1a25142512130321021baba8551a4b5a154a1a25154b851a4b5a154b8)) = box12133_3_gram142_run32 := by decide +kernel

private theorem box12133_3_gram142_run : box12133_3_gram140_right.bind (run row12133Orientation.signs 48 0xb43242a1a25142512130321021baba8551a4b5a154a1a25154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031) = box12133_3_gram142_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0xb43242a1a25142512130321021baba8551a4b5a154a1a25154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031 box12133_3_gram142_run0_eq (box12133_3_gram142_run32_eq)

def box12133_3_gram142 : Tree 12 := .close 48 0xb43242a1a25142512130321021baba8551a4b5a154a1a25154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031
private theorem box12133_3_gram142_checked : box12133_3_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram140_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram142_run (by decide +kernel)

def box12133_3_gram140 : Tree 12 := .split 2 0x42a1a041 1 8 (136349961869815) box12133_3_gram141 box12133_3_gram142
private theorem box12133_3_gram140_checked : box12133_3_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram139_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram140_run box12133_3_gram140_left_eq box12133_3_gram140_right_eq box12133_3_gram141_checked box12133_3_gram142_checked

private theorem box12133_3_gram143_run : box12133_3_gram139_right.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram139_right :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram139_right

private def box12133_3_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram139_right 0 0 1 8 (136349961869815) false).map Grid.toRows)
private def box12133_3_gram143_left : Option (Grid 12) := box12133_3_gram143_leftRows.map Grid.ofRows
private theorem box12133_3_gram143_left_eq : splitChild? row12133Orientation.signs box12133_3_gram139_right 0 0 1 8 (136349961869815) false = box12133_3_gram143_left := by decide +kernel

private def box12133_3_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram139_right 0 0 1 8 (136349961869815) true).map Grid.toRows)
private def box12133_3_gram143_right : Option (Grid 12) := box12133_3_gram143_rightRows.map Grid.ofRows
private theorem box12133_3_gram143_right_eq : splitChild? row12133Orientation.signs box12133_3_gram139_right 0 0 1 8 (136349961869815) true = box12133_3_gram143_right := by decide +kernel

private def box12133_3_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram143_left.bind (run row12133Orientation.signs 32 0xa2b1b2a1a251ba4151b8b1989185b1a451a454b8b598ba85b5a1ba415198b1a451a49580a84054b8ba859084a0419031b580ba849384b1849184b08443814081a8418031))).map Grid.toRows)
private def box12133_3_gram144_run0 : Option (Grid 12) := box12133_3_gram144_run0Rows.map Grid.ofRows
private theorem box12133_3_gram144_run0_eq : (box12133_3_gram143_left.bind (run row12133Orientation.signs 32 0xa2b1b2a1a251ba4151b8b1989185b1a451a454b8b598ba85b5a1ba415198b1a451a49580a84054b8ba859084a0419031b580ba849384b1849184b08443814081a8418031)) = box12133_3_gram144_run0 := by decide +kernel

private def box12133_3_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram144_run0.bind (run row12133Orientation.signs 2 0xa2b1b2a1))).map Grid.toRows)
private def box12133_3_gram144_run32 : Option (Grid 12) := box12133_3_gram144_run32Rows.map Grid.ofRows
private theorem box12133_3_gram144_run32_eq : (box12133_3_gram144_run0.bind (run row12133Orientation.signs 2 0xa2b1b2a1)) = box12133_3_gram144_run32 := by decide +kernel

private theorem box12133_3_gram144_run : box12133_3_gram143_left.bind (run row12133Orientation.signs 34 0xa2b1b2a1a251ba4151b8b1989185b1a451a454b8b598ba85b5a1ba415198b1a451a49580a84054b8ba859084a0419031b580ba849384b1849184b08443814081a8418031) = box12133_3_gram144_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xa2b1b2a1a251ba4151b8b1989185b1a451a454b8b598ba85b5a1ba415198b1a451a49580a84054b8ba859084a0419031b580ba849384b1849184b08443814081a8418031 box12133_3_gram144_run0_eq (box12133_3_gram144_run32_eq)

def box12133_3_gram144 : Tree 12 := .close 34 0xa2b1b2a1a251ba4151b8b1989185b1a451a454b8b598ba85b5a1ba415198b1a451a49580a84054b8ba859084a0419031b580ba849384b1849184b08443814081a8418031
private theorem box12133_3_gram144_checked : box12133_3_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram143_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram144_run (by decide +kernel)

private def box12133_3_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram143_right.bind (run row12133Orientation.signs 26 0x984181b991b89185b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_3_gram145_run0 : Option (Grid 12) := box12133_3_gram145_run0Rows.map Grid.ofRows
private theorem box12133_3_gram145_run0_eq : (box12133_3_gram143_right.bind (run row12133Orientation.signs 26 0x984181b991b89185b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031)) = box12133_3_gram145_run0 := by decide +kernel

private theorem box12133_3_gram145_run : box12133_3_gram143_right.bind (run row12133Orientation.signs 26 0x984181b991b89185b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031) = box12133_3_gram145_run0 :=
  box12133_3_gram145_run0_eq

def box12133_3_gram145 : Tree 12 := .close 26 0x984181b991b89185b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031
private theorem box12133_3_gram145_checked : box12133_3_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram143_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram145_run (by decide +kernel)

def box12133_3_gram143 : Tree 12 := .split 0 0x0 1 8 (136349961869815) box12133_3_gram144 box12133_3_gram145
private theorem box12133_3_gram143_checked : box12133_3_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram139_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram143_run box12133_3_gram143_left_eq box12133_3_gram143_right_eq box12133_3_gram144_checked box12133_3_gram145_checked

def box12133_3_gram139 : Tree 12 := .split 2 0xb4984081 1 10 (87492275760242) box12133_3_gram140 box12133_3_gram143
private theorem box12133_3_gram139_checked : box12133_3_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram121_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram139_run box12133_3_gram139_left_eq box12133_3_gram139_right_eq box12133_3_gram140_checked box12133_3_gram143_checked

def box12133_3_gram121 : Tree 12 := .split 0 0x0 4 8 (56017018513603) box12133_3_gram122 box12133_3_gram139
private theorem box12133_3_gram121_checked : box12133_3_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram120_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram121_run box12133_3_gram121_left_eq box12133_3_gram121_right_eq box12133_3_gram122_checked box12133_3_gram139_checked

private def box12133_3_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram120_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_3_gram146_run0 : Option (Grid 12) := box12133_3_gram146_run0Rows.map Grid.ofRows
private theorem box12133_3_gram146_run0_eq : (box12133_3_gram120_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_3_gram146_run0 := by decide +kernel

private theorem box12133_3_gram146_run : box12133_3_gram120_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_3_gram146_run0 :=
  box12133_3_gram146_run0_eq

private def box12133_3_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram146_run0 0 0 4 8 (60581678151844) false).map Grid.toRows)
private def box12133_3_gram146_left : Option (Grid 12) := box12133_3_gram146_leftRows.map Grid.ofRows
private theorem box12133_3_gram146_left_eq : splitChild? row12133Orientation.signs box12133_3_gram146_run0 0 0 4 8 (60581678151844) false = box12133_3_gram146_left := by decide +kernel

private def box12133_3_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram146_run0 0 0 4 8 (60581678151844) true).map Grid.toRows)
private def box12133_3_gram146_right : Option (Grid 12) := box12133_3_gram146_rightRows.map Grid.ofRows
private theorem box12133_3_gram146_right_eq : splitChild? row12133Orientation.signs box12133_3_gram146_run0 0 0 4 8 (60581678151844) true = box12133_3_gram146_right := by decide +kernel

private def box12133_3_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram146_left.bind (run row12133Orientation.signs 16 0x51a454b85183b5805398b084938140818031403181434381b498918481434381))).map Grid.toRows)
private def box12133_3_gram147_run0 : Option (Grid 12) := box12133_3_gram147_run0Rows.map Grid.ofRows
private theorem box12133_3_gram147_run0_eq : (box12133_3_gram146_left.bind (run row12133Orientation.signs 16 0x51a454b85183b5805398b084938140818031403181434381b498918481434381)) = box12133_3_gram147_run0 := by decide +kernel

private theorem box12133_3_gram147_run : box12133_3_gram146_left.bind (run row12133Orientation.signs 16 0x51a454b85183b5805398b084938140818031403181434381b498918481434381) = box12133_3_gram147_run0 :=
  box12133_3_gram147_run0_eq

private def box12133_3_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram147_run0 0 0 1 10 (87492275760242) false).map Grid.toRows)
private def box12133_3_gram147_left : Option (Grid 12) := box12133_3_gram147_leftRows.map Grid.ofRows
private theorem box12133_3_gram147_left_eq : splitChild? row12133Orientation.signs box12133_3_gram147_run0 0 0 1 10 (87492275760242) false = box12133_3_gram147_left := by decide +kernel

private def box12133_3_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram147_run0 0 0 1 10 (87492275760242) true).map Grid.toRows)
private def box12133_3_gram147_right : Option (Grid 12) := box12133_3_gram147_rightRows.map Grid.ofRows
private theorem box12133_3_gram147_right_eq : splitChild? row12133Orientation.signs box12133_3_gram147_run0 0 0 1 10 (87492275760242) true = box12133_3_gram147_right := by decide +kernel

private def box12133_3_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram147_left.bind (run row12133Orientation.signs 6 0x1085519454a1548151a9a941))).map Grid.toRows)
private def box12133_3_gram148_run0 : Option (Grid 12) := box12133_3_gram148_run0Rows.map Grid.ofRows
private theorem box12133_3_gram148_run0_eq : (box12133_3_gram147_left.bind (run row12133Orientation.signs 6 0x1085519454a1548151a9a941)) = box12133_3_gram148_run0 := by decide +kernel

private theorem box12133_3_gram148_run : box12133_3_gram147_left.bind (run row12133Orientation.signs 6 0x1085519454a1548151a9a941) = box12133_3_gram148_run0 :=
  box12133_3_gram148_run0_eq

def box12133_3_gram148 : Tree 12 := .close 6 0x1085519454a1548151a9a941
private theorem box12133_3_gram148_checked : box12133_3_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram147_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram148_run (by decide +kernel)

private def box12133_3_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram147_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941))).map Grid.toRows)
private def box12133_3_gram149_run0 : Option (Grid 12) := box12133_3_gram149_run0Rows.map Grid.ofRows
private theorem box12133_3_gram149_run0_eq : (box12133_3_gram147_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941)) = box12133_3_gram149_run0 := by decide +kernel

private theorem box12133_3_gram149_run : box12133_3_gram147_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941) = box12133_3_gram149_run0 :=
  box12133_3_gram149_run0_eq

def box12133_3_gram149 : Tree 12 := .close 4 0x805151a951a4a941
private theorem box12133_3_gram149_checked : box12133_3_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram147_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram149_run (by decide +kernel)

def box12133_3_gram147 : Tree 12 := .split 16 0x51a454b85183b5805398b084938140818031403181434381b498918481434381 1 10 (87492275760242) box12133_3_gram148 box12133_3_gram149
private theorem box12133_3_gram147_checked : box12133_3_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram146_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram147_run box12133_3_gram147_left_eq box12133_3_gram147_right_eq box12133_3_gram148_checked box12133_3_gram149_checked

private def box12133_3_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram146_right.bind (run row12133Orientation.signs 6 0xb580b0844031b49891844381))).map Grid.toRows)
private def box12133_3_gram150_run0 : Option (Grid 12) := box12133_3_gram150_run0Rows.map Grid.ofRows
private theorem box12133_3_gram150_run0_eq : (box12133_3_gram146_right.bind (run row12133Orientation.signs 6 0xb580b0844031b49891844381)) = box12133_3_gram150_run0 := by decide +kernel

private theorem box12133_3_gram150_run : box12133_3_gram146_right.bind (run row12133Orientation.signs 6 0xb580b0844031b49891844381) = box12133_3_gram150_run0 :=
  box12133_3_gram150_run0_eq

private def box12133_3_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram150_run0 0 0 1 10 (87492275760242) false).map Grid.toRows)
private def box12133_3_gram150_left : Option (Grid 12) := box12133_3_gram150_leftRows.map Grid.ofRows
private theorem box12133_3_gram150_left_eq : splitChild? row12133Orientation.signs box12133_3_gram150_run0 0 0 1 10 (87492275760242) false = box12133_3_gram150_left := by decide +kernel

private def box12133_3_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram150_run0 0 0 1 10 (87492275760242) true).map Grid.toRows)
private def box12133_3_gram150_right : Option (Grid 12) := box12133_3_gram150_rightRows.map Grid.ofRows
private theorem box12133_3_gram150_right_eq : splitChild? row12133Orientation.signs box12133_3_gram150_run0 0 0 1 10 (87492275760242) true = box12133_3_gram150_right := by decide +kernel

private theorem box12133_3_gram151_run : box12133_3_gram150_left.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram150_left :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram150_left

private def box12133_3_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram150_left 0 0 1 8 (182293738467435) false).map Grid.toRows)
private def box12133_3_gram151_left : Option (Grid 12) := box12133_3_gram151_leftRows.map Grid.ofRows
private theorem box12133_3_gram151_left_eq : splitChild? row12133Orientation.signs box12133_3_gram150_left 0 0 1 8 (182293738467435) false = box12133_3_gram151_left := by decide +kernel

private def box12133_3_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram150_left 0 0 1 8 (182293738467435) true).map Grid.toRows)
private def box12133_3_gram151_right : Option (Grid 12) := box12133_3_gram151_rightRows.map Grid.ofRows
private theorem box12133_3_gram151_right_eq : splitChild? row12133Orientation.signs box12133_3_gram150_left 0 0 1 8 (182293738467435) true = box12133_3_gram151_right := by decide +kernel

private def box12133_3_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram151_left.bind (run row12133Orientation.signs 9 0xb580b08451835398ba8493844381a8418031))).map Grid.toRows)
private def box12133_3_gram152_run0 : Option (Grid 12) := box12133_3_gram152_run0Rows.map Grid.ofRows
private theorem box12133_3_gram152_run0_eq : (box12133_3_gram151_left.bind (run row12133Orientation.signs 9 0xb580b08451835398ba8493844381a8418031)) = box12133_3_gram152_run0 := by decide +kernel

private theorem box12133_3_gram152_run : box12133_3_gram151_left.bind (run row12133Orientation.signs 9 0xb580b08451835398ba8493844381a8418031) = box12133_3_gram152_run0 :=
  box12133_3_gram152_run0_eq

private def box12133_3_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram152_run0 0 0 4 8 (77893725011204) false).map Grid.toRows)
private def box12133_3_gram152_left : Option (Grid 12) := box12133_3_gram152_leftRows.map Grid.ofRows
private theorem box12133_3_gram152_left_eq : splitChild? row12133Orientation.signs box12133_3_gram152_run0 0 0 4 8 (77893725011204) false = box12133_3_gram152_left := by decide +kernel

private def box12133_3_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram152_run0 0 0 4 8 (77893725011204) true).map Grid.toRows)
private def box12133_3_gram152_right : Option (Grid 12) := box12133_3_gram152_rightRows.map Grid.ofRows
private theorem box12133_3_gram152_right_eq : splitChild? row12133Orientation.signs box12133_3_gram152_run0 0 0 4 8 (77893725011204) true = box12133_3_gram152_right := by decide +kernel

private def box12133_3_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram152_left.bind (run row12133Orientation.signs 17 0xb1a5ba85b1a451a4548343b1b5a1ba41b4985398b198ba85b384938491844381a841))).map Grid.toRows)
private def box12133_3_gram153_run0 : Option (Grid 12) := box12133_3_gram153_run0Rows.map Grid.ofRows
private theorem box12133_3_gram153_run0_eq : (box12133_3_gram152_left.bind (run row12133Orientation.signs 17 0xb1a5ba85b1a451a4548343b1b5a1ba41b4985398b198ba85b384938491844381a841)) = box12133_3_gram153_run0 := by decide +kernel

private theorem box12133_3_gram153_run : box12133_3_gram152_left.bind (run row12133Orientation.signs 17 0xb1a5ba85b1a451a4548343b1b5a1ba41b4985398b198ba85b384938491844381a841) = box12133_3_gram153_run0 :=
  box12133_3_gram153_run0_eq

def box12133_3_gram153 : Tree 12 := .close 17 0xb1a5ba85b1a451a4548343b1b5a1ba41b4985398b198ba85b384938491844381a841
private theorem box12133_3_gram153_checked : box12133_3_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram152_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram153_run (by decide +kernel)

private def box12133_3_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram152_right.bind (run row12133Orientation.signs 11 0xba41ba85a8b4b1a4b5a1ba41b498b198ba859184a841))).map Grid.toRows)
private def box12133_3_gram154_run0 : Option (Grid 12) := box12133_3_gram154_run0Rows.map Grid.ofRows
private theorem box12133_3_gram154_run0_eq : (box12133_3_gram152_right.bind (run row12133Orientation.signs 11 0xba41ba85a8b4b1a4b5a1ba41b498b198ba859184a841)) = box12133_3_gram154_run0 := by decide +kernel

private theorem box12133_3_gram154_run : box12133_3_gram152_right.bind (run row12133Orientation.signs 11 0xba41ba85a8b4b1a4b5a1ba41b498b198ba859184a841) = box12133_3_gram154_run0 :=
  box12133_3_gram154_run0_eq

def box12133_3_gram154 : Tree 12 := .close 11 0xba41ba85a8b4b1a4b5a1ba41b498b198ba859184a841
private theorem box12133_3_gram154_checked : box12133_3_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram152_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram154_run (by decide +kernel)

def box12133_3_gram152 : Tree 12 := .split 9 0xb580b08451835398ba8493844381a8418031 4 8 (77893725011204) box12133_3_gram153 box12133_3_gram154
private theorem box12133_3_gram152_checked : box12133_3_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram151_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram152_run box12133_3_gram152_left_eq box12133_3_gram152_right_eq box12133_3_gram153_checked box12133_3_gram154_checked

private def box12133_3_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram151_right.bind (run row12133Orientation.signs 23 0x108551a454b8b5a1b580ba8551a4b043ba41403154b8ba94b38443b1a941b580b19851989184b0844083a8418031))).map Grid.toRows)
private def box12133_3_gram155_run0 : Option (Grid 12) := box12133_3_gram155_run0Rows.map Grid.ofRows
private theorem box12133_3_gram155_run0_eq : (box12133_3_gram151_right.bind (run row12133Orientation.signs 23 0x108551a454b8b5a1b580ba8551a4b043ba41403154b8ba94b38443b1a941b580b19851989184b0844083a8418031)) = box12133_3_gram155_run0 := by decide +kernel

private theorem box12133_3_gram155_run : box12133_3_gram151_right.bind (run row12133Orientation.signs 23 0x108551a454b8b5a1b580ba8551a4b043ba41403154b8ba94b38443b1a941b580b19851989184b0844083a8418031) = box12133_3_gram155_run0 :=
  box12133_3_gram155_run0_eq

def box12133_3_gram155 : Tree 12 := .close 23 0x108551a454b8b5a1b580ba8551a4b043ba41403154b8ba94b38443b1a941b580b19851989184b0844083a8418031
private theorem box12133_3_gram155_checked : box12133_3_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram151_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram155_run (by decide +kernel)

def box12133_3_gram151 : Tree 12 := .split 0 0x0 1 8 (182293738467435) box12133_3_gram152 box12133_3_gram155
private theorem box12133_3_gram151_checked : box12133_3_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram150_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram151_run box12133_3_gram151_left_eq box12133_3_gram151_right_eq box12133_3_gram152_checked box12133_3_gram155_checked

private def box12133_3_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram150_right.bind (run row12133Orientation.signs 2 0xba94a941))).map Grid.toRows)
private def box12133_3_gram156_run0 : Option (Grid 12) := box12133_3_gram156_run0Rows.map Grid.ofRows
private theorem box12133_3_gram156_run0_eq : (box12133_3_gram150_right.bind (run row12133Orientation.signs 2 0xba94a941)) = box12133_3_gram156_run0 := by decide +kernel

private theorem box12133_3_gram156_run : box12133_3_gram150_right.bind (run row12133Orientation.signs 2 0xba94a941) = box12133_3_gram156_run0 :=
  box12133_3_gram156_run0_eq

private def box12133_3_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram156_run0 0 0 1 8 (182293738467435) false).map Grid.toRows)
private def box12133_3_gram156_left : Option (Grid 12) := box12133_3_gram156_leftRows.map Grid.ofRows
private theorem box12133_3_gram156_left_eq : splitChild? row12133Orientation.signs box12133_3_gram156_run0 0 0 1 8 (182293738467435) false = box12133_3_gram156_left := by decide +kernel

private def box12133_3_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram156_run0 0 0 1 8 (182293738467435) true).map Grid.toRows)
private def box12133_3_gram156_right : Option (Grid 12) := box12133_3_gram156_rightRows.map Grid.ofRows
private theorem box12133_3_gram156_right_eq : splitChild? row12133Orientation.signs box12133_3_gram156_run0 0 0 1 8 (182293738467435) true = box12133_3_gram156_right := by decide +kernel

private def box12133_3_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram156_left.bind (run row12133Orientation.signs 27 0x51a451ba54b8ba85a8b1b5a1ba41b580b1a451a4b03154b8ba85b1a4b580ba85b08451834031b580b198b384b08443814081a8418031))).map Grid.toRows)
private def box12133_3_gram157_run0 : Option (Grid 12) := box12133_3_gram157_run0Rows.map Grid.ofRows
private theorem box12133_3_gram157_run0_eq : (box12133_3_gram156_left.bind (run row12133Orientation.signs 27 0x51a451ba54b8ba85a8b1b5a1ba41b580b1a451a4b03154b8ba85b1a4b580ba85b08451834031b580b198b384b08443814081a8418031)) = box12133_3_gram157_run0 := by decide +kernel

private theorem box12133_3_gram157_run : box12133_3_gram156_left.bind (run row12133Orientation.signs 27 0x51a451ba54b8ba85a8b1b5a1ba41b580b1a451a4b03154b8ba85b1a4b580ba85b08451834031b580b198b384b08443814081a8418031) = box12133_3_gram157_run0 :=
  box12133_3_gram157_run0_eq

def box12133_3_gram157 : Tree 12 := .close 27 0x51a451ba54b8ba85a8b1b5a1ba41b580b1a451a4b03154b8ba85b1a4b580ba85b08451834031b580b198b384b08443814081a8418031
private theorem box12133_3_gram157_checked : box12133_3_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram156_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram157_run (by decide +kernel)

private def box12133_3_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram156_right.bind (run row12133Orientation.signs 26 0xba51ba41b58051baba85a8b4b1a451a4b04343b1ba41403154b8ba85b1a4b580b1985198ba85b3849184b08440834381a8418031))).map Grid.toRows)
private def box12133_3_gram158_run0 : Option (Grid 12) := box12133_3_gram158_run0Rows.map Grid.ofRows
private theorem box12133_3_gram158_run0_eq : (box12133_3_gram156_right.bind (run row12133Orientation.signs 26 0xba51ba41b58051baba85a8b4b1a451a4b04343b1ba41403154b8ba85b1a4b580b1985198ba85b3849184b08440834381a8418031)) = box12133_3_gram158_run0 := by decide +kernel

private theorem box12133_3_gram158_run : box12133_3_gram156_right.bind (run row12133Orientation.signs 26 0xba51ba41b58051baba85a8b4b1a451a4b04343b1ba41403154b8ba85b1a4b580b1985198ba85b3849184b08440834381a8418031) = box12133_3_gram158_run0 :=
  box12133_3_gram158_run0_eq

def box12133_3_gram158 : Tree 12 := .close 26 0xba51ba41b58051baba85a8b4b1a451a4b04343b1ba41403154b8ba85b1a4b580b1985198ba85b3849184b08440834381a8418031
private theorem box12133_3_gram158_checked : box12133_3_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram156_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram158_run (by decide +kernel)

def box12133_3_gram156 : Tree 12 := .split 2 0xba94a941 1 8 (182293738467435) box12133_3_gram157 box12133_3_gram158
private theorem box12133_3_gram156_checked : box12133_3_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram150_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram156_run box12133_3_gram156_left_eq box12133_3_gram156_right_eq box12133_3_gram157_checked box12133_3_gram158_checked

def box12133_3_gram150 : Tree 12 := .split 6 0xb580b0844031b49891844381 1 10 (87492275760242) box12133_3_gram151 box12133_3_gram156
private theorem box12133_3_gram150_checked : box12133_3_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram146_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram150_run box12133_3_gram150_left_eq box12133_3_gram150_right_eq box12133_3_gram151_checked box12133_3_gram156_checked

def box12133_3_gram146 : Tree 12 := .split 1 0x8431 4 8 (60581678151844) box12133_3_gram147 box12133_3_gram150
private theorem box12133_3_gram146_checked : box12133_3_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram120_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram146_run box12133_3_gram146_left_eq box12133_3_gram146_right_eq box12133_3_gram147_checked box12133_3_gram150_checked

def box12133_3_gram120 : Tree 12 := .split 0 0x0 1 8 (159321850168625) box12133_3_gram121 box12133_3_gram146
theorem box12133_3_gram120_checked : box12133_3_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram60_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram120_run box12133_3_gram120_left_eq box12133_3_gram120_right_eq box12133_3_gram121_checked box12133_3_gram146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
