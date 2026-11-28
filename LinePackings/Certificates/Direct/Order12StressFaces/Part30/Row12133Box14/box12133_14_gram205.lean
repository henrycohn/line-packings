module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_14_gram205_run : box12133_14_gram204_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram204_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram204_left

private def box12133_14_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram204_left 0 0 4 8 (66341232893706) false).map Grid.toRows)
private def box12133_14_gram205_left : Option (Grid 12) := box12133_14_gram205_leftRows.map Grid.ofRows
private theorem box12133_14_gram205_left_eq : splitChild? row12133Orientation.signs box12133_14_gram204_left 0 0 4 8 (66341232893706) false = box12133_14_gram205_left := by decide +kernel

private def box12133_14_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram204_left 0 0 4 8 (66341232893706) true).map Grid.toRows)
private def box12133_14_gram205_right : Option (Grid 12) := box12133_14_gram205_rightRows.map Grid.ofRows
private theorem box12133_14_gram205_right_eq : splitChild? row12133Orientation.signs box12133_14_gram204_left 0 0 4 8 (66341232893706) true = box12133_14_gram205_right := by decide +kernel

private def box12133_14_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram205_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_14_gram206_run0 : Option (Grid 12) := box12133_14_gram206_run0Rows.map Grid.ofRows
private theorem box12133_14_gram206_run0_eq : (box12133_14_gram205_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_14_gram206_run0 := by decide +kernel

private theorem box12133_14_gram206_run : box12133_14_gram205_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_14_gram206_run0 :=
  box12133_14_gram206_run0_eq

private def box12133_14_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram206_run0 0 0 1 10 (96485009565133) false).map Grid.toRows)
private def box12133_14_gram206_left : Option (Grid 12) := box12133_14_gram206_leftRows.map Grid.ofRows
private theorem box12133_14_gram206_left_eq : splitChild? row12133Orientation.signs box12133_14_gram206_run0 0 0 1 10 (96485009565133) false = box12133_14_gram206_left := by decide +kernel

private def box12133_14_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram206_run0 0 0 1 10 (96485009565133) true).map Grid.toRows)
private def box12133_14_gram206_right : Option (Grid 12) := box12133_14_gram206_rightRows.map Grid.ofRows
private theorem box12133_14_gram206_right_eq : splitChild? row12133Orientation.signs box12133_14_gram206_run0 0 0 1 10 (96485009565133) true = box12133_14_gram206_right := by decide +kernel

private theorem box12133_14_gram207_run : box12133_14_gram206_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram206_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram206_left

private def box12133_14_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram206_left 0 0 1 8 (143099958150569) false).map Grid.toRows)
private def box12133_14_gram207_left : Option (Grid 12) := box12133_14_gram207_leftRows.map Grid.ofRows
private theorem box12133_14_gram207_left_eq : splitChild? row12133Orientation.signs box12133_14_gram206_left 0 0 1 8 (143099958150569) false = box12133_14_gram207_left := by decide +kernel

private def box12133_14_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram206_left 0 0 1 8 (143099958150569) true).map Grid.toRows)
private def box12133_14_gram207_right : Option (Grid 12) := box12133_14_gram207_rightRows.map Grid.ofRows
private theorem box12133_14_gram207_right_eq : splitChild? row12133Orientation.signs box12133_14_gram206_left 0 0 1 8 (143099958150569) true = box12133_14_gram207_right := by decide +kernel

private def box12133_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram207_left.bind (run row12133Orientation.signs 11 0xb580b09890819031b198938490849381438140818031))).map Grid.toRows)
private def box12133_14_gram208_run0 : Option (Grid 12) := box12133_14_gram208_run0Rows.map Grid.ofRows
private theorem box12133_14_gram208_run0_eq : (box12133_14_gram207_left.bind (run row12133Orientation.signs 11 0xb580b09890819031b198938490849381438140818031)) = box12133_14_gram208_run0 := by decide +kernel

private theorem box12133_14_gram208_run : box12133_14_gram207_left.bind (run row12133Orientation.signs 11 0xb580b09890819031b198938490849381438140818031) = box12133_14_gram208_run0 :=
  box12133_14_gram208_run0_eq

private def box12133_14_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram208_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram208_left : Option (Grid 12) := box12133_14_gram208_leftRows.map Grid.ofRows
private theorem box12133_14_gram208_left_eq : splitChild? row12133Orientation.signs box12133_14_gram208_run0 0 0 4 8 (47559797576208) false = box12133_14_gram208_left := by decide +kernel

private def box12133_14_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram208_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram208_right : Option (Grid 12) := box12133_14_gram208_rightRows.map Grid.ofRows
private theorem box12133_14_gram208_right_eq : splitChild? row12133Orientation.signs box12133_14_gram208_run0 0 0 4 8 (47559797576208) true = box12133_14_gram208_right := by decide +kernel

private def box12133_14_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram208_left.bind (run row12133Orientation.signs 9 0x51a454b8b58051b8b498b198b09891849084))).map Grid.toRows)
private def box12133_14_gram209_run0 : Option (Grid 12) := box12133_14_gram209_run0Rows.map Grid.ofRows
private theorem box12133_14_gram209_run0_eq : (box12133_14_gram208_left.bind (run row12133Orientation.signs 9 0x51a454b8b58051b8b498b198b09891849084)) = box12133_14_gram209_run0 := by decide +kernel

private theorem box12133_14_gram209_run : box12133_14_gram208_left.bind (run row12133Orientation.signs 9 0x51a454b8b58051b8b498b198b09891849084) = box12133_14_gram209_run0 :=
  box12133_14_gram209_run0_eq

private def box12133_14_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram209_run0 0 0 1 10 (85200568347396) false).map Grid.toRows)
private def box12133_14_gram209_left : Option (Grid 12) := box12133_14_gram209_leftRows.map Grid.ofRows
private theorem box12133_14_gram209_left_eq : splitChild? row12133Orientation.signs box12133_14_gram209_run0 0 0 1 10 (85200568347396) false = box12133_14_gram209_left := by decide +kernel

private def box12133_14_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram209_run0 0 0 1 10 (85200568347396) true).map Grid.toRows)
private def box12133_14_gram209_right : Option (Grid 12) := box12133_14_gram209_rightRows.map Grid.ofRows
private theorem box12133_14_gram209_right_eq : splitChild? row12133Orientation.signs box12133_14_gram209_run0 0 0 1 10 (85200568347396) true = box12133_14_gram209_right := by decide +kernel

private def box12133_14_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram209_left.bind (run row12133Orientation.signs 6 0x51a9ba8542a1a941a841a041))).map Grid.toRows)
private def box12133_14_gram210_run0 : Option (Grid 12) := box12133_14_gram210_run0Rows.map Grid.ofRows
private theorem box12133_14_gram210_run0_eq : (box12133_14_gram209_left.bind (run row12133Orientation.signs 6 0x51a9ba8542a1a941a841a041)) = box12133_14_gram210_run0 := by decide +kernel

private theorem box12133_14_gram210_run : box12133_14_gram209_left.bind (run row12133Orientation.signs 6 0x51a9ba8542a1a941a841a041) = box12133_14_gram210_run0 :=
  box12133_14_gram210_run0_eq

private def box12133_14_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram210_run0 0 0 1 8 (132061714218579) false).map Grid.toRows)
private def box12133_14_gram210_left : Option (Grid 12) := box12133_14_gram210_leftRows.map Grid.ofRows
private theorem box12133_14_gram210_left_eq : splitChild? row12133Orientation.signs box12133_14_gram210_run0 0 0 1 8 (132061714218579) false = box12133_14_gram210_left := by decide +kernel

private def box12133_14_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram210_run0 0 0 1 8 (132061714218579) true).map Grid.toRows)
private def box12133_14_gram210_right : Option (Grid 12) := box12133_14_gram210_rightRows.map Grid.ofRows
private theorem box12133_14_gram210_right_eq : splitChild? row12133Orientation.signs box12133_14_gram210_run0 0 0 1 8 (132061714218579) true = box12133_14_gram210_right := by decide +kernel

private def box12133_14_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram210_left.bind (run row12133Orientation.signs 32 0x321021a992b8329882a5a2858243a2b192a12130321021ba92b8a28582433240421042a1213021baba85a2858243b5a1b2a13240421042a12130324042a1a251a8902130ba85ba81a041b5803240421050a951b8b198b09893814381a08190814081a8418031))).map Grid.toRows)
private def box12133_14_gram211_run0 : Option (Grid 12) := box12133_14_gram211_run0Rows.map Grid.ofRows
private theorem box12133_14_gram211_run0_eq : (box12133_14_gram210_left.bind (run row12133Orientation.signs 32 0x321021a992b8329882a5a2858243a2b192a12130321021ba92b8a28582433240421042a1213021baba85a2858243b5a1b2a13240421042a12130324042a1a251a8902130ba85ba81a041b5803240421050a951b8b198b09893814381a08190814081a8418031)) = box12133_14_gram211_run0 := by decide +kernel

private def box12133_14_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram211_run0.bind (run row12133Orientation.signs 19 0x321021a992b8329882a5a2858243a2b192a12130321021ba92b8a28582433240421042a12130))).map Grid.toRows)
private def box12133_14_gram211_run32 : Option (Grid 12) := box12133_14_gram211_run32Rows.map Grid.ofRows
private theorem box12133_14_gram211_run32_eq : (box12133_14_gram211_run0.bind (run row12133Orientation.signs 19 0x321021a992b8329882a5a2858243a2b192a12130321021ba92b8a28582433240421042a12130)) = box12133_14_gram211_run32 := by decide +kernel

private theorem box12133_14_gram211_run : box12133_14_gram210_left.bind (run row12133Orientation.signs 51 0x321021a992b8329882a5a2858243a2b192a12130321021ba92b8a28582433240421042a1213021baba85a2858243b5a1b2a13240421042a12130324042a1a251a8902130ba85ba81a041b5803240421050a951b8b198b09893814381a08190814081a8418031) = box12133_14_gram211_run32 :=
  run_from_eq row12133Orientation.signs 32 19 0x321021a992b8329882a5a2858243a2b192a12130321021ba92b8a28582433240421042a1213021baba85a2858243b5a1b2a13240421042a12130324042a1a251a8902130ba85ba81a041b5803240421050a951b8b198b09893814381a08190814081a8418031 box12133_14_gram211_run0_eq (box12133_14_gram211_run32_eq)

def box12133_14_gram211 : Tree 12 := .close 51 0x321021a992b8329882a5a2858243a2b192a12130321021ba92b8a28582433240421042a1213021baba85a2858243b5a1b2a13240421042a12130324042a1a251a8902130ba85ba81a041b5803240421050a951b8b198b09893814381a08190814081a8418031
private theorem box12133_14_gram211_checked : box12133_14_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram210_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram211_run (by decide +kernel)

private def box12133_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram210_right.bind (run row12133Orientation.signs 32 0xb052b5a1b2a1a251a2b0b180213051a950a990b8a095ba8550b2b052b5a1b2a150a1ba81a251a941a041a890324051b8b198b0985098ba8591849084b5a1ba814381a08190814081a8418031))).map Grid.toRows)
private def box12133_14_gram212_run0 : Option (Grid 12) := box12133_14_gram212_run0Rows.map Grid.ofRows
private theorem box12133_14_gram212_run0_eq : (box12133_14_gram210_right.bind (run row12133Orientation.signs 32 0xb052b5a1b2a1a251a2b0b180213051a950a990b8a095ba8550b2b052b5a1b2a150a1ba81a251a941a041a890324051b8b198b0985098ba8591849084b5a1ba814381a08190814081a8418031)) = box12133_14_gram212_run0 := by decide +kernel

private def box12133_14_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram212_run0.bind (run row12133Orientation.signs 6 0xb052b5a1b2a1a251a2b0b180))).map Grid.toRows)
private def box12133_14_gram212_run32 : Option (Grid 12) := box12133_14_gram212_run32Rows.map Grid.ofRows
private theorem box12133_14_gram212_run32_eq : (box12133_14_gram212_run0.bind (run row12133Orientation.signs 6 0xb052b5a1b2a1a251a2b0b180)) = box12133_14_gram212_run32 := by decide +kernel

private theorem box12133_14_gram212_run : box12133_14_gram210_right.bind (run row12133Orientation.signs 38 0xb052b5a1b2a1a251a2b0b180213051a950a990b8a095ba8550b2b052b5a1b2a150a1ba81a251a941a041a890324051b8b198b0985098ba8591849084b5a1ba814381a08190814081a8418031) = box12133_14_gram212_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xb052b5a1b2a1a251a2b0b180213051a950a990b8a095ba8550b2b052b5a1b2a150a1ba81a251a941a041a890324051b8b198b0985098ba8591849084b5a1ba814381a08190814081a8418031 box12133_14_gram212_run0_eq (box12133_14_gram212_run32_eq)

def box12133_14_gram212 : Tree 12 := .close 38 0xb052b5a1b2a1a251a2b0b180213051a950a990b8a095ba8550b2b052b5a1b2a150a1ba81a251a941a041a890324051b8b198b0985098ba8591849084b5a1ba814381a08190814081a8418031
private theorem box12133_14_gram212_checked : box12133_14_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram210_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram212_run (by decide +kernel)

def box12133_14_gram210 : Tree 12 := .split 6 0x51a9ba8542a1a941a841a041 1 8 (132061714218579) box12133_14_gram211 box12133_14_gram212
private theorem box12133_14_gram210_checked : box12133_14_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram209_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram210_run box12133_14_gram210_left_eq box12133_14_gram210_right_eq box12133_14_gram211_checked box12133_14_gram212_checked

private def box12133_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram209_right.bind (run row12133Orientation.signs 6 0x51a9ba8542a1a941a841a041))).map Grid.toRows)
private def box12133_14_gram213_run0 : Option (Grid 12) := box12133_14_gram213_run0Rows.map Grid.ofRows
private theorem box12133_14_gram213_run0_eq : (box12133_14_gram209_right.bind (run row12133Orientation.signs 6 0x51a9ba8542a1a941a841a041)) = box12133_14_gram213_run0 := by decide +kernel

private theorem box12133_14_gram213_run : box12133_14_gram209_right.bind (run row12133Orientation.signs 6 0x51a9ba8542a1a941a841a041) = box12133_14_gram213_run0 :=
  box12133_14_gram213_run0_eq

private def box12133_14_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram213_run0 0 0 1 8 (132061714218579) false).map Grid.toRows)
private def box12133_14_gram213_left : Option (Grid 12) := box12133_14_gram213_leftRows.map Grid.ofRows
private theorem box12133_14_gram213_left_eq : splitChild? row12133Orientation.signs box12133_14_gram213_run0 0 0 1 8 (132061714218579) false = box12133_14_gram213_left := by decide +kernel

private def box12133_14_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram213_run0 0 0 1 8 (132061714218579) true).map Grid.toRows)
private def box12133_14_gram213_right : Option (Grid 12) := box12133_14_gram213_rightRows.map Grid.ofRows
private theorem box12133_14_gram213_right_eq : splitChild? row12133Orientation.signs box12133_14_gram213_run0 0 0 1 8 (132061714218579) true = box12133_14_gram213_right := by decide +kernel

private def box12133_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram213_left.bind (run row12133Orientation.signs 32 0xb321b1802180824032402130321082a542a521a5b052b2a1a2514251a2b0213050a951a4b052b5a154a1b2a1ba81a0413240421050a954b851b8b398b198b0985098ba8593849084b5a1ba8193814381a08190814081a8418031))).map Grid.toRows)
private def box12133_14_gram214_run0 : Option (Grid 12) := box12133_14_gram214_run0Rows.map Grid.ofRows
private theorem box12133_14_gram214_run0_eq : (box12133_14_gram213_left.bind (run row12133Orientation.signs 32 0xb321b1802180824032402130321082a542a521a5b052b2a1a2514251a2b0213050a951a4b052b5a154a1b2a1ba81a0413240421050a954b851b8b398b198b0985098ba8593849084b5a1ba8193814381a08190814081a8418031)) = box12133_14_gram214_run0 := by decide +kernel

private def box12133_14_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram214_run0.bind (run row12133Orientation.signs 13 0xb321b1802180824032402130321082a542a521a5b052b2a1a251))).map Grid.toRows)
private def box12133_14_gram214_run32 : Option (Grid 12) := box12133_14_gram214_run32Rows.map Grid.ofRows
private theorem box12133_14_gram214_run32_eq : (box12133_14_gram214_run0.bind (run row12133Orientation.signs 13 0xb321b1802180824032402130321082a542a521a5b052b2a1a251)) = box12133_14_gram214_run32 := by decide +kernel

private theorem box12133_14_gram214_run : box12133_14_gram213_left.bind (run row12133Orientation.signs 45 0xb321b1802180824032402130321082a542a521a5b052b2a1a2514251a2b0213050a951a4b052b5a154a1b2a1ba81a0413240421050a954b851b8b398b198b0985098ba8593849084b5a1ba8193814381a08190814081a8418031) = box12133_14_gram214_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0xb321b1802180824032402130321082a542a521a5b052b2a1a2514251a2b0213050a951a4b052b5a154a1b2a1ba81a0413240421050a954b851b8b398b198b0985098ba8593849084b5a1ba8193814381a08190814081a8418031 box12133_14_gram214_run0_eq (box12133_14_gram214_run32_eq)

def box12133_14_gram214 : Tree 12 := .close 45 0xb321b1802180824032402130321082a542a521a5b052b2a1a2514251a2b0213050a951a4b052b5a154a1b2a1ba81a0413240421050a954b851b8b398b198b0985098ba8593849084b5a1ba8193814381a08190814081a8418031
private theorem box12133_14_gram214_checked : box12133_14_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram213_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram214_run (by decide +kernel)

private def box12133_14_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram213_right.bind (run row12133Orientation.signs 19 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba8591849084b5a1ba8190814081a8418031))).map Grid.toRows)
private def box12133_14_gram215_run0 : Option (Grid 12) := box12133_14_gram215_run0Rows.map Grid.ofRows
private theorem box12133_14_gram215_run0_eq : (box12133_14_gram213_right.bind (run row12133Orientation.signs 19 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba8591849084b5a1ba8190814081a8418031)) = box12133_14_gram215_run0 := by decide +kernel

private theorem box12133_14_gram215_run : box12133_14_gram213_right.bind (run row12133Orientation.signs 19 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba8591849084b5a1ba8190814081a8418031) = box12133_14_gram215_run0 :=
  box12133_14_gram215_run0_eq

def box12133_14_gram215 : Tree 12 := .close 19 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba8591849084b5a1ba8190814081a8418031
private theorem box12133_14_gram215_checked : box12133_14_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram213_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram215_run (by decide +kernel)

def box12133_14_gram213 : Tree 12 := .split 6 0x51a9ba8542a1a941a841a041 1 8 (132061714218579) box12133_14_gram214 box12133_14_gram215
private theorem box12133_14_gram213_checked : box12133_14_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram209_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram213_run box12133_14_gram213_left_eq box12133_14_gram213_right_eq box12133_14_gram214_checked box12133_14_gram215_checked

def box12133_14_gram209 : Tree 12 := .split 9 0x51a454b8b58051b8b498b198b09891849084 1 10 (85200568347396) box12133_14_gram210 box12133_14_gram213
private theorem box12133_14_gram209_checked : box12133_14_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram208_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram209_run box12133_14_gram209_left_eq box12133_14_gram209_right_eq box12133_14_gram210_checked box12133_14_gram213_checked

private def box12133_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram208_right.bind (run row12133Orientation.signs 26 0xb052b2a1b5815081a25151a454b8b5a1ba41ba8551a4b184b0845183b58054b8b4985398b098509893849084ba8143814081a841))).map Grid.toRows)
private def box12133_14_gram216_run0 : Option (Grid 12) := box12133_14_gram216_run0Rows.map Grid.ofRows
private theorem box12133_14_gram216_run0_eq : (box12133_14_gram208_right.bind (run row12133Orientation.signs 26 0xb052b2a1b5815081a25151a454b8b5a1ba41ba8551a4b184b0845183b58054b8b4985398b098509893849084ba8143814081a841)) = box12133_14_gram216_run0 := by decide +kernel

private theorem box12133_14_gram216_run : box12133_14_gram208_right.bind (run row12133Orientation.signs 26 0xb052b2a1b5815081a25151a454b8b5a1ba41ba8551a4b184b0845183b58054b8b4985398b098509893849084ba8143814081a841) = box12133_14_gram216_run0 :=
  box12133_14_gram216_run0_eq

def box12133_14_gram216 : Tree 12 := .close 26 0xb052b2a1b5815081a25151a454b8b5a1ba41ba8551a4b184b0845183b58054b8b4985398b098509893849084ba8143814081a841
private theorem box12133_14_gram216_checked : box12133_14_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram208_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram216_run (by decide +kernel)

def box12133_14_gram208 : Tree 12 := .split 11 0xb580b09890819031b198938490849381438140818031 4 8 (47559797576208) box12133_14_gram209 box12133_14_gram216
private theorem box12133_14_gram208_checked : box12133_14_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram207_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram208_run box12133_14_gram208_left_eq box12133_14_gram208_right_eq box12133_14_gram209_checked box12133_14_gram216_checked

private def box12133_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram207_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031))).map Grid.toRows)
private def box12133_14_gram217_run0 : Option (Grid 12) := box12133_14_gram217_run0Rows.map Grid.ofRows
private theorem box12133_14_gram217_run0_eq : (box12133_14_gram207_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031)) = box12133_14_gram217_run0 := by decide +kernel

private theorem box12133_14_gram217_run : box12133_14_gram207_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031) = box12133_14_gram217_run0 :=
  box12133_14_gram217_run0_eq

private def box12133_14_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram217_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram217_left : Option (Grid 12) := box12133_14_gram217_leftRows.map Grid.ofRows
private theorem box12133_14_gram217_left_eq : splitChild? row12133Orientation.signs box12133_14_gram217_run0 0 0 4 8 (47559797576208) false = box12133_14_gram217_left := by decide +kernel

private def box12133_14_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram217_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram217_right : Option (Grid 12) := box12133_14_gram217_rightRows.map Grid.ofRows
private theorem box12133_14_gram217_right_eq : splitChild? row12133Orientation.signs box12133_14_gram217_run0 0 0 4 8 (47559797576208) true = box12133_14_gram217_right := by decide +kernel

private def box12133_14_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram217_left.bind (run row12133Orientation.signs 23 0x54b8b58151a9509851a45183903154b8b3985398b098b4819381a9419031b580b198b09893849184908443814081))).map Grid.toRows)
private def box12133_14_gram218_run0 : Option (Grid 12) := box12133_14_gram218_run0Rows.map Grid.ofRows
private theorem box12133_14_gram218_run0_eq : (box12133_14_gram217_left.bind (run row12133Orientation.signs 23 0x54b8b58151a9509851a45183903154b8b3985398b098b4819381a9419031b580b198b09893849184908443814081)) = box12133_14_gram218_run0 := by decide +kernel

private theorem box12133_14_gram218_run : box12133_14_gram217_left.bind (run row12133Orientation.signs 23 0x54b8b58151a9509851a45183903154b8b3985398b098b4819381a9419031b580b198b09893849184908443814081) = box12133_14_gram218_run0 :=
  box12133_14_gram218_run0_eq

private def box12133_14_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram218_run0 0 0 1 10 (85200568347396) false).map Grid.toRows)
private def box12133_14_gram218_left : Option (Grid 12) := box12133_14_gram218_leftRows.map Grid.ofRows
private theorem box12133_14_gram218_left_eq : splitChild? row12133Orientation.signs box12133_14_gram218_run0 0 0 1 10 (85200568347396) false = box12133_14_gram218_left := by decide +kernel

private def box12133_14_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram218_run0 0 0 1 10 (85200568347396) true).map Grid.toRows)
private def box12133_14_gram218_right : Option (Grid 12) := box12133_14_gram218_rightRows.map Grid.ofRows
private theorem box12133_14_gram218_right_eq : splitChild? row12133Orientation.signs box12133_14_gram218_run0 0 0 1 10 (85200568347396) true = box12133_14_gram218_right := by decide +kernel

private def box12133_14_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram218_left.bind (run row12133Orientation.signs 32 0x31b0b3989384b05243b1b5a1b2a1a251ba41a2b0ba90b1305183b052ba85b584538454a1b2a1b581a251a890531051a950a9b098a095ba8550a1ba81a051a941a841a041))).map Grid.toRows)
private def box12133_14_gram219_run0 : Option (Grid 12) := box12133_14_gram219_run0Rows.map Grid.ofRows
private theorem box12133_14_gram219_run0_eq : (box12133_14_gram218_left.bind (run row12133Orientation.signs 32 0x31b0b3989384b05243b1b5a1b2a1a251ba41a2b0ba90b1305183b052ba85b584538454a1b2a1b581a251a890531051a950a9b098a095ba8550a1ba81a051a941a841a041)) = box12133_14_gram219_run0 := by decide +kernel

private def box12133_14_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram219_run0.bind (run row12133Orientation.signs 2 0x31b0b398))).map Grid.toRows)
private def box12133_14_gram219_run32 : Option (Grid 12) := box12133_14_gram219_run32Rows.map Grid.ofRows
private theorem box12133_14_gram219_run32_eq : (box12133_14_gram219_run0.bind (run row12133Orientation.signs 2 0x31b0b398)) = box12133_14_gram219_run32 := by decide +kernel

private theorem box12133_14_gram219_run : box12133_14_gram218_left.bind (run row12133Orientation.signs 34 0x31b0b3989384b05243b1b5a1b2a1a251ba41a2b0ba90b1305183b052ba85b584538454a1b2a1b581a251a890531051a950a9b098a095ba8550a1ba81a051a941a841a041) = box12133_14_gram219_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x31b0b3989384b05243b1b5a1b2a1a251ba41a2b0ba90b1305183b052ba85b584538454a1b2a1b581a251a890531051a950a9b098a095ba8550a1ba81a051a941a841a041 box12133_14_gram219_run0_eq (box12133_14_gram219_run32_eq)

def box12133_14_gram219 : Tree 12 := .close 34 0x31b0b3989384b05243b1b5a1b2a1a251ba41a2b0ba90b1305183b052ba85b584538454a1b2a1b581a251a890531051a950a9b098a095ba8550a1ba81a051a941a841a041
private theorem box12133_14_gram219_checked : box12133_14_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram218_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram219_run (by decide +kernel)

private def box12133_14_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram218_right.bind (run row12133Orientation.signs 14 0xb052b2a1b581a25151a950a9a095ba8550a1ba81a051a941a841a041))).map Grid.toRows)
private def box12133_14_gram220_run0 : Option (Grid 12) := box12133_14_gram220_run0Rows.map Grid.ofRows
private theorem box12133_14_gram220_run0_eq : (box12133_14_gram218_right.bind (run row12133Orientation.signs 14 0xb052b2a1b581a25151a950a9a095ba8550a1ba81a051a941a841a041)) = box12133_14_gram220_run0 := by decide +kernel

private theorem box12133_14_gram220_run : box12133_14_gram218_right.bind (run row12133Orientation.signs 14 0xb052b2a1b581a25151a950a9a095ba8550a1ba81a051a941a841a041) = box12133_14_gram220_run0 :=
  box12133_14_gram220_run0_eq

def box12133_14_gram220 : Tree 12 := .close 14 0xb052b2a1b581a25151a950a9a095ba8550a1ba81a051a941a841a041
private theorem box12133_14_gram220_checked : box12133_14_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram218_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram220_run (by decide +kernel)

def box12133_14_gram218 : Tree 12 := .split 23 0x54b8b58151a9509851a45183903154b8b3985398b098b4819381a9419031b580b198b09893849184908443814081 1 10 (85200568347396) box12133_14_gram219 box12133_14_gram220
private theorem box12133_14_gram218_checked : box12133_14_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram217_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram218_run box12133_14_gram218_left_eq box12133_14_gram218_right_eq box12133_14_gram219_checked box12133_14_gram220_checked

private def box12133_14_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram217_right.bind (run row12133Orientation.signs 17 0x108551a454b8b5a1ba41ba8551a4b1845183b58054b8b4985398b0989384ba81a841))).map Grid.toRows)
private def box12133_14_gram221_run0 : Option (Grid 12) := box12133_14_gram221_run0Rows.map Grid.ofRows
private theorem box12133_14_gram221_run0_eq : (box12133_14_gram217_right.bind (run row12133Orientation.signs 17 0x108551a454b8b5a1ba41ba8551a4b1845183b58054b8b4985398b0989384ba81a841)) = box12133_14_gram221_run0 := by decide +kernel

private theorem box12133_14_gram221_run : box12133_14_gram217_right.bind (run row12133Orientation.signs 17 0x108551a454b8b5a1ba41ba8551a4b1845183b58054b8b4985398b0989384ba81a841) = box12133_14_gram221_run0 :=
  box12133_14_gram221_run0_eq

def box12133_14_gram221 : Tree 12 := .close 17 0x108551a454b8b5a1ba41ba8551a4b1845183b58054b8b4985398b0989384ba81a841
private theorem box12133_14_gram221_checked : box12133_14_gram221.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram217_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram221_run (by decide +kernel)

def box12133_14_gram217 : Tree 12 := .split 9 0xb5809081b0319031b1989384918443818031 4 8 (47559797576208) box12133_14_gram218 box12133_14_gram221
private theorem box12133_14_gram217_checked : box12133_14_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram207_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram217_run box12133_14_gram217_left_eq box12133_14_gram217_right_eq box12133_14_gram218_checked box12133_14_gram221_checked

def box12133_14_gram207 : Tree 12 := .split 0 0x0 1 8 (143099958150569) box12133_14_gram208 box12133_14_gram217
private theorem box12133_14_gram207_checked : box12133_14_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram206_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram207_run box12133_14_gram207_left_eq box12133_14_gram207_right_eq box12133_14_gram208_checked box12133_14_gram217_checked

private theorem box12133_14_gram222_run : box12133_14_gram206_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram206_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram206_right

private def box12133_14_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram206_right 0 0 1 8 (143099958150569) false).map Grid.toRows)
private def box12133_14_gram222_left : Option (Grid 12) := box12133_14_gram222_leftRows.map Grid.ofRows
private theorem box12133_14_gram222_left_eq : splitChild? row12133Orientation.signs box12133_14_gram206_right 0 0 1 8 (143099958150569) false = box12133_14_gram222_left := by decide +kernel

private def box12133_14_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram206_right 0 0 1 8 (143099958150569) true).map Grid.toRows)
private def box12133_14_gram222_right : Option (Grid 12) := box12133_14_gram222_rightRows.map Grid.ofRows
private theorem box12133_14_gram222_right_eq : splitChild? row12133Orientation.signs box12133_14_gram206_right 0 0 1 8 (143099958150569) true = box12133_14_gram222_right := by decide +kernel

private def box12133_14_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram222_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031))).map Grid.toRows)
private def box12133_14_gram223_run0 : Option (Grid 12) := box12133_14_gram223_run0Rows.map Grid.ofRows
private theorem box12133_14_gram223_run0_eq : (box12133_14_gram222_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031)) = box12133_14_gram223_run0 := by decide +kernel

private theorem box12133_14_gram223_run : box12133_14_gram222_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031) = box12133_14_gram223_run0 :=
  box12133_14_gram223_run0_eq

private def box12133_14_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram223_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram223_left : Option (Grid 12) := box12133_14_gram223_leftRows.map Grid.ofRows
private theorem box12133_14_gram223_left_eq : splitChild? row12133Orientation.signs box12133_14_gram223_run0 0 0 4 8 (47559797576208) false = box12133_14_gram223_left := by decide +kernel

private def box12133_14_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram223_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram223_right : Option (Grid 12) := box12133_14_gram223_rightRows.map Grid.ofRows
private theorem box12133_14_gram223_right_eq : splitChild? row12133Orientation.signs box12133_14_gram223_run0 0 0 4 8 (47559797576208) true = box12133_14_gram223_right := by decide +kernel

private def box12133_14_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram223_left.bind (run row12133Orientation.signs 9 0x54b8b58051b8b498b198b098918490844081))).map Grid.toRows)
private def box12133_14_gram224_run0 : Option (Grid 12) := box12133_14_gram224_run0Rows.map Grid.ofRows
private theorem box12133_14_gram224_run0_eq : (box12133_14_gram223_left.bind (run row12133Orientation.signs 9 0x54b8b58051b8b498b198b098918490844081)) = box12133_14_gram224_run0 := by decide +kernel

private theorem box12133_14_gram224_run : box12133_14_gram223_left.bind (run row12133Orientation.signs 9 0x54b8b58051b8b498b198b098918490844081) = box12133_14_gram224_run0 :=
  box12133_14_gram224_run0_eq

private def box12133_14_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram224_run0 0 0 1 10 (107769450782870) false).map Grid.toRows)
private def box12133_14_gram224_left : Option (Grid 12) := box12133_14_gram224_leftRows.map Grid.ofRows
private theorem box12133_14_gram224_left_eq : splitChild? row12133Orientation.signs box12133_14_gram224_run0 0 0 1 10 (107769450782870) false = box12133_14_gram224_left := by decide +kernel

private def box12133_14_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram224_run0 0 0 1 10 (107769450782870) true).map Grid.toRows)
private def box12133_14_gram224_right : Option (Grid 12) := box12133_14_gram224_rightRows.map Grid.ofRows
private theorem box12133_14_gram224_right_eq : splitChild? row12133Orientation.signs box12133_14_gram224_run0 0 0 1 10 (107769450782870) true = box12133_14_gram224_right := by decide +kernel

private def box12133_14_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram224_left.bind (run row12133Orientation.signs 26 0x54b851a4b5a154b8ba85b5a151a454b8ba85b5a1ba8551a4b5a154b8ba8551a4b5a154b8ba85b5a1ba8551a4ba81a941a841a041))).map Grid.toRows)
private def box12133_14_gram225_run0 : Option (Grid 12) := box12133_14_gram225_run0Rows.map Grid.ofRows
private theorem box12133_14_gram225_run0_eq : (box12133_14_gram224_left.bind (run row12133Orientation.signs 26 0x54b851a4b5a154b8ba85b5a151a454b8ba85b5a1ba8551a4b5a154b8ba8551a4b5a154b8ba85b5a1ba8551a4ba81a941a841a041)) = box12133_14_gram225_run0 := by decide +kernel

private theorem box12133_14_gram225_run : box12133_14_gram224_left.bind (run row12133Orientation.signs 26 0x54b851a4b5a154b8ba85b5a151a454b8ba85b5a1ba8551a4b5a154b8ba8551a4b5a154b8ba85b5a1ba8551a4ba81a941a841a041) = box12133_14_gram225_run0 :=
  box12133_14_gram225_run0_eq

private def box12133_14_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram225_run0 0 0 1 8 (132061714218579) false).map Grid.toRows)
private def box12133_14_gram225_left : Option (Grid 12) := box12133_14_gram225_leftRows.map Grid.ofRows
private theorem box12133_14_gram225_left_eq : splitChild? row12133Orientation.signs box12133_14_gram225_run0 0 0 1 8 (132061714218579) false = box12133_14_gram225_left := by decide +kernel

private def box12133_14_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram225_run0 0 0 1 8 (132061714218579) true).map Grid.toRows)
private def box12133_14_gram225_right : Option (Grid 12) := box12133_14_gram225_rightRows.map Grid.ofRows
private theorem box12133_14_gram225_right_eq : splitChild? row12133Orientation.signs box12133_14_gram225_run0 0 0 1 8 (132061714218579) true = box12133_14_gram225_right := by decide +kernel

private def box12133_14_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram225_left.bind (run row12133Orientation.signs 27 0xb09890a550b2b052b5a1b2a150a1ba81a251a0412130321021ba51b8b198b0985098ba8551a49084b5a1ba8190814081a251a8418031))).map Grid.toRows)
private def box12133_14_gram226_run0 : Option (Grid 12) := box12133_14_gram226_run0Rows.map Grid.ofRows
private theorem box12133_14_gram226_run0_eq : (box12133_14_gram225_left.bind (run row12133Orientation.signs 27 0xb09890a550b2b052b5a1b2a150a1ba81a251a0412130321021ba51b8b198b0985098ba8551a49084b5a1ba8190814081a251a8418031)) = box12133_14_gram226_run0 := by decide +kernel

private theorem box12133_14_gram226_run : box12133_14_gram225_left.bind (run row12133Orientation.signs 27 0xb09890a550b2b052b5a1b2a150a1ba81a251a0412130321021ba51b8b198b0985098ba8551a49084b5a1ba8190814081a251a8418031) = box12133_14_gram226_run0 :=
  box12133_14_gram226_run0_eq

def box12133_14_gram226 : Tree 12 := .close 27 0xb09890a550b2b052b5a1b2a150a1ba81a251a0412130321021ba51b8b198b0985098ba8551a49084b5a1ba8190814081a251a8418031
private theorem box12133_14_gram226_checked : box12133_14_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram225_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram226_run (by decide +kernel)

private def box12133_14_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram225_right.bind (run row12133Orientation.signs 24 0xa052a2b1a0b150a1a041a2b02130321021bab198b098a095ba85b052b2a150a1ba81b581a08190814081a251a8418031))).map Grid.toRows)
private def box12133_14_gram227_run0 : Option (Grid 12) := box12133_14_gram227_run0Rows.map Grid.ofRows
private theorem box12133_14_gram227_run0_eq : (box12133_14_gram225_right.bind (run row12133Orientation.signs 24 0xa052a2b1a0b150a1a041a2b02130321021bab198b098a095ba85b052b2a150a1ba81b581a08190814081a251a8418031)) = box12133_14_gram227_run0 := by decide +kernel

private theorem box12133_14_gram227_run : box12133_14_gram225_right.bind (run row12133Orientation.signs 24 0xa052a2b1a0b150a1a041a2b02130321021bab198b098a095ba85b052b2a150a1ba81b581a08190814081a251a8418031) = box12133_14_gram227_run0 :=
  box12133_14_gram227_run0_eq

def box12133_14_gram227 : Tree 12 := .close 24 0xa052a2b1a0b150a1a041a2b02130321021bab198b098a095ba85b052b2a150a1ba81b581a08190814081a251a8418031
private theorem box12133_14_gram227_checked : box12133_14_gram227.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram225_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram227_run (by decide +kernel)

def box12133_14_gram225 : Tree 12 := .split 26 0x54b851a4b5a154b8ba85b5a151a454b8ba85b5a1ba8551a4b5a154b8ba8551a4b5a154b8ba85b5a1ba8551a4ba81a941a841a041 1 8 (132061714218579) box12133_14_gram226 box12133_14_gram227
private theorem box12133_14_gram225_checked : box12133_14_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram224_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram225_run box12133_14_gram225_left_eq box12133_14_gram225_right_eq box12133_14_gram226_checked box12133_14_gram227_checked

private def box12133_14_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram224_right.bind (run row12133Orientation.signs 23 0x80b990b8b052b2a1a25151a950a95098ba85b584518454a1ba81b5819081a94151a9b19891a451a4a941a841a041))).map Grid.toRows)
private def box12133_14_gram228_run0 : Option (Grid 12) := box12133_14_gram228_run0Rows.map Grid.ofRows
private theorem box12133_14_gram228_run0_eq : (box12133_14_gram224_right.bind (run row12133Orientation.signs 23 0x80b990b8b052b2a1a25151a950a95098ba85b584518454a1ba81b5819081a94151a9b19891a451a4a941a841a041)) = box12133_14_gram228_run0 := by decide +kernel

private theorem box12133_14_gram228_run : box12133_14_gram224_right.bind (run row12133Orientation.signs 23 0x80b990b8b052b2a1a25151a950a95098ba85b584518454a1ba81b5819081a94151a9b19891a451a4a941a841a041) = box12133_14_gram228_run0 :=
  box12133_14_gram228_run0_eq

def box12133_14_gram228 : Tree 12 := .close 23 0x80b990b8b052b2a1a25151a950a95098ba85b584518454a1ba81b5819081a94151a9b19891a451a4a941a841a041
private theorem box12133_14_gram228_checked : box12133_14_gram228.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram224_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram228_run (by decide +kernel)

def box12133_14_gram224 : Tree 12 := .split 9 0x54b8b58051b8b498b198b098918490844081 1 10 (107769450782870) box12133_14_gram225 box12133_14_gram228
private theorem box12133_14_gram224_checked : box12133_14_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram223_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram224_run box12133_14_gram224_left_eq box12133_14_gram224_right_eq box12133_14_gram225_checked box12133_14_gram228_checked

private def box12133_14_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram223_right.bind (run row12133Orientation.signs 20 0xb052b2a1b5815081a251ba41ba8551a4b58054b8b184b0845183b580b498b198b09890844081a841))).map Grid.toRows)
private def box12133_14_gram229_run0 : Option (Grid 12) := box12133_14_gram229_run0Rows.map Grid.ofRows
private theorem box12133_14_gram229_run0_eq : (box12133_14_gram223_right.bind (run row12133Orientation.signs 20 0xb052b2a1b5815081a251ba41ba8551a4b58054b8b184b0845183b580b498b198b09890844081a841)) = box12133_14_gram229_run0 := by decide +kernel

private theorem box12133_14_gram229_run : box12133_14_gram223_right.bind (run row12133Orientation.signs 20 0xb052b2a1b5815081a251ba41ba8551a4b58054b8b184b0845183b580b498b198b09890844081a841) = box12133_14_gram229_run0 :=
  box12133_14_gram229_run0_eq

def box12133_14_gram229 : Tree 12 := .close 20 0xb052b2a1b5815081a251ba41ba8551a4b58054b8b184b0845183b580b498b198b09890844081a841
private theorem box12133_14_gram229_checked : box12133_14_gram229.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram223_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram229_run (by decide +kernel)

def box12133_14_gram223 : Tree 12 := .split 7 0x5098908190319384938143818031 4 8 (47559797576208) box12133_14_gram224 box12133_14_gram229
private theorem box12133_14_gram223_checked : box12133_14_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram222_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram223_run box12133_14_gram223_left_eq box12133_14_gram223_right_eq box12133_14_gram224_checked box12133_14_gram229_checked

private def box12133_14_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram222_right.bind (run row12133Orientation.signs 8 0xb580b098908190319384918443818031))).map Grid.toRows)
private def box12133_14_gram230_run0 : Option (Grid 12) := box12133_14_gram230_run0Rows.map Grid.ofRows
private theorem box12133_14_gram230_run0_eq : (box12133_14_gram222_right.bind (run row12133Orientation.signs 8 0xb580b098908190319384918443818031)) = box12133_14_gram230_run0 := by decide +kernel

private theorem box12133_14_gram230_run : box12133_14_gram222_right.bind (run row12133Orientation.signs 8 0xb580b098908190319384918443818031) = box12133_14_gram230_run0 :=
  box12133_14_gram230_run0_eq

private def box12133_14_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram230_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram230_left : Option (Grid 12) := box12133_14_gram230_leftRows.map Grid.ofRows
private theorem box12133_14_gram230_left_eq : splitChild? row12133Orientation.signs box12133_14_gram230_run0 0 0 4 8 (47559797576208) false = box12133_14_gram230_left := by decide +kernel

private def box12133_14_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram230_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram230_right : Option (Grid 12) := box12133_14_gram230_rightRows.map Grid.ofRows
private theorem box12133_14_gram230_right_eq : splitChild? row12133Orientation.signs box12133_14_gram230_run0 0 0 4 8 (47559797576208) true = box12133_14_gram230_right := by decide +kernel

private def box12133_14_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram230_left.bind (run row12133Orientation.signs 12 0x108551a4548151a951a454b8a941b580b498b09891849084))).map Grid.toRows)
private def box12133_14_gram231_run0 : Option (Grid 12) := box12133_14_gram231_run0Rows.map Grid.ofRows
private theorem box12133_14_gram231_run0_eq : (box12133_14_gram230_left.bind (run row12133Orientation.signs 12 0x108551a4548151a951a454b8a941b580b498b09891849084)) = box12133_14_gram231_run0 := by decide +kernel

private theorem box12133_14_gram231_run : box12133_14_gram230_left.bind (run row12133Orientation.signs 12 0x108551a4548151a951a454b8a941b580b498b09891849084) = box12133_14_gram231_run0 :=
  box12133_14_gram231_run0_eq

def box12133_14_gram231 : Tree 12 := .close 12 0x108551a4548151a951a454b8a941b580b498b09891849084
private theorem box12133_14_gram231_checked : box12133_14_gram231.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram230_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram231_run (by decide +kernel)

private def box12133_14_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram230_right.bind (run row12133Orientation.signs 21 0xa154518354b851a4538454a1b581538154b851a45183b58054b8b4985398b198b0989384908443814081))).map Grid.toRows)
private def box12133_14_gram232_run0 : Option (Grid 12) := box12133_14_gram232_run0Rows.map Grid.ofRows
private theorem box12133_14_gram232_run0_eq : (box12133_14_gram230_right.bind (run row12133Orientation.signs 21 0xa154518354b851a4538454a1b581538154b851a45183b58054b8b4985398b198b0989384908443814081)) = box12133_14_gram232_run0 := by decide +kernel

private theorem box12133_14_gram232_run : box12133_14_gram230_right.bind (run row12133Orientation.signs 21 0xa154518354b851a4538454a1b581538154b851a45183b58054b8b4985398b198b0989384908443814081) = box12133_14_gram232_run0 :=
  box12133_14_gram232_run0_eq

def box12133_14_gram232 : Tree 12 := .close 21 0xa154518354b851a4538454a1b581538154b851a45183b58054b8b4985398b198b0989384908443814081
private theorem box12133_14_gram232_checked : box12133_14_gram232.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram230_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram232_run (by decide +kernel)

def box12133_14_gram230 : Tree 12 := .split 8 0xb580b098908190319384918443818031 4 8 (47559797576208) box12133_14_gram231 box12133_14_gram232
private theorem box12133_14_gram230_checked : box12133_14_gram230.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram222_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram230_run box12133_14_gram230_left_eq box12133_14_gram230_right_eq box12133_14_gram231_checked box12133_14_gram232_checked

def box12133_14_gram222 : Tree 12 := .split 0 0x0 1 8 (143099958150569) box12133_14_gram223 box12133_14_gram230
private theorem box12133_14_gram222_checked : box12133_14_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram206_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram222_run box12133_14_gram222_left_eq box12133_14_gram222_right_eq box12133_14_gram223_checked box12133_14_gram230_checked

def box12133_14_gram206 : Tree 12 := .split 1 0x9184 1 10 (96485009565133) box12133_14_gram207 box12133_14_gram222
private theorem box12133_14_gram206_checked : box12133_14_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram205_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram206_run box12133_14_gram206_left_eq box12133_14_gram206_right_eq box12133_14_gram207_checked box12133_14_gram222_checked

private def box12133_14_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram205_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_14_gram233_run0 : Option (Grid 12) := box12133_14_gram233_run0Rows.map Grid.ofRows
private theorem box12133_14_gram233_run0_eq : (box12133_14_gram205_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_14_gram233_run0 := by decide +kernel

private theorem box12133_14_gram233_run : box12133_14_gram205_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_14_gram233_run0 :=
  box12133_14_gram233_run0_eq

private def box12133_14_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram233_run0 0 0 1 10 (96485009565133) false).map Grid.toRows)
private def box12133_14_gram233_left : Option (Grid 12) := box12133_14_gram233_leftRows.map Grid.ofRows
private theorem box12133_14_gram233_left_eq : splitChild? row12133Orientation.signs box12133_14_gram233_run0 0 0 1 10 (96485009565133) false = box12133_14_gram233_left := by decide +kernel

private def box12133_14_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram233_run0 0 0 1 10 (96485009565133) true).map Grid.toRows)
private def box12133_14_gram233_right : Option (Grid 12) := box12133_14_gram233_rightRows.map Grid.ofRows
private theorem box12133_14_gram233_right_eq : splitChild? row12133Orientation.signs box12133_14_gram233_run0 0 0 1 10 (96485009565133) true = box12133_14_gram233_right := by decide +kernel

private theorem box12133_14_gram234_run : box12133_14_gram233_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram233_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram233_left

private def box12133_14_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram233_left 0 0 1 8 (143099958150569) false).map Grid.toRows)
private def box12133_14_gram234_left : Option (Grid 12) := box12133_14_gram234_leftRows.map Grid.ofRows
private theorem box12133_14_gram234_left_eq : splitChild? row12133Orientation.signs box12133_14_gram233_left 0 0 1 8 (143099958150569) false = box12133_14_gram234_left := by decide +kernel

private def box12133_14_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram233_left 0 0 1 8 (143099958150569) true).map Grid.toRows)
private def box12133_14_gram234_right : Option (Grid 12) := box12133_14_gram234_rightRows.map Grid.ofRows
private theorem box12133_14_gram234_right_eq : splitChild? row12133Orientation.signs box12133_14_gram233_left 0 0 1 8 (143099958150569) true = box12133_14_gram234_right := by decide +kernel

private def box12133_14_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram234_left.bind (run row12133Orientation.signs 10 0x9031b5804210ba8493849184b084438140818031))).map Grid.toRows)
private def box12133_14_gram235_run0 : Option (Grid 12) := box12133_14_gram235_run0Rows.map Grid.ofRows
private theorem box12133_14_gram235_run0_eq : (box12133_14_gram234_left.bind (run row12133Orientation.signs 10 0x9031b5804210ba8493849184b084438140818031)) = box12133_14_gram235_run0 := by decide +kernel

private theorem box12133_14_gram235_run : box12133_14_gram234_left.bind (run row12133Orientation.signs 10 0x9031b5804210ba8493849184b084438140818031) = box12133_14_gram235_run0 :=
  box12133_14_gram235_run0_eq

private def box12133_14_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram235_run0 0 0 4 8 (85122668211204) false).map Grid.toRows)
private def box12133_14_gram235_left : Option (Grid 12) := box12133_14_gram235_leftRows.map Grid.ofRows
private theorem box12133_14_gram235_left_eq : splitChild? row12133Orientation.signs box12133_14_gram235_run0 0 0 4 8 (85122668211204) false = box12133_14_gram235_left := by decide +kernel

private def box12133_14_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram235_run0 0 0 4 8 (85122668211204) true).map Grid.toRows)
private def box12133_14_gram235_right : Option (Grid 12) := box12133_14_gram235_rightRows.map Grid.ofRows
private theorem box12133_14_gram235_right_eq : splitChild? row12133Orientation.signs box12133_14_gram235_run0 0 0 4 8 (85122668211204) true = box12133_14_gram235_right := by decide +kernel

private def box12133_14_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram235_left.bind (run row12133Orientation.signs 26 0x10b3b1a2b062a2b1b2a1a2512130ba8551a460b3ba41324054b8b59842a5b384b184b084958054b8b498b198519890844381a841))).map Grid.toRows)
private def box12133_14_gram236_run0 : Option (Grid 12) := box12133_14_gram236_run0Rows.map Grid.ofRows
private theorem box12133_14_gram236_run0_eq : (box12133_14_gram235_left.bind (run row12133Orientation.signs 26 0x10b3b1a2b062a2b1b2a1a2512130ba8551a460b3ba41324054b8b59842a5b384b184b084958054b8b498b198519890844381a841)) = box12133_14_gram236_run0 := by decide +kernel

private theorem box12133_14_gram236_run : box12133_14_gram235_left.bind (run row12133Orientation.signs 26 0x10b3b1a2b062a2b1b2a1a2512130ba8551a460b3ba41324054b8b59842a5b384b184b084958054b8b498b198519890844381a841) = box12133_14_gram236_run0 :=
  box12133_14_gram236_run0_eq

def box12133_14_gram236 : Tree 12 := .close 26 0x10b3b1a2b062a2b1b2a1a2512130ba8551a460b3ba41324054b8b59842a5b384b184b084958054b8b498b198519890844381a841
private theorem box12133_14_gram236_checked : box12133_14_gram236.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram235_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram236_run (by decide +kernel)

private def box12133_14_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram235_right.bind (run row12133Orientation.signs 23 0xb02121b02130b120b210321021b551a4b243b052425054b8b5985198b3849580b498b19850989184b08490844081))).map Grid.toRows)
private def box12133_14_gram237_run0 : Option (Grid 12) := box12133_14_gram237_run0Rows.map Grid.ofRows
private theorem box12133_14_gram237_run0_eq : (box12133_14_gram235_right.bind (run row12133Orientation.signs 23 0xb02121b02130b120b210321021b551a4b243b052425054b8b5985198b3849580b498b19850989184b08490844081)) = box12133_14_gram237_run0 := by decide +kernel

private theorem box12133_14_gram237_run : box12133_14_gram235_right.bind (run row12133Orientation.signs 23 0xb02121b02130b120b210321021b551a4b243b052425054b8b5985198b3849580b498b19850989184b08490844081) = box12133_14_gram237_run0 :=
  box12133_14_gram237_run0_eq

def box12133_14_gram237 : Tree 12 := .close 23 0xb02121b02130b120b210321021b551a4b243b052425054b8b5985198b3849580b498b19850989184b08490844081
private theorem box12133_14_gram237_checked : box12133_14_gram237.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram235_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram237_run (by decide +kernel)

def box12133_14_gram235 : Tree 12 := .split 10 0x9031b5804210ba8493849184b084438140818031 4 8 (85122668211204) box12133_14_gram236 box12133_14_gram237
private theorem box12133_14_gram235_checked : box12133_14_gram235.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram234_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram235_run box12133_14_gram235_left_eq box12133_14_gram235_right_eq box12133_14_gram236_checked box12133_14_gram237_checked

private def box12133_14_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram234_right.bind (run row12133Orientation.signs 9 0x9031b580ba8493849184b084438140818031))).map Grid.toRows)
private def box12133_14_gram238_run0 : Option (Grid 12) := box12133_14_gram238_run0Rows.map Grid.ofRows
private theorem box12133_14_gram238_run0_eq : (box12133_14_gram234_right.bind (run row12133Orientation.signs 9 0x9031b580ba8493849184b084438140818031)) = box12133_14_gram238_run0 := by decide +kernel

private theorem box12133_14_gram238_run : box12133_14_gram234_right.bind (run row12133Orientation.signs 9 0x9031b580ba8493849184b084438140818031) = box12133_14_gram238_run0 :=
  box12133_14_gram238_run0_eq

private def box12133_14_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram238_run0 0 0 4 8 (85122668211204) false).map Grid.toRows)
private def box12133_14_gram238_left : Option (Grid 12) := box12133_14_gram238_leftRows.map Grid.ofRows
private theorem box12133_14_gram238_left_eq : splitChild? row12133Orientation.signs box12133_14_gram238_run0 0 0 4 8 (85122668211204) false = box12133_14_gram238_left := by decide +kernel

private def box12133_14_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram238_run0 0 0 4 8 (85122668211204) true).map Grid.toRows)
private def box12133_14_gram238_right : Option (Grid 12) := box12133_14_gram238_rightRows.map Grid.ofRows
private theorem box12133_14_gram238_right_eq : splitChild? row12133Orientation.signs box12133_14_gram238_run0 0 0 4 8 (85122668211204) true = box12133_14_gram238_right := by decide +kernel

private def box12133_14_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram238_left.bind (run row12133Orientation.signs 32 0x52b1b2a1b581ba51a2512130321021b5b185b1a451a4b5a1b2a1a25154b8ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba859384b0844381a841))).map Grid.toRows)
private def box12133_14_gram239_run0 : Option (Grid 12) := box12133_14_gram239_run0Rows.map Grid.ofRows
private theorem box12133_14_gram239_run0_eq : (box12133_14_gram238_left.bind (run row12133Orientation.signs 32 0x52b1b2a1b581ba51a2512130321021b5b185b1a451a4b5a1b2a1a25154b8ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba859384b0844381a841)) = box12133_14_gram239_run0 := by decide +kernel

private def box12133_14_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram239_run0.bind (run row12133Orientation.signs 1 0x52b1))).map Grid.toRows)
private def box12133_14_gram239_run32 : Option (Grid 12) := box12133_14_gram239_run32Rows.map Grid.ofRows
private theorem box12133_14_gram239_run32_eq : (box12133_14_gram239_run0.bind (run row12133Orientation.signs 1 0x52b1)) = box12133_14_gram239_run32 := by decide +kernel

private theorem box12133_14_gram239_run : box12133_14_gram238_left.bind (run row12133Orientation.signs 33 0x52b1b2a1b581ba51a2512130321021b5b185b1a451a4b5a1b2a1a25154b8ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba859384b0844381a841) = box12133_14_gram239_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x52b1b2a1b581ba51a2512130321021b5b185b1a451a4b5a1b2a1a25154b8ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba859384b0844381a841 box12133_14_gram239_run0_eq (box12133_14_gram239_run32_eq)

def box12133_14_gram239 : Tree 12 := .close 33 0x52b1b2a1b581ba51a2512130321021b5b185b1a451a4b5a1b2a1a25154b8ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba859384b0844381a841
private theorem box12133_14_gram239_checked : box12133_14_gram239.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram238_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram239_run (by decide +kernel)

private def box12133_14_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram238_right.bind (run row12133Orientation.signs 31 0xa2b1b2a1ba51a251ba412130321021b5b1a451a4b2a154b8b5985198ba85a8b4ba419580b54054b8b498b1985098ba859184b0849084b04343814081a841))).map Grid.toRows)
private def box12133_14_gram240_run0 : Option (Grid 12) := box12133_14_gram240_run0Rows.map Grid.ofRows
private theorem box12133_14_gram240_run0_eq : (box12133_14_gram238_right.bind (run row12133Orientation.signs 31 0xa2b1b2a1ba51a251ba412130321021b5b1a451a4b2a154b8b5985198ba85a8b4ba419580b54054b8b498b1985098ba859184b0849084b04343814081a841)) = box12133_14_gram240_run0 := by decide +kernel

private theorem box12133_14_gram240_run : box12133_14_gram238_right.bind (run row12133Orientation.signs 31 0xa2b1b2a1ba51a251ba412130321021b5b1a451a4b2a154b8b5985198ba85a8b4ba419580b54054b8b498b1985098ba859184b0849084b04343814081a841) = box12133_14_gram240_run0 :=
  box12133_14_gram240_run0_eq

def box12133_14_gram240 : Tree 12 := .close 31 0xa2b1b2a1ba51a251ba412130321021b5b1a451a4b2a154b8b5985198ba85a8b4ba419580b54054b8b498b1985098ba859184b0849084b04343814081a841
private theorem box12133_14_gram240_checked : box12133_14_gram240.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram238_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram240_run (by decide +kernel)

def box12133_14_gram238 : Tree 12 := .split 9 0x9031b580ba8493849184b084438140818031 4 8 (85122668211204) box12133_14_gram239 box12133_14_gram240
private theorem box12133_14_gram238_checked : box12133_14_gram238.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram234_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram238_run box12133_14_gram238_left_eq box12133_14_gram238_right_eq box12133_14_gram239_checked box12133_14_gram240_checked

def box12133_14_gram234 : Tree 12 := .split 0 0x0 1 8 (143099958150569) box12133_14_gram235 box12133_14_gram238
private theorem box12133_14_gram234_checked : box12133_14_gram234.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram233_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram234_run box12133_14_gram234_left_eq box12133_14_gram234_right_eq box12133_14_gram235_checked box12133_14_gram238_checked

private theorem box12133_14_gram241_run : box12133_14_gram233_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram233_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram233_right

private def box12133_14_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram233_right 0 0 1 8 (143099958150569) false).map Grid.toRows)
private def box12133_14_gram241_left : Option (Grid 12) := box12133_14_gram241_leftRows.map Grid.ofRows
private theorem box12133_14_gram241_left_eq : splitChild? row12133Orientation.signs box12133_14_gram233_right 0 0 1 8 (143099958150569) false = box12133_14_gram241_left := by decide +kernel

private def box12133_14_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram233_right 0 0 1 8 (143099958150569) true).map Grid.toRows)
private def box12133_14_gram241_right : Option (Grid 12) := box12133_14_gram241_rightRows.map Grid.ofRows
private theorem box12133_14_gram241_right_eq : splitChild? row12133Orientation.signs box12133_14_gram233_right 0 0 1 8 (143099958150569) true = box12133_14_gram241_right := by decide +kernel

private def box12133_14_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram241_left.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031))).map Grid.toRows)
private def box12133_14_gram242_run0 : Option (Grid 12) := box12133_14_gram242_run0Rows.map Grid.ofRows
private theorem box12133_14_gram242_run0_eq : (box12133_14_gram241_left.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031)) = box12133_14_gram242_run0 := by decide +kernel

private theorem box12133_14_gram242_run : box12133_14_gram241_left.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031) = box12133_14_gram242_run0 :=
  box12133_14_gram242_run0_eq

private def box12133_14_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram242_run0 0 0 4 8 (85122668211204) false).map Grid.toRows)
private def box12133_14_gram242_left : Option (Grid 12) := box12133_14_gram242_leftRows.map Grid.ofRows
private theorem box12133_14_gram242_left_eq : splitChild? row12133Orientation.signs box12133_14_gram242_run0 0 0 4 8 (85122668211204) false = box12133_14_gram242_left := by decide +kernel

private def box12133_14_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram242_run0 0 0 4 8 (85122668211204) true).map Grid.toRows)
private def box12133_14_gram242_right : Option (Grid 12) := box12133_14_gram242_rightRows.map Grid.ofRows
private theorem box12133_14_gram242_right_eq : splitChild? row12133Orientation.signs box12133_14_gram242_run0 0 0 4 8 (85122668211204) true = box12133_14_gram242_right := by decide +kernel

private def box12133_14_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram242_left.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841))).map Grid.toRows)
private def box12133_14_gram243_run0 : Option (Grid 12) := box12133_14_gram243_run0Rows.map Grid.ofRows
private theorem box12133_14_gram243_run0_eq : (box12133_14_gram242_left.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841)) = box12133_14_gram243_run0 := by decide +kernel

private theorem box12133_14_gram243_run : box12133_14_gram242_left.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841) = box12133_14_gram243_run0 :=
  box12133_14_gram243_run0_eq

def box12133_14_gram243 : Tree 12 := .close 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841
private theorem box12133_14_gram243_checked : box12133_14_gram243.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram242_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram243_run (by decide +kernel)

private def box12133_14_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram242_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841))).map Grid.toRows)
private def box12133_14_gram244_run0 : Option (Grid 12) := box12133_14_gram244_run0Rows.map Grid.ofRows
private theorem box12133_14_gram244_run0_eq : (box12133_14_gram242_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841)) = box12133_14_gram244_run0 := by decide +kernel

private theorem box12133_14_gram244_run : box12133_14_gram242_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841) = box12133_14_gram244_run0 :=
  box12133_14_gram244_run0_eq

def box12133_14_gram244 : Tree 12 := .close 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841
private theorem box12133_14_gram244_checked : box12133_14_gram244.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram242_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram244_run (by decide +kernel)

def box12133_14_gram242 : Tree 12 := .split 5 0xb580ba84b08440818031 4 8 (85122668211204) box12133_14_gram243 box12133_14_gram244
private theorem box12133_14_gram242_checked : box12133_14_gram242.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram241_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram242_run box12133_14_gram242_left_eq box12133_14_gram242_right_eq box12133_14_gram243_checked box12133_14_gram244_checked

private def box12133_14_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram241_right.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031))).map Grid.toRows)
private def box12133_14_gram245_run0 : Option (Grid 12) := box12133_14_gram245_run0Rows.map Grid.ofRows
private theorem box12133_14_gram245_run0_eq : (box12133_14_gram241_right.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031)) = box12133_14_gram245_run0 := by decide +kernel

private theorem box12133_14_gram245_run : box12133_14_gram241_right.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031) = box12133_14_gram245_run0 :=
  box12133_14_gram245_run0_eq

private def box12133_14_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram245_run0 0 0 4 8 (85122668211204) false).map Grid.toRows)
private def box12133_14_gram245_left : Option (Grid 12) := box12133_14_gram245_leftRows.map Grid.ofRows
private theorem box12133_14_gram245_left_eq : splitChild? row12133Orientation.signs box12133_14_gram245_run0 0 0 4 8 (85122668211204) false = box12133_14_gram245_left := by decide +kernel

private def box12133_14_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram245_run0 0 0 4 8 (85122668211204) true).map Grid.toRows)
private def box12133_14_gram245_right : Option (Grid 12) := box12133_14_gram245_rightRows.map Grid.ofRows
private theorem box12133_14_gram245_right_eq : splitChild? row12133Orientation.signs box12133_14_gram245_run0 0 0 4 8 (85122668211204) true = box12133_14_gram245_right := by decide +kernel

private def box12133_14_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram245_left.bind (run row12133Orientation.signs 14 0xba51ba4151a991b851b8b1a451a4b184a94154b8b498ba859184a841))).map Grid.toRows)
private def box12133_14_gram246_run0 : Option (Grid 12) := box12133_14_gram246_run0Rows.map Grid.ofRows
private theorem box12133_14_gram246_run0_eq : (box12133_14_gram245_left.bind (run row12133Orientation.signs 14 0xba51ba4151a991b851b8b1a451a4b184a94154b8b498ba859184a841)) = box12133_14_gram246_run0 := by decide +kernel

private theorem box12133_14_gram246_run : box12133_14_gram245_left.bind (run row12133Orientation.signs 14 0xba51ba4151a991b851b8b1a451a4b184a94154b8b498ba859184a841) = box12133_14_gram246_run0 :=
  box12133_14_gram246_run0_eq

def box12133_14_gram246 : Tree 12 := .close 14 0xba51ba4151a991b851b8b1a451a4b184a94154b8b498ba859184a841
private theorem box12133_14_gram246_checked : box12133_14_gram246.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram245_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram246_run (by decide +kernel)

private def box12133_14_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram245_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841))).map Grid.toRows)
private def box12133_14_gram247_run0 : Option (Grid 12) := box12133_14_gram247_run0Rows.map Grid.ofRows
private theorem box12133_14_gram247_run0_eq : (box12133_14_gram245_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841)) = box12133_14_gram247_run0 := by decide +kernel

private theorem box12133_14_gram247_run : box12133_14_gram245_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841) = box12133_14_gram247_run0 :=
  box12133_14_gram247_run0_eq

def box12133_14_gram247 : Tree 12 := .close 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841
private theorem box12133_14_gram247_checked : box12133_14_gram247.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram245_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram247_run (by decide +kernel)

def box12133_14_gram245 : Tree 12 := .split 5 0xb580ba84b08440818031 4 8 (85122668211204) box12133_14_gram246 box12133_14_gram247
private theorem box12133_14_gram245_checked : box12133_14_gram245.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram241_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram245_run box12133_14_gram245_left_eq box12133_14_gram245_right_eq box12133_14_gram246_checked box12133_14_gram247_checked

def box12133_14_gram241 : Tree 12 := .split 0 0x0 1 8 (143099958150569) box12133_14_gram242 box12133_14_gram245
private theorem box12133_14_gram241_checked : box12133_14_gram241.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram233_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram241_run box12133_14_gram241_left_eq box12133_14_gram241_right_eq box12133_14_gram242_checked box12133_14_gram245_checked

def box12133_14_gram233 : Tree 12 := .split 1 0xb498 1 10 (96485009565133) box12133_14_gram234 box12133_14_gram241
private theorem box12133_14_gram233_checked : box12133_14_gram233.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram205_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram233_run box12133_14_gram233_left_eq box12133_14_gram233_right_eq box12133_14_gram234_checked box12133_14_gram241_checked

def box12133_14_gram205 : Tree 12 := .split 0 0x0 4 8 (66341232893706) box12133_14_gram206 box12133_14_gram233
theorem box12133_14_gram205_checked : box12133_14_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram204_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram205_run box12133_14_gram205_left_eq box12133_14_gram205_right_eq box12133_14_gram206_checked box12133_14_gram233_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
