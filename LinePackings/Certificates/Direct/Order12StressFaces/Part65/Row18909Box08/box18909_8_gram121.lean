module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram120_left.bind (run row18909Orientation.signs 3 0x913263979083))).map Grid.toRows)
private def box18909_8_gram121_run0 : Option (Grid 12) := box18909_8_gram121_run0Rows.map Grid.ofRows
private theorem box18909_8_gram121_run0_eq : (box18909_8_gram120_left.bind (run row18909Orientation.signs 3 0x913263979083)) = box18909_8_gram121_run0 := by decide +kernel

private theorem box18909_8_gram121_run : box18909_8_gram120_left.bind (run row18909Orientation.signs 3 0x913263979083) = box18909_8_gram121_run0 :=
  box18909_8_gram121_run0_eq

private def box18909_8_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram121_run0 0 0 5 9 (127315271817036) false).map Grid.toRows)
private def box18909_8_gram121_left : Option (Grid 12) := box18909_8_gram121_leftRows.map Grid.ofRows
private theorem box18909_8_gram121_left_eq : splitChild? row18909Orientation.signs box18909_8_gram121_run0 0 0 5 9 (127315271817036) false = box18909_8_gram121_left := by decide +kernel

private def box18909_8_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram121_run0 0 0 5 9 (127315271817036) true).map Grid.toRows)
private def box18909_8_gram121_right : Option (Grid 12) := box18909_8_gram121_rightRows.map Grid.ofRows
private theorem box18909_8_gram121_right_eq : splitChild? row18909Orientation.signs box18909_8_gram121_run0 0 0 5 9 (127315271817036) true = box18909_8_gram121_right := by decide +kernel

private theorem box18909_8_gram122_run : box18909_8_gram121_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram121_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram121_left

private def box18909_8_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram121_left 0 0 1 9 (79227074611870) false).map Grid.toRows)
private def box18909_8_gram122_left : Option (Grid 12) := box18909_8_gram122_leftRows.map Grid.ofRows
private theorem box18909_8_gram122_left_eq : splitChild? row18909Orientation.signs box18909_8_gram121_left 0 0 1 9 (79227074611870) false = box18909_8_gram122_left := by decide +kernel

private def box18909_8_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram121_left 0 0 1 9 (79227074611870) true).map Grid.toRows)
private def box18909_8_gram122_right : Option (Grid 12) := box18909_8_gram122_rightRows.map Grid.ofRows
private theorem box18909_8_gram122_right_eq : splitChild? row18909Orientation.signs box18909_8_gram121_left 0 0 1 9 (79227074611870) true = box18909_8_gram122_right := by decide +kernel

private theorem box18909_8_gram123_run : box18909_8_gram122_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram122_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram122_left

private def box18909_8_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram122_left 0 0 3 9 (-160892363325204) false).map Grid.toRows)
private def box18909_8_gram123_left : Option (Grid 12) := box18909_8_gram123_leftRows.map Grid.ofRows
private theorem box18909_8_gram123_left_eq : splitChild? row18909Orientation.signs box18909_8_gram122_left 0 0 3 9 (-160892363325204) false = box18909_8_gram123_left := by decide +kernel

private def box18909_8_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram122_left 0 0 3 9 (-160892363325204) true).map Grid.toRows)
private def box18909_8_gram123_right : Option (Grid 12) := box18909_8_gram123_rightRows.map Grid.ofRows
private theorem box18909_8_gram123_right_eq : splitChild? row18909Orientation.signs box18909_8_gram122_left 0 0 3 9 (-160892363325204) true = box18909_8_gram123_right := by decide +kernel

private def box18909_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram123_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_8_gram124_run0 : Option (Grid 12) := box18909_8_gram124_run0Rows.map Grid.ofRows
private theorem box18909_8_gram124_run0_eq : (box18909_8_gram123_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_8_gram124_run0 := by decide +kernel

private theorem box18909_8_gram124_run : box18909_8_gram123_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_8_gram124_run0 :=
  box18909_8_gram124_run0_eq

def box18909_8_gram124 : Tree 12 := .close 1 0x9043
private theorem box18909_8_gram124_checked : box18909_8_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram123_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram124_run (by decide +kernel)

private theorem box18909_8_gram125_run : box18909_8_gram123_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram123_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram123_right

private def box18909_8_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram123_right 0 0 5 9 (94224709350790) false).map Grid.toRows)
private def box18909_8_gram125_left : Option (Grid 12) := box18909_8_gram125_leftRows.map Grid.ofRows
private theorem box18909_8_gram125_left_eq : splitChild? row18909Orientation.signs box18909_8_gram123_right 0 0 5 9 (94224709350790) false = box18909_8_gram125_left := by decide +kernel

private def box18909_8_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram123_right 0 0 5 9 (94224709350790) true).map Grid.toRows)
private def box18909_8_gram125_right : Option (Grid 12) := box18909_8_gram125_rightRows.map Grid.ofRows
private theorem box18909_8_gram125_right_eq : splitChild? row18909Orientation.signs box18909_8_gram123_right 0 0 5 9 (94224709350790) true = box18909_8_gram125_right := by decide +kernel

private theorem box18909_8_gram126_run : box18909_8_gram125_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram125_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram125_left

private def box18909_8_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram125_left 0 0 1 9 (50729054504981) false).map Grid.toRows)
private def box18909_8_gram126_left : Option (Grid 12) := box18909_8_gram126_leftRows.map Grid.ofRows
private theorem box18909_8_gram126_left_eq : splitChild? row18909Orientation.signs box18909_8_gram125_left 0 0 1 9 (50729054504981) false = box18909_8_gram126_left := by decide +kernel

private def box18909_8_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram125_left 0 0 1 9 (50729054504981) true).map Grid.toRows)
private def box18909_8_gram126_right : Option (Grid 12) := box18909_8_gram126_rightRows.map Grid.ofRows
private theorem box18909_8_gram126_right_eq : splitChild? row18909Orientation.signs box18909_8_gram125_left 0 0 1 9 (50729054504981) true = box18909_8_gram126_right := by decide +kernel

private def box18909_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram126_left.bind (run row18909Orientation.signs 32 0x6320321021536052653275a1a971a95163903210539792a5a195605275a16591a291a9719251905150312130612032105397a1952153605275a1a97150315397a19575a1a971a195a971a1956194725375914391a971))).map Grid.toRows)
private def box18909_8_gram127_run0 : Option (Grid 12) := box18909_8_gram127_run0Rows.map Grid.ofRows
private theorem box18909_8_gram127_run0_eq : (box18909_8_gram126_left.bind (run row18909Orientation.signs 32 0x6320321021536052653275a1a971a95163903210539792a5a195605275a16591a291a9719251905150312130612032105397a1952153605275a1a97150315397a19575a1a971a195a971a1956194725375914391a971)) = box18909_8_gram127_run0 := by decide +kernel

private def box18909_8_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram127_run0.bind (run row18909Orientation.signs 11 0x6320321021536052653275a1a971a951639032105397))).map Grid.toRows)
private def box18909_8_gram127_run32 : Option (Grid 12) := box18909_8_gram127_run32Rows.map Grid.ofRows
private theorem box18909_8_gram127_run32_eq : (box18909_8_gram127_run0.bind (run row18909Orientation.signs 11 0x6320321021536052653275a1a971a951639032105397)) = box18909_8_gram127_run32 := by decide +kernel

private theorem box18909_8_gram127_run : box18909_8_gram126_left.bind (run row18909Orientation.signs 43 0x6320321021536052653275a1a971a95163903210539792a5a195605275a16591a291a9719251905150312130612032105397a1952153605275a1a97150315397a19575a1a971a195a971a1956194725375914391a971) = box18909_8_gram127_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x6320321021536052653275a1a971a95163903210539792a5a195605275a16591a291a9719251905150312130612032105397a1952153605275a1a97150315397a19575a1a971a195a971a1956194725375914391a971 box18909_8_gram127_run0_eq (box18909_8_gram127_run32_eq)

private def box18909_8_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram127_run32 0 0 3 9 (-137782141837352) false).map Grid.toRows)
private def box18909_8_gram127_left : Option (Grid 12) := box18909_8_gram127_leftRows.map Grid.ofRows
private theorem box18909_8_gram127_left_eq : splitChild? row18909Orientation.signs box18909_8_gram127_run32 0 0 3 9 (-137782141837352) false = box18909_8_gram127_left := by decide +kernel

private def box18909_8_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram127_run32 0 0 3 9 (-137782141837352) true).map Grid.toRows)
private def box18909_8_gram127_right : Option (Grid 12) := box18909_8_gram127_rightRows.map Grid.ofRows
private theorem box18909_8_gram127_right_eq : splitChild? row18909Orientation.signs box18909_8_gram127_run32 0 0 3 9 (-137782141837352) true = box18909_8_gram127_right := by decide +kernel

private def box18909_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram127_left.bind (run row18909Orientation.signs 15 0x312032a5a2757593729392532153a2712130a397539772a5759372939253))).map Grid.toRows)
private def box18909_8_gram128_run0 : Option (Grid 12) := box18909_8_gram128_run0Rows.map Grid.ofRows
private theorem box18909_8_gram128_run0_eq : (box18909_8_gram127_left.bind (run row18909Orientation.signs 15 0x312032a5a2757593729392532153a2712130a397539772a5759372939253)) = box18909_8_gram128_run0 := by decide +kernel

private theorem box18909_8_gram128_run : box18909_8_gram127_left.bind (run row18909Orientation.signs 15 0x312032a5a2757593729392532153a2712130a397539772a5759372939253) = box18909_8_gram128_run0 :=
  box18909_8_gram128_run0_eq

def box18909_8_gram128 : Tree 12 := .close 15 0x312032a5a2757593729392532153a2712130a397539772a5759372939253
private theorem box18909_8_gram128_checked : box18909_8_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram127_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram128_run (by decide +kernel)

private def box18909_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram127_right.bind (run row18909Orientation.signs 32 0x6395985365328591639598536532859163959853653285916395985365328541543163956532321021532130321021538143213032102153213032102153213032102153213032102153213053977593))).map Grid.toRows)
private def box18909_8_gram129_run0 : Option (Grid 12) := box18909_8_gram129_run0Rows.map Grid.ofRows
private theorem box18909_8_gram129_run0_eq : (box18909_8_gram127_right.bind (run row18909Orientation.signs 32 0x6395985365328591639598536532859163959853653285916395985365328541543163956532321021532130321021538143213032102153213032102153213032102153213032102153213053977593)) = box18909_8_gram129_run0 := by decide +kernel

private def box18909_8_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram129_run0.bind (run row18909Orientation.signs 8 0x63959853653285916395985365328591))).map Grid.toRows)
private def box18909_8_gram129_run32 : Option (Grid 12) := box18909_8_gram129_run32Rows.map Grid.ofRows
private theorem box18909_8_gram129_run32_eq : (box18909_8_gram129_run0.bind (run row18909Orientation.signs 8 0x63959853653285916395985365328591)) = box18909_8_gram129_run32 := by decide +kernel

private theorem box18909_8_gram129_run : box18909_8_gram127_right.bind (run row18909Orientation.signs 40 0x6395985365328591639598536532859163959853653285916395985365328541543163956532321021532130321021538143213032102153213032102153213032102153213032102153213053977593) = box18909_8_gram129_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x6395985365328591639598536532859163959853653285916395985365328541543163956532321021532130321021538143213032102153213032102153213032102153213032102153213053977593 box18909_8_gram129_run0_eq (box18909_8_gram129_run32_eq)

private def box18909_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram129_run32 0 0 5 9 (77679428117667) false).map Grid.toRows)
private def box18909_8_gram129_left : Option (Grid 12) := box18909_8_gram129_leftRows.map Grid.ofRows
private theorem box18909_8_gram129_left_eq : splitChild? row18909Orientation.signs box18909_8_gram129_run32 0 0 5 9 (77679428117667) false = box18909_8_gram129_left := by decide +kernel

private def box18909_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram129_run32 0 0 5 9 (77679428117667) true).map Grid.toRows)
private def box18909_8_gram129_right : Option (Grid 12) := box18909_8_gram129_rightRows.map Grid.ofRows
private theorem box18909_8_gram129_right_eq : splitChild? row18909Orientation.signs box18909_8_gram129_run32 0 0 5 9 (77679428117667) true = box18909_8_gram129_right := by decide +kernel

private def box18909_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram129_left.bind (run row18909Orientation.signs 32 0x65808560852086baa6b8a8b682b6a69586959865b2658543b562605265328591a9714351a831543182315031438086baa6b8a3975397a8b65496a69586956495a3956395a1959853653275a1a891a6918591a971a9514051854154966395a1956195985364536152653285915491))).map Grid.toRows)
private def box18909_8_gram130_run0 : Option (Grid 12) := box18909_8_gram130_run0Rows.map Grid.ofRows
private theorem box18909_8_gram130_run0_eq : (box18909_8_gram129_left.bind (run row18909Orientation.signs 32 0x65808560852086baa6b8a8b682b6a69586959865b2658543b562605265328591a9714351a831543182315031438086baa6b8a3975397a8b65496a69586956495a3956395a1959853653275a1a891a6918591a971a9514051854154966395a1956195985364536152653285915491)) = box18909_8_gram130_run0 := by decide +kernel

private def box18909_8_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram130_run0.bind (run row18909Orientation.signs 23 0x65808560852086baa6b8a8b682b6a69586959865b2658543b562605265328591a9714351a8315431823150314380))).map Grid.toRows)
private def box18909_8_gram130_run32 : Option (Grid 12) := box18909_8_gram130_run32Rows.map Grid.ofRows
private theorem box18909_8_gram130_run32_eq : (box18909_8_gram130_run0.bind (run row18909Orientation.signs 23 0x65808560852086baa6b8a8b682b6a69586959865b2658543b562605265328591a9714351a8315431823150314380)) = box18909_8_gram130_run32 := by decide +kernel

private theorem box18909_8_gram130_run : box18909_8_gram129_left.bind (run row18909Orientation.signs 55 0x65808560852086baa6b8a8b682b6a69586959865b2658543b562605265328591a9714351a831543182315031438086baa6b8a3975397a8b65496a69586956495a3956395a1959853653275a1a891a6918591a971a9514051854154966395a1956195985364536152653285915491) = box18909_8_gram130_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0x65808560852086baa6b8a8b682b6a69586959865b2658543b562605265328591a9714351a831543182315031438086baa6b8a3975397a8b65496a69586956495a3956395a1959853653275a1a891a6918591a971a9514051854154966395a1956195985364536152653285915491 box18909_8_gram130_run0_eq (box18909_8_gram130_run32_eq)

def box18909_8_gram130 : Tree 12 := .close 55 0x65808560852086baa6b8a8b682b6a69586959865b2658543b562605265328591a9714351a831543182315031438086baa6b8a3975397a8b65496a69586956495a3956395a1959853653275a1a891a6918591a971a9514051854154966395a1956195985364536152653285915491
private theorem box18909_8_gram130_checked : box18909_8_gram130.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram129_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram130_run (by decide +kernel)

private def box18909_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram129_right.bind (run row18909Orientation.signs 8 0x10a3a352a052a231a031a397a052a951))).map Grid.toRows)
private def box18909_8_gram131_run0 : Option (Grid 12) := box18909_8_gram131_run0Rows.map Grid.ofRows
private theorem box18909_8_gram131_run0_eq : (box18909_8_gram129_right.bind (run row18909Orientation.signs 8 0x10a3a352a052a231a031a397a052a951)) = box18909_8_gram131_run0 := by decide +kernel

private theorem box18909_8_gram131_run : box18909_8_gram129_right.bind (run row18909Orientation.signs 8 0x10a3a352a052a231a031a397a052a951) = box18909_8_gram131_run0 :=
  box18909_8_gram131_run0_eq

def box18909_8_gram131 : Tree 12 := .close 8 0x10a3a352a052a231a031a397a052a951
private theorem box18909_8_gram131_checked : box18909_8_gram131.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram129_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram131_run (by decide +kernel)

def box18909_8_gram129 : Tree 12 := .split 40 0x6395985365328591639598536532859163959853653285916395985365328541543163956532321021532130321021538143213032102153213032102153213032102153213032102153213053977593 5 9 (77679428117667) box18909_8_gram130 box18909_8_gram131
private theorem box18909_8_gram129_checked : box18909_8_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram127_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram129_run box18909_8_gram129_left_eq box18909_8_gram129_right_eq box18909_8_gram130_checked box18909_8_gram131_checked

def box18909_8_gram127 : Tree 12 := .split 43 0x6320321021536052653275a1a971a95163903210539792a5a195605275a16591a291a9719251905150312130612032105397a1952153605275a1a97150315397a19575a1a971a195a971a1956194725375914391a971 3 9 (-137782141837352) box18909_8_gram128 box18909_8_gram129
private theorem box18909_8_gram127_checked : box18909_8_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram126_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram127_run box18909_8_gram127_left_eq box18909_8_gram127_right_eq box18909_8_gram128_checked box18909_8_gram129_checked

private def box18909_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram126_right.bind (run row18909Orientation.signs 9 0x605250315341a39754914391a97190519031))).map Grid.toRows)
private def box18909_8_gram132_run0 : Option (Grid 12) := box18909_8_gram132_run0Rows.map Grid.ofRows
private theorem box18909_8_gram132_run0_eq : (box18909_8_gram126_right.bind (run row18909Orientation.signs 9 0x605250315341a39754914391a97190519031)) = box18909_8_gram132_run0 := by decide +kernel

private theorem box18909_8_gram132_run : box18909_8_gram126_right.bind (run row18909Orientation.signs 9 0x605250315341a39754914391a97190519031) = box18909_8_gram132_run0 :=
  box18909_8_gram132_run0_eq

private def box18909_8_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram132_run0 0 0 3 9 (-137782141837352) false).map Grid.toRows)
private def box18909_8_gram132_left : Option (Grid 12) := box18909_8_gram132_leftRows.map Grid.ofRows
private theorem box18909_8_gram132_left_eq : splitChild? row18909Orientation.signs box18909_8_gram132_run0 0 0 3 9 (-137782141837352) false = box18909_8_gram132_left := by decide +kernel

private def box18909_8_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram132_run0 0 0 3 9 (-137782141837352) true).map Grid.toRows)
private def box18909_8_gram132_right : Option (Grid 12) := box18909_8_gram132_rightRows.map Grid.ofRows
private theorem box18909_8_gram132_right_eq : splitChild? row18909Orientation.signs box18909_8_gram132_run0 0 0 3 9 (-137782141837352) true = box18909_8_gram132_right := by decide +kernel

private def box18909_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram132_left.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_8_gram133_run0 : Option (Grid 12) := box18909_8_gram133_run0Rows.map Grid.ofRows
private theorem box18909_8_gram133_run0_eq : (box18909_8_gram132_left.bind (run row18909Orientation.signs 1 0x9531)) = box18909_8_gram133_run0 := by decide +kernel

private theorem box18909_8_gram133_run : box18909_8_gram132_left.bind (run row18909Orientation.signs 1 0x9531) = box18909_8_gram133_run0 :=
  box18909_8_gram133_run0_eq

def box18909_8_gram133 : Tree 12 := .close 1 0x9531
private theorem box18909_8_gram133_checked : box18909_8_gram133.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram132_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram133_run (by decide +kernel)

private def box18909_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram132_right.bind (run row18909Orientation.signs 30 0x3210219632a5a26591656194a65392535362615265326591639192616451321021966395619561946453925361526532213032106395215365326390))).map Grid.toRows)
private def box18909_8_gram134_run0 : Option (Grid 12) := box18909_8_gram134_run0Rows.map Grid.ofRows
private theorem box18909_8_gram134_run0_eq : (box18909_8_gram132_right.bind (run row18909Orientation.signs 30 0x3210219632a5a26591656194a65392535362615265326591639192616451321021966395619561946453925361526532213032106395215365326390)) = box18909_8_gram134_run0 := by decide +kernel

private theorem box18909_8_gram134_run : box18909_8_gram132_right.bind (run row18909Orientation.signs 30 0x3210219632a5a26591656194a65392535362615265326591639192616451321021966395619561946453925361526532213032106395215365326390) = box18909_8_gram134_run0 :=
  box18909_8_gram134_run0_eq

def box18909_8_gram134 : Tree 12 := .close 30 0x3210219632a5a26591656194a65392535362615265326591639192616451321021966395619561946453925361526532213032106395215365326390
private theorem box18909_8_gram134_checked : box18909_8_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram132_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram134_run (by decide +kernel)

def box18909_8_gram132 : Tree 12 := .split 9 0x605250315341a39754914391a97190519031 3 9 (-137782141837352) box18909_8_gram133 box18909_8_gram134
private theorem box18909_8_gram132_checked : box18909_8_gram132.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram126_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram132_run box18909_8_gram132_left_eq box18909_8_gram132_right_eq box18909_8_gram133_checked box18909_8_gram134_checked

def box18909_8_gram126 : Tree 12 := .split 0 0x0 1 9 (50729054504981) box18909_8_gram127 box18909_8_gram132
private theorem box18909_8_gram126_checked : box18909_8_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram125_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram126_run box18909_8_gram126_left_eq box18909_8_gram126_right_eq box18909_8_gram127_checked box18909_8_gram132_checked

private def box18909_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram125_right.bind (run row18909Orientation.signs 5 0xa195a971a195a971a195))).map Grid.toRows)
private def box18909_8_gram135_run0 : Option (Grid 12) := box18909_8_gram135_run0Rows.map Grid.ofRows
private theorem box18909_8_gram135_run0_eq : (box18909_8_gram125_right.bind (run row18909Orientation.signs 5 0xa195a971a195a971a195)) = box18909_8_gram135_run0 := by decide +kernel

private theorem box18909_8_gram135_run : box18909_8_gram125_right.bind (run row18909Orientation.signs 5 0xa195a971a195a971a195) = box18909_8_gram135_run0 :=
  box18909_8_gram135_run0_eq

private def box18909_8_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram135_run0 0 0 1 9 (50729054504981) false).map Grid.toRows)
private def box18909_8_gram135_left : Option (Grid 12) := box18909_8_gram135_leftRows.map Grid.ofRows
private theorem box18909_8_gram135_left_eq : splitChild? row18909Orientation.signs box18909_8_gram135_run0 0 0 1 9 (50729054504981) false = box18909_8_gram135_left := by decide +kernel

private def box18909_8_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram135_run0 0 0 1 9 (50729054504981) true).map Grid.toRows)
private def box18909_8_gram135_right : Option (Grid 12) := box18909_8_gram135_rightRows.map Grid.ofRows
private theorem box18909_8_gram135_right_eq : splitChild? row18909Orientation.signs box18909_8_gram135_run0 0 0 1 9 (50729054504981) true = box18909_8_gram135_right := by decide +kernel

private def box18909_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram135_left.bind (run row18909Orientation.signs 10 0x10a3a352a031a397a195a052a291a971a9519251))).map Grid.toRows)
private def box18909_8_gram136_run0 : Option (Grid 12) := box18909_8_gram136_run0Rows.map Grid.ofRows
private theorem box18909_8_gram136_run0_eq : (box18909_8_gram135_left.bind (run row18909Orientation.signs 10 0x10a3a352a031a397a195a052a291a971a9519251)) = box18909_8_gram136_run0 := by decide +kernel

private theorem box18909_8_gram136_run : box18909_8_gram135_left.bind (run row18909Orientation.signs 10 0x10a3a352a031a397a195a052a291a971a9519251) = box18909_8_gram136_run0 :=
  box18909_8_gram136_run0_eq

def box18909_8_gram136 : Tree 12 := .close 10 0x10a3a352a031a397a195a052a291a971a9519251
private theorem box18909_8_gram136_checked : box18909_8_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram135_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram136_run (by decide +kernel)

private def box18909_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram135_right.bind (run row18909Orientation.signs 26 0x312032a5a210a3975397a195a05275a1a971a951a231a031a397a195a043a971a951a397a097a495a195709354914391a9719051))).map Grid.toRows)
private def box18909_8_gram137_run0 : Option (Grid 12) := box18909_8_gram137_run0Rows.map Grid.ofRows
private theorem box18909_8_gram137_run0_eq : (box18909_8_gram135_right.bind (run row18909Orientation.signs 26 0x312032a5a210a3975397a195a05275a1a971a951a231a031a397a195a043a971a951a397a097a495a195709354914391a9719051)) = box18909_8_gram137_run0 := by decide +kernel

private theorem box18909_8_gram137_run : box18909_8_gram135_right.bind (run row18909Orientation.signs 26 0x312032a5a210a3975397a195a05275a1a971a951a231a031a397a195a043a971a951a397a097a495a195709354914391a9719051) = box18909_8_gram137_run0 :=
  box18909_8_gram137_run0_eq

def box18909_8_gram137 : Tree 12 := .close 26 0x312032a5a210a3975397a195a05275a1a971a951a231a031a397a195a043a971a951a397a097a495a195709354914391a9719051
private theorem box18909_8_gram137_checked : box18909_8_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram135_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram137_run (by decide +kernel)

def box18909_8_gram135 : Tree 12 := .split 5 0xa195a971a195a971a195 1 9 (50729054504981) box18909_8_gram136 box18909_8_gram137
private theorem box18909_8_gram135_checked : box18909_8_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram125_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram135_run box18909_8_gram135_left_eq box18909_8_gram135_right_eq box18909_8_gram136_checked box18909_8_gram137_checked

def box18909_8_gram125 : Tree 12 := .split 0 0x0 5 9 (94224709350790) box18909_8_gram126 box18909_8_gram135
private theorem box18909_8_gram125_checked : box18909_8_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram123_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram125_run box18909_8_gram125_left_eq box18909_8_gram125_right_eq box18909_8_gram126_checked box18909_8_gram135_checked

def box18909_8_gram123 : Tree 12 := .split 0 0x0 3 9 (-160892363325204) box18909_8_gram124 box18909_8_gram125
private theorem box18909_8_gram123_checked : box18909_8_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram122_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram123_run box18909_8_gram123_left_eq box18909_8_gram123_right_eq box18909_8_gram124_checked box18909_8_gram125_checked

private def box18909_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram122_right.bind (run row18909Orientation.signs 28 0x52a3a253a35253919351a23191303210a195a9757593215375a153919351534190319130a397a195915354914391a9719351953190319321))).map Grid.toRows)
private def box18909_8_gram138_run0 : Option (Grid 12) := box18909_8_gram138_run0Rows.map Grid.ofRows
private theorem box18909_8_gram138_run0_eq : (box18909_8_gram122_right.bind (run row18909Orientation.signs 28 0x52a3a253a35253919351a23191303210a195a9757593215375a153919351534190319130a397a195915354914391a9719351953190319321)) = box18909_8_gram138_run0 := by decide +kernel

private theorem box18909_8_gram138_run : box18909_8_gram122_right.bind (run row18909Orientation.signs 28 0x52a3a253a35253919351a23191303210a195a9757593215375a153919351534190319130a397a195915354914391a9719351953190319321) = box18909_8_gram138_run0 :=
  box18909_8_gram138_run0_eq

def box18909_8_gram138 : Tree 12 := .close 28 0x52a3a253a35253919351a23191303210a195a9757593215375a153919351534190319130a397a195915354914391a9719351953190319321
private theorem box18909_8_gram138_checked : box18909_8_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram122_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram138_run (by decide +kernel)

def box18909_8_gram122 : Tree 12 := .split 0 0x0 1 9 (79227074611870) box18909_8_gram123 box18909_8_gram138
private theorem box18909_8_gram122_checked : box18909_8_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram121_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram122_run box18909_8_gram122_left_eq box18909_8_gram122_right_eq box18909_8_gram123_checked box18909_8_gram138_checked

private theorem box18909_8_gram139_run : box18909_8_gram121_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram121_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram121_right

private def box18909_8_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram121_right 0 0 1 9 (73324149407440) false).map Grid.toRows)
private def box18909_8_gram139_left : Option (Grid 12) := box18909_8_gram139_leftRows.map Grid.ofRows
private theorem box18909_8_gram139_left_eq : splitChild? row18909Orientation.signs box18909_8_gram121_right 0 0 1 9 (73324149407440) false = box18909_8_gram139_left := by decide +kernel

private def box18909_8_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram121_right 0 0 1 9 (73324149407440) true).map Grid.toRows)
private def box18909_8_gram139_right : Option (Grid 12) := box18909_8_gram139_rightRows.map Grid.ofRows
private theorem box18909_8_gram139_right_eq : splitChild? row18909Orientation.signs box18909_8_gram121_right 0 0 1 9 (73324149407440) true = box18909_8_gram139_right := by decide +kernel

private theorem box18909_8_gram140_run : box18909_8_gram139_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram139_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram139_left

private def box18909_8_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram139_left 0 0 3 9 (-160892363325204) false).map Grid.toRows)
private def box18909_8_gram140_left : Option (Grid 12) := box18909_8_gram140_leftRows.map Grid.ofRows
private theorem box18909_8_gram140_left_eq : splitChild? row18909Orientation.signs box18909_8_gram139_left 0 0 3 9 (-160892363325204) false = box18909_8_gram140_left := by decide +kernel

private def box18909_8_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram139_left 0 0 3 9 (-160892363325204) true).map Grid.toRows)
private def box18909_8_gram140_right : Option (Grid 12) := box18909_8_gram140_rightRows.map Grid.ofRows
private theorem box18909_8_gram140_right_eq : splitChild? row18909Orientation.signs box18909_8_gram139_left 0 0 3 9 (-160892363325204) true = box18909_8_gram140_right := by decide +kernel

private def box18909_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram140_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_8_gram141_run0 : Option (Grid 12) := box18909_8_gram141_run0Rows.map Grid.ofRows
private theorem box18909_8_gram141_run0_eq : (box18909_8_gram140_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_8_gram141_run0 := by decide +kernel

private theorem box18909_8_gram141_run : box18909_8_gram140_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_8_gram141_run0 :=
  box18909_8_gram141_run0_eq

def box18909_8_gram141 : Tree 12 := .close 1 0x9043
private theorem box18909_8_gram141_checked : box18909_8_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram140_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram141_run (by decide +kernel)

private def box18909_8_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram140_right.bind (run row18909Orientation.signs 3 0xa951a1759532))).map Grid.toRows)
private def box18909_8_gram142_run0 : Option (Grid 12) := box18909_8_gram142_run0Rows.map Grid.ofRows
private theorem box18909_8_gram142_run0_eq : (box18909_8_gram140_right.bind (run row18909Orientation.signs 3 0xa951a1759532)) = box18909_8_gram142_run0 := by decide +kernel

private theorem box18909_8_gram142_run : box18909_8_gram140_right.bind (run row18909Orientation.signs 3 0xa951a1759532) = box18909_8_gram142_run0 :=
  box18909_8_gram142_run0_eq

private def box18909_8_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram142_run0 0 0 5 9 (157680992194008) false).map Grid.toRows)
private def box18909_8_gram142_left : Option (Grid 12) := box18909_8_gram142_leftRows.map Grid.ofRows
private theorem box18909_8_gram142_left_eq : splitChild? row18909Orientation.signs box18909_8_gram142_run0 0 0 5 9 (157680992194008) false = box18909_8_gram142_left := by decide +kernel

private def box18909_8_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram142_run0 0 0 5 9 (157680992194008) true).map Grid.toRows)
private def box18909_8_gram142_right : Option (Grid 12) := box18909_8_gram142_rightRows.map Grid.ofRows
private theorem box18909_8_gram142_right_eq : splitChild? row18909Orientation.signs box18909_8_gram142_run0 0 0 5 9 (157680992194008) true = box18909_8_gram142_right := by decide +kernel

private def box18909_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram142_left.bind (run row18909Orientation.signs 10 0xa253a352a2313210a397a195a971a951a1952195))).map Grid.toRows)
private def box18909_8_gram143_run0 : Option (Grid 12) := box18909_8_gram143_run0Rows.map Grid.ofRows
private theorem box18909_8_gram143_run0_eq : (box18909_8_gram142_left.bind (run row18909Orientation.signs 10 0xa253a352a2313210a397a195a971a951a1952195)) = box18909_8_gram143_run0 := by decide +kernel

private theorem box18909_8_gram143_run : box18909_8_gram142_left.bind (run row18909Orientation.signs 10 0xa253a352a2313210a397a195a971a951a1952195) = box18909_8_gram143_run0 :=
  box18909_8_gram143_run0_eq

def box18909_8_gram143 : Tree 12 := .close 10 0xa253a352a2313210a397a195a971a951a1952195
private theorem box18909_8_gram143_checked : box18909_8_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram142_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram143_run (by decide +kernel)

private def box18909_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram142_right.bind (run row18909Orientation.signs 3 0x321032952195))).map Grid.toRows)
private def box18909_8_gram144_run0 : Option (Grid 12) := box18909_8_gram144_run0Rows.map Grid.ofRows
private theorem box18909_8_gram144_run0_eq : (box18909_8_gram142_right.bind (run row18909Orientation.signs 3 0x321032952195)) = box18909_8_gram144_run0 := by decide +kernel

private theorem box18909_8_gram144_run : box18909_8_gram142_right.bind (run row18909Orientation.signs 3 0x321032952195) = box18909_8_gram144_run0 :=
  box18909_8_gram144_run0_eq

def box18909_8_gram144 : Tree 12 := .close 3 0x321032952195
private theorem box18909_8_gram144_checked : box18909_8_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram142_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram144_run (by decide +kernel)

def box18909_8_gram142 : Tree 12 := .split 3 0xa951a1759532 5 9 (157680992194008) box18909_8_gram143 box18909_8_gram144
private theorem box18909_8_gram142_checked : box18909_8_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram140_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram142_run box18909_8_gram142_left_eq box18909_8_gram142_right_eq box18909_8_gram143_checked box18909_8_gram144_checked

def box18909_8_gram140 : Tree 12 := .split 0 0x0 3 9 (-160892363325204) box18909_8_gram141 box18909_8_gram142
private theorem box18909_8_gram140_checked : box18909_8_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram139_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram140_run box18909_8_gram140_left_eq box18909_8_gram140_right_eq box18909_8_gram141_checked box18909_8_gram142_checked

private theorem box18909_8_gram145_run : box18909_8_gram139_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram139_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram139_right

private def box18909_8_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram139_right 0 0 3 9 (-150765991676339) false).map Grid.toRows)
private def box18909_8_gram145_left : Option (Grid 12) := box18909_8_gram145_leftRows.map Grid.ofRows
private theorem box18909_8_gram145_left_eq : splitChild? row18909Orientation.signs box18909_8_gram139_right 0 0 3 9 (-150765991676339) false = box18909_8_gram145_left := by decide +kernel

private def box18909_8_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram139_right 0 0 3 9 (-150765991676339) true).map Grid.toRows)
private def box18909_8_gram145_right : Option (Grid 12) := box18909_8_gram145_rightRows.map Grid.ofRows
private theorem box18909_8_gram145_right_eq : splitChild? row18909Orientation.signs box18909_8_gram139_right 0 0 3 9 (-150765991676339) true = box18909_8_gram145_right := by decide +kernel

private def box18909_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram145_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_8_gram146_run0 : Option (Grid 12) := box18909_8_gram146_run0Rows.map Grid.ofRows
private theorem box18909_8_gram146_run0_eq : (box18909_8_gram145_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_8_gram146_run0 := by decide +kernel

private theorem box18909_8_gram146_run : box18909_8_gram145_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_8_gram146_run0 :=
  box18909_8_gram146_run0_eq

def box18909_8_gram146 : Tree 12 := .close 1 0x9031
private theorem box18909_8_gram146_checked : box18909_8_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram145_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram146_run (by decide +kernel)

private def box18909_8_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram145_right.bind (run row18909Orientation.signs 5 0x91309031913095329031))).map Grid.toRows)
private def box18909_8_gram147_run0 : Option (Grid 12) := box18909_8_gram147_run0Rows.map Grid.ofRows
private theorem box18909_8_gram147_run0_eq : (box18909_8_gram145_right.bind (run row18909Orientation.signs 5 0x91309031913095329031)) = box18909_8_gram147_run0 := by decide +kernel

private theorem box18909_8_gram147_run : box18909_8_gram145_right.bind (run row18909Orientation.signs 5 0x91309031913095329031) = box18909_8_gram147_run0 :=
  box18909_8_gram147_run0_eq

private def box18909_8_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram147_run0 0 0 5 9 (157084010384574) false).map Grid.toRows)
private def box18909_8_gram147_left : Option (Grid 12) := box18909_8_gram147_leftRows.map Grid.ofRows
private theorem box18909_8_gram147_left_eq : splitChild? row18909Orientation.signs box18909_8_gram147_run0 0 0 5 9 (157084010384574) false = box18909_8_gram147_left := by decide +kernel

private def box18909_8_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram147_run0 0 0 5 9 (157084010384574) true).map Grid.toRows)
private def box18909_8_gram147_right : Option (Grid 12) := box18909_8_gram147_rightRows.map Grid.ofRows
private theorem box18909_8_gram147_right_eq : splitChild? row18909Orientation.signs box18909_8_gram147_run0 0 0 5 9 (157084010384574) true = box18909_8_gram147_right := by decide +kernel

private def box18909_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram147_left.bind (run row18909Orientation.signs 28 0xa195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a195a971a951a195a971a195a971a195a971a195a971))).map Grid.toRows)
private def box18909_8_gram148_run0 : Option (Grid 12) := box18909_8_gram148_run0Rows.map Grid.ofRows
private theorem box18909_8_gram148_run0_eq : (box18909_8_gram147_left.bind (run row18909Orientation.signs 28 0xa195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a195a971a951a195a971a195a971a195a971a195a971)) = box18909_8_gram148_run0 := by decide +kernel

private theorem box18909_8_gram148_run : box18909_8_gram147_left.bind (run row18909Orientation.signs 28 0xa195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a195a971a951a195a971a195a971a195a971a195a971) = box18909_8_gram148_run0 :=
  box18909_8_gram148_run0_eq

private def box18909_8_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram148_run0 0 0 1 9 (93417842199747) false).map Grid.toRows)
private def box18909_8_gram148_left : Option (Grid 12) := box18909_8_gram148_leftRows.map Grid.ofRows
private theorem box18909_8_gram148_left_eq : splitChild? row18909Orientation.signs box18909_8_gram148_run0 0 0 1 9 (93417842199747) false = box18909_8_gram148_left := by decide +kernel

private def box18909_8_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram148_run0 0 0 1 9 (93417842199747) true).map Grid.toRows)
private def box18909_8_gram148_right : Option (Grid 12) := box18909_8_gram148_rightRows.map Grid.ofRows
private theorem box18909_8_gram148_right_eq : splitChild? row18909Orientation.signs box18909_8_gram148_run0 0 0 1 9 (93417842199747) true = box18909_8_gram148_right := by decide +kernel

private def box18909_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram148_left.bind (run row18909Orientation.signs 10 0xa253a352a231a3975397a19575a17591a971a951))).map Grid.toRows)
private def box18909_8_gram149_run0 : Option (Grid 12) := box18909_8_gram149_run0Rows.map Grid.ofRows
private theorem box18909_8_gram149_run0_eq : (box18909_8_gram148_left.bind (run row18909Orientation.signs 10 0xa253a352a231a3975397a19575a17591a971a951)) = box18909_8_gram149_run0 := by decide +kernel

private theorem box18909_8_gram149_run : box18909_8_gram148_left.bind (run row18909Orientation.signs 10 0xa253a352a231a3975397a19575a17591a971a951) = box18909_8_gram149_run0 :=
  box18909_8_gram149_run0_eq

def box18909_8_gram149 : Tree 12 := .close 10 0xa253a352a231a3975397a19575a17591a971a951
private theorem box18909_8_gram149_checked : box18909_8_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram148_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram149_run (by decide +kernel)

private def box18909_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram148_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_8_gram150_run0 : Option (Grid 12) := box18909_8_gram150_run0Rows.map Grid.ofRows
private theorem box18909_8_gram150_run0_eq : (box18909_8_gram148_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_8_gram150_run0 := by decide +kernel

private theorem box18909_8_gram150_run : box18909_8_gram148_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_8_gram150_run0 :=
  box18909_8_gram150_run0_eq

def box18909_8_gram150 : Tree 12 := .close 1 0x9031
private theorem box18909_8_gram150_checked : box18909_8_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram148_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram150_run (by decide +kernel)

def box18909_8_gram148 : Tree 12 := .split 28 0xa195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a195a971a951a195a971a195a971a195a971a195a971 1 9 (93417842199747) box18909_8_gram149 box18909_8_gram150
private theorem box18909_8_gram148_checked : box18909_8_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram147_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram148_run box18909_8_gram148_left_eq box18909_8_gram148_right_eq box18909_8_gram149_checked box18909_8_gram150_checked

private def box18909_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram147_right.bind (run row18909Orientation.signs 3 0x312032952195))).map Grid.toRows)
private def box18909_8_gram151_run0 : Option (Grid 12) := box18909_8_gram151_run0Rows.map Grid.ofRows
private theorem box18909_8_gram151_run0_eq : (box18909_8_gram147_right.bind (run row18909Orientation.signs 3 0x312032952195)) = box18909_8_gram151_run0 := by decide +kernel

private theorem box18909_8_gram151_run : box18909_8_gram147_right.bind (run row18909Orientation.signs 3 0x312032952195) = box18909_8_gram151_run0 :=
  box18909_8_gram151_run0_eq

def box18909_8_gram151 : Tree 12 := .close 3 0x312032952195
private theorem box18909_8_gram151_checked : box18909_8_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram147_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram151_run (by decide +kernel)

def box18909_8_gram147 : Tree 12 := .split 5 0x91309031913095329031 5 9 (157084010384574) box18909_8_gram148 box18909_8_gram151
private theorem box18909_8_gram147_checked : box18909_8_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram145_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram147_run box18909_8_gram147_left_eq box18909_8_gram147_right_eq box18909_8_gram148_checked box18909_8_gram151_checked

def box18909_8_gram145 : Tree 12 := .split 0 0x0 3 9 (-150765991676339) box18909_8_gram146 box18909_8_gram147
private theorem box18909_8_gram145_checked : box18909_8_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram139_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram145_run box18909_8_gram145_left_eq box18909_8_gram145_right_eq box18909_8_gram146_checked box18909_8_gram147_checked

def box18909_8_gram139 : Tree 12 := .split 0 0x0 1 9 (73324149407440) box18909_8_gram140 box18909_8_gram145
private theorem box18909_8_gram139_checked : box18909_8_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram121_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram139_run box18909_8_gram139_left_eq box18909_8_gram139_right_eq box18909_8_gram140_checked box18909_8_gram145_checked

def box18909_8_gram121 : Tree 12 := .split 3 0x913263979083 5 9 (127315271817036) box18909_8_gram122 box18909_8_gram139
theorem box18909_8_gram121_checked : box18909_8_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram120_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram121_run box18909_8_gram121_left_eq box18909_8_gram121_right_eq box18909_8_gram122_checked box18909_8_gram139_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
