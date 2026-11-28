module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_9_gram118_run : box12112_9_gram117_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram117_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram117_left

private def box12112_9_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram117_left 0 0 2 3 (47839715449381) false).map Grid.toRows)
private def box12112_9_gram118_left : Option (Grid 12) := box12112_9_gram118_leftRows.map Grid.ofRows
private theorem box12112_9_gram118_left_eq : splitChild? row12112Orientation.signs box12112_9_gram117_left 0 0 2 3 (47839715449381) false = box12112_9_gram118_left := by decide +kernel

private def box12112_9_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram117_left 0 0 2 3 (47839715449381) true).map Grid.toRows)
private def box12112_9_gram118_right : Option (Grid 12) := box12112_9_gram118_rightRows.map Grid.ofRows
private theorem box12112_9_gram118_right_eq : splitChild? row12112Orientation.signs box12112_9_gram117_left 0 0 2 3 (47839715449381) true = box12112_9_gram118_right := by decide +kernel

private def box12112_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram118_left.bind (run row12112Orientation.signs 2 0x86322130))).map Grid.toRows)
private def box12112_9_gram119_run0 : Option (Grid 12) := box12112_9_gram119_run0Rows.map Grid.ofRows
private theorem box12112_9_gram119_run0_eq : (box12112_9_gram118_left.bind (run row12112Orientation.signs 2 0x86322130)) = box12112_9_gram119_run0 := by decide +kernel

private theorem box12112_9_gram119_run : box12112_9_gram118_left.bind (run row12112Orientation.signs 2 0x86322130) = box12112_9_gram119_run0 :=
  box12112_9_gram119_run0_eq

private def box12112_9_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram119_run0 0 0 3 6 (-11003575320874) false).map Grid.toRows)
private def box12112_9_gram119_left : Option (Grid 12) := box12112_9_gram119_leftRows.map Grid.ofRows
private theorem box12112_9_gram119_left_eq : splitChild? row12112Orientation.signs box12112_9_gram119_run0 0 0 3 6 (-11003575320874) false = box12112_9_gram119_left := by decide +kernel

private def box12112_9_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram119_run0 0 0 3 6 (-11003575320874) true).map Grid.toRows)
private def box12112_9_gram119_right : Option (Grid 12) := box12112_9_gram119_rightRows.map Grid.ofRows
private theorem box12112_9_gram119_right_eq : splitChild? row12112Orientation.signs box12112_9_gram119_run0 0 0 3 6 (-11003575320874) true = box12112_9_gram119_right := by decide +kernel

private def box12112_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram119_left.bind (run row12112Orientation.signs 5 0x75637683867386326532))).map Grid.toRows)
private def box12112_9_gram120_run0 : Option (Grid 12) := box12112_9_gram120_run0Rows.map Grid.ofRows
private theorem box12112_9_gram120_run0_eq : (box12112_9_gram119_left.bind (run row12112Orientation.signs 5 0x75637683867386326532)) = box12112_9_gram120_run0 := by decide +kernel

private theorem box12112_9_gram120_run : box12112_9_gram119_left.bind (run row12112Orientation.signs 5 0x75637683867386326532) = box12112_9_gram120_run0 :=
  box12112_9_gram120_run0_eq

private def box12112_9_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram120_run0 0 0 2 8 (-182236180419091) false).map Grid.toRows)
private def box12112_9_gram120_left : Option (Grid 12) := box12112_9_gram120_leftRows.map Grid.ofRows
private theorem box12112_9_gram120_left_eq : splitChild? row12112Orientation.signs box12112_9_gram120_run0 0 0 2 8 (-182236180419091) false = box12112_9_gram120_left := by decide +kernel

private def box12112_9_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram120_run0 0 0 2 8 (-182236180419091) true).map Grid.toRows)
private def box12112_9_gram120_right : Option (Grid 12) := box12112_9_gram120_rightRows.map Grid.ofRows
private theorem box12112_9_gram120_right_eq : splitChild? row12112Orientation.signs box12112_9_gram120_run0 0 0 2 8 (-182236180419091) true = box12112_9_gram120_right := by decide +kernel

private def box12112_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram120_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_9_gram121_run0 : Option (Grid 12) := box12112_9_gram121_run0Rows.map Grid.ofRows
private theorem box12112_9_gram121_run0_eq : (box12112_9_gram120_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_9_gram121_run0 := by decide +kernel

private theorem box12112_9_gram121_run : box12112_9_gram120_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_9_gram121_run0 :=
  box12112_9_gram121_run0_eq

def box12112_9_gram121 : Tree 12 := .close 1 0x8120
private theorem box12112_9_gram121_checked : box12112_9_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram121_run (by decide +kernel)

private def box12112_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram120_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_9_gram122_run0 : Option (Grid 12) := box12112_9_gram122_run0Rows.map Grid.ofRows
private theorem box12112_9_gram122_run0_eq : (box12112_9_gram120_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_9_gram122_run0 := by decide +kernel

private theorem box12112_9_gram122_run : box12112_9_gram120_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_9_gram122_run0 :=
  box12112_9_gram122_run0_eq

private def box12112_9_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram122_run0 0 0 2 3 (33141860044932) false).map Grid.toRows)
private def box12112_9_gram122_left : Option (Grid 12) := box12112_9_gram122_leftRows.map Grid.ofRows
private theorem box12112_9_gram122_left_eq : splitChild? row12112Orientation.signs box12112_9_gram122_run0 0 0 2 3 (33141860044932) false = box12112_9_gram122_left := by decide +kernel

private def box12112_9_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram122_run0 0 0 2 3 (33141860044932) true).map Grid.toRows)
private def box12112_9_gram122_right : Option (Grid 12) := box12112_9_gram122_rightRows.map Grid.ofRows
private theorem box12112_9_gram122_right_eq : splitChild? row12112Orientation.signs box12112_9_gram122_run0 0 0 2 3 (33141860044932) true = box12112_9_gram122_right := by decide +kernel

private def box12112_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram122_left.bind (run row12112Orientation.signs 12 0x927172857532713272857532728575327283516286322130))).map Grid.toRows)
private def box12112_9_gram123_run0 : Option (Grid 12) := box12112_9_gram123_run0Rows.map Grid.ofRows
private theorem box12112_9_gram123_run0_eq : (box12112_9_gram122_left.bind (run row12112Orientation.signs 12 0x927172857532713272857532728575327283516286322130)) = box12112_9_gram123_run0 := by decide +kernel

private theorem box12112_9_gram123_run : box12112_9_gram122_left.bind (run row12112Orientation.signs 12 0x927172857532713272857532728575327283516286322130) = box12112_9_gram123_run0 :=
  box12112_9_gram123_run0_eq

private def box12112_9_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram123_run0 0 0 3 6 (-23039055209433) false).map Grid.toRows)
private def box12112_9_gram123_left : Option (Grid 12) := box12112_9_gram123_leftRows.map Grid.ofRows
private theorem box12112_9_gram123_left_eq : splitChild? row12112Orientation.signs box12112_9_gram123_run0 0 0 3 6 (-23039055209433) false = box12112_9_gram123_left := by decide +kernel

private def box12112_9_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram123_run0 0 0 3 6 (-23039055209433) true).map Grid.toRows)
private def box12112_9_gram123_right : Option (Grid 12) := box12112_9_gram123_rightRows.map Grid.ofRows
private theorem box12112_9_gram123_right_eq : splitChild? row12112Orientation.signs box12112_9_gram123_run0 0 0 3 6 (-23039055209433) true = box12112_9_gram123_right := by decide +kernel

private def box12112_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram123_left.bind (run row12112Orientation.signs 5 0x93628632653261326032))).map Grid.toRows)
private def box12112_9_gram124_run0 : Option (Grid 12) := box12112_9_gram124_run0Rows.map Grid.ofRows
private theorem box12112_9_gram124_run0_eq : (box12112_9_gram123_left.bind (run row12112Orientation.signs 5 0x93628632653261326032)) = box12112_9_gram124_run0 := by decide +kernel

private theorem box12112_9_gram124_run : box12112_9_gram123_left.bind (run row12112Orientation.signs 5 0x93628632653261326032) = box12112_9_gram124_run0 :=
  box12112_9_gram124_run0_eq

private def box12112_9_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram124_run0 0 0 2 8 (-170536739292048) false).map Grid.toRows)
private def box12112_9_gram124_left : Option (Grid 12) := box12112_9_gram124_leftRows.map Grid.ofRows
private theorem box12112_9_gram124_left_eq : splitChild? row12112Orientation.signs box12112_9_gram124_run0 0 0 2 8 (-170536739292048) false = box12112_9_gram124_left := by decide +kernel

private def box12112_9_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram124_run0 0 0 2 8 (-170536739292048) true).map Grid.toRows)
private def box12112_9_gram124_right : Option (Grid 12) := box12112_9_gram124_rightRows.map Grid.ofRows
private theorem box12112_9_gram124_right_eq : splitChild? row12112Orientation.signs box12112_9_gram124_run0 0 0 2 8 (-170536739292048) true = box12112_9_gram124_right := by decide +kernel

private def box12112_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram124_left.bind (run row12112Orientation.signs 32 0xa372a742a34274324271432174ba4263a253b432a3416431423143214398a3b74263b372a17264814361a72184909062813284914391927190716031403143104210439861978196b37691769365819321639582906271329271403143986197b2769176a285728597839365a194958275326532713270329271928691767285768375837283918353828652863281328032))).map Grid.toRows)
private def box12112_9_gram125_run0 : Option (Grid 12) := box12112_9_gram125_run0Rows.map Grid.ofRows
private theorem box12112_9_gram125_run0_eq : (box12112_9_gram124_left.bind (run row12112Orientation.signs 32 0xa372a742a34274324271432174ba4263a253b432a3416431423143214398a3b74263b372a17264814361a72184909062813284914391927190716031403143104210439861978196b37691769365819321639582906271329271403143986197b2769176a285728597839365a194958275326532713270329271928691767285768375837283918353828652863281328032)) = box12112_9_gram125_run0 := by decide +kernel

private def box12112_9_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram125_run0.bind (run row12112Orientation.signs 32 0xa372a742a34274324271432174ba4263a253b432a3416431423143214398a3b74263b372a17264814361a72184909062813284914391927190716031403143104210439861978196b3769176936581932163))).map Grid.toRows)
private def box12112_9_gram125_run32 : Option (Grid 12) := box12112_9_gram125_run32Rows.map Grid.ofRows
private theorem box12112_9_gram125_run32_eq : (box12112_9_gram125_run0.bind (run row12112Orientation.signs 32 0xa372a742a34274324271432174ba4263a253b432a3416431423143214398a3b74263b372a17264814361a72184909062813284914391927190716031403143104210439861978196b3769176936581932163)) = box12112_9_gram125_run32 := by decide +kernel

private def box12112_9_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram125_run32.bind (run row12112Orientation.signs 9 0xa372a742a34274324271432174ba4263a253))).map Grid.toRows)
private def box12112_9_gram125_run64 : Option (Grid 12) := box12112_9_gram125_run64Rows.map Grid.ofRows
private theorem box12112_9_gram125_run64_eq : (box12112_9_gram125_run32.bind (run row12112Orientation.signs 9 0xa372a742a34274324271432174ba4263a253)) = box12112_9_gram125_run64 := by decide +kernel

private theorem box12112_9_gram125_run : box12112_9_gram124_left.bind (run row12112Orientation.signs 73 0xa372a742a34274324271432174ba4263a253b432a3416431423143214398a3b74263b372a17264814361a72184909062813284914391927190716031403143104210439861978196b37691769365819321639582906271329271403143986197b2769176a285728597839365a194958275326532713270329271928691767285768375837283918353828652863281328032) = box12112_9_gram125_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0xa372a742a34274324271432174ba4263a253b432a3416431423143214398a3b74263b372a17264814361a72184909062813284914391927190716031403143104210439861978196b37691769365819321639582906271329271403143986197b2769176a285728597839365a194958275326532713270329271928691767285768375837283918353828652863281328032 box12112_9_gram125_run0_eq (run_from_eq row12112Orientation.signs 32 9 0xa372a742a34274324271432174ba4263a253b432a3416431423143214398a3b74263b372a17264814361a72184909062813284914391927190716031403143104210439861978196b3769176936581932163 box12112_9_gram125_run32_eq (box12112_9_gram125_run64_eq))

def box12112_9_gram125 : Tree 12 := .close 73 0xa372a742a34274324271432174ba4263a253b432a3416431423143214398a3b74263b372a17264814361a72184909062813284914391927190716031403143104210439861978196b37691769365819321639582906271329271403143986197b2769176a285728597839365a194958275326532713270329271928691767285768375837283918353828652863281328032
private theorem box12112_9_gram125_checked : box12112_9_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram124_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram125_run (by decide +kernel)

private def box12112_9_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram124_right.bind (run row12112Orientation.signs 6 0x917271329286a28572858652))).map Grid.toRows)
private def box12112_9_gram126_run0 : Option (Grid 12) := box12112_9_gram126_run0Rows.map Grid.ofRows
private theorem box12112_9_gram126_run0_eq : (box12112_9_gram124_right.bind (run row12112Orientation.signs 6 0x917271329286a28572858652)) = box12112_9_gram126_run0 := by decide +kernel

private theorem box12112_9_gram126_run : box12112_9_gram124_right.bind (run row12112Orientation.signs 6 0x917271329286a28572858652) = box12112_9_gram126_run0 :=
  box12112_9_gram126_run0_eq

private def box12112_9_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram126_run0 0 0 2 3 (25792932342708) false).map Grid.toRows)
private def box12112_9_gram126_left : Option (Grid 12) := box12112_9_gram126_leftRows.map Grid.ofRows
private theorem box12112_9_gram126_left_eq : splitChild? row12112Orientation.signs box12112_9_gram126_run0 0 0 2 3 (25792932342708) false = box12112_9_gram126_left := by decide +kernel

private def box12112_9_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram126_run0 0 0 2 3 (25792932342708) true).map Grid.toRows)
private def box12112_9_gram126_right : Option (Grid 12) := box12112_9_gram126_rightRows.map Grid.ofRows
private theorem box12112_9_gram126_right_eq : splitChild? row12112Orientation.signs box12112_9_gram126_run0 0 0 2 3 (25792932342708) true = box12112_9_gram126_right := by decide +kernel

private def box12112_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram126_left.bind (run row12112Orientation.signs 32 0xb1a4a152b432b1324251431054ba51baa2b7b1a5a194b563b263b3729172b432b13242514031a72154ba4398a1949783b563b263b163b37291729362b263b37292719286b263b372863271324210b2767283516386527632653261322130))).map Grid.toRows)
private def box12112_9_gram127_run0 : Option (Grid 12) := box12112_9_gram127_run0Rows.map Grid.ofRows
private theorem box12112_9_gram127_run0_eq : (box12112_9_gram126_left.bind (run row12112Orientation.signs 32 0xb1a4a152b432b1324251431054ba51baa2b7b1a5a194b563b263b3729172b432b13242514031a72154ba4398a1949783b563b263b163b37291729362b263b37292719286b263b372863271324210b2767283516386527632653261322130)) = box12112_9_gram127_run0 := by decide +kernel

private def box12112_9_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram127_run0.bind (run row12112Orientation.signs 15 0xb1a4a152b432b1324251431054ba51baa2b7b1a5a194b563b263b3729172))).map Grid.toRows)
private def box12112_9_gram127_run32 : Option (Grid 12) := box12112_9_gram127_run32Rows.map Grid.ofRows
private theorem box12112_9_gram127_run32_eq : (box12112_9_gram127_run0.bind (run row12112Orientation.signs 15 0xb1a4a152b432b1324251431054ba51baa2b7b1a5a194b563b263b3729172)) = box12112_9_gram127_run32 := by decide +kernel

private theorem box12112_9_gram127_run : box12112_9_gram126_left.bind (run row12112Orientation.signs 47 0xb1a4a152b432b1324251431054ba51baa2b7b1a5a194b563b263b3729172b432b13242514031a72154ba4398a1949783b563b263b163b37291729362b263b37292719286b263b372863271324210b2767283516386527632653261322130) = box12112_9_gram127_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a4a152b432b1324251431054ba51baa2b7b1a5a194b563b263b3729172b432b13242514031a72154ba4398a1949783b563b263b163b37291729362b263b37292719286b263b372863271324210b2767283516386527632653261322130 box12112_9_gram127_run0_eq (box12112_9_gram127_run32_eq)

def box12112_9_gram127 : Tree 12 := .close 47 0xb1a4a152b432b1324251431054ba51baa2b7b1a5a194b563b263b3729172b432b13242514031a72154ba4398a1949783b563b263b163b37291729362b263b37292719286b263b372863271324210b2767283516386527632653261322130
private theorem box12112_9_gram127_checked : box12112_9_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram126_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram127_run (by decide +kernel)

private def box12112_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram126_right.bind (run row12112Orientation.signs 15 0x632121303298619782969286978376839183926393628632813292712130))).map Grid.toRows)
private def box12112_9_gram128_run0 : Option (Grid 12) := box12112_9_gram128_run0Rows.map Grid.ofRows
private theorem box12112_9_gram128_run0_eq : (box12112_9_gram126_right.bind (run row12112Orientation.signs 15 0x632121303298619782969286978376839183926393628632813292712130)) = box12112_9_gram128_run0 := by decide +kernel

private theorem box12112_9_gram128_run : box12112_9_gram126_right.bind (run row12112Orientation.signs 15 0x632121303298619782969286978376839183926393628632813292712130) = box12112_9_gram128_run0 :=
  box12112_9_gram128_run0_eq

def box12112_9_gram128 : Tree 12 := .close 15 0x632121303298619782969286978376839183926393628632813292712130
private theorem box12112_9_gram128_checked : box12112_9_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram126_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram128_run (by decide +kernel)

def box12112_9_gram126 : Tree 12 := .split 6 0x917271329286a28572858652 2 3 (25792932342708) box12112_9_gram127 box12112_9_gram128
private theorem box12112_9_gram126_checked : box12112_9_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram124_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram126_run box12112_9_gram126_left_eq box12112_9_gram126_right_eq box12112_9_gram127_checked box12112_9_gram128_checked

def box12112_9_gram124 : Tree 12 := .split 5 0x93628632653261326032 2 8 (-170536739292048) box12112_9_gram125 box12112_9_gram126
private theorem box12112_9_gram124_checked : box12112_9_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram124_run box12112_9_gram124_left_eq box12112_9_gram124_right_eq box12112_9_gram125_checked box12112_9_gram126_checked

private def box12112_9_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram123_right.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_9_gram129_run0 : Option (Grid 12) := box12112_9_gram129_run0Rows.map Grid.ofRows
private theorem box12112_9_gram129_run0_eq : (box12112_9_gram123_right.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_9_gram129_run0 := by decide +kernel

private theorem box12112_9_gram129_run : box12112_9_gram123_right.bind (run row12112Orientation.signs 2 0x65326132) = box12112_9_gram129_run0 :=
  box12112_9_gram129_run0_eq

private def box12112_9_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram129_run0 0 0 2 8 (-170536739292048) false).map Grid.toRows)
private def box12112_9_gram129_left : Option (Grid 12) := box12112_9_gram129_leftRows.map Grid.ofRows
private theorem box12112_9_gram129_left_eq : splitChild? row12112Orientation.signs box12112_9_gram129_run0 0 0 2 8 (-170536739292048) false = box12112_9_gram129_left := by decide +kernel

private def box12112_9_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram129_run0 0 0 2 8 (-170536739292048) true).map Grid.toRows)
private def box12112_9_gram129_right : Option (Grid 12) := box12112_9_gram129_rightRows.map Grid.ofRows
private theorem box12112_9_gram129_right_eq : splitChild? row12112Orientation.signs box12112_9_gram129_run0 0 0 2 8 (-170536739292048) true = box12112_9_gram129_right := by decide +kernel

private def box12112_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram129_left.bind (run row12112Orientation.signs 32 0xa285a1949183b263b372a172a721a8b5a2859365a194b863b563b2639582b3729271a8b597839183b863b563b263b372b263b372b263b372b263b372713272859365b2639582b372b2639271b376763275327285b1657532653271329286728576837583728381635163538286528632))).map Grid.toRows)
private def box12112_9_gram130_run0 : Option (Grid 12) := box12112_9_gram130_run0Rows.map Grid.ofRows
private theorem box12112_9_gram130_run0_eq : (box12112_9_gram129_left.bind (run row12112Orientation.signs 32 0xa285a1949183b263b372a172a721a8b5a2859365a194b863b563b2639582b3729271a8b597839183b863b563b263b372b263b372b263b372b263b372713272859365b2639582b372b2639271b376763275327285b1657532653271329286728576837583728381635163538286528632)) = box12112_9_gram130_run0 := by decide +kernel

private def box12112_9_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram130_run0.bind (run row12112Orientation.signs 24 0xa285a1949183b263b372a172a721a8b5a2859365a194b863b563b2639582b3729271a8b597839183b863b563b263b372))).map Grid.toRows)
private def box12112_9_gram130_run32 : Option (Grid 12) := box12112_9_gram130_run32Rows.map Grid.ofRows
private theorem box12112_9_gram130_run32_eq : (box12112_9_gram130_run0.bind (run row12112Orientation.signs 24 0xa285a1949183b263b372a172a721a8b5a2859365a194b863b563b2639582b3729271a8b597839183b863b563b263b372)) = box12112_9_gram130_run32 := by decide +kernel

private theorem box12112_9_gram130_run : box12112_9_gram129_left.bind (run row12112Orientation.signs 56 0xa285a1949183b263b372a172a721a8b5a2859365a194b863b563b2639582b3729271a8b597839183b863b563b263b372b263b372b263b372b263b372713272859365b2639582b372b2639271b376763275327285b1657532653271329286728576837583728381635163538286528632) = box12112_9_gram130_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xa285a1949183b263b372a172a721a8b5a2859365a194b863b563b2639582b3729271a8b597839183b863b563b263b372b263b372b263b372b263b372713272859365b2639582b372b2639271b376763275327285b1657532653271329286728576837583728381635163538286528632 box12112_9_gram130_run0_eq (box12112_9_gram130_run32_eq)

private def box12112_9_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram130_run32 0 0 2 3 (25792932342708) false).map Grid.toRows)
private def box12112_9_gram130_left : Option (Grid 12) := box12112_9_gram130_leftRows.map Grid.ofRows
private theorem box12112_9_gram130_left_eq : splitChild? row12112Orientation.signs box12112_9_gram130_run32 0 0 2 3 (25792932342708) false = box12112_9_gram130_left := by decide +kernel

private def box12112_9_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram130_run32 0 0 2 3 (25792932342708) true).map Grid.toRows)
private def box12112_9_gram130_right : Option (Grid 12) := box12112_9_gram130_rightRows.map Grid.ofRows
private theorem box12112_9_gram130_right_eq : splitChild? row12112Orientation.signs box12112_9_gram130_run32 0 0 2 3 (25792932342708) true = box12112_9_gram130_right := by decide +kernel

private def box12112_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram130_left.bind (run row12112Orientation.signs 18 0x51baa1b7b1a5a1949183b56351635382b372a1726532b1328132713261325132a7212130))).map Grid.toRows)
private def box12112_9_gram131_run0 : Option (Grid 12) := box12112_9_gram131_run0Rows.map Grid.ofRows
private theorem box12112_9_gram131_run0_eq : (box12112_9_gram130_left.bind (run row12112Orientation.signs 18 0x51baa1b7b1a5a1949183b56351635382b372a1726532b1328132713261325132a7212130)) = box12112_9_gram131_run0 := by decide +kernel

private theorem box12112_9_gram131_run : box12112_9_gram130_left.bind (run row12112Orientation.signs 18 0x51baa1b7b1a5a1949183b56351635382b372a1726532b1328132713261325132a7212130) = box12112_9_gram131_run0 :=
  box12112_9_gram131_run0_eq

def box12112_9_gram131 : Tree 12 := .close 18 0x51baa1b7b1a5a1949183b56351635382b372a1726532b1328132713261325132a7212130
private theorem box12112_9_gram131_checked : box12112_9_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram130_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram131_run (by decide +kernel)

private def box12112_9_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram130_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56351635382b372a1726532b132813261322130))).map Grid.toRows)
private def box12112_9_gram132_run0 : Option (Grid 12) := box12112_9_gram132_run0Rows.map Grid.ofRows
private theorem box12112_9_gram132_run0_eq : (box12112_9_gram130_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56351635382b372a1726532b132813261322130)) = box12112_9_gram132_run0 := by decide +kernel

private theorem box12112_9_gram132_run : box12112_9_gram130_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56351635382b372a1726532b132813261322130) = box12112_9_gram132_run0 :=
  box12112_9_gram132_run0_eq

def box12112_9_gram132 : Tree 12 := .close 13 0xb1a5a1949183b56351635382b372a1726532b132813261322130
private theorem box12112_9_gram132_checked : box12112_9_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram130_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram132_run (by decide +kernel)

def box12112_9_gram130 : Tree 12 := .split 56 0xa285a1949183b263b372a172a721a8b5a2859365a194b863b563b2639582b3729271a8b597839183b863b563b263b372b263b372b263b372b263b372713272859365b2639582b372b2639271b376763275327285b1657532653271329286728576837583728381635163538286528632 2 3 (25792932342708) box12112_9_gram131 box12112_9_gram132
private theorem box12112_9_gram130_checked : box12112_9_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram129_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram130_run box12112_9_gram130_left_eq box12112_9_gram130_right_eq box12112_9_gram131_checked box12112_9_gram132_checked

private def box12112_9_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram129_right.bind (run row12112Orientation.signs 10 0xb263b37676327285753272857683816350828652))).map Grid.toRows)
private def box12112_9_gram133_run0 : Option (Grid 12) := box12112_9_gram133_run0Rows.map Grid.ofRows
private theorem box12112_9_gram133_run0_eq : (box12112_9_gram129_right.bind (run row12112Orientation.signs 10 0xb263b37676327285753272857683816350828652)) = box12112_9_gram133_run0 := by decide +kernel

private theorem box12112_9_gram133_run : box12112_9_gram129_right.bind (run row12112Orientation.signs 10 0xb263b37676327285753272857683816350828652) = box12112_9_gram133_run0 :=
  box12112_9_gram133_run0_eq

private def box12112_9_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram133_run0 0 0 2 3 (25792932342708) false).map Grid.toRows)
private def box12112_9_gram133_left : Option (Grid 12) := box12112_9_gram133_leftRows.map Grid.ofRows
private theorem box12112_9_gram133_left_eq : splitChild? row12112Orientation.signs box12112_9_gram133_run0 0 0 2 3 (25792932342708) false = box12112_9_gram133_left := by decide +kernel

private def box12112_9_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram133_run0 0 0 2 3 (25792932342708) true).map Grid.toRows)
private def box12112_9_gram133_right : Option (Grid 12) := box12112_9_gram133_rightRows.map Grid.ofRows
private theorem box12112_9_gram133_right_eq : splitChild? row12112Orientation.signs box12112_9_gram133_run0 0 0 2 3 (25792932342708) true = box12112_9_gram133_right := by decide +kernel

private def box12112_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram133_left.bind (run row12112Orientation.signs 32 0xb1a4a172b432b13242314310a7b5a285a194b563b26343b2b37291724251405154baa8b5b863b563b263b163b3729286b263b37286327532713242107283b2635163b3728652653261322130))).map Grid.toRows)
private def box12112_9_gram134_run0 : Option (Grid 12) := box12112_9_gram134_run0Rows.map Grid.ofRows
private theorem box12112_9_gram134_run0_eq : (box12112_9_gram133_left.bind (run row12112Orientation.signs 32 0xb1a4a172b432b13242314310a7b5a285a194b563b26343b2b37291724251405154baa8b5b863b563b263b163b3729286b263b37286327532713242107283b2635163b3728652653261322130)) = box12112_9_gram134_run0 := by decide +kernel

private def box12112_9_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram134_run0.bind (run row12112Orientation.signs 6 0xb1a4a172b432b13242314310))).map Grid.toRows)
private def box12112_9_gram134_run32 : Option (Grid 12) := box12112_9_gram134_run32Rows.map Grid.ofRows
private theorem box12112_9_gram134_run32_eq : (box12112_9_gram134_run0.bind (run row12112Orientation.signs 6 0xb1a4a172b432b13242314310)) = box12112_9_gram134_run32 := by decide +kernel

private theorem box12112_9_gram134_run : box12112_9_gram133_left.bind (run row12112Orientation.signs 38 0xb1a4a172b432b13242314310a7b5a285a194b563b26343b2b37291724251405154baa8b5b863b563b263b163b3729286b263b37286327532713242107283b2635163b3728652653261322130) = box12112_9_gram134_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a4a172b432b13242314310a7b5a285a194b563b26343b2b37291724251405154baa8b5b863b563b263b163b3729286b263b37286327532713242107283b2635163b3728652653261322130 box12112_9_gram134_run0_eq (box12112_9_gram134_run32_eq)

def box12112_9_gram134 : Tree 12 := .close 38 0xb1a4a172b432b13242314310a7b5a285a194b563b26343b2b37291724251405154baa8b5b863b563b263b163b3729286b263b37286327532713242107283b2635163b3728652653261322130
private theorem box12112_9_gram134_checked : box12112_9_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram133_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram134_run (by decide +kernel)

private def box12112_9_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram133_right.bind (run row12112Orientation.signs 20 0x91646491648161979183936276328491927181969286728391839362863281327132613292712130))).map Grid.toRows)
private def box12112_9_gram135_run0 : Option (Grid 12) := box12112_9_gram135_run0Rows.map Grid.ofRows
private theorem box12112_9_gram135_run0_eq : (box12112_9_gram133_right.bind (run row12112Orientation.signs 20 0x91646491648161979183936276328491927181969286728391839362863281327132613292712130)) = box12112_9_gram135_run0 := by decide +kernel

private theorem box12112_9_gram135_run : box12112_9_gram133_right.bind (run row12112Orientation.signs 20 0x91646491648161979183936276328491927181969286728391839362863281327132613292712130) = box12112_9_gram135_run0 :=
  box12112_9_gram135_run0_eq

def box12112_9_gram135 : Tree 12 := .close 20 0x91646491648161979183936276328491927181969286728391839362863281327132613292712130
private theorem box12112_9_gram135_checked : box12112_9_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram133_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram135_run (by decide +kernel)

def box12112_9_gram133 : Tree 12 := .split 10 0xb263b37676327285753272857683816350828652 2 3 (25792932342708) box12112_9_gram134 box12112_9_gram135
private theorem box12112_9_gram133_checked : box12112_9_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram129_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram133_run box12112_9_gram133_left_eq box12112_9_gram133_right_eq box12112_9_gram134_checked box12112_9_gram135_checked

def box12112_9_gram129 : Tree 12 := .split 2 0x65326132 2 8 (-170536739292048) box12112_9_gram130 box12112_9_gram133
private theorem box12112_9_gram129_checked : box12112_9_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram129_run box12112_9_gram129_left_eq box12112_9_gram129_right_eq box12112_9_gram130_checked box12112_9_gram133_checked

def box12112_9_gram123 : Tree 12 := .split 12 0x927172857532713272857532728575327283516286322130 3 6 (-23039055209433) box12112_9_gram124 box12112_9_gram129
private theorem box12112_9_gram123_checked : box12112_9_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram122_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram123_run box12112_9_gram123_left_eq box12112_9_gram123_right_eq box12112_9_gram124_checked box12112_9_gram129_checked

private def box12112_9_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram122_right.bind (run row12112Orientation.signs 16 0x6198819681938673936276916198928681939183936286328132613292712130))).map Grid.toRows)
private def box12112_9_gram136_run0 : Option (Grid 12) := box12112_9_gram136_run0Rows.map Grid.ofRows
private theorem box12112_9_gram136_run0_eq : (box12112_9_gram122_right.bind (run row12112Orientation.signs 16 0x6198819681938673936276916198928681939183936286328132613292712130)) = box12112_9_gram136_run0 := by decide +kernel

private theorem box12112_9_gram136_run : box12112_9_gram122_right.bind (run row12112Orientation.signs 16 0x6198819681938673936276916198928681939183936286328132613292712130) = box12112_9_gram136_run0 :=
  box12112_9_gram136_run0_eq

def box12112_9_gram136 : Tree 12 := .close 16 0x6198819681938673936276916198928681939183936286328132613292712130
private theorem box12112_9_gram136_checked : box12112_9_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram122_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram136_run (by decide +kernel)

def box12112_9_gram122 : Tree 12 := .split 1 0x7285 2 3 (33141860044932) box12112_9_gram123 box12112_9_gram136
private theorem box12112_9_gram122_checked : box12112_9_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram120_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram122_run box12112_9_gram122_left_eq box12112_9_gram122_right_eq box12112_9_gram123_checked box12112_9_gram136_checked

def box12112_9_gram120 : Tree 12 := .split 5 0x75637683867386326532 2 8 (-182236180419091) box12112_9_gram121 box12112_9_gram122
private theorem box12112_9_gram120_checked : box12112_9_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram119_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram120_run box12112_9_gram120_left_eq box12112_9_gram120_right_eq box12112_9_gram121_checked box12112_9_gram122_checked

private def box12112_9_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram119_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_9_gram137_run0 : Option (Grid 12) := box12112_9_gram137_run0Rows.map Grid.ofRows
private theorem box12112_9_gram137_run0_eq : (box12112_9_gram119_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_9_gram137_run0 := by decide +kernel

private theorem box12112_9_gram137_run : box12112_9_gram119_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_9_gram137_run0 :=
  box12112_9_gram137_run0_eq

private def box12112_9_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram137_run0 0 0 2 8 (-182236180419091) false).map Grid.toRows)
private def box12112_9_gram137_left : Option (Grid 12) := box12112_9_gram137_leftRows.map Grid.ofRows
private theorem box12112_9_gram137_left_eq : splitChild? row12112Orientation.signs box12112_9_gram137_run0 0 0 2 8 (-182236180419091) false = box12112_9_gram137_left := by decide +kernel

private def box12112_9_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram137_run0 0 0 2 8 (-182236180419091) true).map Grid.toRows)
private def box12112_9_gram137_right : Option (Grid 12) := box12112_9_gram137_rightRows.map Grid.ofRows
private theorem box12112_9_gram137_right_eq : splitChild? row12112Orientation.signs box12112_9_gram137_run0 0 0 2 8 (-182236180419091) true = box12112_9_gram137_right := by decide +kernel

private def box12112_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram137_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_9_gram138_run0 : Option (Grid 12) := box12112_9_gram138_run0Rows.map Grid.ofRows
private theorem box12112_9_gram138_run0_eq : (box12112_9_gram137_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_9_gram138_run0 := by decide +kernel

private theorem box12112_9_gram138_run : box12112_9_gram137_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_9_gram138_run0 :=
  box12112_9_gram138_run0_eq

def box12112_9_gram138 : Tree 12 := .close 1 0x8120
private theorem box12112_9_gram138_checked : box12112_9_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram137_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram138_run (by decide +kernel)

private def box12112_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram137_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_9_gram139_run0 : Option (Grid 12) := box12112_9_gram139_run0Rows.map Grid.ofRows
private theorem box12112_9_gram139_run0_eq : (box12112_9_gram137_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_9_gram139_run0 := by decide +kernel

private theorem box12112_9_gram139_run : box12112_9_gram137_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_9_gram139_run0 :=
  box12112_9_gram139_run0_eq

private def box12112_9_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram139_run0 0 0 2 3 (33141860044932) false).map Grid.toRows)
private def box12112_9_gram139_left : Option (Grid 12) := box12112_9_gram139_leftRows.map Grid.ofRows
private theorem box12112_9_gram139_left_eq : splitChild? row12112Orientation.signs box12112_9_gram139_run0 0 0 2 3 (33141860044932) false = box12112_9_gram139_left := by decide +kernel

private def box12112_9_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram139_run0 0 0 2 3 (33141860044932) true).map Grid.toRows)
private def box12112_9_gram139_right : Option (Grid 12) := box12112_9_gram139_rightRows.map Grid.ofRows
private theorem box12112_9_gram139_right_eq : splitChild? row12112Orientation.signs box12112_9_gram139_run0 0 0 2 3 (33141860044932) true = box12112_9_gram139_right := by decide +kernel

private def box12112_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram139_left.bind (run row12112Orientation.signs 8 0x72857532728575324210728351322130))).map Grid.toRows)
private def box12112_9_gram140_run0 : Option (Grid 12) := box12112_9_gram140_run0Rows.map Grid.ofRows
private theorem box12112_9_gram140_run0_eq : (box12112_9_gram139_left.bind (run row12112Orientation.signs 8 0x72857532728575324210728351322130)) = box12112_9_gram140_run0 := by decide +kernel

private theorem box12112_9_gram140_run : box12112_9_gram139_left.bind (run row12112Orientation.signs 8 0x72857532728575324210728351322130) = box12112_9_gram140_run0 :=
  box12112_9_gram140_run0_eq

private def box12112_9_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram140_run0 0 0 3 6 (1031904567684) false).map Grid.toRows)
private def box12112_9_gram140_left : Option (Grid 12) := box12112_9_gram140_leftRows.map Grid.ofRows
private theorem box12112_9_gram140_left_eq : splitChild? row12112Orientation.signs box12112_9_gram140_run0 0 0 3 6 (1031904567684) false = box12112_9_gram140_left := by decide +kernel

private def box12112_9_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram140_run0 0 0 3 6 (1031904567684) true).map Grid.toRows)
private def box12112_9_gram140_right : Option (Grid 12) := box12112_9_gram140_rightRows.map Grid.ofRows
private theorem box12112_9_gram140_right_eq : splitChild? row12112Orientation.signs box12112_9_gram140_run0 0 0 3 6 (1031904567684) true = box12112_9_gram140_right := by decide +kernel

private def box12112_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram140_left.bind (run row12112Orientation.signs 4 0x5163506265326132))).map Grid.toRows)
private def box12112_9_gram141_run0 : Option (Grid 12) := box12112_9_gram141_run0Rows.map Grid.ofRows
private theorem box12112_9_gram141_run0_eq : (box12112_9_gram140_left.bind (run row12112Orientation.signs 4 0x5163506265326132)) = box12112_9_gram141_run0 := by decide +kernel

private theorem box12112_9_gram141_run : box12112_9_gram140_left.bind (run row12112Orientation.signs 4 0x5163506265326132) = box12112_9_gram141_run0 :=
  box12112_9_gram141_run0_eq

private def box12112_9_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram141_run0 0 0 2 8 (-170536739292048) false).map Grid.toRows)
private def box12112_9_gram141_left : Option (Grid 12) := box12112_9_gram141_leftRows.map Grid.ofRows
private theorem box12112_9_gram141_left_eq : splitChild? row12112Orientation.signs box12112_9_gram141_run0 0 0 2 8 (-170536739292048) false = box12112_9_gram141_left := by decide +kernel

private def box12112_9_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram141_run0 0 0 2 8 (-170536739292048) true).map Grid.toRows)
private def box12112_9_gram141_right : Option (Grid 12) := box12112_9_gram141_rightRows.map Grid.ofRows
private theorem box12112_9_gram141_right_eq : splitChild? row12112Orientation.signs box12112_9_gram141_run0 0 0 2 8 (-170536739292048) true = box12112_9_gram141_right := by decide +kernel

private def box12112_9_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram141_left.bind (run row12112Orientation.signs 32 0x9174918374b2b432743274314231432143104296936543656453958242514051431054bab432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b3729172713272857563b263b387928676837283b863816351638653538250828632))).map Grid.toRows)
private def box12112_9_gram142_run0 : Option (Grid 12) := box12112_9_gram142_run0Rows.map Grid.ofRows
private theorem box12112_9_gram142_run0_eq : (box12112_9_gram141_left.bind (run row12112Orientation.signs 32 0x9174918374b2b432743274314231432143104296936543656453958242514051431054bab432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b3729172713272857563b263b387928676837283b863816351638653538250828632)) = box12112_9_gram142_run0 := by decide +kernel

private def box12112_9_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram142_run0.bind (run row12112Orientation.signs 20 0x9174918374b2b432743274314231432143104296936543656453958242514051431054bab4329271))).map Grid.toRows)
private def box12112_9_gram142_run32 : Option (Grid 12) := box12112_9_gram142_run32Rows.map Grid.ofRows
private theorem box12112_9_gram142_run32_eq : (box12112_9_gram142_run0.bind (run row12112Orientation.signs 20 0x9174918374b2b432743274314231432143104296936543656453958242514051431054bab4329271)) = box12112_9_gram142_run32 := by decide +kernel

private theorem box12112_9_gram142_run : box12112_9_gram141_left.bind (run row12112Orientation.signs 52 0x9174918374b2b432743274314231432143104296936543656453958242514051431054bab432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b3729172713272857563b263b387928676837283b863816351638653538250828632) = box12112_9_gram142_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x9174918374b2b432743274314231432143104296936543656453958242514051431054bab432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b3729172713272857563b263b387928676837283b863816351638653538250828632 box12112_9_gram142_run0_eq (box12112_9_gram142_run32_eq)

def box12112_9_gram142 : Tree 12 := .close 52 0x9174918374b2b432743274314231432143104296936543656453958242514051431054bab432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b3729172713272857563b263b387928676837283b863816351638653538250828632
private theorem box12112_9_gram142_checked : box12112_9_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram142_run (by decide +kernel)

private def box12112_9_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram141_right.bind (run row12112Orientation.signs 25 0xa8b5b263b372b832405154bab563b263b372b263b372b263b372b263b372b263b372b263b3727285b165b263753272855082))).map Grid.toRows)
private def box12112_9_gram143_run0 : Option (Grid 12) := box12112_9_gram143_run0Rows.map Grid.ofRows
private theorem box12112_9_gram143_run0_eq : (box12112_9_gram141_right.bind (run row12112Orientation.signs 25 0xa8b5b263b372b832405154bab563b263b372b263b372b263b372b263b372b263b372b263b3727285b165b263753272855082)) = box12112_9_gram143_run0 := by decide +kernel

private theorem box12112_9_gram143_run : box12112_9_gram141_right.bind (run row12112Orientation.signs 25 0xa8b5b263b372b832405154bab563b263b372b263b372b263b372b263b372b263b372b263b3727285b165b263753272855082) = box12112_9_gram143_run0 :=
  box12112_9_gram143_run0_eq

private def box12112_9_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram143_run0 0 0 2 3 (25792932342708) false).map Grid.toRows)
private def box12112_9_gram143_left : Option (Grid 12) := box12112_9_gram143_leftRows.map Grid.ofRows
private theorem box12112_9_gram143_left_eq : splitChild? row12112Orientation.signs box12112_9_gram143_run0 0 0 2 3 (25792932342708) false = box12112_9_gram143_left := by decide +kernel

private def box12112_9_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram143_run0 0 0 2 3 (25792932342708) true).map Grid.toRows)
private def box12112_9_gram143_right : Option (Grid 12) := box12112_9_gram143_rightRows.map Grid.ofRows
private theorem box12112_9_gram143_right_eq : splitChild? row12112Orientation.signs box12112_9_gram143_run0 0 0 2 3 (25792932342708) true = box12112_9_gram143_right := by decide +kernel

private def box12112_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram143_left.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b1a4b863b5638163b372a1728632b432b13271324251421054baa7b5a2857283b563b2635163b372865275326532b4326132425121304310))).map Grid.toRows)
private def box12112_9_gram144_run0 : Option (Grid 12) := box12112_9_gram144_run0Rows.map Grid.ofRows
private theorem box12112_9_gram144_run0_eq : (box12112_9_gram143_left.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b1a4b863b5638163b372a1728632b432b13271324251421054baa7b5a2857283b563b2635163b372865275326532b4326132425121304310)) = box12112_9_gram144_run0 := by decide +kernel

private theorem box12112_9_gram144_run : box12112_9_gram143_left.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b1a4b863b5638163b372a1728632b432b13271324251421054baa7b5a2857283b563b2635163b372865275326532b4326132425121304310) = box12112_9_gram144_run0 :=
  box12112_9_gram144_run0_eq

def box12112_9_gram144 : Tree 12 := .close 31 0x51baa1b8a8b5b1a4b863b5638163b372a1728632b432b13271324251421054baa7b5a2857283b563b2635163b372865275326532b4326132425121304310
private theorem box12112_9_gram144_checked : box12112_9_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram143_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram144_run (by decide +kernel)

private def box12112_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram143_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_9_gram145_run0 : Option (Grid 12) := box12112_9_gram145_run0Rows.map Grid.ofRows
private theorem box12112_9_gram145_run0_eq : (box12112_9_gram143_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_9_gram145_run0 := by decide +kernel

private theorem box12112_9_gram145_run : box12112_9_gram143_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_9_gram145_run0 :=
  box12112_9_gram145_run0_eq

def box12112_9_gram145 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_9_gram145_checked : box12112_9_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram143_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram145_run (by decide +kernel)

def box12112_9_gram143 : Tree 12 := .split 25 0xa8b5b263b372b832405154bab563b263b372b263b372b263b372b263b372b263b372b263b3727285b165b263753272855082 2 3 (25792932342708) box12112_9_gram144 box12112_9_gram145
private theorem box12112_9_gram143_checked : box12112_9_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram141_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram143_run box12112_9_gram143_left_eq box12112_9_gram143_right_eq box12112_9_gram144_checked box12112_9_gram145_checked

def box12112_9_gram141 : Tree 12 := .split 4 0x5163506265326132 2 8 (-170536739292048) box12112_9_gram142 box12112_9_gram143
private theorem box12112_9_gram141_checked : box12112_9_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram140_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram141_run box12112_9_gram141_left_eq box12112_9_gram141_right_eq box12112_9_gram142_checked box12112_9_gram143_checked

private def box12112_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram140_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b1657683b263516365326132))).map Grid.toRows)
private def box12112_9_gram146_run0 : Option (Grid 12) := box12112_9_gram146_run0Rows.map Grid.ofRows
private theorem box12112_9_gram146_run0_eq : (box12112_9_gram140_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b1657683b263516365326132)) = box12112_9_gram146_run0 := by decide +kernel

private theorem box12112_9_gram146_run : box12112_9_gram140_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b1657683b263516365326132) = box12112_9_gram146_run0 :=
  box12112_9_gram146_run0_eq

private def box12112_9_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram146_run0 0 0 2 8 (-170536739292048) false).map Grid.toRows)
private def box12112_9_gram146_left : Option (Grid 12) := box12112_9_gram146_leftRows.map Grid.ofRows
private theorem box12112_9_gram146_left_eq : splitChild? row12112Orientation.signs box12112_9_gram146_run0 0 0 2 8 (-170536739292048) false = box12112_9_gram146_left := by decide +kernel

private def box12112_9_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram146_run0 0 0 2 8 (-170536739292048) true).map Grid.toRows)
private def box12112_9_gram146_right : Option (Grid 12) := box12112_9_gram146_rightRows.map Grid.ofRows
private theorem box12112_9_gram146_right_eq : splitChild? row12112Orientation.signs box12112_9_gram146_run0 0 0 2 8 (-170536739292048) true = box12112_9_gram146_right := by decide +kernel

private def box12112_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram146_left.bind (run row12112Orientation.signs 32 0x51bab1a45163b453b372a17254baa7b2b432b13271324310a7b5a2857285b5637563b263b3724251405154ba5386a8b57285768375837283b5637563b2635063865353825082b372b8328632))).map Grid.toRows)
private def box12112_9_gram147_run0 : Option (Grid 12) := box12112_9_gram147_run0Rows.map Grid.ofRows
private theorem box12112_9_gram147_run0_eq : (box12112_9_gram146_left.bind (run row12112Orientation.signs 32 0x51bab1a45163b453b372a17254baa7b2b432b13271324310a7b5a2857285b5637563b263b3724251405154ba5386a8b57285768375837283b5637563b2635063865353825082b372b8328632)) = box12112_9_gram147_run0 := by decide +kernel

private def box12112_9_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram147_run0.bind (run row12112Orientation.signs 6 0x51bab1a45163b453b372a172))).map Grid.toRows)
private def box12112_9_gram147_run32 : Option (Grid 12) := box12112_9_gram147_run32Rows.map Grid.ofRows
private theorem box12112_9_gram147_run32_eq : (box12112_9_gram147_run0.bind (run row12112Orientation.signs 6 0x51bab1a45163b453b372a172)) = box12112_9_gram147_run32 := by decide +kernel

private theorem box12112_9_gram147_run : box12112_9_gram146_left.bind (run row12112Orientation.signs 38 0x51bab1a45163b453b372a17254baa7b2b432b13271324310a7b5a2857285b5637563b263b3724251405154ba5386a8b57285768375837283b5637563b2635063865353825082b372b8328632) = box12112_9_gram147_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x51bab1a45163b453b372a17254baa7b2b432b13271324310a7b5a2857285b5637563b263b3724251405154ba5386a8b57285768375837283b5637563b2635063865353825082b372b8328632 box12112_9_gram147_run0_eq (box12112_9_gram147_run32_eq)

def box12112_9_gram147 : Tree 12 := .close 38 0x51bab1a45163b453b372a17254baa7b2b432b13271324310a7b5a2857285b5637563b263b3724251405154ba5386a8b57285768375837283b5637563b2635063865353825082b372b8328632
private theorem box12112_9_gram147_checked : box12112_9_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram146_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram147_run (by decide +kernel)

private def box12112_9_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram146_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310a3b5a17240314310a3b7a7b5a285b56343b2b3724251403154baa8b57285b563b26343b2b372b863b263b37275327132425154ba7285b563))).map Grid.toRows)
private def box12112_9_gram148_run0 : Option (Grid 12) := box12112_9_gram148_run0Rows.map Grid.ofRows
private theorem box12112_9_gram148_run0_eq : (box12112_9_gram146_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310a3b5a17240314310a3b7a7b5a285b56343b2b3724251403154baa8b57285b563b26343b2b372b863b263b37275327132425154ba7285b563)) = box12112_9_gram148_run0 := by decide +kernel

private def box12112_9_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram148_run0.bind (run row12112Orientation.signs 2 0xb1a4b432))).map Grid.toRows)
private def box12112_9_gram148_run32 : Option (Grid 12) := box12112_9_gram148_run32Rows.map Grid.ofRows
private theorem box12112_9_gram148_run32_eq : (box12112_9_gram148_run0.bind (run row12112Orientation.signs 2 0xb1a4b432)) = box12112_9_gram148_run32 := by decide +kernel

private theorem box12112_9_gram148_run : box12112_9_gram146_right.bind (run row12112Orientation.signs 34 0xb1a4b432b132a132a3414310a3b5a17240314310a3b7a7b5a285b56343b2b3724251403154baa8b57285b563b26343b2b372b863b263b37275327132425154ba7285b563) = box12112_9_gram148_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a4b432b132a132a3414310a3b5a17240314310a3b7a7b5a285b56343b2b3724251403154baa8b57285b563b26343b2b372b863b263b37275327132425154ba7285b563 box12112_9_gram148_run0_eq (box12112_9_gram148_run32_eq)

def box12112_9_gram148 : Tree 12 := .close 34 0xb1a4b432b132a132a3414310a3b5a17240314310a3b7a7b5a285b56343b2b3724251403154baa8b57285b563b26343b2b372b863b263b37275327132425154ba7285b563
private theorem box12112_9_gram148_checked : box12112_9_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram146_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram148_run (by decide +kernel)

def box12112_9_gram146 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b1657683b263516365326132 2 8 (-170536739292048) box12112_9_gram147 box12112_9_gram148
private theorem box12112_9_gram146_checked : box12112_9_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram140_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram146_run box12112_9_gram146_left_eq box12112_9_gram146_right_eq box12112_9_gram147_checked box12112_9_gram148_checked

def box12112_9_gram140 : Tree 12 := .split 8 0x72857532728575324210728351322130 3 6 (1031904567684) box12112_9_gram141 box12112_9_gram146
private theorem box12112_9_gram140_checked : box12112_9_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram139_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram140_run box12112_9_gram140_left_eq box12112_9_gram140_right_eq box12112_9_gram141_checked box12112_9_gram146_checked

private def box12112_9_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram139_right.bind (run row12112Orientation.signs 32 0x864186908490619881969086619486906480408190714031805270325032849143919031728391837183506386539362815286326532813261325132603292712130))).map Grid.toRows)
private def box12112_9_gram149_run0 : Option (Grid 12) := box12112_9_gram149_run0Rows.map Grid.ofRows
private theorem box12112_9_gram149_run0_eq : (box12112_9_gram139_right.bind (run row12112Orientation.signs 32 0x864186908490619881969086619486906480408190714031805270325032849143919031728391837183506386539362815286326532813261325132603292712130)) = box12112_9_gram149_run0 := by decide +kernel

private def box12112_9_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram149_run0.bind (run row12112Orientation.signs 1 0x8641))).map Grid.toRows)
private def box12112_9_gram149_run32 : Option (Grid 12) := box12112_9_gram149_run32Rows.map Grid.ofRows
private theorem box12112_9_gram149_run32_eq : (box12112_9_gram149_run0.bind (run row12112Orientation.signs 1 0x8641)) = box12112_9_gram149_run32 := by decide +kernel

private theorem box12112_9_gram149_run : box12112_9_gram139_right.bind (run row12112Orientation.signs 33 0x864186908490619881969086619486906480408190714031805270325032849143919031728391837183506386539362815286326532813261325132603292712130) = box12112_9_gram149_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x864186908490619881969086619486906480408190714031805270325032849143919031728391837183506386539362815286326532813261325132603292712130 box12112_9_gram149_run0_eq (box12112_9_gram149_run32_eq)

def box12112_9_gram149 : Tree 12 := .close 33 0x864186908490619881969086619486906480408190714031805270325032849143919031728391837183506386539362815286326532813261325132603292712130
private theorem box12112_9_gram149_checked : box12112_9_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram139_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram149_run (by decide +kernel)

def box12112_9_gram139 : Tree 12 := .split 1 0x7285 2 3 (33141860044932) box12112_9_gram140 box12112_9_gram149
private theorem box12112_9_gram139_checked : box12112_9_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram137_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram139_run box12112_9_gram139_left_eq box12112_9_gram139_right_eq box12112_9_gram140_checked box12112_9_gram149_checked

def box12112_9_gram137 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-182236180419091) box12112_9_gram138 box12112_9_gram139
private theorem box12112_9_gram137_checked : box12112_9_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram119_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram137_run box12112_9_gram137_left_eq box12112_9_gram137_right_eq box12112_9_gram138_checked box12112_9_gram139_checked

def box12112_9_gram119 : Tree 12 := .split 2 0x86322130 3 6 (-11003575320874) box12112_9_gram120 box12112_9_gram137
private theorem box12112_9_gram119_checked : box12112_9_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram118_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram119_run box12112_9_gram119_left_eq box12112_9_gram119_right_eq box12112_9_gram120_checked box12112_9_gram137_checked

private def box12112_9_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram118_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_9_gram150_run0 : Option (Grid 12) := box12112_9_gram150_run0Rows.map Grid.ofRows
private theorem box12112_9_gram150_run0_eq : (box12112_9_gram118_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_9_gram150_run0 := by decide +kernel

private theorem box12112_9_gram150_run : box12112_9_gram118_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_9_gram150_run0 :=
  box12112_9_gram150_run0_eq

def box12112_9_gram150 : Tree 12 := .close 1 0x8032
private theorem box12112_9_gram150_checked : box12112_9_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram118_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram150_run (by decide +kernel)

def box12112_9_gram118 : Tree 12 := .split 0 0x0 2 3 (47839715449381) box12112_9_gram119 box12112_9_gram150
theorem box12112_9_gram118_checked : box12112_9_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram117_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram118_run box12112_9_gram118_left_eq box12112_9_gram118_right_eq box12112_9_gram119_checked box12112_9_gram150_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
