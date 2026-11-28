module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_4_gram108_run : box12112_4_gram107_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram107_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram107_left

private def box12112_4_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram107_left 0 0 2 3 (46583895623567) false).map Grid.toRows)
private def box12112_4_gram108_left : Option (Grid 12) := box12112_4_gram108_leftRows.map Grid.ofRows
private theorem box12112_4_gram108_left_eq : splitChild? row12112Orientation.signs box12112_4_gram107_left 0 0 2 3 (46583895623567) false = box12112_4_gram108_left := by decide +kernel

private def box12112_4_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram107_left 0 0 2 3 (46583895623567) true).map Grid.toRows)
private def box12112_4_gram108_right : Option (Grid 12) := box12112_4_gram108_rightRows.map Grid.ofRows
private theorem box12112_4_gram108_right_eq : splitChild? row12112Orientation.signs box12112_4_gram107_left 0 0 2 3 (46583895623567) true = box12112_4_gram108_right := by decide +kernel

private def box12112_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram108_left.bind (run row12112Orientation.signs 3 0x728386322130))).map Grid.toRows)
private def box12112_4_gram109_run0 : Option (Grid 12) := box12112_4_gram109_run0Rows.map Grid.ofRows
private theorem box12112_4_gram109_run0_eq : (box12112_4_gram108_left.bind (run row12112Orientation.signs 3 0x728386322130)) = box12112_4_gram109_run0 := by decide +kernel

private theorem box12112_4_gram109_run : box12112_4_gram108_left.bind (run row12112Orientation.signs 3 0x728386322130) = box12112_4_gram109_run0 :=
  box12112_4_gram109_run0_eq

private def box12112_4_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram109_run0 0 0 3 6 (-13151546745596) false).map Grid.toRows)
private def box12112_4_gram109_left : Option (Grid 12) := box12112_4_gram109_leftRows.map Grid.ofRows
private theorem box12112_4_gram109_left_eq : splitChild? row12112Orientation.signs box12112_4_gram109_run0 0 0 3 6 (-13151546745596) false = box12112_4_gram109_left := by decide +kernel

private def box12112_4_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram109_run0 0 0 3 6 (-13151546745596) true).map Grid.toRows)
private def box12112_4_gram109_right : Option (Grid 12) := box12112_4_gram109_rightRows.map Grid.ofRows
private theorem box12112_4_gram109_right_eq : splitChild? row12112Orientation.signs box12112_4_gram109_run0 0 0 3 6 (-13151546745596) true = box12112_4_gram109_right := by decide +kernel

private def box12112_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram109_left.bind (run row12112Orientation.signs 3 0x768372638632))).map Grid.toRows)
private def box12112_4_gram110_run0 : Option (Grid 12) := box12112_4_gram110_run0Rows.map Grid.ofRows
private theorem box12112_4_gram110_run0_eq : (box12112_4_gram109_left.bind (run row12112Orientation.signs 3 0x768372638632)) = box12112_4_gram110_run0 := by decide +kernel

private theorem box12112_4_gram110_run : box12112_4_gram109_left.bind (run row12112Orientation.signs 3 0x768372638632) = box12112_4_gram110_run0 :=
  box12112_4_gram110_run0_eq

private def box12112_4_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram110_run0 0 0 2 8 (-181091730033101) false).map Grid.toRows)
private def box12112_4_gram110_left : Option (Grid 12) := box12112_4_gram110_leftRows.map Grid.ofRows
private theorem box12112_4_gram110_left_eq : splitChild? row12112Orientation.signs box12112_4_gram110_run0 0 0 2 8 (-181091730033101) false = box12112_4_gram110_left := by decide +kernel

private def box12112_4_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram110_run0 0 0 2 8 (-181091730033101) true).map Grid.toRows)
private def box12112_4_gram110_right : Option (Grid 12) := box12112_4_gram110_rightRows.map Grid.ofRows
private theorem box12112_4_gram110_right_eq : splitChild? row12112Orientation.signs box12112_4_gram110_run0 0 0 2 8 (-181091730033101) true = box12112_4_gram110_right := by decide +kernel

private def box12112_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram110_left.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_4_gram111_run0 : Option (Grid 12) := box12112_4_gram111_run0Rows.map Grid.ofRows
private theorem box12112_4_gram111_run0_eq : (box12112_4_gram110_left.bind (run row12112Orientation.signs 1 0x5283)) = box12112_4_gram111_run0 := by decide +kernel

private theorem box12112_4_gram111_run : box12112_4_gram110_left.bind (run row12112Orientation.signs 1 0x5283) = box12112_4_gram111_run0 :=
  box12112_4_gram111_run0_eq

def box12112_4_gram111 : Tree 12 := .close 1 0x5283
private theorem box12112_4_gram111_checked : box12112_4_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram110_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram111_run (by decide +kernel)

private def box12112_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram110_right.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_4_gram112_run0 : Option (Grid 12) := box12112_4_gram112_run0Rows.map Grid.ofRows
private theorem box12112_4_gram112_run0_eq : (box12112_4_gram110_right.bind (run row12112Orientation.signs 1 0xa285)) = box12112_4_gram112_run0 := by decide +kernel

private theorem box12112_4_gram112_run : box12112_4_gram110_right.bind (run row12112Orientation.signs 1 0xa285) = box12112_4_gram112_run0 :=
  box12112_4_gram112_run0_eq

private def box12112_4_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram112_run0 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram112_left : Option (Grid 12) := box12112_4_gram112_leftRows.map Grid.ofRows
private theorem box12112_4_gram112_left_eq : splitChild? row12112Orientation.signs box12112_4_gram112_run0 0 0 2 3 (31168712773726) false = box12112_4_gram112_left := by decide +kernel

private def box12112_4_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram112_run0 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram112_right : Option (Grid 12) := box12112_4_gram112_rightRows.map Grid.ofRows
private theorem box12112_4_gram112_right_eq : splitChild? row12112Orientation.signs box12112_4_gram112_run0 0 0 2 3 (31168712773726) true = box12112_4_gram112_right := by decide +kernel

private def box12112_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram112_left.bind (run row12112Orientation.signs 10 0x7285753251324210728375635162653261322130))).map Grid.toRows)
private def box12112_4_gram113_run0 : Option (Grid 12) := box12112_4_gram113_run0Rows.map Grid.ofRows
private theorem box12112_4_gram113_run0_eq : (box12112_4_gram112_left.bind (run row12112Orientation.signs 10 0x7285753251324210728375635162653261322130)) = box12112_4_gram113_run0 := by decide +kernel

private theorem box12112_4_gram113_run : box12112_4_gram112_left.bind (run row12112Orientation.signs 10 0x7285753251324210728375635162653261322130) = box12112_4_gram113_run0 :=
  box12112_4_gram113_run0_eq

private def box12112_4_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram113_run0 0 0 3 6 (-25255047837343) false).map Grid.toRows)
private def box12112_4_gram113_left : Option (Grid 12) := box12112_4_gram113_leftRows.map Grid.ofRows
private theorem box12112_4_gram113_left_eq : splitChild? row12112Orientation.signs box12112_4_gram113_run0 0 0 3 6 (-25255047837343) false = box12112_4_gram113_left := by decide +kernel

private def box12112_4_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram113_run0 0 0 3 6 (-25255047837343) true).map Grid.toRows)
private def box12112_4_gram113_right : Option (Grid 12) := box12112_4_gram113_rightRows.map Grid.ofRows
private theorem box12112_4_gram113_right_eq : splitChild? row12112Orientation.signs box12112_4_gram113_run0 0 0 3 6 (-25255047837343) true = box12112_4_gram113_right := by decide +kernel

private theorem box12112_4_gram114_run : box12112_4_gram113_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram113_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram113_left

private def box12112_4_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram113_left 0 0 2 8 (-169281858596729) false).map Grid.toRows)
private def box12112_4_gram114_left : Option (Grid 12) := box12112_4_gram114_leftRows.map Grid.ofRows
private theorem box12112_4_gram114_left_eq : splitChild? row12112Orientation.signs box12112_4_gram113_left 0 0 2 8 (-169281858596729) false = box12112_4_gram114_left := by decide +kernel

private def box12112_4_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram113_left 0 0 2 8 (-169281858596729) true).map Grid.toRows)
private def box12112_4_gram114_right : Option (Grid 12) := box12112_4_gram114_rightRows.map Grid.ofRows
private theorem box12112_4_gram114_right_eq : splitChild? row12112Orientation.signs box12112_4_gram113_left 0 0 2 8 (-169281858596729) true = box12112_4_gram114_right := by decide +kernel

private def box12112_4_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram114_left.bind (run row12112Orientation.signs 18 0x40314398936597839582927193659582713292717285753271329286b276728386528632))).map Grid.toRows)
private def box12112_4_gram115_run0 : Option (Grid 12) := box12112_4_gram115_run0Rows.map Grid.ofRows
private theorem box12112_4_gram115_run0_eq : (box12112_4_gram114_left.bind (run row12112Orientation.signs 18 0x40314398936597839582927193659582713292717285753271329286b276728386528632)) = box12112_4_gram115_run0 := by decide +kernel

private theorem box12112_4_gram115_run : box12112_4_gram114_left.bind (run row12112Orientation.signs 18 0x40314398936597839582927193659582713292717285753271329286b276728386528632) = box12112_4_gram115_run0 :=
  box12112_4_gram115_run0_eq

private def box12112_4_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram115_run0 0 0 2 3 (23461121348806) false).map Grid.toRows)
private def box12112_4_gram115_left : Option (Grid 12) := box12112_4_gram115_leftRows.map Grid.ofRows
private theorem box12112_4_gram115_left_eq : splitChild? row12112Orientation.signs box12112_4_gram115_run0 0 0 2 3 (23461121348806) false = box12112_4_gram115_left := by decide +kernel

private def box12112_4_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram115_run0 0 0 2 3 (23461121348806) true).map Grid.toRows)
private def box12112_4_gram115_right : Option (Grid 12) := box12112_4_gram115_rightRows.map Grid.ofRows
private theorem box12112_4_gram115_right_eq : splitChild? row12112Orientation.signs box12112_4_gram115_run0 0 0 2 3 (23461121348806) true = box12112_4_gram115_right := by decide +kernel

private def box12112_4_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram115_left.bind (run row12112Orientation.signs 32 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584939783748342635163216364539582b372a1729362763275326532713292714361a7214310439861979286917672859365a194768372839183b26395825382865286327632753265328132713261329271403121304310))).map Grid.toRows)
private def box12112_4_gram116_run0 : Option (Grid 12) := box12112_4_gram116_run0Rows.map Grid.ofRows
private theorem box12112_4_gram116_run0_eq : (box12112_4_gram115_left.bind (run row12112Orientation.signs 32 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584939783748342635163216364539582b372a1729362763275326532713292714361a7214310439861979286917672859365a194768372839183b26395825382865286327632753265328132713261329271403121304310)) = box12112_4_gram116_run0 := by decide +kernel

private def box12112_4_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram116_run0.bind (run row12112Orientation.signs 32 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584939783748342635163216364539582b372a17293627632))).map Grid.toRows)
private def box12112_4_gram116_run32 : Option (Grid 12) := box12112_4_gram116_run32Rows.map Grid.ofRows
private theorem box12112_4_gram116_run32_eq : (box12112_4_gram116_run0.bind (run row12112Orientation.signs 32 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584939783748342635163216364539582b372a17293627632)) = box12112_4_gram116_run32 := by decide +kernel

private def box12112_4_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram116_run32.bind (run row12112Orientation.signs 3 0x72a4a7647483))).map Grid.toRows)
private def box12112_4_gram116_run64 : Option (Grid 12) := box12112_4_gram116_run64Rows.map Grid.ofRows
private theorem box12112_4_gram116_run64_eq : (box12112_4_gram116_run32.bind (run row12112Orientation.signs 3 0x72a4a7647483)) = box12112_4_gram116_run64 := by decide +kernel

private theorem box12112_4_gram116_run : box12112_4_gram115_left.bind (run row12112Orientation.signs 67 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584939783748342635163216364539582b372a1729362763275326532713292714361a7214310439861979286917672859365a194768372839183b26395825382865286327632753265328132713261329271403121304310) = box12112_4_gram116_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584939783748342635163216364539582b372a1729362763275326532713292714361a7214310439861979286917672859365a194768372839183b26395825382865286327632753265328132713261329271403121304310 box12112_4_gram116_run0_eq (run_from_eq row12112Orientation.signs 32 3 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584939783748342635163216364539582b372a17293627632 box12112_4_gram116_run32_eq (box12112_4_gram116_run64_eq))

def box12112_4_gram116 : Tree 12 := .close 67 0x72a4a76474834263a653a253a342a632743264327691a251a341423143214398a3b76197b376917676957285936584939783748342635163216364539582b372a1729362763275326532713292714361a7214310439861979286917672859365a194768372839183b26395825382865286327632753265328132713261329271403121304310
private theorem box12112_4_gram116_checked : box12112_4_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram115_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram116_run (by decide +kernel)

private def box12112_4_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram115_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130))).map Grid.toRows)
private def box12112_4_gram117_run0 : Option (Grid 12) := box12112_4_gram117_run0Rows.map Grid.ofRows
private theorem box12112_4_gram117_run0_eq : (box12112_4_gram115_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130)) = box12112_4_gram117_run0 := by decide +kernel

private theorem box12112_4_gram117_run : box12112_4_gram115_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130) = box12112_4_gram117_run0 :=
  box12112_4_gram117_run0_eq

def box12112_4_gram117 : Tree 12 := .close 6 0x928692638692863292712130
private theorem box12112_4_gram117_checked : box12112_4_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram115_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram117_run (by decide +kernel)

def box12112_4_gram115 : Tree 12 := .split 18 0x40314398936597839582927193659582713292717285753271329286b276728386528632 2 3 (23461121348806) box12112_4_gram116 box12112_4_gram117
private theorem box12112_4_gram115_checked : box12112_4_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram114_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram115_run box12112_4_gram115_left_eq box12112_4_gram115_right_eq box12112_4_gram116_checked box12112_4_gram117_checked

private def box12112_4_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram114_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_4_gram118_run0 : Option (Grid 12) := box12112_4_gram118_run0Rows.map Grid.ofRows
private theorem box12112_4_gram118_run0_eq : (box12112_4_gram114_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_4_gram118_run0 := by decide +kernel

private theorem box12112_4_gram118_run : box12112_4_gram114_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_4_gram118_run0 :=
  box12112_4_gram118_run0_eq

private def box12112_4_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram118_run0 0 0 2 3 (23461121348806) false).map Grid.toRows)
private def box12112_4_gram118_left : Option (Grid 12) := box12112_4_gram118_leftRows.map Grid.ofRows
private theorem box12112_4_gram118_left_eq : splitChild? row12112Orientation.signs box12112_4_gram118_run0 0 0 2 3 (23461121348806) false = box12112_4_gram118_left := by decide +kernel

private def box12112_4_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram118_run0 0 0 2 3 (23461121348806) true).map Grid.toRows)
private def box12112_4_gram118_right : Option (Grid 12) := box12112_4_gram118_rightRows.map Grid.ofRows
private theorem box12112_4_gram118_right_eq : splitChild? row12112Orientation.signs box12112_4_gram118_run0 0 0 2 3 (23461121348806) true = box12112_4_gram118_right := by decide +kernel

private def box12112_4_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram118_left.bind (run row12112Orientation.signs 21 0x21b3b263b163b372b1a5a194b563b263b372917271329286b27676837283516386326532613251322130))).map Grid.toRows)
private def box12112_4_gram119_run0 : Option (Grid 12) := box12112_4_gram119_run0Rows.map Grid.ofRows
private theorem box12112_4_gram119_run0_eq : (box12112_4_gram118_left.bind (run row12112Orientation.signs 21 0x21b3b263b163b372b1a5a194b563b263b372917271329286b27676837283516386326532613251322130)) = box12112_4_gram119_run0 := by decide +kernel

private theorem box12112_4_gram119_run : box12112_4_gram118_left.bind (run row12112Orientation.signs 21 0x21b3b263b163b372b1a5a194b563b263b372917271329286b27676837283516386326532613251322130) = box12112_4_gram119_run0 :=
  box12112_4_gram119_run0_eq

def box12112_4_gram119 : Tree 12 := .close 21 0x21b3b263b163b372b1a5a194b563b263b372917271329286b27676837283516386326532613251322130
private theorem box12112_4_gram119_checked : box12112_4_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram118_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram119_run (by decide +kernel)

private def box12112_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram118_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_4_gram120_run0 : Option (Grid 12) := box12112_4_gram120_run0Rows.map Grid.ofRows
private theorem box12112_4_gram120_run0_eq : (box12112_4_gram118_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_4_gram120_run0 := by decide +kernel

private theorem box12112_4_gram120_run : box12112_4_gram118_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_4_gram120_run0 :=
  box12112_4_gram120_run0_eq

def box12112_4_gram120 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_4_gram120_checked : box12112_4_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram118_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram120_run (by decide +kernel)

def box12112_4_gram118 : Tree 12 := .split 1 0x8652 2 3 (23461121348806) box12112_4_gram119 box12112_4_gram120
private theorem box12112_4_gram118_checked : box12112_4_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram114_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram118_run box12112_4_gram118_left_eq box12112_4_gram118_right_eq box12112_4_gram119_checked box12112_4_gram120_checked

def box12112_4_gram114 : Tree 12 := .split 0 0x0 2 8 (-169281858596729) box12112_4_gram115 box12112_4_gram118
private theorem box12112_4_gram114_checked : box12112_4_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram113_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram114_run box12112_4_gram114_left_eq box12112_4_gram114_right_eq box12112_4_gram115_checked box12112_4_gram118_checked

private def box12112_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram113_right.bind (run row12112Orientation.signs 4 0x5163506265326132))).map Grid.toRows)
private def box12112_4_gram121_run0 : Option (Grid 12) := box12112_4_gram121_run0Rows.map Grid.ofRows
private theorem box12112_4_gram121_run0_eq : (box12112_4_gram113_right.bind (run row12112Orientation.signs 4 0x5163506265326132)) = box12112_4_gram121_run0 := by decide +kernel

private theorem box12112_4_gram121_run : box12112_4_gram113_right.bind (run row12112Orientation.signs 4 0x5163506265326132) = box12112_4_gram121_run0 :=
  box12112_4_gram121_run0_eq

private def box12112_4_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram121_run0 0 0 2 8 (-169281858596729) false).map Grid.toRows)
private def box12112_4_gram121_left : Option (Grid 12) := box12112_4_gram121_leftRows.map Grid.ofRows
private theorem box12112_4_gram121_left_eq : splitChild? row12112Orientation.signs box12112_4_gram121_run0 0 0 2 8 (-169281858596729) false = box12112_4_gram121_left := by decide +kernel

private def box12112_4_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram121_run0 0 0 2 8 (-169281858596729) true).map Grid.toRows)
private def box12112_4_gram121_right : Option (Grid 12) := box12112_4_gram121_rightRows.map Grid.ofRows
private theorem box12112_4_gram121_right_eq : splitChild? row12112Orientation.signs box12112_4_gram121_run0 0 0 2 8 (-169281858596729) true = box12112_4_gram121_right := by decide +kernel

private def box12112_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram121_left.bind (run row12112Orientation.signs 32 0x54baa28597839183b563b263b372405154baa8b59365b563b2639582b372b832b263b372b263b372b263b163b372b263b372713292717285b263b372b263b3727532b263b3767285763275327132728575329286768372838163508286528632))).map Grid.toRows)
private def box12112_4_gram122_run0 : Option (Grid 12) := box12112_4_gram122_run0Rows.map Grid.ofRows
private theorem box12112_4_gram122_run0_eq : (box12112_4_gram121_left.bind (run row12112Orientation.signs 32 0x54baa28597839183b563b263b372405154baa8b59365b563b2639582b372b832b263b372b263b372b263b163b372b263b372713292717285b263b372b263b3727532b263b3767285763275327132728575329286768372838163508286528632)) = box12112_4_gram122_run0 := by decide +kernel

private def box12112_4_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram122_run0.bind (run row12112Orientation.signs 16 0x54baa28597839183b563b263b372405154baa8b59365b563b2639582b372b832))).map Grid.toRows)
private def box12112_4_gram122_run32 : Option (Grid 12) := box12112_4_gram122_run32Rows.map Grid.ofRows
private theorem box12112_4_gram122_run32_eq : (box12112_4_gram122_run0.bind (run row12112Orientation.signs 16 0x54baa28597839183b563b263b372405154baa8b59365b563b2639582b372b832)) = box12112_4_gram122_run32 := by decide +kernel

private theorem box12112_4_gram122_run : box12112_4_gram121_left.bind (run row12112Orientation.signs 48 0x54baa28597839183b563b263b372405154baa8b59365b563b2639582b372b832b263b372b263b372b263b163b372b263b372713292717285b263b372b263b3727532b263b3767285763275327132728575329286768372838163508286528632) = box12112_4_gram122_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x54baa28597839183b563b263b372405154baa8b59365b563b2639582b372b832b263b372b263b372b263b163b372b263b372713292717285b263b372b263b3727532b263b3767285763275327132728575329286768372838163508286528632 box12112_4_gram122_run0_eq (box12112_4_gram122_run32_eq)

private def box12112_4_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram122_run32 0 0 2 3 (23461121348806) false).map Grid.toRows)
private def box12112_4_gram122_left : Option (Grid 12) := box12112_4_gram122_leftRows.map Grid.ofRows
private theorem box12112_4_gram122_left_eq : splitChild? row12112Orientation.signs box12112_4_gram122_run32 0 0 2 3 (23461121348806) false = box12112_4_gram122_left := by decide +kernel

private def box12112_4_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram122_run32 0 0 2 3 (23461121348806) true).map Grid.toRows)
private def box12112_4_gram122_right : Option (Grid 12) := box12112_4_gram122_rightRows.map Grid.ofRows
private theorem box12112_4_gram122_right_eq : splitChild? row12112Orientation.signs box12112_4_gram122_run32 0 0 2 3 (23461121348806) true = box12112_4_gram122_right := by decide +kernel

private def box12112_4_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram122_left.bind (run row12112Orientation.signs 30 0xb1a4a152b132b451541054ba51bab1a5a1949183b563b26351635382b372a172936250626532b432b132813271326132513260329271425121304310))).map Grid.toRows)
private def box12112_4_gram123_run0 : Option (Grid 12) := box12112_4_gram123_run0Rows.map Grid.ofRows
private theorem box12112_4_gram123_run0_eq : (box12112_4_gram122_left.bind (run row12112Orientation.signs 30 0xb1a4a152b132b451541054ba51bab1a5a1949183b563b26351635382b372a172936250626532b432b132813271326132513260329271425121304310)) = box12112_4_gram123_run0 := by decide +kernel

private theorem box12112_4_gram123_run : box12112_4_gram122_left.bind (run row12112Orientation.signs 30 0xb1a4a152b132b451541054ba51bab1a5a1949183b563b26351635382b372a172936250626532b432b132813271326132513260329271425121304310) = box12112_4_gram123_run0 :=
  box12112_4_gram123_run0_eq

def box12112_4_gram123 : Tree 12 := .close 30 0xb1a4a152b132b451541054ba51bab1a5a1949183b563b26351635382b372a172936250626532b432b132813271326132513260329271425121304310
private theorem box12112_4_gram123_checked : box12112_4_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram122_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram123_run (by decide +kernel)

private def box12112_4_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram122_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130))).map Grid.toRows)
private def box12112_4_gram124_run0 : Option (Grid 12) := box12112_4_gram124_run0Rows.map Grid.ofRows
private theorem box12112_4_gram124_run0_eq : (box12112_4_gram122_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130)) = box12112_4_gram124_run0 := by decide +kernel

private theorem box12112_4_gram124_run : box12112_4_gram122_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130) = box12112_4_gram124_run0 :=
  box12112_4_gram124_run0_eq

def box12112_4_gram124 : Tree 12 := .close 7 0xb1a5a1949183b132813251322130
private theorem box12112_4_gram124_checked : box12112_4_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram122_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram124_run (by decide +kernel)

def box12112_4_gram122 : Tree 12 := .split 48 0x54baa28597839183b563b263b372405154baa8b59365b563b2639582b372b832b263b372b263b372b263b163b372b263b372713292717285b263b372b263b3727532b263b3767285763275327132728575329286768372838163508286528632 2 3 (23461121348806) box12112_4_gram123 box12112_4_gram124
private theorem box12112_4_gram122_checked : box12112_4_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram121_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram122_run box12112_4_gram122_left_eq box12112_4_gram122_right_eq box12112_4_gram123_checked box12112_4_gram124_checked

private def box12112_4_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram121_right.bind (run row12112Orientation.signs 24 0xa8b5b873b563b263b372b263b372b263b372b263b3727285b165b263b372b263b3767632753272857532728576838652))).map Grid.toRows)
private def box12112_4_gram125_run0 : Option (Grid 12) := box12112_4_gram125_run0Rows.map Grid.ofRows
private theorem box12112_4_gram125_run0_eq : (box12112_4_gram121_right.bind (run row12112Orientation.signs 24 0xa8b5b873b563b263b372b263b372b263b372b263b3727285b165b263b372b263b3767632753272857532728576838652)) = box12112_4_gram125_run0 := by decide +kernel

private theorem box12112_4_gram125_run : box12112_4_gram121_right.bind (run row12112Orientation.signs 24 0xa8b5b873b563b263b372b263b372b263b372b263b3727285b165b263b372b263b3767632753272857532728576838652) = box12112_4_gram125_run0 :=
  box12112_4_gram125_run0_eq

private def box12112_4_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram125_run0 0 0 2 3 (23461121348806) false).map Grid.toRows)
private def box12112_4_gram125_left : Option (Grid 12) := box12112_4_gram125_leftRows.map Grid.ofRows
private theorem box12112_4_gram125_left_eq : splitChild? row12112Orientation.signs box12112_4_gram125_run0 0 0 2 3 (23461121348806) false = box12112_4_gram125_left := by decide +kernel

private def box12112_4_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram125_run0 0 0 2 3 (23461121348806) true).map Grid.toRows)
private def box12112_4_gram125_right : Option (Grid 12) := box12112_4_gram125_rightRows.map Grid.ofRows
private theorem box12112_4_gram125_right_eq : splitChild? row12112Orientation.signs box12112_4_gram125_run0 0 0 2 3 (23461121348806) true = box12112_4_gram125_right := by decide +kernel

private def box12112_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram125_left.bind (run row12112Orientation.signs 22 0xb1a4a194a1729172b432b13271324251421054ba9286a7b5a2857283b563b263b37286327532653251322130))).map Grid.toRows)
private def box12112_4_gram126_run0 : Option (Grid 12) := box12112_4_gram126_run0Rows.map Grid.ofRows
private theorem box12112_4_gram126_run0_eq : (box12112_4_gram125_left.bind (run row12112Orientation.signs 22 0xb1a4a194a1729172b432b13271324251421054ba9286a7b5a2857283b563b263b37286327532653251322130)) = box12112_4_gram126_run0 := by decide +kernel

private theorem box12112_4_gram126_run : box12112_4_gram125_left.bind (run row12112Orientation.signs 22 0xb1a4a194a1729172b432b13271324251421054ba9286a7b5a2857283b563b263b37286327532653251322130) = box12112_4_gram126_run0 :=
  box12112_4_gram126_run0_eq

def box12112_4_gram126 : Tree 12 := .close 22 0xb1a4a194a1729172b432b13271324251421054ba9286a7b5a2857283b563b263b37286327532653251322130
private theorem box12112_4_gram126_checked : box12112_4_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram125_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram126_run (by decide +kernel)

private def box12112_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram125_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b132713251322130))).map Grid.toRows)
private def box12112_4_gram127_run0 : Option (Grid 12) := box12112_4_gram127_run0Rows.map Grid.ofRows
private theorem box12112_4_gram127_run0_eq : (box12112_4_gram125_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b132713251322130)) = box12112_4_gram127_run0 := by decide +kernel

private theorem box12112_4_gram127_run : box12112_4_gram125_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b132713251322130) = box12112_4_gram127_run0 :=
  box12112_4_gram127_run0_eq

def box12112_4_gram127 : Tree 12 := .close 7 0xb1a5a1949172b132713251322130
private theorem box12112_4_gram127_checked : box12112_4_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram125_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram127_run (by decide +kernel)

def box12112_4_gram125 : Tree 12 := .split 24 0xa8b5b873b563b263b372b263b372b263b372b263b3727285b165b263b372b263b3767632753272857532728576838652 2 3 (23461121348806) box12112_4_gram126 box12112_4_gram127
private theorem box12112_4_gram125_checked : box12112_4_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram121_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram125_run box12112_4_gram125_left_eq box12112_4_gram125_right_eq box12112_4_gram126_checked box12112_4_gram127_checked

def box12112_4_gram121 : Tree 12 := .split 4 0x5163506265326132 2 8 (-169281858596729) box12112_4_gram122 box12112_4_gram125
private theorem box12112_4_gram121_checked : box12112_4_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram113_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram121_run box12112_4_gram121_left_eq box12112_4_gram121_right_eq box12112_4_gram122_checked box12112_4_gram125_checked

def box12112_4_gram113 : Tree 12 := .split 10 0x7285753251324210728375635162653261322130 3 6 (-25255047837343) box12112_4_gram114 box12112_4_gram121
private theorem box12112_4_gram113_checked : box12112_4_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram112_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram113_run box12112_4_gram113_left_eq box12112_4_gram113_right_eq box12112_4_gram114_checked box12112_4_gram121_checked

private def box12112_4_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram112_right.bind (run row12112Orientation.signs 32 0x43818461436186906480619881968673769184919071403161987183867381528052513270325032769143919031728391835063936251628632653281326132603292712130))).map Grid.toRows)
private def box12112_4_gram128_run0 : Option (Grid 12) := box12112_4_gram128_run0Rows.map Grid.ofRows
private theorem box12112_4_gram128_run0_eq : (box12112_4_gram112_right.bind (run row12112Orientation.signs 32 0x43818461436186906480619881968673769184919071403161987183867381528052513270325032769143919031728391835063936251628632653281326132603292712130)) = box12112_4_gram128_run0 := by decide +kernel

private def box12112_4_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram128_run0.bind (run row12112Orientation.signs 3 0x438184614361))).map Grid.toRows)
private def box12112_4_gram128_run32 : Option (Grid 12) := box12112_4_gram128_run32Rows.map Grid.ofRows
private theorem box12112_4_gram128_run32_eq : (box12112_4_gram128_run0.bind (run row12112Orientation.signs 3 0x438184614361)) = box12112_4_gram128_run32 := by decide +kernel

private theorem box12112_4_gram128_run : box12112_4_gram112_right.bind (run row12112Orientation.signs 35 0x43818461436186906480619881968673769184919071403161987183867381528052513270325032769143919031728391835063936251628632653281326132603292712130) = box12112_4_gram128_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x43818461436186906480619881968673769184919071403161987183867381528052513270325032769143919031728391835063936251628632653281326132603292712130 box12112_4_gram128_run0_eq (box12112_4_gram128_run32_eq)

def box12112_4_gram128 : Tree 12 := .close 35 0x43818461436186906480619881968673769184919071403161987183867381528052513270325032769143919031728391835063936251628632653281326132603292712130
private theorem box12112_4_gram128_checked : box12112_4_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram112_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram128_run (by decide +kernel)

def box12112_4_gram112 : Tree 12 := .split 1 0xa285 2 3 (31168712773726) box12112_4_gram113 box12112_4_gram128
private theorem box12112_4_gram112_checked : box12112_4_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram110_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram112_run box12112_4_gram112_left_eq box12112_4_gram112_right_eq box12112_4_gram113_checked box12112_4_gram128_checked

def box12112_4_gram110 : Tree 12 := .split 3 0x768372638632 2 8 (-181091730033101) box12112_4_gram111 box12112_4_gram112
private theorem box12112_4_gram110_checked : box12112_4_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram109_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram110_run box12112_4_gram110_left_eq box12112_4_gram110_right_eq box12112_4_gram111_checked box12112_4_gram112_checked

private def box12112_4_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram109_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_4_gram129_run0 : Option (Grid 12) := box12112_4_gram129_run0Rows.map Grid.ofRows
private theorem box12112_4_gram129_run0_eq : (box12112_4_gram109_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_4_gram129_run0 := by decide +kernel

private theorem box12112_4_gram129_run : box12112_4_gram109_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_4_gram129_run0 :=
  box12112_4_gram129_run0_eq

private def box12112_4_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram129_run0 0 0 2 8 (-181091730033101) false).map Grid.toRows)
private def box12112_4_gram129_left : Option (Grid 12) := box12112_4_gram129_leftRows.map Grid.ofRows
private theorem box12112_4_gram129_left_eq : splitChild? row12112Orientation.signs box12112_4_gram129_run0 0 0 2 8 (-181091730033101) false = box12112_4_gram129_left := by decide +kernel

private def box12112_4_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram129_run0 0 0 2 8 (-181091730033101) true).map Grid.toRows)
private def box12112_4_gram129_right : Option (Grid 12) := box12112_4_gram129_rightRows.map Grid.ofRows
private theorem box12112_4_gram129_right_eq : splitChild? row12112Orientation.signs box12112_4_gram129_run0 0 0 2 8 (-181091730033101) true = box12112_4_gram129_right := by decide +kernel

private def box12112_4_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram129_left.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_4_gram130_run0 : Option (Grid 12) := box12112_4_gram130_run0Rows.map Grid.ofRows
private theorem box12112_4_gram130_run0_eq : (box12112_4_gram129_left.bind (run row12112Orientation.signs 1 0x5283)) = box12112_4_gram130_run0 := by decide +kernel

private theorem box12112_4_gram130_run : box12112_4_gram129_left.bind (run row12112Orientation.signs 1 0x5283) = box12112_4_gram130_run0 :=
  box12112_4_gram130_run0_eq

def box12112_4_gram130 : Tree 12 := .close 1 0x5283
private theorem box12112_4_gram130_checked : box12112_4_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram129_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram130_run (by decide +kernel)

private def box12112_4_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram129_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_4_gram131_run0 : Option (Grid 12) := box12112_4_gram131_run0Rows.map Grid.ofRows
private theorem box12112_4_gram131_run0_eq : (box12112_4_gram129_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_4_gram131_run0 := by decide +kernel

private theorem box12112_4_gram131_run : box12112_4_gram129_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_4_gram131_run0 :=
  box12112_4_gram131_run0_eq

private def box12112_4_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram131_run0 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram131_left : Option (Grid 12) := box12112_4_gram131_leftRows.map Grid.ofRows
private theorem box12112_4_gram131_left_eq : splitChild? row12112Orientation.signs box12112_4_gram131_run0 0 0 2 3 (31168712773726) false = box12112_4_gram131_left := by decide +kernel

private def box12112_4_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram131_run0 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram131_right : Option (Grid 12) := box12112_4_gram131_rightRows.map Grid.ofRows
private theorem box12112_4_gram131_right_eq : splitChild? row12112Orientation.signs box12112_4_gram131_run0 0 0 2 3 (31168712773726) true = box12112_4_gram131_right := by decide +kernel

private def box12112_4_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram131_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b3727285b165b263b372753272857532421072857283b263753251322130))).map Grid.toRows)
private def box12112_4_gram132_run0 : Option (Grid 12) := box12112_4_gram132_run0Rows.map Grid.ofRows
private theorem box12112_4_gram132_run0_eq : (box12112_4_gram131_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b3727285b165b263b372753272857532421072857283b263753251322130)) = box12112_4_gram132_run0 := by decide +kernel

private theorem box12112_4_gram132_run : box12112_4_gram131_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b3727285b165b263b372753272857532421072857283b263753251322130) = box12112_4_gram132_run0 :=
  box12112_4_gram132_run0_eq

private def box12112_4_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram132_run0 0 0 3 6 (-1048045653849) false).map Grid.toRows)
private def box12112_4_gram132_left : Option (Grid 12) := box12112_4_gram132_leftRows.map Grid.ofRows
private theorem box12112_4_gram132_left_eq : splitChild? row12112Orientation.signs box12112_4_gram132_run0 0 0 3 6 (-1048045653849) false = box12112_4_gram132_left := by decide +kernel

private def box12112_4_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram132_run0 0 0 3 6 (-1048045653849) true).map Grid.toRows)
private def box12112_4_gram132_right : Option (Grid 12) := box12112_4_gram132_rightRows.map Grid.ofRows
private theorem box12112_4_gram132_right_eq : splitChild? row12112Orientation.signs box12112_4_gram132_run0 0 0 3 6 (-1048045653849) true = box12112_4_gram132_right := by decide +kernel

private def box12112_4_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram132_left.bind (run row12112Orientation.signs 13 0x425154bab563b263b372b263b372b2635163b372506265326132))).map Grid.toRows)
private def box12112_4_gram133_run0 : Option (Grid 12) := box12112_4_gram133_run0Rows.map Grid.ofRows
private theorem box12112_4_gram133_run0_eq : (box12112_4_gram132_left.bind (run row12112Orientation.signs 13 0x425154bab563b263b372b263b372b2635163b372506265326132)) = box12112_4_gram133_run0 := by decide +kernel

private theorem box12112_4_gram133_run : box12112_4_gram132_left.bind (run row12112Orientation.signs 13 0x425154bab563b263b372b263b372b2635163b372506265326132) = box12112_4_gram133_run0 :=
  box12112_4_gram133_run0_eq

private def box12112_4_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram133_run0 0 0 2 8 (-169281858596729) false).map Grid.toRows)
private def box12112_4_gram133_left : Option (Grid 12) := box12112_4_gram133_leftRows.map Grid.ofRows
private theorem box12112_4_gram133_left_eq : splitChild? row12112Orientation.signs box12112_4_gram133_run0 0 0 2 8 (-169281858596729) false = box12112_4_gram133_left := by decide +kernel

private def box12112_4_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram133_run0 0 0 2 8 (-169281858596729) true).map Grid.toRows)
private def box12112_4_gram133_right : Option (Grid 12) := box12112_4_gram133_rightRows.map Grid.ofRows
private theorem box12112_4_gram133_right_eq : splitChild? row12112Orientation.signs box12112_4_gram133_run0 0 0 2 8 (-169281858596729) true = box12112_4_gram133_right := by decide +kernel

private def box12112_4_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram133_left.bind (run row12112Orientation.signs 29 0x63416431432143104296436561946453425343b292714251405154bab563b372b432713243107285756391724051928676837283508286528632))).map Grid.toRows)
private def box12112_4_gram134_run0 : Option (Grid 12) := box12112_4_gram134_run0Rows.map Grid.ofRows
private theorem box12112_4_gram134_run0_eq : (box12112_4_gram133_left.bind (run row12112Orientation.signs 29 0x63416431432143104296436561946453425343b292714251405154bab563b372b432713243107285756391724051928676837283508286528632)) = box12112_4_gram134_run0 := by decide +kernel

private theorem box12112_4_gram134_run : box12112_4_gram133_left.bind (run row12112Orientation.signs 29 0x63416431432143104296436561946453425343b292714251405154bab563b372b432713243107285756391724051928676837283508286528632) = box12112_4_gram134_run0 :=
  box12112_4_gram134_run0_eq

def box12112_4_gram134 : Tree 12 := .close 29 0x63416431432143104296436561946453425343b292714251405154bab563b372b432713243107285756391724051928676837283508286528632
private theorem box12112_4_gram134_checked : box12112_4_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram133_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram134_run (by decide +kernel)

private def box12112_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram133_right.bind (run row12112Orientation.signs 30 0xb1a4b432b132a132a3414310a3b5b563b372a17271324031a3b7a7b5a285b563b26343b2b3727532425154baa8b57285b873b563b263b37275327285))).map Grid.toRows)
private def box12112_4_gram135_run0 : Option (Grid 12) := box12112_4_gram135_run0Rows.map Grid.ofRows
private theorem box12112_4_gram135_run0_eq : (box12112_4_gram133_right.bind (run row12112Orientation.signs 30 0xb1a4b432b132a132a3414310a3b5b563b372a17271324031a3b7a7b5a285b563b26343b2b3727532425154baa8b57285b873b563b263b37275327285)) = box12112_4_gram135_run0 := by decide +kernel

private theorem box12112_4_gram135_run : box12112_4_gram133_right.bind (run row12112Orientation.signs 30 0xb1a4b432b132a132a3414310a3b5b563b372a17271324031a3b7a7b5a285b563b26343b2b3727532425154baa8b57285b873b563b263b37275327285) = box12112_4_gram135_run0 :=
  box12112_4_gram135_run0_eq

def box12112_4_gram135 : Tree 12 := .close 30 0xb1a4b432b132a132a3414310a3b5b563b372a17271324031a3b7a7b5a285b563b26343b2b3727532425154baa8b57285b873b563b263b37275327285
private theorem box12112_4_gram135_checked : box12112_4_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram133_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram135_run (by decide +kernel)

def box12112_4_gram133 : Tree 12 := .split 13 0x425154bab563b263b372b263b372b2635163b372506265326132 2 8 (-169281858596729) box12112_4_gram134 box12112_4_gram135
private theorem box12112_4_gram133_checked : box12112_4_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram132_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram133_run box12112_4_gram133_left_eq box12112_4_gram133_right_eq box12112_4_gram134_checked box12112_4_gram135_checked

private def box12112_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram132_right.bind (run row12112Orientation.signs 17 0x3041436554bab43243104031b26343b2b372425154bab563b2635163b37265326132))).map Grid.toRows)
private def box12112_4_gram136_run0 : Option (Grid 12) := box12112_4_gram136_run0Rows.map Grid.ofRows
private theorem box12112_4_gram136_run0_eq : (box12112_4_gram132_right.bind (run row12112Orientation.signs 17 0x3041436554bab43243104031b26343b2b372425154bab563b2635163b37265326132)) = box12112_4_gram136_run0 := by decide +kernel

private theorem box12112_4_gram136_run : box12112_4_gram132_right.bind (run row12112Orientation.signs 17 0x3041436554bab43243104031b26343b2b372425154bab563b2635163b37265326132) = box12112_4_gram136_run0 :=
  box12112_4_gram136_run0_eq

def box12112_4_gram136 : Tree 12 := .close 17 0x3041436554bab43243104031b26343b2b372425154bab563b2635163b37265326132
private theorem box12112_4_gram136_checked : box12112_4_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram132_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram136_run (by decide +kernel)

def box12112_4_gram132 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b3727285b165b263b372753272857532421072857283b263753251322130 3 6 (-1048045653849) box12112_4_gram133 box12112_4_gram136
private theorem box12112_4_gram132_checked : box12112_4_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram131_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram132_run box12112_4_gram132_left_eq box12112_4_gram132_right_eq box12112_4_gram133_checked box12112_4_gram136_checked

private def box12112_4_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram131_right.bind (run row12112Orientation.signs 32 0x61946483432186908490429692869086869064809071403180527032503284914391728391837183506386539362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_4_gram137_run0 : Option (Grid 12) := box12112_4_gram137_run0Rows.map Grid.ofRows
private theorem box12112_4_gram137_run0_eq : (box12112_4_gram131_right.bind (run row12112Orientation.signs 32 0x61946483432186908490429692869086869064809071403180527032503284914391728391837183506386539362906281528632813261325132603292712130)) = box12112_4_gram137_run0 := by decide +kernel

private theorem box12112_4_gram137_run : box12112_4_gram131_right.bind (run row12112Orientation.signs 32 0x61946483432186908490429692869086869064809071403180527032503284914391728391837183506386539362906281528632813261325132603292712130) = box12112_4_gram137_run0 :=
  box12112_4_gram137_run0_eq

def box12112_4_gram137 : Tree 12 := .close 32 0x61946483432186908490429692869086869064809071403180527032503284914391728391837183506386539362906281528632813261325132603292712130
private theorem box12112_4_gram137_checked : box12112_4_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram131_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram137_run (by decide +kernel)

def box12112_4_gram131 : Tree 12 := .split 1 0x7285 2 3 (31168712773726) box12112_4_gram132 box12112_4_gram137
private theorem box12112_4_gram131_checked : box12112_4_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram129_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram131_run box12112_4_gram131_left_eq box12112_4_gram131_right_eq box12112_4_gram132_checked box12112_4_gram137_checked

def box12112_4_gram129 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-181091730033101) box12112_4_gram130 box12112_4_gram131
private theorem box12112_4_gram129_checked : box12112_4_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram109_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram129_run box12112_4_gram129_left_eq box12112_4_gram129_right_eq box12112_4_gram130_checked box12112_4_gram131_checked

def box12112_4_gram109 : Tree 12 := .split 3 0x728386322130 3 6 (-13151546745596) box12112_4_gram110 box12112_4_gram129
private theorem box12112_4_gram109_checked : box12112_4_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram108_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram109_run box12112_4_gram109_left_eq box12112_4_gram109_right_eq box12112_4_gram110_checked box12112_4_gram129_checked

private def box12112_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram108_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_4_gram138_run0 : Option (Grid 12) := box12112_4_gram138_run0Rows.map Grid.ofRows
private theorem box12112_4_gram138_run0_eq : (box12112_4_gram108_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_4_gram138_run0 := by decide +kernel

private theorem box12112_4_gram138_run : box12112_4_gram108_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_4_gram138_run0 :=
  box12112_4_gram138_run0_eq

def box12112_4_gram138 : Tree 12 := .close 1 0x8032
private theorem box12112_4_gram138_checked : box12112_4_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram108_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram138_run (by decide +kernel)

def box12112_4_gram108 : Tree 12 := .split 0 0x0 2 3 (46583895623567) box12112_4_gram109 box12112_4_gram138
theorem box12112_4_gram108_checked : box12112_4_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram107_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram108_run box12112_4_gram108_left_eq box12112_4_gram108_right_eq box12112_4_gram109_checked box12112_4_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
