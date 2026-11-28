module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_8_gram114_run : box12112_8_gram113_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram113_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram113_left

private def box12112_8_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram113_left 0 0 2 3 (47729622753570) false).map Grid.toRows)
private def box12112_8_gram114_left : Option (Grid 12) := box12112_8_gram114_leftRows.map Grid.ofRows
private theorem box12112_8_gram114_left_eq : splitChild? row12112Orientation.signs box12112_8_gram113_left 0 0 2 3 (47729622753570) false = box12112_8_gram114_left := by decide +kernel

private def box12112_8_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram113_left 0 0 2 3 (47729622753570) true).map Grid.toRows)
private def box12112_8_gram114_right : Option (Grid 12) := box12112_8_gram114_rightRows.map Grid.ofRows
private theorem box12112_8_gram114_right_eq : splitChild? row12112Orientation.signs box12112_8_gram113_left 0 0 2 3 (47729622753570) true = box12112_8_gram114_right := by decide +kernel

private def box12112_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram114_left.bind (run row12112Orientation.signs 2 0x86322130))).map Grid.toRows)
private def box12112_8_gram115_run0 : Option (Grid 12) := box12112_8_gram115_run0Rows.map Grid.ofRows
private theorem box12112_8_gram115_run0_eq : (box12112_8_gram114_left.bind (run row12112Orientation.signs 2 0x86322130)) = box12112_8_gram115_run0 := by decide +kernel

private theorem box12112_8_gram115_run : box12112_8_gram114_left.bind (run row12112Orientation.signs 2 0x86322130) = box12112_8_gram115_run0 :=
  box12112_8_gram115_run0_eq

private def box12112_8_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram115_run0 0 0 3 6 (-11435552781389) false).map Grid.toRows)
private def box12112_8_gram115_left : Option (Grid 12) := box12112_8_gram115_leftRows.map Grid.ofRows
private theorem box12112_8_gram115_left_eq : splitChild? row12112Orientation.signs box12112_8_gram115_run0 0 0 3 6 (-11435552781389) false = box12112_8_gram115_left := by decide +kernel

private def box12112_8_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram115_run0 0 0 3 6 (-11435552781389) true).map Grid.toRows)
private def box12112_8_gram115_right : Option (Grid 12) := box12112_8_gram115_rightRows.map Grid.ofRows
private theorem box12112_8_gram115_right_eq : splitChild? row12112Orientation.signs box12112_8_gram115_run0 0 0 3 6 (-11435552781389) true = box12112_8_gram115_right := by decide +kernel

private def box12112_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram115_left.bind (run row12112Orientation.signs 5 0x75637683867386326532))).map Grid.toRows)
private def box12112_8_gram116_run0 : Option (Grid 12) := box12112_8_gram116_run0Rows.map Grid.ofRows
private theorem box12112_8_gram116_run0_eq : (box12112_8_gram115_left.bind (run row12112Orientation.signs 5 0x75637683867386326532)) = box12112_8_gram116_run0 := by decide +kernel

private theorem box12112_8_gram116_run : box12112_8_gram115_left.bind (run row12112Orientation.signs 5 0x75637683867386326532) = box12112_8_gram116_run0 :=
  box12112_8_gram116_run0_eq

private def box12112_8_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram116_run0 0 0 2 8 (-182007169120736) false).map Grid.toRows)
private def box12112_8_gram116_left : Option (Grid 12) := box12112_8_gram116_leftRows.map Grid.ofRows
private theorem box12112_8_gram116_left_eq : splitChild? row12112Orientation.signs box12112_8_gram116_run0 0 0 2 8 (-182007169120736) false = box12112_8_gram116_left := by decide +kernel

private def box12112_8_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram116_run0 0 0 2 8 (-182007169120736) true).map Grid.toRows)
private def box12112_8_gram116_right : Option (Grid 12) := box12112_8_gram116_rightRows.map Grid.ofRows
private theorem box12112_8_gram116_right_eq : splitChild? row12112Orientation.signs box12112_8_gram116_run0 0 0 2 8 (-182007169120736) true = box12112_8_gram116_right := by decide +kernel

private def box12112_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram116_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_8_gram117_run0 : Option (Grid 12) := box12112_8_gram117_run0Rows.map Grid.ofRows
private theorem box12112_8_gram117_run0_eq : (box12112_8_gram116_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_8_gram117_run0 := by decide +kernel

private theorem box12112_8_gram117_run : box12112_8_gram116_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_8_gram117_run0 :=
  box12112_8_gram117_run0_eq

def box12112_8_gram117 : Tree 12 := .close 1 0x8120
private theorem box12112_8_gram117_checked : box12112_8_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram116_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram117_run (by decide +kernel)

private def box12112_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram116_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_8_gram118_run0 : Option (Grid 12) := box12112_8_gram118_run0Rows.map Grid.ofRows
private theorem box12112_8_gram118_run0_eq : (box12112_8_gram116_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_8_gram118_run0 := by decide +kernel

private theorem box12112_8_gram118_run : box12112_8_gram116_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_8_gram118_run0 :=
  box12112_8_gram118_run0_eq

private def box12112_8_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram118_run0 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram118_left : Option (Grid 12) := box12112_8_gram118_leftRows.map Grid.ofRows
private theorem box12112_8_gram118_left_eq : splitChild? row12112Orientation.signs box12112_8_gram118_run0 0 0 2 3 (32817281340740) false = box12112_8_gram118_left := by decide +kernel

private def box12112_8_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram118_run0 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram118_right : Option (Grid 12) := box12112_8_gram118_rightRows.map Grid.ofRows
private theorem box12112_8_gram118_right_eq : splitChild? row12112Orientation.signs box12112_8_gram118_run0 0 0 2 3 (32817281340740) true = box12112_8_gram118_right := by decide +kernel

private def box12112_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram118_left.bind (run row12112Orientation.signs 3 0x728351622130))).map Grid.toRows)
private def box12112_8_gram119_run0 : Option (Grid 12) := box12112_8_gram119_run0Rows.map Grid.ofRows
private theorem box12112_8_gram119_run0_eq : (box12112_8_gram118_left.bind (run row12112Orientation.signs 3 0x728351622130)) = box12112_8_gram119_run0 := by decide +kernel

private theorem box12112_8_gram119_run : box12112_8_gram118_left.bind (run row12112Orientation.signs 3 0x728351622130) = box12112_8_gram119_run0 :=
  box12112_8_gram119_run0_eq

private def box12112_8_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram119_run0 0 0 3 6 (-23484769309228) false).map Grid.toRows)
private def box12112_8_gram119_left : Option (Grid 12) := box12112_8_gram119_leftRows.map Grid.ofRows
private theorem box12112_8_gram119_left_eq : splitChild? row12112Orientation.signs box12112_8_gram119_run0 0 0 3 6 (-23484769309228) false = box12112_8_gram119_left := by decide +kernel

private def box12112_8_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram119_run0 0 0 3 6 (-23484769309228) true).map Grid.toRows)
private def box12112_8_gram119_right : Option (Grid 12) := box12112_8_gram119_rightRows.map Grid.ofRows
private theorem box12112_8_gram119_right_eq : splitChild? row12112Orientation.signs box12112_8_gram119_run0 0 0 3 6 (-23484769309228) true = box12112_8_gram119_right := by decide +kernel

private def box12112_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram119_left.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_8_gram120_run0 : Option (Grid 12) := box12112_8_gram120_run0Rows.map Grid.ofRows
private theorem box12112_8_gram120_run0_eq : (box12112_8_gram119_left.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_8_gram120_run0 := by decide +kernel

private theorem box12112_8_gram120_run : box12112_8_gram119_left.bind (run row12112Orientation.signs 2 0x65326132) = box12112_8_gram120_run0 :=
  box12112_8_gram120_run0_eq

private def box12112_8_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram120_run0 0 0 2 8 (-170285581321249) false).map Grid.toRows)
private def box12112_8_gram120_left : Option (Grid 12) := box12112_8_gram120_leftRows.map Grid.ofRows
private theorem box12112_8_gram120_left_eq : splitChild? row12112Orientation.signs box12112_8_gram120_run0 0 0 2 8 (-170285581321249) false = box12112_8_gram120_left := by decide +kernel

private def box12112_8_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram120_run0 0 0 2 8 (-170285581321249) true).map Grid.toRows)
private def box12112_8_gram120_right : Option (Grid 12) := box12112_8_gram120_rightRows.map Grid.ofRows
private theorem box12112_8_gram120_right_eq : splitChild? row12112Orientation.signs box12112_8_gram120_run0 0 0 2 8 (-170285581321249) true = box12112_8_gram120_right := by decide +kernel

private def box12112_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram120_left.bind (run row12112Orientation.signs 32 0x9176769597834031431043989365958292714031431097837132403143987285936595827532927191767285a1947532713291767285917275326532928676837283538286528632))).map Grid.toRows)
private def box12112_8_gram121_run0 : Option (Grid 12) := box12112_8_gram121_run0Rows.map Grid.ofRows
private theorem box12112_8_gram121_run0_eq : (box12112_8_gram120_left.bind (run row12112Orientation.signs 32 0x9176769597834031431043989365958292714031431097837132403143987285936595827532927191767285a1947532713291767285917275326532928676837283538286528632)) = box12112_8_gram121_run0 := by decide +kernel

private def box12112_8_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram121_run0.bind (run row12112Orientation.signs 4 0x9176769597834031))).map Grid.toRows)
private def box12112_8_gram121_run32 : Option (Grid 12) := box12112_8_gram121_run32Rows.map Grid.ofRows
private theorem box12112_8_gram121_run32_eq : (box12112_8_gram121_run0.bind (run row12112Orientation.signs 4 0x9176769597834031)) = box12112_8_gram121_run32 := by decide +kernel

private theorem box12112_8_gram121_run : box12112_8_gram120_left.bind (run row12112Orientation.signs 36 0x9176769597834031431043989365958292714031431097837132403143987285936595827532927191767285a1947532713291767285917275326532928676837283538286528632) = box12112_8_gram121_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x9176769597834031431043989365958292714031431097837132403143987285936595827532927191767285a1947532713291767285917275326532928676837283538286528632 box12112_8_gram121_run0_eq (box12112_8_gram121_run32_eq)

private def box12112_8_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram121_run32 0 0 2 3 (25361110634325) false).map Grid.toRows)
private def box12112_8_gram121_left : Option (Grid 12) := box12112_8_gram121_leftRows.map Grid.ofRows
private theorem box12112_8_gram121_left_eq : splitChild? row12112Orientation.signs box12112_8_gram121_run32 0 0 2 3 (25361110634325) false = box12112_8_gram121_left := by decide +kernel

private def box12112_8_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram121_run32 0 0 2 3 (25361110634325) true).map Grid.toRows)
private def box12112_8_gram121_right : Option (Grid 12) := box12112_8_gram121_rightRows.map Grid.ofRows
private theorem box12112_8_gram121_right_eq : splitChild? row12112Orientation.signs box12112_8_gram121_run32 0 0 2 3 (25361110634325) true = box12112_8_gram121_right := by decide +kernel

private def box12112_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram121_left.bind (run row12112Orientation.signs 32 0x72a442a374834263a253a34274326432a251a3414231a72143214398a3b7b3767695a2857285a875936584934293748342635163216364539582b372a1727632753265324361a721431042104398619792867695a2857285936572837563b2639582538286526532713261329271403121304310))).map Grid.toRows)
private def box12112_8_gram122_run0 : Option (Grid 12) := box12112_8_gram122_run0Rows.map Grid.ofRows
private theorem box12112_8_gram122_run0_eq : (box12112_8_gram121_left.bind (run row12112Orientation.signs 32 0x72a442a374834263a253a34274326432a251a3414231a72143214398a3b7b3767695a2857285a875936584934293748342635163216364539582b372a1727632753265324361a721431042104398619792867695a2857285936572837563b2639582538286526532713261329271403121304310)) = box12112_8_gram122_run0 := by decide +kernel

private def box12112_8_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram122_run0.bind (run row12112Orientation.signs 26 0x72a442a374834263a253a34274326432a251a3414231a72143214398a3b7b3767695a2857285a875936584934293748342635163))).map Grid.toRows)
private def box12112_8_gram122_run32 : Option (Grid 12) := box12112_8_gram122_run32Rows.map Grid.ofRows
private theorem box12112_8_gram122_run32_eq : (box12112_8_gram122_run0.bind (run row12112Orientation.signs 26 0x72a442a374834263a253a34274326432a251a3414231a72143214398a3b7b3767695a2857285a875936584934293748342635163)) = box12112_8_gram122_run32 := by decide +kernel

private theorem box12112_8_gram122_run : box12112_8_gram121_left.bind (run row12112Orientation.signs 58 0x72a442a374834263a253a34274326432a251a3414231a72143214398a3b7b3767695a2857285a875936584934293748342635163216364539582b372a1727632753265324361a721431042104398619792867695a2857285936572837563b2639582538286526532713261329271403121304310) = box12112_8_gram122_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x72a442a374834263a253a34274326432a251a3414231a72143214398a3b7b3767695a2857285a875936584934293748342635163216364539582b372a1727632753265324361a721431042104398619792867695a2857285936572837563b2639582538286526532713261329271403121304310 box12112_8_gram122_run0_eq (box12112_8_gram122_run32_eq)

def box12112_8_gram122 : Tree 12 := .close 58 0x72a442a374834263a253a34274326432a251a3414231a72143214398a3b7b3767695a2857285a875936584934293748342635163216364539582b372a1727632753265324361a721431042104398619792867695a2857285936572837563b2639582538286526532713261329271403121304310
private theorem box12112_8_gram122_checked : box12112_8_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram121_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram122_run (by decide +kernel)

private def box12112_8_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram121_right.bind (run row12112Orientation.signs 6 0x986286528632653292712130))).map Grid.toRows)
private def box12112_8_gram123_run0 : Option (Grid 12) := box12112_8_gram123_run0Rows.map Grid.ofRows
private theorem box12112_8_gram123_run0_eq : (box12112_8_gram121_right.bind (run row12112Orientation.signs 6 0x986286528632653292712130)) = box12112_8_gram123_run0 := by decide +kernel

private theorem box12112_8_gram123_run : box12112_8_gram121_right.bind (run row12112Orientation.signs 6 0x986286528632653292712130) = box12112_8_gram123_run0 :=
  box12112_8_gram123_run0_eq

def box12112_8_gram123 : Tree 12 := .close 6 0x986286528632653292712130
private theorem box12112_8_gram123_checked : box12112_8_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram121_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram123_run (by decide +kernel)

def box12112_8_gram121 : Tree 12 := .split 36 0x9176769597834031431043989365958292714031431097837132403143987285936595827532927191767285a1947532713291767285917275326532928676837283538286528632 2 3 (25361110634325) box12112_8_gram122 box12112_8_gram123
private theorem box12112_8_gram121_checked : box12112_8_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram120_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram121_run box12112_8_gram121_left_eq box12112_8_gram121_right_eq box12112_8_gram122_checked box12112_8_gram123_checked

private def box12112_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram120_right.bind (run row12112Orientation.signs 6 0x713272857532a28572858652))).map Grid.toRows)
private def box12112_8_gram124_run0 : Option (Grid 12) := box12112_8_gram124_run0Rows.map Grid.ofRows
private theorem box12112_8_gram124_run0_eq : (box12112_8_gram120_right.bind (run row12112Orientation.signs 6 0x713272857532a28572858652)) = box12112_8_gram124_run0 := by decide +kernel

private theorem box12112_8_gram124_run : box12112_8_gram120_right.bind (run row12112Orientation.signs 6 0x713272857532a28572858652) = box12112_8_gram124_run0 :=
  box12112_8_gram124_run0_eq

private def box12112_8_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram124_run0 0 0 2 3 (25361110634325) false).map Grid.toRows)
private def box12112_8_gram124_left : Option (Grid 12) := box12112_8_gram124_leftRows.map Grid.ofRows
private theorem box12112_8_gram124_left_eq : splitChild? row12112Orientation.signs box12112_8_gram124_run0 0 0 2 3 (25361110634325) false = box12112_8_gram124_left := by decide +kernel

private def box12112_8_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram124_run0 0 0 2 3 (25361110634325) true).map Grid.toRows)
private def box12112_8_gram124_right : Option (Grid 12) := box12112_8_gram124_rightRows.map Grid.ofRows
private theorem box12112_8_gram124_right_eq : splitChild? row12112Orientation.signs box12112_8_gram124_run0 0 0 2 3 (25361110634325) true = box12112_8_gram124_right := by decide +kernel

private def box12112_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram124_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4a152b432b1324251431054baa2b7b563b263b163b3724031a72143989365a194b2639582b37291727132927142109286b2767683728351638632653261322130))).map Grid.toRows)
private def box12112_8_gram125_run0 : Option (Grid 12) := box12112_8_gram125_run0Rows.map Grid.ofRows
private theorem box12112_8_gram125_run0_eq : (box12112_8_gram124_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4a152b432b1324251431054baa2b7b563b263b163b3724031a72143989365a194b2639582b37291727132927142109286b2767683728351638632653261322130)) = box12112_8_gram125_run0 := by decide +kernel

private def box12112_8_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram125_run0.bind (run row12112Orientation.signs 3 0x51baa1b7b1a4))).map Grid.toRows)
private def box12112_8_gram125_run32 : Option (Grid 12) := box12112_8_gram125_run32Rows.map Grid.ofRows
private theorem box12112_8_gram125_run32_eq : (box12112_8_gram125_run0.bind (run row12112Orientation.signs 3 0x51baa1b7b1a4)) = box12112_8_gram125_run32 := by decide +kernel

private theorem box12112_8_gram125_run : box12112_8_gram124_left.bind (run row12112Orientation.signs 35 0x51baa1b7b1a4a152b432b1324251431054baa2b7b563b263b163b3724031a72143989365a194b2639582b37291727132927142109286b2767683728351638632653261322130) = box12112_8_gram125_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51baa1b7b1a4a152b432b1324251431054baa2b7b563b263b163b3724031a72143989365a194b2639582b37291727132927142109286b2767683728351638632653261322130 box12112_8_gram125_run0_eq (box12112_8_gram125_run32_eq)

def box12112_8_gram125 : Tree 12 := .close 35 0x51baa1b7b1a4a152b432b1324251431054baa2b7b563b263b163b3724031a72143989365a194b2639582b37291727132927142109286b2767683728351638632653261322130
private theorem box12112_8_gram125_checked : box12112_8_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram124_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram125_run (by decide +kernel)

private def box12112_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram124_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_8_gram126_run0 : Option (Grid 12) := box12112_8_gram126_run0Rows.map Grid.ofRows
private theorem box12112_8_gram126_run0_eq : (box12112_8_gram124_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_8_gram126_run0 := by decide +kernel

private theorem box12112_8_gram126_run : box12112_8_gram124_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_8_gram126_run0 :=
  box12112_8_gram126_run0_eq

def box12112_8_gram126 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_8_gram126_checked : box12112_8_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram124_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram126_run (by decide +kernel)

def box12112_8_gram124 : Tree 12 := .split 6 0x713272857532a28572858652 2 3 (25361110634325) box12112_8_gram125 box12112_8_gram126
private theorem box12112_8_gram124_checked : box12112_8_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram120_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram124_run box12112_8_gram124_left_eq box12112_8_gram124_right_eq box12112_8_gram125_checked box12112_8_gram126_checked

def box12112_8_gram120 : Tree 12 := .split 2 0x65326132 2 8 (-170285581321249) box12112_8_gram121 box12112_8_gram124
private theorem box12112_8_gram120_checked : box12112_8_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram119_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram120_run box12112_8_gram120_left_eq box12112_8_gram120_right_eq box12112_8_gram121_checked box12112_8_gram124_checked

private def box12112_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram119_right.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_8_gram127_run0 : Option (Grid 12) := box12112_8_gram127_run0Rows.map Grid.ofRows
private theorem box12112_8_gram127_run0_eq : (box12112_8_gram119_right.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_8_gram127_run0 := by decide +kernel

private theorem box12112_8_gram127_run : box12112_8_gram119_right.bind (run row12112Orientation.signs 2 0x65326132) = box12112_8_gram127_run0 :=
  box12112_8_gram127_run0_eq

private def box12112_8_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram127_run0 0 0 2 8 (-170285581321249) false).map Grid.toRows)
private def box12112_8_gram127_left : Option (Grid 12) := box12112_8_gram127_leftRows.map Grid.ofRows
private theorem box12112_8_gram127_left_eq : splitChild? row12112Orientation.signs box12112_8_gram127_run0 0 0 2 8 (-170285581321249) false = box12112_8_gram127_left := by decide +kernel

private def box12112_8_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram127_run0 0 0 2 8 (-170285581321249) true).map Grid.toRows)
private def box12112_8_gram127_right : Option (Grid 12) := box12112_8_gram127_rightRows.map Grid.ofRows
private theorem box12112_8_gram127_right_eq : splitChild? row12112Orientation.signs box12112_8_gram127_run0 0 0 2 8 (-170285581321249) true = box12112_8_gram127_right := by decide +kernel

private def box12112_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram127_left.bind (run row12112Orientation.signs 32 0xa285a1949183b263b372a172a8b5a2859365b863b563b2639582b3729271a8b59183b863b563b263b372b263b163b372b263b372b263b372b263b372b263b372b263b37672859365958276327532713292717285756392867683728381635163538286528632))).map Grid.toRows)
private def box12112_8_gram128_run0 : Option (Grid 12) := box12112_8_gram128_run0Rows.map Grid.ofRows
private theorem box12112_8_gram128_run0_eq : (box12112_8_gram127_left.bind (run row12112Orientation.signs 32 0xa285a1949183b263b372a172a8b5a2859365b863b563b2639582b3729271a8b59183b863b563b263b372b263b163b372b263b372b263b372b263b372b263b372b263b37672859365958276327532713292717285756392867683728381635163538286528632)) = box12112_8_gram128_run0 := by decide +kernel

private def box12112_8_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram128_run0.bind (run row12112Orientation.signs 19 0xa285a1949183b263b372a172a8b5a2859365b863b563b2639582b3729271a8b59183b863b563))).map Grid.toRows)
private def box12112_8_gram128_run32 : Option (Grid 12) := box12112_8_gram128_run32Rows.map Grid.ofRows
private theorem box12112_8_gram128_run32_eq : (box12112_8_gram128_run0.bind (run row12112Orientation.signs 19 0xa285a1949183b263b372a172a8b5a2859365b863b563b2639582b3729271a8b59183b863b563)) = box12112_8_gram128_run32 := by decide +kernel

private theorem box12112_8_gram128_run : box12112_8_gram127_left.bind (run row12112Orientation.signs 51 0xa285a1949183b263b372a172a8b5a2859365b863b563b2639582b3729271a8b59183b863b563b263b372b263b163b372b263b372b263b372b263b372b263b372b263b37672859365958276327532713292717285756392867683728381635163538286528632) = box12112_8_gram128_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xa285a1949183b263b372a172a8b5a2859365b863b563b2639582b3729271a8b59183b863b563b263b372b263b163b372b263b372b263b372b263b372b263b372b263b37672859365958276327532713292717285756392867683728381635163538286528632 box12112_8_gram128_run0_eq (box12112_8_gram128_run32_eq)

private def box12112_8_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram128_run32 0 0 2 3 (25361110634325) false).map Grid.toRows)
private def box12112_8_gram128_left : Option (Grid 12) := box12112_8_gram128_leftRows.map Grid.ofRows
private theorem box12112_8_gram128_left_eq : splitChild? row12112Orientation.signs box12112_8_gram128_run32 0 0 2 3 (25361110634325) false = box12112_8_gram128_left := by decide +kernel

private def box12112_8_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram128_run32 0 0 2 3 (25361110634325) true).map Grid.toRows)
private def box12112_8_gram128_right : Option (Grid 12) := box12112_8_gram128_rightRows.map Grid.ofRows
private theorem box12112_8_gram128_right_eq : splitChild? row12112Orientation.signs box12112_8_gram128_run32 0 0 2 3 (25361110634325) true = box12112_8_gram128_right := by decide +kernel

private def box12112_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram128_left.bind (run row12112Orientation.signs 18 0x51baa1b7b1a5a1949183b56351635382b372a1726532b1328132713261325132a7212130))).map Grid.toRows)
private def box12112_8_gram129_run0 : Option (Grid 12) := box12112_8_gram129_run0Rows.map Grid.ofRows
private theorem box12112_8_gram129_run0_eq : (box12112_8_gram128_left.bind (run row12112Orientation.signs 18 0x51baa1b7b1a5a1949183b56351635382b372a1726532b1328132713261325132a7212130)) = box12112_8_gram129_run0 := by decide +kernel

private theorem box12112_8_gram129_run : box12112_8_gram128_left.bind (run row12112Orientation.signs 18 0x51baa1b7b1a5a1949183b56351635382b372a1726532b1328132713261325132a7212130) = box12112_8_gram129_run0 :=
  box12112_8_gram129_run0_eq

def box12112_8_gram129 : Tree 12 := .close 18 0x51baa1b7b1a5a1949183b56351635382b372a1726532b1328132713261325132a7212130
private theorem box12112_8_gram129_checked : box12112_8_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram128_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram129_run (by decide +kernel)

private def box12112_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram128_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56351635382a172b132813261322130))).map Grid.toRows)
private def box12112_8_gram130_run0 : Option (Grid 12) := box12112_8_gram130_run0Rows.map Grid.ofRows
private theorem box12112_8_gram130_run0_eq : (box12112_8_gram128_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56351635382a172b132813261322130)) = box12112_8_gram130_run0 := by decide +kernel

private theorem box12112_8_gram130_run : box12112_8_gram128_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56351635382a172b132813261322130) = box12112_8_gram130_run0 :=
  box12112_8_gram130_run0_eq

def box12112_8_gram130 : Tree 12 := .close 11 0xb1a5a1949183b56351635382a172b132813261322130
private theorem box12112_8_gram130_checked : box12112_8_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram128_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram130_run (by decide +kernel)

def box12112_8_gram128 : Tree 12 := .split 51 0xa285a1949183b263b372a172a8b5a2859365b863b563b2639582b3729271a8b59183b863b563b263b372b263b163b372b263b372b263b372b263b372b263b372b263b37672859365958276327532713292717285756392867683728381635163538286528632 2 3 (25361110634325) box12112_8_gram129 box12112_8_gram130
private theorem box12112_8_gram128_checked : box12112_8_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram127_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram128_run box12112_8_gram128_left_eq box12112_8_gram128_right_eq box12112_8_gram129_checked box12112_8_gram130_checked

private def box12112_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram127_right.bind (run row12112Orientation.signs 6 0x72857532a285816350828652))).map Grid.toRows)
private def box12112_8_gram131_run0 : Option (Grid 12) := box12112_8_gram131_run0Rows.map Grid.ofRows
private theorem box12112_8_gram131_run0_eq : (box12112_8_gram127_right.bind (run row12112Orientation.signs 6 0x72857532a285816350828652)) = box12112_8_gram131_run0 := by decide +kernel

private theorem box12112_8_gram131_run : box12112_8_gram127_right.bind (run row12112Orientation.signs 6 0x72857532a285816350828652) = box12112_8_gram131_run0 :=
  box12112_8_gram131_run0_eq

private def box12112_8_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram131_run0 0 0 2 3 (25361110634325) false).map Grid.toRows)
private def box12112_8_gram131_left : Option (Grid 12) := box12112_8_gram131_leftRows.map Grid.ofRows
private theorem box12112_8_gram131_left_eq : splitChild? row12112Orientation.signs box12112_8_gram131_run0 0 0 2 3 (25361110634325) false = box12112_8_gram131_left := by decide +kernel

private def box12112_8_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram131_run0 0 0 2 3 (25361110634325) true).map Grid.toRows)
private def box12112_8_gram131_right : Option (Grid 12) := box12112_8_gram131_rightRows.map Grid.ofRows
private theorem box12112_8_gram131_right_eq : splitChild? row12112Orientation.signs box12112_8_gram131_run0 0 0 2 3 (25361110634325) true = box12112_8_gram131_right := by decide +kernel

private def box12112_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram131_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b563b372a152b432b1324251431054baa2b7b563b263b163b3724051a72154baa194b563b263b372a1729172713242109286b276768372838163516350628632653261322130))).map Grid.toRows)
private def box12112_8_gram132_run0 : Option (Grid 12) := box12112_8_gram132_run0Rows.map Grid.ofRows
private theorem box12112_8_gram132_run0_eq : (box12112_8_gram131_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b563b372a152b432b1324251431054baa2b7b563b263b163b3724051a72154baa194b563b263b372a1729172713242109286b276768372838163516350628632653261322130)) = box12112_8_gram132_run0 := by decide +kernel

private def box12112_8_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram132_run0.bind (run row12112Orientation.signs 8 0x51baa1b8a8b5b1a4b873b563b372a152))).map Grid.toRows)
private def box12112_8_gram132_run32 : Option (Grid 12) := box12112_8_gram132_run32Rows.map Grid.ofRows
private theorem box12112_8_gram132_run32_eq : (box12112_8_gram132_run0.bind (run row12112Orientation.signs 8 0x51baa1b8a8b5b1a4b873b563b372a152)) = box12112_8_gram132_run32 := by decide +kernel

private theorem box12112_8_gram132_run : box12112_8_gram131_left.bind (run row12112Orientation.signs 40 0x51baa1b8a8b5b1a4b873b563b372a152b432b1324251431054baa2b7b563b263b163b3724051a72154baa194b563b263b372a1729172713242109286b276768372838163516350628632653261322130) = box12112_8_gram132_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x51baa1b8a8b5b1a4b873b563b372a152b432b1324251431054baa2b7b563b263b163b3724051a72154baa194b563b263b372a1729172713242109286b276768372838163516350628632653261322130 box12112_8_gram132_run0_eq (box12112_8_gram132_run32_eq)

def box12112_8_gram132 : Tree 12 := .close 40 0x51baa1b8a8b5b1a4b873b563b372a152b432b1324251431054baa2b7b563b263b163b3724051a72154baa194b563b263b372a1729172713242109286b276768372838163516350628632653261322130
private theorem box12112_8_gram132_checked : box12112_8_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram131_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram132_run (by decide +kernel)

private def box12112_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram131_right.bind (run row12112Orientation.signs 21 0x916464916481619791838692936276328491927181969286728391839362863281327132613292712130))).map Grid.toRows)
private def box12112_8_gram133_run0 : Option (Grid 12) := box12112_8_gram133_run0Rows.map Grid.ofRows
private theorem box12112_8_gram133_run0_eq : (box12112_8_gram131_right.bind (run row12112Orientation.signs 21 0x916464916481619791838692936276328491927181969286728391839362863281327132613292712130)) = box12112_8_gram133_run0 := by decide +kernel

private theorem box12112_8_gram133_run : box12112_8_gram131_right.bind (run row12112Orientation.signs 21 0x916464916481619791838692936276328491927181969286728391839362863281327132613292712130) = box12112_8_gram133_run0 :=
  box12112_8_gram133_run0_eq

def box12112_8_gram133 : Tree 12 := .close 21 0x916464916481619791838692936276328491927181969286728391839362863281327132613292712130
private theorem box12112_8_gram133_checked : box12112_8_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram131_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram133_run (by decide +kernel)

def box12112_8_gram131 : Tree 12 := .split 6 0x72857532a285816350828652 2 3 (25361110634325) box12112_8_gram132 box12112_8_gram133
private theorem box12112_8_gram131_checked : box12112_8_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram127_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram131_run box12112_8_gram131_left_eq box12112_8_gram131_right_eq box12112_8_gram132_checked box12112_8_gram133_checked

def box12112_8_gram127 : Tree 12 := .split 2 0x65326132 2 8 (-170285581321249) box12112_8_gram128 box12112_8_gram131
private theorem box12112_8_gram127_checked : box12112_8_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram119_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram127_run box12112_8_gram127_left_eq box12112_8_gram127_right_eq box12112_8_gram128_checked box12112_8_gram131_checked

def box12112_8_gram119 : Tree 12 := .split 3 0x728351622130 3 6 (-23484769309228) box12112_8_gram120 box12112_8_gram127
private theorem box12112_8_gram119_checked : box12112_8_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram118_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram119_run box12112_8_gram119_left_eq box12112_8_gram119_right_eq box12112_8_gram120_checked box12112_8_gram127_checked

private def box12112_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram118_right.bind (run row12112Orientation.signs 21 0x631061988196918386739362815251327691619892868193918393625162863281326132603292712130))).map Grid.toRows)
private def box12112_8_gram134_run0 : Option (Grid 12) := box12112_8_gram134_run0Rows.map Grid.ofRows
private theorem box12112_8_gram134_run0_eq : (box12112_8_gram118_right.bind (run row12112Orientation.signs 21 0x631061988196918386739362815251327691619892868193918393625162863281326132603292712130)) = box12112_8_gram134_run0 := by decide +kernel

private theorem box12112_8_gram134_run : box12112_8_gram118_right.bind (run row12112Orientation.signs 21 0x631061988196918386739362815251327691619892868193918393625162863281326132603292712130) = box12112_8_gram134_run0 :=
  box12112_8_gram134_run0_eq

def box12112_8_gram134 : Tree 12 := .close 21 0x631061988196918386739362815251327691619892868193918393625162863281326132603292712130
private theorem box12112_8_gram134_checked : box12112_8_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram118_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram134_run (by decide +kernel)

def box12112_8_gram118 : Tree 12 := .split 1 0x7285 2 3 (32817281340740) box12112_8_gram119 box12112_8_gram134
private theorem box12112_8_gram118_checked : box12112_8_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram116_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram118_run box12112_8_gram118_left_eq box12112_8_gram118_right_eq box12112_8_gram119_checked box12112_8_gram134_checked

def box12112_8_gram116 : Tree 12 := .split 5 0x75637683867386326532 2 8 (-182007169120736) box12112_8_gram117 box12112_8_gram118
private theorem box12112_8_gram116_checked : box12112_8_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram115_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram116_run box12112_8_gram116_left_eq box12112_8_gram116_right_eq box12112_8_gram117_checked box12112_8_gram118_checked

private def box12112_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram115_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_8_gram135_run0 : Option (Grid 12) := box12112_8_gram135_run0Rows.map Grid.ofRows
private theorem box12112_8_gram135_run0_eq : (box12112_8_gram115_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_8_gram135_run0 := by decide +kernel

private theorem box12112_8_gram135_run : box12112_8_gram115_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_8_gram135_run0 :=
  box12112_8_gram135_run0_eq

private def box12112_8_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram135_run0 0 0 2 8 (-182007169120736) false).map Grid.toRows)
private def box12112_8_gram135_left : Option (Grid 12) := box12112_8_gram135_leftRows.map Grid.ofRows
private theorem box12112_8_gram135_left_eq : splitChild? row12112Orientation.signs box12112_8_gram135_run0 0 0 2 8 (-182007169120736) false = box12112_8_gram135_left := by decide +kernel

private def box12112_8_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram135_run0 0 0 2 8 (-182007169120736) true).map Grid.toRows)
private def box12112_8_gram135_right : Option (Grid 12) := box12112_8_gram135_rightRows.map Grid.ofRows
private theorem box12112_8_gram135_right_eq : splitChild? row12112Orientation.signs box12112_8_gram135_run0 0 0 2 8 (-182007169120736) true = box12112_8_gram135_right := by decide +kernel

private def box12112_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram135_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_8_gram136_run0 : Option (Grid 12) := box12112_8_gram136_run0Rows.map Grid.ofRows
private theorem box12112_8_gram136_run0_eq : (box12112_8_gram135_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_8_gram136_run0 := by decide +kernel

private theorem box12112_8_gram136_run : box12112_8_gram135_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_8_gram136_run0 :=
  box12112_8_gram136_run0_eq

def box12112_8_gram136 : Tree 12 := .close 1 0x8120
private theorem box12112_8_gram136_checked : box12112_8_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram135_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram136_run (by decide +kernel)

private def box12112_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram135_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_8_gram137_run0 : Option (Grid 12) := box12112_8_gram137_run0Rows.map Grid.ofRows
private theorem box12112_8_gram137_run0_eq : (box12112_8_gram135_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_8_gram137_run0 := by decide +kernel

private theorem box12112_8_gram137_run : box12112_8_gram135_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_8_gram137_run0 :=
  box12112_8_gram137_run0_eq

private def box12112_8_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram137_run0 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram137_left : Option (Grid 12) := box12112_8_gram137_leftRows.map Grid.ofRows
private theorem box12112_8_gram137_left_eq : splitChild? row12112Orientation.signs box12112_8_gram137_run0 0 0 2 3 (32817281340740) false = box12112_8_gram137_left := by decide +kernel

private def box12112_8_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram137_run0 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram137_right : Option (Grid 12) := box12112_8_gram137_rightRows.map Grid.ofRows
private theorem box12112_8_gram137_right_eq : splitChild? row12112Orientation.signs box12112_8_gram137_run0 0 0 2 3 (32817281340740) true = box12112_8_gram137_right := by decide +kernel

private def box12112_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram137_left.bind (run row12112Orientation.signs 9 0x753272857532728575324210728351322130))).map Grid.toRows)
private def box12112_8_gram138_run0 : Option (Grid 12) := box12112_8_gram138_run0Rows.map Grid.ofRows
private theorem box12112_8_gram138_run0_eq : (box12112_8_gram137_left.bind (run row12112Orientation.signs 9 0x753272857532728575324210728351322130)) = box12112_8_gram138_run0 := by decide +kernel

private theorem box12112_8_gram138_run : box12112_8_gram137_left.bind (run row12112Orientation.signs 9 0x753272857532728575324210728351322130) = box12112_8_gram138_run0 :=
  box12112_8_gram138_run0_eq

private def box12112_8_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram138_run0 0 0 3 6 (613663746450) false).map Grid.toRows)
private def box12112_8_gram138_left : Option (Grid 12) := box12112_8_gram138_leftRows.map Grid.ofRows
private theorem box12112_8_gram138_left_eq : splitChild? row12112Orientation.signs box12112_8_gram138_run0 0 0 3 6 (613663746450) false = box12112_8_gram138_left := by decide +kernel

private def box12112_8_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram138_run0 0 0 3 6 (613663746450) true).map Grid.toRows)
private def box12112_8_gram138_right : Option (Grid 12) := box12112_8_gram138_rightRows.map Grid.ofRows
private theorem box12112_8_gram138_right_eq : splitChild? row12112Orientation.signs box12112_8_gram138_run0 0 0 3 6 (613663746450) true = box12112_8_gram138_right := by decide +kernel

private def box12112_8_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram138_left.bind (run row12112Orientation.signs 3 0x516365326132))).map Grid.toRows)
private def box12112_8_gram139_run0 : Option (Grid 12) := box12112_8_gram139_run0Rows.map Grid.ofRows
private theorem box12112_8_gram139_run0_eq : (box12112_8_gram138_left.bind (run row12112Orientation.signs 3 0x516365326132)) = box12112_8_gram139_run0 := by decide +kernel

private theorem box12112_8_gram139_run : box12112_8_gram138_left.bind (run row12112Orientation.signs 3 0x516365326132) = box12112_8_gram139_run0 :=
  box12112_8_gram139_run0_eq

private def box12112_8_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram139_run0 0 0 2 8 (-170285581321249) false).map Grid.toRows)
private def box12112_8_gram139_left : Option (Grid 12) := box12112_8_gram139_leftRows.map Grid.ofRows
private theorem box12112_8_gram139_left_eq : splitChild? row12112Orientation.signs box12112_8_gram139_run0 0 0 2 8 (-170285581321249) false = box12112_8_gram139_left := by decide +kernel

private def box12112_8_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram139_run0 0 0 2 8 (-170285581321249) true).map Grid.toRows)
private def box12112_8_gram139_right : Option (Grid 12) := box12112_8_gram139_rightRows.map Grid.ofRows
private theorem box12112_8_gram139_right_eq : splitChild? row12112Orientation.signs box12112_8_gram139_run0 0 0 2 8 (-170285581321249) true = box12112_8_gram139_right := by decide +kernel

private def box12112_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram139_left.bind (run row12112Orientation.signs 32 0x91747483918374b243b2b43274324231431084964296936543656453958242514051431054bab432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b3727132928672857563b263516350638653b38776837283b8638163538250828632))).map Grid.toRows)
private def box12112_8_gram140_run0 : Option (Grid 12) := box12112_8_gram140_run0Rows.map Grid.ofRows
private theorem box12112_8_gram140_run0_eq : (box12112_8_gram139_left.bind (run row12112Orientation.signs 32 0x91747483918374b243b2b43274324231431084964296936543656453958242514051431054bab432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b3727132928672857563b263516350638653b38776837283b8638163538250828632)) = box12112_8_gram140_run0 := by decide +kernel

private def box12112_8_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram140_run0.bind (run row12112Orientation.signs 21 0x91747483918374b243b2b43274324231431084964296936543656453958242514051431054bab4329271))).map Grid.toRows)
private def box12112_8_gram140_run32 : Option (Grid 12) := box12112_8_gram140_run32Rows.map Grid.ofRows
private theorem box12112_8_gram140_run32_eq : (box12112_8_gram140_run0.bind (run row12112Orientation.signs 21 0x91747483918374b243b2b43274324231431084964296936543656453958242514051431054bab4329271)) = box12112_8_gram140_run32 := by decide +kernel

private theorem box12112_8_gram140_run : box12112_8_gram139_left.bind (run row12112Orientation.signs 53 0x91747483918374b243b2b43274324231431084964296936543656453958242514051431054bab432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b3727132928672857563b263516350638653b38776837283b8638163538250828632) = box12112_8_gram140_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x91747483918374b243b2b43274324231431084964296936543656453958242514051431054bab432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b3727132928672857563b263516350638653b38776837283b8638163538250828632 box12112_8_gram140_run0_eq (box12112_8_gram140_run32_eq)

def box12112_8_gram140 : Tree 12 := .close 53 0x91747483918374b243b2b43274324231431084964296936543656453958242514051431054bab432927142514051431054bab563b263b372405154bab563b263b372b263b372b263b3727132928672857563b263516350638653b38776837283b8638163538250828632
private theorem box12112_8_gram140_checked : box12112_8_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram139_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram140_run (by decide +kernel)

private def box12112_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram139_right.bind (run row12112Orientation.signs 23 0x54baa8b5b563b263b372b832405154bab563b263b372b263b372b263b372b263b3727285b165b263753272855082))).map Grid.toRows)
private def box12112_8_gram141_run0 : Option (Grid 12) := box12112_8_gram141_run0Rows.map Grid.ofRows
private theorem box12112_8_gram141_run0_eq : (box12112_8_gram139_right.bind (run row12112Orientation.signs 23 0x54baa8b5b563b263b372b832405154bab563b263b372b263b372b263b372b263b3727285b165b263753272855082)) = box12112_8_gram141_run0 := by decide +kernel

private theorem box12112_8_gram141_run : box12112_8_gram139_right.bind (run row12112Orientation.signs 23 0x54baa8b5b563b263b372b832405154bab563b263b372b263b372b263b372b263b3727285b165b263753272855082) = box12112_8_gram141_run0 :=
  box12112_8_gram141_run0_eq

private def box12112_8_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram141_run0 0 0 2 3 (25361110634325) false).map Grid.toRows)
private def box12112_8_gram141_left : Option (Grid 12) := box12112_8_gram141_leftRows.map Grid.ofRows
private theorem box12112_8_gram141_left_eq : splitChild? row12112Orientation.signs box12112_8_gram141_run0 0 0 2 3 (25361110634325) false = box12112_8_gram141_left := by decide +kernel

private def box12112_8_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram141_run0 0 0 2 3 (25361110634325) true).map Grid.toRows)
private def box12112_8_gram141_right : Option (Grid 12) := box12112_8_gram141_rightRows.map Grid.ofRows
private theorem box12112_8_gram141_right_eq : splitChild? row12112Orientation.signs box12112_8_gram141_run0 0 0 2 3 (25361110634325) true = box12112_8_gram141_right := by decide +kernel

private def box12112_8_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram141_left.bind (run row12112Orientation.signs 26 0x31b6b1a4b372a172b432b132713242514310421054baa7b5a2857283b563b2635163b37275326532b43261324251405121304310))).map Grid.toRows)
private def box12112_8_gram142_run0 : Option (Grid 12) := box12112_8_gram142_run0Rows.map Grid.ofRows
private theorem box12112_8_gram142_run0_eq : (box12112_8_gram141_left.bind (run row12112Orientation.signs 26 0x31b6b1a4b372a172b432b132713242514310421054baa7b5a2857283b563b2635163b37275326532b43261324251405121304310)) = box12112_8_gram142_run0 := by decide +kernel

private theorem box12112_8_gram142_run : box12112_8_gram141_left.bind (run row12112Orientation.signs 26 0x31b6b1a4b372a172b432b132713242514310421054baa7b5a2857283b563b2635163b37275326532b43261324251405121304310) = box12112_8_gram142_run0 :=
  box12112_8_gram142_run0_eq

def box12112_8_gram142 : Tree 12 := .close 26 0x31b6b1a4b372a172b432b132713242514310421054baa7b5a2857283b563b2635163b37275326532b43261324251405121304310
private theorem box12112_8_gram142_checked : box12112_8_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram142_run (by decide +kernel)

private def box12112_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram141_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b132713251322130))).map Grid.toRows)
private def box12112_8_gram143_run0 : Option (Grid 12) := box12112_8_gram143_run0Rows.map Grid.ofRows
private theorem box12112_8_gram143_run0_eq : (box12112_8_gram141_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b132713251322130)) = box12112_8_gram143_run0 := by decide +kernel

private theorem box12112_8_gram143_run : box12112_8_gram141_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b132713251322130) = box12112_8_gram143_run0 :=
  box12112_8_gram143_run0_eq

def box12112_8_gram143 : Tree 12 := .close 7 0xb1a5a1949172b132713251322130
private theorem box12112_8_gram143_checked : box12112_8_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram141_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram143_run (by decide +kernel)

def box12112_8_gram141 : Tree 12 := .split 23 0x54baa8b5b563b263b372b832405154bab563b263b372b263b372b263b372b263b3727285b165b263753272855082 2 3 (25361110634325) box12112_8_gram142 box12112_8_gram143
private theorem box12112_8_gram141_checked : box12112_8_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram139_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram141_run box12112_8_gram141_left_eq box12112_8_gram141_right_eq box12112_8_gram142_checked box12112_8_gram143_checked

def box12112_8_gram139 : Tree 12 := .split 3 0x516365326132 2 8 (-170285581321249) box12112_8_gram140 box12112_8_gram141
private theorem box12112_8_gram139_checked : box12112_8_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram138_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram139_run box12112_8_gram139_left_eq box12112_8_gram139_right_eq box12112_8_gram140_checked box12112_8_gram141_checked

private def box12112_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram138_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b163b372b263b372b263516365326132))).map Grid.toRows)
private def box12112_8_gram144_run0 : Option (Grid 12) := box12112_8_gram144_run0Rows.map Grid.ofRows
private theorem box12112_8_gram144_run0_eq : (box12112_8_gram138_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b163b372b263b372b263516365326132)) = box12112_8_gram144_run0 := by decide +kernel

private theorem box12112_8_gram144_run : box12112_8_gram138_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b163b372b263b372b263516365326132) = box12112_8_gram144_run0 :=
  box12112_8_gram144_run0_eq

private def box12112_8_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram144_run0 0 0 2 8 (-170285581321249) false).map Grid.toRows)
private def box12112_8_gram144_left : Option (Grid 12) := box12112_8_gram144_leftRows.map Grid.ofRows
private theorem box12112_8_gram144_left_eq : splitChild? row12112Orientation.signs box12112_8_gram144_run0 0 0 2 8 (-170285581321249) false = box12112_8_gram144_left := by decide +kernel

private def box12112_8_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram144_run0 0 0 2 8 (-170285581321249) true).map Grid.toRows)
private def box12112_8_gram144_right : Option (Grid 12) := box12112_8_gram144_rightRows.map Grid.ofRows
private theorem box12112_8_gram144_right_eq : splitChild? row12112Orientation.signs box12112_8_gram144_run0 0 0 2 8 (-170285581321249) true = box12112_8_gram144_right := by decide +kernel

private def box12112_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram144_left.bind (run row12112Orientation.signs 32 0x51bab1a4b563b372a1726532b432b13271324251431054bab263a7b2b372b43242514051431054baa7b5a2857285b5637563b26351635063b3727632405154baa8b572857283b56353825082b372b832))).map Grid.toRows)
private def box12112_8_gram145_run0 : Option (Grid 12) := box12112_8_gram145_run0Rows.map Grid.ofRows
private theorem box12112_8_gram145_run0_eq : (box12112_8_gram144_left.bind (run row12112Orientation.signs 32 0x51bab1a4b563b372a1726532b432b13271324251431054bab263a7b2b372b43242514051431054baa7b5a2857285b5637563b26351635063b3727632405154baa8b572857283b56353825082b372b832)) = box12112_8_gram145_run0 := by decide +kernel

private def box12112_8_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram145_run0.bind (run row12112Orientation.signs 8 0x51bab1a4b563b372a1726532b432b132))).map Grid.toRows)
private def box12112_8_gram145_run32 : Option (Grid 12) := box12112_8_gram145_run32Rows.map Grid.ofRows
private theorem box12112_8_gram145_run32_eq : (box12112_8_gram145_run0.bind (run row12112Orientation.signs 8 0x51bab1a4b563b372a1726532b432b132)) = box12112_8_gram145_run32 := by decide +kernel

private theorem box12112_8_gram145_run : box12112_8_gram144_left.bind (run row12112Orientation.signs 40 0x51bab1a4b563b372a1726532b432b13271324251431054bab263a7b2b372b43242514051431054baa7b5a2857285b5637563b26351635063b3727632405154baa8b572857283b56353825082b372b832) = box12112_8_gram145_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x51bab1a4b563b372a1726532b432b13271324251431054bab263a7b2b372b43242514051431054baa7b5a2857285b5637563b26351635063b3727632405154baa8b572857283b56353825082b372b832 box12112_8_gram145_run0_eq (box12112_8_gram145_run32_eq)

def box12112_8_gram145 : Tree 12 := .close 40 0x51bab1a4b563b372a1726532b432b13271324251431054bab263a7b2b372b43242514051431054baa7b5a2857285b5637563b26351635063b3727632405154baa8b572857283b56353825082b372b832
private theorem box12112_8_gram145_checked : box12112_8_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram144_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram145_run (by decide +kernel)

private def box12112_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram144_right.bind (run row12112Orientation.signs 29 0xb1a4b432b132a132a34143104031a3b5b56343b2b372a172425154baa3b7a7b5a2857285b563b263b37275327132a8b57285b873b563b263b372))).map Grid.toRows)
private def box12112_8_gram146_run0 : Option (Grid 12) := box12112_8_gram146_run0Rows.map Grid.ofRows
private theorem box12112_8_gram146_run0_eq : (box12112_8_gram144_right.bind (run row12112Orientation.signs 29 0xb1a4b432b132a132a34143104031a3b5b56343b2b372a172425154baa3b7a7b5a2857285b563b263b37275327132a8b57285b873b563b263b372)) = box12112_8_gram146_run0 := by decide +kernel

private theorem box12112_8_gram146_run : box12112_8_gram144_right.bind (run row12112Orientation.signs 29 0xb1a4b432b132a132a34143104031a3b5b56343b2b372a172425154baa3b7a7b5a2857285b563b263b37275327132a8b57285b873b563b263b372) = box12112_8_gram146_run0 :=
  box12112_8_gram146_run0_eq

def box12112_8_gram146 : Tree 12 := .close 29 0xb1a4b432b132a132a34143104031a3b5b56343b2b372a172425154baa3b7a7b5a2857285b563b263b37275327132a8b57285b873b563b263b372
private theorem box12112_8_gram146_checked : box12112_8_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram144_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram146_run (by decide +kernel)

def box12112_8_gram144 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b163b372b263b372b263516365326132 2 8 (-170285581321249) box12112_8_gram145 box12112_8_gram146
private theorem box12112_8_gram144_checked : box12112_8_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram138_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram144_run box12112_8_gram144_left_eq box12112_8_gram144_right_eq box12112_8_gram145_checked box12112_8_gram146_checked

def box12112_8_gram138 : Tree 12 := .split 9 0x753272857532728575324210728351322130 3 6 (613663746450) box12112_8_gram139 box12112_8_gram144
private theorem box12112_8_gram138_checked : box12112_8_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram137_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram138_run box12112_8_gram138_left_eq box12112_8_gram138_right_eq box12112_8_gram139_checked box12112_8_gram144_checked

private def box12112_8_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram137_right.bind (run row12112Orientation.signs 32 0x864186908490648061988196908661948690648040819071403180527032503284914391728572839183718375635063865393629062815286326532813261325132603292712130))).map Grid.toRows)
private def box12112_8_gram147_run0 : Option (Grid 12) := box12112_8_gram147_run0Rows.map Grid.ofRows
private theorem box12112_8_gram147_run0_eq : (box12112_8_gram137_right.bind (run row12112Orientation.signs 32 0x864186908490648061988196908661948690648040819071403180527032503284914391728572839183718375635063865393629062815286326532813261325132603292712130)) = box12112_8_gram147_run0 := by decide +kernel

private def box12112_8_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram147_run0.bind (run row12112Orientation.signs 4 0x8641869084906480))).map Grid.toRows)
private def box12112_8_gram147_run32 : Option (Grid 12) := box12112_8_gram147_run32Rows.map Grid.ofRows
private theorem box12112_8_gram147_run32_eq : (box12112_8_gram147_run0.bind (run row12112Orientation.signs 4 0x8641869084906480)) = box12112_8_gram147_run32 := by decide +kernel

private theorem box12112_8_gram147_run : box12112_8_gram137_right.bind (run row12112Orientation.signs 36 0x864186908490648061988196908661948690648040819071403180527032503284914391728572839183718375635063865393629062815286326532813261325132603292712130) = box12112_8_gram147_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x864186908490648061988196908661948690648040819071403180527032503284914391728572839183718375635063865393629062815286326532813261325132603292712130 box12112_8_gram147_run0_eq (box12112_8_gram147_run32_eq)

def box12112_8_gram147 : Tree 12 := .close 36 0x864186908490648061988196908661948690648040819071403180527032503284914391728572839183718375635063865393629062815286326532813261325132603292712130
private theorem box12112_8_gram147_checked : box12112_8_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram137_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram147_run (by decide +kernel)

def box12112_8_gram137 : Tree 12 := .split 1 0x7285 2 3 (32817281340740) box12112_8_gram138 box12112_8_gram147
private theorem box12112_8_gram137_checked : box12112_8_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram135_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram137_run box12112_8_gram137_left_eq box12112_8_gram137_right_eq box12112_8_gram138_checked box12112_8_gram147_checked

def box12112_8_gram135 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-182007169120736) box12112_8_gram136 box12112_8_gram137
private theorem box12112_8_gram135_checked : box12112_8_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram115_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram135_run box12112_8_gram135_left_eq box12112_8_gram135_right_eq box12112_8_gram136_checked box12112_8_gram137_checked

def box12112_8_gram115 : Tree 12 := .split 2 0x86322130 3 6 (-11435552781389) box12112_8_gram116 box12112_8_gram135
private theorem box12112_8_gram115_checked : box12112_8_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram114_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram115_run box12112_8_gram115_left_eq box12112_8_gram115_right_eq box12112_8_gram116_checked box12112_8_gram135_checked

private def box12112_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram114_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_8_gram148_run0 : Option (Grid 12) := box12112_8_gram148_run0Rows.map Grid.ofRows
private theorem box12112_8_gram148_run0_eq : (box12112_8_gram114_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_8_gram148_run0 := by decide +kernel

private theorem box12112_8_gram148_run : box12112_8_gram114_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_8_gram148_run0 :=
  box12112_8_gram148_run0_eq

def box12112_8_gram148 : Tree 12 := .close 1 0x8032
private theorem box12112_8_gram148_checked : box12112_8_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram114_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram148_run (by decide +kernel)

def box12112_8_gram114 : Tree 12 := .split 0 0x0 2 3 (47729622753570) box12112_8_gram115 box12112_8_gram148
theorem box12112_8_gram114_checked : box12112_8_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram113_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram114_run box12112_8_gram114_left_eq box12112_8_gram114_right_eq box12112_8_gram115_checked box12112_8_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
