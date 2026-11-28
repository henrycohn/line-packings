module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_14_gram69_run : box12112_14_gram68_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram68_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram68_left

private def box12112_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram68_left 0 0 2 3 (47725595521405) false).map Grid.toRows)
private def box12112_14_gram69_left : Option (Grid 12) := box12112_14_gram69_leftRows.map Grid.ofRows
private theorem box12112_14_gram69_left_eq : splitChild? row12112Orientation.signs box12112_14_gram68_left 0 0 2 3 (47725595521405) false = box12112_14_gram69_left := by decide +kernel

private def box12112_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram68_left 0 0 2 3 (47725595521405) true).map Grid.toRows)
private def box12112_14_gram69_right : Option (Grid 12) := box12112_14_gram69_rightRows.map Grid.ofRows
private theorem box12112_14_gram69_right_eq : splitChild? row12112Orientation.signs box12112_14_gram68_left 0 0 2 3 (47725595521405) true = box12112_14_gram69_right := by decide +kernel

private def box12112_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram69_left.bind (run row12112Orientation.signs 5 0x76837283863260322130))).map Grid.toRows)
private def box12112_14_gram70_run0 : Option (Grid 12) := box12112_14_gram70_run0Rows.map Grid.ofRows
private theorem box12112_14_gram70_run0_eq : (box12112_14_gram69_left.bind (run row12112Orientation.signs 5 0x76837283863260322130)) = box12112_14_gram70_run0 := by decide +kernel

private theorem box12112_14_gram70_run : box12112_14_gram69_left.bind (run row12112Orientation.signs 5 0x76837283863260322130) = box12112_14_gram70_run0 :=
  box12112_14_gram70_run0_eq

private def box12112_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram70_run0 0 0 3 6 (-56688963394325) false).map Grid.toRows)
private def box12112_14_gram70_left : Option (Grid 12) := box12112_14_gram70_leftRows.map Grid.ofRows
private theorem box12112_14_gram70_left_eq : splitChild? row12112Orientation.signs box12112_14_gram70_run0 0 0 3 6 (-56688963394325) false = box12112_14_gram70_left := by decide +kernel

private def box12112_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram70_run0 0 0 3 6 (-56688963394325) true).map Grid.toRows)
private def box12112_14_gram70_right : Option (Grid 12) := box12112_14_gram70_rightRows.map Grid.ofRows
private theorem box12112_14_gram70_right_eq : splitChild? row12112Orientation.signs box12112_14_gram70_run0 0 0 3 6 (-56688963394325) true = box12112_14_gram70_right := by decide +kernel

private def box12112_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram70_left.bind (run row12112Orientation.signs 32 0x63989276936576838673958291729271639886736398927686738273726363988673639876838673639886736398867363988673639893659586867386326532))).map Grid.toRows)
private def box12112_14_gram71_run0 : Option (Grid 12) := box12112_14_gram71_run0Rows.map Grid.ofRows
private theorem box12112_14_gram71_run0_eq : (box12112_14_gram70_left.bind (run row12112Orientation.signs 32 0x63989276936576838673958291729271639886736398927686738273726363988673639876838673639886736398867363988673639893659586867386326532)) = box12112_14_gram71_run0 := by decide +kernel

private theorem box12112_14_gram71_run : box12112_14_gram70_left.bind (run row12112Orientation.signs 32 0x63989276936576838673958291729271639886736398927686738273726363988673639876838673639886736398867363988673639893659586867386326532) = box12112_14_gram71_run0 :=
  box12112_14_gram71_run0_eq

private def box12112_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram71_run0 0 0 2 8 (-177890393606080) false).map Grid.toRows)
private def box12112_14_gram71_left : Option (Grid 12) := box12112_14_gram71_leftRows.map Grid.ofRows
private theorem box12112_14_gram71_left_eq : splitChild? row12112Orientation.signs box12112_14_gram71_run0 0 0 2 8 (-177890393606080) false = box12112_14_gram71_left := by decide +kernel

private def box12112_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram71_run0 0 0 2 8 (-177890393606080) true).map Grid.toRows)
private def box12112_14_gram71_right : Option (Grid 12) := box12112_14_gram71_rightRows.map Grid.ofRows
private theorem box12112_14_gram71_right_eq : splitChild? row12112Orientation.signs box12112_14_gram71_run0 0 0 2 8 (-177890393606080) true = box12112_14_gram71_right := by decide +kernel

private def box12112_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram71_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_14_gram72_run0 : Option (Grid 12) := box12112_14_gram72_run0Rows.map Grid.ofRows
private theorem box12112_14_gram72_run0_eq : (box12112_14_gram71_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_14_gram72_run0 := by decide +kernel

private theorem box12112_14_gram72_run : box12112_14_gram71_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_14_gram72_run0 :=
  box12112_14_gram72_run0_eq

def box12112_14_gram72 : Tree 12 := .close 1 0x8120
private theorem box12112_14_gram72_checked : box12112_14_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram72_run (by decide +kernel)

private def box12112_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram71_right.bind (run row12112Orientation.signs 17 0x92656593956365829271213053963296927693656593768386737263958265829271))).map Grid.toRows)
private def box12112_14_gram73_run0 : Option (Grid 12) := box12112_14_gram73_run0Rows.map Grid.ofRows
private theorem box12112_14_gram73_run0_eq : (box12112_14_gram71_right.bind (run row12112Orientation.signs 17 0x92656593956365829271213053963296927693656593768386737263958265829271)) = box12112_14_gram73_run0 := by decide +kernel

private theorem box12112_14_gram73_run : box12112_14_gram71_right.bind (run row12112Orientation.signs 17 0x92656593956365829271213053963296927693656593768386737263958265829271) = box12112_14_gram73_run0 :=
  box12112_14_gram73_run0_eq

def box12112_14_gram73 : Tree 12 := .close 17 0x92656593956365829271213053963296927693656593768386737263958265829271
private theorem box12112_14_gram73_checked : box12112_14_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram73_run (by decide +kernel)

def box12112_14_gram71 : Tree 12 := .split 32 0x63989276936576838673958291729271639886736398927686738273726363988673639876838673639886736398867363988673639893659586867386326532 2 8 (-177890393606080) box12112_14_gram72 box12112_14_gram73
private theorem box12112_14_gram71_checked : box12112_14_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram71_run box12112_14_gram71_left_eq box12112_14_gram71_right_eq box12112_14_gram72_checked box12112_14_gram73_checked

private def box12112_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram70_right.bind (run row12112Orientation.signs 4 0x7563726365326130))).map Grid.toRows)
private def box12112_14_gram74_run0 : Option (Grid 12) := box12112_14_gram74_run0Rows.map Grid.ofRows
private theorem box12112_14_gram74_run0_eq : (box12112_14_gram70_right.bind (run row12112Orientation.signs 4 0x7563726365326130)) = box12112_14_gram74_run0 := by decide +kernel

private theorem box12112_14_gram74_run : box12112_14_gram70_right.bind (run row12112Orientation.signs 4 0x7563726365326130) = box12112_14_gram74_run0 :=
  box12112_14_gram74_run0_eq

private def box12112_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram74_run0 0 0 2 8 (-182677052866540) false).map Grid.toRows)
private def box12112_14_gram74_left : Option (Grid 12) := box12112_14_gram74_leftRows.map Grid.ofRows
private theorem box12112_14_gram74_left_eq : splitChild? row12112Orientation.signs box12112_14_gram74_run0 0 0 2 8 (-182677052866540) false = box12112_14_gram74_left := by decide +kernel

private def box12112_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram74_run0 0 0 2 8 (-182677052866540) true).map Grid.toRows)
private def box12112_14_gram74_right : Option (Grid 12) := box12112_14_gram74_rightRows.map Grid.ofRows
private theorem box12112_14_gram74_right_eq : splitChild? row12112Orientation.signs box12112_14_gram74_run0 0 0 2 8 (-182677052866540) true = box12112_14_gram74_right := by decide +kernel

private def box12112_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram74_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_14_gram75_run0 : Option (Grid 12) := box12112_14_gram75_run0Rows.map Grid.ofRows
private theorem box12112_14_gram75_run0_eq : (box12112_14_gram74_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_14_gram75_run0 := by decide +kernel

private theorem box12112_14_gram75_run : box12112_14_gram74_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_14_gram75_run0 :=
  box12112_14_gram75_run0_eq

def box12112_14_gram75 : Tree 12 := .close 1 0x8120
private theorem box12112_14_gram75_checked : box12112_14_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram75_run (by decide +kernel)

private theorem box12112_14_gram76_run : box12112_14_gram74_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram74_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram74_right

private def box12112_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram74_right 0 0 2 3 (34436098497092) false).map Grid.toRows)
private def box12112_14_gram76_left : Option (Grid 12) := box12112_14_gram76_leftRows.map Grid.ofRows
private theorem box12112_14_gram76_left_eq : splitChild? row12112Orientation.signs box12112_14_gram74_right 0 0 2 3 (34436098497092) false = box12112_14_gram76_left := by decide +kernel

private def box12112_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram74_right 0 0 2 3 (34436098497092) true).map Grid.toRows)
private def box12112_14_gram76_right : Option (Grid 12) := box12112_14_gram76_rightRows.map Grid.ofRows
private theorem box12112_14_gram76_right_eq : splitChild? row12112Orientation.signs box12112_14_gram74_right 0 0 2 3 (34436098497092) true = box12112_14_gram76_right := by decide +kernel

private def box12112_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram76_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_14_gram77_run0 : Option (Grid 12) := box12112_14_gram77_run0Rows.map Grid.ofRows
private theorem box12112_14_gram77_run0_eq : (box12112_14_gram76_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_14_gram77_run0 := by decide +kernel

private theorem box12112_14_gram77_run : box12112_14_gram76_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_14_gram77_run0 :=
  box12112_14_gram77_run0_eq

private def box12112_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram77_run0 0 0 3 6 (-44723162674560) false).map Grid.toRows)
private def box12112_14_gram77_left : Option (Grid 12) := box12112_14_gram77_leftRows.map Grid.ofRows
private theorem box12112_14_gram77_left_eq : splitChild? row12112Orientation.signs box12112_14_gram77_run0 0 0 3 6 (-44723162674560) false = box12112_14_gram77_left := by decide +kernel

private def box12112_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram77_run0 0 0 3 6 (-44723162674560) true).map Grid.toRows)
private def box12112_14_gram77_right : Option (Grid 12) := box12112_14_gram77_rightRows.map Grid.ofRows
private theorem box12112_14_gram77_right_eq : splitChild? row12112Orientation.signs box12112_14_gram77_run0 0 0 3 6 (-44723162674560) true = box12112_14_gram77_right := by decide +kernel

private def box12112_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram77_left.bind (run row12112Orientation.signs 32 0x312032969276768372637691927197612130321061977196917686937163216361979176936576839582927192868693978393659582927192769176917271329286768386737263863265326132))).map Grid.toRows)
private def box12112_14_gram78_run0 : Option (Grid 12) := box12112_14_gram78_run0Rows.map Grid.ofRows
private theorem box12112_14_gram78_run0_eq : (box12112_14_gram77_left.bind (run row12112Orientation.signs 32 0x312032969276768372637691927197612130321061977196917686937163216361979176936576839582927192868693978393659582927192769176917271329286768386737263863265326132)) = box12112_14_gram78_run0 := by decide +kernel

private def box12112_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram78_run0.bind (run row12112Orientation.signs 7 0x3120329692767683726376919271))).map Grid.toRows)
private def box12112_14_gram78_run32 : Option (Grid 12) := box12112_14_gram78_run32Rows.map Grid.ofRows
private theorem box12112_14_gram78_run32_eq : (box12112_14_gram78_run0.bind (run row12112Orientation.signs 7 0x3120329692767683726376919271)) = box12112_14_gram78_run32 := by decide +kernel

private theorem box12112_14_gram78_run : box12112_14_gram77_left.bind (run row12112Orientation.signs 39 0x312032969276768372637691927197612130321061977196917686937163216361979176936576839582927192868693978393659582927192769176917271329286768386737263863265326132) = box12112_14_gram78_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x312032969276768372637691927197612130321061977196917686937163216361979176936576839582927192868693978393659582927192769176917271329286768386737263863265326132 box12112_14_gram78_run0_eq (box12112_14_gram78_run32_eq)

def box12112_14_gram78 : Tree 12 := .close 39 0x312032969276768372637691927197612130321061977196917686937163216361979176936576839582927192868693978393659582927192769176917271329286768386737263863265326132
private theorem box12112_14_gram78_checked : box12112_14_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram78_run (by decide +kernel)

private def box12112_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram77_right.bind (run row12112Orientation.signs 4 0x9172928686736132))).map Grid.toRows)
private def box12112_14_gram79_run0 : Option (Grid 12) := box12112_14_gram79_run0Rows.map Grid.ofRows
private theorem box12112_14_gram79_run0_eq : (box12112_14_gram77_right.bind (run row12112Orientation.signs 4 0x9172928686736132)) = box12112_14_gram79_run0 := by decide +kernel

private theorem box12112_14_gram79_run : box12112_14_gram77_right.bind (run row12112Orientation.signs 4 0x9172928686736132) = box12112_14_gram79_run0 :=
  box12112_14_gram79_run0_eq

private def box12112_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram79_run0 0 0 2 8 (-171441346282559) false).map Grid.toRows)
private def box12112_14_gram79_left : Option (Grid 12) := box12112_14_gram79_leftRows.map Grid.ofRows
private theorem box12112_14_gram79_left_eq : splitChild? row12112Orientation.signs box12112_14_gram79_run0 0 0 2 8 (-171441346282559) false = box12112_14_gram79_left := by decide +kernel

private def box12112_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram79_run0 0 0 2 8 (-171441346282559) true).map Grid.toRows)
private def box12112_14_gram79_right : Option (Grid 12) := box12112_14_gram79_rightRows.map Grid.ofRows
private theorem box12112_14_gram79_right_eq : splitChild? row12112Orientation.signs box12112_14_gram79_run0 0 0 2 8 (-171441346282559) true = box12112_14_gram79_right := by decide +kernel

private def box12112_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram79_left.bind (run row12112Orientation.signs 23 0x63212160213061973296936592637691927197616031619771969586927691767285768375837283756353828632))).map Grid.toRows)
private def box12112_14_gram80_run0 : Option (Grid 12) := box12112_14_gram80_run0Rows.map Grid.ofRows
private theorem box12112_14_gram80_run0_eq : (box12112_14_gram79_left.bind (run row12112Orientation.signs 23 0x63212160213061973296936592637691927197616031619771969586927691767285768375837283756353828632)) = box12112_14_gram80_run0 := by decide +kernel

private theorem box12112_14_gram80_run : box12112_14_gram79_left.bind (run row12112Orientation.signs 23 0x63212160213061973296936592637691927197616031619771969586927691767285768375837283756353828632) = box12112_14_gram80_run0 :=
  box12112_14_gram80_run0_eq

def box12112_14_gram80 : Tree 12 := .close 23 0x63212160213061973296936592637691927197616031619771969586927691767285768375837283756353828632
private theorem box12112_14_gram80_checked : box12112_14_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram80_run (by decide +kernel)

private def box12112_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram79_right.bind (run row12112Orientation.signs 7 0x728575327132728575329286a285))).map Grid.toRows)
private def box12112_14_gram81_run0 : Option (Grid 12) := box12112_14_gram81_run0Rows.map Grid.ofRows
private theorem box12112_14_gram81_run0_eq : (box12112_14_gram79_right.bind (run row12112Orientation.signs 7 0x728575327132728575329286a285)) = box12112_14_gram81_run0 := by decide +kernel

private theorem box12112_14_gram81_run : box12112_14_gram79_right.bind (run row12112Orientation.signs 7 0x728575327132728575329286a285) = box12112_14_gram81_run0 :=
  box12112_14_gram81_run0_eq

private def box12112_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram81_run0 0 0 2 3 (27791349984936) false).map Grid.toRows)
private def box12112_14_gram81_left : Option (Grid 12) := box12112_14_gram81_leftRows.map Grid.ofRows
private theorem box12112_14_gram81_left_eq : splitChild? row12112Orientation.signs box12112_14_gram81_run0 0 0 2 3 (27791349984936) false = box12112_14_gram81_left := by decide +kernel

private def box12112_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram81_run0 0 0 2 3 (27791349984936) true).map Grid.toRows)
private def box12112_14_gram81_right : Option (Grid 12) := box12112_14_gram81_rightRows.map Grid.ofRows
private theorem box12112_14_gram81_right_eq : splitChild? row12112Orientation.signs box12112_14_gram81_run0 0 0 2 3 (27791349984936) true = box12112_14_gram81_right := by decide +kernel

private def box12112_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram81_left.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a72143214210439874834263a2534081a3414321849043984263216384536453906243616031403142104398a3b761979286b376869397837632849143919271917672859365a1949783816321639582763275327132927190716197928691767285936576837283958290628652863276327532653281327132613280327032603292712130))).map Grid.toRows)
private def box12112_14_gram82_run0 : Option (Grid 12) := box12112_14_gram82_run0Rows.map Grid.ofRows
private theorem box12112_14_gram82_run0_eq : (box12112_14_gram81_left.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a72143214210439874834263a2534081a3414321849043984263216384536453906243616031403142104398a3b761979286b376869397837632849143919271917672859365a1949783816321639582763275327132927190716197928691767285936576837283958290628652863276327532653281327132613280327032603292712130)) = box12112_14_gram82_run0 := by decide +kernel

private def box12112_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram82_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a72143214210439874834263a2534081a3414321849043984263216384536453906243616031403142104398a3b761979286b376869397837632849143919271917672859365))).map Grid.toRows)
private def box12112_14_gram82_run32 : Option (Grid 12) := box12112_14_gram82_run32Rows.map Grid.ofRows
private theorem box12112_14_gram82_run32_eq : (box12112_14_gram82_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a72143214210439874834263a2534081a3414321849043984263216384536453906243616031403142104398a3b761979286b376869397837632849143919271917672859365)) = box12112_14_gram82_run32 := by decide +kernel

private def box12112_14_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram82_run32.bind (run row12112Orientation.signs 10 0xa253a243a372a742a34274324231a72143214210))).map Grid.toRows)
private def box12112_14_gram82_run64 : Option (Grid 12) := box12112_14_gram82_run64Rows.map Grid.ofRows
private theorem box12112_14_gram82_run64_eq : (box12112_14_gram82_run32.bind (run row12112Orientation.signs 10 0xa253a243a372a742a34274324231a72143214210)) = box12112_14_gram82_run64 := by decide +kernel

private theorem box12112_14_gram82_run : box12112_14_gram81_left.bind (run row12112Orientation.signs 74 0xa253a243a372a742a34274324231a72143214210439874834263a2534081a3414321849043984263216384536453906243616031403142104398a3b761979286b376869397837632849143919271917672859365a1949783816321639582763275327132927190716197928691767285936576837283958290628652863276327532653281327132613280327032603292712130) = box12112_14_gram82_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0xa253a243a372a742a34274324231a72143214210439874834263a2534081a3414321849043984263216384536453906243616031403142104398a3b761979286b376869397837632849143919271917672859365a1949783816321639582763275327132927190716197928691767285936576837283958290628652863276327532653281327132613280327032603292712130 box12112_14_gram82_run0_eq (run_from_eq row12112Orientation.signs 32 10 0xa253a243a372a742a34274324231a72143214210439874834263a2534081a3414321849043984263216384536453906243616031403142104398a3b761979286b376869397837632849143919271917672859365 box12112_14_gram82_run32_eq (box12112_14_gram82_run64_eq))

def box12112_14_gram82 : Tree 12 := .close 74 0xa253a243a372a742a34274324231a72143214210439874834263a2534081a3414321849043984263216384536453906243616031403142104398a3b761979286b376869397837632849143919271917672859365a1949783816321639582763275327132927190716197928691767285936576837283958290628652863276327532653281327132613280327032603292712130
private theorem box12112_14_gram82_checked : box12112_14_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram81_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram82_run (by decide +kernel)

private def box12112_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram81_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130))).map Grid.toRows)
private def box12112_14_gram83_run0 : Option (Grid 12) := box12112_14_gram83_run0Rows.map Grid.ofRows
private theorem box12112_14_gram83_run0_eq : (box12112_14_gram81_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130)) = box12112_14_gram83_run0 := by decide +kernel

private theorem box12112_14_gram83_run : box12112_14_gram81_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130) = box12112_14_gram83_run0 :=
  box12112_14_gram83_run0_eq

def box12112_14_gram83 : Tree 12 := .close 6 0x719676839172863261322130
private theorem box12112_14_gram83_checked : box12112_14_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram81_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram83_run (by decide +kernel)

def box12112_14_gram81 : Tree 12 := .split 7 0x728575327132728575329286a285 2 3 (27791349984936) box12112_14_gram82 box12112_14_gram83
private theorem box12112_14_gram81_checked : box12112_14_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram79_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram81_run box12112_14_gram81_left_eq box12112_14_gram81_right_eq box12112_14_gram82_checked box12112_14_gram83_checked

def box12112_14_gram79 : Tree 12 := .split 4 0x9172928686736132 2 8 (-171441346282559) box12112_14_gram80 box12112_14_gram81
private theorem box12112_14_gram79_checked : box12112_14_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram77_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram79_run box12112_14_gram79_left_eq box12112_14_gram79_right_eq box12112_14_gram80_checked box12112_14_gram81_checked

def box12112_14_gram77 : Tree 12 := .split 2 0x72832130 3 6 (-44723162674560) box12112_14_gram78 box12112_14_gram79
private theorem box12112_14_gram77_checked : box12112_14_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram77_run box12112_14_gram77_left_eq box12112_14_gram77_right_eq box12112_14_gram78_checked box12112_14_gram79_checked

private def box12112_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram76_right.bind (run row12112Orientation.signs 10 0x7196917676837183917286328132713261322130))).map Grid.toRows)
private def box12112_14_gram84_run0 : Option (Grid 12) := box12112_14_gram84_run0Rows.map Grid.ofRows
private theorem box12112_14_gram84_run0_eq : (box12112_14_gram76_right.bind (run row12112Orientation.signs 10 0x7196917676837183917286328132713261322130)) = box12112_14_gram84_run0 := by decide +kernel

private theorem box12112_14_gram84_run : box12112_14_gram76_right.bind (run row12112Orientation.signs 10 0x7196917676837183917286328132713261322130) = box12112_14_gram84_run0 :=
  box12112_14_gram84_run0_eq

def box12112_14_gram84 : Tree 12 := .close 10 0x7196917676837183917286328132713261322130
private theorem box12112_14_gram84_checked : box12112_14_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram84_run (by decide +kernel)

def box12112_14_gram76 : Tree 12 := .split 0 0x0 2 3 (34436098497092) box12112_14_gram77 box12112_14_gram84
private theorem box12112_14_gram76_checked : box12112_14_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram76_run box12112_14_gram76_left_eq box12112_14_gram76_right_eq box12112_14_gram77_checked box12112_14_gram84_checked

def box12112_14_gram74 : Tree 12 := .split 4 0x7563726365326130 2 8 (-182677052866540) box12112_14_gram75 box12112_14_gram76
private theorem box12112_14_gram74_checked : box12112_14_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram70_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram74_run box12112_14_gram74_left_eq box12112_14_gram74_right_eq box12112_14_gram75_checked box12112_14_gram76_checked

def box12112_14_gram70 : Tree 12 := .split 5 0x76837283863260322130 3 6 (-56688963394325) box12112_14_gram71 box12112_14_gram74
private theorem box12112_14_gram70_checked : box12112_14_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram70_run box12112_14_gram70_left_eq box12112_14_gram70_right_eq box12112_14_gram71_checked box12112_14_gram74_checked

private def box12112_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram69_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_14_gram85_run0 : Option (Grid 12) := box12112_14_gram85_run0Rows.map Grid.ofRows
private theorem box12112_14_gram85_run0_eq : (box12112_14_gram69_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_14_gram85_run0 := by decide +kernel

private theorem box12112_14_gram85_run : box12112_14_gram69_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_14_gram85_run0 :=
  box12112_14_gram85_run0_eq

def box12112_14_gram85 : Tree 12 := .close 1 0x8032
private theorem box12112_14_gram85_checked : box12112_14_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram85_run (by decide +kernel)

def box12112_14_gram69 : Tree 12 := .split 0 0x0 2 3 (47725595521405) box12112_14_gram70 box12112_14_gram85
theorem box12112_14_gram69_checked : box12112_14_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram68_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram69_run box12112_14_gram69_left_eq box12112_14_gram69_right_eq box12112_14_gram70_checked box12112_14_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
