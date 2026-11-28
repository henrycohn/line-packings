module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_15_gram71_run : box12112_15_gram70_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram70_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram70_left

private def box12112_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram70_left 0 0 2 3 (47701517836434) false).map Grid.toRows)
private def box12112_15_gram71_left : Option (Grid 12) := box12112_15_gram71_leftRows.map Grid.ofRows
private theorem box12112_15_gram71_left_eq : splitChild? row12112Orientation.signs box12112_15_gram70_left 0 0 2 3 (47701517836434) false = box12112_15_gram71_left := by decide +kernel

private def box12112_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram70_left 0 0 2 3 (47701517836434) true).map Grid.toRows)
private def box12112_15_gram71_right : Option (Grid 12) := box12112_15_gram71_rightRows.map Grid.ofRows
private theorem box12112_15_gram71_right_eq : splitChild? row12112Orientation.signs box12112_15_gram70_left 0 0 2 3 (47701517836434) true = box12112_15_gram71_right := by decide +kernel

private def box12112_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram71_left.bind (run row12112Orientation.signs 3 0x728360322130))).map Grid.toRows)
private def box12112_15_gram72_run0 : Option (Grid 12) := box12112_15_gram72_run0Rows.map Grid.ofRows
private theorem box12112_15_gram72_run0_eq : (box12112_15_gram71_left.bind (run row12112Orientation.signs 3 0x728360322130)) = box12112_15_gram72_run0 := by decide +kernel

private theorem box12112_15_gram72_run : box12112_15_gram71_left.bind (run row12112Orientation.signs 3 0x728360322130) = box12112_15_gram72_run0 :=
  box12112_15_gram72_run0_eq

private def box12112_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram72_run0 0 0 3 6 (-56193265633395) false).map Grid.toRows)
private def box12112_15_gram72_left : Option (Grid 12) := box12112_15_gram72_leftRows.map Grid.ofRows
private theorem box12112_15_gram72_left_eq : splitChild? row12112Orientation.signs box12112_15_gram72_run0 0 0 3 6 (-56193265633395) false = box12112_15_gram72_left := by decide +kernel

private def box12112_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram72_run0 0 0 3 6 (-56193265633395) true).map Grid.toRows)
private def box12112_15_gram72_right : Option (Grid 12) := box12112_15_gram72_rightRows.map Grid.ofRows
private theorem box12112_15_gram72_right_eq : splitChild? row12112Orientation.signs box12112_15_gram72_run0 0 0 3 6 (-56193265633395) true = box12112_15_gram72_right := by decide +kernel

private def box12112_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram72_left.bind (run row12112Orientation.signs 32 0x31202197729632967196927693656593978376837263958291726172936286327132613292712130639832969276936576838673726395828632219732969276936576837263958265329271639886738273726391726398927676838673639886736398867363988673639886736398936292718673726386326130))).map Grid.toRows)
private def box12112_15_gram73_run0 : Option (Grid 12) := box12112_15_gram73_run0Rows.map Grid.ofRows
private theorem box12112_15_gram73_run0_eq : (box12112_15_gram72_left.bind (run row12112Orientation.signs 32 0x31202197729632967196927693656593978376837263958291726172936286327132613292712130639832969276936576838673726395828632219732969276936576837263958265329271639886738273726391726398927676838673639886736398867363988673639886736398936292718673726386326130)) = box12112_15_gram73_run0 := by decide +kernel

private def box12112_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram73_run0.bind (run row12112Orientation.signs 30 0x312021977296329671969276936565939783768372639582917261729362863271326132927121306398329692769365768386737263958286322197))).map Grid.toRows)
private def box12112_15_gram73_run32 : Option (Grid 12) := box12112_15_gram73_run32Rows.map Grid.ofRows
private theorem box12112_15_gram73_run32_eq : (box12112_15_gram73_run0.bind (run row12112Orientation.signs 30 0x312021977296329671969276936565939783768372639582917261729362863271326132927121306398329692769365768386737263958286322197)) = box12112_15_gram73_run32 := by decide +kernel

private theorem box12112_15_gram73_run : box12112_15_gram72_left.bind (run row12112Orientation.signs 62 0x31202197729632967196927693656593978376837263958291726172936286327132613292712130639832969276936576838673726395828632219732969276936576837263958265329271639886738273726391726398927676838673639886736398867363988673639886736398936292718673726386326130) = box12112_15_gram73_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x31202197729632967196927693656593978376837263958291726172936286327132613292712130639832969276936576838673726395828632219732969276936576837263958265329271639886738273726391726398927676838673639886736398867363988673639886736398936292718673726386326130 box12112_15_gram73_run0_eq (box12112_15_gram73_run32_eq)

def box12112_15_gram73 : Tree 12 := .close 62 0x31202197729632967196927693656593978376837263958291726172936286327132613292712130639832969276936576838673726395828632219732969276936576837263958265329271639886738273726391726398927676838673639886736398867363988673639886736398936292718673726386326130
private theorem box12112_15_gram73_checked : box12112_15_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram73_run (by decide +kernel)

private def box12112_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram72_right.bind (run row12112Orientation.signs 3 0x867372636130))).map Grid.toRows)
private def box12112_15_gram74_run0 : Option (Grid 12) := box12112_15_gram74_run0Rows.map Grid.ofRows
private theorem box12112_15_gram74_run0_eq : (box12112_15_gram72_right.bind (run row12112Orientation.signs 3 0x867372636130)) = box12112_15_gram74_run0 := by decide +kernel

private theorem box12112_15_gram74_run : box12112_15_gram72_right.bind (run row12112Orientation.signs 3 0x867372636130) = box12112_15_gram74_run0 :=
  box12112_15_gram74_run0_eq

private def box12112_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram74_run0 0 0 2 8 (-182302025149035) false).map Grid.toRows)
private def box12112_15_gram74_left : Option (Grid 12) := box12112_15_gram74_leftRows.map Grid.ofRows
private theorem box12112_15_gram74_left_eq : splitChild? row12112Orientation.signs box12112_15_gram74_run0 0 0 2 8 (-182302025149035) false = box12112_15_gram74_left := by decide +kernel

private def box12112_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram74_run0 0 0 2 8 (-182302025149035) true).map Grid.toRows)
private def box12112_15_gram74_right : Option (Grid 12) := box12112_15_gram74_rightRows.map Grid.ofRows
private theorem box12112_15_gram74_right_eq : splitChild? row12112Orientation.signs box12112_15_gram74_run0 0 0 2 8 (-182302025149035) true = box12112_15_gram74_right := by decide +kernel

private def box12112_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram74_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_15_gram75_run0 : Option (Grid 12) := box12112_15_gram75_run0Rows.map Grid.ofRows
private theorem box12112_15_gram75_run0_eq : (box12112_15_gram74_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_15_gram75_run0 := by decide +kernel

private theorem box12112_15_gram75_run : box12112_15_gram74_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_15_gram75_run0 :=
  box12112_15_gram75_run0_eq

def box12112_15_gram75 : Tree 12 := .close 1 0x8120
private theorem box12112_15_gram75_checked : box12112_15_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram75_run (by decide +kernel)

private theorem box12112_15_gram76_run : box12112_15_gram74_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram74_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram74_right

private def box12112_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram74_right 0 0 2 3 (34695046664777) false).map Grid.toRows)
private def box12112_15_gram76_left : Option (Grid 12) := box12112_15_gram76_leftRows.map Grid.ofRows
private theorem box12112_15_gram76_left_eq : splitChild? row12112Orientation.signs box12112_15_gram74_right 0 0 2 3 (34695046664777) false = box12112_15_gram76_left := by decide +kernel

private def box12112_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram74_right 0 0 2 3 (34695046664777) true).map Grid.toRows)
private def box12112_15_gram76_right : Option (Grid 12) := box12112_15_gram76_rightRows.map Grid.ofRows
private theorem box12112_15_gram76_right_eq : splitChild? row12112Orientation.signs box12112_15_gram74_right 0 0 2 3 (34695046664777) true = box12112_15_gram76_right := by decide +kernel

private def box12112_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram76_left.bind (run row12112Orientation.signs 4 0x9286728386322130))).map Grid.toRows)
private def box12112_15_gram77_run0 : Option (Grid 12) := box12112_15_gram77_run0Rows.map Grid.ofRows
private theorem box12112_15_gram77_run0_eq : (box12112_15_gram76_left.bind (run row12112Orientation.signs 4 0x9286728386322130)) = box12112_15_gram77_run0 := by decide +kernel

private theorem box12112_15_gram77_run : box12112_15_gram76_left.bind (run row12112Orientation.signs 4 0x9286728386322130) = box12112_15_gram77_run0 :=
  box12112_15_gram77_run0_eq

private def box12112_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram77_run0 0 0 3 6 (-44241600359424) false).map Grid.toRows)
private def box12112_15_gram77_left : Option (Grid 12) := box12112_15_gram77_leftRows.map Grid.ofRows
private theorem box12112_15_gram77_left_eq : splitChild? row12112Orientation.signs box12112_15_gram77_run0 0 0 3 6 (-44241600359424) false = box12112_15_gram77_left := by decide +kernel

private def box12112_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram77_run0 0 0 3 6 (-44241600359424) true).map Grid.toRows)
private def box12112_15_gram77_right : Option (Grid 12) := box12112_15_gram77_rightRows.map Grid.ofRows
private theorem box12112_15_gram77_right_eq : splitChild? row12112Orientation.signs box12112_15_gram77_run0 0 0 3 6 (-44241600359424) true = box12112_15_gram77_right := by decide +kernel

private def box12112_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram77_left.bind (run row12112Orientation.signs 25 0x3196619391639361916391766197917693659783768395829271869393659582917271329271927676837263863265326132))).map Grid.toRows)
private def box12112_15_gram78_run0 : Option (Grid 12) := box12112_15_gram78_run0Rows.map Grid.ofRows
private theorem box12112_15_gram78_run0_eq : (box12112_15_gram77_left.bind (run row12112Orientation.signs 25 0x3196619391639361916391766197917693659783768395829271869393659582917271329271927676837263863265326132)) = box12112_15_gram78_run0 := by decide +kernel

private theorem box12112_15_gram78_run : box12112_15_gram77_left.bind (run row12112Orientation.signs 25 0x3196619391639361916391766197917693659783768395829271869393659582917271329271927676837263863265326132) = box12112_15_gram78_run0 :=
  box12112_15_gram78_run0_eq

def box12112_15_gram78 : Tree 12 := .close 25 0x3196619391639361916391766197917693659783768395829271869393659582917271329271927676837263863265326132
private theorem box12112_15_gram78_checked : box12112_15_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram78_run (by decide +kernel)

private def box12112_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram77_right.bind (run row12112Orientation.signs 5 0x93659582768365326132))).map Grid.toRows)
private def box12112_15_gram79_run0 : Option (Grid 12) := box12112_15_gram79_run0Rows.map Grid.ofRows
private theorem box12112_15_gram79_run0_eq : (box12112_15_gram77_right.bind (run row12112Orientation.signs 5 0x93659582768365326132)) = box12112_15_gram79_run0 := by decide +kernel

private theorem box12112_15_gram79_run : box12112_15_gram77_right.bind (run row12112Orientation.signs 5 0x93659582768365326132) = box12112_15_gram79_run0 :=
  box12112_15_gram79_run0_eq

private def box12112_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram79_run0 0 0 2 8 (-171390848408899) false).map Grid.toRows)
private def box12112_15_gram79_left : Option (Grid 12) := box12112_15_gram79_leftRows.map Grid.ofRows
private theorem box12112_15_gram79_left_eq : splitChild? row12112Orientation.signs box12112_15_gram79_run0 0 0 2 8 (-171390848408899) false = box12112_15_gram79_left := by decide +kernel

private def box12112_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram79_run0 0 0 2 8 (-171390848408899) true).map Grid.toRows)
private def box12112_15_gram79_right : Option (Grid 12) := box12112_15_gram79_rightRows.map Grid.ofRows
private theorem box12112_15_gram79_right_eq : splitChild? row12112Orientation.signs box12112_15_gram79_run0 0 0 2 8 (-171390848408899) true = box12112_15_gram79_right := by decide +kernel

private def box12112_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram79_left.bind (run row12112Orientation.signs 26 0x63212130619732967683926321637691927197619361632161972197719692769176728576837583728391837563538286328132))).map Grid.toRows)
private def box12112_15_gram80_run0 : Option (Grid 12) := box12112_15_gram80_run0Rows.map Grid.ofRows
private theorem box12112_15_gram80_run0_eq : (box12112_15_gram79_left.bind (run row12112Orientation.signs 26 0x63212130619732967683926321637691927197619361632161972197719692769176728576837583728391837563538286328132)) = box12112_15_gram80_run0 := by decide +kernel

private theorem box12112_15_gram80_run : box12112_15_gram79_left.bind (run row12112Orientation.signs 26 0x63212130619732967683926321637691927197619361632161972197719692769176728576837583728391837563538286328132) = box12112_15_gram80_run0 :=
  box12112_15_gram80_run0_eq

def box12112_15_gram80 : Tree 12 := .close 26 0x63212130619732967683926321637691927197619361632161972197719692769176728576837583728391837563538286328132
private theorem box12112_15_gram80_checked : box12112_15_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram80_run (by decide +kernel)

private def box12112_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram79_right.bind (run row12112Orientation.signs 4 0x91729286a2858652))).map Grid.toRows)
private def box12112_15_gram81_run0 : Option (Grid 12) := box12112_15_gram81_run0Rows.map Grid.ofRows
private theorem box12112_15_gram81_run0_eq : (box12112_15_gram79_right.bind (run row12112Orientation.signs 4 0x91729286a2858652)) = box12112_15_gram81_run0 := by decide +kernel

private theorem box12112_15_gram81_run : box12112_15_gram79_right.bind (run row12112Orientation.signs 4 0x91729286a2858652) = box12112_15_gram81_run0 :=
  box12112_15_gram81_run0_eq

private def box12112_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram81_run0 0 0 2 3 (28191811078948) false).map Grid.toRows)
private def box12112_15_gram81_left : Option (Grid 12) := box12112_15_gram81_leftRows.map Grid.ofRows
private theorem box12112_15_gram81_left_eq : splitChild? row12112Orientation.signs box12112_15_gram81_run0 0 0 2 3 (28191811078948) false = box12112_15_gram81_left := by decide +kernel

private def box12112_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram81_run0 0 0 2 3 (28191811078948) true).map Grid.toRows)
private def box12112_15_gram81_right : Option (Grid 12) := box12112_15_gram81_rightRows.map Grid.ofRows
private theorem box12112_15_gram81_right_eq : splitChild? row12112Orientation.signs box12112_15_gram81_run0 0 0 2 3 (28191811078948) true = box12112_15_gram81_right := by decide +kernel

private def box12112_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram81_left.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a72143214398a3b7b37672859365748384634263a253958264819271a34143218490426384536453a17290627632753271324081927190714361603140314210978381632163849143914398a3b76197b3769176728593659065a194978381639582763275327132619792869176728593657283958286527532653281327132613280327032603292712130))).map Grid.toRows)
private def box12112_15_gram82_run0 : Option (Grid 12) := box12112_15_gram82_run0Rows.map Grid.ofRows
private theorem box12112_15_gram82_run0_eq : (box12112_15_gram81_left.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a72143214398a3b7b37672859365748384634263a253958264819271a34143218490426384536453a17290627632753271324081927190714361603140314210978381632163849143914398a3b76197b3769176728593659065a194978381639582763275327132619792869176728593657283958286527532653281327132613280327032603292712130)) = box12112_15_gram82_run0 := by decide +kernel

private def box12112_15_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram82_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a72143214398a3b7b37672859365748384634263a253958264819271a34143218490426384536453a17290627632753271324081927190714361603140314210978381632163849143914398))).map Grid.toRows)
private def box12112_15_gram82_run32 : Option (Grid 12) := box12112_15_gram82_run32Rows.map Grid.ofRows
private theorem box12112_15_gram82_run32_eq : (box12112_15_gram82_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a72143214398a3b7b37672859365748384634263a253958264819271a34143218490426384536453a17290627632753271324081927190714361603140314210978381632163849143914398)) = box12112_15_gram82_run32 := by decide +kernel

private def box12112_15_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram82_run32.bind (run row12112Orientation.signs 13 0xa253a243a372a742a34274324231a72143214398a3b7b3767285))).map Grid.toRows)
private def box12112_15_gram82_run64 : Option (Grid 12) := box12112_15_gram82_run64Rows.map Grid.ofRows
private theorem box12112_15_gram82_run64_eq : (box12112_15_gram82_run32.bind (run row12112Orientation.signs 13 0xa253a243a372a742a34274324231a72143214398a3b7b3767285)) = box12112_15_gram82_run64 := by decide +kernel

private theorem box12112_15_gram82_run : box12112_15_gram81_left.bind (run row12112Orientation.signs 77 0xa253a243a372a742a34274324231a72143214398a3b7b37672859365748384634263a253958264819271a34143218490426384536453a17290627632753271324081927190714361603140314210978381632163849143914398a3b76197b3769176728593659065a194978381639582763275327132619792869176728593657283958286527532653281327132613280327032603292712130) = box12112_15_gram82_run64 :=
  run_from_eq row12112Orientation.signs 32 45 0xa253a243a372a742a34274324231a72143214398a3b7b37672859365748384634263a253958264819271a34143218490426384536453a17290627632753271324081927190714361603140314210978381632163849143914398a3b76197b3769176728593659065a194978381639582763275327132619792869176728593657283958286527532653281327132613280327032603292712130 box12112_15_gram82_run0_eq (run_from_eq row12112Orientation.signs 32 13 0xa253a243a372a742a34274324231a72143214398a3b7b37672859365748384634263a253958264819271a34143218490426384536453a17290627632753271324081927190714361603140314210978381632163849143914398 box12112_15_gram82_run32_eq (box12112_15_gram82_run64_eq))

def box12112_15_gram82 : Tree 12 := .close 77 0xa253a243a372a742a34274324231a72143214398a3b7b37672859365748384634263a253958264819271a34143218490426384536453a17290627632753271324081927190714361603140314210978381632163849143914398a3b76197b3769176728593659065a194978381639582763275327132619792869176728593657283958286527532653281327132613280327032603292712130
private theorem box12112_15_gram82_checked : box12112_15_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram81_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram82_run (by decide +kernel)

private def box12112_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram81_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130))).map Grid.toRows)
private def box12112_15_gram83_run0 : Option (Grid 12) := box12112_15_gram83_run0Rows.map Grid.ofRows
private theorem box12112_15_gram83_run0_eq : (box12112_15_gram81_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130)) = box12112_15_gram83_run0 := by decide +kernel

private theorem box12112_15_gram83_run : box12112_15_gram81_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130) = box12112_15_gram83_run0 :=
  box12112_15_gram83_run0_eq

def box12112_15_gram83 : Tree 12 := .close 6 0x719676839172863261322130
private theorem box12112_15_gram83_checked : box12112_15_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram81_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram83_run (by decide +kernel)

def box12112_15_gram81 : Tree 12 := .split 4 0x91729286a2858652 2 3 (28191811078948) box12112_15_gram82 box12112_15_gram83
private theorem box12112_15_gram81_checked : box12112_15_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram79_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram81_run box12112_15_gram81_left_eq box12112_15_gram81_right_eq box12112_15_gram82_checked box12112_15_gram83_checked

def box12112_15_gram79 : Tree 12 := .split 5 0x93659582768365326132 2 8 (-171390848408899) box12112_15_gram80 box12112_15_gram81
private theorem box12112_15_gram79_checked : box12112_15_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram77_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram79_run box12112_15_gram79_left_eq box12112_15_gram79_right_eq box12112_15_gram80_checked box12112_15_gram81_checked

def box12112_15_gram77 : Tree 12 := .split 4 0x9286728386322130 3 6 (-44241600359424) box12112_15_gram78 box12112_15_gram79
private theorem box12112_15_gram77_checked : box12112_15_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram77_run box12112_15_gram77_left_eq box12112_15_gram77_right_eq box12112_15_gram78_checked box12112_15_gram79_checked

private def box12112_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram76_right.bind (run row12112Orientation.signs 9 0x719691767683718391728632813261322130))).map Grid.toRows)
private def box12112_15_gram84_run0 : Option (Grid 12) := box12112_15_gram84_run0Rows.map Grid.ofRows
private theorem box12112_15_gram84_run0_eq : (box12112_15_gram76_right.bind (run row12112Orientation.signs 9 0x719691767683718391728632813261322130)) = box12112_15_gram84_run0 := by decide +kernel

private theorem box12112_15_gram84_run : box12112_15_gram76_right.bind (run row12112Orientation.signs 9 0x719691767683718391728632813261322130) = box12112_15_gram84_run0 :=
  box12112_15_gram84_run0_eq

def box12112_15_gram84 : Tree 12 := .close 9 0x719691767683718391728632813261322130
private theorem box12112_15_gram84_checked : box12112_15_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram84_run (by decide +kernel)

def box12112_15_gram76 : Tree 12 := .split 0 0x0 2 3 (34695046664777) box12112_15_gram77 box12112_15_gram84
private theorem box12112_15_gram76_checked : box12112_15_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram76_run box12112_15_gram76_left_eq box12112_15_gram76_right_eq box12112_15_gram77_checked box12112_15_gram84_checked

def box12112_15_gram74 : Tree 12 := .split 3 0x867372636130 2 8 (-182302025149035) box12112_15_gram75 box12112_15_gram76
private theorem box12112_15_gram74_checked : box12112_15_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram72_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram74_run box12112_15_gram74_left_eq box12112_15_gram74_right_eq box12112_15_gram75_checked box12112_15_gram76_checked

def box12112_15_gram72 : Tree 12 := .split 3 0x728360322130 3 6 (-56193265633395) box12112_15_gram73 box12112_15_gram74
private theorem box12112_15_gram72_checked : box12112_15_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram71_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram72_run box12112_15_gram72_left_eq box12112_15_gram72_right_eq box12112_15_gram73_checked box12112_15_gram74_checked

private def box12112_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram71_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_15_gram85_run0 : Option (Grid 12) := box12112_15_gram85_run0Rows.map Grid.ofRows
private theorem box12112_15_gram85_run0_eq : (box12112_15_gram71_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_15_gram85_run0 := by decide +kernel

private theorem box12112_15_gram85_run : box12112_15_gram71_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_15_gram85_run0 :=
  box12112_15_gram85_run0_eq

def box12112_15_gram85 : Tree 12 := .close 1 0x8032
private theorem box12112_15_gram85_checked : box12112_15_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram85_run (by decide +kernel)

def box12112_15_gram71 : Tree 12 := .split 0 0x0 2 3 (47701517836434) box12112_15_gram72 box12112_15_gram85
theorem box12112_15_gram71_checked : box12112_15_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram71_run box12112_15_gram71_left_eq box12112_15_gram71_right_eq box12112_15_gram72_checked box12112_15_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
