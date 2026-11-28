module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_16_gram73_run : box12112_16_gram72_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram72_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram72_left

private def box12112_16_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram72_left 0 0 2 3 (47677021683513) false).map Grid.toRows)
private def box12112_16_gram73_left : Option (Grid 12) := box12112_16_gram73_leftRows.map Grid.ofRows
private theorem box12112_16_gram73_left_eq : splitChild? row12112Orientation.signs box12112_16_gram72_left 0 0 2 3 (47677021683513) false = box12112_16_gram73_left := by decide +kernel

private def box12112_16_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram72_left 0 0 2 3 (47677021683513) true).map Grid.toRows)
private def box12112_16_gram73_right : Option (Grid 12) := box12112_16_gram73_rightRows.map Grid.ofRows
private theorem box12112_16_gram73_right_eq : splitChild? row12112Orientation.signs box12112_16_gram72_left 0 0 2 3 (47677021683513) true = box12112_16_gram73_right := by decide +kernel

private def box12112_16_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram73_left.bind (run row12112Orientation.signs 3 0x728360322130))).map Grid.toRows)
private def box12112_16_gram74_run0 : Option (Grid 12) := box12112_16_gram74_run0Rows.map Grid.ofRows
private theorem box12112_16_gram74_run0_eq : (box12112_16_gram73_left.bind (run row12112Orientation.signs 3 0x728360322130)) = box12112_16_gram74_run0 := by decide +kernel

private theorem box12112_16_gram74_run : box12112_16_gram73_left.bind (run row12112Orientation.signs 3 0x728360322130) = box12112_16_gram74_run0 :=
  box12112_16_gram74_run0_eq

private def box12112_16_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram74_run0 0 0 3 6 (-55696100988785) false).map Grid.toRows)
private def box12112_16_gram74_left : Option (Grid 12) := box12112_16_gram74_leftRows.map Grid.ofRows
private theorem box12112_16_gram74_left_eq : splitChild? row12112Orientation.signs box12112_16_gram74_run0 0 0 3 6 (-55696100988785) false = box12112_16_gram74_left := by decide +kernel

private def box12112_16_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram74_run0 0 0 3 6 (-55696100988785) true).map Grid.toRows)
private def box12112_16_gram74_right : Option (Grid 12) := box12112_16_gram74_rightRows.map Grid.ofRows
private theorem box12112_16_gram74_right_eq : splitChild? row12112Orientation.signs box12112_16_gram74_run0 0 0 3 6 (-55696100988785) true = box12112_16_gram74_right := by decide +kernel

private def box12112_16_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram74_left.bind (run row12112Orientation.signs 32 0x92639362927121306398329692767683867372638632639832969276936576838673726395826532927163989276768386738273917271326398729821979276768386737263639886736398936595829276928576838673726386326532))).map Grid.toRows)
private def box12112_16_gram75_run0 : Option (Grid 12) := box12112_16_gram75_run0Rows.map Grid.ofRows
private theorem box12112_16_gram75_run0_eq : (box12112_16_gram74_left.bind (run row12112Orientation.signs 32 0x92639362927121306398329692767683867372638632639832969276936576838673726395826532927163989276768386738273917271326398729821979276768386737263639886736398936595829276928576838673726386326532)) = box12112_16_gram75_run0 := by decide +kernel

private def box12112_16_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram75_run0.bind (run row12112Orientation.signs 15 0x926393629271213063983296927676838673726386326398329692769365))).map Grid.toRows)
private def box12112_16_gram75_run32 : Option (Grid 12) := box12112_16_gram75_run32Rows.map Grid.ofRows
private theorem box12112_16_gram75_run32_eq : (box12112_16_gram75_run0.bind (run row12112Orientation.signs 15 0x926393629271213063983296927676838673726386326398329692769365)) = box12112_16_gram75_run32 := by decide +kernel

private theorem box12112_16_gram75_run : box12112_16_gram74_left.bind (run row12112Orientation.signs 47 0x92639362927121306398329692767683867372638632639832969276936576838673726395826532927163989276768386738273917271326398729821979276768386737263639886736398936595829276928576838673726386326532) = box12112_16_gram75_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x92639362927121306398329692767683867372638632639832969276936576838673726395826532927163989276768386738273917271326398729821979276768386737263639886736398936595829276928576838673726386326532 box12112_16_gram75_run0_eq (box12112_16_gram75_run32_eq)

def box12112_16_gram75 : Tree 12 := .close 47 0x92639362927121306398329692767683867372638632639832969276936576838673726395826532927163989276768386738273917271326398729821979276768386737263639886736398936595829276928576838673726386326532
private theorem box12112_16_gram75_checked : box12112_16_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram74_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram75_run (by decide +kernel)

private def box12112_16_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram74_right.bind (run row12112Orientation.signs 2 0x72636130))).map Grid.toRows)
private def box12112_16_gram76_run0 : Option (Grid 12) := box12112_16_gram76_run0Rows.map Grid.ofRows
private theorem box12112_16_gram76_run0_eq : (box12112_16_gram74_right.bind (run row12112Orientation.signs 2 0x72636130)) = box12112_16_gram76_run0 := by decide +kernel

private theorem box12112_16_gram76_run : box12112_16_gram74_right.bind (run row12112Orientation.signs 2 0x72636130) = box12112_16_gram76_run0 :=
  box12112_16_gram76_run0_eq

private def box12112_16_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram76_run0 0 0 2 8 (-181925754823351) false).map Grid.toRows)
private def box12112_16_gram76_left : Option (Grid 12) := box12112_16_gram76_leftRows.map Grid.ofRows
private theorem box12112_16_gram76_left_eq : splitChild? row12112Orientation.signs box12112_16_gram76_run0 0 0 2 8 (-181925754823351) false = box12112_16_gram76_left := by decide +kernel

private def box12112_16_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram76_run0 0 0 2 8 (-181925754823351) true).map Grid.toRows)
private def box12112_16_gram76_right : Option (Grid 12) := box12112_16_gram76_rightRows.map Grid.ofRows
private theorem box12112_16_gram76_right_eq : splitChild? row12112Orientation.signs box12112_16_gram76_run0 0 0 2 8 (-181925754823351) true = box12112_16_gram76_right := by decide +kernel

private def box12112_16_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram76_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_16_gram77_run0 : Option (Grid 12) := box12112_16_gram77_run0Rows.map Grid.ofRows
private theorem box12112_16_gram77_run0_eq : (box12112_16_gram76_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_16_gram77_run0 := by decide +kernel

private theorem box12112_16_gram77_run : box12112_16_gram76_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_16_gram77_run0 :=
  box12112_16_gram77_run0_eq

def box12112_16_gram77 : Tree 12 := .close 1 0x8120
private theorem box12112_16_gram77_checked : box12112_16_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram76_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram77_run (by decide +kernel)

private theorem box12112_16_gram78_run : box12112_16_gram76_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram76_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram76_right

private def box12112_16_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram76_right 0 0 2 3 (34954028040802) false).map Grid.toRows)
private def box12112_16_gram78_left : Option (Grid 12) := box12112_16_gram78_leftRows.map Grid.ofRows
private theorem box12112_16_gram78_left_eq : splitChild? row12112Orientation.signs box12112_16_gram76_right 0 0 2 3 (34954028040802) false = box12112_16_gram78_left := by decide +kernel

private def box12112_16_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram76_right 0 0 2 3 (34954028040802) true).map Grid.toRows)
private def box12112_16_gram78_right : Option (Grid 12) := box12112_16_gram78_rightRows.map Grid.ofRows
private theorem box12112_16_gram78_right_eq : splitChild? row12112Orientation.signs box12112_16_gram76_right 0 0 2 3 (34954028040802) true = box12112_16_gram78_right := by decide +kernel

private def box12112_16_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram78_left.bind (run row12112Orientation.signs 3 0x728386322130))).map Grid.toRows)
private def box12112_16_gram79_run0 : Option (Grid 12) := box12112_16_gram79_run0Rows.map Grid.ofRows
private theorem box12112_16_gram79_run0_eq : (box12112_16_gram78_left.bind (run row12112Orientation.signs 3 0x728386322130)) = box12112_16_gram79_run0 := by decide +kernel

private theorem box12112_16_gram79_run : box12112_16_gram78_left.bind (run row12112Orientation.signs 3 0x728386322130) = box12112_16_gram79_run0 :=
  box12112_16_gram79_run0_eq

private def box12112_16_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram79_run0 0 0 3 6 (-43758637837139) false).map Grid.toRows)
private def box12112_16_gram79_left : Option (Grid 12) := box12112_16_gram79_leftRows.map Grid.ofRows
private theorem box12112_16_gram79_left_eq : splitChild? row12112Orientation.signs box12112_16_gram79_run0 0 0 3 6 (-43758637837139) false = box12112_16_gram79_left := by decide +kernel

private def box12112_16_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram79_run0 0 0 3 6 (-43758637837139) true).map Grid.toRows)
private def box12112_16_gram79_right : Option (Grid 12) := box12112_16_gram79_rightRows.map Grid.ofRows
private theorem box12112_16_gram79_right_eq : splitChild? row12112Orientation.signs box12112_16_gram79_run0 0 0 3 6 (-43758637837139) true = box12112_16_gram79_right := by decide +kernel

private def box12112_16_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram79_left.bind (run row12112Orientation.signs 25 0x3120329692868693867321637691927193619783916391766197917693659582917271329271927676837263863265326132))).map Grid.toRows)
private def box12112_16_gram80_run0 : Option (Grid 12) := box12112_16_gram80_run0Rows.map Grid.ofRows
private theorem box12112_16_gram80_run0_eq : (box12112_16_gram79_left.bind (run row12112Orientation.signs 25 0x3120329692868693867321637691927193619783916391766197917693659582917271329271927676837263863265326132)) = box12112_16_gram80_run0 := by decide +kernel

private theorem box12112_16_gram80_run : box12112_16_gram79_left.bind (run row12112Orientation.signs 25 0x3120329692868693867321637691927193619783916391766197917693659582917271329271927676837263863265326132) = box12112_16_gram80_run0 :=
  box12112_16_gram80_run0_eq

def box12112_16_gram80 : Tree 12 := .close 25 0x3120329692868693867321637691927193619783916391766197917693659582917271329271927676837263863265326132
private theorem box12112_16_gram80_checked : box12112_16_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram79_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram80_run (by decide +kernel)

private def box12112_16_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram79_right.bind (run row12112Orientation.signs 6 0x917292867683867365326132))).map Grid.toRows)
private def box12112_16_gram81_run0 : Option (Grid 12) := box12112_16_gram81_run0Rows.map Grid.ofRows
private theorem box12112_16_gram81_run0_eq : (box12112_16_gram79_right.bind (run row12112Orientation.signs 6 0x917292867683867365326132)) = box12112_16_gram81_run0 := by decide +kernel

private theorem box12112_16_gram81_run : box12112_16_gram79_right.bind (run row12112Orientation.signs 6 0x917292867683867365326132) = box12112_16_gram81_run0 :=
  box12112_16_gram81_run0_eq

private def box12112_16_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram81_run0 0 0 2 8 (-171339789841728) false).map Grid.toRows)
private def box12112_16_gram81_left : Option (Grid 12) := box12112_16_gram81_leftRows.map Grid.ofRows
private theorem box12112_16_gram81_left_eq : splitChild? row12112Orientation.signs box12112_16_gram81_run0 0 0 2 8 (-171339789841728) false = box12112_16_gram81_left := by decide +kernel

private def box12112_16_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram81_run0 0 0 2 8 (-171339789841728) true).map Grid.toRows)
private def box12112_16_gram81_right : Option (Grid 12) := box12112_16_gram81_rightRows.map Grid.ofRows
private theorem box12112_16_gram81_right_eq : splitChild? row12112Orientation.signs box12112_16_gram81_run0 0 0 2 8 (-171339789841728) true = box12112_16_gram81_right := by decide +kernel

private def box12112_16_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram81_left.bind (run row12112Orientation.signs 25 0x6021216021306120321061977683216360327691976132616031632161972197719692769176728576837583756353828632))).map Grid.toRows)
private def box12112_16_gram82_run0 : Option (Grid 12) := box12112_16_gram82_run0Rows.map Grid.ofRows
private theorem box12112_16_gram82_run0_eq : (box12112_16_gram81_left.bind (run row12112Orientation.signs 25 0x6021216021306120321061977683216360327691976132616031632161972197719692769176728576837583756353828632)) = box12112_16_gram82_run0 := by decide +kernel

private theorem box12112_16_gram82_run : box12112_16_gram81_left.bind (run row12112Orientation.signs 25 0x6021216021306120321061977683216360327691976132616031632161972197719692769176728576837583756353828632) = box12112_16_gram82_run0 :=
  box12112_16_gram82_run0_eq

def box12112_16_gram82 : Tree 12 := .close 25 0x6021216021306120321061977683216360327691976132616031632161972197719692769176728576837583756353828632
private theorem box12112_16_gram82_checked : box12112_16_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram81_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram82_run (by decide +kernel)

private def box12112_16_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram81_right.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_16_gram83_run0 : Option (Grid 12) := box12112_16_gram83_run0Rows.map Grid.ofRows
private theorem box12112_16_gram83_run0_eq : (box12112_16_gram81_right.bind (run row12112Orientation.signs 1 0xa285)) = box12112_16_gram83_run0 := by decide +kernel

private theorem box12112_16_gram83_run : box12112_16_gram81_right.bind (run row12112Orientation.signs 1 0xa285) = box12112_16_gram83_run0 :=
  box12112_16_gram83_run0_eq

private def box12112_16_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram83_run0 0 0 2 3 (28592531219447) false).map Grid.toRows)
private def box12112_16_gram83_left : Option (Grid 12) := box12112_16_gram83_leftRows.map Grid.ofRows
private theorem box12112_16_gram83_left_eq : splitChild? row12112Orientation.signs box12112_16_gram83_run0 0 0 2 3 (28592531219447) false = box12112_16_gram83_left := by decide +kernel

private def box12112_16_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram83_run0 0 0 2 3 (28592531219447) true).map Grid.toRows)
private def box12112_16_gram83_right : Option (Grid 12) := box12112_16_gram83_rightRows.map Grid.ofRows
private theorem box12112_16_gram83_right_eq : splitChild? row12112Orientation.signs box12112_16_gram83_run0 0 0 2 3 (28592531219447) true = box12112_16_gram83_right := by decide +kernel

private def box12112_16_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram83_left.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a72143214398936574834263a25395826481a34143218490426384536453a17240819271907143614251403142104398936581635163216395827132703284914391a3b761978196b376917672859365a194906276327532653271326197928691767285728381639582538286527532653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_16_gram84_run0 : Option (Grid 12) := box12112_16_gram84_run0Rows.map Grid.ofRows
private theorem box12112_16_gram84_run0_eq : (box12112_16_gram83_left.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a72143214398936574834263a25395826481a34143218490426384536453a17240819271907143614251403142104398936581635163216395827132703284914391a3b761978196b376917672859365a194906276327532653271326197928691767285728381639582538286527532653281327132613251328032603292712130)) = box12112_16_gram84_run0 := by decide +kernel

private def box12112_16_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram84_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a72143214398936574834263a25395826481a34143218490426384536453a17240819271907143614251403142104398936581635163216395827132703284914391))).map Grid.toRows)
private def box12112_16_gram84_run32 : Option (Grid 12) := box12112_16_gram84_run32Rows.map Grid.ofRows
private theorem box12112_16_gram84_run32_eq : (box12112_16_gram84_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a72143214398936574834263a25395826481a34143218490426384536453a17240819271907143614251403142104398936581635163216395827132703284914391)) = box12112_16_gram84_run32 := by decide +kernel

private def box12112_16_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram84_run32.bind (run row12112Orientation.signs 8 0xa253a243a372a742a34274324231a721))).map Grid.toRows)
private def box12112_16_gram84_run64 : Option (Grid 12) := box12112_16_gram84_run64Rows.map Grid.ofRows
private theorem box12112_16_gram84_run64_eq : (box12112_16_gram84_run32.bind (run row12112Orientation.signs 8 0xa253a243a372a742a34274324231a721)) = box12112_16_gram84_run64 := by decide +kernel

private theorem box12112_16_gram84_run : box12112_16_gram83_left.bind (run row12112Orientation.signs 72 0xa253a243a372a742a34274324231a72143214398936574834263a25395826481a34143218490426384536453a17240819271907143614251403142104398936581635163216395827132703284914391a3b761978196b376917672859365a194906276327532653271326197928691767285728381639582538286527532653281327132613251328032603292712130) = box12112_16_gram84_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0xa253a243a372a742a34274324231a72143214398936574834263a25395826481a34143218490426384536453a17240819271907143614251403142104398936581635163216395827132703284914391a3b761978196b376917672859365a194906276327532653271326197928691767285728381639582538286527532653281327132613251328032603292712130 box12112_16_gram84_run0_eq (run_from_eq row12112Orientation.signs 32 8 0xa253a243a372a742a34274324231a72143214398936574834263a25395826481a34143218490426384536453a17240819271907143614251403142104398936581635163216395827132703284914391 box12112_16_gram84_run32_eq (box12112_16_gram84_run64_eq))

def box12112_16_gram84 : Tree 12 := .close 72 0xa253a243a372a742a34274324231a72143214398936574834263a25395826481a34143218490426384536453a17240819271907143614251403142104398936581635163216395827132703284914391a3b761978196b376917672859365a194906276327532653271326197928691767285728381639582538286527532653281327132613251328032603292712130
private theorem box12112_16_gram84_checked : box12112_16_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram83_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram84_run (by decide +kernel)

private def box12112_16_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram83_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130))).map Grid.toRows)
private def box12112_16_gram85_run0 : Option (Grid 12) := box12112_16_gram85_run0Rows.map Grid.ofRows
private theorem box12112_16_gram85_run0_eq : (box12112_16_gram83_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130)) = box12112_16_gram85_run0 := by decide +kernel

private theorem box12112_16_gram85_run : box12112_16_gram83_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130) = box12112_16_gram85_run0 :=
  box12112_16_gram85_run0_eq

def box12112_16_gram85 : Tree 12 := .close 6 0x719676839172863261322130
private theorem box12112_16_gram85_checked : box12112_16_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram83_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram85_run (by decide +kernel)

def box12112_16_gram83 : Tree 12 := .split 1 0xa285 2 3 (28592531219447) box12112_16_gram84 box12112_16_gram85
private theorem box12112_16_gram83_checked : box12112_16_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram81_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram83_run box12112_16_gram83_left_eq box12112_16_gram83_right_eq box12112_16_gram84_checked box12112_16_gram85_checked

def box12112_16_gram81 : Tree 12 := .split 6 0x917292867683867365326132 2 8 (-171339789841728) box12112_16_gram82 box12112_16_gram83
private theorem box12112_16_gram81_checked : box12112_16_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram79_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram81_run box12112_16_gram81_left_eq box12112_16_gram81_right_eq box12112_16_gram82_checked box12112_16_gram83_checked

def box12112_16_gram79 : Tree 12 := .split 3 0x728386322130 3 6 (-43758637837139) box12112_16_gram80 box12112_16_gram81
private theorem box12112_16_gram79_checked : box12112_16_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram78_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram79_run box12112_16_gram79_left_eq box12112_16_gram79_right_eq box12112_16_gram80_checked box12112_16_gram81_checked

private def box12112_16_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram78_right.bind (run row12112Orientation.signs 7 0x7196917676839172863261322130))).map Grid.toRows)
private def box12112_16_gram86_run0 : Option (Grid 12) := box12112_16_gram86_run0Rows.map Grid.ofRows
private theorem box12112_16_gram86_run0_eq : (box12112_16_gram78_right.bind (run row12112Orientation.signs 7 0x7196917676839172863261322130)) = box12112_16_gram86_run0 := by decide +kernel

private theorem box12112_16_gram86_run : box12112_16_gram78_right.bind (run row12112Orientation.signs 7 0x7196917676839172863261322130) = box12112_16_gram86_run0 :=
  box12112_16_gram86_run0_eq

def box12112_16_gram86 : Tree 12 := .close 7 0x7196917676839172863261322130
private theorem box12112_16_gram86_checked : box12112_16_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram78_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram86_run (by decide +kernel)

def box12112_16_gram78 : Tree 12 := .split 0 0x0 2 3 (34954028040802) box12112_16_gram79 box12112_16_gram86
private theorem box12112_16_gram78_checked : box12112_16_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram76_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram78_run box12112_16_gram78_left_eq box12112_16_gram78_right_eq box12112_16_gram79_checked box12112_16_gram86_checked

def box12112_16_gram76 : Tree 12 := .split 2 0x72636130 2 8 (-181925754823351) box12112_16_gram77 box12112_16_gram78
private theorem box12112_16_gram76_checked : box12112_16_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram74_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram76_run box12112_16_gram76_left_eq box12112_16_gram76_right_eq box12112_16_gram77_checked box12112_16_gram78_checked

def box12112_16_gram74 : Tree 12 := .split 3 0x728360322130 3 6 (-55696100988785) box12112_16_gram75 box12112_16_gram76
private theorem box12112_16_gram74_checked : box12112_16_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram73_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram74_run box12112_16_gram74_left_eq box12112_16_gram74_right_eq box12112_16_gram75_checked box12112_16_gram76_checked

private def box12112_16_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram73_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram87_run0 : Option (Grid 12) := box12112_16_gram87_run0Rows.map Grid.ofRows
private theorem box12112_16_gram87_run0_eq : (box12112_16_gram73_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram87_run0 := by decide +kernel

private theorem box12112_16_gram87_run : box12112_16_gram73_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram87_run0 :=
  box12112_16_gram87_run0_eq

def box12112_16_gram87 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram87_checked : box12112_16_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram73_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram87_run (by decide +kernel)

def box12112_16_gram73 : Tree 12 := .split 0 0x0 2 3 (47677021683513) box12112_16_gram74 box12112_16_gram87
theorem box12112_16_gram73_checked : box12112_16_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram72_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram73_run box12112_16_gram73_left_eq box12112_16_gram73_right_eq box12112_16_gram74_checked box12112_16_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
