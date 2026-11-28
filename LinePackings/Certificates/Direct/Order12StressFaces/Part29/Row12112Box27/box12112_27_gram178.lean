module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_27_gram178_run : box12112_27_gram177_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram177_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram177_left

private def box12112_27_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram177_left 0 0 3 6 (-3022811876381) false).map Grid.toRows)
private def box12112_27_gram178_left : Option (Grid 12) := box12112_27_gram178_leftRows.map Grid.ofRows
private theorem box12112_27_gram178_left_eq : splitChild? row12112Orientation.signs box12112_27_gram177_left 0 0 3 6 (-3022811876381) false = box12112_27_gram178_left := by decide +kernel

private def box12112_27_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram177_left 0 0 3 6 (-3022811876381) true).map Grid.toRows)
private def box12112_27_gram178_right : Option (Grid 12) := box12112_27_gram178_rightRows.map Grid.ofRows
private theorem box12112_27_gram178_right_eq : splitChild? row12112Orientation.signs box12112_27_gram177_left 0 0 3 6 (-3022811876381) true = box12112_27_gram178_right := by decide +kernel

private def box12112_27_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram178_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_27_gram179_run0 : Option (Grid 12) := box12112_27_gram179_run0Rows.map Grid.ofRows
private theorem box12112_27_gram179_run0_eq : (box12112_27_gram178_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_27_gram179_run0 := by decide +kernel

private theorem box12112_27_gram179_run : box12112_27_gram178_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_27_gram179_run0 :=
  box12112_27_gram179_run0_eq

private def box12112_27_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram179_run0 0 0 2 8 (-183718291067537) false).map Grid.toRows)
private def box12112_27_gram179_left : Option (Grid 12) := box12112_27_gram179_leftRows.map Grid.ofRows
private theorem box12112_27_gram179_left_eq : splitChild? row12112Orientation.signs box12112_27_gram179_run0 0 0 2 8 (-183718291067537) false = box12112_27_gram179_left := by decide +kernel

private def box12112_27_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram179_run0 0 0 2 8 (-183718291067537) true).map Grid.toRows)
private def box12112_27_gram179_right : Option (Grid 12) := box12112_27_gram179_rightRows.map Grid.ofRows
private theorem box12112_27_gram179_right_eq : splitChild? row12112Orientation.signs box12112_27_gram179_run0 0 0 2 8 (-183718291067537) true = box12112_27_gram179_right := by decide +kernel

private def box12112_27_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram179_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram180_run0 : Option (Grid 12) := box12112_27_gram180_run0Rows.map Grid.ofRows
private theorem box12112_27_gram180_run0_eq : (box12112_27_gram179_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram180_run0 := by decide +kernel

private theorem box12112_27_gram180_run : box12112_27_gram179_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram180_run0 :=
  box12112_27_gram180_run0_eq

def box12112_27_gram180 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram180_checked : box12112_27_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram179_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram180_run (by decide +kernel)

private theorem box12112_27_gram181_run : box12112_27_gram179_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram179_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram179_right

private def box12112_27_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram179_right 0 0 2 3 (43913227053294) false).map Grid.toRows)
private def box12112_27_gram181_left : Option (Grid 12) := box12112_27_gram181_leftRows.map Grid.ofRows
private theorem box12112_27_gram181_left_eq : splitChild? row12112Orientation.signs box12112_27_gram179_right 0 0 2 3 (43913227053294) false = box12112_27_gram181_left := by decide +kernel

private def box12112_27_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram179_right 0 0 2 3 (43913227053294) true).map Grid.toRows)
private def box12112_27_gram181_right : Option (Grid 12) := box12112_27_gram181_rightRows.map Grid.ofRows
private theorem box12112_27_gram181_right_eq : splitChild? row12112Orientation.signs box12112_27_gram179_right 0 0 2 3 (43913227053294) true = box12112_27_gram181_right := by decide +kernel

private def box12112_27_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram181_left.bind (run row12112Orientation.signs 8 0xb372b263b37291729286728386322130))).map Grid.toRows)
private def box12112_27_gram182_run0 : Option (Grid 12) := box12112_27_gram182_run0Rows.map Grid.ofRows
private theorem box12112_27_gram182_run0_eq : (box12112_27_gram181_left.bind (run row12112Orientation.signs 8 0xb372b263b37291729286728386322130)) = box12112_27_gram182_run0 := by decide +kernel

private theorem box12112_27_gram182_run : box12112_27_gram181_left.bind (run row12112Orientation.signs 8 0xb372b263b37291729286728386322130) = box12112_27_gram182_run0 :=
  box12112_27_gram182_run0_eq

private def box12112_27_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram182_run0 0 0 3 6 (-14799633971490) false).map Grid.toRows)
private def box12112_27_gram182_left : Option (Grid 12) := box12112_27_gram182_leftRows.map Grid.ofRows
private theorem box12112_27_gram182_left_eq : splitChild? row12112Orientation.signs box12112_27_gram182_run0 0 0 3 6 (-14799633971490) false = box12112_27_gram182_left := by decide +kernel

private def box12112_27_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram182_run0 0 0 3 6 (-14799633971490) true).map Grid.toRows)
private def box12112_27_gram182_right : Option (Grid 12) := box12112_27_gram182_rightRows.map Grid.ofRows
private theorem box12112_27_gram182_right_eq : splitChild? row12112Orientation.signs box12112_27_gram182_run0 0 0 3 6 (-14799633971490) true = box12112_27_gram182_right := by decide +kernel

private def box12112_27_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram182_left.bind (run row12112Orientation.signs 7 0xa194917676838673863265326132))).map Grid.toRows)
private def box12112_27_gram183_run0 : Option (Grid 12) := box12112_27_gram183_run0Rows.map Grid.ofRows
private theorem box12112_27_gram183_run0_eq : (box12112_27_gram182_left.bind (run row12112Orientation.signs 7 0xa194917676838673863265326132)) = box12112_27_gram183_run0 := by decide +kernel

private theorem box12112_27_gram183_run : box12112_27_gram182_left.bind (run row12112Orientation.signs 7 0xa194917676838673863265326132) = box12112_27_gram183_run0 :=
  box12112_27_gram183_run0_eq

private def box12112_27_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram183_run0 0 0 2 8 (-173747900814384) false).map Grid.toRows)
private def box12112_27_gram183_left : Option (Grid 12) := box12112_27_gram183_leftRows.map Grid.ofRows
private theorem box12112_27_gram183_left_eq : splitChild? row12112Orientation.signs box12112_27_gram183_run0 0 0 2 8 (-173747900814384) false = box12112_27_gram183_left := by decide +kernel

private def box12112_27_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram183_run0 0 0 2 8 (-173747900814384) true).map Grid.toRows)
private def box12112_27_gram183_right : Option (Grid 12) := box12112_27_gram183_rightRows.map Grid.ofRows
private theorem box12112_27_gram183_right_eq : splitChild? row12112Orientation.signs box12112_27_gram183_run0 0 0 2 8 (-173747900814384) true = box12112_27_gram183_right := by decide +kernel

private def box12112_27_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram183_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram184_run0 : Option (Grid 12) := box12112_27_gram184_run0Rows.map Grid.ofRows
private theorem box12112_27_gram184_run0_eq : (box12112_27_gram183_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram184_run0 := by decide +kernel

private theorem box12112_27_gram184_run : box12112_27_gram183_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram184_run0 :=
  box12112_27_gram184_run0_eq

def box12112_27_gram184 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram184_checked : box12112_27_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram183_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram184_run (by decide +kernel)

private def box12112_27_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram183_right.bind (run row12112Orientation.signs 14 0x40314391917293658163619771639582619791729286728575635082))).map Grid.toRows)
private def box12112_27_gram185_run0 : Option (Grid 12) := box12112_27_gram185_run0Rows.map Grid.ofRows
private theorem box12112_27_gram185_run0_eq : (box12112_27_gram183_right.bind (run row12112Orientation.signs 14 0x40314391917293658163619771639582619791729286728575635082)) = box12112_27_gram185_run0 := by decide +kernel

private theorem box12112_27_gram185_run : box12112_27_gram183_right.bind (run row12112Orientation.signs 14 0x40314391917293658163619771639582619791729286728575635082) = box12112_27_gram185_run0 :=
  box12112_27_gram185_run0_eq

private def box12112_27_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram185_run0 0 0 2 3 (36071655895749) false).map Grid.toRows)
private def box12112_27_gram185_left : Option (Grid 12) := box12112_27_gram185_leftRows.map Grid.ofRows
private theorem box12112_27_gram185_left_eq : splitChild? row12112Orientation.signs box12112_27_gram185_run0 0 0 2 3 (36071655895749) false = box12112_27_gram185_left := by decide +kernel

private def box12112_27_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram185_run0 0 0 2 3 (36071655895749) true).map Grid.toRows)
private def box12112_27_gram185_right : Option (Grid 12) := box12112_27_gram185_rightRows.map Grid.ofRows
private theorem box12112_27_gram185_right_eq : splitChild? row12112Orientation.signs box12112_27_gram185_run0 0 0 2 3 (36071655895749) true = box12112_27_gram185_right := by decide +kernel

private def box12112_27_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram185_left.bind (run row12112Orientation.signs 32 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321432174ba4398a3b76197b38772859365a194a9849783b4837483b873b26342632163a2539582b372a17275329271a341a7214321849043986197b387429693659065a1949783b873b2639582a17271326481408192719071a72184902163a1727132703240819071a3b76197b38781969176a2857285a875936590659783b372b8327632753265327132703284919071a7216197b38781969176a2857285936575837283b2639582538250626052b83265328132713261328032603292712130))).map Grid.toRows)
private def box12112_27_gram186_run0 : Option (Grid 12) := box12112_27_gram186_run0Rows.map Grid.ofRows
private theorem box12112_27_gram186_run0_eq : (box12112_27_gram185_left.bind (run row12112Orientation.signs 32 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321432174ba4398a3b76197b38772859365a194a9849783b4837483b873b26342632163a2539582b372a17275329271a341a7214321849043986197b387429693659065a1949783b873b2639582a17271326481408192719071a72184902163a1727132703240819071a3b76197b38781969176a2857285a875936590659783b372b8327632753265327132703284919071a7216197b38781969176a2857285936575837283b2639582538250626052b83265328132713261328032603292712130)) = box12112_27_gram186_run0 := by decide +kernel

private def box12112_27_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram186_run0.bind (run row12112Orientation.signs 32 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321432174ba4398a3b76197b38772859365a194a9849783b4837483b873b26342632163a2539582b372a17275329271a341a7214321849043986197b387429693659065a1949783b873b2639582a17271326481408192719071a72184902163a1727132703240819071a3b76197b38781969176a2857285a875936590659783b372))).map Grid.toRows)
private def box12112_27_gram186_run32 : Option (Grid 12) := box12112_27_gram186_run32Rows.map Grid.ofRows
private theorem box12112_27_gram186_run32_eq : (box12112_27_gram186_run0.bind (run row12112Orientation.signs 32 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321432174ba4398a3b76197b38772859365a194a9849783b4837483b873b26342632163a2539582b372a17275329271a341a7214321849043986197b387429693659065a1949783b873b2639582a17271326481408192719071a72184902163a1727132703240819071a3b76197b38781969176a2857285a875936590659783b372)) = box12112_27_gram186_run32 := by decide +kernel

private def box12112_27_gram186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram186_run32.bind (run row12112Orientation.signs 32 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321432174ba4398a3b76197b38772859365a194a9849783b4837483b873b26342632163a2539582b372a17275329271a341a7214321849043986197b38742969365))).map Grid.toRows)
private def box12112_27_gram186_run64 : Option (Grid 12) := box12112_27_gram186_run64Rows.map Grid.ofRows
private theorem box12112_27_gram186_run64_eq : (box12112_27_gram186_run32.bind (run row12112Orientation.signs 32 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321432174ba4398a3b76197b38772859365a194a9849783b4837483b873b26342632163a2539582b372a17275329271a341a7214321849043986197b38742969365)) = box12112_27_gram186_run64 := by decide +kernel

private def box12112_27_gram186_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram186_run64.bind (run row12112Orientation.signs 32 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321))).map Grid.toRows)
private def box12112_27_gram186_run96 : Option (Grid 12) := box12112_27_gram186_run96Rows.map Grid.ofRows
private theorem box12112_27_gram186_run96_eq : (box12112_27_gram186_run64.bind (run row12112Orientation.signs 32 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321)) = box12112_27_gram186_run96 := by decide +kernel

private def box12112_27_gram186_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram186_run96.bind (run row12112Orientation.signs 5 0xa1949174a964a163a653))).map Grid.toRows)
private def box12112_27_gram186_run128 : Option (Grid 12) := box12112_27_gram186_run128Rows.map Grid.ofRows
private theorem box12112_27_gram186_run128_eq : (box12112_27_gram186_run96.bind (run row12112Orientation.signs 5 0xa1949174a964a163a653)) = box12112_27_gram186_run128 := by decide +kernel

private theorem box12112_27_gram186_run : box12112_27_gram185_left.bind (run row12112Orientation.signs 133 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321432174ba4398a3b76197b38772859365a194a9849783b4837483b873b26342632163a2539582b372a17275329271a341a7214321849043986197b387429693659065a1949783b873b2639582a17271326481408192719071a72184902163a1727132703240819071a3b76197b38781969176a2857285a875936590659783b372b8327632753265327132703284919071a7216197b38781969176a2857285936575837283b2639582538250626052b83265328132713261328032603292712130) = box12112_27_gram186_run128 :=
  run_from_eq row12112Orientation.signs 32 101 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321432174ba4398a3b76197b38772859365a194a9849783b4837483b873b26342632163a2539582b372a17275329271a341a7214321849043986197b387429693659065a1949783b873b2639582a17271326481408192719071a72184902163a1727132703240819071a3b76197b38781969176a2857285a875936590659783b372b8327632753265327132703284919071a7216197b38781969176a2857285936575837283b2639582538250626052b83265328132713261328032603292712130 box12112_27_gram186_run0_eq (run_from_eq row12112Orientation.signs 32 69 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321432174ba4398a3b76197b38772859365a194a9849783b4837483b873b26342632163a2539582b372a17275329271a341a7214321849043986197b387429693659065a1949783b873b2639582a17271326481408192719071a72184902163a1727132703240819071a3b76197b38781969176a2857285a875936590659783b372 box12112_27_gram186_run32_eq (run_from_eq row12112Orientation.signs 32 37 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321432174ba4398a3b76197b38772859365a194a9849783b4837483b873b26342632163a2539582b372a17275329271a341a7214321849043986197b38742969365 box12112_27_gram186_run64_eq (run_from_eq row12112Orientation.signs 32 5 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321 box12112_27_gram186_run96_eq (box12112_27_gram186_run128_eq))))

def box12112_27_gram186 : Tree 12 := .close 133 0xa1949174a964a163a653a64374a243a2a972a372a342a732a6327432643292714271a321432174ba61979176a194a96497834263a1632163a653a253a372a732b432643271324271a321432174ba4398a3b76197b38772859365a194a9849783b4837483b873b26342632163a2539582b372a17275329271a341a7214321849043986197b387429693659065a1949783b873b2639582a17271326481408192719071a72184902163a1727132703240819071a3b76197b38781969176a2857285a875936590659783b372b8327632753265327132703284919071a7216197b38781969176a2857285936575837283b2639582538250626052b83265328132713261328032603292712130
private theorem box12112_27_gram186_checked : box12112_27_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram185_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram186_run (by decide +kernel)

private def box12112_27_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram185_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram187_run0 : Option (Grid 12) := box12112_27_gram187_run0Rows.map Grid.ofRows
private theorem box12112_27_gram187_run0_eq : (box12112_27_gram185_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram187_run0 := by decide +kernel

private theorem box12112_27_gram187_run : box12112_27_gram185_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram187_run0 :=
  box12112_27_gram187_run0_eq

def box12112_27_gram187 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram187_checked : box12112_27_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram185_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram187_run (by decide +kernel)

def box12112_27_gram185 : Tree 12 := .split 14 0x40314391917293658163619771639582619791729286728575635082 2 3 (36071655895749) box12112_27_gram186 box12112_27_gram187
private theorem box12112_27_gram185_checked : box12112_27_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram183_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram185_run box12112_27_gram185_left_eq box12112_27_gram185_right_eq box12112_27_gram186_checked box12112_27_gram187_checked

def box12112_27_gram183 : Tree 12 := .split 7 0xa194917676838673863265326132 2 8 (-173747900814384) box12112_27_gram184 box12112_27_gram185
private theorem box12112_27_gram183_checked : box12112_27_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram182_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram183_run box12112_27_gram183_left_eq box12112_27_gram183_right_eq box12112_27_gram184_checked box12112_27_gram185_checked

private def box12112_27_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram182_right.bind (run row12112Orientation.signs 19 0xb387b863b387b863b387b863b387b863b387b863b387b863b387b863b387b863768386736532))).map Grid.toRows)
private def box12112_27_gram188_run0 : Option (Grid 12) := box12112_27_gram188_run0Rows.map Grid.ofRows
private theorem box12112_27_gram188_run0_eq : (box12112_27_gram182_right.bind (run row12112Orientation.signs 19 0xb387b863b387b863b387b863b387b863b387b863b387b863b387b863b387b863768386736532)) = box12112_27_gram188_run0 := by decide +kernel

private theorem box12112_27_gram188_run : box12112_27_gram182_right.bind (run row12112Orientation.signs 19 0xb387b863b387b863b387b863b387b863b387b863b387b863b387b863b387b863768386736532) = box12112_27_gram188_run0 :=
  box12112_27_gram188_run0_eq

private def box12112_27_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram188_run0 0 0 2 8 (-173747900814384) false).map Grid.toRows)
private def box12112_27_gram188_left : Option (Grid 12) := box12112_27_gram188_leftRows.map Grid.ofRows
private theorem box12112_27_gram188_left_eq : splitChild? row12112Orientation.signs box12112_27_gram188_run0 0 0 2 8 (-173747900814384) false = box12112_27_gram188_left := by decide +kernel

private def box12112_27_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram188_run0 0 0 2 8 (-173747900814384) true).map Grid.toRows)
private def box12112_27_gram188_right : Option (Grid 12) := box12112_27_gram188_rightRows.map Grid.ofRows
private theorem box12112_27_gram188_right_eq : splitChild? row12112Orientation.signs box12112_27_gram188_run0 0 0 2 8 (-173747900814384) true = box12112_27_gram188_right := by decide +kernel

private def box12112_27_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram188_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram189_run0 : Option (Grid 12) := box12112_27_gram189_run0Rows.map Grid.ofRows
private theorem box12112_27_gram189_run0_eq : (box12112_27_gram188_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram189_run0 := by decide +kernel

private theorem box12112_27_gram189_run : box12112_27_gram188_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram189_run0 :=
  box12112_27_gram189_run0_eq

def box12112_27_gram189 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram189_checked : box12112_27_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram188_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram189_run (by decide +kernel)

private def box12112_27_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram188_right.bind (run row12112Orientation.signs 6 0x928672857563b26353825082))).map Grid.toRows)
private def box12112_27_gram190_run0 : Option (Grid 12) := box12112_27_gram190_run0Rows.map Grid.ofRows
private theorem box12112_27_gram190_run0_eq : (box12112_27_gram188_right.bind (run row12112Orientation.signs 6 0x928672857563b26353825082)) = box12112_27_gram190_run0 := by decide +kernel

private theorem box12112_27_gram190_run : box12112_27_gram188_right.bind (run row12112Orientation.signs 6 0x928672857563b26353825082) = box12112_27_gram190_run0 :=
  box12112_27_gram190_run0_eq

private def box12112_27_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram190_run0 0 0 2 3 (36071655895749) false).map Grid.toRows)
private def box12112_27_gram190_left : Option (Grid 12) := box12112_27_gram190_leftRows.map Grid.ofRows
private theorem box12112_27_gram190_left_eq : splitChild? row12112Orientation.signs box12112_27_gram190_run0 0 0 2 3 (36071655895749) false = box12112_27_gram190_left := by decide +kernel

private def box12112_27_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram190_run0 0 0 2 3 (36071655895749) true).map Grid.toRows)
private def box12112_27_gram190_right : Option (Grid 12) := box12112_27_gram190_rightRows.map Grid.ofRows
private theorem box12112_27_gram190_right_eq : splitChild? row12112Orientation.signs box12112_27_gram190_run0 0 0 2 3 (36071655895749) true = box12112_27_gram190_right := by decide +kernel

private def box12112_27_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram190_left.bind (run row12112Orientation.signs 32 0x10a5a165a06561a4a194a6b3a653b372a3729172a7327132a251a941a321a1502150a31051baa0b8a3b7b1a5a285a194b563b263b063b872b372b1329271a051a941a721a850a150a0b8a8b5a285b563b2635163b063b082b872b3729172619792868673b263b3727632b263b163b3727285b263b3729172753271329271a051928672858673b263b372a0527632753265327285a19475837283b26351635382b3729172506286326532713261325132803260322130))).map Grid.toRows)
private def box12112_27_gram191_run0 : Option (Grid 12) := box12112_27_gram191_run0Rows.map Grid.ofRows
private theorem box12112_27_gram191_run0_eq : (box12112_27_gram190_left.bind (run row12112Orientation.signs 32 0x10a5a165a06561a4a194a6b3a653b372a3729172a7327132a251a941a321a1502150a31051baa0b8a3b7b1a5a285a194b563b263b063b872b372b1329271a051a941a721a850a150a0b8a8b5a285b563b2635163b063b082b872b3729172619792868673b263b3727632b263b163b3727285b263b3729172753271329271a051928672858673b263b372a0527632753265327285a19475837283b26351635382b3729172506286326532713261325132803260322130)) = box12112_27_gram191_run0 := by decide +kernel

private def box12112_27_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram191_run0.bind (run row12112Orientation.signs 32 0x10a5a165a06561a4a194a6b3a653b372a3729172a7327132a251a941a321a1502150a31051baa0b8a3b7b1a5a285a194b563b263b063b872b372b1329271a051a941a721a850a150a0b8a8b5a285b563b2635163b063b082b872b3729172619792868673b263b3727632b263b163b3727285b263b372))).map Grid.toRows)
private def box12112_27_gram191_run32 : Option (Grid 12) := box12112_27_gram191_run32Rows.map Grid.ofRows
private theorem box12112_27_gram191_run32_eq : (box12112_27_gram191_run0.bind (run row12112Orientation.signs 32 0x10a5a165a06561a4a194a6b3a653b372a3729172a7327132a251a941a321a1502150a31051baa0b8a3b7b1a5a285a194b563b263b063b872b372b1329271a051a941a721a850a150a0b8a8b5a285b563b2635163b063b082b872b3729172619792868673b263b3727632b263b163b3727285b263b372)) = box12112_27_gram191_run32 := by decide +kernel

private def box12112_27_gram191_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram191_run32.bind (run row12112Orientation.signs 27 0x10a5a165a06561a4a194a6b3a653b372a3729172a7327132a251a941a321a1502150a31051baa0b8a3b7b1a5a285a194b563b263b063))).map Grid.toRows)
private def box12112_27_gram191_run64 : Option (Grid 12) := box12112_27_gram191_run64Rows.map Grid.ofRows
private theorem box12112_27_gram191_run64_eq : (box12112_27_gram191_run32.bind (run row12112Orientation.signs 27 0x10a5a165a06561a4a194a6b3a653b372a3729172a7327132a251a941a321a1502150a31051baa0b8a3b7b1a5a285a194b563b263b063)) = box12112_27_gram191_run64 := by decide +kernel

private theorem box12112_27_gram191_run : box12112_27_gram190_left.bind (run row12112Orientation.signs 91 0x10a5a165a06561a4a194a6b3a653b372a3729172a7327132a251a941a321a1502150a31051baa0b8a3b7b1a5a285a194b563b263b063b872b372b1329271a051a941a721a850a150a0b8a8b5a285b563b2635163b063b082b872b3729172619792868673b263b3727632b263b163b3727285b263b3729172753271329271a051928672858673b263b372a0527632753265327285a19475837283b26351635382b3729172506286326532713261325132803260322130) = box12112_27_gram191_run64 :=
  run_from_eq row12112Orientation.signs 32 59 0x10a5a165a06561a4a194a6b3a653b372a3729172a7327132a251a941a321a1502150a31051baa0b8a3b7b1a5a285a194b563b263b063b872b372b1329271a051a941a721a850a150a0b8a8b5a285b563b2635163b063b082b872b3729172619792868673b263b3727632b263b163b3727285b263b3729172753271329271a051928672858673b263b372a0527632753265327285a19475837283b26351635382b3729172506286326532713261325132803260322130 box12112_27_gram191_run0_eq (run_from_eq row12112Orientation.signs 32 27 0x10a5a165a06561a4a194a6b3a653b372a3729172a7327132a251a941a321a1502150a31051baa0b8a3b7b1a5a285a194b563b263b063b872b372b1329271a051a941a721a850a150a0b8a8b5a285b563b2635163b063b082b872b3729172619792868673b263b3727632b263b163b3727285b263b372 box12112_27_gram191_run32_eq (box12112_27_gram191_run64_eq))

def box12112_27_gram191 : Tree 12 := .close 91 0x10a5a165a06561a4a194a6b3a653b372a3729172a7327132a251a941a321a1502150a31051baa0b8a3b7b1a5a285a194b563b263b063b872b372b1329271a051a941a721a850a150a0b8a8b5a285b563b2635163b063b082b872b3729172619792868673b263b3727632b263b163b3727285b263b3729172753271329271a051928672858673b263b372a0527632753265327285a19475837283b26351635382b3729172506286326532713261325132803260322130
private theorem box12112_27_gram191_checked : box12112_27_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram190_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram191_run (by decide +kernel)

private def box12112_27_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram190_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram192_run0 : Option (Grid 12) := box12112_27_gram192_run0Rows.map Grid.ofRows
private theorem box12112_27_gram192_run0_eq : (box12112_27_gram190_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram192_run0 := by decide +kernel

private theorem box12112_27_gram192_run : box12112_27_gram190_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram192_run0 :=
  box12112_27_gram192_run0_eq

def box12112_27_gram192 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram192_checked : box12112_27_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram190_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram192_run (by decide +kernel)

def box12112_27_gram190 : Tree 12 := .split 6 0x928672857563b26353825082 2 3 (36071655895749) box12112_27_gram191 box12112_27_gram192
private theorem box12112_27_gram190_checked : box12112_27_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram188_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram190_run box12112_27_gram190_left_eq box12112_27_gram190_right_eq box12112_27_gram191_checked box12112_27_gram192_checked

def box12112_27_gram188 : Tree 12 := .split 19 0xb387b863b387b863b387b863b387b863b387b863b387b863b387b863b387b863768386736532 2 8 (-173747900814384) box12112_27_gram189 box12112_27_gram190
private theorem box12112_27_gram188_checked : box12112_27_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram182_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram188_run box12112_27_gram188_left_eq box12112_27_gram188_right_eq box12112_27_gram189_checked box12112_27_gram190_checked

def box12112_27_gram182 : Tree 12 := .split 8 0xb372b263b37291729286728386322130 3 6 (-14799633971490) box12112_27_gram183 box12112_27_gram188
private theorem box12112_27_gram182_checked : box12112_27_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram181_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram182_run box12112_27_gram182_left_eq box12112_27_gram182_right_eq box12112_27_gram183_checked box12112_27_gram188_checked

private def box12112_27_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram181_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram193_run0 : Option (Grid 12) := box12112_27_gram193_run0Rows.map Grid.ofRows
private theorem box12112_27_gram193_run0_eq : (box12112_27_gram181_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram193_run0 := by decide +kernel

private theorem box12112_27_gram193_run : box12112_27_gram181_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram193_run0 :=
  box12112_27_gram193_run0_eq

def box12112_27_gram193 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram193_checked : box12112_27_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram181_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram193_run (by decide +kernel)

def box12112_27_gram181 : Tree 12 := .split 0 0x0 2 3 (43913227053294) box12112_27_gram182 box12112_27_gram193
private theorem box12112_27_gram181_checked : box12112_27_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram179_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram181_run box12112_27_gram181_left_eq box12112_27_gram181_right_eq box12112_27_gram182_checked box12112_27_gram193_checked

def box12112_27_gram179 : Tree 12 := .split 1 0x8673 2 8 (-183718291067537) box12112_27_gram180 box12112_27_gram181
private theorem box12112_27_gram179_checked : box12112_27_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram178_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram179_run box12112_27_gram179_left_eq box12112_27_gram179_right_eq box12112_27_gram180_checked box12112_27_gram181_checked

private theorem box12112_27_gram194_run : box12112_27_gram178_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram178_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram178_right

private def box12112_27_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram178_right 0 0 2 8 (-186368748198402) false).map Grid.toRows)
private def box12112_27_gram194_left : Option (Grid 12) := box12112_27_gram194_leftRows.map Grid.ofRows
private theorem box12112_27_gram194_left_eq : splitChild? row12112Orientation.signs box12112_27_gram178_right 0 0 2 8 (-186368748198402) false = box12112_27_gram194_left := by decide +kernel

private def box12112_27_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram178_right 0 0 2 8 (-186368748198402) true).map Grid.toRows)
private def box12112_27_gram194_right : Option (Grid 12) := box12112_27_gram194_rightRows.map Grid.ofRows
private theorem box12112_27_gram194_right_eq : splitChild? row12112Orientation.signs box12112_27_gram178_right 0 0 2 8 (-186368748198402) true = box12112_27_gram194_right := by decide +kernel

private def box12112_27_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram194_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram195_run0 : Option (Grid 12) := box12112_27_gram195_run0Rows.map Grid.ofRows
private theorem box12112_27_gram195_run0_eq : (box12112_27_gram194_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram195_run0 := by decide +kernel

private theorem box12112_27_gram195_run : box12112_27_gram194_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram195_run0 :=
  box12112_27_gram195_run0_eq

def box12112_27_gram195 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram195_checked : box12112_27_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram194_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram195_run (by decide +kernel)

private theorem box12112_27_gram196_run : box12112_27_gram194_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram194_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram194_right

private def box12112_27_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram194_right 0 0 2 3 (43946361586566) false).map Grid.toRows)
private def box12112_27_gram196_left : Option (Grid 12) := box12112_27_gram196_leftRows.map Grid.ofRows
private theorem box12112_27_gram196_left_eq : splitChild? row12112Orientation.signs box12112_27_gram194_right 0 0 2 3 (43946361586566) false = box12112_27_gram196_left := by decide +kernel

private def box12112_27_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram194_right 0 0 2 3 (43946361586566) true).map Grid.toRows)
private def box12112_27_gram196_right : Option (Grid 12) := box12112_27_gram196_rightRows.map Grid.ofRows
private theorem box12112_27_gram196_right_eq : splitChild? row12112Orientation.signs box12112_27_gram194_right 0 0 2 3 (43946361586566) true = box12112_27_gram196_right := by decide +kernel

private def box12112_27_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram196_left.bind (run row12112Orientation.signs 3 0x7283b1738632))).map Grid.toRows)
private def box12112_27_gram197_run0 : Option (Grid 12) := box12112_27_gram197_run0Rows.map Grid.ofRows
private theorem box12112_27_gram197_run0_eq : (box12112_27_gram196_left.bind (run row12112Orientation.signs 3 0x7283b1738632)) = box12112_27_gram197_run0 := by decide +kernel

private theorem box12112_27_gram197_run : box12112_27_gram196_left.bind (run row12112Orientation.signs 3 0x7283b1738632) = box12112_27_gram197_run0 :=
  box12112_27_gram197_run0_eq

private def box12112_27_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram197_run0 0 0 3 6 (8754010218727) false).map Grid.toRows)
private def box12112_27_gram197_left : Option (Grid 12) := box12112_27_gram197_leftRows.map Grid.ofRows
private theorem box12112_27_gram197_left_eq : splitChild? row12112Orientation.signs box12112_27_gram197_run0 0 0 3 6 (8754010218727) false = box12112_27_gram197_left := by decide +kernel

private def box12112_27_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram197_run0 0 0 3 6 (8754010218727) true).map Grid.toRows)
private def box12112_27_gram197_right : Option (Grid 12) := box12112_27_gram197_rightRows.map Grid.ofRows
private theorem box12112_27_gram197_right_eq : splitChild? row12112Orientation.signs box12112_27_gram197_run0 0 0 3 6 (8754010218727) true = box12112_27_gram197_right := by decide +kernel

private def box12112_27_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram197_left.bind (run row12112Orientation.signs 4 0x5062863276326532))).map Grid.toRows)
private def box12112_27_gram198_run0 : Option (Grid 12) := box12112_27_gram198_run0Rows.map Grid.ofRows
private theorem box12112_27_gram198_run0_eq : (box12112_27_gram197_left.bind (run row12112Orientation.signs 4 0x5062863276326532)) = box12112_27_gram198_run0 := by decide +kernel

private theorem box12112_27_gram198_run : box12112_27_gram197_left.bind (run row12112Orientation.signs 4 0x5062863276326532) = box12112_27_gram198_run0 :=
  box12112_27_gram198_run0_eq

private def box12112_27_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram198_run0 0 0 2 8 (-175073129379817) false).map Grid.toRows)
private def box12112_27_gram198_left : Option (Grid 12) := box12112_27_gram198_leftRows.map Grid.ofRows
private theorem box12112_27_gram198_left_eq : splitChild? row12112Orientation.signs box12112_27_gram198_run0 0 0 2 8 (-175073129379817) false = box12112_27_gram198_left := by decide +kernel

private def box12112_27_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram198_run0 0 0 2 8 (-175073129379817) true).map Grid.toRows)
private def box12112_27_gram198_right : Option (Grid 12) := box12112_27_gram198_rightRows.map Grid.ofRows
private theorem box12112_27_gram198_right_eq : splitChild? row12112Orientation.signs box12112_27_gram198_run0 0 0 2 8 (-175073129379817) true = box12112_27_gram198_right := by decide +kernel

private def box12112_27_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram198_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram199_run0 : Option (Grid 12) := box12112_27_gram199_run0Rows.map Grid.ofRows
private theorem box12112_27_gram199_run0_eq : (box12112_27_gram198_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram199_run0 := by decide +kernel

private theorem box12112_27_gram199_run : box12112_27_gram198_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram199_run0 :=
  box12112_27_gram199_run0_eq

def box12112_27_gram199 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram199_checked : box12112_27_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram198_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram199_run (by decide +kernel)

private def box12112_27_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram198_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b37292868673b2637632b3877285b863756353825082))).map Grid.toRows)
private def box12112_27_gram200_run0 : Option (Grid 12) := box12112_27_gram200_run0Rows.map Grid.ofRows
private theorem box12112_27_gram200_run0_eq : (box12112_27_gram198_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b37292868673b2637632b3877285b863756353825082)) = box12112_27_gram200_run0 := by decide +kernel

private theorem box12112_27_gram200_run : box12112_27_gram198_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b37292868673b2637632b3877285b863756353825082) = box12112_27_gram200_run0 :=
  box12112_27_gram200_run0_eq

private def box12112_27_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram200_run0 0 0 2 3 (36088223162385) false).map Grid.toRows)
private def box12112_27_gram200_left : Option (Grid 12) := box12112_27_gram200_leftRows.map Grid.ofRows
private theorem box12112_27_gram200_left_eq : splitChild? row12112Orientation.signs box12112_27_gram200_run0 0 0 2 3 (36088223162385) false = box12112_27_gram200_left := by decide +kernel

private def box12112_27_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram200_run0 0 0 2 3 (36088223162385) true).map Grid.toRows)
private def box12112_27_gram200_right : Option (Grid 12) := box12112_27_gram200_rightRows.map Grid.ofRows
private theorem box12112_27_gram200_right_eq : splitChild? row12112Orientation.signs box12112_27_gram200_run0 0 0 2 3 (36088223162385) true = box12112_27_gram200_right := by decide +kernel

private def box12112_27_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram200_left.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a2b3a653a253b372b132a321a150a310a0b8a3b7a8b5a285a194b563b263b063b082b872b372a1729172653271329271a051a7219286a8b5a2857285a19472838673b863b5637563b26351635382b37291725062a0528632763265327132613251328032603292712130))).map Grid.toRows)
private def box12112_27_gram201_run0 : Option (Grid 12) := box12112_27_gram201_run0Rows.map Grid.ofRows
private theorem box12112_27_gram201_run0_eq : (box12112_27_gram200_left.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a2b3a653a253b372b132a321a150a310a0b8a3b7a8b5a285a194b563b263b063b082b872b372a1729172653271329271a051a7219286a8b5a2857285a19472838673b863b5637563b26351635382b37291725062a0528632763265327132613251328032603292712130)) = box12112_27_gram201_run0 := by decide +kernel

private def box12112_27_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram201_run0.bind (run row12112Orientation.signs 24 0x21baa1b6b1a5a2b3a653a253b372b132a321a150a310a0b8a3b7a8b5a285a194b563b263b063b082b872b372a1729172))).map Grid.toRows)
private def box12112_27_gram201_run32 : Option (Grid 12) := box12112_27_gram201_run32Rows.map Grid.ofRows
private theorem box12112_27_gram201_run32_eq : (box12112_27_gram201_run0.bind (run row12112Orientation.signs 24 0x21baa1b6b1a5a2b3a653a253b372b132a321a150a310a0b8a3b7a8b5a285a194b563b263b063b082b872b372a1729172)) = box12112_27_gram201_run32 := by decide +kernel

private theorem box12112_27_gram201_run : box12112_27_gram200_left.bind (run row12112Orientation.signs 56 0x21baa1b6b1a5a2b3a653a253b372b132a321a150a310a0b8a3b7a8b5a285a194b563b263b063b082b872b372a1729172653271329271a051a7219286a8b5a2857285a19472838673b863b5637563b26351635382b37291725062a0528632763265327132613251328032603292712130) = box12112_27_gram201_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x21baa1b6b1a5a2b3a653a253b372b132a321a150a310a0b8a3b7a8b5a285a194b563b263b063b082b872b372a1729172653271329271a051a7219286a8b5a2857285a19472838673b863b5637563b26351635382b37291725062a0528632763265327132613251328032603292712130 box12112_27_gram201_run0_eq (box12112_27_gram201_run32_eq)

def box12112_27_gram201 : Tree 12 := .close 56 0x21baa1b6b1a5a2b3a653a253b372b132a321a150a310a0b8a3b7a8b5a285a194b563b263b063b082b872b372a1729172653271329271a051a7219286a8b5a2857285a19472838673b863b5637563b26351635382b37291725062a0528632763265327132613251328032603292712130
private theorem box12112_27_gram201_checked : box12112_27_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram200_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram201_run (by decide +kernel)

private def box12112_27_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram200_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram202_run0 : Option (Grid 12) := box12112_27_gram202_run0Rows.map Grid.ofRows
private theorem box12112_27_gram202_run0_eq : (box12112_27_gram200_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram202_run0 := by decide +kernel

private theorem box12112_27_gram202_run : box12112_27_gram200_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram202_run0 :=
  box12112_27_gram202_run0_eq

def box12112_27_gram202 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram202_checked : box12112_27_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram200_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram202_run (by decide +kernel)

def box12112_27_gram200 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b37292868673b2637632b3877285b863756353825082 2 3 (36088223162385) box12112_27_gram201 box12112_27_gram202
private theorem box12112_27_gram200_checked : box12112_27_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram198_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram200_run box12112_27_gram200_left_eq box12112_27_gram200_right_eq box12112_27_gram201_checked box12112_27_gram202_checked

def box12112_27_gram198 : Tree 12 := .split 4 0x5062863276326532 2 8 (-175073129379817) box12112_27_gram199 box12112_27_gram200
private theorem box12112_27_gram198_checked : box12112_27_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram197_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram198_run box12112_27_gram198_left_eq box12112_27_gram198_right_eq box12112_27_gram199_checked box12112_27_gram200_checked

private def box12112_27_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram197_right.bind (run row12112Orientation.signs 2 0x76326532))).map Grid.toRows)
private def box12112_27_gram203_run0 : Option (Grid 12) := box12112_27_gram203_run0Rows.map Grid.ofRows
private theorem box12112_27_gram203_run0_eq : (box12112_27_gram197_right.bind (run row12112Orientation.signs 2 0x76326532)) = box12112_27_gram203_run0 := by decide +kernel

private theorem box12112_27_gram203_run : box12112_27_gram197_right.bind (run row12112Orientation.signs 2 0x76326532) = box12112_27_gram203_run0 :=
  box12112_27_gram203_run0_eq

private def box12112_27_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram203_run0 0 0 2 8 (-175073129379817) false).map Grid.toRows)
private def box12112_27_gram203_left : Option (Grid 12) := box12112_27_gram203_leftRows.map Grid.ofRows
private theorem box12112_27_gram203_left_eq : splitChild? row12112Orientation.signs box12112_27_gram203_run0 0 0 2 8 (-175073129379817) false = box12112_27_gram203_left := by decide +kernel

private def box12112_27_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram203_run0 0 0 2 8 (-175073129379817) true).map Grid.toRows)
private def box12112_27_gram203_right : Option (Grid 12) := box12112_27_gram203_rightRows.map Grid.ofRows
private theorem box12112_27_gram203_right_eq : splitChild? row12112Orientation.signs box12112_27_gram203_run0 0 0 2 8 (-175073129379817) true = box12112_27_gram203_right := by decide +kernel

private def box12112_27_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram203_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram204_run0 : Option (Grid 12) := box12112_27_gram204_run0Rows.map Grid.ofRows
private theorem box12112_27_gram204_run0_eq : (box12112_27_gram203_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram204_run0 := by decide +kernel

private theorem box12112_27_gram204_run : box12112_27_gram203_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram204_run0 :=
  box12112_27_gram204_run0_eq

def box12112_27_gram204 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram204_checked : box12112_27_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram203_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram204_run (by decide +kernel)

private def box12112_27_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram203_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372928686735062763272857563b2635382b0825082))).map Grid.toRows)
private def box12112_27_gram205_run0 : Option (Grid 12) := box12112_27_gram205_run0Rows.map Grid.ofRows
private theorem box12112_27_gram205_run0_eq : (box12112_27_gram203_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372928686735062763272857563b2635382b0825082)) = box12112_27_gram205_run0 := by decide +kernel

private theorem box12112_27_gram205_run : box12112_27_gram203_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372928686735062763272857563b2635382b0825082) = box12112_27_gram205_run0 :=
  box12112_27_gram205_run0_eq

private def box12112_27_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram205_run0 0 0 2 3 (36088223162385) false).map Grid.toRows)
private def box12112_27_gram205_left : Option (Grid 12) := box12112_27_gram205_leftRows.map Grid.ofRows
private theorem box12112_27_gram205_left_eq : splitChild? row12112Orientation.signs box12112_27_gram205_run0 0 0 2 3 (36088223162385) false = box12112_27_gram205_left := by decide +kernel

private def box12112_27_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram205_run0 0 0 2 3 (36088223162385) true).map Grid.toRows)
private def box12112_27_gram205_right : Option (Grid 12) := box12112_27_gram205_rightRows.map Grid.ofRows
private theorem box12112_27_gram205_right_eq : splitChild? row12112Orientation.signs box12112_27_gram205_run0 0 0 2 3 (36088223162385) true = box12112_27_gram205_right := by decide +kernel

private def box12112_27_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram205_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172b1327132a150a0b89286a8b5728592658673b563b2635163b063b872b372763275326532a05195867285a19472837563b26351635382b37291725062a052b832653271326132513280322130))).map Grid.toRows)
private def box12112_27_gram206_run0 : Option (Grid 12) := box12112_27_gram206_run0Rows.map Grid.ofRows
private theorem box12112_27_gram206_run0_eq : (box12112_27_gram205_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172b1327132a150a0b89286a8b5728592658673b563b2635163b063b872b372763275326532a05195867285a19472837563b26351635382b37291725062a052b832653271326132513280322130)) = box12112_27_gram206_run0 := by decide +kernel

private def box12112_27_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram206_run0.bind (run row12112Orientation.signs 12 0x51bab1a5a194b563b3729172b1327132a150a0b89286a8b5))).map Grid.toRows)
private def box12112_27_gram206_run32 : Option (Grid 12) := box12112_27_gram206_run32Rows.map Grid.ofRows
private theorem box12112_27_gram206_run32_eq : (box12112_27_gram206_run0.bind (run row12112Orientation.signs 12 0x51bab1a5a194b563b3729172b1327132a150a0b89286a8b5)) = box12112_27_gram206_run32 := by decide +kernel

private theorem box12112_27_gram206_run : box12112_27_gram205_left.bind (run row12112Orientation.signs 44 0x51bab1a5a194b563b3729172b1327132a150a0b89286a8b5728592658673b563b2635163b063b872b372763275326532a05195867285a19472837563b26351635382b37291725062a052b832653271326132513280322130) = box12112_27_gram206_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x51bab1a5a194b563b3729172b1327132a150a0b89286a8b5728592658673b563b2635163b063b872b372763275326532a05195867285a19472837563b26351635382b37291725062a052b832653271326132513280322130 box12112_27_gram206_run0_eq (box12112_27_gram206_run32_eq)

def box12112_27_gram206 : Tree 12 := .close 44 0x51bab1a5a194b563b3729172b1327132a150a0b89286a8b5728592658673b563b2635163b063b872b372763275326532a05195867285a19472837563b26351635382b37291725062a052b832653271326132513280322130
private theorem box12112_27_gram206_checked : box12112_27_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram205_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram206_run (by decide +kernel)

private def box12112_27_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram205_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram207_run0 : Option (Grid 12) := box12112_27_gram207_run0Rows.map Grid.ofRows
private theorem box12112_27_gram207_run0_eq : (box12112_27_gram205_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram207_run0 := by decide +kernel

private theorem box12112_27_gram207_run : box12112_27_gram205_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram207_run0 :=
  box12112_27_gram207_run0_eq

def box12112_27_gram207 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram207_checked : box12112_27_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram205_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram207_run (by decide +kernel)

def box12112_27_gram205 : Tree 12 := .split 16 0xb263b372b263b372b263b372928686735062763272857563b2635382b0825082 2 3 (36088223162385) box12112_27_gram206 box12112_27_gram207
private theorem box12112_27_gram205_checked : box12112_27_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram203_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram205_run box12112_27_gram205_left_eq box12112_27_gram205_right_eq box12112_27_gram206_checked box12112_27_gram207_checked

def box12112_27_gram203 : Tree 12 := .split 2 0x76326532 2 8 (-175073129379817) box12112_27_gram204 box12112_27_gram205
private theorem box12112_27_gram203_checked : box12112_27_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram197_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram203_run box12112_27_gram203_left_eq box12112_27_gram203_right_eq box12112_27_gram204_checked box12112_27_gram205_checked

def box12112_27_gram197 : Tree 12 := .split 3 0x7283b1738632 3 6 (8754010218727) box12112_27_gram198 box12112_27_gram203
private theorem box12112_27_gram197_checked : box12112_27_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram196_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram197_run box12112_27_gram197_left_eq box12112_27_gram197_right_eq box12112_27_gram198_checked box12112_27_gram203_checked

private def box12112_27_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram196_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram208_run0 : Option (Grid 12) := box12112_27_gram208_run0Rows.map Grid.ofRows
private theorem box12112_27_gram208_run0_eq : (box12112_27_gram196_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram208_run0 := by decide +kernel

private theorem box12112_27_gram208_run : box12112_27_gram196_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram208_run0 :=
  box12112_27_gram208_run0_eq

def box12112_27_gram208 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram208_checked : box12112_27_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram196_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram208_run (by decide +kernel)

def box12112_27_gram196 : Tree 12 := .split 0 0x0 2 3 (43946361586566) box12112_27_gram197 box12112_27_gram208
private theorem box12112_27_gram196_checked : box12112_27_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram194_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram196_run box12112_27_gram196_left_eq box12112_27_gram196_right_eq box12112_27_gram197_checked box12112_27_gram208_checked

def box12112_27_gram194 : Tree 12 := .split 0 0x0 2 8 (-186368748198402) box12112_27_gram195 box12112_27_gram196
private theorem box12112_27_gram194_checked : box12112_27_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram178_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram194_run box12112_27_gram194_left_eq box12112_27_gram194_right_eq box12112_27_gram195_checked box12112_27_gram196_checked

def box12112_27_gram178 : Tree 12 := .split 0 0x0 3 6 (-3022811876381) box12112_27_gram179 box12112_27_gram194
theorem box12112_27_gram178_checked : box12112_27_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram177_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram178_run box12112_27_gram178_left_eq box12112_27_gram178_right_eq box12112_27_gram179_checked box12112_27_gram194_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
