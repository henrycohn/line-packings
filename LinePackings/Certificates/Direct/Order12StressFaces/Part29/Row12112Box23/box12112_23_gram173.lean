module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_23_gram173_run : box12112_23_gram172_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram172_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram172_left

private def box12112_23_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram172_left 0 0 2 8 (-185448702706802) false).map Grid.toRows)
private def box12112_23_gram173_left : Option (Grid 12) := box12112_23_gram173_leftRows.map Grid.ofRows
private theorem box12112_23_gram173_left_eq : splitChild? row12112Orientation.signs box12112_23_gram172_left 0 0 2 8 (-185448702706802) false = box12112_23_gram173_left := by decide +kernel

private def box12112_23_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram172_left 0 0 2 8 (-185448702706802) true).map Grid.toRows)
private def box12112_23_gram173_right : Option (Grid 12) := box12112_23_gram173_rightRows.map Grid.ofRows
private theorem box12112_23_gram173_right_eq : splitChild? row12112Orientation.signs box12112_23_gram172_left 0 0 2 8 (-185448702706802) true = box12112_23_gram173_right := by decide +kernel

private def box12112_23_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram173_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram174_run0 : Option (Grid 12) := box12112_23_gram174_run0Rows.map Grid.ofRows
private theorem box12112_23_gram174_run0_eq : (box12112_23_gram173_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram174_run0 := by decide +kernel

private theorem box12112_23_gram174_run : box12112_23_gram173_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram174_run0 :=
  box12112_23_gram174_run0_eq

def box12112_23_gram174 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram174_checked : box12112_23_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram173_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram174_run (by decide +kernel)

private theorem box12112_23_gram175_run : box12112_23_gram173_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram173_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram173_right

private def box12112_23_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram173_right 0 0 2 3 (47493810999361) false).map Grid.toRows)
private def box12112_23_gram175_left : Option (Grid 12) := box12112_23_gram175_leftRows.map Grid.ofRows
private theorem box12112_23_gram175_left_eq : splitChild? row12112Orientation.signs box12112_23_gram173_right 0 0 2 3 (47493810999361) false = box12112_23_gram175_left := by decide +kernel

private def box12112_23_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram173_right 0 0 2 3 (47493810999361) true).map Grid.toRows)
private def box12112_23_gram175_right : Option (Grid 12) := box12112_23_gram175_rightRows.map Grid.ofRows
private theorem box12112_23_gram175_right_eq : splitChild? row12112Orientation.signs box12112_23_gram173_right 0 0 2 3 (47493810999361) true = box12112_23_gram175_right := by decide +kernel

private def box12112_23_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram175_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_23_gram176_run0 : Option (Grid 12) := box12112_23_gram176_run0Rows.map Grid.ofRows
private theorem box12112_23_gram176_run0_eq : (box12112_23_gram175_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_23_gram176_run0 := by decide +kernel

private theorem box12112_23_gram176_run : box12112_23_gram175_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_23_gram176_run0 :=
  box12112_23_gram176_run0_eq

private def box12112_23_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram176_run0 0 0 3 6 (-16666236474296) false).map Grid.toRows)
private def box12112_23_gram176_left : Option (Grid 12) := box12112_23_gram176_leftRows.map Grid.ofRows
private theorem box12112_23_gram176_left_eq : splitChild? row12112Orientation.signs box12112_23_gram176_run0 0 0 3 6 (-16666236474296) false = box12112_23_gram176_left := by decide +kernel

private def box12112_23_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram176_run0 0 0 3 6 (-16666236474296) true).map Grid.toRows)
private def box12112_23_gram176_right : Option (Grid 12) := box12112_23_gram176_rightRows.map Grid.ofRows
private theorem box12112_23_gram176_right_eq : splitChild? row12112Orientation.signs box12112_23_gram176_run0 0 0 3 6 (-16666236474296) true = box12112_23_gram176_right := by decide +kernel

private def box12112_23_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram176_left.bind (run row12112Orientation.signs 4 0x7563867376326532))).map Grid.toRows)
private def box12112_23_gram177_run0 : Option (Grid 12) := box12112_23_gram177_run0Rows.map Grid.ofRows
private theorem box12112_23_gram177_run0_eq : (box12112_23_gram176_left.bind (run row12112Orientation.signs 4 0x7563867376326532)) = box12112_23_gram177_run0 := by decide +kernel

private theorem box12112_23_gram177_run : box12112_23_gram176_left.bind (run row12112Orientation.signs 4 0x7563867376326532) = box12112_23_gram177_run0 :=
  box12112_23_gram177_run0_eq

private def box12112_23_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram177_run0 0 0 2 8 (-174062497049349) false).map Grid.toRows)
private def box12112_23_gram177_left : Option (Grid 12) := box12112_23_gram177_leftRows.map Grid.ofRows
private theorem box12112_23_gram177_left_eq : splitChild? row12112Orientation.signs box12112_23_gram177_run0 0 0 2 8 (-174062497049349) false = box12112_23_gram177_left := by decide +kernel

private def box12112_23_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram177_run0 0 0 2 8 (-174062497049349) true).map Grid.toRows)
private def box12112_23_gram177_right : Option (Grid 12) := box12112_23_gram177_rightRows.map Grid.ofRows
private theorem box12112_23_gram177_right_eq : splitChild? row12112Orientation.signs box12112_23_gram177_run0 0 0 2 8 (-174062497049349) true = box12112_23_gram177_right := by decide +kernel

private def box12112_23_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram177_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram178_run0 : Option (Grid 12) := box12112_23_gram178_run0Rows.map Grid.ofRows
private theorem box12112_23_gram178_run0_eq : (box12112_23_gram177_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram178_run0 := by decide +kernel

private theorem box12112_23_gram178_run : box12112_23_gram177_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram178_run0 :=
  box12112_23_gram178_run0_eq

def box12112_23_gram178 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram178_checked : box12112_23_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram177_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram178_run (by decide +kernel)

private def box12112_23_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram177_right.bind (run row12112Orientation.signs 3 0x928672855082))).map Grid.toRows)
private def box12112_23_gram179_run0 : Option (Grid 12) := box12112_23_gram179_run0Rows.map Grid.ofRows
private theorem box12112_23_gram179_run0_eq : (box12112_23_gram177_right.bind (run row12112Orientation.signs 3 0x928672855082)) = box12112_23_gram179_run0 := by decide +kernel

private theorem box12112_23_gram179_run : box12112_23_gram177_right.bind (run row12112Orientation.signs 3 0x928672855082) = box12112_23_gram179_run0 :=
  box12112_23_gram179_run0_eq

private def box12112_23_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram179_run0 0 0 2 3 (36767817250911) false).map Grid.toRows)
private def box12112_23_gram179_left : Option (Grid 12) := box12112_23_gram179_leftRows.map Grid.ofRows
private theorem box12112_23_gram179_left_eq : splitChild? row12112Orientation.signs box12112_23_gram179_run0 0 0 2 3 (36767817250911) false = box12112_23_gram179_left := by decide +kernel

private def box12112_23_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram179_run0 0 0 2 3 (36767817250911) true).map Grid.toRows)
private def box12112_23_gram179_right : Option (Grid 12) := box12112_23_gram179_rightRows.map Grid.ofRows
private theorem box12112_23_gram179_right_eq : splitChild? row12112Orientation.signs box12112_23_gram179_run0 0 0 2 3 (36767817250911) true = box12112_23_gram179_right := by decide +kernel

private def box12112_23_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram179_left.bind (run row12112Orientation.signs 16 0xa194917676327132619791767683728353829172863271326132513280322130))).map Grid.toRows)
private def box12112_23_gram180_run0 : Option (Grid 12) := box12112_23_gram180_run0Rows.map Grid.ofRows
private theorem box12112_23_gram180_run0_eq : (box12112_23_gram179_left.bind (run row12112Orientation.signs 16 0xa194917676327132619791767683728353829172863271326132513280322130)) = box12112_23_gram180_run0 := by decide +kernel

private theorem box12112_23_gram180_run : box12112_23_gram179_left.bind (run row12112Orientation.signs 16 0xa194917676327132619791767683728353829172863271326132513280322130) = box12112_23_gram180_run0 :=
  box12112_23_gram180_run0_eq

private def box12112_23_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram180_run0 0 0 3 6 (-22584324645244) false).map Grid.toRows)
private def box12112_23_gram180_left : Option (Grid 12) := box12112_23_gram180_leftRows.map Grid.ofRows
private theorem box12112_23_gram180_left_eq : splitChild? row12112Orientation.signs box12112_23_gram180_run0 0 0 3 6 (-22584324645244) false = box12112_23_gram180_left := by decide +kernel

private def box12112_23_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram180_run0 0 0 3 6 (-22584324645244) true).map Grid.toRows)
private def box12112_23_gram180_right : Option (Grid 12) := box12112_23_gram180_rightRows.map Grid.ofRows
private theorem box12112_23_gram180_right_eq : splitChild? row12112Orientation.signs box12112_23_gram180_run0 0 0 3 6 (-22584324645244) true = box12112_23_gram180_right := by decide +kernel

private def box12112_23_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram180_left.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a34274324271432174baa7644263a653a253a3724372a742a342a632b432743264324271a321432174ba42632163a253b4326432a3414231a721432142804398a3b7619791769365b263426371632163a2539582b37292714361a341432184904398a3b7619742969783a172648140819271a72184904391408190714051619781969176a2857285a875936590657563b263716351632163958270328491927190716031a721619781969286b3769176a28572857683867375638163506286327632653261326032))).map Grid.toRows)
private def box12112_23_gram181_run0 : Option (Grid 12) := box12112_23_gram181_run0Rows.map Grid.ofRows
private theorem box12112_23_gram181_run0_eq : (box12112_23_gram180_left.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a34274324271432174baa7644263a653a253a3724372a742a342a632b432743264324271a321432174ba42632163a253b4326432a3414231a721432142804398a3b7619791769365b263426371632163a2539582b37292714361a341432184904398a3b7619742969783a172648140819271a72184904391408190714051619781969176a2857285a875936590657563b263716351632163958270328491927190716031a721619781969286b3769176a28572857683867375638163506286327632653261326032)) = box12112_23_gram181_run0 := by decide +kernel

private def box12112_23_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram181_run0.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a34274324271432174baa7644263a653a253a3724372a742a342a632b432743264324271a321432174ba42632163a253b4326432a3414231a721432142804398a3b7619791769365b263426371632163a2539582b37292714361a341432184904398a3b7619742969783a172648140819271a72184904391408190714051619781969176a2857285))).map Grid.toRows)
private def box12112_23_gram181_run32 : Option (Grid 12) := box12112_23_gram181_run32Rows.map Grid.ofRows
private theorem box12112_23_gram181_run32_eq : (box12112_23_gram181_run0.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a34274324271432174baa7644263a653a253a3724372a742a342a632b432743264324271a321432174ba42632163a253b4326432a3414231a721432142804398a3b7619791769365b263426371632163a2539582b37292714361a341432184904398a3b7619742969783a172648140819271a72184904391408190714051619781969176a2857285)) = box12112_23_gram181_run32 := by decide +kernel

private def box12112_23_gram181_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram181_run32.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a34274324271432174baa7644263a653a253a3724372a742a342a632b432743264324271a321432174ba42632163a253b4326432a3414231a721432142804398a3b7619791769365))).map Grid.toRows)
private def box12112_23_gram181_run64 : Option (Grid 12) := box12112_23_gram181_run64Rows.map Grid.ofRows
private theorem box12112_23_gram181_run64_eq : (box12112_23_gram181_run32.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a34274324271432174baa7644263a653a253a3724372a742a342a632b432743264324271a321432174ba42632163a253b4326432a3414231a721432142804398a3b7619791769365)) = box12112_23_gram181_run64 := by decide +kernel

private def box12112_23_gram181_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram181_run64.bind (run row12112Orientation.signs 9 0xa253a24343a2a372a742a342743242714321))).map Grid.toRows)
private def box12112_23_gram181_run96 : Option (Grid 12) := box12112_23_gram181_run96Rows.map Grid.ofRows
private theorem box12112_23_gram181_run96_eq : (box12112_23_gram181_run64.bind (run row12112Orientation.signs 9 0xa253a24343a2a372a742a342743242714321)) = box12112_23_gram181_run96 := by decide +kernel

private theorem box12112_23_gram181_run : box12112_23_gram180_left.bind (run row12112Orientation.signs 105 0xa253a24343a2a372a742a34274324271432174baa7644263a653a253a3724372a742a342a632b432743264324271a321432174ba42632163a253b4326432a3414231a721432142804398a3b7619791769365b263426371632163a2539582b37292714361a341432184904398a3b7619742969783a172648140819271a72184904391408190714051619781969176a2857285a875936590657563b263716351632163958270328491927190716031a721619781969286b3769176a28572857683867375638163506286327632653261326032) = box12112_23_gram181_run96 :=
  run_from_eq row12112Orientation.signs 32 73 0xa253a24343a2a372a742a34274324271432174baa7644263a653a253a3724372a742a342a632b432743264324271a321432174ba42632163a253b4326432a3414231a721432142804398a3b7619791769365b263426371632163a2539582b37292714361a341432184904398a3b7619742969783a172648140819271a72184904391408190714051619781969176a2857285a875936590657563b263716351632163958270328491927190716031a721619781969286b3769176a28572857683867375638163506286327632653261326032 box12112_23_gram181_run0_eq (run_from_eq row12112Orientation.signs 32 41 0xa253a24343a2a372a742a34274324271432174baa7644263a653a253a3724372a742a342a632b432743264324271a321432174ba42632163a253b4326432a3414231a721432142804398a3b7619791769365b263426371632163a2539582b37292714361a341432184904398a3b7619742969783a172648140819271a72184904391408190714051619781969176a2857285 box12112_23_gram181_run32_eq (run_from_eq row12112Orientation.signs 32 9 0xa253a24343a2a372a742a34274324271432174baa7644263a653a253a3724372a742a342a632b432743264324271a321432174ba42632163a253b4326432a3414231a721432142804398a3b7619791769365 box12112_23_gram181_run64_eq (box12112_23_gram181_run96_eq)))

def box12112_23_gram181 : Tree 12 := .close 105 0xa253a24343a2a372a742a34274324271432174baa7644263a653a253a3724372a742a342a632b432743264324271a321432174ba42632163a253b4326432a3414231a721432142804398a3b7619791769365b263426371632163a2539582b37292714361a341432184904398a3b7619742969783a172648140819271a72184904391408190714051619781969176a2857285a875936590657563b263716351632163958270328491927190716031a721619781969286b3769176a28572857683867375638163506286327632653261326032
private theorem box12112_23_gram181_checked : box12112_23_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram180_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram181_run (by decide +kernel)

private def box12112_23_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram180_right.bind (run row12112Orientation.signs 11 0xb263b3767632a2857285756376835062653261326032))).map Grid.toRows)
private def box12112_23_gram182_run0 : Option (Grid 12) := box12112_23_gram182_run0Rows.map Grid.ofRows
private theorem box12112_23_gram182_run0_eq : (box12112_23_gram180_right.bind (run row12112Orientation.signs 11 0xb263b3767632a2857285756376835062653261326032)) = box12112_23_gram182_run0 := by decide +kernel

private theorem box12112_23_gram182_run : box12112_23_gram180_right.bind (run row12112Orientation.signs 11 0xb263b3767632a2857285756376835062653261326032) = box12112_23_gram182_run0 :=
  box12112_23_gram182_run0_eq

private def box12112_23_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram182_run0 0 0 2 8 (-168369394220623) false).map Grid.toRows)
private def box12112_23_gram182_left : Option (Grid 12) := box12112_23_gram182_leftRows.map Grid.ofRows
private theorem box12112_23_gram182_left_eq : splitChild? row12112Orientation.signs box12112_23_gram182_run0 0 0 2 8 (-168369394220623) false = box12112_23_gram182_left := by decide +kernel

private def box12112_23_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram182_run0 0 0 2 8 (-168369394220623) true).map Grid.toRows)
private def box12112_23_gram182_right : Option (Grid 12) := box12112_23_gram182_rightRows.map Grid.ofRows
private theorem box12112_23_gram182_right_eq : splitChild? row12112Orientation.signs box12112_23_gram182_run0 0 0 2 8 (-168369394220623) true = box12112_23_gram182_right := by decide +kernel

private def box12112_23_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram182_left.bind (run row12112Orientation.signs 32 0x91a4a972a172917292719761a251a72161979286728586737563716351632163a17291727632653271326197219792869176a2857285a875768375837283865353828632a721))).map Grid.toRows)
private def box12112_23_gram183_run0 : Option (Grid 12) := box12112_23_gram183_run0Rows.map Grid.ofRows
private theorem box12112_23_gram183_run0_eq : (box12112_23_gram182_left.bind (run row12112Orientation.signs 32 0x91a4a972a172917292719761a251a72161979286728586737563716351632163a17291727632653271326197219792869176a2857285a875768375837283865353828632a721)) = box12112_23_gram183_run0 := by decide +kernel

private def box12112_23_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram183_run0.bind (run row12112Orientation.signs 3 0x91a4a972a172))).map Grid.toRows)
private def box12112_23_gram183_run32 : Option (Grid 12) := box12112_23_gram183_run32Rows.map Grid.ofRows
private theorem box12112_23_gram183_run32_eq : (box12112_23_gram183_run0.bind (run row12112Orientation.signs 3 0x91a4a972a172)) = box12112_23_gram183_run32 := by decide +kernel

private theorem box12112_23_gram183_run : box12112_23_gram182_left.bind (run row12112Orientation.signs 35 0x91a4a972a172917292719761a251a72161979286728586737563716351632163a17291727632653271326197219792869176a2857285a875768375837283865353828632a721) = box12112_23_gram183_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x91a4a972a172917292719761a251a72161979286728586737563716351632163a17291727632653271326197219792869176a2857285a875768375837283865353828632a721 box12112_23_gram183_run0_eq (box12112_23_gram183_run32_eq)

def box12112_23_gram183 : Tree 12 := .close 35 0x91a4a972a172917292719761a251a72161979286728586737563716351632163a17291727632653271326197219792869176a2857285a875768375837283865353828632a721
private theorem box12112_23_gram183_checked : box12112_23_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram182_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram183_run (by decide +kernel)

private def box12112_23_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram182_right.bind (run row12112Orientation.signs 32 0xa365a6b3a653b372a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b2632163b063b872b372b132a051a941a15051baa0b8a0b76197a8b5b1a59783b563b2635163b063b872b372a1729172b1327132a051a7216197a28593659783b263b163516321639582b372a172917271329271a7216197a8b593659783b563b26321639582b872b37291726197b863b263b372b263b372928693658673b26395827082b372b263b372763265327132703292719286a285728575635382b082508286528032))).map Grid.toRows)
private def box12112_23_gram184_run0 : Option (Grid 12) := box12112_23_gram184_run0Rows.map Grid.ofRows
private theorem box12112_23_gram184_run0_eq : (box12112_23_gram182_right.bind (run row12112Orientation.signs 32 0xa365a6b3a653b372a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b2632163b063b872b372b132a051a941a15051baa0b8a0b76197a8b5b1a59783b563b2635163b063b872b372a1729172b1327132a051a7216197a28593659783b263b163516321639582b372a172917271329271a7216197a8b593659783b563b26321639582b872b37291726197b863b263b372b263b372928693658673b26395827082b372b263b372763265327132703292719286a285728575635382b082508286528032)) = box12112_23_gram184_run0 := by decide +kernel

private def box12112_23_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram184_run0.bind (run row12112Orientation.signs 32 0xa365a6b3a653b372a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b2632163b063b872b372b132a051a941a15051baa0b8a0b76197a8b5b1a59783b563b2635163b063b872b372a1729172b1327132a051a7216197a28593659783b263b163516321639582b372a172917271329271a7216197a8b593659783b563b26321639582))).map Grid.toRows)
private def box12112_23_gram184_run32 : Option (Grid 12) := box12112_23_gram184_run32Rows.map Grid.ofRows
private theorem box12112_23_gram184_run32_eq : (box12112_23_gram184_run0.bind (run row12112Orientation.signs 32 0xa365a6b3a653b372a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b2632163b063b872b372b132a051a941a15051baa0b8a0b76197a8b5b1a59783b563b2635163b063b872b372a1729172b1327132a051a7216197a28593659783b263b163516321639582b372a172917271329271a7216197a8b593659783b563b26321639582)) = box12112_23_gram184_run32 := by decide +kernel

private def box12112_23_gram184_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram184_run32.bind (run row12112Orientation.signs 32 0xa365a6b3a653b372a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b2632163b063b872b372b132a051a941a15051baa0b8a0b76197a8b5b1a59783b563b2635163))).map Grid.toRows)
private def box12112_23_gram184_run64 : Option (Grid 12) := box12112_23_gram184_run64Rows.map Grid.ofRows
private theorem box12112_23_gram184_run64_eq : (box12112_23_gram184_run32.bind (run row12112Orientation.signs 32 0xa365a6b3a653b372a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b2632163b063b872b372b132a051a941a15051baa0b8a0b76197a8b5b1a59783b563b2635163)) = box12112_23_gram184_run64 := by decide +kernel

private def box12112_23_gram184_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram184_run64.bind (run row12112Orientation.signs 2 0xa365a6b3))).map Grid.toRows)
private def box12112_23_gram184_run96 : Option (Grid 12) := box12112_23_gram184_run96Rows.map Grid.ofRows
private theorem box12112_23_gram184_run96_eq : (box12112_23_gram184_run64.bind (run row12112Orientation.signs 2 0xa365a6b3)) = box12112_23_gram184_run96 := by decide +kernel

private theorem box12112_23_gram184_run : box12112_23_gram182_right.bind (run row12112Orientation.signs 98 0xa365a6b3a653b372a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b2632163b063b872b372b132a051a941a15051baa0b8a0b76197a8b5b1a59783b563b2635163b063b872b372a1729172b1327132a051a7216197a28593659783b263b163516321639582b372a172917271329271a7216197a8b593659783b563b26321639582b872b37291726197b863b263b372b263b372928693658673b26395827082b372b263b372763265327132703292719286a285728575635382b082508286528032) = box12112_23_gram184_run96 :=
  run_from_eq row12112Orientation.signs 32 66 0xa365a6b3a653b372a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b2632163b063b872b372b132a051a941a15051baa0b8a0b76197a8b5b1a59783b563b2635163b063b872b372a1729172b1327132a051a7216197a28593659783b263b163516321639582b372a172917271329271a7216197a8b593659783b563b26321639582b872b37291726197b863b263b372b263b372928693658673b26395827082b372b263b372763265327132703292719286a285728575635382b082508286528032 box12112_23_gram184_run0_eq (run_from_eq row12112Orientation.signs 32 34 0xa365a6b3a653b372a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b2632163b063b872b372b132a051a941a15051baa0b8a0b76197a8b5b1a59783b563b2635163b063b872b372a1729172b1327132a051a7216197a28593659783b263b163516321639582b372a172917271329271a7216197a8b593659783b563b26321639582 box12112_23_gram184_run32_eq (run_from_eq row12112Orientation.signs 32 2 0xa365a6b3a653b372a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b2632163b063b872b372b132a051a941a15051baa0b8a0b76197a8b5b1a59783b563b2635163 box12112_23_gram184_run64_eq (box12112_23_gram184_run96_eq)))

def box12112_23_gram184 : Tree 12 := .close 98 0xa365a6b3a653b372a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b2632163b063b872b372b132a051a941a15051baa0b8a0b76197a8b5b1a59783b563b2635163b063b872b372a1729172b1327132a051a7216197a28593659783b263b163516321639582b372a172917271329271a7216197a8b593659783b563b26321639582b872b37291726197b863b263b372b263b372928693658673b26395827082b372b263b372763265327132703292719286a285728575635382b082508286528032
private theorem box12112_23_gram184_checked : box12112_23_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram182_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram184_run (by decide +kernel)

def box12112_23_gram182 : Tree 12 := .split 11 0xb263b3767632a2857285756376835062653261326032 2 8 (-168369394220623) box12112_23_gram183 box12112_23_gram184
private theorem box12112_23_gram182_checked : box12112_23_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram180_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram182_run box12112_23_gram182_left_eq box12112_23_gram182_right_eq box12112_23_gram183_checked box12112_23_gram184_checked

def box12112_23_gram180 : Tree 12 := .split 16 0xa194917676327132619791767683728353829172863271326132513280322130 3 6 (-22584324645244) box12112_23_gram181 box12112_23_gram182
private theorem box12112_23_gram180_checked : box12112_23_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram179_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram180_run box12112_23_gram180_left_eq box12112_23_gram180_right_eq box12112_23_gram181_checked box12112_23_gram182_checked

private def box12112_23_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram179_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram185_run0 : Option (Grid 12) := box12112_23_gram185_run0Rows.map Grid.ofRows
private theorem box12112_23_gram185_run0_eq : (box12112_23_gram179_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram185_run0 := by decide +kernel

private theorem box12112_23_gram185_run : box12112_23_gram179_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram185_run0 :=
  box12112_23_gram185_run0_eq

def box12112_23_gram185 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram185_checked : box12112_23_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram179_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram185_run (by decide +kernel)

def box12112_23_gram179 : Tree 12 := .split 3 0x928672855082 2 3 (36767817250911) box12112_23_gram180 box12112_23_gram185
private theorem box12112_23_gram179_checked : box12112_23_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram177_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram179_run box12112_23_gram179_left_eq box12112_23_gram179_right_eq box12112_23_gram180_checked box12112_23_gram185_checked

def box12112_23_gram177 : Tree 12 := .split 4 0x7563867376326532 2 8 (-174062497049349) box12112_23_gram178 box12112_23_gram179
private theorem box12112_23_gram177_checked : box12112_23_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram176_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram177_run box12112_23_gram177_left_eq box12112_23_gram177_right_eq box12112_23_gram178_checked box12112_23_gram179_checked

private theorem box12112_23_gram186_run : box12112_23_gram176_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram176_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram176_right

private def box12112_23_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram176_right 0 0 2 8 (-174062497049349) false).map Grid.toRows)
private def box12112_23_gram186_left : Option (Grid 12) := box12112_23_gram186_leftRows.map Grid.ofRows
private theorem box12112_23_gram186_left_eq : splitChild? row12112Orientation.signs box12112_23_gram176_right 0 0 2 8 (-174062497049349) false = box12112_23_gram186_left := by decide +kernel

private def box12112_23_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram176_right 0 0 2 8 (-174062497049349) true).map Grid.toRows)
private def box12112_23_gram186_right : Option (Grid 12) := box12112_23_gram186_rightRows.map Grid.ofRows
private theorem box12112_23_gram186_right_eq : splitChild? row12112Orientation.signs box12112_23_gram176_right 0 0 2 8 (-174062497049349) true = box12112_23_gram186_right := by decide +kernel

private def box12112_23_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram186_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram187_run0 : Option (Grid 12) := box12112_23_gram187_run0Rows.map Grid.ofRows
private theorem box12112_23_gram187_run0_eq : (box12112_23_gram186_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram187_run0 := by decide +kernel

private theorem box12112_23_gram187_run : box12112_23_gram186_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram187_run0 :=
  box12112_23_gram187_run0_eq

def box12112_23_gram187 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram187_checked : box12112_23_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram186_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram187_run (by decide +kernel)

private def box12112_23_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram186_right.bind (run row12112Orientation.signs 3 0xb387b8635082))).map Grid.toRows)
private def box12112_23_gram188_run0 : Option (Grid 12) := box12112_23_gram188_run0Rows.map Grid.ofRows
private theorem box12112_23_gram188_run0_eq : (box12112_23_gram186_right.bind (run row12112Orientation.signs 3 0xb387b8635082)) = box12112_23_gram188_run0 := by decide +kernel

private theorem box12112_23_gram188_run : box12112_23_gram186_right.bind (run row12112Orientation.signs 3 0xb387b8635082) = box12112_23_gram188_run0 :=
  box12112_23_gram188_run0_eq

private def box12112_23_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram188_run0 0 0 2 3 (36767817250911) false).map Grid.toRows)
private def box12112_23_gram188_left : Option (Grid 12) := box12112_23_gram188_leftRows.map Grid.ofRows
private theorem box12112_23_gram188_left_eq : splitChild? row12112Orientation.signs box12112_23_gram188_run0 0 0 2 3 (36767817250911) false = box12112_23_gram188_left := by decide +kernel

private def box12112_23_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram188_run0 0 0 2 3 (36767817250911) true).map Grid.toRows)
private def box12112_23_gram188_right : Option (Grid 12) := box12112_23_gram188_rightRows.map Grid.ofRows
private theorem box12112_23_gram188_right_eq : splitChild? row12112Orientation.signs box12112_23_gram188_run0 0 0 2 3 (36767817250911) true = box12112_23_gram188_right := by decide +kernel

private def box12112_23_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram188_left.bind (run row12112Orientation.signs 16 0xb387b863b387b863b372b387b863b263b3877283b173b8635382863251322130))).map Grid.toRows)
private def box12112_23_gram189_run0 : Option (Grid 12) := box12112_23_gram189_run0Rows.map Grid.ofRows
private theorem box12112_23_gram189_run0_eq : (box12112_23_gram188_left.bind (run row12112Orientation.signs 16 0xb387b863b387b863b372b387b863b263b3877283b173b8635382863251322130)) = box12112_23_gram189_run0 := by decide +kernel

private theorem box12112_23_gram189_run : box12112_23_gram188_left.bind (run row12112Orientation.signs 16 0xb387b863b387b863b372b387b863b263b3877283b173b8635382863251322130) = box12112_23_gram189_run0 :=
  box12112_23_gram189_run0_eq

private def box12112_23_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram189_run0 0 0 3 6 (-10748148303349) false).map Grid.toRows)
private def box12112_23_gram189_left : Option (Grid 12) := box12112_23_gram189_leftRows.map Grid.ofRows
private theorem box12112_23_gram189_left_eq : splitChild? row12112Orientation.signs box12112_23_gram189_run0 0 0 3 6 (-10748148303349) false = box12112_23_gram189_left := by decide +kernel

private def box12112_23_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram189_run0 0 0 3 6 (-10748148303349) true).map Grid.toRows)
private def box12112_23_gram189_right : Option (Grid 12) := box12112_23_gram189_rightRows.map Grid.ofRows
private theorem box12112_23_gram189_right_eq : splitChild? row12112Orientation.signs box12112_23_gram189_run0 0 0 3 6 (-10748148303349) true = box12112_23_gram189_right := by decide +kernel

private def box12112_23_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram189_left.bind (run row12112Orientation.signs 32 0xa8b5a285b863b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372a194b263b372b263b372b263b372b263b3726197917672857563b263b372917276327132728576837563b263506286327632653261326032))).map Grid.toRows)
private def box12112_23_gram190_run0 : Option (Grid 12) := box12112_23_gram190_run0Rows.map Grid.ofRows
private theorem box12112_23_gram190_run0_eq : (box12112_23_gram189_left.bind (run row12112Orientation.signs 32 0xa8b5a285b863b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372a194b263b372b263b372b263b372b263b3726197917672857563b263b372917276327132728576837563b263506286327632653261326032)) = box12112_23_gram190_run0 := by decide +kernel

private def box12112_23_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram190_run0.bind (run row12112Orientation.signs 15 0xa8b5a285b863b563b263b372a8b5b863b563b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_23_gram190_run32 : Option (Grid 12) := box12112_23_gram190_run32Rows.map Grid.ofRows
private theorem box12112_23_gram190_run32_eq : (box12112_23_gram190_run0.bind (run row12112Orientation.signs 15 0xa8b5a285b863b563b263b372a8b5b863b563b263b372b263b372b263b372)) = box12112_23_gram190_run32 := by decide +kernel

private theorem box12112_23_gram190_run : box12112_23_gram189_left.bind (run row12112Orientation.signs 47 0xa8b5a285b863b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372a194b263b372b263b372b263b372b263b3726197917672857563b263b372917276327132728576837563b263506286327632653261326032) = box12112_23_gram190_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xa8b5a285b863b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372a194b263b372b263b372b263b372b263b3726197917672857563b263b372917276327132728576837563b263506286327632653261326032 box12112_23_gram190_run0_eq (box12112_23_gram190_run32_eq)

private def box12112_23_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram190_run32 0 0 2 8 (-168369394220623) false).map Grid.toRows)
private def box12112_23_gram190_left : Option (Grid 12) := box12112_23_gram190_leftRows.map Grid.ofRows
private theorem box12112_23_gram190_left_eq : splitChild? row12112Orientation.signs box12112_23_gram190_run32 0 0 2 8 (-168369394220623) false = box12112_23_gram190_left := by decide +kernel

private def box12112_23_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram190_run32 0 0 2 8 (-168369394220623) true).map Grid.toRows)
private def box12112_23_gram190_right : Option (Grid 12) := box12112_23_gram190_rightRows.map Grid.ofRows
private theorem box12112_23_gram190_right_eq : splitChild? row12112Orientation.signs box12112_23_gram190_run32 0 0 2 8 (-168369394220623) true = box12112_23_gram190_right := by decide +kernel

private def box12112_23_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram190_left.bind (run row12112Orientation.signs 16 0x51baa1b881969176a8b5b1a57683b863b56351638653658253828632b1328132))).map Grid.toRows)
private def box12112_23_gram191_run0 : Option (Grid 12) := box12112_23_gram191_run0Rows.map Grid.ofRows
private theorem box12112_23_gram191_run0_eq : (box12112_23_gram190_left.bind (run row12112Orientation.signs 16 0x51baa1b881969176a8b5b1a57683b863b56351638653658253828632b1328132)) = box12112_23_gram191_run0 := by decide +kernel

private theorem box12112_23_gram191_run : box12112_23_gram190_left.bind (run row12112Orientation.signs 16 0x51baa1b881969176a8b5b1a57683b863b56351638653658253828632b1328132) = box12112_23_gram191_run0 :=
  box12112_23_gram191_run0_eq

def box12112_23_gram191 : Tree 12 := .close 16 0x51baa1b881969176a8b5b1a57683b863b56351638653658253828632b1328132
private theorem box12112_23_gram191_checked : box12112_23_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram190_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram191_run (by decide +kernel)

private def box12112_23_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram190_right.bind (run row12112Orientation.signs 32 0xa365a6b3b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a2857285a194b5637563b2635163b063b872b372a17291726532b13271327032a051a7219286a8b5a2857285b5637563b26351635382b0825082b872b372a17286528032))).map Grid.toRows)
private def box12112_23_gram192_run0 : Option (Grid 12) := box12112_23_gram192_run0Rows.map Grid.ofRows
private theorem box12112_23_gram192_run0_eq : (box12112_23_gram190_right.bind (run row12112Orientation.signs 32 0xa365a6b3b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a2857285a194b5637563b2635163b063b872b372a17291726532b13271327032a051a7219286a8b5a2857285b5637563b26351635382b0825082b872b372a17286528032)) = box12112_23_gram192_run0 := by decide +kernel

private def box12112_23_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram192_run0.bind (run row12112Orientation.signs 14 0xa365a6b3b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a2857285))).map Grid.toRows)
private def box12112_23_gram192_run32 : Option (Grid 12) := box12112_23_gram192_run32Rows.map Grid.ofRows
private theorem box12112_23_gram192_run32_eq : (box12112_23_gram192_run0.bind (run row12112Orientation.signs 14 0xa365a6b3b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a2857285)) = box12112_23_gram192_run32 := by decide +kernel

private theorem box12112_23_gram192_run : box12112_23_gram190_right.bind (run row12112Orientation.signs 46 0xa365a6b3b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a2857285a194b5637563b2635163b063b872b372a17291726532b13271327032a051a7219286a8b5a2857285b5637563b26351635382b0825082b872b372a17286528032) = box12112_23_gram192_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xa365a6b3b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a2857285a194b5637563b2635163b063b872b372a17291726532b13271327032a051a7219286a8b5a2857285b5637563b26351635382b0825082b872b372a17286528032 box12112_23_gram192_run0_eq (box12112_23_gram192_run32_eq)

def box12112_23_gram192 : Tree 12 := .close 46 0xa365a6b3b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a2857285a194b5637563b2635163b063b872b372a17291726532b13271327032a051a7219286a8b5a2857285b5637563b26351635382b0825082b872b372a17286528032
private theorem box12112_23_gram192_checked : box12112_23_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram190_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram192_run (by decide +kernel)

def box12112_23_gram190 : Tree 12 := .split 47 0xa8b5a285b863b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372a194b263b372b263b372b263b372b263b3726197917672857563b263b372917276327132728576837563b263506286327632653261326032 2 8 (-168369394220623) box12112_23_gram191 box12112_23_gram192
private theorem box12112_23_gram190_checked : box12112_23_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram189_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram190_run box12112_23_gram190_left_eq box12112_23_gram190_right_eq box12112_23_gram191_checked box12112_23_gram192_checked

private def box12112_23_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram189_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b863b263b372b263b372b263b372b263b3729365a194b2639582b3729172927192868673b263b3727632713272857563b263b372a052728576837563b263516350627632653261326032))).map Grid.toRows)
private def box12112_23_gram193_run0 : Option (Grid 12) := box12112_23_gram193_run0Rows.map Grid.ofRows
private theorem box12112_23_gram193_run0_eq : (box12112_23_gram189_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b863b263b372b263b372b263b372b263b3729365a194b2639582b3729172927192868673b263b3727632713272857563b263b372a052728576837563b263516350627632653261326032)) = box12112_23_gram193_run0 := by decide +kernel

private def box12112_23_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram193_run0.bind (run row12112Orientation.signs 9 0xb263b372b263b372b863b263b372b263b372))).map Grid.toRows)
private def box12112_23_gram193_run32 : Option (Grid 12) := box12112_23_gram193_run32Rows.map Grid.ofRows
private theorem box12112_23_gram193_run32_eq : (box12112_23_gram193_run0.bind (run row12112Orientation.signs 9 0xb263b372b263b372b863b263b372b263b372)) = box12112_23_gram193_run32 := by decide +kernel

private theorem box12112_23_gram193_run : box12112_23_gram189_right.bind (run row12112Orientation.signs 41 0xb263b372b263b372b863b263b372b263b372b263b372b263b3729365a194b2639582b3729172927192868673b263b3727632713272857563b263b372a052728576837563b263516350627632653261326032) = box12112_23_gram193_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb263b372b263b372b863b263b372b263b372b263b372b263b3729365a194b2639582b3729172927192868673b263b3727632713272857563b263b372a052728576837563b263516350627632653261326032 box12112_23_gram193_run0_eq (box12112_23_gram193_run32_eq)

private def box12112_23_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram193_run32 0 0 2 8 (-168369394220623) false).map Grid.toRows)
private def box12112_23_gram193_left : Option (Grid 12) := box12112_23_gram193_leftRows.map Grid.ofRows
private theorem box12112_23_gram193_left_eq : splitChild? row12112Orientation.signs box12112_23_gram193_run32 0 0 2 8 (-168369394220623) false = box12112_23_gram193_left := by decide +kernel

private def box12112_23_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram193_run32 0 0 2 8 (-168369394220623) true).map Grid.toRows)
private def box12112_23_gram193_right : Option (Grid 12) := box12112_23_gram193_rightRows.map Grid.ofRows
private theorem box12112_23_gram193_right_eq : splitChild? row12112Orientation.signs box12112_23_gram193_run32 0 0 2 8 (-168369394220623) true = box12112_23_gram193_right := by decide +kernel

private def box12112_23_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram193_left.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5a1949183b56351635382b832b1328132))).map Grid.toRows)
private def box12112_23_gram194_run0 : Option (Grid 12) := box12112_23_gram194_run0Rows.map Grid.ofRows
private theorem box12112_23_gram194_run0_eq : (box12112_23_gram193_left.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5a1949183b56351635382b832b1328132)) = box12112_23_gram194_run0 := by decide +kernel

private theorem box12112_23_gram194_run : box12112_23_gram193_left.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5a1949183b56351635382b832b1328132) = box12112_23_gram194_run0 :=
  box12112_23_gram194_run0_eq

def box12112_23_gram194 : Tree 12 := .close 12 0x51baa1b8a8b5b1a5a1949183b56351635382b832b1328132
private theorem box12112_23_gram194_checked : box12112_23_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram193_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram194_run (by decide +kernel)

private def box12112_23_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram193_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a150215051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b132a051a150a0b89286a8b57285b56375635163b0635382b0825082b872b3728032a051))).map Grid.toRows)
private def box12112_23_gram195_run0 : Option (Grid 12) := box12112_23_gram195_run0Rows.map Grid.ofRows
private theorem box12112_23_gram195_run0_eq : (box12112_23_gram193_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a150215051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b132a051a150a0b89286a8b57285b56375635163b0635382b0825082b872b3728032a051)) = box12112_23_gram195_run0 := by decide +kernel

private def box12112_23_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram195_run0.bind (run row12112Orientation.signs 5 0xb1a2a152a2b1a251a150))).map Grid.toRows)
private def box12112_23_gram195_run32 : Option (Grid 12) := box12112_23_gram195_run32Rows.map Grid.ofRows
private theorem box12112_23_gram195_run32_eq : (box12112_23_gram195_run0.bind (run row12112Orientation.signs 5 0xb1a2a152a2b1a251a150)) = box12112_23_gram195_run32 := by decide +kernel

private theorem box12112_23_gram195_run : box12112_23_gram193_right.bind (run row12112Orientation.signs 37 0xb1a2a152a2b1a251a150215051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b132a051a150a0b89286a8b57285b56375635163b0635382b0825082b872b3728032a051) = box12112_23_gram195_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a2a152a2b1a251a150215051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b132a051a150a0b89286a8b57285b56375635163b0635382b0825082b872b3728032a051 box12112_23_gram195_run0_eq (box12112_23_gram195_run32_eq)

def box12112_23_gram195 : Tree 12 := .close 37 0xb1a2a152a2b1a251a150215051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b132a051a150a0b89286a8b57285b56375635163b0635382b0825082b872b3728032a051
private theorem box12112_23_gram195_checked : box12112_23_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram193_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram195_run (by decide +kernel)

def box12112_23_gram193 : Tree 12 := .split 41 0xb263b372b263b372b863b263b372b263b372b263b372b263b3729365a194b2639582b3729172927192868673b263b3727632713272857563b263b372a052728576837563b263516350627632653261326032 2 8 (-168369394220623) box12112_23_gram194 box12112_23_gram195
private theorem box12112_23_gram193_checked : box12112_23_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram189_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram193_run box12112_23_gram193_left_eq box12112_23_gram193_right_eq box12112_23_gram194_checked box12112_23_gram195_checked

def box12112_23_gram189 : Tree 12 := .split 16 0xb387b863b387b863b372b387b863b263b3877283b173b8635382863251322130 3 6 (-10748148303349) box12112_23_gram190 box12112_23_gram193
private theorem box12112_23_gram189_checked : box12112_23_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram188_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram189_run box12112_23_gram189_left_eq box12112_23_gram189_right_eq box12112_23_gram190_checked box12112_23_gram193_checked

private def box12112_23_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram188_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram196_run0 : Option (Grid 12) := box12112_23_gram196_run0Rows.map Grid.ofRows
private theorem box12112_23_gram196_run0_eq : (box12112_23_gram188_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram196_run0 := by decide +kernel

private theorem box12112_23_gram196_run : box12112_23_gram188_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram196_run0 :=
  box12112_23_gram196_run0_eq

def box12112_23_gram196 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram196_checked : box12112_23_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram188_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram196_run (by decide +kernel)

def box12112_23_gram188 : Tree 12 := .split 3 0xb387b8635082 2 3 (36767817250911) box12112_23_gram189 box12112_23_gram196
private theorem box12112_23_gram188_checked : box12112_23_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram186_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram188_run box12112_23_gram188_left_eq box12112_23_gram188_right_eq box12112_23_gram189_checked box12112_23_gram196_checked

def box12112_23_gram186 : Tree 12 := .split 0 0x0 2 8 (-174062497049349) box12112_23_gram187 box12112_23_gram188
private theorem box12112_23_gram186_checked : box12112_23_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram176_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram186_run box12112_23_gram186_left_eq box12112_23_gram186_right_eq box12112_23_gram187_checked box12112_23_gram188_checked

def box12112_23_gram176 : Tree 12 := .split 2 0x72838632 3 6 (-16666236474296) box12112_23_gram177 box12112_23_gram186
private theorem box12112_23_gram176_checked : box12112_23_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram175_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram176_run box12112_23_gram176_left_eq box12112_23_gram176_right_eq box12112_23_gram177_checked box12112_23_gram186_checked

private def box12112_23_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram175_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram197_run0 : Option (Grid 12) := box12112_23_gram197_run0Rows.map Grid.ofRows
private theorem box12112_23_gram197_run0_eq : (box12112_23_gram175_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram197_run0 := by decide +kernel

private theorem box12112_23_gram197_run : box12112_23_gram175_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram197_run0 :=
  box12112_23_gram197_run0_eq

def box12112_23_gram197 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram197_checked : box12112_23_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram175_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram197_run (by decide +kernel)

def box12112_23_gram175 : Tree 12 := .split 0 0x0 2 3 (47493810999361) box12112_23_gram176 box12112_23_gram197
private theorem box12112_23_gram175_checked : box12112_23_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram173_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram175_run box12112_23_gram175_left_eq box12112_23_gram175_right_eq box12112_23_gram176_checked box12112_23_gram197_checked

def box12112_23_gram173 : Tree 12 := .split 0 0x0 2 8 (-185448702706802) box12112_23_gram174 box12112_23_gram175
theorem box12112_23_gram173_checked : box12112_23_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram172_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram173_run box12112_23_gram173_left_eq box12112_23_gram173_right_eq box12112_23_gram174_checked box12112_23_gram175_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
