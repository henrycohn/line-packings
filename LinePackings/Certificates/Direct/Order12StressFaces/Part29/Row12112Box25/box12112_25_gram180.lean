module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_25_gram180_run : box12112_25_gram179_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram179_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram179_left

private def box12112_25_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram179_left 0 0 3 6 (-3928857833464) false).map Grid.toRows)
private def box12112_25_gram180_left : Option (Grid 12) := box12112_25_gram180_leftRows.map Grid.ofRows
private theorem box12112_25_gram180_left_eq : splitChild? row12112Orientation.signs box12112_25_gram179_left 0 0 3 6 (-3928857833464) false = box12112_25_gram180_left := by decide +kernel

private def box12112_25_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram179_left 0 0 3 6 (-3928857833464) true).map Grid.toRows)
private def box12112_25_gram180_right : Option (Grid 12) := box12112_25_gram180_rightRows.map Grid.ofRows
private theorem box12112_25_gram180_right_eq : splitChild? row12112Orientation.signs box12112_25_gram179_left 0 0 3 6 (-3928857833464) true = box12112_25_gram180_right := by decide +kernel

private theorem box12112_25_gram181_run : box12112_25_gram180_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram180_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram180_left

private def box12112_25_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram180_left 0 0 2 8 (-185366728400250) false).map Grid.toRows)
private def box12112_25_gram181_left : Option (Grid 12) := box12112_25_gram181_leftRows.map Grid.ofRows
private theorem box12112_25_gram181_left_eq : splitChild? row12112Orientation.signs box12112_25_gram180_left 0 0 2 8 (-185366728400250) false = box12112_25_gram181_left := by decide +kernel

private def box12112_25_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram180_left 0 0 2 8 (-185366728400250) true).map Grid.toRows)
private def box12112_25_gram181_right : Option (Grid 12) := box12112_25_gram181_rightRows.map Grid.ofRows
private theorem box12112_25_gram181_right_eq : splitChild? row12112Orientation.signs box12112_25_gram180_left 0 0 2 8 (-185366728400250) true = box12112_25_gram181_right := by decide +kernel

private def box12112_25_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram181_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram182_run0 : Option (Grid 12) := box12112_25_gram182_run0Rows.map Grid.ofRows
private theorem box12112_25_gram182_run0_eq : (box12112_25_gram181_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram182_run0 := by decide +kernel

private theorem box12112_25_gram182_run : box12112_25_gram181_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram182_run0 :=
  box12112_25_gram182_run0_eq

def box12112_25_gram182 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram182_checked : box12112_25_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram181_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram182_run (by decide +kernel)

private theorem box12112_25_gram183_run : box12112_25_gram181_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram181_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram181_right

private def box12112_25_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram181_right 0 0 2 3 (47304795531290) false).map Grid.toRows)
private def box12112_25_gram183_left : Option (Grid 12) := box12112_25_gram183_leftRows.map Grid.ofRows
private theorem box12112_25_gram183_left_eq : splitChild? row12112Orientation.signs box12112_25_gram181_right 0 0 2 3 (47304795531290) false = box12112_25_gram183_left := by decide +kernel

private def box12112_25_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram181_right 0 0 2 3 (47304795531290) true).map Grid.toRows)
private def box12112_25_gram183_right : Option (Grid 12) := box12112_25_gram183_rightRows.map Grid.ofRows
private theorem box12112_25_gram183_right_eq : splitChild? row12112Orientation.signs box12112_25_gram181_right 0 0 2 3 (47304795531290) true = box12112_25_gram183_right := by decide +kernel

private def box12112_25_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram183_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_25_gram184_run0 : Option (Grid 12) := box12112_25_gram184_run0Rows.map Grid.ofRows
private theorem box12112_25_gram184_run0_eq : (box12112_25_gram183_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_25_gram184_run0 := by decide +kernel

private theorem box12112_25_gram184_run : box12112_25_gram183_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_25_gram184_run0 :=
  box12112_25_gram184_run0_eq

private def box12112_25_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram184_run0 0 0 3 6 (-15735491598025) false).map Grid.toRows)
private def box12112_25_gram184_left : Option (Grid 12) := box12112_25_gram184_leftRows.map Grid.ofRows
private theorem box12112_25_gram184_left_eq : splitChild? row12112Orientation.signs box12112_25_gram184_run0 0 0 3 6 (-15735491598025) false = box12112_25_gram184_left := by decide +kernel

private def box12112_25_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram184_run0 0 0 3 6 (-15735491598025) true).map Grid.toRows)
private def box12112_25_gram184_right : Option (Grid 12) := box12112_25_gram184_rightRows.map Grid.ofRows
private theorem box12112_25_gram184_right_eq : splitChild? row12112Orientation.signs box12112_25_gram184_run0 0 0 3 6 (-15735491598025) true = box12112_25_gram184_right := by decide +kernel

private def box12112_25_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram184_left.bind (run row12112Orientation.signs 4 0xb376768386738632))).map Grid.toRows)
private def box12112_25_gram185_run0 : Option (Grid 12) := box12112_25_gram185_run0Rows.map Grid.ofRows
private theorem box12112_25_gram185_run0_eq : (box12112_25_gram184_left.bind (run row12112Orientation.signs 4 0xb376768386738632)) = box12112_25_gram185_run0 := by decide +kernel

private theorem box12112_25_gram185_run : box12112_25_gram184_left.bind (run row12112Orientation.signs 4 0xb376768386738632) = box12112_25_gram185_run0 :=
  box12112_25_gram185_run0_eq

private def box12112_25_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram185_run0 0 0 2 8 (-174296693467250) false).map Grid.toRows)
private def box12112_25_gram185_left : Option (Grid 12) := box12112_25_gram185_leftRows.map Grid.ofRows
private theorem box12112_25_gram185_left_eq : splitChild? row12112Orientation.signs box12112_25_gram185_run0 0 0 2 8 (-174296693467250) false = box12112_25_gram185_left := by decide +kernel

private def box12112_25_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram185_run0 0 0 2 8 (-174296693467250) true).map Grid.toRows)
private def box12112_25_gram185_right : Option (Grid 12) := box12112_25_gram185_rightRows.map Grid.ofRows
private theorem box12112_25_gram185_right_eq : splitChild? row12112Orientation.signs box12112_25_gram185_run0 0 0 2 8 (-174296693467250) true = box12112_25_gram185_right := by decide +kernel

private def box12112_25_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram185_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram186_run0 : Option (Grid 12) := box12112_25_gram186_run0Rows.map Grid.ofRows
private theorem box12112_25_gram186_run0_eq : (box12112_25_gram185_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram186_run0 := by decide +kernel

private theorem box12112_25_gram186_run : box12112_25_gram185_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram186_run0 :=
  box12112_25_gram186_run0_eq

def box12112_25_gram186 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram186_checked : box12112_25_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram185_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram186_run (by decide +kernel)

private def box12112_25_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram185_right.bind (run row12112Orientation.signs 6 0x7285b1737563653292865082))).map Grid.toRows)
private def box12112_25_gram187_run0 : Option (Grid 12) := box12112_25_gram187_run0Rows.map Grid.ofRows
private theorem box12112_25_gram187_run0_eq : (box12112_25_gram185_right.bind (run row12112Orientation.signs 6 0x7285b1737563653292865082)) = box12112_25_gram187_run0 := by decide +kernel

private theorem box12112_25_gram187_run : box12112_25_gram185_right.bind (run row12112Orientation.signs 6 0x7285b1737563653292865082) = box12112_25_gram187_run0 :=
  box12112_25_gram187_run0_eq

private def box12112_25_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram187_run0 0 0 2 3 (37219889941184) false).map Grid.toRows)
private def box12112_25_gram187_left : Option (Grid 12) := box12112_25_gram187_leftRows.map Grid.ofRows
private theorem box12112_25_gram187_left_eq : splitChild? row12112Orientation.signs box12112_25_gram187_run0 0 0 2 3 (37219889941184) false = box12112_25_gram187_left := by decide +kernel

private def box12112_25_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram187_run0 0 0 2 3 (37219889941184) true).map Grid.toRows)
private def box12112_25_gram187_right : Option (Grid 12) := box12112_25_gram187_rightRows.map Grid.ofRows
private theorem box12112_25_gram187_right_eq : splitChild? row12112Orientation.signs box12112_25_gram187_run0 0 0 2 3 (37219889941184) true = box12112_25_gram187_right := by decide +kernel

private def box12112_25_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram187_left.bind (run row12112Orientation.signs 13 0xb37271326197a1947283b2635382917271326132513280322130))).map Grid.toRows)
private def box12112_25_gram188_run0 : Option (Grid 12) := box12112_25_gram188_run0Rows.map Grid.ofRows
private theorem box12112_25_gram188_run0_eq : (box12112_25_gram187_left.bind (run row12112Orientation.signs 13 0xb37271326197a1947283b2635382917271326132513280322130)) = box12112_25_gram188_run0 := by decide +kernel

private theorem box12112_25_gram188_run : box12112_25_gram187_left.bind (run row12112Orientation.signs 13 0xb37271326197a1947283b2635382917271326132513280322130) = box12112_25_gram188_run0 :=
  box12112_25_gram188_run0_eq

private def box12112_25_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram188_run0 0 0 3 6 (-21638808480306) false).map Grid.toRows)
private def box12112_25_gram188_left : Option (Grid 12) := box12112_25_gram188_leftRows.map Grid.ofRows
private theorem box12112_25_gram188_left_eq : splitChild? row12112Orientation.signs box12112_25_gram188_run0 0 0 3 6 (-21638808480306) false = box12112_25_gram188_left := by decide +kernel

private def box12112_25_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram188_run0 0 0 3 6 (-21638808480306) true).map Grid.toRows)
private def box12112_25_gram188_right : Option (Grid 12) := box12112_25_gram188_rightRows.map Grid.ofRows
private theorem box12112_25_gram188_right_eq : splitChild? row12112Orientation.signs box12112_25_gram188_run0 0 0 3 6 (-21638808480306) true = box12112_25_gram188_right := by decide +kernel

private def box12112_25_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram188_left.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a742a342a632a3214321a194a964748342632163a653a25364324271a321432174ba43986197a194a98497834263a253b4326432a3414231a721432184904398a3b79365906542639582a172648140819271907143616031a72184906480428043104398917693659065b263716321639582a1727032849140818196a2857285a875849192719071a721619781969286b3769176a2859065768386737563816371637063506286327632653261326032))).map Grid.toRows)
private def box12112_25_gram189_run0 : Option (Grid 12) := box12112_25_gram189_run0Rows.map Grid.ofRows
private theorem box12112_25_gram189_run0_eq : (box12112_25_gram188_left.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a742a342a632a3214321a194a964748342632163a653a25364324271a321432174ba43986197a194a98497834263a253b4326432a3414231a721432184904398a3b79365906542639582a172648140819271907143616031a72184906480428043104398917693659065b263716321639582a1727032849140818196a2857285a875849192719071a721619781969286b3769176a2859065768386737563816371637063506286327632653261326032)) = box12112_25_gram189_run0 := by decide +kernel

private def box12112_25_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram189_run0.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a742a342a632a3214321a194a964748342632163a653a25364324271a321432174ba43986197a194a98497834263a253b4326432a3414231a721432184904398a3b79365906542639582a172648140819271907143616031a72184906480428043104398917693659065b26371632163))).map Grid.toRows)
private def box12112_25_gram189_run32 : Option (Grid 12) := box12112_25_gram189_run32Rows.map Grid.ofRows
private theorem box12112_25_gram189_run32_eq : (box12112_25_gram189_run0.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a742a342a632a3214321a194a964748342632163a653a25364324271a321432174ba43986197a194a98497834263a253b4326432a3414231a721432184904398a3b79365906542639582a172648140819271907143616031a72184906480428043104398917693659065b26371632163)) = box12112_25_gram189_run32 := by decide +kernel

private def box12112_25_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram189_run32.bind (run row12112Orientation.signs 28 0xa653a64343a2a372a742a342a632a3214321a194a964748342632163a653a25364324271a321432174ba43986197a194a98497834263a253))).map Grid.toRows)
private def box12112_25_gram189_run64 : Option (Grid 12) := box12112_25_gram189_run64Rows.map Grid.ofRows
private theorem box12112_25_gram189_run64_eq : (box12112_25_gram189_run32.bind (run row12112Orientation.signs 28 0xa653a64343a2a372a742a342a632a3214321a194a964748342632163a653a25364324271a321432174ba43986197a194a98497834263a253)) = box12112_25_gram189_run64 := by decide +kernel

private theorem box12112_25_gram189_run : box12112_25_gram188_left.bind (run row12112Orientation.signs 92 0xa653a64343a2a372a742a342a632a3214321a194a964748342632163a653a25364324271a321432174ba43986197a194a98497834263a253b4326432a3414231a721432184904398a3b79365906542639582a172648140819271907143616031a72184906480428043104398917693659065b263716321639582a1727032849140818196a2857285a875849192719071a721619781969286b3769176a2859065768386737563816371637063506286327632653261326032) = box12112_25_gram189_run64 :=
  run_from_eq row12112Orientation.signs 32 60 0xa653a64343a2a372a742a342a632a3214321a194a964748342632163a653a25364324271a321432174ba43986197a194a98497834263a253b4326432a3414231a721432184904398a3b79365906542639582a172648140819271907143616031a72184906480428043104398917693659065b263716321639582a1727032849140818196a2857285a875849192719071a721619781969286b3769176a2859065768386737563816371637063506286327632653261326032 box12112_25_gram189_run0_eq (run_from_eq row12112Orientation.signs 32 28 0xa653a64343a2a372a742a342a632a3214321a194a964748342632163a653a25364324271a321432174ba43986197a194a98497834263a253b4326432a3414231a721432184904398a3b79365906542639582a172648140819271907143616031a72184906480428043104398917693659065b26371632163 box12112_25_gram189_run32_eq (box12112_25_gram189_run64_eq))

def box12112_25_gram189 : Tree 12 := .close 92 0xa653a64343a2a372a742a342a632a3214321a194a964748342632163a653a25364324271a321432174ba43986197a194a98497834263a253b4326432a3414231a721432184904398a3b79365906542639582a172648140819271907143616031a72184906480428043104398917693659065b263716321639582a1727032849140818196a2857285a875849192719071a721619781969286b3769176a2859065768386737563816371637063506286327632653261326032
private theorem box12112_25_gram189_checked : box12112_25_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram188_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram189_run (by decide +kernel)

private def box12112_25_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram188_right.bind (run row12112Orientation.signs 32 0x73212130321071baa1b721b7b1a672a4b1a461a4a164a6b364a342a3a763b2634263a163a653a25343a2a372a742a34274326432b1324271432174bab387b863b2634263a253b432a721a3214321b3877483b863b2634263a253a172a341a72143216480428043984263a253a341432184904398a3b742969365a1726481438140819271a721849040819071405181637163516321639582a17284916197b387917690659783b863816371636197b3879286936597838673958276327032927192869176a2857285a87593658673b863756371639582763292719071a7216197b38792869176a285728576838673b863756350627632653261326032))).map Grid.toRows)
private def box12112_25_gram190_run0 : Option (Grid 12) := box12112_25_gram190_run0Rows.map Grid.ofRows
private theorem box12112_25_gram190_run0_eq : (box12112_25_gram188_right.bind (run row12112Orientation.signs 32 0x73212130321071baa1b721b7b1a672a4b1a461a4a164a6b364a342a3a763b2634263a163a653a25343a2a372a742a34274326432b1324271432174bab387b863b2634263a253b432a721a3214321b3877483b863b2634263a253a172a341a72143216480428043984263a253a341432184904398a3b742969365a1726481438140819271a721849040819071405181637163516321639582a17284916197b387917690659783b863816371636197b3879286936597838673958276327032927192869176a2857285a87593658673b863756371639582763292719071a7216197b38792869176a285728576838673b863756350627632653261326032)) = box12112_25_gram190_run0 := by decide +kernel

private def box12112_25_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram190_run0.bind (run row12112Orientation.signs 32 0x73212130321071baa1b721b7b1a672a4b1a461a4a164a6b364a342a3a763b2634263a163a653a25343a2a372a742a34274326432b1324271432174bab387b863b2634263a253b432a721a3214321b3877483b863b2634263a253a172a341a72143216480428043984263a253a341432184904398a3b742969365a1726481438140819271a721849040819071405181637163516321639582a17284916197b387917690659783b863816371636197b387928693659783867395827632))).map Grid.toRows)
private def box12112_25_gram190_run32 : Option (Grid 12) := box12112_25_gram190_run32Rows.map Grid.ofRows
private theorem box12112_25_gram190_run32_eq : (box12112_25_gram190_run0.bind (run row12112Orientation.signs 32 0x73212130321071baa1b721b7b1a672a4b1a461a4a164a6b364a342a3a763b2634263a163a653a25343a2a372a742a34274326432b1324271432174bab387b863b2634263a253b432a721a3214321b3877483b863b2634263a253a172a341a72143216480428043984263a253a341432184904398a3b742969365a1726481438140819271a721849040819071405181637163516321639582a17284916197b387917690659783b863816371636197b387928693659783867395827632)) = box12112_25_gram190_run32 := by decide +kernel

private def box12112_25_gram190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram190_run32.bind (run row12112Orientation.signs 32 0x73212130321071baa1b721b7b1a672a4b1a461a4a164a6b364a342a3a763b2634263a163a653a25343a2a372a742a34274326432b1324271432174bab387b863b2634263a253b432a721a3214321b3877483b863b2634263a253a172a341a72143216480428043984263a253a341432184904398a3b742969365a172))).map Grid.toRows)
private def box12112_25_gram190_run64 : Option (Grid 12) := box12112_25_gram190_run64Rows.map Grid.ofRows
private theorem box12112_25_gram190_run64_eq : (box12112_25_gram190_run32.bind (run row12112Orientation.signs 32 0x73212130321071baa1b721b7b1a672a4b1a461a4a164a6b364a342a3a763b2634263a163a653a25343a2a372a742a34274326432b1324271432174bab387b863b2634263a253b432a721a3214321b3877483b863b2634263a253a172a341a72143216480428043984263a253a341432184904398a3b742969365a172)) = box12112_25_gram190_run64 := by decide +kernel

private def box12112_25_gram190_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram190_run64.bind (run row12112Orientation.signs 30 0x73212130321071baa1b721b7b1a672a4b1a461a4a164a6b364a342a3a763b2634263a163a653a25343a2a372a742a34274326432b1324271432174ba))).map Grid.toRows)
private def box12112_25_gram190_run96 : Option (Grid 12) := box12112_25_gram190_run96Rows.map Grid.ofRows
private theorem box12112_25_gram190_run96_eq : (box12112_25_gram190_run64.bind (run row12112Orientation.signs 30 0x73212130321071baa1b721b7b1a672a4b1a461a4a164a6b364a342a3a763b2634263a163a653a25343a2a372a742a34274326432b1324271432174ba)) = box12112_25_gram190_run96 := by decide +kernel

private theorem box12112_25_gram190_run : box12112_25_gram188_right.bind (run row12112Orientation.signs 126 0x73212130321071baa1b721b7b1a672a4b1a461a4a164a6b364a342a3a763b2634263a163a653a25343a2a372a742a34274326432b1324271432174bab387b863b2634263a253b432a721a3214321b3877483b863b2634263a253a172a341a72143216480428043984263a253a341432184904398a3b742969365a1726481438140819271a721849040819071405181637163516321639582a17284916197b387917690659783b863816371636197b3879286936597838673958276327032927192869176a2857285a87593658673b863756371639582763292719071a7216197b38792869176a285728576838673b863756350627632653261326032) = box12112_25_gram190_run96 :=
  run_from_eq row12112Orientation.signs 32 94 0x73212130321071baa1b721b7b1a672a4b1a461a4a164a6b364a342a3a763b2634263a163a653a25343a2a372a742a34274326432b1324271432174bab387b863b2634263a253b432a721a3214321b3877483b863b2634263a253a172a341a72143216480428043984263a253a341432184904398a3b742969365a1726481438140819271a721849040819071405181637163516321639582a17284916197b387917690659783b863816371636197b3879286936597838673958276327032927192869176a2857285a87593658673b863756371639582763292719071a7216197b38792869176a285728576838673b863756350627632653261326032 box12112_25_gram190_run0_eq (run_from_eq row12112Orientation.signs 32 62 0x73212130321071baa1b721b7b1a672a4b1a461a4a164a6b364a342a3a763b2634263a163a653a25343a2a372a742a34274326432b1324271432174bab387b863b2634263a253b432a721a3214321b3877483b863b2634263a253a172a341a72143216480428043984263a253a341432184904398a3b742969365a1726481438140819271a721849040819071405181637163516321639582a17284916197b387917690659783b863816371636197b387928693659783867395827632 box12112_25_gram190_run32_eq (run_from_eq row12112Orientation.signs 32 30 0x73212130321071baa1b721b7b1a672a4b1a461a4a164a6b364a342a3a763b2634263a163a653a25343a2a372a742a34274326432b1324271432174bab387b863b2634263a253b432a721a3214321b3877483b863b2634263a253a172a341a72143216480428043984263a253a341432184904398a3b742969365a172 box12112_25_gram190_run64_eq (box12112_25_gram190_run96_eq)))

def box12112_25_gram190 : Tree 12 := .close 126 0x73212130321071baa1b721b7b1a672a4b1a461a4a164a6b364a342a3a763b2634263a163a653a25343a2a372a742a34274326432b1324271432174bab387b863b2634263a253b432a721a3214321b3877483b863b2634263a253a172a341a72143216480428043984263a253a341432184904398a3b742969365a1726481438140819271a721849040819071405181637163516321639582a17284916197b387917690659783b863816371636197b3879286936597838673958276327032927192869176a2857285a87593658673b863756371639582763292719071a7216197b38792869176a285728576838673b863756350627632653261326032
private theorem box12112_25_gram190_checked : box12112_25_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram188_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram190_run (by decide +kernel)

def box12112_25_gram188 : Tree 12 := .split 13 0xb37271326197a1947283b2635382917271326132513280322130 3 6 (-21638808480306) box12112_25_gram189 box12112_25_gram190
private theorem box12112_25_gram188_checked : box12112_25_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram187_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram188_run box12112_25_gram188_left_eq box12112_25_gram188_right_eq box12112_25_gram189_checked box12112_25_gram190_checked

private def box12112_25_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram187_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram191_run0 : Option (Grid 12) := box12112_25_gram191_run0Rows.map Grid.ofRows
private theorem box12112_25_gram191_run0_eq : (box12112_25_gram187_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram191_run0 := by decide +kernel

private theorem box12112_25_gram191_run : box12112_25_gram187_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram191_run0 :=
  box12112_25_gram191_run0_eq

def box12112_25_gram191 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram191_checked : box12112_25_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram187_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram191_run (by decide +kernel)

def box12112_25_gram187 : Tree 12 := .split 6 0x7285b1737563653292865082 2 3 (37219889941184) box12112_25_gram188 box12112_25_gram191
private theorem box12112_25_gram187_checked : box12112_25_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram187_run box12112_25_gram187_left_eq box12112_25_gram187_right_eq box12112_25_gram188_checked box12112_25_gram191_checked

def box12112_25_gram185 : Tree 12 := .split 4 0xb376768386738632 2 8 (-174296693467250) box12112_25_gram186 box12112_25_gram187
private theorem box12112_25_gram185_checked : box12112_25_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram184_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram185_run box12112_25_gram185_left_eq box12112_25_gram185_right_eq box12112_25_gram186_checked box12112_25_gram187_checked

private def box12112_25_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram184_right.bind (run row12112Orientation.signs 2 0xb387b863))).map Grid.toRows)
private def box12112_25_gram192_run0 : Option (Grid 12) := box12112_25_gram192_run0Rows.map Grid.ofRows
private theorem box12112_25_gram192_run0_eq : (box12112_25_gram184_right.bind (run row12112Orientation.signs 2 0xb387b863)) = box12112_25_gram192_run0 := by decide +kernel

private theorem box12112_25_gram192_run : box12112_25_gram184_right.bind (run row12112Orientation.signs 2 0xb387b863) = box12112_25_gram192_run0 :=
  box12112_25_gram192_run0_eq

private def box12112_25_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram192_run0 0 0 2 8 (-174296693467250) false).map Grid.toRows)
private def box12112_25_gram192_left : Option (Grid 12) := box12112_25_gram192_leftRows.map Grid.ofRows
private theorem box12112_25_gram192_left_eq : splitChild? row12112Orientation.signs box12112_25_gram192_run0 0 0 2 8 (-174296693467250) false = box12112_25_gram192_left := by decide +kernel

private def box12112_25_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram192_run0 0 0 2 8 (-174296693467250) true).map Grid.toRows)
private def box12112_25_gram192_right : Option (Grid 12) := box12112_25_gram192_rightRows.map Grid.ofRows
private theorem box12112_25_gram192_right_eq : splitChild? row12112Orientation.signs box12112_25_gram192_run0 0 0 2 8 (-174296693467250) true = box12112_25_gram192_right := by decide +kernel

private def box12112_25_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram192_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram193_run0 : Option (Grid 12) := box12112_25_gram193_run0Rows.map Grid.ofRows
private theorem box12112_25_gram193_run0_eq : (box12112_25_gram192_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram193_run0 := by decide +kernel

private theorem box12112_25_gram193_run : box12112_25_gram192_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram193_run0 :=
  box12112_25_gram193_run0_eq

def box12112_25_gram193 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram193_checked : box12112_25_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram192_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram193_run (by decide +kernel)

private def box12112_25_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram192_right.bind (run row12112Orientation.signs 4 0xb173b387b8635082))).map Grid.toRows)
private def box12112_25_gram194_run0 : Option (Grid 12) := box12112_25_gram194_run0Rows.map Grid.ofRows
private theorem box12112_25_gram194_run0_eq : (box12112_25_gram192_right.bind (run row12112Orientation.signs 4 0xb173b387b8635082)) = box12112_25_gram194_run0 := by decide +kernel

private theorem box12112_25_gram194_run : box12112_25_gram192_right.bind (run row12112Orientation.signs 4 0xb173b387b8635082) = box12112_25_gram194_run0 :=
  box12112_25_gram194_run0_eq

private def box12112_25_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram194_run0 0 0 2 3 (37219889941184) false).map Grid.toRows)
private def box12112_25_gram194_left : Option (Grid 12) := box12112_25_gram194_leftRows.map Grid.ofRows
private theorem box12112_25_gram194_left_eq : splitChild? row12112Orientation.signs box12112_25_gram194_run0 0 0 2 3 (37219889941184) false = box12112_25_gram194_left := by decide +kernel

private def box12112_25_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram194_run0 0 0 2 3 (37219889941184) true).map Grid.toRows)
private def box12112_25_gram194_right : Option (Grid 12) := box12112_25_gram194_rightRows.map Grid.ofRows
private theorem box12112_25_gram194_right_eq : splitChild? row12112Orientation.signs box12112_25_gram194_run0 0 0 2 3 (37219889941184) true = box12112_25_gram194_right := by decide +kernel

private def box12112_25_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram194_left.bind (run row12112Orientation.signs 32 0xa285b263b372a8b5b563b263b372b263b372b263b372b832b263b3729365a194b2639582b082b3729172b2637082b372928672858673b263b37276327532713270329271b263b3729172b263b372928672858673b2637632753265327132b38772857283b86375635382863276326532513280322130))).map Grid.toRows)
private def box12112_25_gram195_run0 : Option (Grid 12) := box12112_25_gram195_run0Rows.map Grid.ofRows
private theorem box12112_25_gram195_run0_eq : (box12112_25_gram194_left.bind (run row12112Orientation.signs 32 0xa285b263b372a8b5b563b263b372b263b372b263b372b832b263b3729365a194b2639582b082b3729172b2637082b372928672858673b263b37276327532713270329271b263b3729172b263b372928672858673b2637632753265327132b38772857283b86375635382863276326532513280322130)) = box12112_25_gram195_run0 := by decide +kernel

private def box12112_25_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram195_run0.bind (run row12112Orientation.signs 27 0xa285b263b372a8b5b563b263b372b263b372b263b372b832b263b3729365a194b2639582b082b3729172b2637082b372928672858673))).map Grid.toRows)
private def box12112_25_gram195_run32 : Option (Grid 12) := box12112_25_gram195_run32Rows.map Grid.ofRows
private theorem box12112_25_gram195_run32_eq : (box12112_25_gram195_run0.bind (run row12112Orientation.signs 27 0xa285b263b372a8b5b563b263b372b263b372b263b372b832b263b3729365a194b2639582b082b3729172b2637082b372928672858673)) = box12112_25_gram195_run32 := by decide +kernel

private theorem box12112_25_gram195_run : box12112_25_gram194_left.bind (run row12112Orientation.signs 59 0xa285b263b372a8b5b563b263b372b263b372b263b372b832b263b3729365a194b2639582b082b3729172b2637082b372928672858673b263b37276327532713270329271b263b3729172b263b372928672858673b2637632753265327132b38772857283b86375635382863276326532513280322130) = box12112_25_gram195_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xa285b263b372a8b5b563b263b372b263b372b263b372b832b263b3729365a194b2639582b082b3729172b2637082b372928672858673b263b37276327532713270329271b263b3729172b263b372928672858673b2637632753265327132b38772857283b86375635382863276326532513280322130 box12112_25_gram195_run0_eq (box12112_25_gram195_run32_eq)

private def box12112_25_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram195_run32 0 0 3 6 (-9832174715745) false).map Grid.toRows)
private def box12112_25_gram195_left : Option (Grid 12) := box12112_25_gram195_leftRows.map Grid.ofRows
private theorem box12112_25_gram195_left_eq : splitChild? row12112Orientation.signs box12112_25_gram195_run32 0 0 3 6 (-9832174715745) false = box12112_25_gram195_left := by decide +kernel

private def box12112_25_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram195_run32 0 0 3 6 (-9832174715745) true).map Grid.toRows)
private def box12112_25_gram195_right : Option (Grid 12) := box12112_25_gram195_rightRows.map Grid.ofRows
private theorem box12112_25_gram195_right_eq : splitChild? row12112Orientation.signs box12112_25_gram195_run32 0 0 3 6 (-9832174715745) true = box12112_25_gram195_right := by decide +kernel

private def box12112_25_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram195_left.bind (run row12112Orientation.signs 32 0xa0b8b863b2635163b063b082b372a0516197a8b57285a194b863b5637563b2635163b3729172a0529286728576837563b263b372506286327632653261326032))).map Grid.toRows)
private def box12112_25_gram196_run0 : Option (Grid 12) := box12112_25_gram196_run0Rows.map Grid.ofRows
private theorem box12112_25_gram196_run0_eq : (box12112_25_gram195_left.bind (run row12112Orientation.signs 32 0xa0b8b863b2635163b063b082b372a0516197a8b57285a194b863b5637563b2635163b3729172a0529286728576837563b263b372506286327632653261326032)) = box12112_25_gram196_run0 := by decide +kernel

private theorem box12112_25_gram196_run : box12112_25_gram195_left.bind (run row12112Orientation.signs 32 0xa0b8b863b2635163b063b082b372a0516197a8b57285a194b863b5637563b2635163b3729172a0529286728576837563b263b372506286327632653261326032) = box12112_25_gram196_run0 :=
  box12112_25_gram196_run0_eq

private def box12112_25_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram196_run0 0 0 2 8 (-168761676000750) false).map Grid.toRows)
private def box12112_25_gram196_left : Option (Grid 12) := box12112_25_gram196_leftRows.map Grid.ofRows
private theorem box12112_25_gram196_left_eq : splitChild? row12112Orientation.signs box12112_25_gram196_run0 0 0 2 8 (-168761676000750) false = box12112_25_gram196_left := by decide +kernel

private def box12112_25_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram196_run0 0 0 2 8 (-168761676000750) true).map Grid.toRows)
private def box12112_25_gram196_right : Option (Grid 12) := box12112_25_gram196_rightRows.map Grid.ofRows
private theorem box12112_25_gram196_right_eq : splitChild? row12112Orientation.signs box12112_25_gram196_run0 0 0 2 8 (-168761676000750) true = box12112_25_gram196_right := by decide +kernel

private def box12112_25_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram196_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram197_run0 : Option (Grid 12) := box12112_25_gram197_run0Rows.map Grid.ofRows
private theorem box12112_25_gram197_run0_eq : (box12112_25_gram196_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram197_run0 := by decide +kernel

private theorem box12112_25_gram197_run : box12112_25_gram196_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram197_run0 :=
  box12112_25_gram197_run0_eq

def box12112_25_gram197 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram197_checked : box12112_25_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram196_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram197_run (by decide +kernel)

private def box12112_25_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram196_right.bind (run row12112Orientation.signs 24 0x51baa1b7b1a5a194b563b37291726532a941a721a15051baa0b89286a8b5b1a57285b56351635382b872b372b132a150))).map Grid.toRows)
private def box12112_25_gram198_run0 : Option (Grid 12) := box12112_25_gram198_run0Rows.map Grid.ofRows
private theorem box12112_25_gram198_run0_eq : (box12112_25_gram196_right.bind (run row12112Orientation.signs 24 0x51baa1b7b1a5a194b563b37291726532a941a721a15051baa0b89286a8b5b1a57285b56351635382b872b372b132a150)) = box12112_25_gram198_run0 := by decide +kernel

private theorem box12112_25_gram198_run : box12112_25_gram196_right.bind (run row12112Orientation.signs 24 0x51baa1b7b1a5a194b563b37291726532a941a721a15051baa0b89286a8b5b1a57285b56351635382b872b372b132a150) = box12112_25_gram198_run0 :=
  box12112_25_gram198_run0_eq

def box12112_25_gram198 : Tree 12 := .close 24 0x51baa1b7b1a5a194b563b37291726532a941a721a15051baa0b89286a8b5b1a57285b56351635382b872b372b132a150
private theorem box12112_25_gram198_checked : box12112_25_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram196_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram198_run (by decide +kernel)

def box12112_25_gram196 : Tree 12 := .split 32 0xa0b8b863b2635163b063b082b372a0516197a8b57285a194b863b5637563b2635163b3729172a0529286728576837563b263b372506286327632653261326032 2 8 (-168761676000750) box12112_25_gram197 box12112_25_gram198
private theorem box12112_25_gram196_checked : box12112_25_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram195_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram196_run box12112_25_gram196_left_eq box12112_25_gram196_right_eq box12112_25_gram197_checked box12112_25_gram198_checked

private def box12112_25_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram195_right.bind (run row12112Orientation.signs 32 0xa065a6b365b3b5a3a3b2b372a372a732a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b2635163b063b3729172b13271329271a051a941a721a150a0b861979286a8b57285a1948673b863b5637563b2635163b063b37291727632a051a0b7619792867285a1947683918386737563b26381635163b063b372a17250627632653261326032a721))).map Grid.toRows)
private def box12112_25_gram199_run0 : Option (Grid 12) := box12112_25_gram199_run0Rows.map Grid.ofRows
private theorem box12112_25_gram199_run0_eq : (box12112_25_gram195_right.bind (run row12112Orientation.signs 32 0xa065a6b365b3b5a3a3b2b372a372a732a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b2635163b063b3729172b13271329271a051a941a721a150a0b861979286a8b57285a1948673b863b5637563b2635163b063b37291727632a051a0b7619792867285a1947683918386737563b26381635163b063b372a17250627632653261326032a721)) = box12112_25_gram199_run0 := by decide +kernel

private def box12112_25_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram199_run0.bind (run row12112Orientation.signs 32 0xa065a6b365b3b5a3a3b2b372a372a732a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b2635163b063b3729172b13271329271a051a941a721a150a0b861979286a8b57285a194))).map Grid.toRows)
private def box12112_25_gram199_run32 : Option (Grid 12) := box12112_25_gram199_run32Rows.map Grid.ofRows
private theorem box12112_25_gram199_run32_eq : (box12112_25_gram199_run0.bind (run row12112Orientation.signs 32 0xa065a6b365b3b5a3a3b2b372a372a732a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b2635163b063b3729172b13271329271a051a941a721a150a0b861979286a8b57285a194)) = box12112_25_gram199_run32 := by decide +kernel

private def box12112_25_gram199_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram199_run32.bind (run row12112Orientation.signs 9 0xa065a6b365b3b5a3a3b2b372a372a732a251))).map Grid.toRows)
private def box12112_25_gram199_run64 : Option (Grid 12) := box12112_25_gram199_run64Rows.map Grid.ofRows
private theorem box12112_25_gram199_run64_eq : (box12112_25_gram199_run32.bind (run row12112Orientation.signs 9 0xa065a6b365b3b5a3a3b2b372a372a732a251)) = box12112_25_gram199_run64 := by decide +kernel

private theorem box12112_25_gram199_run : box12112_25_gram195_right.bind (run row12112Orientation.signs 73 0xa065a6b365b3b5a3a3b2b372a372a732a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b2635163b063b3729172b13271329271a051a941a721a150a0b861979286a8b57285a1948673b863b5637563b2635163b063b37291727632a051a0b7619792867285a1947683918386737563b26381635163b063b372a17250627632653261326032a721) = box12112_25_gram199_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0xa065a6b365b3b5a3a3b2b372a372a732a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b2635163b063b3729172b13271329271a051a941a721a150a0b861979286a8b57285a1948673b863b5637563b2635163b063b37291727632a051a0b7619792867285a1947683918386737563b26381635163b063b372a17250627632653261326032a721 box12112_25_gram199_run0_eq (run_from_eq row12112Orientation.signs 32 9 0xa065a6b365b3b5a3a3b2b372a372a732a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b2635163b063b3729172b13271329271a051a941a721a150a0b861979286a8b57285a194 box12112_25_gram199_run32_eq (box12112_25_gram199_run64_eq))

def box12112_25_gram199 : Tree 12 := .close 73 0xa065a6b365b3b5a3a3b2b372a372a732a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b2635163b063b3729172b13271329271a051a941a721a150a0b861979286a8b57285a1948673b863b5637563b2635163b063b37291727632a051a0b7619792867285a1947683918386737563b26381635163b063b372a17250627632653261326032a721
private theorem box12112_25_gram199_checked : box12112_25_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram195_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram199_run (by decide +kernel)

def box12112_25_gram195 : Tree 12 := .split 59 0xa285b263b372a8b5b563b263b372b263b372b263b372b832b263b3729365a194b2639582b082b3729172b2637082b372928672858673b263b37276327532713270329271b263b3729172b263b372928672858673b2637632753265327132b38772857283b86375635382863276326532513280322130 3 6 (-9832174715745) box12112_25_gram196 box12112_25_gram199
private theorem box12112_25_gram195_checked : box12112_25_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram194_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram195_run box12112_25_gram195_left_eq box12112_25_gram195_right_eq box12112_25_gram196_checked box12112_25_gram199_checked

private def box12112_25_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram194_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram200_run0 : Option (Grid 12) := box12112_25_gram200_run0Rows.map Grid.ofRows
private theorem box12112_25_gram200_run0_eq : (box12112_25_gram194_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram200_run0 := by decide +kernel

private theorem box12112_25_gram200_run : box12112_25_gram194_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram200_run0 :=
  box12112_25_gram200_run0_eq

def box12112_25_gram200 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram200_checked : box12112_25_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram194_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram200_run (by decide +kernel)

def box12112_25_gram194 : Tree 12 := .split 4 0xb173b387b8635082 2 3 (37219889941184) box12112_25_gram195 box12112_25_gram200
private theorem box12112_25_gram194_checked : box12112_25_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram192_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram194_run box12112_25_gram194_left_eq box12112_25_gram194_right_eq box12112_25_gram195_checked box12112_25_gram200_checked

def box12112_25_gram192 : Tree 12 := .split 2 0xb387b863 2 8 (-174296693467250) box12112_25_gram193 box12112_25_gram194
private theorem box12112_25_gram192_checked : box12112_25_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram184_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram192_run box12112_25_gram192_left_eq box12112_25_gram192_right_eq box12112_25_gram193_checked box12112_25_gram194_checked

def box12112_25_gram184 : Tree 12 := .split 2 0x72838632 3 6 (-15735491598025) box12112_25_gram185 box12112_25_gram192
private theorem box12112_25_gram184_checked : box12112_25_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram183_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram184_run box12112_25_gram184_left_eq box12112_25_gram184_right_eq box12112_25_gram185_checked box12112_25_gram192_checked

private def box12112_25_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram183_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram201_run0 : Option (Grid 12) := box12112_25_gram201_run0Rows.map Grid.ofRows
private theorem box12112_25_gram201_run0_eq : (box12112_25_gram183_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram201_run0 := by decide +kernel

private theorem box12112_25_gram201_run : box12112_25_gram183_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram201_run0 :=
  box12112_25_gram201_run0_eq

def box12112_25_gram201 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram201_checked : box12112_25_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram183_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram201_run (by decide +kernel)

def box12112_25_gram183 : Tree 12 := .split 0 0x0 2 3 (47304795531290) box12112_25_gram184 box12112_25_gram201
private theorem box12112_25_gram183_checked : box12112_25_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram181_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram183_run box12112_25_gram183_left_eq box12112_25_gram183_right_eq box12112_25_gram184_checked box12112_25_gram201_checked

def box12112_25_gram181 : Tree 12 := .split 0 0x0 2 8 (-185366728400250) box12112_25_gram182 box12112_25_gram183
private theorem box12112_25_gram181_checked : box12112_25_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram180_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram181_run box12112_25_gram181_left_eq box12112_25_gram181_right_eq box12112_25_gram182_checked box12112_25_gram183_checked

private theorem box12112_25_gram202_run : box12112_25_gram180_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram180_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram180_right

private def box12112_25_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram180_right 0 0 2 8 (-185908604231445) false).map Grid.toRows)
private def box12112_25_gram202_left : Option (Grid 12) := box12112_25_gram202_leftRows.map Grid.ofRows
private theorem box12112_25_gram202_left_eq : splitChild? row12112Orientation.signs box12112_25_gram180_right 0 0 2 8 (-185908604231445) false = box12112_25_gram202_left := by decide +kernel

private def box12112_25_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram180_right 0 0 2 8 (-185908604231445) true).map Grid.toRows)
private def box12112_25_gram202_right : Option (Grid 12) := box12112_25_gram202_rightRows.map Grid.ofRows
private theorem box12112_25_gram202_right_eq : splitChild? row12112Orientation.signs box12112_25_gram180_right 0 0 2 8 (-185908604231445) true = box12112_25_gram202_right := by decide +kernel

private def box12112_25_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram202_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram203_run0 : Option (Grid 12) := box12112_25_gram203_run0Rows.map Grid.ofRows
private theorem box12112_25_gram203_run0_eq : (box12112_25_gram202_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram203_run0 := by decide +kernel

private theorem box12112_25_gram203_run : box12112_25_gram202_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram203_run0 :=
  box12112_25_gram203_run0_eq

def box12112_25_gram203 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram203_checked : box12112_25_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram202_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram203_run (by decide +kernel)

private theorem box12112_25_gram204_run : box12112_25_gram202_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram202_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram202_right

private def box12112_25_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram202_right 0 0 2 3 (47437684943638) false).map Grid.toRows)
private def box12112_25_gram204_left : Option (Grid 12) := box12112_25_gram204_leftRows.map Grid.ofRows
private theorem box12112_25_gram204_left_eq : splitChild? row12112Orientation.signs box12112_25_gram202_right 0 0 2 3 (47437684943638) false = box12112_25_gram204_left := by decide +kernel

private def box12112_25_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram202_right 0 0 2 3 (47437684943638) true).map Grid.toRows)
private def box12112_25_gram204_right : Option (Grid 12) := box12112_25_gram204_rightRows.map Grid.ofRows
private theorem box12112_25_gram204_right_eq : splitChild? row12112Orientation.signs box12112_25_gram202_right 0 0 2 3 (47437684943638) true = box12112_25_gram204_right := by decide +kernel

private def box12112_25_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram204_left.bind (run row12112Orientation.signs 3 0x516265322130))).map Grid.toRows)
private def box12112_25_gram205_run0 : Option (Grid 12) := box12112_25_gram205_run0Rows.map Grid.ofRows
private theorem box12112_25_gram205_run0_eq : (box12112_25_gram204_left.bind (run row12112Orientation.signs 3 0x516265322130)) = box12112_25_gram205_run0 := by decide +kernel

private theorem box12112_25_gram205_run : box12112_25_gram204_left.bind (run row12112Orientation.signs 3 0x516265322130) = box12112_25_gram205_run0 :=
  box12112_25_gram205_run0_eq

private def box12112_25_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram205_run0 0 0 3 6 (7877775931097) false).map Grid.toRows)
private def box12112_25_gram205_left : Option (Grid 12) := box12112_25_gram205_leftRows.map Grid.ofRows
private theorem box12112_25_gram205_left_eq : splitChild? row12112Orientation.signs box12112_25_gram205_run0 0 0 3 6 (7877775931097) false = box12112_25_gram205_left := by decide +kernel

private def box12112_25_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram205_run0 0 0 3 6 (7877775931097) true).map Grid.toRows)
private def box12112_25_gram205_right : Option (Grid 12) := box12112_25_gram205_rightRows.map Grid.ofRows
private theorem box12112_25_gram205_right_eq : splitChild? row12112Orientation.signs box12112_25_gram205_run0 0 0 3 6 (7877775931097) true = box12112_25_gram205_right := by decide +kernel

private def box12112_25_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram205_left.bind (run row12112Orientation.signs 3 0x768386326132))).map Grid.toRows)
private def box12112_25_gram206_run0 : Option (Grid 12) := box12112_25_gram206_run0Rows.map Grid.ofRows
private theorem box12112_25_gram206_run0_eq : (box12112_25_gram205_left.bind (run row12112Orientation.signs 3 0x768386326132)) = box12112_25_gram206_run0 := by decide +kernel

private theorem box12112_25_gram206_run : box12112_25_gram205_left.bind (run row12112Orientation.signs 3 0x768386326132) = box12112_25_gram206_run0 :=
  box12112_25_gram206_run0_eq

private def box12112_25_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram206_run0 0 0 2 8 (-174567631382848) false).map Grid.toRows)
private def box12112_25_gram206_left : Option (Grid 12) := box12112_25_gram206_leftRows.map Grid.ofRows
private theorem box12112_25_gram206_left_eq : splitChild? row12112Orientation.signs box12112_25_gram206_run0 0 0 2 8 (-174567631382848) false = box12112_25_gram206_left := by decide +kernel

private def box12112_25_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram206_run0 0 0 2 8 (-174567631382848) true).map Grid.toRows)
private def box12112_25_gram206_right : Option (Grid 12) := box12112_25_gram206_rightRows.map Grid.ofRows
private theorem box12112_25_gram206_right_eq : splitChild? row12112Orientation.signs box12112_25_gram206_run0 0 0 2 8 (-174567631382848) true = box12112_25_gram206_right := by decide +kernel

private def box12112_25_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram206_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram207_run0 : Option (Grid 12) := box12112_25_gram207_run0Rows.map Grid.ofRows
private theorem box12112_25_gram207_run0_eq : (box12112_25_gram206_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram207_run0 := by decide +kernel

private theorem box12112_25_gram207_run : box12112_25_gram206_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram207_run0 :=
  box12112_25_gram207_run0_eq

def box12112_25_gram207 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram207_checked : box12112_25_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram206_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram207_run (by decide +kernel)

private def box12112_25_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram206_right.bind (run row12112Orientation.signs 5 0xb387b165b86351635082))).map Grid.toRows)
private def box12112_25_gram208_run0 : Option (Grid 12) := box12112_25_gram208_run0Rows.map Grid.ofRows
private theorem box12112_25_gram208_run0_eq : (box12112_25_gram206_right.bind (run row12112Orientation.signs 5 0xb387b165b86351635082)) = box12112_25_gram208_run0 := by decide +kernel

private theorem box12112_25_gram208_run : box12112_25_gram206_right.bind (run row12112Orientation.signs 5 0xb387b165b86351635082) = box12112_25_gram208_run0 :=
  box12112_25_gram208_run0_eq

private def box12112_25_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram208_run0 0 0 2 3 (37286334647358) false).map Grid.toRows)
private def box12112_25_gram208_left : Option (Grid 12) := box12112_25_gram208_leftRows.map Grid.ofRows
private theorem box12112_25_gram208_left_eq : splitChild? row12112Orientation.signs box12112_25_gram208_run0 0 0 2 3 (37286334647358) false = box12112_25_gram208_left := by decide +kernel

private def box12112_25_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram208_run0 0 0 2 3 (37286334647358) true).map Grid.toRows)
private def box12112_25_gram208_right : Option (Grid 12) := box12112_25_gram208_rightRows.map Grid.ofRows
private theorem box12112_25_gram208_right_eq : splitChild? row12112Orientation.signs box12112_25_gram208_run0 0 0 2 3 (37286334647358) true = box12112_25_gram208_right := by decide +kernel

private def box12112_25_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram208_left.bind (run row12112Orientation.signs 32 0xa0b8a8b5b563b263b063b372b832a051a150a0b8a8b5b563b263b082b372b832a051b263b063b372b263b372b263b372a194b263b3729172927192868673b263b3729172763271327285b263b37275327285b263b372b2635163b372a052753265329286728572837563b2635382506286528632653261325132803260322130))).map Grid.toRows)
private def box12112_25_gram209_run0 : Option (Grid 12) := box12112_25_gram209_run0Rows.map Grid.ofRows
private theorem box12112_25_gram209_run0_eq : (box12112_25_gram208_left.bind (run row12112Orientation.signs 32 0xa0b8a8b5b563b263b063b372b832a051a150a0b8a8b5b563b263b082b372b832a051b263b063b372b263b372b263b372a194b263b3729172927192868673b263b3729172763271327285b263b37275327285b263b372b2635163b372a052753265329286728572837563b2635382506286528632653261325132803260322130)) = box12112_25_gram209_run0 := by decide +kernel

private def box12112_25_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram209_run0.bind (run row12112Orientation.signs 32 0xa0b8a8b5b563b263b063b372b832a051a150a0b8a8b5b563b263b082b372b832a051b263b063b372b263b372b263b372a194b263b3729172927192868673b263))).map Grid.toRows)
private def box12112_25_gram209_run32 : Option (Grid 12) := box12112_25_gram209_run32Rows.map Grid.ofRows
private theorem box12112_25_gram209_run32_eq : (box12112_25_gram209_run0.bind (run row12112Orientation.signs 32 0xa0b8a8b5b563b263b063b372b832a051a150a0b8a8b5b563b263b082b372b832a051b263b063b372b263b372b263b372a194b263b3729172927192868673b263)) = box12112_25_gram209_run32 := by decide +kernel

private theorem box12112_25_gram209_run : box12112_25_gram208_left.bind (run row12112Orientation.signs 64 0xa0b8a8b5b563b263b063b372b832a051a150a0b8a8b5b563b263b082b372b832a051b263b063b372b263b372b263b372a194b263b3729172927192868673b263b3729172763271327285b263b37275327285b263b372b2635163b372a052753265329286728572837563b2635382506286528632653261325132803260322130) = box12112_25_gram209_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0xa0b8a8b5b563b263b063b372b832a051a150a0b8a8b5b563b263b082b372b832a051b263b063b372b263b372b263b372a194b263b3729172927192868673b263b3729172763271327285b263b37275327285b263b372b2635163b372a052753265329286728572837563b2635382506286528632653261325132803260322130 box12112_25_gram209_run0_eq (box12112_25_gram209_run32_eq)

private def box12112_25_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram209_run32 0 0 3 6 (1974459048816) false).map Grid.toRows)
private def box12112_25_gram209_left : Option (Grid 12) := box12112_25_gram209_leftRows.map Grid.ofRows
private theorem box12112_25_gram209_left_eq : splitChild? row12112Orientation.signs box12112_25_gram209_run32 0 0 3 6 (1974459048816) false = box12112_25_gram209_left := by decide +kernel

private def box12112_25_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram209_run32 0 0 3 6 (1974459048816) true).map Grid.toRows)
private def box12112_25_gram209_right : Option (Grid 12) := box12112_25_gram209_rightRows.map Grid.ofRows
private theorem box12112_25_gram209_right_eq : splitChild? row12112Orientation.signs box12112_25_gram209_run32 0 0 3 6 (1974459048816) true = box12112_25_gram209_right := by decide +kernel

private def box12112_25_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram209_left.bind (run row12112Orientation.signs 32 0x21a3a163a653a2536153a3b2b3a2b372a372a251a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863b5637563b263b063b082b372b172917271329271a051a721a150a0b892869176a8b5a285728576838673b863b5637563b2635163b063b372506286327632653261326032a051a150))).map Grid.toRows)
private def box12112_25_gram210_run0 : Option (Grid 12) := box12112_25_gram210_run0Rows.map Grid.ofRows
private theorem box12112_25_gram210_run0_eq : (box12112_25_gram209_left.bind (run row12112Orientation.signs 32 0x21a3a163a653a2536153a3b2b3a2b372a372a251a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863b5637563b263b063b082b372b172917271329271a051a721a150a0b892869176a8b5a285728576838673b863b5637563b2635163b063b372506286327632653261326032a051a150)) = box12112_25_gram210_run0 := by decide +kernel

private def box12112_25_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram210_run0.bind (run row12112Orientation.signs 27 0x21a3a163a653a2536153a3b2b3a2b372a372a251a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863b5637563b263b063))).map Grid.toRows)
private def box12112_25_gram210_run32 : Option (Grid 12) := box12112_25_gram210_run32Rows.map Grid.ofRows
private theorem box12112_25_gram210_run32_eq : (box12112_25_gram210_run0.bind (run row12112Orientation.signs 27 0x21a3a163a653a2536153a3b2b3a2b372a372a251a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863b5637563b263b063)) = box12112_25_gram210_run32 := by decide +kernel

private theorem box12112_25_gram210_run : box12112_25_gram209_left.bind (run row12112Orientation.signs 59 0x21a3a163a653a2536153a3b2b3a2b372a372a251a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863b5637563b263b063b082b372b172917271329271a051a721a150a0b892869176a8b5a285728576838673b863b5637563b2635163b063b372506286327632653261326032a051a150) = box12112_25_gram210_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x21a3a163a653a2536153a3b2b3a2b372a372a251a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863b5637563b263b063b082b372b172917271329271a051a721a150a0b892869176a8b5a285728576838673b863b5637563b2635163b063b372506286327632653261326032a051a150 box12112_25_gram210_run0_eq (box12112_25_gram210_run32_eq)

def box12112_25_gram210 : Tree 12 := .close 59 0x21a3a163a653a2536153a3b2b3a2b372a372a251a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863b5637563b263b063b082b372b172917271329271a051a721a150a0b892869176a8b5a285728576838673b863b5637563b2635163b063b372506286327632653261326032a051a150
private theorem box12112_25_gram210_checked : box12112_25_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram209_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram210_run (by decide +kernel)

private def box12112_25_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram209_right.bind (run row12112Orientation.signs 32 0x21a3a163a653a253a3b2b372a251a321a1502150a31051baa0b8a3b7a8b5b1a5a194b863b563b263b063b372b17291727132a051a721a150a0b89286a8b5a28572858673b863b5637563b2635163b0635062763265326132))).map Grid.toRows)
private def box12112_25_gram211_run0 : Option (Grid 12) := box12112_25_gram211_run0Rows.map Grid.ofRows
private theorem box12112_25_gram211_run0_eq : (box12112_25_gram209_right.bind (run row12112Orientation.signs 32 0x21a3a163a653a253a3b2b372a251a321a1502150a31051baa0b8a3b7a8b5b1a5a194b863b563b263b063b372b17291727132a051a721a150a0b89286a8b5a28572858673b863b5637563b2635163b0635062763265326132)) = box12112_25_gram211_run0 := by decide +kernel

private def box12112_25_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram211_run0.bind (run row12112Orientation.signs 12 0x21a3a163a653a253a3b2b372a251a321a1502150a31051ba))).map Grid.toRows)
private def box12112_25_gram211_run32 : Option (Grid 12) := box12112_25_gram211_run32Rows.map Grid.ofRows
private theorem box12112_25_gram211_run32_eq : (box12112_25_gram211_run0.bind (run row12112Orientation.signs 12 0x21a3a163a653a253a3b2b372a251a321a1502150a31051ba)) = box12112_25_gram211_run32 := by decide +kernel

private theorem box12112_25_gram211_run : box12112_25_gram209_right.bind (run row12112Orientation.signs 44 0x21a3a163a653a253a3b2b372a251a321a1502150a31051baa0b8a3b7a8b5b1a5a194b863b563b263b063b372b17291727132a051a721a150a0b89286a8b5a28572858673b863b5637563b2635163b0635062763265326132) = box12112_25_gram211_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x21a3a163a653a253a3b2b372a251a321a1502150a31051baa0b8a3b7a8b5b1a5a194b863b563b263b063b372b17291727132a051a721a150a0b89286a8b5a28572858673b863b5637563b2635163b0635062763265326132 box12112_25_gram211_run0_eq (box12112_25_gram211_run32_eq)

def box12112_25_gram211 : Tree 12 := .close 44 0x21a3a163a653a253a3b2b372a251a321a1502150a31051baa0b8a3b7a8b5b1a5a194b863b563b263b063b372b17291727132a051a721a150a0b89286a8b5a28572858673b863b5637563b2635163b0635062763265326132
private theorem box12112_25_gram211_checked : box12112_25_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram209_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram211_run (by decide +kernel)

def box12112_25_gram209 : Tree 12 := .split 64 0xa0b8a8b5b563b263b063b372b832a051a150a0b8a8b5b563b263b082b372b832a051b263b063b372b263b372b263b372a194b263b3729172927192868673b263b3729172763271327285b263b37275327285b263b372b2635163b372a052753265329286728572837563b2635382506286528632653261325132803260322130 3 6 (1974459048816) box12112_25_gram210 box12112_25_gram211
private theorem box12112_25_gram209_checked : box12112_25_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram208_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram209_run box12112_25_gram209_left_eq box12112_25_gram209_right_eq box12112_25_gram210_checked box12112_25_gram211_checked

private def box12112_25_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram208_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram212_run0 : Option (Grid 12) := box12112_25_gram212_run0Rows.map Grid.ofRows
private theorem box12112_25_gram212_run0_eq : (box12112_25_gram208_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram212_run0 := by decide +kernel

private theorem box12112_25_gram212_run : box12112_25_gram208_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram212_run0 :=
  box12112_25_gram212_run0_eq

def box12112_25_gram212 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram212_checked : box12112_25_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram208_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram212_run (by decide +kernel)

def box12112_25_gram208 : Tree 12 := .split 5 0xb387b165b86351635082 2 3 (37286334647358) box12112_25_gram209 box12112_25_gram212
private theorem box12112_25_gram208_checked : box12112_25_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram206_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram208_run box12112_25_gram208_left_eq box12112_25_gram208_right_eq box12112_25_gram209_checked box12112_25_gram212_checked

def box12112_25_gram206 : Tree 12 := .split 3 0x768386326132 2 8 (-174567631382848) box12112_25_gram207 box12112_25_gram208
private theorem box12112_25_gram206_checked : box12112_25_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram205_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram206_run box12112_25_gram206_left_eq box12112_25_gram206_right_eq box12112_25_gram207_checked box12112_25_gram208_checked

private def box12112_25_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram205_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_25_gram213_run0 : Option (Grid 12) := box12112_25_gram213_run0Rows.map Grid.ofRows
private theorem box12112_25_gram213_run0_eq : (box12112_25_gram205_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_25_gram213_run0 := by decide +kernel

private theorem box12112_25_gram213_run : box12112_25_gram205_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_25_gram213_run0 :=
  box12112_25_gram213_run0_eq

private def box12112_25_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram213_run0 0 0 2 8 (-174567631382848) false).map Grid.toRows)
private def box12112_25_gram213_left : Option (Grid 12) := box12112_25_gram213_leftRows.map Grid.ofRows
private theorem box12112_25_gram213_left_eq : splitChild? row12112Orientation.signs box12112_25_gram213_run0 0 0 2 8 (-174567631382848) false = box12112_25_gram213_left := by decide +kernel

private def box12112_25_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram213_run0 0 0 2 8 (-174567631382848) true).map Grid.toRows)
private def box12112_25_gram213_right : Option (Grid 12) := box12112_25_gram213_rightRows.map Grid.ofRows
private theorem box12112_25_gram213_right_eq : splitChild? row12112Orientation.signs box12112_25_gram213_run0 0 0 2 8 (-174567631382848) true = box12112_25_gram213_right := by decide +kernel

private def box12112_25_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram213_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram214_run0 : Option (Grid 12) := box12112_25_gram214_run0Rows.map Grid.ofRows
private theorem box12112_25_gram214_run0_eq : (box12112_25_gram213_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram214_run0 := by decide +kernel

private theorem box12112_25_gram214_run : box12112_25_gram213_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram214_run0 :=
  box12112_25_gram214_run0_eq

def box12112_25_gram214 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram214_checked : box12112_25_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram213_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram214_run (by decide +kernel)

private def box12112_25_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram213_right.bind (run row12112Orientation.signs 2 0xb1735082))).map Grid.toRows)
private def box12112_25_gram215_run0 : Option (Grid 12) := box12112_25_gram215_run0Rows.map Grid.ofRows
private theorem box12112_25_gram215_run0_eq : (box12112_25_gram213_right.bind (run row12112Orientation.signs 2 0xb1735082)) = box12112_25_gram215_run0 := by decide +kernel

private theorem box12112_25_gram215_run : box12112_25_gram213_right.bind (run row12112Orientation.signs 2 0xb1735082) = box12112_25_gram215_run0 :=
  box12112_25_gram215_run0_eq

private def box12112_25_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram215_run0 0 0 2 3 (37286334647358) false).map Grid.toRows)
private def box12112_25_gram215_left : Option (Grid 12) := box12112_25_gram215_leftRows.map Grid.ofRows
private theorem box12112_25_gram215_left_eq : splitChild? row12112Orientation.signs box12112_25_gram215_run0 0 0 2 3 (37286334647358) false = box12112_25_gram215_left := by decide +kernel

private def box12112_25_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram215_run0 0 0 2 3 (37286334647358) true).map Grid.toRows)
private def box12112_25_gram215_right : Option (Grid 12) := box12112_25_gram215_rightRows.map Grid.ofRows
private theorem box12112_25_gram215_right_eq : splitChild? row12112Orientation.signs box12112_25_gram215_run0 0 0 2 3 (37286334647358) true = box12112_25_gram215_right := by decide +kernel

private def box12112_25_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram215_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3727285a0527532728572837563b26353825062863265322130))).map Grid.toRows)
private def box12112_25_gram216_run0 : Option (Grid 12) := box12112_25_gram216_run0Rows.map Grid.ofRows
private theorem box12112_25_gram216_run0_eq : (box12112_25_gram215_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3727285a0527532728572837563b26353825062863265322130)) = box12112_25_gram216_run0 := by decide +kernel

private theorem box12112_25_gram216_run : box12112_25_gram215_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3727285a0527532728572837563b26353825062863265322130) = box12112_25_gram216_run0 :=
  box12112_25_gram216_run0_eq

private def box12112_25_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram216_run0 0 0 3 6 (13781092813378) false).map Grid.toRows)
private def box12112_25_gram216_left : Option (Grid 12) := box12112_25_gram216_leftRows.map Grid.ofRows
private theorem box12112_25_gram216_left_eq : splitChild? row12112Orientation.signs box12112_25_gram216_run0 0 0 3 6 (13781092813378) false = box12112_25_gram216_left := by decide +kernel

private def box12112_25_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram216_run0 0 0 3 6 (13781092813378) true).map Grid.toRows)
private def box12112_25_gram216_right : Option (Grid 12) := box12112_25_gram216_rightRows.map Grid.ofRows
private theorem box12112_25_gram216_right_eq : splitChild? row12112Orientation.signs box12112_25_gram216_run0 0 0 3 6 (13781092813378) true = box12112_25_gram216_right := by decide +kernel

private def box12112_25_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram216_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563a150a0b8b063b082b37291728062b132a05153869286a8b5a1948673b863b563b2635163b37291727632653271329286728586737563b263b37250628632763261326032))).map Grid.toRows)
private def box12112_25_gram217_run0 : Option (Grid 12) := box12112_25_gram217_run0Rows.map Grid.ofRows
private theorem box12112_25_gram217_run0_eq : (box12112_25_gram216_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563a150a0b8b063b082b37291728062b132a05153869286a8b5a1948673b863b563b2635163b37291727632653271329286728586737563b263b37250628632763261326032)) = box12112_25_gram217_run0 := by decide +kernel

private def box12112_25_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram217_run0.bind (run row12112Orientation.signs 6 0x51bab1a5a194b563a150a0b8))).map Grid.toRows)
private def box12112_25_gram217_run32 : Option (Grid 12) := box12112_25_gram217_run32Rows.map Grid.ofRows
private theorem box12112_25_gram217_run32_eq : (box12112_25_gram217_run0.bind (run row12112Orientation.signs 6 0x51bab1a5a194b563a150a0b8)) = box12112_25_gram217_run32 := by decide +kernel

private theorem box12112_25_gram217_run : box12112_25_gram216_left.bind (run row12112Orientation.signs 38 0x51bab1a5a194b563a150a0b8b063b082b37291728062b132a05153869286a8b5a1948673b863b563b2635163b37291727632653271329286728586737563b263b37250628632763261326032) = box12112_25_gram217_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x51bab1a5a194b563a150a0b8b063b082b37291728062b132a05153869286a8b5a1948673b863b563b2635163b37291727632653271329286728586737563b263b37250628632763261326032 box12112_25_gram217_run0_eq (box12112_25_gram217_run32_eq)

def box12112_25_gram217 : Tree 12 := .close 38 0x51bab1a5a194b563a150a0b8b063b082b37291728062b132a05153869286a8b5a1948673b863b563b2635163b37291727632653271329286728586737563b263b37250628632763261326032
private theorem box12112_25_gram217_checked : box12112_25_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram216_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram217_run (by decide +kernel)

private def box12112_25_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram216_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b37291726532b132a150a0b89286a8b57285b863b5637563b2635163b063b372a051a150a0b85386a8b57285a1948673b863b5637563b2635163b063b3729172806250627632713292867285768386737563b263b3727632653261326032))).map Grid.toRows)
private def box12112_25_gram218_run0 : Option (Grid 12) := box12112_25_gram218_run0Rows.map Grid.ofRows
private theorem box12112_25_gram218_run0_eq : (box12112_25_gram216_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b37291726532b132a150a0b89286a8b57285b863b5637563b2635163b063b372a051a150a0b85386a8b57285a1948673b863b5637563b2635163b063b3729172806250627632713292867285768386737563b263b3727632653261326032)) = box12112_25_gram218_run0 := by decide +kernel

private def box12112_25_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram218_run0.bind (run row12112Orientation.signs 19 0x51bab1a5a194b563b37291726532b132a150a0b89286a8b57285b863b5637563b2635163b063))).map Grid.toRows)
private def box12112_25_gram218_run32 : Option (Grid 12) := box12112_25_gram218_run32Rows.map Grid.ofRows
private theorem box12112_25_gram218_run32_eq : (box12112_25_gram218_run0.bind (run row12112Orientation.signs 19 0x51bab1a5a194b563b37291726532b132a150a0b89286a8b57285b863b5637563b2635163b063)) = box12112_25_gram218_run32 := by decide +kernel

private theorem box12112_25_gram218_run : box12112_25_gram216_right.bind (run row12112Orientation.signs 51 0x51bab1a5a194b563b37291726532b132a150a0b89286a8b57285b863b5637563b2635163b063b372a051a150a0b85386a8b57285a1948673b863b5637563b2635163b063b3729172806250627632713292867285768386737563b263b3727632653261326032) = box12112_25_gram218_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x51bab1a5a194b563b37291726532b132a150a0b89286a8b57285b863b5637563b2635163b063b372a051a150a0b85386a8b57285a1948673b863b5637563b2635163b063b3729172806250627632713292867285768386737563b263b3727632653261326032 box12112_25_gram218_run0_eq (box12112_25_gram218_run32_eq)

def box12112_25_gram218 : Tree 12 := .close 51 0x51bab1a5a194b563b37291726532b132a150a0b89286a8b57285b863b5637563b2635163b063b372a051a150a0b85386a8b57285a1948673b863b5637563b2635163b063b3729172806250627632713292867285768386737563b263b3727632653261326032
private theorem box12112_25_gram218_checked : box12112_25_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram216_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram218_run (by decide +kernel)

def box12112_25_gram216 : Tree 12 := .split 16 0xb263b372b263b3727285a0527532728572837563b26353825062863265322130 3 6 (13781092813378) box12112_25_gram217 box12112_25_gram218
private theorem box12112_25_gram216_checked : box12112_25_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram215_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram216_run box12112_25_gram216_left_eq box12112_25_gram216_right_eq box12112_25_gram217_checked box12112_25_gram218_checked

private def box12112_25_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram215_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram219_run0 : Option (Grid 12) := box12112_25_gram219_run0Rows.map Grid.ofRows
private theorem box12112_25_gram219_run0_eq : (box12112_25_gram215_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram219_run0 := by decide +kernel

private theorem box12112_25_gram219_run : box12112_25_gram215_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram219_run0 :=
  box12112_25_gram219_run0_eq

def box12112_25_gram219 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram219_checked : box12112_25_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram215_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram219_run (by decide +kernel)

def box12112_25_gram215 : Tree 12 := .split 2 0xb1735082 2 3 (37286334647358) box12112_25_gram216 box12112_25_gram219
private theorem box12112_25_gram215_checked : box12112_25_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram213_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram215_run box12112_25_gram215_left_eq box12112_25_gram215_right_eq box12112_25_gram216_checked box12112_25_gram219_checked

def box12112_25_gram213 : Tree 12 := .split 1 0x7683 2 8 (-174567631382848) box12112_25_gram214 box12112_25_gram215
private theorem box12112_25_gram213_checked : box12112_25_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram205_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram213_run box12112_25_gram213_left_eq box12112_25_gram213_right_eq box12112_25_gram214_checked box12112_25_gram215_checked

def box12112_25_gram205 : Tree 12 := .split 3 0x516265322130 3 6 (7877775931097) box12112_25_gram206 box12112_25_gram213
private theorem box12112_25_gram205_checked : box12112_25_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram204_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram205_run box12112_25_gram205_left_eq box12112_25_gram205_right_eq box12112_25_gram206_checked box12112_25_gram213_checked

private def box12112_25_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram204_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram220_run0 : Option (Grid 12) := box12112_25_gram220_run0Rows.map Grid.ofRows
private theorem box12112_25_gram220_run0_eq : (box12112_25_gram204_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram220_run0 := by decide +kernel

private theorem box12112_25_gram220_run : box12112_25_gram204_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram220_run0 :=
  box12112_25_gram220_run0_eq

def box12112_25_gram220 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram220_checked : box12112_25_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram204_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram220_run (by decide +kernel)

def box12112_25_gram204 : Tree 12 := .split 0 0x0 2 3 (47437684943638) box12112_25_gram205 box12112_25_gram220
private theorem box12112_25_gram204_checked : box12112_25_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram202_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram204_run box12112_25_gram204_left_eq box12112_25_gram204_right_eq box12112_25_gram205_checked box12112_25_gram220_checked

def box12112_25_gram202 : Tree 12 := .split 0 0x0 2 8 (-185908604231445) box12112_25_gram203 box12112_25_gram204
private theorem box12112_25_gram202_checked : box12112_25_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram180_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram202_run box12112_25_gram202_left_eq box12112_25_gram202_right_eq box12112_25_gram203_checked box12112_25_gram204_checked

def box12112_25_gram180 : Tree 12 := .split 0 0x0 3 6 (-3928857833464) box12112_25_gram181 box12112_25_gram202
theorem box12112_25_gram180_checked : box12112_25_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram179_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram180_run box12112_25_gram180_left_eq box12112_25_gram180_right_eq box12112_25_gram181_checked box12112_25_gram202_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
