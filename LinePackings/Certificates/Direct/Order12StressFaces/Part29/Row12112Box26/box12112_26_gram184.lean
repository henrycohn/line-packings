module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_26_gram184_run : box12112_26_gram183_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram183_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram183_left

private def box12112_26_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram183_left 0 0 3 6 (-3476440849032) false).map Grid.toRows)
private def box12112_26_gram184_left : Option (Grid 12) := box12112_26_gram184_leftRows.map Grid.ofRows
private theorem box12112_26_gram184_left_eq : splitChild? row12112Orientation.signs box12112_26_gram183_left 0 0 3 6 (-3476440849032) false = box12112_26_gram184_left := by decide +kernel

private def box12112_26_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram183_left 0 0 3 6 (-3476440849032) true).map Grid.toRows)
private def box12112_26_gram184_right : Option (Grid 12) := box12112_26_gram184_rightRows.map Grid.ofRows
private theorem box12112_26_gram184_right_eq : splitChild? row12112Orientation.signs box12112_26_gram183_left 0 0 3 6 (-3476440849032) true = box12112_26_gram184_right := by decide +kernel

private theorem box12112_26_gram185_run : box12112_26_gram184_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram184_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram184_left

private def box12112_26_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram184_left 0 0 2 8 (-184768103676624) false).map Grid.toRows)
private def box12112_26_gram185_left : Option (Grid 12) := box12112_26_gram185_leftRows.map Grid.ofRows
private theorem box12112_26_gram185_left_eq : splitChild? row12112Orientation.signs box12112_26_gram184_left 0 0 2 8 (-184768103676624) false = box12112_26_gram185_left := by decide +kernel

private def box12112_26_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram184_left 0 0 2 8 (-184768103676624) true).map Grid.toRows)
private def box12112_26_gram185_right : Option (Grid 12) := box12112_26_gram185_rightRows.map Grid.ofRows
private theorem box12112_26_gram185_right_eq : splitChild? row12112Orientation.signs box12112_26_gram184_left 0 0 2 8 (-184768103676624) true = box12112_26_gram185_right := by decide +kernel

private def box12112_26_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram185_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram186_run0 : Option (Grid 12) := box12112_26_gram186_run0Rows.map Grid.ofRows
private theorem box12112_26_gram186_run0_eq : (box12112_26_gram185_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram186_run0 := by decide +kernel

private theorem box12112_26_gram186_run : box12112_26_gram185_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram186_run0 :=
  box12112_26_gram186_run0_eq

def box12112_26_gram186 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram186_checked : box12112_26_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram185_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram186_run (by decide +kernel)

private theorem box12112_26_gram187_run : box12112_26_gram185_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram185_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram185_right

private def box12112_26_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram185_right 0 0 2 3 (47073558835279) false).map Grid.toRows)
private def box12112_26_gram187_left : Option (Grid 12) := box12112_26_gram187_leftRows.map Grid.ofRows
private theorem box12112_26_gram187_left_eq : splitChild? row12112Orientation.signs box12112_26_gram185_right 0 0 2 3 (47073558835279) false = box12112_26_gram187_left := by decide +kernel

private def box12112_26_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram185_right 0 0 2 3 (47073558835279) true).map Grid.toRows)
private def box12112_26_gram187_right : Option (Grid 12) := box12112_26_gram187_rightRows.map Grid.ofRows
private theorem box12112_26_gram187_right_eq : splitChild? row12112Orientation.signs box12112_26_gram185_right 0 0 2 3 (47073558835279) true = box12112_26_gram187_right := by decide +kernel

private def box12112_26_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram187_left.bind (run row12112Orientation.signs 6 0xb372b263b372728386322130))).map Grid.toRows)
private def box12112_26_gram188_run0 : Option (Grid 12) := box12112_26_gram188_run0Rows.map Grid.ofRows
private theorem box12112_26_gram188_run0_eq : (box12112_26_gram187_left.bind (run row12112Orientation.signs 6 0xb372b263b372728386322130)) = box12112_26_gram188_run0 := by decide +kernel

private theorem box12112_26_gram188_run : box12112_26_gram187_left.bind (run row12112Orientation.signs 6 0xb372b263b372728386322130) = box12112_26_gram188_run0 :=
  box12112_26_gram188_run0_eq

private def box12112_26_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram188_run0 0 0 3 6 (-15268202445207) false).map Grid.toRows)
private def box12112_26_gram188_left : Option (Grid 12) := box12112_26_gram188_leftRows.map Grid.ofRows
private theorem box12112_26_gram188_left_eq : splitChild? row12112Orientation.signs box12112_26_gram188_run0 0 0 3 6 (-15268202445207) false = box12112_26_gram188_left := by decide +kernel

private def box12112_26_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram188_run0 0 0 3 6 (-15268202445207) true).map Grid.toRows)
private def box12112_26_gram188_right : Option (Grid 12) := box12112_26_gram188_rightRows.map Grid.ofRows
private theorem box12112_26_gram188_right_eq : splitChild? row12112Orientation.signs box12112_26_gram188_run0 0 0 3 6 (-15268202445207) true = box12112_26_gram188_right := by decide +kernel

private def box12112_26_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram188_left.bind (run row12112Orientation.signs 4 0x8673863276326532))).map Grid.toRows)
private def box12112_26_gram189_run0 : Option (Grid 12) := box12112_26_gram189_run0Rows.map Grid.ofRows
private theorem box12112_26_gram189_run0_eq : (box12112_26_gram188_left.bind (run row12112Orientation.signs 4 0x8673863276326532)) = box12112_26_gram189_run0 := by decide +kernel

private theorem box12112_26_gram189_run : box12112_26_gram188_left.bind (run row12112Orientation.signs 4 0x8673863276326532) = box12112_26_gram189_run0 :=
  box12112_26_gram189_run0_eq

private def box12112_26_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram189_run0 0 0 2 8 (-174135063806893) false).map Grid.toRows)
private def box12112_26_gram189_left : Option (Grid 12) := box12112_26_gram189_leftRows.map Grid.ofRows
private theorem box12112_26_gram189_left_eq : splitChild? row12112Orientation.signs box12112_26_gram189_run0 0 0 2 8 (-174135063806893) false = box12112_26_gram189_left := by decide +kernel

private def box12112_26_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram189_run0 0 0 2 8 (-174135063806893) true).map Grid.toRows)
private def box12112_26_gram189_right : Option (Grid 12) := box12112_26_gram189_rightRows.map Grid.ofRows
private theorem box12112_26_gram189_right_eq : splitChild? row12112Orientation.signs box12112_26_gram189_run0 0 0 2 8 (-174135063806893) true = box12112_26_gram189_right := by decide +kernel

private def box12112_26_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram189_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram190_run0 : Option (Grid 12) := box12112_26_gram190_run0Rows.map Grid.ofRows
private theorem box12112_26_gram190_run0_eq : (box12112_26_gram189_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram190_run0 := by decide +kernel

private theorem box12112_26_gram190_run : box12112_26_gram189_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram190_run0 :=
  box12112_26_gram190_run0_eq

def box12112_26_gram190 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram190_checked : box12112_26_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram189_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram190_run (by decide +kernel)

private def box12112_26_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram189_right.bind (run row12112Orientation.signs 9 0xa19491727132928692857285756353825082))).map Grid.toRows)
private def box12112_26_gram191_run0 : Option (Grid 12) := box12112_26_gram191_run0Rows.map Grid.ofRows
private theorem box12112_26_gram191_run0_eq : (box12112_26_gram189_right.bind (run row12112Orientation.signs 9 0xa19491727132928692857285756353825082)) = box12112_26_gram191_run0 := by decide +kernel

private theorem box12112_26_gram191_run : box12112_26_gram189_right.bind (run row12112Orientation.signs 9 0xa19491727132928692857285756353825082) = box12112_26_gram191_run0 :=
  box12112_26_gram191_run0_eq

private def box12112_26_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram191_run0 0 0 2 3 (37377925468803) false).map Grid.toRows)
private def box12112_26_gram191_left : Option (Grid 12) := box12112_26_gram191_leftRows.map Grid.ofRows
private theorem box12112_26_gram191_left_eq : splitChild? row12112Orientation.signs box12112_26_gram191_run0 0 0 2 3 (37377925468803) false = box12112_26_gram191_left := by decide +kernel

private def box12112_26_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram191_run0 0 0 2 3 (37377925468803) true).map Grid.toRows)
private def box12112_26_gram191_right : Option (Grid 12) := box12112_26_gram191_rightRows.map Grid.ofRows
private theorem box12112_26_gram191_right_eq : splitChild? row12112Orientation.signs box12112_26_gram191_run0 0 0 2 3 (37377925468803) true = box12112_26_gram191_right := by decide +kernel

private def box12112_26_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram191_left.bind (run row12112Orientation.signs 21 0x8163b372713270326197b38791767285b87376327532713261977283b263538271326132513280322130))).map Grid.toRows)
private def box12112_26_gram192_run0 : Option (Grid 12) := box12112_26_gram192_run0Rows.map Grid.ofRows
private theorem box12112_26_gram192_run0_eq : (box12112_26_gram191_left.bind (run row12112Orientation.signs 21 0x8163b372713270326197b38791767285b87376327532713261977283b263538271326132513280322130)) = box12112_26_gram192_run0 := by decide +kernel

private theorem box12112_26_gram192_run : box12112_26_gram191_left.bind (run row12112Orientation.signs 21 0x8163b372713270326197b38791767285b87376327532713261977283b263538271326132513280322130) = box12112_26_gram192_run0 :=
  box12112_26_gram192_run0_eq

private def box12112_26_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram192_run0 0 0 3 6 (-21164083243294) false).map Grid.toRows)
private def box12112_26_gram192_left : Option (Grid 12) := box12112_26_gram192_leftRows.map Grid.ofRows
private theorem box12112_26_gram192_left_eq : splitChild? row12112Orientation.signs box12112_26_gram192_run0 0 0 3 6 (-21164083243294) false = box12112_26_gram192_left := by decide +kernel

private def box12112_26_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram192_run0 0 0 3 6 (-21164083243294) true).map Grid.toRows)
private def box12112_26_gram192_right : Option (Grid 12) := box12112_26_gram192_rightRows.map Grid.ofRows
private theorem box12112_26_gram192_right_eq : splitChild? row12112Orientation.signs box12112_26_gram192_run0 0 0 3 6 (-21164083243294) true = box12112_26_gram192_right := by decide +kernel

private def box12112_26_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram192_left.bind (run row12112Orientation.signs 32 0xa372a342a271a7214321a1644263a163a653a253a372a63264324271a721a321432174ba64984398a194a9844263a253a172b432a3414231a721432184904398a3b7b38793659065b863b2634263716321639582a172648140819271907143618490619781969176a2857285a87590659783756371632163849143914081907140516031a7214210619781969286b3769176a2859365906576838673816371635163958250628632763265326132603284919271))).map Grid.toRows)
private def box12112_26_gram193_run0 : Option (Grid 12) := box12112_26_gram193_run0Rows.map Grid.ofRows
private theorem box12112_26_gram193_run0_eq : (box12112_26_gram192_left.bind (run row12112Orientation.signs 32 0xa372a342a271a7214321a1644263a163a653a253a372a63264324271a721a321432174ba64984398a194a9844263a253a172b432a3414231a721432184904398a3b7b38793659065b863b2634263716321639582a172648140819271907143618490619781969176a2857285a87590659783756371632163849143914081907140516031a7214210619781969286b3769176a2859365906576838673816371635163958250628632763265326132603284919271)) = box12112_26_gram193_run0 := by decide +kernel

private def box12112_26_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram193_run0.bind (run row12112Orientation.signs 32 0xa372a342a271a7214321a1644263a163a653a253a372a63264324271a721a321432174ba64984398a194a9844263a253a172b432a3414231a721432184904398a3b7b38793659065b863b2634263716321639582a172648140819271907143618490619781969176a2857285a875906597837563))).map Grid.toRows)
private def box12112_26_gram193_run32 : Option (Grid 12) := box12112_26_gram193_run32Rows.map Grid.ofRows
private theorem box12112_26_gram193_run32_eq : (box12112_26_gram193_run0.bind (run row12112Orientation.signs 32 0xa372a342a271a7214321a1644263a163a653a253a372a63264324271a721a321432174ba64984398a194a9844263a253a172b432a3414231a721432184904398a3b7b38793659065b863b2634263716321639582a172648140819271907143618490619781969176a2857285a875906597837563)) = box12112_26_gram193_run32 := by decide +kernel

private def box12112_26_gram193_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram193_run32.bind (run row12112Orientation.signs 26 0xa372a342a271a7214321a1644263a163a653a253a372a63264324271a721a321432174ba64984398a194a9844263a253a172b432))).map Grid.toRows)
private def box12112_26_gram193_run64 : Option (Grid 12) := box12112_26_gram193_run64Rows.map Grid.ofRows
private theorem box12112_26_gram193_run64_eq : (box12112_26_gram193_run32.bind (run row12112Orientation.signs 26 0xa372a342a271a7214321a1644263a163a653a253a372a63264324271a721a321432174ba64984398a194a9844263a253a172b432)) = box12112_26_gram193_run64 := by decide +kernel

private theorem box12112_26_gram193_run : box12112_26_gram192_left.bind (run row12112Orientation.signs 90 0xa372a342a271a7214321a1644263a163a653a253a372a63264324271a721a321432174ba64984398a194a9844263a253a172b432a3414231a721432184904398a3b7b38793659065b863b2634263716321639582a172648140819271907143618490619781969176a2857285a87590659783756371632163849143914081907140516031a7214210619781969286b3769176a2859365906576838673816371635163958250628632763265326132603284919271) = box12112_26_gram193_run64 :=
  run_from_eq row12112Orientation.signs 32 58 0xa372a342a271a7214321a1644263a163a653a253a372a63264324271a721a321432174ba64984398a194a9844263a253a172b432a3414231a721432184904398a3b7b38793659065b863b2634263716321639582a172648140819271907143618490619781969176a2857285a87590659783756371632163849143914081907140516031a7214210619781969286b3769176a2859365906576838673816371635163958250628632763265326132603284919271 box12112_26_gram193_run0_eq (run_from_eq row12112Orientation.signs 32 26 0xa372a342a271a7214321a1644263a163a653a253a372a63264324271a721a321432174ba64984398a194a9844263a253a172b432a3414231a721432184904398a3b7b38793659065b863b2634263716321639582a172648140819271907143618490619781969176a2857285a875906597837563 box12112_26_gram193_run32_eq (box12112_26_gram193_run64_eq))

def box12112_26_gram193 : Tree 12 := .close 90 0xa372a342a271a7214321a1644263a163a653a253a372a63264324271a721a321432174ba64984398a194a9844263a253a172b432a3414231a721432184904398a3b7b38793659065b863b2634263716321639582a172648140819271907143618490619781969176a2857285a87590659783756371632163849143914081907140516031a7214210619781969286b3769176a2859365906576838673816371635163958250628632763265326132603284919271
private theorem box12112_26_gram193_checked : box12112_26_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram192_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram193_run (by decide +kernel)

private def box12112_26_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram192_right.bind (run row12112Orientation.signs 32 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341a721432184907480648042804398a3b76197b387429691769365906597837483b863b263716321639582a172648143814081927190716031a72184906197b3878196928691769365906597838673b863716321639582a1727632703240819271907140516031a7216197b387819692869176a2857285a8759365906597838673b86375637163516321639582a1727632703284919271a7216197b387819692869176a2857285936576838673b863756381639582506276326532613260329271))).map Grid.toRows)
private def box12112_26_gram194_run0 : Option (Grid 12) := box12112_26_gram194_run0Rows.map Grid.ofRows
private theorem box12112_26_gram194_run0_eq : (box12112_26_gram192_right.bind (run row12112Orientation.signs 32 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341a721432184907480648042804398a3b76197b387429691769365906597837483b863b263716321639582a172648143814081927190716031a72184906197b3878196928691769365906597838673b863716321639582a1727632703240819271907140516031a7216197b387819692869176a2857285a8759365906597838673b86375637163516321639582a1727632703284919271a7216197b387819692869176a2857285936576838673b863756381639582506276326532613260329271)) = box12112_26_gram194_run0 := by decide +kernel

private def box12112_26_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram194_run0.bind (run row12112Orientation.signs 32 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341a721432184907480648042804398a3b76197b387429691769365906597837483b863b263716321639582a172648143814081927190716031a72184906197b3878196928691769365906597838673b863716321639582a1727632703240819271907140516031a7216197b387819692869176a2857285a8759365906597838673))).map Grid.toRows)
private def box12112_26_gram194_run32 : Option (Grid 12) := box12112_26_gram194_run32Rows.map Grid.ofRows
private theorem box12112_26_gram194_run32_eq : (box12112_26_gram194_run0.bind (run row12112Orientation.signs 32 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341a721432184907480648042804398a3b76197b387429691769365906597837483b863b263716321639582a172648143814081927190716031a72184906197b3878196928691769365906597838673b863716321639582a1727632703240819271907140516031a7216197b387819692869176a2857285a8759365906597838673)) = box12112_26_gram194_run32 := by decide +kernel

private def box12112_26_gram194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram194_run32.bind (run row12112Orientation.signs 32 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341a721432184907480648042804398a3b76197b387429691769365906597837483b863b263716321639582a172648143814081927190716031a72184906197b387))).map Grid.toRows)
private def box12112_26_gram194_run64 : Option (Grid 12) := box12112_26_gram194_run64Rows.map Grid.ofRows
private theorem box12112_26_gram194_run64_eq : (box12112_26_gram194_run32.bind (run row12112Orientation.signs 32 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341a721432184907480648042804398a3b76197b387429691769365906597837483b863b263716321639582a172648143814081927190716031a72184906197b387)) = box12112_26_gram194_run64 := by decide +kernel

private def box12112_26_gram194_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram194_run64.bind (run row12112Orientation.signs 32 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341))).map Grid.toRows)
private def box12112_26_gram194_run96 : Option (Grid 12) := box12112_26_gram194_run96Rows.map Grid.ofRows
private theorem box12112_26_gram194_run96_eq : (box12112_26_gram194_run64.bind (run row12112Orientation.signs 32 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341)) = box12112_26_gram194_run96 := by decide +kernel

private def box12112_26_gram194_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram194_run96.bind (run row12112Orientation.signs 8 0x819691a461a4a6b3a163a653a972a372))).map Grid.toRows)
private def box12112_26_gram194_run128 : Option (Grid 12) := box12112_26_gram194_run128Rows.map Grid.ofRows
private theorem box12112_26_gram194_run128_eq : (box12112_26_gram194_run96.bind (run row12112Orientation.signs 8 0x819691a461a4a6b3a163a653a972a372)) = box12112_26_gram194_run128 := by decide +kernel

private theorem box12112_26_gram194_run : box12112_26_gram192_right.bind (run row12112Orientation.signs 136 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341a721432184907480648042804398a3b76197b387429691769365906597837483b863b263716321639582a172648143814081927190716031a72184906197b3878196928691769365906597838673b863716321639582a1727632703240819271907140516031a7216197b387819692869176a2857285a8759365906597838673b86375637163516321639582a1727632703284919271a7216197b387819692869176a2857285936576838673b863756381639582506276326532613260329271) = box12112_26_gram194_run128 :=
  run_from_eq row12112Orientation.signs 32 104 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341a721432184907480648042804398a3b76197b387429691769365906597837483b863b263716321639582a172648143814081927190716031a72184906197b3878196928691769365906597838673b863716321639582a1727632703240819271907140516031a7216197b387819692869176a2857285a8759365906597838673b86375637163516321639582a1727632703284919271a7216197b387819692869176a2857285936576838673b863756381639582506276326532613260329271 box12112_26_gram194_run0_eq (run_from_eq row12112Orientation.signs 32 72 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341a721432184907480648042804398a3b76197b387429691769365906597837483b863b263716321639582a172648143814081927190716031a72184906197b3878196928691769365906597838673b863716321639582a1727632703240819271907140516031a7216197b387819692869176a2857285a8759365906597838673 box12112_26_gram194_run32_eq (run_from_eq row12112Orientation.signs 32 40 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341a721432184907480648042804398a3b76197b387429691769365906597837483b863b263716321639582a172648143814081927190716031a72184906197b387 box12112_26_gram194_run64_eq (run_from_eq row12112Orientation.signs 32 8 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341 box12112_26_gram194_run96_eq (box12112_26_gram194_run128_eq))))

def box12112_26_gram194 : Tree 12 := .close 136 0x819691a461a4a6b3a163a653a972a372a742a3427432643292714271432174ba619797834263a253b43264324271a721a321432174ba43989365a194a984426371632163a2539582a172b4329271a341a721432184907480648042804398a3b76197b387429691769365906597837483b863b263716321639582a172648143814081927190716031a72184906197b3878196928691769365906597838673b863716321639582a1727632703240819271907140516031a7216197b387819692869176a2857285a8759365906597838673b86375637163516321639582a1727632703284919271a7216197b387819692869176a2857285936576838673b863756381639582506276326532613260329271
private theorem box12112_26_gram194_checked : box12112_26_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram192_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram194_run (by decide +kernel)

def box12112_26_gram192 : Tree 12 := .split 21 0x8163b372713270326197b38791767285b87376327532713261977283b263538271326132513280322130 3 6 (-21164083243294) box12112_26_gram193 box12112_26_gram194
private theorem box12112_26_gram192_checked : box12112_26_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram191_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram192_run box12112_26_gram192_left_eq box12112_26_gram192_right_eq box12112_26_gram193_checked box12112_26_gram194_checked

private def box12112_26_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram191_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram195_run0 : Option (Grid 12) := box12112_26_gram195_run0Rows.map Grid.ofRows
private theorem box12112_26_gram195_run0_eq : (box12112_26_gram191_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram195_run0 := by decide +kernel

private theorem box12112_26_gram195_run : box12112_26_gram191_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram195_run0 :=
  box12112_26_gram195_run0_eq

def box12112_26_gram195 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram195_checked : box12112_26_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram191_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram195_run (by decide +kernel)

def box12112_26_gram191 : Tree 12 := .split 9 0xa19491727132928692857285756353825082 2 3 (37377925468803) box12112_26_gram192 box12112_26_gram195
private theorem box12112_26_gram191_checked : box12112_26_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram189_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram191_run box12112_26_gram191_left_eq box12112_26_gram191_right_eq box12112_26_gram192_checked box12112_26_gram195_checked

def box12112_26_gram189 : Tree 12 := .split 4 0x8673863276326532 2 8 (-174135063806893) box12112_26_gram190 box12112_26_gram191
private theorem box12112_26_gram189_checked : box12112_26_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram188_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram189_run box12112_26_gram189_left_eq box12112_26_gram189_right_eq box12112_26_gram190_checked box12112_26_gram191_checked

private def box12112_26_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram188_right.bind (run row12112Orientation.signs 17 0xb387b863b387b863b387b863b387b863b387b863b387b863b387b863b387b8637683))).map Grid.toRows)
private def box12112_26_gram196_run0 : Option (Grid 12) := box12112_26_gram196_run0Rows.map Grid.ofRows
private theorem box12112_26_gram196_run0_eq : (box12112_26_gram188_right.bind (run row12112Orientation.signs 17 0xb387b863b387b863b387b863b387b863b387b863b387b863b387b863b387b8637683)) = box12112_26_gram196_run0 := by decide +kernel

private theorem box12112_26_gram196_run : box12112_26_gram188_right.bind (run row12112Orientation.signs 17 0xb387b863b387b863b387b863b387b863b387b863b387b863b387b863b387b8637683) = box12112_26_gram196_run0 :=
  box12112_26_gram196_run0_eq

private def box12112_26_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram196_run0 0 0 2 8 (-174135063806893) false).map Grid.toRows)
private def box12112_26_gram196_left : Option (Grid 12) := box12112_26_gram196_leftRows.map Grid.ofRows
private theorem box12112_26_gram196_left_eq : splitChild? row12112Orientation.signs box12112_26_gram196_run0 0 0 2 8 (-174135063806893) false = box12112_26_gram196_left := by decide +kernel

private def box12112_26_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram196_run0 0 0 2 8 (-174135063806893) true).map Grid.toRows)
private def box12112_26_gram196_right : Option (Grid 12) := box12112_26_gram196_rightRows.map Grid.ofRows
private theorem box12112_26_gram196_right_eq : splitChild? row12112Orientation.signs box12112_26_gram196_run0 0 0 2 8 (-174135063806893) true = box12112_26_gram196_right := by decide +kernel

private def box12112_26_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram196_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram197_run0 : Option (Grid 12) := box12112_26_gram197_run0Rows.map Grid.ofRows
private theorem box12112_26_gram197_run0_eq : (box12112_26_gram196_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram197_run0 := by decide +kernel

private theorem box12112_26_gram197_run : box12112_26_gram196_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram197_run0 :=
  box12112_26_gram197_run0_eq

def box12112_26_gram197 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram197_checked : box12112_26_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram196_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram197_run (by decide +kernel)

private def box12112_26_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram196_right.bind (run row12112Orientation.signs 4 0xb387b173b8635082))).map Grid.toRows)
private def box12112_26_gram198_run0 : Option (Grid 12) := box12112_26_gram198_run0Rows.map Grid.ofRows
private theorem box12112_26_gram198_run0_eq : (box12112_26_gram196_right.bind (run row12112Orientation.signs 4 0xb387b173b8635082)) = box12112_26_gram198_run0 := by decide +kernel

private theorem box12112_26_gram198_run : box12112_26_gram196_right.bind (run row12112Orientation.signs 4 0xb387b173b8635082) = box12112_26_gram198_run0 :=
  box12112_26_gram198_run0_eq

private def box12112_26_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram198_run0 0 0 2 3 (37377925468803) false).map Grid.toRows)
private def box12112_26_gram198_left : Option (Grid 12) := box12112_26_gram198_leftRows.map Grid.ofRows
private theorem box12112_26_gram198_left_eq : splitChild? row12112Orientation.signs box12112_26_gram198_run0 0 0 2 3 (37377925468803) false = box12112_26_gram198_left := by decide +kernel

private def box12112_26_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram198_run0 0 0 2 3 (37377925468803) true).map Grid.toRows)
private def box12112_26_gram198_right : Option (Grid 12) := box12112_26_gram198_rightRows.map Grid.ofRows
private theorem box12112_26_gram198_right_eq : splitChild? row12112Orientation.signs box12112_26_gram198_run0 0 0 2 3 (37377925468803) true = box12112_26_gram198_right := by decide +kernel

private def box12112_26_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram198_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372a0b7b263b372b263b372b263b063b082b372b2635163b37291729271a721619792868673b2637082b37291729286a2857285b263b3727632753271327032927172858673b263b372763275327285a194b263b3729172753271329271928672858673b263b3729172763275329286728572837563b26353828632653261325132803260322130))).map Grid.toRows)
private def box12112_26_gram199_run0 : Option (Grid 12) := box12112_26_gram199_run0Rows.map Grid.ofRows
private theorem box12112_26_gram199_run0_eq : (box12112_26_gram198_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372a0b7b263b372b263b372b263b063b082b372b2635163b37291729271a721619792868673b2637082b37291729286a2857285b263b3727632753271327032927172858673b263b372763275327285a194b263b3729172753271329271928672858673b263b3729172763275329286728572837563b26353828632653261325132803260322130)) = box12112_26_gram199_run0 := by decide +kernel

private def box12112_26_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram199_run0.bind (run row12112Orientation.signs 32 0xb263b372b263b372a0b7b263b372b263b372b263b063b082b372b2635163b37291729271a721619792868673b2637082b37291729286a2857285b263b3727632753271327032927172858673b263))).map Grid.toRows)
private def box12112_26_gram199_run32 : Option (Grid 12) := box12112_26_gram199_run32Rows.map Grid.ofRows
private theorem box12112_26_gram199_run32_eq : (box12112_26_gram199_run0.bind (run row12112Orientation.signs 32 0xb263b372b263b372a0b7b263b372b263b372b263b063b082b372b2635163b37291729271a721619792868673b2637082b37291729286a2857285b263b3727632753271327032927172858673b263)) = box12112_26_gram199_run32 := by decide +kernel

private def box12112_26_gram199_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram199_run32.bind (run row12112Orientation.signs 7 0xb263b372b263b372a0b7b263b372))).map Grid.toRows)
private def box12112_26_gram199_run64 : Option (Grid 12) := box12112_26_gram199_run64Rows.map Grid.ofRows
private theorem box12112_26_gram199_run64_eq : (box12112_26_gram199_run32.bind (run row12112Orientation.signs 7 0xb263b372b263b372a0b7b263b372)) = box12112_26_gram199_run64 := by decide +kernel

private theorem box12112_26_gram199_run : box12112_26_gram198_left.bind (run row12112Orientation.signs 71 0xb263b372b263b372a0b7b263b372b263b372b263b063b082b372b2635163b37291729271a721619792868673b2637082b37291729286a2857285b263b3727632753271327032927172858673b263b372763275327285a194b263b3729172753271329271928672858673b263b3729172763275329286728572837563b26353828632653261325132803260322130) = box12112_26_gram199_run64 :=
  run_from_eq row12112Orientation.signs 32 39 0xb263b372b263b372a0b7b263b372b263b372b263b063b082b372b2635163b37291729271a721619792868673b2637082b37291729286a2857285b263b3727632753271327032927172858673b263b372763275327285a194b263b3729172753271329271928672858673b263b3729172763275329286728572837563b26353828632653261325132803260322130 box12112_26_gram199_run0_eq (run_from_eq row12112Orientation.signs 32 7 0xb263b372b263b372a0b7b263b372b263b372b263b063b082b372b2635163b37291729271a721619792868673b2637082b37291729286a2857285b263b3727632753271327032927172858673b263 box12112_26_gram199_run32_eq (box12112_26_gram199_run64_eq))

private def box12112_26_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram199_run64 0 0 3 6 (-9372321647120) false).map Grid.toRows)
private def box12112_26_gram199_left : Option (Grid 12) := box12112_26_gram199_leftRows.map Grid.ofRows
private theorem box12112_26_gram199_left_eq : splitChild? row12112Orientation.signs box12112_26_gram199_run64 0 0 3 6 (-9372321647120) false = box12112_26_gram199_left := by decide +kernel

private def box12112_26_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram199_run64 0 0 3 6 (-9372321647120) true).map Grid.toRows)
private def box12112_26_gram199_right : Option (Grid 12) := box12112_26_gram199_rightRows.map Grid.ofRows
private theorem box12112_26_gram199_right_eq : splitChild? row12112Orientation.signs box12112_26_gram199_run64 0 0 3 6 (-9372321647120) true = box12112_26_gram199_right := by decide +kernel

private def box12112_26_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram199_left.bind (run row12112Orientation.signs 32 0xa16561a4a6b3a163a653a3b2b372a372a732a251a321a1502150a31051bab1a5a285a194a051a941a150a0b8a3b7b863b563b2635163b063b082b3729172a850a0b8619792869176a8b5728576838673b863b5637563b263b063b3725062863276326532b13261326032a051))).map Grid.toRows)
private def box12112_26_gram200_run0 : Option (Grid 12) := box12112_26_gram200_run0Rows.map Grid.ofRows
private theorem box12112_26_gram200_run0_eq : (box12112_26_gram199_left.bind (run row12112Orientation.signs 32 0xa16561a4a6b3a163a653a3b2b372a372a732a251a321a1502150a31051bab1a5a285a194a051a941a150a0b8a3b7b863b563b2635163b063b082b3729172a850a0b8619792869176a8b5728576838673b863b5637563b263b063b3725062863276326532b13261326032a051)) = box12112_26_gram200_run0 := by decide +kernel

private def box12112_26_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram200_run0.bind (run row12112Orientation.signs 22 0xa16561a4a6b3a163a653a3b2b372a372a732a251a321a1502150a31051bab1a5a285a194a051a941a150a0b8))).map Grid.toRows)
private def box12112_26_gram200_run32 : Option (Grid 12) := box12112_26_gram200_run32Rows.map Grid.ofRows
private theorem box12112_26_gram200_run32_eq : (box12112_26_gram200_run0.bind (run row12112Orientation.signs 22 0xa16561a4a6b3a163a653a3b2b372a372a732a251a321a1502150a31051bab1a5a285a194a051a941a150a0b8)) = box12112_26_gram200_run32 := by decide +kernel

private theorem box12112_26_gram200_run : box12112_26_gram199_left.bind (run row12112Orientation.signs 54 0xa16561a4a6b3a163a653a3b2b372a372a732a251a321a1502150a31051bab1a5a285a194a051a941a150a0b8a3b7b863b563b2635163b063b082b3729172a850a0b8619792869176a8b5728576838673b863b5637563b263b063b3725062863276326532b13261326032a051) = box12112_26_gram200_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xa16561a4a6b3a163a653a3b2b372a372a732a251a321a1502150a31051bab1a5a285a194a051a941a150a0b8a3b7b863b563b2635163b063b082b3729172a850a0b8619792869176a8b5728576838673b863b5637563b263b063b3725062863276326532b13261326032a051 box12112_26_gram200_run0_eq (box12112_26_gram200_run32_eq)

def box12112_26_gram200 : Tree 12 := .close 54 0xa16561a4a6b3a163a653a3b2b372a372a732a251a321a1502150a31051bab1a5a285a194a051a941a150a0b8a3b7b863b563b2635163b063b082b3729172a850a0b8619792869176a8b5728576838673b863b5637563b263b063b3725062863276326532b13261326032a051
private theorem box12112_26_gram200_checked : box12112_26_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram199_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram200_run (by decide +kernel)

private def box12112_26_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram199_right.bind (run row12112Orientation.signs 32 0xa065a6b365b3b5a3b563a3b2b372a372a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863b5637563b2635163b063b3729172a051a941a850a150a0b861979286a8b5728576838673b863b5637563b2635163b063b372506276326532b13261326032a051))).map Grid.toRows)
private def box12112_26_gram201_run0 : Option (Grid 12) := box12112_26_gram201_run0Rows.map Grid.ofRows
private theorem box12112_26_gram201_run0_eq : (box12112_26_gram199_right.bind (run row12112Orientation.signs 32 0xa065a6b365b3b5a3b563a3b2b372a372a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863b5637563b2635163b063b3729172a051a941a850a150a0b861979286a8b5728576838673b863b5637563b2635163b063b372506276326532b13261326032a051)) = box12112_26_gram201_run0 := by decide +kernel

private def box12112_26_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram201_run0.bind (run row12112Orientation.signs 23 0xa065a6b365b3b5a3b563a3b2b372a372a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863))).map Grid.toRows)
private def box12112_26_gram201_run32 : Option (Grid 12) := box12112_26_gram201_run32Rows.map Grid.ofRows
private theorem box12112_26_gram201_run32_eq : (box12112_26_gram201_run0.bind (run row12112Orientation.signs 23 0xa065a6b365b3b5a3b563a3b2b372a372a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863)) = box12112_26_gram201_run32 := by decide +kernel

private theorem box12112_26_gram201_run : box12112_26_gram199_right.bind (run row12112Orientation.signs 55 0xa065a6b365b3b5a3b563a3b2b372a372a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863b5637563b2635163b063b3729172a051a941a850a150a0b861979286a8b5728576838673b863b5637563b2635163b063b372506276326532b13261326032a051) = box12112_26_gram201_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xa065a6b365b3b5a3b563a3b2b372a372a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863b5637563b2635163b063b3729172a051a941a850a150a0b861979286a8b5728576838673b863b5637563b2635163b063b372506276326532b13261326032a051 box12112_26_gram201_run0_eq (box12112_26_gram201_run32_eq)

def box12112_26_gram201 : Tree 12 := .close 55 0xa065a6b365b3b5a3b563a3b2b372a372a251a051a321a1502150a31051baa0b8a3b7a8b5b1a5a2857285a194b863b5637563b2635163b063b3729172a051a941a850a150a0b861979286a8b5728576838673b863b5637563b2635163b063b372506276326532b13261326032a051
private theorem box12112_26_gram201_checked : box12112_26_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram199_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram201_run (by decide +kernel)

def box12112_26_gram199 : Tree 12 := .split 71 0xb263b372b263b372a0b7b263b372b263b372b263b063b082b372b2635163b37291729271a721619792868673b2637082b37291729286a2857285b263b3727632753271327032927172858673b263b372763275327285a194b263b3729172753271329271928672858673b263b3729172763275329286728572837563b26353828632653261325132803260322130 3 6 (-9372321647120) box12112_26_gram200 box12112_26_gram201
private theorem box12112_26_gram199_checked : box12112_26_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram198_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram199_run box12112_26_gram199_left_eq box12112_26_gram199_right_eq box12112_26_gram200_checked box12112_26_gram201_checked

private def box12112_26_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram198_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram202_run0 : Option (Grid 12) := box12112_26_gram202_run0Rows.map Grid.ofRows
private theorem box12112_26_gram202_run0_eq : (box12112_26_gram198_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram202_run0 := by decide +kernel

private theorem box12112_26_gram202_run : box12112_26_gram198_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram202_run0 :=
  box12112_26_gram202_run0_eq

def box12112_26_gram202 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram202_checked : box12112_26_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram198_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram202_run (by decide +kernel)

def box12112_26_gram198 : Tree 12 := .split 4 0xb387b173b8635082 2 3 (37377925468803) box12112_26_gram199 box12112_26_gram202
private theorem box12112_26_gram198_checked : box12112_26_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram196_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram198_run box12112_26_gram198_left_eq box12112_26_gram198_right_eq box12112_26_gram199_checked box12112_26_gram202_checked

def box12112_26_gram196 : Tree 12 := .split 17 0xb387b863b387b863b387b863b387b863b387b863b387b863b387b863b387b8637683 2 8 (-174135063806893) box12112_26_gram197 box12112_26_gram198
private theorem box12112_26_gram196_checked : box12112_26_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram188_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram196_run box12112_26_gram196_left_eq box12112_26_gram196_right_eq box12112_26_gram197_checked box12112_26_gram198_checked

def box12112_26_gram188 : Tree 12 := .split 6 0xb372b263b372728386322130 3 6 (-15268202445207) box12112_26_gram189 box12112_26_gram196
private theorem box12112_26_gram188_checked : box12112_26_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram187_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram188_run box12112_26_gram188_left_eq box12112_26_gram188_right_eq box12112_26_gram189_checked box12112_26_gram196_checked

private def box12112_26_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram187_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram203_run0 : Option (Grid 12) := box12112_26_gram203_run0Rows.map Grid.ofRows
private theorem box12112_26_gram203_run0_eq : (box12112_26_gram187_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram203_run0 := by decide +kernel

private theorem box12112_26_gram203_run : box12112_26_gram187_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram203_run0 :=
  box12112_26_gram203_run0_eq

def box12112_26_gram203 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram203_checked : box12112_26_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram187_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram203_run (by decide +kernel)

def box12112_26_gram187 : Tree 12 := .split 0 0x0 2 3 (47073558835279) box12112_26_gram188 box12112_26_gram203
private theorem box12112_26_gram187_checked : box12112_26_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram187_run box12112_26_gram187_left_eq box12112_26_gram187_right_eq box12112_26_gram188_checked box12112_26_gram203_checked

def box12112_26_gram185 : Tree 12 := .split 0 0x0 2 8 (-184768103676624) box12112_26_gram186 box12112_26_gram187
private theorem box12112_26_gram185_checked : box12112_26_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram184_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram185_run box12112_26_gram185_left_eq box12112_26_gram185_right_eq box12112_26_gram186_checked box12112_26_gram187_checked

private theorem box12112_26_gram204_run : box12112_26_gram184_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram184_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram184_right

private def box12112_26_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram184_right 0 0 2 8 (-186138645909634) false).map Grid.toRows)
private def box12112_26_gram204_left : Option (Grid 12) := box12112_26_gram204_leftRows.map Grid.ofRows
private theorem box12112_26_gram204_left_eq : splitChild? row12112Orientation.signs box12112_26_gram184_right 0 0 2 8 (-186138645909634) false = box12112_26_gram204_left := by decide +kernel

private def box12112_26_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram184_right 0 0 2 8 (-186138645909634) true).map Grid.toRows)
private def box12112_26_gram204_right : Option (Grid 12) := box12112_26_gram204_rightRows.map Grid.ofRows
private theorem box12112_26_gram204_right_eq : splitChild? row12112Orientation.signs box12112_26_gram184_right 0 0 2 8 (-186138645909634) true = box12112_26_gram204_right := by decide +kernel

private def box12112_26_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram204_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram205_run0 : Option (Grid 12) := box12112_26_gram205_run0Rows.map Grid.ofRows
private theorem box12112_26_gram205_run0_eq : (box12112_26_gram204_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram205_run0 := by decide +kernel

private theorem box12112_26_gram205_run : box12112_26_gram204_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram205_run0 :=
  box12112_26_gram205_run0_eq

def box12112_26_gram205 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram205_checked : box12112_26_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram204_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram205_run (by decide +kernel)

private theorem box12112_26_gram206_run : box12112_26_gram204_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram204_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram204_right

private def box12112_26_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram204_right 0 0 2 3 (45957634511656) false).map Grid.toRows)
private def box12112_26_gram206_left : Option (Grid 12) := box12112_26_gram206_leftRows.map Grid.ofRows
private theorem box12112_26_gram206_left_eq : splitChild? row12112Orientation.signs box12112_26_gram204_right 0 0 2 3 (45957634511656) false = box12112_26_gram206_left := by decide +kernel

private def box12112_26_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram204_right 0 0 2 3 (45957634511656) true).map Grid.toRows)
private def box12112_26_gram206_right : Option (Grid 12) := box12112_26_gram206_rightRows.map Grid.ofRows
private theorem box12112_26_gram206_right_eq : splitChild? row12112Orientation.signs box12112_26_gram204_right 0 0 2 3 (45957634511656) true = box12112_26_gram206_right := by decide +kernel

private def box12112_26_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram206_left.bind (run row12112Orientation.signs 4 0x5162863265322130))).map Grid.toRows)
private def box12112_26_gram207_run0 : Option (Grid 12) := box12112_26_gram207_run0Rows.map Grid.ofRows
private theorem box12112_26_gram207_run0_eq : (box12112_26_gram206_left.bind (run row12112Orientation.signs 4 0x5162863265322130)) = box12112_26_gram207_run0 := by decide +kernel

private theorem box12112_26_gram207_run : box12112_26_gram206_left.bind (run row12112Orientation.signs 4 0x5162863265322130) = box12112_26_gram207_run0 :=
  box12112_26_gram207_run0_eq

private def box12112_26_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram207_run0 0 0 3 6 (8315320747142) false).map Grid.toRows)
private def box12112_26_gram207_left : Option (Grid 12) := box12112_26_gram207_leftRows.map Grid.ofRows
private theorem box12112_26_gram207_left_eq : splitChild? row12112Orientation.signs box12112_26_gram207_run0 0 0 3 6 (8315320747142) false = box12112_26_gram207_left := by decide +kernel

private def box12112_26_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram207_run0 0 0 3 6 (8315320747142) true).map Grid.toRows)
private def box12112_26_gram207_right : Option (Grid 12) := box12112_26_gram207_rightRows.map Grid.ofRows
private theorem box12112_26_gram207_right_eq : splitChild? row12112Orientation.signs box12112_26_gram207_run0 0 0 3 6 (8315320747142) true = box12112_26_gram207_right := by decide +kernel

private def box12112_26_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram207_left.bind (run row12112Orientation.signs 5 0xb1657683516386326132))).map Grid.toRows)
private def box12112_26_gram208_run0 : Option (Grid 12) := box12112_26_gram208_run0Rows.map Grid.ofRows
private theorem box12112_26_gram208_run0_eq : (box12112_26_gram207_left.bind (run row12112Orientation.signs 5 0xb1657683516386326132)) = box12112_26_gram208_run0 := by decide +kernel

private theorem box12112_26_gram208_run : box12112_26_gram207_left.bind (run row12112Orientation.signs 5 0xb1657683516386326132) = box12112_26_gram208_run0 :=
  box12112_26_gram208_run0_eq

private def box12112_26_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram208_run0 0 0 2 8 (-174820334923398) false).map Grid.toRows)
private def box12112_26_gram208_left : Option (Grid 12) := box12112_26_gram208_leftRows.map Grid.ofRows
private theorem box12112_26_gram208_left_eq : splitChild? row12112Orientation.signs box12112_26_gram208_run0 0 0 2 8 (-174820334923398) false = box12112_26_gram208_left := by decide +kernel

private def box12112_26_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram208_run0 0 0 2 8 (-174820334923398) true).map Grid.toRows)
private def box12112_26_gram208_right : Option (Grid 12) := box12112_26_gram208_rightRows.map Grid.ofRows
private theorem box12112_26_gram208_right_eq : splitChild? row12112Orientation.signs box12112_26_gram208_run0 0 0 2 8 (-174820334923398) true = box12112_26_gram208_right := by decide +kernel

private def box12112_26_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram208_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram209_run0 : Option (Grid 12) := box12112_26_gram209_run0Rows.map Grid.ofRows
private theorem box12112_26_gram209_run0_eq : (box12112_26_gram208_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram209_run0 := by decide +kernel

private theorem box12112_26_gram209_run : box12112_26_gram208_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram209_run0 :=
  box12112_26_gram209_run0_eq

def box12112_26_gram209 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram209_checked : box12112_26_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram208_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram209_run (by decide +kernel)

private def box12112_26_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram208_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863756353825082))).map Grid.toRows)
private def box12112_26_gram210_run0 : Option (Grid 12) := box12112_26_gram210_run0Rows.map Grid.ofRows
private theorem box12112_26_gram210_run0_eq : (box12112_26_gram208_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863756353825082)) = box12112_26_gram210_run0 := by decide +kernel

private theorem box12112_26_gram210_run : box12112_26_gram208_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863756353825082) = box12112_26_gram210_run0 :=
  box12112_26_gram210_run0_eq

private def box12112_26_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram210_run0 0 0 2 3 (36819963306992) false).map Grid.toRows)
private def box12112_26_gram210_left : Option (Grid 12) := box12112_26_gram210_leftRows.map Grid.ofRows
private theorem box12112_26_gram210_left_eq : splitChild? row12112Orientation.signs box12112_26_gram210_run0 0 0 2 3 (36819963306992) false = box12112_26_gram210_left := by decide +kernel

private def box12112_26_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram210_run0 0 0 2 3 (36819963306992) true).map Grid.toRows)
private def box12112_26_gram210_right : Option (Grid 12) := box12112_26_gram210_rightRows.map Grid.ofRows
private theorem box12112_26_gram210_right_eq : splitChild? row12112Orientation.signs box12112_26_gram210_run0 0 0 2 3 (36819963306992) true = box12112_26_gram210_right := by decide +kernel

private def box12112_26_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram210_left.bind (run row12112Orientation.signs 32 0xa16561a4a6b3a163a653a3b2a372a251a321a150215051bab1a5a285a194b563b3729172b13271329271a150a310a0b8a3b79286a8b58673b563b263b063b082b372b8327632a051a721a150a0b8a8b5a285a194b563b263b063b872b3729172b832a05192867285a1948673b2635163b3729172a0527632753265327132928672859265728386737563b26395825382b082b3725062863276326532613251328032603292712130))).map Grid.toRows)
private def box12112_26_gram211_run0 : Option (Grid 12) := box12112_26_gram211_run0Rows.map Grid.ofRows
private theorem box12112_26_gram211_run0_eq : (box12112_26_gram210_left.bind (run row12112Orientation.signs 32 0xa16561a4a6b3a163a653a3b2a372a251a321a150215051bab1a5a285a194b563b3729172b13271329271a150a310a0b8a3b79286a8b58673b563b263b063b082b372b8327632a051a721a150a0b8a8b5a285a194b563b263b063b872b3729172b832a05192867285a1948673b2635163b3729172a0527632753265327132928672859265728386737563b26395825382b082b3725062863276326532613251328032603292712130)) = box12112_26_gram211_run0 := by decide +kernel

private def box12112_26_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram211_run0.bind (run row12112Orientation.signs 32 0xa16561a4a6b3a163a653a3b2a372a251a321a150215051bab1a5a285a194b563b3729172b13271329271a150a310a0b8a3b79286a8b58673b563b263b063b082b372b8327632a051a721a150a0b8a8b5a285a194b563b263b063b872b3729172b832a05192867285))).map Grid.toRows)
private def box12112_26_gram211_run32 : Option (Grid 12) := box12112_26_gram211_run32Rows.map Grid.ofRows
private theorem box12112_26_gram211_run32_eq : (box12112_26_gram211_run0.bind (run row12112Orientation.signs 32 0xa16561a4a6b3a163a653a3b2a372a251a321a150215051bab1a5a285a194b563b3729172b13271329271a150a310a0b8a3b79286a8b58673b563b263b063b082b372b8327632a051a721a150a0b8a8b5a285a194b563b263b063b872b3729172b832a05192867285)) = box12112_26_gram211_run32 := by decide +kernel

private def box12112_26_gram211_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram211_run32.bind (run row12112Orientation.signs 20 0xa16561a4a6b3a163a653a3b2a372a251a321a150215051bab1a5a285a194b563b3729172b1327132))).map Grid.toRows)
private def box12112_26_gram211_run64 : Option (Grid 12) := box12112_26_gram211_run64Rows.map Grid.ofRows
private theorem box12112_26_gram211_run64_eq : (box12112_26_gram211_run32.bind (run row12112Orientation.signs 20 0xa16561a4a6b3a163a653a3b2a372a251a321a150215051bab1a5a285a194b563b3729172b1327132)) = box12112_26_gram211_run64 := by decide +kernel

private theorem box12112_26_gram211_run : box12112_26_gram210_left.bind (run row12112Orientation.signs 84 0xa16561a4a6b3a163a653a3b2a372a251a321a150215051bab1a5a285a194b563b3729172b13271329271a150a310a0b8a3b79286a8b58673b563b263b063b082b372b8327632a051a721a150a0b8a8b5a285a194b563b263b063b872b3729172b832a05192867285a1948673b2635163b3729172a0527632753265327132928672859265728386737563b26395825382b082b3725062863276326532613251328032603292712130) = box12112_26_gram211_run64 :=
  run_from_eq row12112Orientation.signs 32 52 0xa16561a4a6b3a163a653a3b2a372a251a321a150215051bab1a5a285a194b563b3729172b13271329271a150a310a0b8a3b79286a8b58673b563b263b063b082b372b8327632a051a721a150a0b8a8b5a285a194b563b263b063b872b3729172b832a05192867285a1948673b2635163b3729172a0527632753265327132928672859265728386737563b26395825382b082b3725062863276326532613251328032603292712130 box12112_26_gram211_run0_eq (run_from_eq row12112Orientation.signs 32 20 0xa16561a4a6b3a163a653a3b2a372a251a321a150215051bab1a5a285a194b563b3729172b13271329271a150a310a0b8a3b79286a8b58673b563b263b063b082b372b8327632a051a721a150a0b8a8b5a285a194b563b263b063b872b3729172b832a05192867285 box12112_26_gram211_run32_eq (box12112_26_gram211_run64_eq))

def box12112_26_gram211 : Tree 12 := .close 84 0xa16561a4a6b3a163a653a3b2a372a251a321a150215051bab1a5a285a194b563b3729172b13271329271a150a310a0b8a3b79286a8b58673b563b263b063b082b372b8327632a051a721a150a0b8a8b5a285a194b563b263b063b872b3729172b832a05192867285a1948673b2635163b3729172a0527632753265327132928672859265728386737563b26395825382b082b3725062863276326532613251328032603292712130
private theorem box12112_26_gram211_checked : box12112_26_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram210_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram211_run (by decide +kernel)

private def box12112_26_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram210_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram212_run0 : Option (Grid 12) := box12112_26_gram212_run0Rows.map Grid.ofRows
private theorem box12112_26_gram212_run0_eq : (box12112_26_gram210_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram212_run0 := by decide +kernel

private theorem box12112_26_gram212_run : box12112_26_gram210_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram212_run0 :=
  box12112_26_gram212_run0_eq

def box12112_26_gram212 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram212_checked : box12112_26_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram210_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram212_run (by decide +kernel)

def box12112_26_gram210 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863756353825082 2 3 (36819963306992) box12112_26_gram211 box12112_26_gram212
private theorem box12112_26_gram210_checked : box12112_26_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram208_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram210_run box12112_26_gram210_left_eq box12112_26_gram210_right_eq box12112_26_gram211_checked box12112_26_gram212_checked

def box12112_26_gram208 : Tree 12 := .split 5 0xb1657683516386326132 2 8 (-174820334923398) box12112_26_gram209 box12112_26_gram210
private theorem box12112_26_gram208_checked : box12112_26_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram207_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram208_run box12112_26_gram208_left_eq box12112_26_gram208_right_eq box12112_26_gram209_checked box12112_26_gram210_checked

private def box12112_26_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram207_right.bind (run row12112Orientation.signs 3 0x7683b1736132))).map Grid.toRows)
private def box12112_26_gram213_run0 : Option (Grid 12) := box12112_26_gram213_run0Rows.map Grid.ofRows
private theorem box12112_26_gram213_run0_eq : (box12112_26_gram207_right.bind (run row12112Orientation.signs 3 0x7683b1736132)) = box12112_26_gram213_run0 := by decide +kernel

private theorem box12112_26_gram213_run : box12112_26_gram207_right.bind (run row12112Orientation.signs 3 0x7683b1736132) = box12112_26_gram213_run0 :=
  box12112_26_gram213_run0_eq

private def box12112_26_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram213_run0 0 0 2 8 (-174820334923398) false).map Grid.toRows)
private def box12112_26_gram213_left : Option (Grid 12) := box12112_26_gram213_leftRows.map Grid.ofRows
private theorem box12112_26_gram213_left_eq : splitChild? row12112Orientation.signs box12112_26_gram213_run0 0 0 2 8 (-174820334923398) false = box12112_26_gram213_left := by decide +kernel

private def box12112_26_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram213_run0 0 0 2 8 (-174820334923398) true).map Grid.toRows)
private def box12112_26_gram213_right : Option (Grid 12) := box12112_26_gram213_rightRows.map Grid.ofRows
private theorem box12112_26_gram213_right_eq : splitChild? row12112Orientation.signs box12112_26_gram213_run0 0 0 2 8 (-174820334923398) true = box12112_26_gram213_right := by decide +kernel

private def box12112_26_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram213_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram214_run0 : Option (Grid 12) := box12112_26_gram214_run0Rows.map Grid.ofRows
private theorem box12112_26_gram214_run0_eq : (box12112_26_gram213_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram214_run0 := by decide +kernel

private theorem box12112_26_gram214_run : box12112_26_gram213_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram214_run0 :=
  box12112_26_gram214_run0_eq

def box12112_26_gram214 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram214_checked : box12112_26_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram213_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram214_run (by decide +kernel)

private def box12112_26_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram213_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b26351635382b0825082))).map Grid.toRows)
private def box12112_26_gram215_run0 : Option (Grid 12) := box12112_26_gram215_run0Rows.map Grid.ofRows
private theorem box12112_26_gram215_run0_eq : (box12112_26_gram213_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b26351635382b0825082)) = box12112_26_gram215_run0 := by decide +kernel

private theorem box12112_26_gram215_run : box12112_26_gram213_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b26351635382b0825082) = box12112_26_gram215_run0 :=
  box12112_26_gram215_run0_eq

private def box12112_26_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram215_run0 0 0 2 3 (36819963306992) false).map Grid.toRows)
private def box12112_26_gram215_left : Option (Grid 12) := box12112_26_gram215_leftRows.map Grid.ofRows
private theorem box12112_26_gram215_left_eq : splitChild? row12112Orientation.signs box12112_26_gram215_run0 0 0 2 3 (36819963306992) false = box12112_26_gram215_left := by decide +kernel

private def box12112_26_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram215_run0 0 0 2 3 (36819963306992) true).map Grid.toRows)
private def box12112_26_gram215_right : Option (Grid 12) := box12112_26_gram215_rightRows.map Grid.ofRows
private theorem box12112_26_gram215_right_eq : splitChild? row12112Orientation.signs box12112_26_gram215_run0 0 0 2 3 (36819963306992) true = box12112_26_gram215_right := by decide +kernel

private def box12112_26_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram215_left.bind (run row12112Orientation.signs 32 0x50414031432154ba51ba42969286b1a4a1948673b56343b2b37291727632b432b132713264514251a150431054baa0b84296a8b5b563b263b063b3728062b832b43264514251a0514051a150431054baa0b8a8b572859265a194b563b263b063b3729172b432a05140514280a150431054baa0b895869286a1948673b563b263b063b37291728062b832763275327132a051405154ba7285a0859265a1948673b563b2635163b37291725062763275326532421095869286a8b5728572838673b863b5637563b2635382b37286327632653271326132513260322130))).map Grid.toRows)
private def box12112_26_gram216_run0 : Option (Grid 12) := box12112_26_gram216_run0Rows.map Grid.ofRows
private theorem box12112_26_gram216_run0_eq : (box12112_26_gram215_left.bind (run row12112Orientation.signs 32 0x50414031432154ba51ba42969286b1a4a1948673b56343b2b37291727632b432b132713264514251a150431054baa0b84296a8b5b563b263b063b3728062b832b43264514251a0514051a150431054baa0b8a8b572859265a194b563b263b063b3729172b432a05140514280a150431054baa0b895869286a1948673b563b263b063b37291728062b832763275327132a051405154ba7285a0859265a1948673b563b2635163b37291725062763275326532421095869286a8b5728572838673b863b5637563b2635382b37286327632653271326132513260322130)) = box12112_26_gram216_run0 := by decide +kernel

private def box12112_26_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram216_run0.bind (run row12112Orientation.signs 32 0x50414031432154ba51ba42969286b1a4a1948673b56343b2b37291727632b432b132713264514251a150431054baa0b84296a8b5b563b263b063b3728062b832b43264514251a0514051a150431054baa0b8a8b572859265a194b563b263b063b3729172b432a05140514280a150431054baa0b895869286a1948673b563b263b063b37291728062b832763275327132a051405154ba7285a0859265))).map Grid.toRows)
private def box12112_26_gram216_run32 : Option (Grid 12) := box12112_26_gram216_run32Rows.map Grid.ofRows
private theorem box12112_26_gram216_run32_eq : (box12112_26_gram216_run0.bind (run row12112Orientation.signs 32 0x50414031432154ba51ba42969286b1a4a1948673b56343b2b37291727632b432b132713264514251a150431054baa0b84296a8b5b563b263b063b3728062b832b43264514251a0514051a150431054baa0b8a8b572859265a194b563b263b063b3729172b432a05140514280a150431054baa0b895869286a1948673b563b263b063b37291728062b832763275327132a051405154ba7285a0859265)) = box12112_26_gram216_run32 := by decide +kernel

private def box12112_26_gram216_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram216_run32.bind (run row12112Orientation.signs 32 0x50414031432154ba51ba42969286b1a4a1948673b56343b2b37291727632b432b132713264514251a150431054baa0b84296a8b5b563b263b063b3728062b832b43264514251a0514051a150431054baa0b8a8b572859265a194b563))).map Grid.toRows)
private def box12112_26_gram216_run64 : Option (Grid 12) := box12112_26_gram216_run64Rows.map Grid.ofRows
private theorem box12112_26_gram216_run64_eq : (box12112_26_gram216_run32.bind (run row12112Orientation.signs 32 0x50414031432154ba51ba42969286b1a4a1948673b56343b2b37291727632b432b132713264514251a150431054baa0b84296a8b5b563b263b063b3728062b832b43264514251a0514051a150431054baa0b8a8b572859265a194b563)) = box12112_26_gram216_run64 := by decide +kernel

private def box12112_26_gram216_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram216_run64.bind (run row12112Orientation.signs 14 0x50414031432154ba51ba42969286b1a4a1948673b56343b2b3729172))).map Grid.toRows)
private def box12112_26_gram216_run96 : Option (Grid 12) := box12112_26_gram216_run96Rows.map Grid.ofRows
private theorem box12112_26_gram216_run96_eq : (box12112_26_gram216_run64.bind (run row12112Orientation.signs 14 0x50414031432154ba51ba42969286b1a4a1948673b56343b2b3729172)) = box12112_26_gram216_run96 := by decide +kernel

private theorem box12112_26_gram216_run : box12112_26_gram215_left.bind (run row12112Orientation.signs 110 0x50414031432154ba51ba42969286b1a4a1948673b56343b2b37291727632b432b132713264514251a150431054baa0b84296a8b5b563b263b063b3728062b832b43264514251a0514051a150431054baa0b8a8b572859265a194b563b263b063b3729172b432a05140514280a150431054baa0b895869286a1948673b563b263b063b37291728062b832763275327132a051405154ba7285a0859265a1948673b563b2635163b37291725062763275326532421095869286a8b5728572838673b863b5637563b2635382b37286327632653271326132513260322130) = box12112_26_gram216_run96 :=
  run_from_eq row12112Orientation.signs 32 78 0x50414031432154ba51ba42969286b1a4a1948673b56343b2b37291727632b432b132713264514251a150431054baa0b84296a8b5b563b263b063b3728062b832b43264514251a0514051a150431054baa0b8a8b572859265a194b563b263b063b3729172b432a05140514280a150431054baa0b895869286a1948673b563b263b063b37291728062b832763275327132a051405154ba7285a0859265a1948673b563b2635163b37291725062763275326532421095869286a8b5728572838673b863b5637563b2635382b37286327632653271326132513260322130 box12112_26_gram216_run0_eq (run_from_eq row12112Orientation.signs 32 46 0x50414031432154ba51ba42969286b1a4a1948673b56343b2b37291727632b432b132713264514251a150431054baa0b84296a8b5b563b263b063b3728062b832b43264514251a0514051a150431054baa0b8a8b572859265a194b563b263b063b3729172b432a05140514280a150431054baa0b895869286a1948673b563b263b063b37291728062b832763275327132a051405154ba7285a0859265 box12112_26_gram216_run32_eq (run_from_eq row12112Orientation.signs 32 14 0x50414031432154ba51ba42969286b1a4a1948673b56343b2b37291727632b432b132713264514251a150431054baa0b84296a8b5b563b263b063b3728062b832b43264514251a0514051a150431054baa0b8a8b572859265a194b563 box12112_26_gram216_run64_eq (box12112_26_gram216_run96_eq)))

def box12112_26_gram216 : Tree 12 := .close 110 0x50414031432154ba51ba42969286b1a4a1948673b56343b2b37291727632b432b132713264514251a150431054baa0b84296a8b5b563b263b063b3728062b832b43264514251a0514051a150431054baa0b8a8b572859265a194b563b263b063b3729172b432a05140514280a150431054baa0b895869286a1948673b563b263b063b37291728062b832763275327132a051405154ba7285a0859265a1948673b563b2635163b37291725062763275326532421095869286a8b5728572838673b863b5637563b2635382b37286327632653271326132513260322130
private theorem box12112_26_gram216_checked : box12112_26_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram215_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram216_run (by decide +kernel)

private def box12112_26_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram215_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram217_run0 : Option (Grid 12) := box12112_26_gram217_run0Rows.map Grid.ofRows
private theorem box12112_26_gram217_run0_eq : (box12112_26_gram215_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram217_run0 := by decide +kernel

private theorem box12112_26_gram217_run : box12112_26_gram215_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram217_run0 :=
  box12112_26_gram217_run0_eq

def box12112_26_gram217 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram217_checked : box12112_26_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram215_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram217_run (by decide +kernel)

def box12112_26_gram215 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b26351635382b0825082 2 3 (36819963306992) box12112_26_gram216 box12112_26_gram217
private theorem box12112_26_gram215_checked : box12112_26_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram213_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram215_run box12112_26_gram215_left_eq box12112_26_gram215_right_eq box12112_26_gram216_checked box12112_26_gram217_checked

def box12112_26_gram213 : Tree 12 := .split 3 0x7683b1736132 2 8 (-174820334923398) box12112_26_gram214 box12112_26_gram215
private theorem box12112_26_gram213_checked : box12112_26_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram207_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram213_run box12112_26_gram213_left_eq box12112_26_gram213_right_eq box12112_26_gram214_checked box12112_26_gram215_checked

def box12112_26_gram207 : Tree 12 := .split 4 0x5162863265322130 3 6 (8315320747142) box12112_26_gram208 box12112_26_gram213
private theorem box12112_26_gram207_checked : box12112_26_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram206_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram207_run box12112_26_gram207_left_eq box12112_26_gram207_right_eq box12112_26_gram208_checked box12112_26_gram213_checked

private def box12112_26_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram206_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram218_run0 : Option (Grid 12) := box12112_26_gram218_run0Rows.map Grid.ofRows
private theorem box12112_26_gram218_run0_eq : (box12112_26_gram206_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram218_run0 := by decide +kernel

private theorem box12112_26_gram218_run : box12112_26_gram206_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram218_run0 :=
  box12112_26_gram218_run0_eq

def box12112_26_gram218 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram218_checked : box12112_26_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram206_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram218_run (by decide +kernel)

def box12112_26_gram206 : Tree 12 := .split 0 0x0 2 3 (45957634511656) box12112_26_gram207 box12112_26_gram218
private theorem box12112_26_gram206_checked : box12112_26_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram204_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram206_run box12112_26_gram206_left_eq box12112_26_gram206_right_eq box12112_26_gram207_checked box12112_26_gram218_checked

def box12112_26_gram204 : Tree 12 := .split 0 0x0 2 8 (-186138645909634) box12112_26_gram205 box12112_26_gram206
private theorem box12112_26_gram204_checked : box12112_26_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram184_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram204_run box12112_26_gram204_left_eq box12112_26_gram204_right_eq box12112_26_gram205_checked box12112_26_gram206_checked

def box12112_26_gram184 : Tree 12 := .split 0 0x0 3 6 (-3476440849032) box12112_26_gram185 box12112_26_gram204
theorem box12112_26_gram184_checked : box12112_26_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram183_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram184_run box12112_26_gram184_left_eq box12112_26_gram184_right_eq box12112_26_gram185_checked box12112_26_gram204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
