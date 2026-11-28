module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram82_left.bind (run row12112Orientation.signs 3 0x213072838632))).map Grid.toRows)
private def box12112_24_gram83_run0 : Option (Grid 12) := box12112_24_gram83_run0Rows.map Grid.ofRows
private theorem box12112_24_gram83_run0_eq : (box12112_24_gram82_left.bind (run row12112Orientation.signs 3 0x213072838632)) = box12112_24_gram83_run0 := by decide +kernel

private theorem box12112_24_gram83_run : box12112_24_gram82_left.bind (run row12112Orientation.signs 3 0x213072838632) = box12112_24_gram83_run0 :=
  box12112_24_gram83_run0_eq

private def box12112_24_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram83_run0 0 0 3 6 (-51665818543026) false).map Grid.toRows)
private def box12112_24_gram83_left : Option (Grid 12) := box12112_24_gram83_leftRows.map Grid.ofRows
private theorem box12112_24_gram83_left_eq : splitChild? row12112Orientation.signs box12112_24_gram83_run0 0 0 3 6 (-51665818543026) false = box12112_24_gram83_left := by decide +kernel

private def box12112_24_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram83_run0 0 0 3 6 (-51665818543026) true).map Grid.toRows)
private def box12112_24_gram83_right : Option (Grid 12) := box12112_24_gram83_rightRows.map Grid.ofRows
private theorem box12112_24_gram83_right_eq : splitChild? row12112Orientation.signs box12112_24_gram83_run0 0 0 3 6 (-51665818543026) true = box12112_24_gram83_right := by decide +kernel

private def box12112_24_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram83_left.bind (run row12112Orientation.signs 32 0x3196916393626132927132616321213032106197926371632163917276326132213032106398729861979386927676838673726321632130639861973287936595826582917261726130729821979276928576838673827372638632))).map Grid.toRows)
private def box12112_24_gram84_run0 : Option (Grid 12) := box12112_24_gram84_run0Rows.map Grid.ofRows
private theorem box12112_24_gram84_run0_eq : (box12112_24_gram83_left.bind (run row12112Orientation.signs 32 0x3196916393626132927132616321213032106197926371632163917276326132213032106398729861979386927676838673726321632130639861973287936595826582917261726130729821979276928576838673827372638632)) = box12112_24_gram84_run0 := by decide +kernel

private def box12112_24_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram84_run0.bind (run row12112Orientation.signs 14 0x31969163936261329271326163212130321061979263716321639172))).map Grid.toRows)
private def box12112_24_gram84_run32 : Option (Grid 12) := box12112_24_gram84_run32Rows.map Grid.ofRows
private theorem box12112_24_gram84_run32_eq : (box12112_24_gram84_run0.bind (run row12112Orientation.signs 14 0x31969163936261329271326163212130321061979263716321639172)) = box12112_24_gram84_run32 := by decide +kernel

private theorem box12112_24_gram84_run : box12112_24_gram83_left.bind (run row12112Orientation.signs 46 0x3196916393626132927132616321213032106197926371632163917276326132213032106398729861979386927676838673726321632130639861973287936595826582917261726130729821979276928576838673827372638632) = box12112_24_gram84_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x3196916393626132927132616321213032106197926371632163917276326132213032106398729861979386927676838673726321632130639861973287936595826582917261726130729821979276928576838673827372638632 box12112_24_gram84_run0_eq (box12112_24_gram84_run32_eq)

def box12112_24_gram84 : Tree 12 := .close 46 0x3196916393626132927132616321213032106197926371632163917276326132213032106398729861979386927676838673726321632130639861973287936595826582917261726130729821979276928576838673827372638632
private theorem box12112_24_gram84_checked : box12112_24_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram83_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram84_run (by decide +kernel)

private def box12112_24_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram83_right.bind (run row12112Orientation.signs 4 0x6172768372636130))).map Grid.toRows)
private def box12112_24_gram85_run0 : Option (Grid 12) := box12112_24_gram85_run0Rows.map Grid.ofRows
private theorem box12112_24_gram85_run0_eq : (box12112_24_gram83_right.bind (run row12112Orientation.signs 4 0x6172768372636130)) = box12112_24_gram85_run0 := by decide +kernel

private theorem box12112_24_gram85_run : box12112_24_gram83_right.bind (run row12112Orientation.signs 4 0x6172768372636130) = box12112_24_gram85_run0 :=
  box12112_24_gram85_run0_eq

private def box12112_24_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram85_run0 0 0 2 3 (48260470186884) false).map Grid.toRows)
private def box12112_24_gram85_left : Option (Grid 12) := box12112_24_gram85_leftRows.map Grid.ofRows
private theorem box12112_24_gram85_left_eq : splitChild? row12112Orientation.signs box12112_24_gram85_run0 0 0 2 3 (48260470186884) false = box12112_24_gram85_left := by decide +kernel

private def box12112_24_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram85_run0 0 0 2 3 (48260470186884) true).map Grid.toRows)
private def box12112_24_gram85_right : Option (Grid 12) := box12112_24_gram85_rightRows.map Grid.ofRows
private theorem box12112_24_gram85_right_eq : splitChild? row12112Orientation.signs box12112_24_gram85_run0 0 0 2 3 (48260470186884) true = box12112_24_gram85_right := by decide +kernel

private def box12112_24_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram85_left.bind (run row12112Orientation.signs 2 0x65322130))).map Grid.toRows)
private def box12112_24_gram86_run0 : Option (Grid 12) := box12112_24_gram86_run0Rows.map Grid.ofRows
private theorem box12112_24_gram86_run0_eq : (box12112_24_gram85_left.bind (run row12112Orientation.signs 2 0x65322130)) = box12112_24_gram86_run0 := by decide +kernel

private theorem box12112_24_gram86_run : box12112_24_gram85_left.bind (run row12112Orientation.signs 2 0x65322130) = box12112_24_gram86_run0 :=
  box12112_24_gram86_run0_eq

private def box12112_24_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram86_run0 0 0 2 8 (-178132634981633) false).map Grid.toRows)
private def box12112_24_gram86_left : Option (Grid 12) := box12112_24_gram86_leftRows.map Grid.ofRows
private theorem box12112_24_gram86_left_eq : splitChild? row12112Orientation.signs box12112_24_gram86_run0 0 0 2 8 (-178132634981633) false = box12112_24_gram86_left := by decide +kernel

private def box12112_24_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram86_run0 0 0 2 8 (-178132634981633) true).map Grid.toRows)
private def box12112_24_gram86_right : Option (Grid 12) := box12112_24_gram86_rightRows.map Grid.ofRows
private theorem box12112_24_gram86_right_eq : splitChild? row12112Orientation.signs box12112_24_gram86_run0 0 0 2 8 (-178132634981633) true = box12112_24_gram86_right := by decide +kernel

private def box12112_24_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram86_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram87_run0 : Option (Grid 12) := box12112_24_gram87_run0Rows.map Grid.ofRows
private theorem box12112_24_gram87_run0_eq : (box12112_24_gram86_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram87_run0 := by decide +kernel

private theorem box12112_24_gram87_run : box12112_24_gram86_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram87_run0 :=
  box12112_24_gram87_run0_eq

def box12112_24_gram87 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram87_checked : box12112_24_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram86_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram87_run (by decide +kernel)

private def box12112_24_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram86_right.bind (run row12112Orientation.signs 7 0x90319365958291729286a2859285))).map Grid.toRows)
private def box12112_24_gram88_run0 : Option (Grid 12) := box12112_24_gram88_run0Rows.map Grid.ofRows
private theorem box12112_24_gram88_run0_eq : (box12112_24_gram86_right.bind (run row12112Orientation.signs 7 0x90319365958291729286a2859285)) = box12112_24_gram88_run0 := by decide +kernel

private theorem box12112_24_gram88_run : box12112_24_gram86_right.bind (run row12112Orientation.signs 7 0x90319365958291729286a2859285) = box12112_24_gram88_run0 :=
  box12112_24_gram88_run0_eq

private def box12112_24_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram88_run0 0 0 3 6 (-39844379883108) false).map Grid.toRows)
private def box12112_24_gram88_left : Option (Grid 12) := box12112_24_gram88_leftRows.map Grid.ofRows
private theorem box12112_24_gram88_left_eq : splitChild? row12112Orientation.signs box12112_24_gram88_run0 0 0 3 6 (-39844379883108) false = box12112_24_gram88_left := by decide +kernel

private def box12112_24_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram88_run0 0 0 3 6 (-39844379883108) true).map Grid.toRows)
private def box12112_24_gram88_right : Option (Grid 12) := box12112_24_gram88_rightRows.map Grid.ofRows
private theorem box12112_24_gram88_right_eq : splitChild? row12112Orientation.signs box12112_24_gram88_run0 0 0 3 6 (-39844379883108) true = box12112_24_gram88_right := by decide +kernel

private def box12112_24_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram88_left.bind (run row12112Orientation.signs 7 0xa194917292767683867372638632))).map Grid.toRows)
private def box12112_24_gram89_run0 : Option (Grid 12) := box12112_24_gram89_run0Rows.map Grid.ofRows
private theorem box12112_24_gram89_run0_eq : (box12112_24_gram88_left.bind (run row12112Orientation.signs 7 0xa194917292767683867372638632)) = box12112_24_gram89_run0 := by decide +kernel

private theorem box12112_24_gram89_run : box12112_24_gram88_left.bind (run row12112Orientation.signs 7 0xa194917292767683867372638632) = box12112_24_gram89_run0 :=
  box12112_24_gram89_run0_eq

private def box12112_24_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram89_run0 0 0 2 3 (37424315835671) false).map Grid.toRows)
private def box12112_24_gram89_left : Option (Grid 12) := box12112_24_gram89_leftRows.map Grid.ofRows
private theorem box12112_24_gram89_left_eq : splitChild? row12112Orientation.signs box12112_24_gram89_run0 0 0 2 3 (37424315835671) false = box12112_24_gram89_left := by decide +kernel

private def box12112_24_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram89_run0 0 0 2 3 (37424315835671) true).map Grid.toRows)
private def box12112_24_gram89_right : Option (Grid 12) := box12112_24_gram89_rightRows.map Grid.ofRows
private theorem box12112_24_gram89_right_eq : splitChild? row12112Orientation.signs box12112_24_gram89_run0 0 0 2 3 (37424315835671) true = box12112_24_gram89_right := by decide +kernel

private def box12112_24_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram89_left.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a342a6324361a32164984263a253a321849042102163a253a13264814081a34184904398a3b76197819690769365b372a17271328491708140819071976143614031a72161978196b3769176b263716321639582b3727032849143919271619791767283b2638163653271326132803260322130))).map Grid.toRows)
private def box12112_24_gram90_run0 : Option (Grid 12) := box12112_24_gram90_run0Rows.map Grid.ofRows
private theorem box12112_24_gram90_run0_eq : (box12112_24_gram89_left.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a342a6324361a32164984263a253a321849042102163a253a13264814081a34184904398a3b76197819690769365b372a17271328491708140819071976143614031a72161978196b3769176b263716321639582b3727032849143919271619791767283b2638163653271326132803260322130)) = box12112_24_gram90_run0 := by decide +kernel

private def box12112_24_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram90_run0.bind (run row12112Orientation.signs 30 0xa653a64343a2a372a342a6324361a32164984263a253a321849042102163a253a13264814081a34184904398a3b76197819690769365b372a1727132))).map Grid.toRows)
private def box12112_24_gram90_run32 : Option (Grid 12) := box12112_24_gram90_run32Rows.map Grid.ofRows
private theorem box12112_24_gram90_run32_eq : (box12112_24_gram90_run0.bind (run row12112Orientation.signs 30 0xa653a64343a2a372a342a6324361a32164984263a253a321849042102163a253a13264814081a34184904398a3b76197819690769365b372a1727132)) = box12112_24_gram90_run32 := by decide +kernel

private theorem box12112_24_gram90_run : box12112_24_gram89_left.bind (run row12112Orientation.signs 62 0xa653a64343a2a372a342a6324361a32164984263a253a321849042102163a253a13264814081a34184904398a3b76197819690769365b372a17271328491708140819071976143614031a72161978196b3769176b263716321639582b3727032849143919271619791767283b2638163653271326132803260322130) = box12112_24_gram90_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0xa653a64343a2a372a342a6324361a32164984263a253a321849042102163a253a13264814081a34184904398a3b76197819690769365b372a17271328491708140819071976143614031a72161978196b3769176b263716321639582b3727032849143919271619791767283b2638163653271326132803260322130 box12112_24_gram90_run0_eq (box12112_24_gram90_run32_eq)

def box12112_24_gram90 : Tree 12 := .close 62 0xa653a64343a2a372a342a6324361a32164984263a253a321849042102163a253a13264814081a34184904398a3b76197819690769365b372a17271328491708140819071976143614031a72161978196b3769176b263716321639582b3727032849143919271619791767283b2638163653271326132803260322130
private theorem box12112_24_gram90_checked : box12112_24_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram89_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram90_run (by decide +kernel)

private def box12112_24_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram89_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram91_run0 : Option (Grid 12) := box12112_24_gram91_run0Rows.map Grid.ofRows
private theorem box12112_24_gram91_run0_eq : (box12112_24_gram89_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram91_run0 := by decide +kernel

private theorem box12112_24_gram91_run : box12112_24_gram89_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram91_run0 :=
  box12112_24_gram91_run0_eq

def box12112_24_gram91 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram91_checked : box12112_24_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram89_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram91_run (by decide +kernel)

def box12112_24_gram89 : Tree 12 := .split 7 0xa194917292767683867372638632 2 3 (37424315835671) box12112_24_gram90 box12112_24_gram91
private theorem box12112_24_gram89_checked : box12112_24_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram88_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram89_run box12112_24_gram89_left_eq box12112_24_gram89_right_eq box12112_24_gram90_checked box12112_24_gram91_checked

private def box12112_24_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram88_right.bind (run row12112Orientation.signs 3 0x928676838673))).map Grid.toRows)
private def box12112_24_gram92_run0 : Option (Grid 12) := box12112_24_gram92_run0Rows.map Grid.ofRows
private theorem box12112_24_gram92_run0_eq : (box12112_24_gram88_right.bind (run row12112Orientation.signs 3 0x928676838673)) = box12112_24_gram92_run0 := by decide +kernel

private theorem box12112_24_gram92_run : box12112_24_gram88_right.bind (run row12112Orientation.signs 3 0x928676838673) = box12112_24_gram92_run0 :=
  box12112_24_gram92_run0_eq

private def box12112_24_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram92_run0 0 0 2 3 (37424315835671) false).map Grid.toRows)
private def box12112_24_gram92_left : Option (Grid 12) := box12112_24_gram92_leftRows.map Grid.ofRows
private theorem box12112_24_gram92_left_eq : splitChild? row12112Orientation.signs box12112_24_gram92_run0 0 0 2 3 (37424315835671) false = box12112_24_gram92_left := by decide +kernel

private def box12112_24_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram92_run0 0 0 2 3 (37424315835671) true).map Grid.toRows)
private def box12112_24_gram92_right : Option (Grid 12) := box12112_24_gram92_rightRows.map Grid.ofRows
private theorem box12112_24_gram92_right_eq : splitChild? row12112Orientation.signs box12112_24_gram92_run0 0 0 2 3 (37424315835671) true = box12112_24_gram92_right := by decide +kernel

private def box12112_24_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram92_left.bind (run row12112Orientation.signs 32 0x4263a253a3414321a3b7426343214263a7214321849042966481408192718490408190718491403181969176907672857532813271327032439190716197b376b27691767285a1948163716321637063b3727632753261979176728375639172506265326132803260322130))).map Grid.toRows)
private def box12112_24_gram93_run0 : Option (Grid 12) := box12112_24_gram93_run0Rows.map Grid.ofRows
private theorem box12112_24_gram93_run0_eq : (box12112_24_gram92_left.bind (run row12112Orientation.signs 32 0x4263a253a3414321a3b7426343214263a7214321849042966481408192718490408190718491403181969176907672857532813271327032439190716197b376b27691767285a1948163716321637063b3727632753261979176728375639172506265326132803260322130)) = box12112_24_gram93_run0 := by decide +kernel

private def box12112_24_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram93_run0.bind (run row12112Orientation.signs 22 0x4263a253a3414321a3b7426343214263a7214321849042966481408192718490408190718491403181969176))).map Grid.toRows)
private def box12112_24_gram93_run32 : Option (Grid 12) := box12112_24_gram93_run32Rows.map Grid.ofRows
private theorem box12112_24_gram93_run32_eq : (box12112_24_gram93_run0.bind (run row12112Orientation.signs 22 0x4263a253a3414321a3b7426343214263a7214321849042966481408192718490408190718491403181969176)) = box12112_24_gram93_run32 := by decide +kernel

private theorem box12112_24_gram93_run : box12112_24_gram92_left.bind (run row12112Orientation.signs 54 0x4263a253a3414321a3b7426343214263a7214321849042966481408192718490408190718491403181969176907672857532813271327032439190716197b376b27691767285a1948163716321637063b3727632753261979176728375639172506265326132803260322130) = box12112_24_gram93_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x4263a253a3414321a3b7426343214263a7214321849042966481408192718490408190718491403181969176907672857532813271327032439190716197b376b27691767285a1948163716321637063b3727632753261979176728375639172506265326132803260322130 box12112_24_gram93_run0_eq (box12112_24_gram93_run32_eq)

private def box12112_24_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram93_run32 0 0 2 8 (-169911546564168) false).map Grid.toRows)
private def box12112_24_gram93_left : Option (Grid 12) := box12112_24_gram93_leftRows.map Grid.ofRows
private theorem box12112_24_gram93_left_eq : splitChild? row12112Orientation.signs box12112_24_gram93_run32 0 0 2 8 (-169911546564168) false = box12112_24_gram93_left := by decide +kernel

private def box12112_24_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram93_run32 0 0 2 8 (-169911546564168) true).map Grid.toRows)
private def box12112_24_gram93_right : Option (Grid 12) := box12112_24_gram93_rightRows.map Grid.ofRows
private theorem box12112_24_gram93_right_eq : splitChild? row12112Orientation.signs box12112_24_gram93_run32 0 0 2 8 (-169911546564168) true = box12112_24_gram93_right := by decide +kernel

private def box12112_24_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram93_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram94_run0 : Option (Grid 12) := box12112_24_gram94_run0Rows.map Grid.ofRows
private theorem box12112_24_gram94_run0_eq : (box12112_24_gram93_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram94_run0 := by decide +kernel

private theorem box12112_24_gram94_run : box12112_24_gram93_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram94_run0 :=
  box12112_24_gram94_run0_eq

def box12112_24_gram94 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram94_checked : box12112_24_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram93_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram94_run (by decide +kernel)

private def box12112_24_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram93_right.bind (run row12112Orientation.signs 32 0xa27172a4a16464a342a374834263a653a253a24343a2a372a742a342a6327432643271324271a3214321849074ba906542632163a2539582b432643271329271907142316031a721a321432142104398a3b7619791767285936597834263a2539582a172753265327132703240819271a341432184906480439892867285936590654263a2539582758253825082a17281328032a341a7214321))).map Grid.toRows)
private def box12112_24_gram95_run0 : Option (Grid 12) := box12112_24_gram95_run0Rows.map Grid.ofRows
private theorem box12112_24_gram95_run0_eq : (box12112_24_gram93_right.bind (run row12112Orientation.signs 32 0xa27172a4a16464a342a374834263a653a253a24343a2a372a742a342a6327432643271324271a3214321849074ba906542632163a2539582b432643271329271907142316031a721a321432142104398a3b7619791767285936597834263a2539582a172753265327132703240819271a341432184906480439892867285936590654263a2539582758253825082a17281328032a341a7214321)) = box12112_24_gram95_run0 := by decide +kernel

private def box12112_24_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram95_run0.bind (run row12112Orientation.signs 32 0xa27172a4a16464a342a374834263a653a253a24343a2a372a742a342a6327432643271324271a3214321849074ba906542632163a2539582b432643271329271907142316031a721a321432142104398a3b76197917672859365))).map Grid.toRows)
private def box12112_24_gram95_run32 : Option (Grid 12) := box12112_24_gram95_run32Rows.map Grid.ofRows
private theorem box12112_24_gram95_run32_eq : (box12112_24_gram95_run0.bind (run row12112Orientation.signs 32 0xa27172a4a16464a342a374834263a653a253a24343a2a372a742a342a6327432643271324271a3214321849074ba906542632163a2539582b432643271329271907142316031a721a321432142104398a3b76197917672859365)) = box12112_24_gram95_run32 := by decide +kernel

private def box12112_24_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram95_run32.bind (run row12112Orientation.signs 13 0xa27172a4a16464a342a374834263a653a253a24343a2a372a742))).map Grid.toRows)
private def box12112_24_gram95_run64 : Option (Grid 12) := box12112_24_gram95_run64Rows.map Grid.ofRows
private theorem box12112_24_gram95_run64_eq : (box12112_24_gram95_run32.bind (run row12112Orientation.signs 13 0xa27172a4a16464a342a374834263a653a253a24343a2a372a742)) = box12112_24_gram95_run64 := by decide +kernel

private theorem box12112_24_gram95_run : box12112_24_gram93_right.bind (run row12112Orientation.signs 77 0xa27172a4a16464a342a374834263a653a253a24343a2a372a742a342a6327432643271324271a3214321849074ba906542632163a2539582b432643271329271907142316031a721a321432142104398a3b7619791767285936597834263a2539582a172753265327132703240819271a341432184906480439892867285936590654263a2539582758253825082a17281328032a341a7214321) = box12112_24_gram95_run64 :=
  run_from_eq row12112Orientation.signs 32 45 0xa27172a4a16464a342a374834263a653a253a24343a2a372a742a342a6327432643271324271a3214321849074ba906542632163a2539582b432643271329271907142316031a721a321432142104398a3b7619791767285936597834263a2539582a172753265327132703240819271a341432184906480439892867285936590654263a2539582758253825082a17281328032a341a7214321 box12112_24_gram95_run0_eq (run_from_eq row12112Orientation.signs 32 13 0xa27172a4a16464a342a374834263a653a253a24343a2a372a742a342a6327432643271324271a3214321849074ba906542632163a2539582b432643271329271907142316031a721a321432142104398a3b76197917672859365 box12112_24_gram95_run32_eq (box12112_24_gram95_run64_eq))

def box12112_24_gram95 : Tree 12 := .close 77 0xa27172a4a16464a342a374834263a653a253a24343a2a372a742a342a6327432643271324271a3214321849074ba906542632163a2539582b432643271329271907142316031a721a321432142104398a3b7619791767285936597834263a2539582a172753265327132703240819271a341432184906480439892867285936590654263a2539582758253825082a17281328032a341a7214321
private theorem box12112_24_gram95_checked : box12112_24_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram93_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram95_run (by decide +kernel)

def box12112_24_gram93 : Tree 12 := .split 54 0x4263a253a3414321a3b7426343214263a7214321849042966481408192718490408190718491403181969176907672857532813271327032439190716197b376b27691767285a1948163716321637063b3727632753261979176728375639172506265326132803260322130 2 8 (-169911546564168) box12112_24_gram94 box12112_24_gram95
private theorem box12112_24_gram93_checked : box12112_24_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram92_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram93_run box12112_24_gram93_left_eq box12112_24_gram93_right_eq box12112_24_gram94_checked box12112_24_gram95_checked

private def box12112_24_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram92_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram96_run0 : Option (Grid 12) := box12112_24_gram96_run0Rows.map Grid.ofRows
private theorem box12112_24_gram96_run0_eq : (box12112_24_gram92_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram96_run0 := by decide +kernel

private theorem box12112_24_gram96_run : box12112_24_gram92_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram96_run0 :=
  box12112_24_gram96_run0_eq

def box12112_24_gram96 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram96_checked : box12112_24_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram92_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram96_run (by decide +kernel)

def box12112_24_gram92 : Tree 12 := .split 3 0x928676838673 2 3 (37424315835671) box12112_24_gram93 box12112_24_gram96
private theorem box12112_24_gram92_checked : box12112_24_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram88_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram92_run box12112_24_gram92_left_eq box12112_24_gram92_right_eq box12112_24_gram93_checked box12112_24_gram96_checked

def box12112_24_gram88 : Tree 12 := .split 7 0x90319365958291729286a2859285 3 6 (-39844379883108) box12112_24_gram89 box12112_24_gram92
private theorem box12112_24_gram88_checked : box12112_24_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram86_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram88_run box12112_24_gram88_left_eq box12112_24_gram88_right_eq box12112_24_gram89_checked box12112_24_gram92_checked

def box12112_24_gram86 : Tree 12 := .split 2 0x65322130 2 8 (-178132634981633) box12112_24_gram87 box12112_24_gram88
private theorem box12112_24_gram86_checked : box12112_24_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram85_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram86_run box12112_24_gram86_left_eq box12112_24_gram86_right_eq box12112_24_gram87_checked box12112_24_gram88_checked

private def box12112_24_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram85_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram97_run0 : Option (Grid 12) := box12112_24_gram97_run0Rows.map Grid.ofRows
private theorem box12112_24_gram97_run0_eq : (box12112_24_gram85_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram97_run0 := by decide +kernel

private theorem box12112_24_gram97_run : box12112_24_gram85_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram97_run0 :=
  box12112_24_gram97_run0_eq

def box12112_24_gram97 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram97_checked : box12112_24_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram85_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram97_run (by decide +kernel)

def box12112_24_gram85 : Tree 12 := .split 4 0x6172768372636130 2 3 (48260470186884) box12112_24_gram86 box12112_24_gram97
private theorem box12112_24_gram85_checked : box12112_24_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram83_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram85_run box12112_24_gram85_left_eq box12112_24_gram85_right_eq box12112_24_gram86_checked box12112_24_gram97_checked

def box12112_24_gram83 : Tree 12 := .split 3 0x213072838632 3 6 (-51665818543026) box12112_24_gram84 box12112_24_gram85
theorem box12112_24_gram83_checked : box12112_24_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram82_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram83_run box12112_24_gram83_left_eq box12112_24_gram83_right_eq box12112_24_gram84_checked box12112_24_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
