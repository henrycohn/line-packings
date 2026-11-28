module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram76_left.bind (run row12112Orientation.signs 4 0x2130328572838632))).map Grid.toRows)
private def box12112_22_gram77_run0 : Option (Grid 12) := box12112_22_gram77_run0Rows.map Grid.ofRows
private theorem box12112_22_gram77_run0_eq : (box12112_22_gram76_left.bind (run row12112Orientation.signs 4 0x2130328572838632)) = box12112_22_gram77_run0 := by decide +kernel

private theorem box12112_22_gram77_run : box12112_22_gram76_left.bind (run row12112Orientation.signs 4 0x2130328572838632) = box12112_22_gram77_run0 :=
  box12112_22_gram77_run0_eq

private def box12112_22_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram77_run0 0 0 3 6 (-52682235074837) false).map Grid.toRows)
private def box12112_22_gram77_left : Option (Grid 12) := box12112_22_gram77_leftRows.map Grid.ofRows
private theorem box12112_22_gram77_left_eq : splitChild? row12112Orientation.signs box12112_22_gram77_run0 0 0 3 6 (-52682235074837) false = box12112_22_gram77_left := by decide +kernel

private def box12112_22_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram77_run0 0 0 3 6 (-52682235074837) true).map Grid.toRows)
private def box12112_22_gram77_right : Option (Grid 12) := box12112_22_gram77_rightRows.map Grid.ofRows
private theorem box12112_22_gram77_right_eq : splitChild? row12112Orientation.signs box12112_22_gram77_run0 0 0 3 6 (-52682235074837) true = box12112_22_gram77_right := by decide +kernel

private def box12112_22_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram77_left.bind (run row12112Orientation.signs 32 0x9163936261329271326163212130321061979263726371632163763261322130321063987298927676838673216363986197917261729362613072982197927692857683867372638632))).map Grid.toRows)
private def box12112_22_gram78_run0 : Option (Grid 12) := box12112_22_gram78_run0Rows.map Grid.ofRows
private theorem box12112_22_gram78_run0_eq : (box12112_22_gram77_left.bind (run row12112Orientation.signs 32 0x9163936261329271326163212130321061979263726371632163763261322130321063987298927676838673216363986197917261729362613072982197927692857683867372638632)) = box12112_22_gram78_run0 := by decide +kernel

private def box12112_22_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram78_run0.bind (run row12112Orientation.signs 5 0x91639362613292713261))).map Grid.toRows)
private def box12112_22_gram78_run32 : Option (Grid 12) := box12112_22_gram78_run32Rows.map Grid.ofRows
private theorem box12112_22_gram78_run32_eq : (box12112_22_gram78_run0.bind (run row12112Orientation.signs 5 0x91639362613292713261)) = box12112_22_gram78_run32 := by decide +kernel

private theorem box12112_22_gram78_run : box12112_22_gram77_left.bind (run row12112Orientation.signs 37 0x9163936261329271326163212130321061979263726371632163763261322130321063987298927676838673216363986197917261729362613072982197927692857683867372638632) = box12112_22_gram78_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x9163936261329271326163212130321061979263726371632163763261322130321063987298927676838673216363986197917261729362613072982197927692857683867372638632 box12112_22_gram78_run0_eq (box12112_22_gram78_run32_eq)

def box12112_22_gram78 : Tree 12 := .close 37 0x9163936261329271326163212130321061979263726371632163763261322130321063987298927676838673216363986197917261729362613072982197927692857683867372638632
private theorem box12112_22_gram78_checked : box12112_22_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram77_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram78_run (by decide +kernel)

private def box12112_22_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram77_right.bind (run row12112Orientation.signs 4 0x6172768372636130))).map Grid.toRows)
private def box12112_22_gram79_run0 : Option (Grid 12) := box12112_22_gram79_run0Rows.map Grid.ofRows
private theorem box12112_22_gram79_run0_eq : (box12112_22_gram77_right.bind (run row12112Orientation.signs 4 0x6172768372636130)) = box12112_22_gram79_run0 := by decide +kernel

private theorem box12112_22_gram79_run : box12112_22_gram77_right.bind (run row12112Orientation.signs 4 0x6172768372636130) = box12112_22_gram79_run0 :=
  box12112_22_gram79_run0_eq

private def box12112_22_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram79_run0 0 0 2 3 (47537869011344) false).map Grid.toRows)
private def box12112_22_gram79_left : Option (Grid 12) := box12112_22_gram79_leftRows.map Grid.ofRows
private theorem box12112_22_gram79_left_eq : splitChild? row12112Orientation.signs box12112_22_gram79_run0 0 0 2 3 (47537869011344) false = box12112_22_gram79_left := by decide +kernel

private def box12112_22_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram79_run0 0 0 2 3 (47537869011344) true).map Grid.toRows)
private def box12112_22_gram79_right : Option (Grid 12) := box12112_22_gram79_rightRows.map Grid.ofRows
private theorem box12112_22_gram79_right_eq : splitChild? row12112Orientation.signs box12112_22_gram79_run0 0 0 2 3 (47537869011344) true = box12112_22_gram79_right := by decide +kernel

private theorem box12112_22_gram80_run : box12112_22_gram79_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram79_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram79_left

private def box12112_22_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram79_left 0 0 2 8 (-179472470165281) false).map Grid.toRows)
private def box12112_22_gram80_left : Option (Grid 12) := box12112_22_gram80_leftRows.map Grid.ofRows
private theorem box12112_22_gram80_left_eq : splitChild? row12112Orientation.signs box12112_22_gram79_left 0 0 2 8 (-179472470165281) false = box12112_22_gram80_left := by decide +kernel

private def box12112_22_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram79_left 0 0 2 8 (-179472470165281) true).map Grid.toRows)
private def box12112_22_gram80_right : Option (Grid 12) := box12112_22_gram80_rightRows.map Grid.ofRows
private theorem box12112_22_gram80_right_eq : splitChild? row12112Orientation.signs box12112_22_gram79_left 0 0 2 8 (-179472470165281) true = box12112_22_gram80_right := by decide +kernel

private def box12112_22_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram80_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram81_run0 : Option (Grid 12) := box12112_22_gram81_run0Rows.map Grid.ofRows
private theorem box12112_22_gram81_run0_eq : (box12112_22_gram80_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram81_run0 := by decide +kernel

private theorem box12112_22_gram81_run : box12112_22_gram80_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram81_run0 :=
  box12112_22_gram81_run0_eq

def box12112_22_gram81 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram81_checked : box12112_22_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram80_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram81_run (by decide +kernel)

private def box12112_22_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram80_right.bind (run row12112Orientation.signs 5 0x9582917292859286a285))).map Grid.toRows)
private def box12112_22_gram82_run0 : Option (Grid 12) := box12112_22_gram82_run0Rows.map Grid.ofRows
private theorem box12112_22_gram82_run0_eq : (box12112_22_gram80_right.bind (run row12112Orientation.signs 5 0x9582917292859286a285)) = box12112_22_gram82_run0 := by decide +kernel

private theorem box12112_22_gram82_run : box12112_22_gram80_right.bind (run row12112Orientation.signs 5 0x9582917292859286a285) = box12112_22_gram82_run0 :=
  box12112_22_gram82_run0_eq

private def box12112_22_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram82_run0 0 0 3 6 (-40831388204697) false).map Grid.toRows)
private def box12112_22_gram82_left : Option (Grid 12) := box12112_22_gram82_leftRows.map Grid.ofRows
private theorem box12112_22_gram82_left_eq : splitChild? row12112Orientation.signs box12112_22_gram82_run0 0 0 3 6 (-40831388204697) false = box12112_22_gram82_left := by decide +kernel

private def box12112_22_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram82_run0 0 0 3 6 (-40831388204697) true).map Grid.toRows)
private def box12112_22_gram82_right : Option (Grid 12) := box12112_22_gram82_rightRows.map Grid.ofRows
private theorem box12112_22_gram82_right_eq : splitChild? row12112Orientation.signs box12112_22_gram82_run0 0 0 3 6 (-40831388204697) true = box12112_22_gram82_right := by decide +kernel

private def box12112_22_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram82_left.bind (run row12112Orientation.signs 4 0x9276768372638632))).map Grid.toRows)
private def box12112_22_gram83_run0 : Option (Grid 12) := box12112_22_gram83_run0Rows.map Grid.ofRows
private theorem box12112_22_gram83_run0_eq : (box12112_22_gram82_left.bind (run row12112Orientation.signs 4 0x9276768372638632)) = box12112_22_gram83_run0 := by decide +kernel

private theorem box12112_22_gram83_run : box12112_22_gram82_left.bind (run row12112Orientation.signs 4 0x9276768372638632) = box12112_22_gram83_run0 :=
  box12112_22_gram83_run0_eq

private def box12112_22_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram83_run0 0 0 2 3 (36516919708221) false).map Grid.toRows)
private def box12112_22_gram83_left : Option (Grid 12) := box12112_22_gram83_leftRows.map Grid.ofRows
private theorem box12112_22_gram83_left_eq : splitChild? row12112Orientation.signs box12112_22_gram83_run0 0 0 2 3 (36516919708221) false = box12112_22_gram83_left := by decide +kernel

private def box12112_22_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram83_run0 0 0 2 3 (36516919708221) true).map Grid.toRows)
private def box12112_22_gram83_right : Option (Grid 12) := box12112_22_gram83_rightRows.map Grid.ofRows
private theorem box12112_22_gram83_right_eq : splitChild? row12112Orientation.signs box12112_22_gram83_run0 0 0 2 3 (36516919708221) true = box12112_22_gram83_right := by decide +kernel

private def box12112_22_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram83_left.bind (run row12112Orientation.signs 32 0x3296926392719761213032106197926595637263916371632163653276919761619753969365916395827132927197616197917693657163216361977283958291726532613292712130))).map Grid.toRows)
private def box12112_22_gram84_run0 : Option (Grid 12) := box12112_22_gram84_run0Rows.map Grid.ofRows
private theorem box12112_22_gram84_run0_eq : (box12112_22_gram83_left.bind (run row12112Orientation.signs 32 0x3296926392719761213032106197926595637263916371632163653276919761619753969365916395827132927197616197917693657163216361977283958291726532613292712130)) = box12112_22_gram84_run0 := by decide +kernel

private def box12112_22_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram84_run0.bind (run row12112Orientation.signs 5 0x32969263927197612130))).map Grid.toRows)
private def box12112_22_gram84_run32 : Option (Grid 12) := box12112_22_gram84_run32Rows.map Grid.ofRows
private theorem box12112_22_gram84_run32_eq : (box12112_22_gram84_run0.bind (run row12112Orientation.signs 5 0x32969263927197612130)) = box12112_22_gram84_run32 := by decide +kernel

private theorem box12112_22_gram84_run : box12112_22_gram83_left.bind (run row12112Orientation.signs 37 0x3296926392719761213032106197926595637263916371632163653276919761619753969365916395827132927197616197917693657163216361977283958291726532613292712130) = box12112_22_gram84_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x3296926392719761213032106197926595637263916371632163653276919761619753969365916395827132927197616197917693657163216361977283958291726532613292712130 box12112_22_gram84_run0_eq (box12112_22_gram84_run32_eq)

def box12112_22_gram84 : Tree 12 := .close 37 0x3296926392719761213032106197926595637263916371632163653276919761619753969365916395827132927197616197917693657163216361977283958291726532613292712130
private theorem box12112_22_gram84_checked : box12112_22_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram83_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram84_run (by decide +kernel)

private def box12112_22_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram83_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram85_run0 : Option (Grid 12) := box12112_22_gram85_run0Rows.map Grid.ofRows
private theorem box12112_22_gram85_run0_eq : (box12112_22_gram83_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram85_run0 := by decide +kernel

private theorem box12112_22_gram85_run : box12112_22_gram83_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram85_run0 :=
  box12112_22_gram85_run0_eq

def box12112_22_gram85 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram85_checked : box12112_22_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram83_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram85_run (by decide +kernel)

def box12112_22_gram83 : Tree 12 := .split 4 0x9276768372638632 2 3 (36516919708221) box12112_22_gram84 box12112_22_gram85
private theorem box12112_22_gram83_checked : box12112_22_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram82_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram83_run box12112_22_gram83_left_eq box12112_22_gram83_right_eq box12112_22_gram84_checked box12112_22_gram85_checked

private def box12112_22_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram82_right.bind (run row12112Orientation.signs 6 0x903192869365768386736532))).map Grid.toRows)
private def box12112_22_gram86_run0 : Option (Grid 12) := box12112_22_gram86_run0Rows.map Grid.ofRows
private theorem box12112_22_gram86_run0_eq : (box12112_22_gram82_right.bind (run row12112Orientation.signs 6 0x903192869365768386736532)) = box12112_22_gram86_run0 := by decide +kernel

private theorem box12112_22_gram86_run : box12112_22_gram82_right.bind (run row12112Orientation.signs 6 0x903192869365768386736532) = box12112_22_gram86_run0 :=
  box12112_22_gram86_run0_eq

private def box12112_22_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram86_run0 0 0 2 3 (36516919708221) false).map Grid.toRows)
private def box12112_22_gram86_left : Option (Grid 12) := box12112_22_gram86_leftRows.map Grid.ofRows
private theorem box12112_22_gram86_left_eq : splitChild? row12112Orientation.signs box12112_22_gram86_run0 0 0 2 3 (36516919708221) false = box12112_22_gram86_left := by decide +kernel

private def box12112_22_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram86_run0 0 0 2 3 (36516919708221) true).map Grid.toRows)
private def box12112_22_gram86_right : Option (Grid 12) := box12112_22_gram86_rightRows.map Grid.ofRows
private theorem box12112_22_gram86_right_eq : splitChild? row12112Orientation.signs box12112_22_gram86_run0 0 0 2 3 (36516919708221) true = box12112_22_gram86_right := by decide +kernel

private def box12112_22_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram86_left.bind (run row12112Orientation.signs 32 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271a341a7214321439861978196917693659783b26342632163a2539582b372a1728132713264819271a341a721432184904398619781969176907693659783b26342632163a253958270326481408192719071a34184907132408190714361849043104210a3b7619781969176907672859365216370639582b372753240819271907160314031a72161978196713270328491439161978196b37691767285a1948163716321637632753261979176728572837563917265326132803260322130))).map Grid.toRows)
private def box12112_22_gram87_run0 : Option (Grid 12) := box12112_22_gram87_run0Rows.map Grid.ofRows
private theorem box12112_22_gram87_run0_eq : (box12112_22_gram86_left.bind (run row12112Orientation.signs 32 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271a341a7214321439861978196917693659783b26342632163a2539582b372a1728132713264819271a341a721432184904398619781969176907693659783b26342632163a253958270326481408192719071a34184907132408190714361849043104210a3b7619781969176907672859365216370639582b372753240819271907160314031a72161978196713270328491439161978196b37691767285a1948163716321637632753261979176728572837563917265326132803260322130)) = box12112_22_gram87_run0 := by decide +kernel

private def box12112_22_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram87_run0.bind (run row12112Orientation.signs 32 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271a341a7214321439861978196917693659783b26342632163a2539582b372a1728132713264819271a341a721432184904398619781969176907693659783b26342632163a253958270326481408192719071a34184907132408190714361849043104210a3b7619781969176907672859365216370639582b372753240819271))).map Grid.toRows)
private def box12112_22_gram87_run32 : Option (Grid 12) := box12112_22_gram87_run32Rows.map Grid.ofRows
private theorem box12112_22_gram87_run32_eq : (box12112_22_gram87_run0.bind (run row12112Orientation.signs 32 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271a341a7214321439861978196917693659783b26342632163a2539582b372a1728132713264819271a341a721432184904398619781969176907693659783b26342632163a253958270326481408192719071a34184907132408190714361849043104210a3b7619781969176907672859365216370639582b372753240819271)) = box12112_22_gram87_run32 := by decide +kernel

private def box12112_22_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram87_run32.bind (run row12112Orientation.signs 32 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271a341a7214321439861978196917693659783b26342632163a2539582b372a1728132713264819271a341a721432184904398619781969176907693659783b263))).map Grid.toRows)
private def box12112_22_gram87_run64 : Option (Grid 12) := box12112_22_gram87_run64Rows.map Grid.ofRows
private theorem box12112_22_gram87_run64_eq : (box12112_22_gram87_run32.bind (run row12112Orientation.signs 32 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271a341a7214321439861978196917693659783b26342632163a2539582b372a1728132713264819271a341a721432184904398619781969176907693659783b263)) = box12112_22_gram87_run64 := by decide +kernel

private def box12112_22_gram87_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram87_run64.bind (run row12112Orientation.signs 32 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271))).map Grid.toRows)
private def box12112_22_gram87_run96 : Option (Grid 12) := box12112_22_gram87_run96Rows.map Grid.ofRows
private theorem box12112_22_gram87_run96_eq : (box12112_22_gram87_run64.bind (run row12112Orientation.signs 32 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271)) = box12112_22_gram87_run96 := by decide +kernel

private def box12112_22_gram87_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram87_run96.bind (run row12112Orientation.signs 7 0xa27172a4a16464a342a374834263))).map Grid.toRows)
private def box12112_22_gram87_run128 : Option (Grid 12) := box12112_22_gram87_run128Rows.map Grid.ofRows
private theorem box12112_22_gram87_run128_eq : (box12112_22_gram87_run96.bind (run row12112Orientation.signs 7 0xa27172a4a16464a342a374834263)) = box12112_22_gram87_run128 := by decide +kernel

private theorem box12112_22_gram87_run : box12112_22_gram86_left.bind (run row12112Orientation.signs 135 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271a341a7214321439861978196917693659783b26342632163a2539582b372a1728132713264819271a341a721432184904398619781969176907693659783b26342632163a253958270326481408192719071a34184907132408190714361849043104210a3b7619781969176907672859365216370639582b372753240819271907160314031a72161978196713270328491439161978196b37691767285a1948163716321637632753261979176728572837563917265326132803260322130) = box12112_22_gram87_run128 :=
  run_from_eq row12112Orientation.signs 32 103 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271a341a7214321439861978196917693659783b26342632163a2539582b372a1728132713264819271a341a721432184904398619781969176907693659783b26342632163a253958270326481408192719071a34184907132408190714361849043104210a3b7619781969176907672859365216370639582b372753240819271907160314031a72161978196713270328491439161978196b37691767285a1948163716321637632753261979176728572837563917265326132803260322130 box12112_22_gram87_run0_eq (run_from_eq row12112Orientation.signs 32 71 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271a341a7214321439861978196917693659783b26342632163a2539582b372a1728132713264819271a341a721432184904398619781969176907693659783b26342632163a253958270326481408192719071a34184907132408190714361849043104210a3b7619781969176907672859365216370639582b372753240819271 box12112_22_gram87_run32_eq (run_from_eq row12112Orientation.signs 32 39 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271a341a7214321439861978196917693659783b26342632163a2539582b372a1728132713264819271a341a721432184904398619781969176907693659783b263 box12112_22_gram87_run64_eq (run_from_eq row12112Orientation.signs 32 7 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271 box12112_22_gram87_run96_eq (box12112_22_gram87_run128_eq))))

def box12112_22_gram87 : Tree 12 := .close 135 0xa27172a4a16464a342a374834263a653a25343a2a372a342a732a632a3214321421042632163a253a172a732a32143214398a3b761979365978342632163a2539582b372a1727132648140819271a341a7214321439861978196917693659783b26342632163a2539582b372a1728132713264819271a341a721432184904398619781969176907693659783b26342632163a253958270326481408192719071a34184907132408190714361849043104210a3b7619781969176907672859365216370639582b372753240819271907160314031a72161978196713270328491439161978196b37691767285a1948163716321637632753261979176728572837563917265326132803260322130
private theorem box12112_22_gram87_checked : box12112_22_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram86_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram87_run (by decide +kernel)

private def box12112_22_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram86_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram88_run0 : Option (Grid 12) := box12112_22_gram88_run0Rows.map Grid.ofRows
private theorem box12112_22_gram88_run0_eq : (box12112_22_gram86_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram88_run0 := by decide +kernel

private theorem box12112_22_gram88_run : box12112_22_gram86_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram88_run0 :=
  box12112_22_gram88_run0_eq

def box12112_22_gram88 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram88_checked : box12112_22_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram86_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram88_run (by decide +kernel)

def box12112_22_gram86 : Tree 12 := .split 6 0x903192869365768386736532 2 3 (36516919708221) box12112_22_gram87 box12112_22_gram88
private theorem box12112_22_gram86_checked : box12112_22_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram82_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram86_run box12112_22_gram86_left_eq box12112_22_gram86_right_eq box12112_22_gram87_checked box12112_22_gram88_checked

def box12112_22_gram82 : Tree 12 := .split 5 0x9582917292859286a285 3 6 (-40831388204697) box12112_22_gram83 box12112_22_gram86
private theorem box12112_22_gram82_checked : box12112_22_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram80_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram82_run box12112_22_gram82_left_eq box12112_22_gram82_right_eq box12112_22_gram83_checked box12112_22_gram86_checked

def box12112_22_gram80 : Tree 12 := .split 0 0x0 2 8 (-179472470165281) box12112_22_gram81 box12112_22_gram82
private theorem box12112_22_gram80_checked : box12112_22_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram79_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram80_run box12112_22_gram80_left_eq box12112_22_gram80_right_eq box12112_22_gram81_checked box12112_22_gram82_checked

private def box12112_22_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram79_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram89_run0 : Option (Grid 12) := box12112_22_gram89_run0Rows.map Grid.ofRows
private theorem box12112_22_gram89_run0_eq : (box12112_22_gram79_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram89_run0 := by decide +kernel

private theorem box12112_22_gram89_run : box12112_22_gram79_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram89_run0 :=
  box12112_22_gram89_run0_eq

def box12112_22_gram89 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram89_checked : box12112_22_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram79_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram89_run (by decide +kernel)

def box12112_22_gram79 : Tree 12 := .split 4 0x6172768372636130 2 3 (47537869011344) box12112_22_gram80 box12112_22_gram89
private theorem box12112_22_gram79_checked : box12112_22_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram77_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram79_run box12112_22_gram79_left_eq box12112_22_gram79_right_eq box12112_22_gram80_checked box12112_22_gram89_checked

def box12112_22_gram77 : Tree 12 := .split 4 0x2130328572838632 3 6 (-52682235074837) box12112_22_gram78 box12112_22_gram79
theorem box12112_22_gram77_checked : box12112_22_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram77_run box12112_22_gram77_left_eq box12112_22_gram77_right_eq box12112_22_gram78_checked box12112_22_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
