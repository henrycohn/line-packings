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
private def box12112_23_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram76_left.bind (run row12112Orientation.signs 4 0x2130328572838632))).map Grid.toRows)
private def box12112_23_gram77_run0 : Option (Grid 12) := box12112_23_gram77_run0Rows.map Grid.ofRows
private theorem box12112_23_gram77_run0_eq : (box12112_23_gram76_left.bind (run row12112Orientation.signs 4 0x2130328572838632)) = box12112_23_gram77_run0 := by decide +kernel

private theorem box12112_23_gram77_run : box12112_23_gram76_left.bind (run row12112Orientation.signs 4 0x2130328572838632) = box12112_23_gram77_run0 :=
  box12112_23_gram77_run0_eq

private def box12112_23_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram77_run0 0 0 3 6 (-52174765499981) false).map Grid.toRows)
private def box12112_23_gram77_left : Option (Grid 12) := box12112_23_gram77_leftRows.map Grid.ofRows
private theorem box12112_23_gram77_left_eq : splitChild? row12112Orientation.signs box12112_23_gram77_run0 0 0 3 6 (-52174765499981) false = box12112_23_gram77_left := by decide +kernel

private def box12112_23_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram77_run0 0 0 3 6 (-52174765499981) true).map Grid.toRows)
private def box12112_23_gram77_right : Option (Grid 12) := box12112_23_gram77_rightRows.map Grid.ofRows
private theorem box12112_23_gram77_right_eq : splitChild? row12112Orientation.signs box12112_23_gram77_run0 0 0 3 6 (-52174765499981) true = box12112_23_gram77_right := by decide +kernel

private def box12112_23_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram77_left.bind (run row12112Orientation.signs 32 0x6193936261329271326163212130321061979176926371632163763261322130321063987298619793869276768386737263216363986197917261729362613072982197927692857683867372638632))).map Grid.toRows)
private def box12112_23_gram78_run0 : Option (Grid 12) := box12112_23_gram78_run0Rows.map Grid.ofRows
private theorem box12112_23_gram78_run0_eq : (box12112_23_gram77_left.bind (run row12112Orientation.signs 32 0x6193936261329271326163212130321061979176926371632163763261322130321063987298619793869276768386737263216363986197917261729362613072982197927692857683867372638632)) = box12112_23_gram78_run0 := by decide +kernel

private def box12112_23_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram78_run0.bind (run row12112Orientation.signs 8 0x61939362613292713261632121303210))).map Grid.toRows)
private def box12112_23_gram78_run32 : Option (Grid 12) := box12112_23_gram78_run32Rows.map Grid.ofRows
private theorem box12112_23_gram78_run32_eq : (box12112_23_gram78_run0.bind (run row12112Orientation.signs 8 0x61939362613292713261632121303210)) = box12112_23_gram78_run32 := by decide +kernel

private theorem box12112_23_gram78_run : box12112_23_gram77_left.bind (run row12112Orientation.signs 40 0x6193936261329271326163212130321061979176926371632163763261322130321063987298619793869276768386737263216363986197917261729362613072982197927692857683867372638632) = box12112_23_gram78_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x6193936261329271326163212130321061979176926371632163763261322130321063987298619793869276768386737263216363986197917261729362613072982197927692857683867372638632 box12112_23_gram78_run0_eq (box12112_23_gram78_run32_eq)

def box12112_23_gram78 : Tree 12 := .close 40 0x6193936261329271326163212130321061979176926371632163763261322130321063987298619793869276768386737263216363986197917261729362613072982197927692857683867372638632
private theorem box12112_23_gram78_checked : box12112_23_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram77_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram78_run (by decide +kernel)

private def box12112_23_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram77_right.bind (run row12112Orientation.signs 4 0x6172768372636130))).map Grid.toRows)
private def box12112_23_gram79_run0 : Option (Grid 12) := box12112_23_gram79_run0Rows.map Grid.ofRows
private theorem box12112_23_gram79_run0_eq : (box12112_23_gram77_right.bind (run row12112Orientation.signs 4 0x6172768372636130)) = box12112_23_gram79_run0 := by decide +kernel

private theorem box12112_23_gram79_run : box12112_23_gram77_right.bind (run row12112Orientation.signs 4 0x6172768372636130) = box12112_23_gram79_run0 :=
  box12112_23_gram79_run0_eq

private def box12112_23_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram79_run0 0 0 2 3 (47899186237441) false).map Grid.toRows)
private def box12112_23_gram79_left : Option (Grid 12) := box12112_23_gram79_leftRows.map Grid.ofRows
private theorem box12112_23_gram79_left_eq : splitChild? row12112Orientation.signs box12112_23_gram79_run0 0 0 2 3 (47899186237441) false = box12112_23_gram79_left := by decide +kernel

private def box12112_23_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram79_run0 0 0 2 3 (47899186237441) true).map Grid.toRows)
private def box12112_23_gram79_right : Option (Grid 12) := box12112_23_gram79_rightRows.map Grid.ofRows
private theorem box12112_23_gram79_right_eq : splitChild? row12112Orientation.signs box12112_23_gram79_run0 0 0 2 3 (47899186237441) true = box12112_23_gram79_right := by decide +kernel

private def box12112_23_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram79_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_23_gram80_run0 : Option (Grid 12) := box12112_23_gram80_run0Rows.map Grid.ofRows
private theorem box12112_23_gram80_run0_eq : (box12112_23_gram79_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_23_gram80_run0 := by decide +kernel

private theorem box12112_23_gram80_run : box12112_23_gram79_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_23_gram80_run0 :=
  box12112_23_gram80_run0_eq

private def box12112_23_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram80_run0 0 0 2 8 (-178805607382067) false).map Grid.toRows)
private def box12112_23_gram80_left : Option (Grid 12) := box12112_23_gram80_leftRows.map Grid.ofRows
private theorem box12112_23_gram80_left_eq : splitChild? row12112Orientation.signs box12112_23_gram80_run0 0 0 2 8 (-178805607382067) false = box12112_23_gram80_left := by decide +kernel

private def box12112_23_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram80_run0 0 0 2 8 (-178805607382067) true).map Grid.toRows)
private def box12112_23_gram80_right : Option (Grid 12) := box12112_23_gram80_rightRows.map Grid.ofRows
private theorem box12112_23_gram80_right_eq : splitChild? row12112Orientation.signs box12112_23_gram80_run0 0 0 2 8 (-178805607382067) true = box12112_23_gram80_right := by decide +kernel

private def box12112_23_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram80_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram81_run0 : Option (Grid 12) := box12112_23_gram81_run0Rows.map Grid.ofRows
private theorem box12112_23_gram81_run0_eq : (box12112_23_gram80_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram81_run0 := by decide +kernel

private theorem box12112_23_gram81_run : box12112_23_gram80_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram81_run0 :=
  box12112_23_gram81_run0_eq

def box12112_23_gram81 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram81_checked : box12112_23_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram80_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram81_run (by decide +kernel)

private def box12112_23_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram80_right.bind (run row12112Orientation.signs 5 0x958291729286a2859285))).map Grid.toRows)
private def box12112_23_gram82_run0 : Option (Grid 12) := box12112_23_gram82_run0Rows.map Grid.ofRows
private theorem box12112_23_gram82_run0_eq : (box12112_23_gram80_right.bind (run row12112Orientation.signs 5 0x958291729286a2859285)) = box12112_23_gram82_run0 := by decide +kernel

private theorem box12112_23_gram82_run : box12112_23_gram80_right.bind (run row12112Orientation.signs 5 0x958291729286a2859285) = box12112_23_gram82_run0 :=
  box12112_23_gram82_run0_eq

private def box12112_23_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram82_run0 0 0 3 6 (-40338589158086) false).map Grid.toRows)
private def box12112_23_gram82_left : Option (Grid 12) := box12112_23_gram82_leftRows.map Grid.ofRows
private theorem box12112_23_gram82_left_eq : splitChild? row12112Orientation.signs box12112_23_gram82_run0 0 0 3 6 (-40338589158086) false = box12112_23_gram82_left := by decide +kernel

private def box12112_23_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram82_run0 0 0 3 6 (-40338589158086) true).map Grid.toRows)
private def box12112_23_gram82_right : Option (Grid 12) := box12112_23_gram82_rightRows.map Grid.ofRows
private theorem box12112_23_gram82_right_eq : splitChild? row12112Orientation.signs box12112_23_gram82_run0 0 0 3 6 (-40338589158086) true = box12112_23_gram82_right := by decide +kernel

private def box12112_23_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram82_left.bind (run row12112Orientation.signs 8 0xa1949172b37692767683867372638632))).map Grid.toRows)
private def box12112_23_gram83_run0 : Option (Grid 12) := box12112_23_gram83_run0Rows.map Grid.ofRows
private theorem box12112_23_gram83_run0_eq : (box12112_23_gram82_left.bind (run row12112Orientation.signs 8 0xa1949172b37692767683867372638632)) = box12112_23_gram83_run0 := by decide +kernel

private theorem box12112_23_gram83_run : box12112_23_gram82_left.bind (run row12112Orientation.signs 8 0xa1949172b37692767683867372638632) = box12112_23_gram83_run0 :=
  box12112_23_gram83_run0_eq

private def box12112_23_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram83_run0 0 0 2 3 (36970504869951) false).map Grid.toRows)
private def box12112_23_gram83_left : Option (Grid 12) := box12112_23_gram83_leftRows.map Grid.ofRows
private theorem box12112_23_gram83_left_eq : splitChild? row12112Orientation.signs box12112_23_gram83_run0 0 0 2 3 (36970504869951) false = box12112_23_gram83_left := by decide +kernel

private def box12112_23_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram83_run0 0 0 2 3 (36970504869951) true).map Grid.toRows)
private def box12112_23_gram83_right : Option (Grid 12) := box12112_23_gram83_rightRows.map Grid.ofRows
private theorem box12112_23_gram83_right_eq : splitChild? row12112Orientation.signs box12112_23_gram83_run0 0 0 2 3 (36970504869951) true = box12112_23_gram83_right := by decide +kernel

private def box12112_23_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram83_left.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a342a7324361a3213210649861975396a19472634263a1632163a653a2539582a3727691649192719761a721a3218490439861979276726391632163a253a1327132769140819071976193614361a34164314231849064804398a3b761978196907691632163b372a17271328491708140819071976143616031a72161978196917693659783b263716321639582b3729062703284914391927197616197917693657283b2638163958265328132713261328032603292712130))).map Grid.toRows)
private def box12112_23_gram84_run0 : Option (Grid 12) := box12112_23_gram84_run0Rows.map Grid.ofRows
private theorem box12112_23_gram84_run0_eq : (box12112_23_gram83_left.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a342a7324361a3213210649861975396a19472634263a1632163a653a2539582a3727691649192719761a721a3218490439861979276726391632163a253a1327132769140819071976193614361a34164314231849064804398a3b761978196907691632163b372a17271328491708140819071976143616031a72161978196917693659783b263716321639582b3729062703284914391927197616197917693657283b2638163958265328132713261328032603292712130)) = box12112_23_gram84_run0 := by decide +kernel

private def box12112_23_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram84_run0.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a342a7324361a3213210649861975396a19472634263a1632163a653a2539582a3727691649192719761a721a3218490439861979276726391632163a253a1327132769140819071976193614361a34164314231849064804398a3b761978196907691632163b372a17271328491708140819071976143616031))).map Grid.toRows)
private def box12112_23_gram84_run32 : Option (Grid 12) := box12112_23_gram84_run32Rows.map Grid.ofRows
private theorem box12112_23_gram84_run32_eq : (box12112_23_gram84_run0.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a342a7324361a3213210649861975396a19472634263a1632163a653a2539582a3727691649192719761a721a3218490439861979276726391632163a253a1327132769140819071976193614361a34164314231849064804398a3b761978196907691632163b372a17271328491708140819071976143616031)) = box12112_23_gram84_run32 := by decide +kernel

private def box12112_23_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram84_run32.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a342a7324361a3213210649861975396a19472634263a1632163a653a2539582a3727691649192719761a721a321849043986197927672639163))).map Grid.toRows)
private def box12112_23_gram84_run64 : Option (Grid 12) := box12112_23_gram84_run64Rows.map Grid.ofRows
private theorem box12112_23_gram84_run64_eq : (box12112_23_gram84_run32.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a342a7324361a3213210649861975396a19472634263a1632163a653a2539582a3727691649192719761a721a321849043986197927672639163)) = box12112_23_gram84_run64 := by decide +kernel

private def box12112_23_gram84_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram84_run64.bind (run row12112Orientation.signs 1 0xa253))).map Grid.toRows)
private def box12112_23_gram84_run96 : Option (Grid 12) := box12112_23_gram84_run96Rows.map Grid.ofRows
private theorem box12112_23_gram84_run96_eq : (box12112_23_gram84_run64.bind (run row12112Orientation.signs 1 0xa253)) = box12112_23_gram84_run96 := by decide +kernel

private theorem box12112_23_gram84_run : box12112_23_gram83_left.bind (run row12112Orientation.signs 97 0xa253a24343a2a372a342a7324361a3213210649861975396a19472634263a1632163a653a2539582a3727691649192719761a721a3218490439861979276726391632163a253a1327132769140819071976193614361a34164314231849064804398a3b761978196907691632163b372a17271328491708140819071976143616031a72161978196917693659783b263716321639582b3729062703284914391927197616197917693657283b2638163958265328132713261328032603292712130) = box12112_23_gram84_run96 :=
  run_from_eq row12112Orientation.signs 32 65 0xa253a24343a2a372a342a7324361a3213210649861975396a19472634263a1632163a653a2539582a3727691649192719761a721a3218490439861979276726391632163a253a1327132769140819071976193614361a34164314231849064804398a3b761978196907691632163b372a17271328491708140819071976143616031a72161978196917693659783b263716321639582b3729062703284914391927197616197917693657283b2638163958265328132713261328032603292712130 box12112_23_gram84_run0_eq (run_from_eq row12112Orientation.signs 32 33 0xa253a24343a2a372a342a7324361a3213210649861975396a19472634263a1632163a653a2539582a3727691649192719761a721a3218490439861979276726391632163a253a1327132769140819071976193614361a34164314231849064804398a3b761978196907691632163b372a17271328491708140819071976143616031 box12112_23_gram84_run32_eq (run_from_eq row12112Orientation.signs 32 1 0xa253a24343a2a372a342a7324361a3213210649861975396a19472634263a1632163a653a2539582a3727691649192719761a721a321849043986197927672639163 box12112_23_gram84_run64_eq (box12112_23_gram84_run96_eq)))

def box12112_23_gram84 : Tree 12 := .close 97 0xa253a24343a2a372a342a7324361a3213210649861975396a19472634263a1632163a653a2539582a3727691649192719761a721a3218490439861979276726391632163a253a1327132769140819071976193614361a34164314231849064804398a3b761978196907691632163b372a17271328491708140819071976143616031a72161978196917693659783b263716321639582b3729062703284914391927197616197917693657283b2638163958265328132713261328032603292712130
private theorem box12112_23_gram84_checked : box12112_23_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram83_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram84_run (by decide +kernel)

private def box12112_23_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram83_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram85_run0 : Option (Grid 12) := box12112_23_gram85_run0Rows.map Grid.ofRows
private theorem box12112_23_gram85_run0_eq : (box12112_23_gram83_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram85_run0 := by decide +kernel

private theorem box12112_23_gram85_run : box12112_23_gram83_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram85_run0 :=
  box12112_23_gram85_run0_eq

def box12112_23_gram85 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram85_checked : box12112_23_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram83_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram85_run (by decide +kernel)

def box12112_23_gram83 : Tree 12 := .split 8 0xa1949172b37692767683867372638632 2 3 (36970504869951) box12112_23_gram84 box12112_23_gram85
private theorem box12112_23_gram83_checked : box12112_23_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram82_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram83_run box12112_23_gram83_left_eq box12112_23_gram83_right_eq box12112_23_gram84_checked box12112_23_gram85_checked

private def box12112_23_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram82_right.bind (run row12112Orientation.signs 6 0x903192869365768386736532))).map Grid.toRows)
private def box12112_23_gram86_run0 : Option (Grid 12) := box12112_23_gram86_run0Rows.map Grid.ofRows
private theorem box12112_23_gram86_run0_eq : (box12112_23_gram82_right.bind (run row12112Orientation.signs 6 0x903192869365768386736532)) = box12112_23_gram86_run0 := by decide +kernel

private theorem box12112_23_gram86_run : box12112_23_gram82_right.bind (run row12112Orientation.signs 6 0x903192869365768386736532) = box12112_23_gram86_run0 :=
  box12112_23_gram86_run0_eq

private def box12112_23_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram86_run0 0 0 2 3 (36970504869951) false).map Grid.toRows)
private def box12112_23_gram86_left : Option (Grid 12) := box12112_23_gram86_leftRows.map Grid.ofRows
private theorem box12112_23_gram86_left_eq : splitChild? row12112Orientation.signs box12112_23_gram86_run0 0 0 2 3 (36970504869951) false = box12112_23_gram86_left := by decide +kernel

private def box12112_23_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram86_run0 0 0 2 3 (36970504869951) true).map Grid.toRows)
private def box12112_23_gram86_right : Option (Grid 12) := box12112_23_gram86_rightRows.map Grid.ofRows
private theorem box12112_23_gram86_right_eq : splitChild? row12112Orientation.signs box12112_23_gram86_run0 0 0 2 3 (36970504869951) true = box12112_23_gram86_right := by decide +kernel

private def box12112_23_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram86_left.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b761978196917690769365426321637063a2539582b372a172408192719071a3416031a7214321849064806197819691769076978342637063a2538132713240819071a3416031432164804398a3b79365b2634263216395824361849043107132703264814081927184904210619781969176907672854081907160314031a72175328132713270328491439161978196b376b27691767285a1948163716321637063b37276327532619791767285728375639172653271326132803260322130))).map Grid.toRows)
private def box12112_23_gram87_run0 : Option (Grid 12) := box12112_23_gram87_run0Rows.map Grid.ofRows
private theorem box12112_23_gram87_run0_eq : (box12112_23_gram86_left.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b761978196917690769365426321637063a2539582b372a172408192719071a3416031a7214321849064806197819691769076978342637063a2538132713240819071a3416031432164804398a3b79365b2634263216395824361849043107132703264814081927184904210619781969176907672854081907160314031a72175328132713270328491439161978196b376b27691767285a1948163716321637063b37276327532619791767285728375639172653271326132803260322130)) = box12112_23_gram87_run0 := by decide +kernel

private def box12112_23_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram87_run0.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b761978196917690769365426321637063a2539582b372a172408192719071a3416031a7214321849064806197819691769076978342637063a2538132713240819071a3416031432164804398a3b79365b2634263216395824361849043107132703264814081927184904210619781969176907672854081907160314031a721))).map Grid.toRows)
private def box12112_23_gram87_run32 : Option (Grid 12) := box12112_23_gram87_run32Rows.map Grid.ofRows
private theorem box12112_23_gram87_run32_eq : (box12112_23_gram87_run0.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b761978196917690769365426321637063a2539582b372a172408192719071a3416031a7214321849064806197819691769076978342637063a2538132713240819071a3416031432164804398a3b79365b2634263216395824361849043107132703264814081927184904210619781969176907672854081907160314031a721)) = box12112_23_gram87_run32 := by decide +kernel

private def box12112_23_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram87_run32.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b761978196917690769365426321637063a2539582b372a172408192719071a3416031a7214321849064806197819691769076978342637063a253813271324081))).map Grid.toRows)
private def box12112_23_gram87_run64 : Option (Grid 12) := box12112_23_gram87_run64Rows.map Grid.ofRows
private theorem box12112_23_gram87_run64_eq : (box12112_23_gram87_run32.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b761978196917690769365426321637063a2539582b372a172408192719071a3416031a7214321849064806197819691769076978342637063a253813271324081)) = box12112_23_gram87_run64 := by decide +kernel

private def box12112_23_gram87_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram87_run64.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b7))).map Grid.toRows)
private def box12112_23_gram87_run96 : Option (Grid 12) := box12112_23_gram87_run96Rows.map Grid.ofRows
private theorem box12112_23_gram87_run96_eq : (box12112_23_gram87_run64.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b7)) = box12112_23_gram87_run96 := by decide +kernel

private def box12112_23_gram87_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram87_run96.bind (run row12112Orientation.signs 12 0xa253a24343a2a372a742a3427432432174ba72a442a37483))).map Grid.toRows)
private def box12112_23_gram87_run128 : Option (Grid 12) := box12112_23_gram87_run128Rows.map Grid.ofRows
private theorem box12112_23_gram87_run128_eq : (box12112_23_gram87_run96.bind (run row12112Orientation.signs 12 0xa253a24343a2a372a742a3427432432174ba72a442a37483)) = box12112_23_gram87_run128 := by decide +kernel

private theorem box12112_23_gram87_run : box12112_23_gram86_left.bind (run row12112Orientation.signs 140 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b761978196917690769365426321637063a2539582b372a172408192719071a3416031a7214321849064806197819691769076978342637063a2538132713240819071a3416031432164804398a3b79365b2634263216395824361849043107132703264814081927184904210619781969176907672854081907160314031a72175328132713270328491439161978196b376b27691767285a1948163716321637063b37276327532619791767285728375639172653271326132803260322130) = box12112_23_gram87_run128 :=
  run_from_eq row12112Orientation.signs 32 108 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b761978196917690769365426321637063a2539582b372a172408192719071a3416031a7214321849064806197819691769076978342637063a2538132713240819071a3416031432164804398a3b79365b2634263216395824361849043107132703264814081927184904210619781969176907672854081907160314031a72175328132713270328491439161978196b376b27691767285a1948163716321637063b37276327532619791767285728375639172653271326132803260322130 box12112_23_gram87_run0_eq (run_from_eq row12112Orientation.signs 32 76 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b761978196917690769365426321637063a2539582b372a172408192719071a3416031a7214321849064806197819691769076978342637063a2538132713240819071a3416031432164804398a3b79365b2634263216395824361849043107132703264814081927184904210619781969176907672854081907160314031a721 box12112_23_gram87_run32_eq (run_from_eq row12112Orientation.signs 32 44 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b761978196917690769365426321637063a2539582b372a172408192719071a3416031a7214321849064806197819691769076978342637063a253813271324081 box12112_23_gram87_run64_eq (run_from_eq row12112Orientation.signs 32 12 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b7 box12112_23_gram87_run96_eq (box12112_23_gram87_run128_eq))))

def box12112_23_gram87 : Tree 12 := .close 140 0xa253a24343a2a372a742a3427432432174ba72a442a374834263a25343a2a372a342a732b432a321432184904263a253a172a3214321648042109076978342632163a253a17240819071a341a7214321849064804398a3b761978196917690769365426321637063a2539582b372a172408192719071a3416031a7214321849064806197819691769076978342637063a2538132713240819071a3416031432164804398a3b79365b2634263216395824361849043107132703264814081927184904210619781969176907672854081907160314031a72175328132713270328491439161978196b376b27691767285a1948163716321637063b37276327532619791767285728375639172653271326132803260322130
private theorem box12112_23_gram87_checked : box12112_23_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram86_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram87_run (by decide +kernel)

private def box12112_23_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram86_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram88_run0 : Option (Grid 12) := box12112_23_gram88_run0Rows.map Grid.ofRows
private theorem box12112_23_gram88_run0_eq : (box12112_23_gram86_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram88_run0 := by decide +kernel

private theorem box12112_23_gram88_run : box12112_23_gram86_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram88_run0 :=
  box12112_23_gram88_run0_eq

def box12112_23_gram88 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram88_checked : box12112_23_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram86_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram88_run (by decide +kernel)

def box12112_23_gram86 : Tree 12 := .split 6 0x903192869365768386736532 2 3 (36970504869951) box12112_23_gram87 box12112_23_gram88
private theorem box12112_23_gram86_checked : box12112_23_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram82_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram86_run box12112_23_gram86_left_eq box12112_23_gram86_right_eq box12112_23_gram87_checked box12112_23_gram88_checked

def box12112_23_gram82 : Tree 12 := .split 5 0x958291729286a2859285 3 6 (-40338589158086) box12112_23_gram83 box12112_23_gram86
private theorem box12112_23_gram82_checked : box12112_23_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram80_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram82_run box12112_23_gram82_left_eq box12112_23_gram82_right_eq box12112_23_gram83_checked box12112_23_gram86_checked

def box12112_23_gram80 : Tree 12 := .split 1 0x7283 2 8 (-178805607382067) box12112_23_gram81 box12112_23_gram82
private theorem box12112_23_gram80_checked : box12112_23_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram79_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram80_run box12112_23_gram80_left_eq box12112_23_gram80_right_eq box12112_23_gram81_checked box12112_23_gram82_checked

private def box12112_23_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram79_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram89_run0 : Option (Grid 12) := box12112_23_gram89_run0Rows.map Grid.ofRows
private theorem box12112_23_gram89_run0_eq : (box12112_23_gram79_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram89_run0 := by decide +kernel

private theorem box12112_23_gram89_run : box12112_23_gram79_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram89_run0 :=
  box12112_23_gram89_run0_eq

def box12112_23_gram89 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram89_checked : box12112_23_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram79_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram89_run (by decide +kernel)

def box12112_23_gram79 : Tree 12 := .split 4 0x6172768372636130 2 3 (47899186237441) box12112_23_gram80 box12112_23_gram89
private theorem box12112_23_gram79_checked : box12112_23_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram77_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram79_run box12112_23_gram79_left_eq box12112_23_gram79_right_eq box12112_23_gram80_checked box12112_23_gram89_checked

def box12112_23_gram77 : Tree 12 := .split 4 0x2130328572838632 3 6 (-52174765499981) box12112_23_gram78 box12112_23_gram79
theorem box12112_23_gram77_checked : box12112_23_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram77_run box12112_23_gram77_left_eq box12112_23_gram77_right_eq box12112_23_gram78_checked box12112_23_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
