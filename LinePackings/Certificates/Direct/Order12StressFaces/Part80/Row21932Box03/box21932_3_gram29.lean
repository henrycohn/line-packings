module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box03.Bounds

/-! # Gram checks for row 21932 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram17_right.bind (run row21932Orientation.signs 13 0x2130321080327032827173215021213032102130321021303210))).map Grid.toRows)
private def box21932_3_gram29_run0 : Option (Grid 12) := box21932_3_gram29_run0Rows.map Grid.ofRows
private theorem box21932_3_gram29_run0_eq : (box21932_3_gram17_right.bind (run row21932Orientation.signs 13 0x2130321080327032827173215021213032102130321021303210)) = box21932_3_gram29_run0 := by decide +kernel

private theorem box21932_3_gram29_run : box21932_3_gram17_right.bind (run row21932Orientation.signs 13 0x2130321080327032827173215021213032102130321021303210) = box21932_3_gram29_run0 :=
  box21932_3_gram29_run0_eq

private def box21932_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram29_run0 0 0 2 4 (-83294812829021) false).map Grid.toRows)
private def box21932_3_gram29_left : Option (Grid 12) := box21932_3_gram29_leftRows.map Grid.ofRows
private theorem box21932_3_gram29_left_eq : splitChild? row21932Orientation.signs box21932_3_gram29_run0 0 0 2 4 (-83294812829021) false = box21932_3_gram29_left := by decide +kernel

private def box21932_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram29_run0 0 0 2 4 (-83294812829021) true).map Grid.toRows)
private def box21932_3_gram29_right : Option (Grid 12) := box21932_3_gram29_rightRows.map Grid.ofRows
private theorem box21932_3_gram29_right_eq : splitChild? row21932Orientation.signs box21932_3_gram29_run0 0 0 2 4 (-83294812829021) true = box21932_3_gram29_right := by decide +kernel

private def box21932_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram29_left.bind (run row21932Orientation.signs 3 0x543243214372))).map Grid.toRows)
private def box21932_3_gram30_run0 : Option (Grid 12) := box21932_3_gram30_run0Rows.map Grid.ofRows
private theorem box21932_3_gram30_run0_eq : (box21932_3_gram29_left.bind (run row21932Orientation.signs 3 0x543243214372)) = box21932_3_gram30_run0 := by decide +kernel

private theorem box21932_3_gram30_run : box21932_3_gram29_left.bind (run row21932Orientation.signs 3 0x543243214372) = box21932_3_gram30_run0 :=
  box21932_3_gram30_run0_eq

private def box21932_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram30_run0 0 0 2 4 (-94372570774417) false).map Grid.toRows)
private def box21932_3_gram30_left : Option (Grid 12) := box21932_3_gram30_leftRows.map Grid.ofRows
private theorem box21932_3_gram30_left_eq : splitChild? row21932Orientation.signs box21932_3_gram30_run0 0 0 2 4 (-94372570774417) false = box21932_3_gram30_left := by decide +kernel

private def box21932_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram30_run0 0 0 2 4 (-94372570774417) true).map Grid.toRows)
private def box21932_3_gram30_right : Option (Grid 12) := box21932_3_gram30_rightRows.map Grid.ofRows
private theorem box21932_3_gram30_right_eq : splitChild? row21932Orientation.signs box21932_3_gram30_run0 0 0 2 4 (-94372570774417) true = box21932_3_gram30_right := by decide +kernel

private def box21932_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram30_left.bind (run row21932Orientation.signs 21 0x6190a960a0868693987186719760a674a27497649163a74386726372617260727642a342704240314321))).map Grid.toRows)
private def box21932_3_gram31_run0 : Option (Grid 12) := box21932_3_gram31_run0Rows.map Grid.ofRows
private theorem box21932_3_gram31_run0_eq : (box21932_3_gram30_left.bind (run row21932Orientation.signs 21 0x6190a960a0868693987186719760a674a27497649163a74386726372617260727642a342704240314321)) = box21932_3_gram31_run0 := by decide +kernel

private theorem box21932_3_gram31_run : box21932_3_gram30_left.bind (run row21932Orientation.signs 21 0x6190a960a0868693987186719760a674a27497649163a74386726372617260727642a342704240314321) = box21932_3_gram31_run0 :=
  box21932_3_gram31_run0_eq

private def box21932_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram31_run0 0 0 1 2 (89190110825449) false).map Grid.toRows)
private def box21932_3_gram31_left : Option (Grid 12) := box21932_3_gram31_leftRows.map Grid.ofRows
private theorem box21932_3_gram31_left_eq : splitChild? row21932Orientation.signs box21932_3_gram31_run0 0 0 1 2 (89190110825449) false = box21932_3_gram31_left := by decide +kernel

private def box21932_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram31_run0 0 0 1 2 (89190110825449) true).map Grid.toRows)
private def box21932_3_gram31_right : Option (Grid 12) := box21932_3_gram31_rightRows.map Grid.ofRows
private theorem box21932_3_gram31_right_eq : splitChild? row21932Orientation.signs box21932_3_gram31_run0 0 0 1 2 (89190110825449) true = box21932_3_gram31_right := by decide +kernel

private def box21932_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram31_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a0549573a753a5329781976195baa5b9a9b5a574a274716495739163a743a24363726172a342734271426142a53275324031542173215321432150213210))).map Grid.toRows)
private def box21932_3_gram32_run0 : Option (Grid 12) := box21932_3_gram32_run0Rows.map Grid.ofRows
private theorem box21932_3_gram32_run0_eq : (box21932_3_gram31_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a0549573a753a5329781976195baa5b9a9b5a574a274716495739163a743a24363726172a342734271426142a53275324031542173215321432150213210)) = box21932_3_gram32_run0 := by decide +kernel

private def box21932_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram32_run0.bind (run row21932Orientation.signs 2 0xa096a9b5))).map Grid.toRows)
private def box21932_3_gram32_run32 : Option (Grid 12) := box21932_3_gram32_run32Rows.map Grid.ofRows
private theorem box21932_3_gram32_run32_eq : (box21932_3_gram32_run0.bind (run row21932Orientation.signs 2 0xa096a9b5)) = box21932_3_gram32_run32 := by decide +kernel

private theorem box21932_3_gram32_run : box21932_3_gram31_left.bind (run row21932Orientation.signs 34 0xa096a9b5a674a0549573a753a5329781976195baa5b9a9b5a574a274716495739163a743a24363726172a342734271426142a53275324031542173215321432150213210) = box21932_3_gram32_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0xa096a9b5a674a0549573a753a5329781976195baa5b9a9b5a574a274716495739163a743a24363726172a342734271426142a53275324031542173215321432150213210 box21932_3_gram32_run0_eq (box21932_3_gram32_run32_eq)

def box21932_3_gram32 : Tree 12 := .close 34 0xa096a9b5a674a0549573a753a5329781976195baa5b9a9b5a574a274716495739163a743a24363726172a342734271426142a53275324031542173215321432150213210
private theorem box21932_3_gram32_checked : box21932_3_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box21932_3_gram32_run (by decide +kernel)

private def box21932_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram31_right.bind (run row21932Orientation.signs 19 0x53baa5b9b3a9a396a9b5a674a5739573a75363729762a3427532732153214321213092103210))).map Grid.toRows)
private def box21932_3_gram33_run0 : Option (Grid 12) := box21932_3_gram33_run0Rows.map Grid.ofRows
private theorem box21932_3_gram33_run0_eq : (box21932_3_gram31_right.bind (run row21932Orientation.signs 19 0x53baa5b9b3a9a396a9b5a674a5739573a75363729762a3427532732153214321213092103210)) = box21932_3_gram33_run0 := by decide +kernel

private theorem box21932_3_gram33_run : box21932_3_gram31_right.bind (run row21932Orientation.signs 19 0x53baa5b9b3a9a396a9b5a674a5739573a75363729762a3427532732153214321213092103210) = box21932_3_gram33_run0 :=
  box21932_3_gram33_run0_eq

def box21932_3_gram33 : Tree 12 := .close 19 0x53baa5b9b3a9a396a9b5a674a5739573a75363729762a3427532732153214321213092103210
private theorem box21932_3_gram33_checked : box21932_3_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box21932_3_gram33_run (by decide +kernel)

def box21932_3_gram31 : Tree 12 := .split 21 0x6190a960a0868693987186719760a674a27497649163a74386726372617260727642a342704240314321 1 2 (89190110825449) box21932_3_gram32 box21932_3_gram33
private theorem box21932_3_gram31_checked : box21932_3_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box21932_3_gram31_run box21932_3_gram31_left_eq box21932_3_gram31_right_eq box21932_3_gram32_checked box21932_3_gram33_checked

private def box21932_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram30_right.bind (run row21932Orientation.signs 25 0xa9609460a086869381328032987186718271405154219760a27497649163a743867263726172607276427142614270425432))).map Grid.toRows)
private def box21932_3_gram34_run0 : Option (Grid 12) := box21932_3_gram34_run0Rows.map Grid.ofRows
private theorem box21932_3_gram34_run0_eq : (box21932_3_gram30_right.bind (run row21932Orientation.signs 25 0xa9609460a086869381328032987186718271405154219760a27497649163a743867263726172607276427142614270425432)) = box21932_3_gram34_run0 := by decide +kernel

private theorem box21932_3_gram34_run : box21932_3_gram30_right.bind (run row21932Orientation.signs 25 0xa9609460a086869381328032987186718271405154219760a27497649163a743867263726172607276427142614270425432) = box21932_3_gram34_run0 :=
  box21932_3_gram34_run0_eq

private def box21932_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram34_run0 0 0 1 2 (89190110825449) false).map Grid.toRows)
private def box21932_3_gram34_left : Option (Grid 12) := box21932_3_gram34_leftRows.map Grid.ofRows
private theorem box21932_3_gram34_left_eq : splitChild? row21932Orientation.signs box21932_3_gram34_run0 0 0 1 2 (89190110825449) false = box21932_3_gram34_left := by decide +kernel

private def box21932_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram34_run0 0 0 1 2 (89190110825449) true).map Grid.toRows)
private def box21932_3_gram34_right : Option (Grid 12) := box21932_3_gram34_rightRows.map Grid.ofRows
private theorem box21932_3_gram34_right_eq : splitChild? row21932Orientation.signs box21932_3_gram34_run0 0 0 1 2 (89190110825449) true = box21932_3_gram34_right := by decide +kernel

private def box21932_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram34_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a75395baa5b9a587a9b59543a53285327532957182719761a9609460a086a674a27471648693a743a24391436372a3427342614275328132803282714051542173215321432150213210))).map Grid.toRows)
private def box21932_3_gram35_run0 : Option (Grid 12) := box21932_3_gram35_run0Rows.map Grid.ofRows
private theorem box21932_3_gram35_run0_eq : (box21932_3_gram34_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a75395baa5b9a587a9b59543a53285327532957182719761a9609460a086a674a27471648693a743a24391436372a3427342614275328132803282714051542173215321432150213210)) = box21932_3_gram35_run0 := by decide +kernel

private def box21932_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram35_run0.bind (run row21932Orientation.signs 9 0xa096a9b5a674a054a75395baa5b9a587a9b5))).map Grid.toRows)
private def box21932_3_gram35_run32 : Option (Grid 12) := box21932_3_gram35_run32Rows.map Grid.ofRows
private theorem box21932_3_gram35_run32_eq : (box21932_3_gram35_run0.bind (run row21932Orientation.signs 9 0xa096a9b5a674a054a75395baa5b9a587a9b5)) = box21932_3_gram35_run32 := by decide +kernel

private theorem box21932_3_gram35_run : box21932_3_gram34_left.bind (run row21932Orientation.signs 41 0xa096a9b5a674a054a75395baa5b9a587a9b59543a53285327532957182719761a9609460a086a674a27471648693a743a24391436372a3427342614275328132803282714051542173215321432150213210) = box21932_3_gram35_run32 :=
  run_from_eq row21932Orientation.signs 32 9 0xa096a9b5a674a054a75395baa5b9a587a9b59543a53285327532957182719761a9609460a086a674a27471648693a743a24391436372a3427342614275328132803282714051542173215321432150213210 box21932_3_gram35_run0_eq (box21932_3_gram35_run32_eq)

def box21932_3_gram35 : Tree 12 := .close 41 0xa096a9b5a674a054a75395baa5b9a587a9b59543a53285327532957182719761a9609460a086a674a27471648693a743a24391436372a3427342614275328132803282714051542173215321432150213210
private theorem box21932_3_gram35_checked : box21932_3_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box21932_3_gram35_run (by decide +kernel)

private def box21932_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram34_right.bind (run row21932Orientation.signs 32 0xa9b595737342a5327532978198719761732153214321a960a2402130321095baa5b9a587a086a9b5a674a574a2747164a0548693a57395739163a7539543a04363726072a34273426142853275328132703282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_3_gram36_run0 : Option (Grid 12) := box21932_3_gram36_run0Rows.map Grid.ofRows
private theorem box21932_3_gram36_run0_eq : (box21932_3_gram34_right.bind (run row21932Orientation.signs 32 0xa9b595737342a5327532978198719761732153214321a960a2402130321095baa5b9a587a086a9b5a674a574a2747164a0548693a57395739163a7539543a04363726072a34273426142853275328132703282714051853182315421732153214321502121303210)) = box21932_3_gram36_run0 := by decide +kernel

private def box21932_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram36_run0.bind (run row21932Orientation.signs 20 0xa9b595737342a5327532978198719761732153214321a960a2402130321095baa5b9a587a086a9b5))).map Grid.toRows)
private def box21932_3_gram36_run32 : Option (Grid 12) := box21932_3_gram36_run32Rows.map Grid.ofRows
private theorem box21932_3_gram36_run32_eq : (box21932_3_gram36_run0.bind (run row21932Orientation.signs 20 0xa9b595737342a5327532978198719761732153214321a960a2402130321095baa5b9a587a086a9b5)) = box21932_3_gram36_run32 := by decide +kernel

private theorem box21932_3_gram36_run : box21932_3_gram34_right.bind (run row21932Orientation.signs 52 0xa9b595737342a5327532978198719761732153214321a960a2402130321095baa5b9a587a086a9b5a674a574a2747164a0548693a57395739163a7539543a04363726072a34273426142853275328132703282714051853182315421732153214321502121303210) = box21932_3_gram36_run32 :=
  run_from_eq row21932Orientation.signs 32 20 0xa9b595737342a5327532978198719761732153214321a960a2402130321095baa5b9a587a086a9b5a674a574a2747164a0548693a57395739163a7539543a04363726072a34273426142853275328132703282714051853182315421732153214321502121303210 box21932_3_gram36_run0_eq (box21932_3_gram36_run32_eq)

def box21932_3_gram36 : Tree 12 := .close 52 0xa9b595737342a5327532978198719761732153214321a960a2402130321095baa5b9a587a086a9b5a674a574a2747164a0548693a57395739163a7539543a04363726072a34273426142853275328132703282714051853182315421732153214321502121303210
private theorem box21932_3_gram36_checked : box21932_3_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box21932_3_gram36_run (by decide +kernel)

def box21932_3_gram34 : Tree 12 := .split 25 0xa9609460a086869381328032987186718271405154219760a27497649163a743867263726172607276427142614270425432 1 2 (89190110825449) box21932_3_gram35 box21932_3_gram36
private theorem box21932_3_gram34_checked : box21932_3_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box21932_3_gram34_run box21932_3_gram34_left_eq box21932_3_gram34_right_eq box21932_3_gram35_checked box21932_3_gram36_checked

def box21932_3_gram30 : Tree 12 := .split 3 0x543243214372 2 4 (-94372570774417) box21932_3_gram31 box21932_3_gram34
private theorem box21932_3_gram30_checked : box21932_3_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box21932_3_gram30_run box21932_3_gram30_left_eq box21932_3_gram30_right_eq box21932_3_gram31_checked box21932_3_gram34_checked

private def box21932_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram29_right.bind (run row21932Orientation.signs 5 0x61727642714254314321))).map Grid.toRows)
private def box21932_3_gram37_run0 : Option (Grid 12) := box21932_3_gram37_run0Rows.map Grid.ofRows
private theorem box21932_3_gram37_run0_eq : (box21932_3_gram29_right.bind (run row21932Orientation.signs 5 0x61727642714254314321)) = box21932_3_gram37_run0 := by decide +kernel

private theorem box21932_3_gram37_run : box21932_3_gram29_right.bind (run row21932Orientation.signs 5 0x61727642714254314321) = box21932_3_gram37_run0 :=
  box21932_3_gram37_run0_eq

private def box21932_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram37_run0 0 0 2 4 (-72217054883625) false).map Grid.toRows)
private def box21932_3_gram37_left : Option (Grid 12) := box21932_3_gram37_leftRows.map Grid.ofRows
private theorem box21932_3_gram37_left_eq : splitChild? row21932Orientation.signs box21932_3_gram37_run0 0 0 2 4 (-72217054883625) false = box21932_3_gram37_left := by decide +kernel

private def box21932_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram37_run0 0 0 2 4 (-72217054883625) true).map Grid.toRows)
private def box21932_3_gram37_right : Option (Grid 12) := box21932_3_gram37_rightRows.map Grid.ofRows
private theorem box21932_3_gram37_right_eq : splitChild? row21932Orientation.signs box21932_3_gram37_run0 0 0 2 4 (-72217054883625) true = box21932_3_gram37_right := by decide +kernel

private def box21932_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram37_left.bind (run row21932Orientation.signs 12 0x86719460a2747164a7438672764261426042405154214321))).map Grid.toRows)
private def box21932_3_gram38_run0 : Option (Grid 12) := box21932_3_gram38_run0Rows.map Grid.ofRows
private theorem box21932_3_gram38_run0_eq : (box21932_3_gram37_left.bind (run row21932Orientation.signs 12 0x86719460a2747164a7438672764261426042405154214321)) = box21932_3_gram38_run0 := by decide +kernel

private theorem box21932_3_gram38_run : box21932_3_gram37_left.bind (run row21932Orientation.signs 12 0x86719460a2747164a7438672764261426042405154214321) = box21932_3_gram38_run0 :=
  box21932_3_gram38_run0_eq

private def box21932_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram38_run0 0 0 1 2 (89190110825449) false).map Grid.toRows)
private def box21932_3_gram38_left : Option (Grid 12) := box21932_3_gram38_leftRows.map Grid.ofRows
private theorem box21932_3_gram38_left_eq : splitChild? row21932Orientation.signs box21932_3_gram38_run0 0 0 1 2 (89190110825449) false = box21932_3_gram38_left := by decide +kernel

private def box21932_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram38_run0 0 0 1 2 (89190110825449) true).map Grid.toRows)
private def box21932_3_gram38_right : Option (Grid 12) := box21932_3_gram38_rightRows.map Grid.ofRows
private theorem box21932_3_gram38_right_eq : splitChild? row21932Orientation.signs box21932_3_gram38_run0 0 0 1 2 (89190110825449) true = box21932_3_gram38_right := by decide +kernel

private def box21932_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram38_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a05495baa5b9a586a9b5a584867495438532843286718271954165419460a940a586a0868674716490436072654261427042604285328432813280328271405154215321432150213210))).map Grid.toRows)
private def box21932_3_gram39_run0 : Option (Grid 12) := box21932_3_gram39_run0Rows.map Grid.ofRows
private theorem box21932_3_gram39_run0_eq : (box21932_3_gram38_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a05495baa5b9a586a9b5a584867495438532843286718271954165419460a940a586a0868674716490436072654261427042604285328432813280328271405154215321432150213210)) = box21932_3_gram39_run0 := by decide +kernel

private def box21932_3_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram39_run0.bind (run row21932Orientation.signs 8 0x40a9a096a9b5a05495baa5b9a586a9b5))).map Grid.toRows)
private def box21932_3_gram39_run32 : Option (Grid 12) := box21932_3_gram39_run32Rows.map Grid.ofRows
private theorem box21932_3_gram39_run32_eq : (box21932_3_gram39_run0.bind (run row21932Orientation.signs 8 0x40a9a096a9b5a05495baa5b9a586a9b5)) = box21932_3_gram39_run32 := by decide +kernel

private theorem box21932_3_gram39_run : box21932_3_gram38_left.bind (run row21932Orientation.signs 40 0x40a9a096a9b5a05495baa5b9a586a9b5a584867495438532843286718271954165419460a940a586a0868674716490436072654261427042604285328432813280328271405154215321432150213210) = box21932_3_gram39_run32 :=
  run_from_eq row21932Orientation.signs 32 8 0x40a9a096a9b5a05495baa5b9a586a9b5a584867495438532843286718271954165419460a940a586a0868674716490436072654261427042604285328432813280328271405154215321432150213210 box21932_3_gram39_run0_eq (box21932_3_gram39_run32_eq)

def box21932_3_gram39 : Tree 12 := .close 40 0x40a9a096a9b5a05495baa5b9a586a9b5a584867495438532843286718271954165419460a940a586a0868674716490436072654261427042604285328432813280328271405154215321432150213210
private theorem box21932_3_gram39_checked : box21932_3_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram38_left = true :=
  Tree.checkToFrom_close_eq box21932_3_gram39_run (by decide +kernel)

private def box21932_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram38_right.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a5749543a7328532857182719541a9609460a240a086a054a573a743a0436072a3427342753281327032827140515421732153214321502121303210))).map Grid.toRows)
private def box21932_3_gram40_run0 : Option (Grid 12) := box21932_3_gram40_run0Rows.map Grid.ofRows
private theorem box21932_3_gram40_run0_eq : (box21932_3_gram38_right.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a5749543a7328532857182719541a9609460a240a086a054a573a743a0436072a3427342753281327032827140515421732153214321502121303210)) = box21932_3_gram40_run0 := by decide +kernel

private def box21932_3_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram40_run0.bind (run row21932Orientation.signs 2 0x95baa5b9))).map Grid.toRows)
private def box21932_3_gram40_run32 : Option (Grid 12) := box21932_3_gram40_run32Rows.map Grid.ofRows
private theorem box21932_3_gram40_run32_eq : (box21932_3_gram40_run0.bind (run row21932Orientation.signs 2 0x95baa5b9)) = box21932_3_gram40_run32 := by decide +kernel

private theorem box21932_3_gram40_run : box21932_3_gram38_right.bind (run row21932Orientation.signs 34 0x95baa5b9a587a9b5a5749543a7328532857182719541a9609460a240a086a054a573a743a0436072a3427342753281327032827140515421732153214321502121303210) = box21932_3_gram40_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0x95baa5b9a587a9b5a5749543a7328532857182719541a9609460a240a086a054a573a743a0436072a3427342753281327032827140515421732153214321502121303210 box21932_3_gram40_run0_eq (box21932_3_gram40_run32_eq)

def box21932_3_gram40 : Tree 12 := .close 34 0x95baa5b9a587a9b5a5749543a7328532857182719541a9609460a240a086a054a573a743a0436072a3427342753281327032827140515421732153214321502121303210
private theorem box21932_3_gram40_checked : box21932_3_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram38_right = true :=
  Tree.checkToFrom_close_eq box21932_3_gram40_run (by decide +kernel)

def box21932_3_gram38 : Tree 12 := .split 12 0x86719460a2747164a7438672764261426042405154214321 1 2 (89190110825449) box21932_3_gram39 box21932_3_gram40
private theorem box21932_3_gram38_checked : box21932_3_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box21932_3_gram38_run box21932_3_gram38_left_eq box21932_3_gram38_right_eq box21932_3_gram39_checked box21932_3_gram40_checked

private def box21932_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram37_right.bind (run row21932Orientation.signs 20 0xa940a0868021946090438132867182719460a264a164716486726072764261427042405154214321))).map Grid.toRows)
private def box21932_3_gram41_run0 : Option (Grid 12) := box21932_3_gram41_run0Rows.map Grid.ofRows
private theorem box21932_3_gram41_run0_eq : (box21932_3_gram37_right.bind (run row21932Orientation.signs 20 0xa940a0868021946090438132867182719460a264a164716486726072764261427042405154214321)) = box21932_3_gram41_run0 := by decide +kernel

private theorem box21932_3_gram41_run : box21932_3_gram37_right.bind (run row21932Orientation.signs 20 0xa940a0868021946090438132867182719460a264a164716486726072764261427042405154214321) = box21932_3_gram41_run0 :=
  box21932_3_gram41_run0_eq

private def box21932_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram41_run0 0 0 1 2 (89190110825449) false).map Grid.toRows)
private def box21932_3_gram41_left : Option (Grid 12) := box21932_3_gram41_leftRows.map Grid.ofRows
private theorem box21932_3_gram41_left_eq : splitChild? row21932Orientation.signs box21932_3_gram41_run0 0 0 1 2 (89190110825449) false = box21932_3_gram41_left := by decide +kernel

private def box21932_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram41_run0 0 0 1 2 (89190110825449) true).map Grid.toRows)
private def box21932_3_gram41_right : Option (Grid 12) := box21932_3_gram41_rightRows.map Grid.ofRows
private theorem box21932_3_gram41_right_eq : splitChild? row21932Orientation.signs box21932_3_gram41_run0 0 0 1 2 (89190110825449) true = box21932_3_gram41_right := by decide +kernel

private def box21932_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram41_left.bind (run row21932Orientation.signs 31 0x95baa5b9a586a9b586749543853284328671827165419460a940a586a086a065867471649043654261428532843282714051a54154215321432150213210))).map Grid.toRows)
private def box21932_3_gram42_run0 : Option (Grid 12) := box21932_3_gram42_run0Rows.map Grid.ofRows
private theorem box21932_3_gram42_run0_eq : (box21932_3_gram41_left.bind (run row21932Orientation.signs 31 0x95baa5b9a586a9b586749543853284328671827165419460a940a586a086a065867471649043654261428532843282714051a54154215321432150213210)) = box21932_3_gram42_run0 := by decide +kernel

private theorem box21932_3_gram42_run : box21932_3_gram41_left.bind (run row21932Orientation.signs 31 0x95baa5b9a586a9b586749543853284328671827165419460a940a586a086a065867471649043654261428532843282714051a54154215321432150213210) = box21932_3_gram42_run0 :=
  box21932_3_gram42_run0_eq

def box21932_3_gram42 : Tree 12 := .close 31 0x95baa5b9a586a9b586749543853284328671827165419460a940a586a086a065867471649043654261428532843282714051a54154215321432150213210
private theorem box21932_3_gram42_checked : box21932_3_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram41_left = true :=
  Tree.checkToFrom_close_eq box21932_3_gram42_run (by decide +kernel)

private def box21932_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram41_right.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a054954390435421532143219460a940a5402130321095baa5b9a586a086a9b58675a065a573a743954390436542a34273426042853275328271405195415421732153214321502121303210))).map Grid.toRows)
private def box21932_3_gram43_run0 : Option (Grid 12) := box21932_3_gram43_run0Rows.map Grid.ofRows
private theorem box21932_3_gram43_run0_eq : (box21932_3_gram41_right.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a054954390435421532143219460a940a5402130321095baa5b9a586a086a9b58675a065a573a743954390436542a34273426042853275328271405195415421732153214321502121303210)) = box21932_3_gram43_run0 := by decide +kernel

private def box21932_3_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram43_run0.bind (run row21932Orientation.signs 9 0x40a9a096a9b5a05495439043542153214321))).map Grid.toRows)
private def box21932_3_gram43_run32 : Option (Grid 12) := box21932_3_gram43_run32Rows.map Grid.ofRows
private theorem box21932_3_gram43_run32_eq : (box21932_3_gram43_run0.bind (run row21932Orientation.signs 9 0x40a9a096a9b5a05495439043542153214321)) = box21932_3_gram43_run32 := by decide +kernel

private theorem box21932_3_gram43_run : box21932_3_gram41_right.bind (run row21932Orientation.signs 41 0x40a9a096a9b5a054954390435421532143219460a940a5402130321095baa5b9a586a086a9b58675a065a573a743954390436542a34273426042853275328271405195415421732153214321502121303210) = box21932_3_gram43_run32 :=
  run_from_eq row21932Orientation.signs 32 9 0x40a9a096a9b5a054954390435421532143219460a940a5402130321095baa5b9a586a086a9b58675a065a573a743954390436542a34273426042853275328271405195415421732153214321502121303210 box21932_3_gram43_run0_eq (box21932_3_gram43_run32_eq)

def box21932_3_gram43 : Tree 12 := .close 41 0x40a9a096a9b5a054954390435421532143219460a940a5402130321095baa5b9a586a086a9b58675a065a573a743954390436542a34273426042853275328271405195415421732153214321502121303210
private theorem box21932_3_gram43_checked : box21932_3_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram41_right = true :=
  Tree.checkToFrom_close_eq box21932_3_gram43_run (by decide +kernel)

def box21932_3_gram41 : Tree 12 := .split 20 0xa940a0868021946090438132867182719460a264a164716486726072764261427042405154214321 1 2 (89190110825449) box21932_3_gram42 box21932_3_gram43
private theorem box21932_3_gram41_checked : box21932_3_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box21932_3_gram41_run box21932_3_gram41_left_eq box21932_3_gram41_right_eq box21932_3_gram42_checked box21932_3_gram43_checked

def box21932_3_gram37 : Tree 12 := .split 5 0x61727642714254314321 2 4 (-72217054883625) box21932_3_gram38 box21932_3_gram41
private theorem box21932_3_gram37_checked : box21932_3_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box21932_3_gram37_run box21932_3_gram37_left_eq box21932_3_gram37_right_eq box21932_3_gram38_checked box21932_3_gram41_checked

def box21932_3_gram29 : Tree 12 := .split 13 0x2130321080327032827173215021213032102130321021303210 2 4 (-83294812829021) box21932_3_gram30 box21932_3_gram37
theorem box21932_3_gram29_checked : box21932_3_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_3_gram29_run box21932_3_gram29_left_eq box21932_3_gram29_right_eq box21932_3_gram30_checked box21932_3_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
