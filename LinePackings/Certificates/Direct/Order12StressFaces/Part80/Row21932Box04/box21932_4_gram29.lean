module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box04.Bounds

/-! # Gram checks for row 21932 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram15_right.bind (run row21932Orientation.signs 14 0x50212130321080327032827173212130321021303210213032102130))).map Grid.toRows)
private def box21932_4_gram29_run0 : Option (Grid 12) := box21932_4_gram29_run0Rows.map Grid.ofRows
private theorem box21932_4_gram29_run0_eq : (box21932_4_gram15_right.bind (run row21932Orientation.signs 14 0x50212130321080327032827173212130321021303210213032102130)) = box21932_4_gram29_run0 := by decide +kernel

private theorem box21932_4_gram29_run : box21932_4_gram15_right.bind (run row21932Orientation.signs 14 0x50212130321080327032827173212130321021303210213032102130) = box21932_4_gram29_run0 :=
  box21932_4_gram29_run0_eq

private def box21932_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram29_run0 0 0 2 4 (-83823041692084) false).map Grid.toRows)
private def box21932_4_gram29_left : Option (Grid 12) := box21932_4_gram29_leftRows.map Grid.ofRows
private theorem box21932_4_gram29_left_eq : splitChild? row21932Orientation.signs box21932_4_gram29_run0 0 0 2 4 (-83823041692084) false = box21932_4_gram29_left := by decide +kernel

private def box21932_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram29_run0 0 0 2 4 (-83823041692084) true).map Grid.toRows)
private def box21932_4_gram29_right : Option (Grid 12) := box21932_4_gram29_rightRows.map Grid.ofRows
private theorem box21932_4_gram29_right_eq : splitChild? row21932Orientation.signs box21932_4_gram29_run0 0 0 2 4 (-83823041692084) true = box21932_4_gram29_right := by decide +kernel

private def box21932_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram29_left.bind (run row21932Orientation.signs 2 0xa7434372))).map Grid.toRows)
private def box21932_4_gram30_run0 : Option (Grid 12) := box21932_4_gram30_run0Rows.map Grid.ofRows
private theorem box21932_4_gram30_run0_eq : (box21932_4_gram29_left.bind (run row21932Orientation.signs 2 0xa7434372)) = box21932_4_gram30_run0 := by decide +kernel

private theorem box21932_4_gram30_run : box21932_4_gram29_left.bind (run row21932Orientation.signs 2 0xa7434372) = box21932_4_gram30_run0 :=
  box21932_4_gram30_run0_eq

private def box21932_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram30_run0 0 0 2 4 (-94809391986113) false).map Grid.toRows)
private def box21932_4_gram30_left : Option (Grid 12) := box21932_4_gram30_leftRows.map Grid.ofRows
private theorem box21932_4_gram30_left_eq : splitChild? row21932Orientation.signs box21932_4_gram30_run0 0 0 2 4 (-94809391986113) false = box21932_4_gram30_left := by decide +kernel

private def box21932_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram30_run0 0 0 2 4 (-94809391986113) true).map Grid.toRows)
private def box21932_4_gram30_right : Option (Grid 12) := box21932_4_gram30_rightRows.map Grid.ofRows
private theorem box21932_4_gram30_right_eq : splitChild? row21932Orientation.signs box21932_4_gram30_run0 0 0 2 4 (-94809391986113) true = box21932_4_gram30_right := by decide +kernel

private def box21932_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram30_left.bind (run row21932Orientation.signs 23 0xa960a0868693a34297819871867161909760a674a27497649163a743867263726172607276426142704240314321))).map Grid.toRows)
private def box21932_4_gram31_run0 : Option (Grid 12) := box21932_4_gram31_run0Rows.map Grid.ofRows
private theorem box21932_4_gram31_run0_eq : (box21932_4_gram30_left.bind (run row21932Orientation.signs 23 0xa960a0868693a34297819871867161909760a674a27497649163a743867263726172607276426142704240314321)) = box21932_4_gram31_run0 := by decide +kernel

private theorem box21932_4_gram31_run : box21932_4_gram30_left.bind (run row21932Orientation.signs 23 0xa960a0868693a34297819871867161909760a674a27497649163a743867263726172607276426142704240314321) = box21932_4_gram31_run0 :=
  box21932_4_gram31_run0_eq

private def box21932_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram31_run0 0 0 1 2 (89926576409781) false).map Grid.toRows)
private def box21932_4_gram31_left : Option (Grid 12) := box21932_4_gram31_leftRows.map Grid.ofRows
private theorem box21932_4_gram31_left_eq : splitChild? row21932Orientation.signs box21932_4_gram31_run0 0 0 1 2 (89926576409781) false = box21932_4_gram31_left := by decide +kernel

private def box21932_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram31_run0 0 0 1 2 (89926576409781) true).map Grid.toRows)
private def box21932_4_gram31_right : Option (Grid 12) := box21932_4_gram31_rightRows.map Grid.ofRows
private theorem box21932_4_gram31_right_eq : splitChild? row21932Orientation.signs box21932_4_gram31_run0 0 0 1 2 (89926576409781) true = box21932_4_gram31_right := by decide +kernel

private def box21932_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram31_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a0549573a7536072a5329781987197615421732195baa5b9a9b5a2747164706495739163a743a24363726172a342734271426142a532753254328132a2418231403173215321432150213210))).map Grid.toRows)
private def box21932_4_gram32_run0 : Option (Grid 12) := box21932_4_gram32_run0Rows.map Grid.ofRows
private theorem box21932_4_gram32_run0_eq : (box21932_4_gram31_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a0549573a7536072a5329781987197615421732195baa5b9a9b5a2747164706495739163a743a24363726172a342734271426142a532753254328132a2418231403173215321432150213210)) = box21932_4_gram32_run0 := by decide +kernel

private def box21932_4_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram32_run0.bind (run row21932Orientation.signs 9 0xa096a9b5a674a0549573a7536072a5329781))).map Grid.toRows)
private def box21932_4_gram32_run32 : Option (Grid 12) := box21932_4_gram32_run32Rows.map Grid.ofRows
private theorem box21932_4_gram32_run32_eq : (box21932_4_gram32_run0.bind (run row21932Orientation.signs 9 0xa096a9b5a674a0549573a7536072a5329781)) = box21932_4_gram32_run32 := by decide +kernel

private theorem box21932_4_gram32_run : box21932_4_gram31_left.bind (run row21932Orientation.signs 41 0xa096a9b5a674a0549573a7536072a5329781987197615421732195baa5b9a9b5a2747164706495739163a743a24363726172a342734271426142a532753254328132a2418231403173215321432150213210) = box21932_4_gram32_run32 :=
  run_from_eq row21932Orientation.signs 32 9 0xa096a9b5a674a0549573a7536072a5329781987197615421732195baa5b9a9b5a2747164706495739163a743a24363726172a342734271426142a532753254328132a2418231403173215321432150213210 box21932_4_gram32_run0_eq (box21932_4_gram32_run32_eq)

def box21932_4_gram32 : Tree 12 := .close 41 0xa096a9b5a674a0549573a7536072a5329781987197615421732195baa5b9a9b5a2747164706495739163a743a24363726172a342734271426142a532753254328132a2418231403173215321432150213210
private theorem box21932_4_gram32_checked : box21932_4_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box21932_4_gram32_run (by decide +kernel)

private def box21932_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram31_right.bind (run row21932Orientation.signs 17 0x53baa5b9b3a9a396a9b5a674a5739573a7536372a342753273215321432121303210))).map Grid.toRows)
private def box21932_4_gram33_run0 : Option (Grid 12) := box21932_4_gram33_run0Rows.map Grid.ofRows
private theorem box21932_4_gram33_run0_eq : (box21932_4_gram31_right.bind (run row21932Orientation.signs 17 0x53baa5b9b3a9a396a9b5a674a5739573a7536372a342753273215321432121303210)) = box21932_4_gram33_run0 := by decide +kernel

private theorem box21932_4_gram33_run : box21932_4_gram31_right.bind (run row21932Orientation.signs 17 0x53baa5b9b3a9a396a9b5a674a5739573a7536372a342753273215321432121303210) = box21932_4_gram33_run0 :=
  box21932_4_gram33_run0_eq

def box21932_4_gram33 : Tree 12 := .close 17 0x53baa5b9b3a9a396a9b5a674a5739573a7536372a342753273215321432121303210
private theorem box21932_4_gram33_checked : box21932_4_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box21932_4_gram33_run (by decide +kernel)

def box21932_4_gram31 : Tree 12 := .split 23 0xa960a0868693a34297819871867161909760a674a27497649163a743867263726172607276426142704240314321 1 2 (89926576409781) box21932_4_gram32 box21932_4_gram33
private theorem box21932_4_gram31_checked : box21932_4_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box21932_4_gram31_run box21932_4_gram31_left_eq box21932_4_gram31_right_eq box21932_4_gram32_checked box21932_4_gram33_checked

private def box21932_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram30_right.bind (run row21932Orientation.signs 31 0xa960a08681328032987186718271976281328271924071648693916361428132827197609460a27463726172607297627642714270425431403143219240))).map Grid.toRows)
private def box21932_4_gram34_run0 : Option (Grid 12) := box21932_4_gram34_run0Rows.map Grid.ofRows
private theorem box21932_4_gram34_run0_eq : (box21932_4_gram30_right.bind (run row21932Orientation.signs 31 0xa960a08681328032987186718271976281328271924071648693916361428132827197609460a27463726172607297627642714270425431403143219240)) = box21932_4_gram34_run0 := by decide +kernel

private theorem box21932_4_gram34_run : box21932_4_gram30_right.bind (run row21932Orientation.signs 31 0xa960a08681328032987186718271976281328271924071648693916361428132827197609460a27463726172607297627642714270425431403143219240) = box21932_4_gram34_run0 :=
  box21932_4_gram34_run0_eq

private def box21932_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram34_run0 0 0 1 2 (89926576409781) false).map Grid.toRows)
private def box21932_4_gram34_left : Option (Grid 12) := box21932_4_gram34_leftRows.map Grid.ofRows
private theorem box21932_4_gram34_left_eq : splitChild? row21932Orientation.signs box21932_4_gram34_run0 0 0 1 2 (89926576409781) false = box21932_4_gram34_left := by decide +kernel

private def box21932_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram34_run0 0 0 1 2 (89926576409781) true).map Grid.toRows)
private def box21932_4_gram34_right : Option (Grid 12) := box21932_4_gram34_rightRows.map Grid.ofRows
private theorem box21932_4_gram34_right_eq : splitChild? row21932Orientation.signs box21932_4_gram34_run0 0 0 1 2 (89926576409781) true = box21932_4_gram34_right := by decide +kernel

private def box21932_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram34_left.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a674a054a75395baa5b9a587a9b59543a53285327532957182719761a9609460a086a674a27471648693a743a243914363726072a34273426142704275328132803282714051542173215321432150213210))).map Grid.toRows)
private def box21932_4_gram35_run0 : Option (Grid 12) := box21932_4_gram35_run0Rows.map Grid.ofRows
private theorem box21932_4_gram35_run0_eq : (box21932_4_gram34_left.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a674a054a75395baa5b9a587a9b59543a53285327532957182719761a9609460a086a674a27471648693a743a243914363726072a34273426142704275328132803282714051542173215321432150213210)) = box21932_4_gram35_run0 := by decide +kernel

private def box21932_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram35_run0.bind (run row21932Orientation.signs 13 0x40a990a6a096a9b5a674a054a75395baa5b9a587a9b59543a532))).map Grid.toRows)
private def box21932_4_gram35_run32 : Option (Grid 12) := box21932_4_gram35_run32Rows.map Grid.ofRows
private theorem box21932_4_gram35_run32_eq : (box21932_4_gram35_run0.bind (run row21932Orientation.signs 13 0x40a990a6a096a9b5a674a054a75395baa5b9a587a9b59543a532)) = box21932_4_gram35_run32 := by decide +kernel

private theorem box21932_4_gram35_run : box21932_4_gram34_left.bind (run row21932Orientation.signs 45 0x40a990a6a096a9b5a674a054a75395baa5b9a587a9b59543a53285327532957182719761a9609460a086a674a27471648693a743a243914363726072a34273426142704275328132803282714051542173215321432150213210) = box21932_4_gram35_run32 :=
  run_from_eq row21932Orientation.signs 32 13 0x40a990a6a096a9b5a674a054a75395baa5b9a587a9b59543a53285327532957182719761a9609460a086a674a27471648693a743a243914363726072a34273426142704275328132803282714051542173215321432150213210 box21932_4_gram35_run0_eq (box21932_4_gram35_run32_eq)

def box21932_4_gram35 : Tree 12 := .close 45 0x40a990a6a096a9b5a674a054a75395baa5b9a587a9b59543a53285327532957182719761a9609460a086a674a27471648693a743a243914363726072a34273426142704275328132803282714051542173215321432150213210
private theorem box21932_4_gram35_checked : box21932_4_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box21932_4_gram35_run (by decide +kernel)

private def box21932_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram34_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a754a0549573976297614051542173215321924021309210321095baa5b9a587a9b5a784a5747164a57395739163a74363726072a34273426142853275328432703282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_4_gram36_run0 : Option (Grid 12) := box21932_4_gram36_run0Rows.map Grid.ofRows
private theorem box21932_4_gram36_run0_eq : (box21932_4_gram34_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a754a0549573976297614051542173215321924021309210321095baa5b9a587a9b5a784a5747164a57395739163a74363726072a34273426142853275328432703282714051853182315421732153214321502121303210)) = box21932_4_gram36_run0 := by decide +kernel

private def box21932_4_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram36_run0.bind (run row21932Orientation.signs 15 0xa096a9b5a674a754a0549573976297614051542173215321924021309210))).map Grid.toRows)
private def box21932_4_gram36_run32 : Option (Grid 12) := box21932_4_gram36_run32Rows.map Grid.ofRows
private theorem box21932_4_gram36_run32_eq : (box21932_4_gram36_run0.bind (run row21932Orientation.signs 15 0xa096a9b5a674a754a0549573976297614051542173215321924021309210)) = box21932_4_gram36_run32 := by decide +kernel

private theorem box21932_4_gram36_run : box21932_4_gram34_right.bind (run row21932Orientation.signs 47 0xa096a9b5a674a754a0549573976297614051542173215321924021309210321095baa5b9a587a9b5a784a5747164a57395739163a74363726072a34273426142853275328432703282714051853182315421732153214321502121303210) = box21932_4_gram36_run32 :=
  run_from_eq row21932Orientation.signs 32 15 0xa096a9b5a674a754a0549573976297614051542173215321924021309210321095baa5b9a587a9b5a784a5747164a57395739163a74363726072a34273426142853275328432703282714051853182315421732153214321502121303210 box21932_4_gram36_run0_eq (box21932_4_gram36_run32_eq)

def box21932_4_gram36 : Tree 12 := .close 47 0xa096a9b5a674a754a0549573976297614051542173215321924021309210321095baa5b9a587a9b5a784a5747164a57395739163a74363726072a34273426142853275328432703282714051853182315421732153214321502121303210
private theorem box21932_4_gram36_checked : box21932_4_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box21932_4_gram36_run (by decide +kernel)

def box21932_4_gram34 : Tree 12 := .split 31 0xa960a08681328032987186718271976281328271924071648693916361428132827197609460a27463726172607297627642714270425431403143219240 1 2 (89926576409781) box21932_4_gram35 box21932_4_gram36
private theorem box21932_4_gram34_checked : box21932_4_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box21932_4_gram34_run box21932_4_gram34_left_eq box21932_4_gram34_right_eq box21932_4_gram35_checked box21932_4_gram36_checked

def box21932_4_gram30 : Tree 12 := .split 2 0xa7434372 2 4 (-94809391986113) box21932_4_gram31 box21932_4_gram34
private theorem box21932_4_gram30_checked : box21932_4_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box21932_4_gram30_run box21932_4_gram30_left_eq box21932_4_gram30_right_eq box21932_4_gram31_checked box21932_4_gram34_checked

private def box21932_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram29_right.bind (run row21932Orientation.signs 5 0x61727642714254314321))).map Grid.toRows)
private def box21932_4_gram37_run0 : Option (Grid 12) := box21932_4_gram37_run0Rows.map Grid.ofRows
private theorem box21932_4_gram37_run0_eq : (box21932_4_gram29_right.bind (run row21932Orientation.signs 5 0x61727642714254314321)) = box21932_4_gram37_run0 := by decide +kernel

private theorem box21932_4_gram37_run : box21932_4_gram29_right.bind (run row21932Orientation.signs 5 0x61727642714254314321) = box21932_4_gram37_run0 :=
  box21932_4_gram37_run0_eq

private def box21932_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram37_run0 0 0 2 4 (-72836691398055) false).map Grid.toRows)
private def box21932_4_gram37_left : Option (Grid 12) := box21932_4_gram37_leftRows.map Grid.ofRows
private theorem box21932_4_gram37_left_eq : splitChild? row21932Orientation.signs box21932_4_gram37_run0 0 0 2 4 (-72836691398055) false = box21932_4_gram37_left := by decide +kernel

private def box21932_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram37_run0 0 0 2 4 (-72836691398055) true).map Grid.toRows)
private def box21932_4_gram37_right : Option (Grid 12) := box21932_4_gram37_rightRows.map Grid.ofRows
private theorem box21932_4_gram37_right_eq : splitChild? row21932Orientation.signs box21932_4_gram37_run0 0 0 2 4 (-72836691398055) true = box21932_4_gram37_right := by decide +kernel

private def box21932_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram37_left.bind (run row21932Orientation.signs 18 0x813286718271813282719460a2747164a743867260729762764261427042405154219240))).map Grid.toRows)
private def box21932_4_gram38_run0 : Option (Grid 12) := box21932_4_gram38_run0Rows.map Grid.ofRows
private theorem box21932_4_gram38_run0_eq : (box21932_4_gram37_left.bind (run row21932Orientation.signs 18 0x813286718271813282719460a2747164a743867260729762764261427042405154219240)) = box21932_4_gram38_run0 := by decide +kernel

private theorem box21932_4_gram38_run : box21932_4_gram37_left.bind (run row21932Orientation.signs 18 0x813286718271813282719460a2747164a743867260729762764261427042405154219240) = box21932_4_gram38_run0 :=
  box21932_4_gram38_run0_eq

private def box21932_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram38_run0 0 0 1 2 (89926576409781) false).map Grid.toRows)
private def box21932_4_gram38_left : Option (Grid 12) := box21932_4_gram38_leftRows.map Grid.ofRows
private theorem box21932_4_gram38_left_eq : splitChild? row21932Orientation.signs box21932_4_gram38_run0 0 0 1 2 (89926576409781) false = box21932_4_gram38_left := by decide +kernel

private def box21932_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram38_run0 0 0 1 2 (89926576409781) true).map Grid.toRows)
private def box21932_4_gram38_right : Option (Grid 12) := box21932_4_gram38_rightRows.map Grid.ofRows
private theorem box21932_4_gram38_right_eq : splitChild? row21932Orientation.signs box21932_4_gram38_run0 0 0 1 2 (89926576409781) true = box21932_4_gram38_right := by decide +kernel

private def box21932_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram38_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a753a532a25195baa5b9a9b5a154a94095baa5b9a587a086a9b5867495439043a342a142853275328432803286718271a96094609510a587a0868674a2747164a7439043607273426142704260428532753284328132803282714051542173215321432150213210))).map Grid.toRows)
private def box21932_4_gram39_run0 : Option (Grid 12) := box21932_4_gram39_run0Rows.map Grid.ofRows
private theorem box21932_4_gram39_run0_eq : (box21932_4_gram38_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a753a532a25195baa5b9a9b5a154a94095baa5b9a587a086a9b5867495439043a342a142853275328432803286718271a96094609510a587a0868674a2747164a7439043607273426142704260428532753284328132803282714051542173215321432150213210)) = box21932_4_gram39_run0 := by decide +kernel

private def box21932_4_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram39_run0.bind (run row21932Orientation.signs 24 0xa096a9b5a674a054a753a532a25195baa5b9a9b5a154a94095baa5b9a587a086a9b5867495439043a342a14285327532))).map Grid.toRows)
private def box21932_4_gram39_run32 : Option (Grid 12) := box21932_4_gram39_run32Rows.map Grid.ofRows
private theorem box21932_4_gram39_run32_eq : (box21932_4_gram39_run0.bind (run row21932Orientation.signs 24 0xa096a9b5a674a054a753a532a25195baa5b9a9b5a154a94095baa5b9a587a086a9b5867495439043a342a14285327532)) = box21932_4_gram39_run32 := by decide +kernel

private theorem box21932_4_gram39_run : box21932_4_gram38_left.bind (run row21932Orientation.signs 56 0xa096a9b5a674a054a753a532a25195baa5b9a9b5a154a94095baa5b9a587a086a9b5867495439043a342a142853275328432803286718271a96094609510a587a0868674a2747164a7439043607273426142704260428532753284328132803282714051542173215321432150213210) = box21932_4_gram39_run32 :=
  run_from_eq row21932Orientation.signs 32 24 0xa096a9b5a674a054a753a532a25195baa5b9a9b5a154a94095baa5b9a587a086a9b5867495439043a342a142853275328432803286718271a96094609510a587a0868674a2747164a7439043607273426142704260428532753284328132803282714051542173215321432150213210 box21932_4_gram39_run0_eq (box21932_4_gram39_run32_eq)

def box21932_4_gram39 : Tree 12 := .close 56 0xa096a9b5a674a054a753a532a25195baa5b9a9b5a154a94095baa5b9a587a086a9b5867495439043a342a142853275328432803286718271a96094609510a587a0868674a2747164a7439043607273426142704260428532753284328132803282714051542173215321432150213210
private theorem box21932_4_gram39_checked : box21932_4_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box21932_4_gram39_run (by decide +kernel)

private def box21932_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram38_right.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b59543a732853275329571857182719761732153214321a9609460a24021303210a587a086a784a054a5739143a04386726072a3427342714261427042604285327532843281328271405182315421732153214321502121303210))).map Grid.toRows)
private def box21932_4_gram40_run0 : Option (Grid 12) := box21932_4_gram40_run0Rows.map Grid.ofRows
private theorem box21932_4_gram40_run0_eq : (box21932_4_gram38_right.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b59543a732853275329571857182719761732153214321a9609460a24021303210a587a086a784a054a5739143a04386726072a3427342714261427042604285327532843281328271405182315421732153214321502121303210)) = box21932_4_gram40_run0 := by decide +kernel

private def box21932_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram40_run0.bind (run row21932Orientation.signs 17 0x95baa5b9a587a9b59543a732853275329571857182719761732153214321a9609460))).map Grid.toRows)
private def box21932_4_gram40_run32 : Option (Grid 12) := box21932_4_gram40_run32Rows.map Grid.ofRows
private theorem box21932_4_gram40_run32_eq : (box21932_4_gram40_run0.bind (run row21932Orientation.signs 17 0x95baa5b9a587a9b59543a732853275329571857182719761732153214321a9609460)) = box21932_4_gram40_run32 := by decide +kernel

private theorem box21932_4_gram40_run : box21932_4_gram38_right.bind (run row21932Orientation.signs 49 0x95baa5b9a587a9b59543a732853275329571857182719761732153214321a9609460a24021303210a587a086a784a054a5739143a04386726072a3427342714261427042604285327532843281328271405182315421732153214321502121303210) = box21932_4_gram40_run32 :=
  run_from_eq row21932Orientation.signs 32 17 0x95baa5b9a587a9b59543a732853275329571857182719761732153214321a9609460a24021303210a587a086a784a054a5739143a04386726072a3427342714261427042604285327532843281328271405182315421732153214321502121303210 box21932_4_gram40_run0_eq (box21932_4_gram40_run32_eq)

def box21932_4_gram40 : Tree 12 := .close 49 0x95baa5b9a587a9b59543a732853275329571857182719761732153214321a9609460a24021303210a587a086a784a054a5739143a04386726072a3427342714261427042604285327532843281328271405182315421732153214321502121303210
private theorem box21932_4_gram40_checked : box21932_4_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box21932_4_gram40_run (by decide +kernel)

def box21932_4_gram38 : Tree 12 := .split 18 0x813286718271813282719460a2747164a743867260729762764261427042405154219240 1 2 (89926576409781) box21932_4_gram39 box21932_4_gram40
private theorem box21932_4_gram38_checked : box21932_4_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box21932_4_gram38_run box21932_4_gram38_left_eq box21932_4_gram38_right_eq box21932_4_gram39_checked box21932_4_gram40_checked

private def box21932_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram37_right.bind (run row21932Orientation.signs 28 0x98718671a08691439762813286718271946092404051904354328132537182719460a1647164867260727642734261427042405154214321))).map Grid.toRows)
private def box21932_4_gram41_run0 : Option (Grid 12) := box21932_4_gram41_run0Rows.map Grid.ofRows
private theorem box21932_4_gram41_run0_eq : (box21932_4_gram37_right.bind (run row21932Orientation.signs 28 0x98718671a08691439762813286718271946092404051904354328132537182719460a1647164867260727642734261427042405154214321)) = box21932_4_gram41_run0 := by decide +kernel

private theorem box21932_4_gram41_run : box21932_4_gram37_right.bind (run row21932Orientation.signs 28 0x98718671a08691439762813286718271946092404051904354328132537182719460a1647164867260727642734261427042405154214321) = box21932_4_gram41_run0 :=
  box21932_4_gram41_run0_eq

private def box21932_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram41_run0 0 0 1 2 (89926576409781) false).map Grid.toRows)
private def box21932_4_gram41_left : Option (Grid 12) := box21932_4_gram41_leftRows.map Grid.ofRows
private theorem box21932_4_gram41_left_eq : splitChild? row21932Orientation.signs box21932_4_gram41_run0 0 0 1 2 (89926576409781) false = box21932_4_gram41_left := by decide +kernel

private def box21932_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_4_gram41_run0 0 0 1 2 (89926576409781) true).map Grid.toRows)
private def box21932_4_gram41_right : Option (Grid 12) := box21932_4_gram41_rightRows.map Grid.ofRows
private theorem box21932_4_gram41_right_eq : splitChild? row21932Orientation.signs box21932_4_gram41_run0 0 0 1 2 (89926576409781) true = box21932_4_gram41_right := by decide +kernel

private def box21932_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram41_left.bind (run row21932Orientation.signs 32 0x86a5867585a4659384939853945395baa5b9a586a9b5867495438532753284328671827165419460a9409540a586a086a065867471648493904363726072654273426142704285328432813282714051a541542173215321432150213210))).map Grid.toRows)
private def box21932_4_gram42_run0 : Option (Grid 12) := box21932_4_gram42_run0Rows.map Grid.ofRows
private theorem box21932_4_gram42_run0_eq : (box21932_4_gram41_left.bind (run row21932Orientation.signs 32 0x86a5867585a4659384939853945395baa5b9a586a9b5867495438532753284328671827165419460a9409540a586a086a065867471648493904363726072654273426142704285328432813282714051a541542173215321432150213210)) = box21932_4_gram42_run0 := by decide +kernel

private def box21932_4_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram42_run0.bind (run row21932Orientation.signs 15 0x86a5867585a4659384939853945395baa5b9a586a9b58674954385327532))).map Grid.toRows)
private def box21932_4_gram42_run32 : Option (Grid 12) := box21932_4_gram42_run32Rows.map Grid.ofRows
private theorem box21932_4_gram42_run32_eq : (box21932_4_gram42_run0.bind (run row21932Orientation.signs 15 0x86a5867585a4659384939853945395baa5b9a586a9b58674954385327532)) = box21932_4_gram42_run32 := by decide +kernel

private theorem box21932_4_gram42_run : box21932_4_gram41_left.bind (run row21932Orientation.signs 47 0x86a5867585a4659384939853945395baa5b9a586a9b5867495438532753284328671827165419460a9409540a586a086a065867471648493904363726072654273426142704285328432813282714051a541542173215321432150213210) = box21932_4_gram42_run32 :=
  run_from_eq row21932Orientation.signs 32 15 0x86a5867585a4659384939853945395baa5b9a586a9b5867495438532753284328671827165419460a9409540a586a086a065867471648493904363726072654273426142704285328432813282714051a541542173215321432150213210 box21932_4_gram42_run0_eq (box21932_4_gram42_run32_eq)

def box21932_4_gram42 : Tree 12 := .close 47 0x86a5867585a4659384939853945395baa5b9a586a9b5867495438532753284328671827165419460a9409540a586a086a065867471648493904363726072654273426142704285328432813282714051a541542173215321432150213210
private theorem box21932_4_gram42_checked : box21932_4_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box21932_4_gram42_run (by decide +kernel)

private def box21932_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_4_gram41_right.bind (run row21932Orientation.signs 29 0x95baa5b9a9b595439541532143219460a940a54021303210a586a086867590436542853275328032827140515421732153214321502121303210))).map Grid.toRows)
private def box21932_4_gram43_run0 : Option (Grid 12) := box21932_4_gram43_run0Rows.map Grid.ofRows
private theorem box21932_4_gram43_run0_eq : (box21932_4_gram41_right.bind (run row21932Orientation.signs 29 0x95baa5b9a9b595439541532143219460a940a54021303210a586a086867590436542853275328032827140515421732153214321502121303210)) = box21932_4_gram43_run0 := by decide +kernel

private theorem box21932_4_gram43_run : box21932_4_gram41_right.bind (run row21932Orientation.signs 29 0x95baa5b9a9b595439541532143219460a940a54021303210a586a086867590436542853275328032827140515421732153214321502121303210) = box21932_4_gram43_run0 :=
  box21932_4_gram43_run0_eq

def box21932_4_gram43 : Tree 12 := .close 29 0x95baa5b9a9b595439541532143219460a940a54021303210a586a086867590436542853275328032827140515421732153214321502121303210
private theorem box21932_4_gram43_checked : box21932_4_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box21932_4_gram43_run (by decide +kernel)

def box21932_4_gram41 : Tree 12 := .split 28 0x98718671a08691439762813286718271946092404051904354328132537182719460a1647164867260727642734261427042405154214321 1 2 (89926576409781) box21932_4_gram42 box21932_4_gram43
private theorem box21932_4_gram41_checked : box21932_4_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box21932_4_gram41_run box21932_4_gram41_left_eq box21932_4_gram41_right_eq box21932_4_gram42_checked box21932_4_gram43_checked

def box21932_4_gram37 : Tree 12 := .split 5 0x61727642714254314321 2 4 (-72836691398055) box21932_4_gram38 box21932_4_gram41
private theorem box21932_4_gram37_checked : box21932_4_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box21932_4_gram37_run box21932_4_gram37_left_eq box21932_4_gram37_right_eq box21932_4_gram38_checked box21932_4_gram41_checked

def box21932_4_gram29 : Tree 12 := .split 14 0x50212130321080327032827173212130321021303210213032102130 2 4 (-83823041692084) box21932_4_gram30 box21932_4_gram37
theorem box21932_4_gram29_checked : box21932_4_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box21932_4_gram29_run box21932_4_gram29_left_eq box21932_4_gram29_right_eq box21932_4_gram30_checked box21932_4_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
