module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05.Bounds

/-! # Gram checks for row 21932 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram15_right.bind (run row21932Orientation.signs 17 0x50213210803270328271732121303210813282718231213032102130321021303210))).map Grid.toRows)
private def box21932_5_gram33_run0 : Option (Grid 12) := box21932_5_gram33_run0Rows.map Grid.ofRows
private theorem box21932_5_gram33_run0_eq : (box21932_5_gram15_right.bind (run row21932Orientation.signs 17 0x50213210803270328271732121303210813282718231213032102130321021303210)) = box21932_5_gram33_run0 := by decide +kernel

private theorem box21932_5_gram33_run : box21932_5_gram15_right.bind (run row21932Orientation.signs 17 0x50213210803270328271732121303210813282718231213032102130321021303210) = box21932_5_gram33_run0 :=
  box21932_5_gram33_run0_eq

private def box21932_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram33_run0 0 0 2 4 (-84269260059135) false).map Grid.toRows)
private def box21932_5_gram33_left : Option (Grid 12) := box21932_5_gram33_leftRows.map Grid.ofRows
private theorem box21932_5_gram33_left_eq : splitChild? row21932Orientation.signs box21932_5_gram33_run0 0 0 2 4 (-84269260059135) false = box21932_5_gram33_left := by decide +kernel

private def box21932_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram33_run0 0 0 2 4 (-84269260059135) true).map Grid.toRows)
private def box21932_5_gram33_right : Option (Grid 12) := box21932_5_gram33_rightRows.map Grid.ofRows
private theorem box21932_5_gram33_right_eq : splitChild? row21932Orientation.signs box21932_5_gram33_run0 0 0 2 4 (-84269260059135) true = box21932_5_gram33_right := by decide +kernel

private def box21932_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram33_left.bind (run row21932Orientation.signs 3 0xa74343724321))).map Grid.toRows)
private def box21932_5_gram34_run0 : Option (Grid 12) := box21932_5_gram34_run0Rows.map Grid.ofRows
private theorem box21932_5_gram34_run0_eq : (box21932_5_gram33_left.bind (run row21932Orientation.signs 3 0xa74343724321)) = box21932_5_gram34_run0 := by decide +kernel

private theorem box21932_5_gram34_run : box21932_5_gram33_left.bind (run row21932Orientation.signs 3 0xa74343724321) = box21932_5_gram34_run0 :=
  box21932_5_gram34_run0_eq

private def box21932_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram34_run0 0 0 2 4 (-95150211029376) false).map Grid.toRows)
private def box21932_5_gram34_left : Option (Grid 12) := box21932_5_gram34_leftRows.map Grid.ofRows
private theorem box21932_5_gram34_left_eq : splitChild? row21932Orientation.signs box21932_5_gram34_run0 0 0 2 4 (-95150211029376) false = box21932_5_gram34_left := by decide +kernel

private def box21932_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram34_run0 0 0 2 4 (-95150211029376) true).map Grid.toRows)
private def box21932_5_gram34_right : Option (Grid 12) := box21932_5_gram34_rightRows.map Grid.ofRows
private theorem box21932_5_gram34_right_eq : splitChild? row21932Orientation.signs box21932_5_gram34_run0 0 0 2 4 (-95150211029376) true = box21932_5_gram34_right := by decide +kernel

private def box21932_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram34_left.bind (run row21932Orientation.signs 22 0xa960a086869398719762a342a04297609210a674a27497649163a74386726372617260727642704240314321))).map Grid.toRows)
private def box21932_5_gram35_run0 : Option (Grid 12) := box21932_5_gram35_run0Rows.map Grid.ofRows
private theorem box21932_5_gram35_run0_eq : (box21932_5_gram34_left.bind (run row21932Orientation.signs 22 0xa960a086869398719762a342a04297609210a674a27497649163a74386726372617260727642704240314321)) = box21932_5_gram35_run0 := by decide +kernel

private theorem box21932_5_gram35_run : box21932_5_gram34_left.bind (run row21932Orientation.signs 22 0xa960a086869398719762a342a04297609210a674a27497649163a74386726372617260727642704240314321) = box21932_5_gram35_run0 :=
  box21932_5_gram35_run0_eq

private def box21932_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram35_run0 0 0 1 2 (90669700794332) false).map Grid.toRows)
private def box21932_5_gram35_left : Option (Grid 12) := box21932_5_gram35_leftRows.map Grid.ofRows
private theorem box21932_5_gram35_left_eq : splitChild? row21932Orientation.signs box21932_5_gram35_run0 0 0 1 2 (90669700794332) false = box21932_5_gram35_left := by decide +kernel

private def box21932_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram35_run0 0 0 1 2 (90669700794332) true).map Grid.toRows)
private def box21932_5_gram35_right : Option (Grid 12) := box21932_5_gram35_rightRows.map Grid.ofRows
private theorem box21932_5_gram35_right_eq : splitChild? row21932Orientation.signs box21932_5_gram35_run0 0 0 1 2 (90669700794332) true = box21932_5_gram35_right := by decide +kernel

private def box21932_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram35_left.bind (run row21932Orientation.signs 31 0xa096a9b5a674a754a0549573a53297815421976095baa5b9a9b5a2749573a743a243a342734271427042a53275325432a241403173215321432150213210))).map Grid.toRows)
private def box21932_5_gram36_run0 : Option (Grid 12) := box21932_5_gram36_run0Rows.map Grid.ofRows
private theorem box21932_5_gram36_run0_eq : (box21932_5_gram35_left.bind (run row21932Orientation.signs 31 0xa096a9b5a674a754a0549573a53297815421976095baa5b9a9b5a2749573a743a243a342734271427042a53275325432a241403173215321432150213210)) = box21932_5_gram36_run0 := by decide +kernel

private theorem box21932_5_gram36_run : box21932_5_gram35_left.bind (run row21932Orientation.signs 31 0xa096a9b5a674a754a0549573a53297815421976095baa5b9a9b5a2749573a743a243a342734271427042a53275325432a241403173215321432150213210) = box21932_5_gram36_run0 :=
  box21932_5_gram36_run0_eq

def box21932_5_gram36 : Tree 12 := .close 31 0xa096a9b5a674a754a0549573a53297815421976095baa5b9a9b5a2749573a743a243a342734271427042a53275325432a241403173215321432150213210
private theorem box21932_5_gram36_checked : box21932_5_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box21932_5_gram36_run (by decide +kernel)

private def box21932_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram35_right.bind (run row21932Orientation.signs 16 0x63a9a9b5a674a5739573a75363729762a3427532732153214321213092103210))).map Grid.toRows)
private def box21932_5_gram37_run0 : Option (Grid 12) := box21932_5_gram37_run0Rows.map Grid.ofRows
private theorem box21932_5_gram37_run0_eq : (box21932_5_gram35_right.bind (run row21932Orientation.signs 16 0x63a9a9b5a674a5739573a75363729762a3427532732153214321213092103210)) = box21932_5_gram37_run0 := by decide +kernel

private theorem box21932_5_gram37_run : box21932_5_gram35_right.bind (run row21932Orientation.signs 16 0x63a9a9b5a674a5739573a75363729762a3427532732153214321213092103210) = box21932_5_gram37_run0 :=
  box21932_5_gram37_run0_eq

def box21932_5_gram37 : Tree 12 := .close 16 0x63a9a9b5a674a5739573a75363729762a3427532732153214321213092103210
private theorem box21932_5_gram37_checked : box21932_5_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box21932_5_gram37_run (by decide +kernel)

def box21932_5_gram35 : Tree 12 := .split 22 0xa960a086869398719762a342a04297609210a674a27497649163a74386726372617260727642704240314321 1 2 (90669700794332) box21932_5_gram36 box21932_5_gram37
private theorem box21932_5_gram35_checked : box21932_5_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box21932_5_gram35_run box21932_5_gram35_left_eq box21932_5_gram35_right_eq box21932_5_gram36_checked box21932_5_gram37_checked

private def box21932_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram34_right.bind (run row21932Orientation.signs 24 0xa960a0868693976298719240a042867197609460a2749764916386726372617260727642714261427042543240314321))).map Grid.toRows)
private def box21932_5_gram38_run0 : Option (Grid 12) := box21932_5_gram38_run0Rows.map Grid.ofRows
private theorem box21932_5_gram38_run0_eq : (box21932_5_gram34_right.bind (run row21932Orientation.signs 24 0xa960a0868693976298719240a042867197609460a2749764916386726372617260727642714261427042543240314321)) = box21932_5_gram38_run0 := by decide +kernel

private theorem box21932_5_gram38_run : box21932_5_gram34_right.bind (run row21932Orientation.signs 24 0xa960a0868693976298719240a042867197609460a2749764916386726372617260727642714261427042543240314321) = box21932_5_gram38_run0 :=
  box21932_5_gram38_run0_eq

private def box21932_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram38_run0 0 0 1 2 (90669700794332) false).map Grid.toRows)
private def box21932_5_gram38_left : Option (Grid 12) := box21932_5_gram38_leftRows.map Grid.ofRows
private theorem box21932_5_gram38_left_eq : splitChild? row21932Orientation.signs box21932_5_gram38_run0 0 0 1 2 (90669700794332) false = box21932_5_gram38_left := by decide +kernel

private def box21932_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram38_run0 0 0 1 2 (90669700794332) true).map Grid.toRows)
private def box21932_5_gram38_right : Option (Grid 12) := box21932_5_gram38_rightRows.map Grid.ofRows
private theorem box21932_5_gram38_right_eq : splitChild? row21932Orientation.signs box21932_5_gram38_run0 0 0 1 2 (90669700794332) true = box21932_5_gram38_right := by decide +kernel

private def box21932_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram38_left.bind (run row21932Orientation.signs 32 0x6593659095baa5b9a587a9b5a753a53285328271a960a24095baa5b9a587a9b5a05495436572a342a042a532853275328132957182719761a9609460a086a674a27471648693a743a243914363726542a3427342614275328132803240518231542173215321432150213210))).map Grid.toRows)
private def box21932_5_gram39_run0 : Option (Grid 12) := box21932_5_gram39_run0Rows.map Grid.ofRows
private theorem box21932_5_gram39_run0_eq : (box21932_5_gram38_left.bind (run row21932Orientation.signs 32 0x6593659095baa5b9a587a9b5a753a53285328271a960a24095baa5b9a587a9b5a05495436572a342a042a532853275328132957182719761a9609460a086a674a27471648693a743a243914363726542a3427342614275328132803240518231542173215321432150213210)) = box21932_5_gram39_run0 := by decide +kernel

private def box21932_5_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram39_run0.bind (run row21932Orientation.signs 22 0x6593659095baa5b9a587a9b5a753a53285328271a960a24095baa5b9a587a9b5a05495436572a342a042a532))).map Grid.toRows)
private def box21932_5_gram39_run32 : Option (Grid 12) := box21932_5_gram39_run32Rows.map Grid.ofRows
private theorem box21932_5_gram39_run32_eq : (box21932_5_gram39_run0.bind (run row21932Orientation.signs 22 0x6593659095baa5b9a587a9b5a753a53285328271a960a24095baa5b9a587a9b5a05495436572a342a042a532)) = box21932_5_gram39_run32 := by decide +kernel

private theorem box21932_5_gram39_run : box21932_5_gram38_left.bind (run row21932Orientation.signs 54 0x6593659095baa5b9a587a9b5a753a53285328271a960a24095baa5b9a587a9b5a05495436572a342a042a532853275328132957182719761a9609460a086a674a27471648693a743a243914363726542a3427342614275328132803240518231542173215321432150213210) = box21932_5_gram39_run32 :=
  run_from_eq row21932Orientation.signs 32 22 0x6593659095baa5b9a587a9b5a753a53285328271a960a24095baa5b9a587a9b5a05495436572a342a042a532853275328132957182719761a9609460a086a674a27471648693a743a243914363726542a3427342614275328132803240518231542173215321432150213210 box21932_5_gram39_run0_eq (box21932_5_gram39_run32_eq)

def box21932_5_gram39 : Tree 12 := .close 54 0x6593659095baa5b9a587a9b5a753a53285328271a960a24095baa5b9a587a9b5a05495436572a342a042a532853275328132957182719761a9609460a086a674a27471648693a743a243914363726542a3427342614275328132803240518231542173215321432150213210
private theorem box21932_5_gram39_checked : box21932_5_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box21932_5_gram39_run (by decide +kernel)

private def box21932_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram38_right.bind (run row21932Orientation.signs 32 0xa396a9b5957363729762a53297619210321095baa5b9a587a9b57385a674a574a2747164a57395739163a753a253a2436372a342734261428532753282718531542173215321432121303210))).map Grid.toRows)
private def box21932_5_gram40_run0 : Option (Grid 12) := box21932_5_gram40_run0Rows.map Grid.ofRows
private theorem box21932_5_gram40_run0_eq : (box21932_5_gram38_right.bind (run row21932Orientation.signs 32 0xa396a9b5957363729762a53297619210321095baa5b9a587a9b57385a674a574a2747164a57395739163a753a253a2436372a342734261428532753282718531542173215321432121303210)) = box21932_5_gram40_run0 := by decide +kernel

private def box21932_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram40_run0.bind (run row21932Orientation.signs 6 0xa396a9b5957363729762a532))).map Grid.toRows)
private def box21932_5_gram40_run32 : Option (Grid 12) := box21932_5_gram40_run32Rows.map Grid.ofRows
private theorem box21932_5_gram40_run32_eq : (box21932_5_gram40_run0.bind (run row21932Orientation.signs 6 0xa396a9b5957363729762a532)) = box21932_5_gram40_run32 := by decide +kernel

private theorem box21932_5_gram40_run : box21932_5_gram38_right.bind (run row21932Orientation.signs 38 0xa396a9b5957363729762a53297619210321095baa5b9a587a9b57385a674a574a2747164a57395739163a753a253a2436372a342734261428532753282718531542173215321432121303210) = box21932_5_gram40_run32 :=
  run_from_eq row21932Orientation.signs 32 6 0xa396a9b5957363729762a53297619210321095baa5b9a587a9b57385a674a574a2747164a57395739163a753a253a2436372a342734261428532753282718531542173215321432121303210 box21932_5_gram40_run0_eq (box21932_5_gram40_run32_eq)

def box21932_5_gram40 : Tree 12 := .close 38 0xa396a9b5957363729762a53297619210321095baa5b9a587a9b57385a674a574a2747164a57395739163a753a253a2436372a342734261428532753282718531542173215321432121303210
private theorem box21932_5_gram40_checked : box21932_5_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box21932_5_gram40_run (by decide +kernel)

def box21932_5_gram38 : Tree 12 := .split 24 0xa960a0868693976298719240a042867197609460a2749764916386726372617260727642714261427042543240314321 1 2 (90669700794332) box21932_5_gram39 box21932_5_gram40
private theorem box21932_5_gram38_checked : box21932_5_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box21932_5_gram38_run box21932_5_gram38_left_eq box21932_5_gram38_right_eq box21932_5_gram39_checked box21932_5_gram40_checked

def box21932_5_gram34 : Tree 12 := .split 3 0xa74343724321 2 4 (-95150211029376) box21932_5_gram35 box21932_5_gram38
private theorem box21932_5_gram34_checked : box21932_5_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box21932_5_gram34_run box21932_5_gram34_left_eq box21932_5_gram34_right_eq box21932_5_gram35_checked box21932_5_gram38_checked

private def box21932_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram33_right.bind (run row21932Orientation.signs 2 0x54314321))).map Grid.toRows)
private def box21932_5_gram41_run0 : Option (Grid 12) := box21932_5_gram41_run0Rows.map Grid.ofRows
private theorem box21932_5_gram41_run0_eq : (box21932_5_gram33_right.bind (run row21932Orientation.signs 2 0x54314321)) = box21932_5_gram41_run0 := by decide +kernel

private theorem box21932_5_gram41_run : box21932_5_gram33_right.bind (run row21932Orientation.signs 2 0x54314321) = box21932_5_gram41_run0 :=
  box21932_5_gram41_run0_eq

private def box21932_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram41_run0 0 0 2 4 (-73388309088894) false).map Grid.toRows)
private def box21932_5_gram41_left : Option (Grid 12) := box21932_5_gram41_leftRows.map Grid.ofRows
private theorem box21932_5_gram41_left_eq : splitChild? row21932Orientation.signs box21932_5_gram41_run0 0 0 2 4 (-73388309088894) false = box21932_5_gram41_left := by decide +kernel

private def box21932_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram41_run0 0 0 2 4 (-73388309088894) true).map Grid.toRows)
private def box21932_5_gram41_right : Option (Grid 12) := box21932_5_gram41_rightRows.map Grid.ofRows
private theorem box21932_5_gram41_right_eq : splitChild? row21932Orientation.signs box21932_5_gram41_run0 0 0 2 4 (-73388309088894) true = box21932_5_gram41_right := by decide +kernel

private def box21932_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram41_left.bind (run row21932Orientation.signs 18 0x86718132827171646142a042813282719460a27486726172607276427142704240515421))).map Grid.toRows)
private def box21932_5_gram42_run0 : Option (Grid 12) := box21932_5_gram42_run0Rows.map Grid.ofRows
private theorem box21932_5_gram42_run0_eq : (box21932_5_gram41_left.bind (run row21932Orientation.signs 18 0x86718132827171646142a042813282719460a27486726172607276427142704240515421)) = box21932_5_gram42_run0 := by decide +kernel

private theorem box21932_5_gram42_run : box21932_5_gram41_left.bind (run row21932Orientation.signs 18 0x86718132827171646142a042813282719460a27486726172607276427142704240515421) = box21932_5_gram42_run0 :=
  box21932_5_gram42_run0_eq

private def box21932_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram42_run0 0 0 1 2 (90669700794332) false).map Grid.toRows)
private def box21932_5_gram42_left : Option (Grid 12) := box21932_5_gram42_leftRows.map Grid.ofRows
private theorem box21932_5_gram42_left_eq : splitChild? row21932Orientation.signs box21932_5_gram42_run0 0 0 1 2 (90669700794332) false = box21932_5_gram42_left := by decide +kernel

private def box21932_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram42_run0 0 0 1 2 (90669700794332) true).map Grid.toRows)
private def box21932_5_gram42_right : Option (Grid 12) := box21932_5_gram42_rightRows.map Grid.ofRows
private theorem box21932_5_gram42_right_eq : splitChild? row21932Orientation.signs box21932_5_gram42_run0 0 0 1 2 (90669700794332) true = box21932_5_gram42_right := by decide +kernel

private def box21932_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram42_left.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a674a054a751a96095baa5b9a587a9b5a154a054a753a94095baa5b9a587a086a9b5954385328671827180219460a9409510a5b9a587a086a9b595439043a342a142853275328132803286718271a96094609510a587a0868674a2747164a7439043607273426142704260428532753284328132803282714051542173215321432150213210))).map Grid.toRows)
private def box21932_5_gram43_run0 : Option (Grid 12) := box21932_5_gram43_run0Rows.map Grid.ofRows
private theorem box21932_5_gram43_run0_eq : (box21932_5_gram42_left.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a674a054a751a96095baa5b9a587a9b5a154a054a753a94095baa5b9a587a086a9b5954385328671827180219460a9409510a5b9a587a086a9b595439043a342a142853275328132803286718271a96094609510a587a0868674a2747164a7439043607273426142704260428532753284328132803282714051542173215321432150213210)) = box21932_5_gram43_run0 := by decide +kernel

private def box21932_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram43_run0.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a674a054a751a96095baa5b9a587a9b5a154a054a753a94095baa5b9a587a086a9b5954385328671827180219460a9409510a5b9a587a086a9b595439043a342a14285327532))).map Grid.toRows)
private def box21932_5_gram43_run32 : Option (Grid 12) := box21932_5_gram43_run32Rows.map Grid.ofRows
private theorem box21932_5_gram43_run32_eq : (box21932_5_gram43_run0.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a674a054a751a96095baa5b9a587a9b5a154a054a753a94095baa5b9a587a086a9b5954385328671827180219460a9409510a5b9a587a086a9b595439043a342a14285327532)) = box21932_5_gram43_run32 := by decide +kernel

private def box21932_5_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram43_run32.bind (run row21932Orientation.signs 7 0x40a990a6a096a9b5a674a054a751))).map Grid.toRows)
private def box21932_5_gram43_run64 : Option (Grid 12) := box21932_5_gram43_run64Rows.map Grid.ofRows
private theorem box21932_5_gram43_run64_eq : (box21932_5_gram43_run32.bind (run row21932Orientation.signs 7 0x40a990a6a096a9b5a674a054a751)) = box21932_5_gram43_run64 := by decide +kernel

private theorem box21932_5_gram43_run : box21932_5_gram42_left.bind (run row21932Orientation.signs 71 0x40a990a6a096a9b5a674a054a751a96095baa5b9a587a9b5a154a054a753a94095baa5b9a587a086a9b5954385328671827180219460a9409510a5b9a587a086a9b595439043a342a142853275328132803286718271a96094609510a587a0868674a2747164a7439043607273426142704260428532753284328132803282714051542173215321432150213210) = box21932_5_gram43_run64 :=
  run_from_eq row21932Orientation.signs 32 39 0x40a990a6a096a9b5a674a054a751a96095baa5b9a587a9b5a154a054a753a94095baa5b9a587a086a9b5954385328671827180219460a9409510a5b9a587a086a9b595439043a342a142853275328132803286718271a96094609510a587a0868674a2747164a7439043607273426142704260428532753284328132803282714051542173215321432150213210 box21932_5_gram43_run0_eq (run_from_eq row21932Orientation.signs 32 7 0x40a990a6a096a9b5a674a054a751a96095baa5b9a587a9b5a154a054a753a94095baa5b9a587a086a9b5954385328671827180219460a9409510a5b9a587a086a9b595439043a342a14285327532 box21932_5_gram43_run32_eq (box21932_5_gram43_run64_eq))

def box21932_5_gram43 : Tree 12 := .close 71 0x40a990a6a096a9b5a674a054a751a96095baa5b9a587a9b5a154a054a753a94095baa5b9a587a086a9b5954385328671827180219460a9409510a5b9a587a086a9b595439043a342a142853275328132803286718271a96094609510a587a0868674a2747164a7439043607273426142704260428532753284328132803282714051542173215321432150213210
private theorem box21932_5_gram43_checked : box21932_5_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box21932_5_gram43_run (by decide +kernel)

private def box21932_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram42_right.bind (run row21932Orientation.signs 32 0x945395baa5b9a587a9b59573954397627342a7328532753285715421732153214321a9609460a240924021303210a587a0868675a784a274a054a573a7439243a0436542a34273427142604285327532843282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_5_gram44_run0 : Option (Grid 12) := box21932_5_gram44_run0Rows.map Grid.ofRows
private theorem box21932_5_gram44_run0_eq : (box21932_5_gram42_right.bind (run row21932Orientation.signs 32 0x945395baa5b9a587a9b59573954397627342a7328532753285715421732153214321a9609460a240924021303210a587a0868675a784a274a054a573a7439243a0436542a34273427142604285327532843282714051853182315421732153214321502121303210)) = box21932_5_gram44_run0 := by decide +kernel

private def box21932_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram44_run0.bind (run row21932Orientation.signs 20 0x945395baa5b9a587a9b59573954397627342a7328532753285715421732153214321a9609460a240))).map Grid.toRows)
private def box21932_5_gram44_run32 : Option (Grid 12) := box21932_5_gram44_run32Rows.map Grid.ofRows
private theorem box21932_5_gram44_run32_eq : (box21932_5_gram44_run0.bind (run row21932Orientation.signs 20 0x945395baa5b9a587a9b59573954397627342a7328532753285715421732153214321a9609460a240)) = box21932_5_gram44_run32 := by decide +kernel

private theorem box21932_5_gram44_run : box21932_5_gram42_right.bind (run row21932Orientation.signs 52 0x945395baa5b9a587a9b59573954397627342a7328532753285715421732153214321a9609460a240924021303210a587a0868675a784a274a054a573a7439243a0436542a34273427142604285327532843282714051853182315421732153214321502121303210) = box21932_5_gram44_run32 :=
  run_from_eq row21932Orientation.signs 32 20 0x945395baa5b9a587a9b59573954397627342a7328532753285715421732153214321a9609460a240924021303210a587a0868675a784a274a054a573a7439243a0436542a34273427142604285327532843282714051853182315421732153214321502121303210 box21932_5_gram44_run0_eq (box21932_5_gram44_run32_eq)

def box21932_5_gram44 : Tree 12 := .close 52 0x945395baa5b9a587a9b59573954397627342a7328532753285715421732153214321a9609460a240924021303210a587a0868675a784a274a054a573a7439243a0436542a34273427142604285327532843282714051853182315421732153214321502121303210
private theorem box21932_5_gram44_checked : box21932_5_gram44.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box21932_5_gram44_run (by decide +kernel)

def box21932_5_gram42 : Tree 12 := .split 18 0x86718132827171646142a042813282719460a27486726172607276427142704240515421 1 2 (90669700794332) box21932_5_gram43 box21932_5_gram44
private theorem box21932_5_gram42_checked : box21932_5_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box21932_5_gram42_run box21932_5_gram42_left_eq box21932_5_gram42_right_eq box21932_5_gram43_checked box21932_5_gram44_checked

private def box21932_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram41_right.bind (run row21932Orientation.signs 25 0xa086813286718271813282718132827194607164904361429460a164a0648672617260727642734261427042405154214321))).map Grid.toRows)
private def box21932_5_gram45_run0 : Option (Grid 12) := box21932_5_gram45_run0Rows.map Grid.ofRows
private theorem box21932_5_gram45_run0_eq : (box21932_5_gram41_right.bind (run row21932Orientation.signs 25 0xa086813286718271813282718132827194607164904361429460a164a0648672617260727642734261427042405154214321)) = box21932_5_gram45_run0 := by decide +kernel

private theorem box21932_5_gram45_run : box21932_5_gram41_right.bind (run row21932Orientation.signs 25 0xa086813286718271813282718132827194607164904361429460a164a0648672617260727642734261427042405154214321) = box21932_5_gram45_run0 :=
  box21932_5_gram45_run0_eq

private def box21932_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram45_run0 0 0 1 2 (90669700794332) false).map Grid.toRows)
private def box21932_5_gram45_left : Option (Grid 12) := box21932_5_gram45_leftRows.map Grid.ofRows
private theorem box21932_5_gram45_left_eq : splitChild? row21932Orientation.signs box21932_5_gram45_run0 0 0 1 2 (90669700794332) false = box21932_5_gram45_left := by decide +kernel

private def box21932_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram45_run0 0 0 1 2 (90669700794332) true).map Grid.toRows)
private def box21932_5_gram45_right : Option (Grid 12) := box21932_5_gram45_rightRows.map Grid.ofRows
private theorem box21932_5_gram45_right_eq : splitChild? row21932Orientation.signs box21932_5_gram45_run0 0 0 1 2 (90669700794332) true = box21932_5_gram45_right := by decide +kernel

private def box21932_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram45_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a05495439460a94095baa5b9a586a086a9b586749543904385328432867182716541a96094609540a586a065867490436072654271426142704285328432813282714051a54154215321432150213210))).map Grid.toRows)
private def box21932_5_gram46_run0 : Option (Grid 12) := box21932_5_gram46_run0Rows.map Grid.ofRows
private theorem box21932_5_gram46_run0_eq : (box21932_5_gram45_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a05495439460a94095baa5b9a586a086a9b586749543904385328432867182716541a96094609540a586a065867490436072654271426142704285328432813282714051a54154215321432150213210)) = box21932_5_gram46_run0 := by decide +kernel

private def box21932_5_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram46_run0.bind (run row21932Orientation.signs 11 0x40a9a096a9b5a05495439460a94095baa5b9a586a086))).map Grid.toRows)
private def box21932_5_gram46_run32 : Option (Grid 12) := box21932_5_gram46_run32Rows.map Grid.ofRows
private theorem box21932_5_gram46_run32_eq : (box21932_5_gram46_run0.bind (run row21932Orientation.signs 11 0x40a9a096a9b5a05495439460a94095baa5b9a586a086)) = box21932_5_gram46_run32 := by decide +kernel

private theorem box21932_5_gram46_run : box21932_5_gram45_left.bind (run row21932Orientation.signs 43 0x40a9a096a9b5a05495439460a94095baa5b9a586a086a9b586749543904385328432867182716541a96094609540a586a065867490436072654271426142704285328432813282714051a54154215321432150213210) = box21932_5_gram46_run32 :=
  run_from_eq row21932Orientation.signs 32 11 0x40a9a096a9b5a05495439460a94095baa5b9a586a086a9b586749543904385328432867182716541a96094609540a586a065867490436072654271426142704285328432813282714051a54154215321432150213210 box21932_5_gram46_run0_eq (box21932_5_gram46_run32_eq)

def box21932_5_gram46 : Tree 12 := .close 43 0x40a9a096a9b5a05495439460a94095baa5b9a586a086a9b586749543904385328432867182716541a96094609540a586a065867490436072654271426142704285328432813282714051a54154215321432150213210
private theorem box21932_5_gram46_checked : box21932_5_gram46.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box21932_5_gram46_run (by decide +kernel)

private def box21932_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram45_right.bind (run row21932Orientation.signs 32 0x9451954154a0549094609450a54095baa5b9a587a086a9b5a784a0549543914390436072853275328432703286718571827140519541542173215321432150219460a940a54021303210a0868675a0659043657260726542734271426142704285327532813282714051a541853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_5_gram47_run0 : Option (Grid 12) := box21932_5_gram47_run0Rows.map Grid.ofRows
private theorem box21932_5_gram47_run0_eq : (box21932_5_gram45_right.bind (run row21932Orientation.signs 32 0x9451954154a0549094609450a54095baa5b9a587a086a9b5a784a0549543914390436072853275328432703286718571827140519541542173215321432150219460a940a54021303210a0868675a0659043657260726542734271426142704285327532813282714051a541853182315421732153214321502121303210)) = box21932_5_gram47_run0 := by decide +kernel

private def box21932_5_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram47_run0.bind (run row21932Orientation.signs 31 0x9451954154a0549094609450a54095baa5b9a587a086a9b5a784a05495439143904360728532753284327032867185718271405195415421732153214321))).map Grid.toRows)
private def box21932_5_gram47_run32 : Option (Grid 12) := box21932_5_gram47_run32Rows.map Grid.ofRows
private theorem box21932_5_gram47_run32_eq : (box21932_5_gram47_run0.bind (run row21932Orientation.signs 31 0x9451954154a0549094609450a54095baa5b9a587a086a9b5a784a05495439143904360728532753284327032867185718271405195415421732153214321)) = box21932_5_gram47_run32 := by decide +kernel

private theorem box21932_5_gram47_run : box21932_5_gram45_right.bind (run row21932Orientation.signs 63 0x9451954154a0549094609450a54095baa5b9a587a086a9b5a784a0549543914390436072853275328432703286718571827140519541542173215321432150219460a940a54021303210a0868675a0659043657260726542734271426142704285327532813282714051a541853182315421732153214321502121303210) = box21932_5_gram47_run32 :=
  run_from_eq row21932Orientation.signs 32 31 0x9451954154a0549094609450a54095baa5b9a587a086a9b5a784a0549543914390436072853275328432703286718571827140519541542173215321432150219460a940a54021303210a0868675a0659043657260726542734271426142704285327532813282714051a541853182315421732153214321502121303210 box21932_5_gram47_run0_eq (box21932_5_gram47_run32_eq)

def box21932_5_gram47 : Tree 12 := .close 63 0x9451954154a0549094609450a54095baa5b9a587a086a9b5a784a0549543914390436072853275328432703286718571827140519541542173215321432150219460a940a54021303210a0868675a0659043657260726542734271426142704285327532813282714051a541853182315421732153214321502121303210
private theorem box21932_5_gram47_checked : box21932_5_gram47.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box21932_5_gram47_run (by decide +kernel)

def box21932_5_gram45 : Tree 12 := .split 25 0xa086813286718271813282718132827194607164904361429460a164a0648672617260727642734261427042405154214321 1 2 (90669700794332) box21932_5_gram46 box21932_5_gram47
private theorem box21932_5_gram45_checked : box21932_5_gram45.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box21932_5_gram45_run box21932_5_gram45_left_eq box21932_5_gram45_right_eq box21932_5_gram46_checked box21932_5_gram47_checked

def box21932_5_gram41 : Tree 12 := .split 2 0x54314321 2 4 (-73388309088894) box21932_5_gram42 box21932_5_gram45
private theorem box21932_5_gram41_checked : box21932_5_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram33_right = true :=
  Tree.checkToFrom_split_eq box21932_5_gram41_run box21932_5_gram41_left_eq box21932_5_gram41_right_eq box21932_5_gram42_checked box21932_5_gram45_checked

def box21932_5_gram33 : Tree 12 := .split 17 0x50213210803270328271732121303210813282718231213032102130321021303210 2 4 (-84269260059135) box21932_5_gram34 box21932_5_gram41
theorem box21932_5_gram33_checked : box21932_5_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box21932_5_gram33_run box21932_5_gram33_left_eq box21932_5_gram33_right_eq box21932_5_gram34_checked box21932_5_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
