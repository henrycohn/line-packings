module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram21_left.bind (run row18909Orientation.signs 8 0x91759062759191757591937592539153))).map Grid.toRows)
private def box18909_11_gram22_run0 : Option (Grid 12) := box18909_11_gram22_run0Rows.map Grid.ofRows
private theorem box18909_11_gram22_run0_eq : (box18909_11_gram21_left.bind (run row18909Orientation.signs 8 0x91759062759191757591937592539153)) = box18909_11_gram22_run0 := by decide +kernel

private theorem box18909_11_gram22_run : box18909_11_gram21_left.bind (run row18909Orientation.signs 8 0x91759062759191757591937592539153) = box18909_11_gram22_run0 :=
  box18909_11_gram22_run0_eq

private def box18909_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram22_run0 0 0 1 9 (63094475043911) false).map Grid.toRows)
private def box18909_11_gram22_left : Option (Grid 12) := box18909_11_gram22_leftRows.map Grid.ofRows
private theorem box18909_11_gram22_left_eq : splitChild? row18909Orientation.signs box18909_11_gram22_run0 0 0 1 9 (63094475043911) false = box18909_11_gram22_left := by decide +kernel

private def box18909_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram22_run0 0 0 1 9 (63094475043911) true).map Grid.toRows)
private def box18909_11_gram22_right : Option (Grid 12) := box18909_11_gram22_rightRows.map Grid.ofRows
private theorem box18909_11_gram22_right_eq : splitChild? row18909Orientation.signs box18909_11_gram22_run0 0 0 1 9 (63094475043911) true = box18909_11_gram22_right := by decide +kernel

private def box18909_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram22_left.bind (run row18909Orientation.signs 3 0x937561945391))).map Grid.toRows)
private def box18909_11_gram23_run0 : Option (Grid 12) := box18909_11_gram23_run0Rows.map Grid.ofRows
private theorem box18909_11_gram23_run0_eq : (box18909_11_gram22_left.bind (run row18909Orientation.signs 3 0x937561945391)) = box18909_11_gram23_run0 := by decide +kernel

private theorem box18909_11_gram23_run : box18909_11_gram22_left.bind (run row18909Orientation.signs 3 0x937561945391) = box18909_11_gram23_run0 :=
  box18909_11_gram23_run0_eq

private def box18909_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram23_run0 0 0 5 9 (-37477212365257) false).map Grid.toRows)
private def box18909_11_gram23_left : Option (Grid 12) := box18909_11_gram23_leftRows.map Grid.ofRows
private theorem box18909_11_gram23_left_eq : splitChild? row18909Orientation.signs box18909_11_gram23_run0 0 0 5 9 (-37477212365257) false = box18909_11_gram23_left := by decide +kernel

private def box18909_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram23_run0 0 0 5 9 (-37477212365257) true).map Grid.toRows)
private def box18909_11_gram23_right : Option (Grid 12) := box18909_11_gram23_rightRows.map Grid.ofRows
private theorem box18909_11_gram23_right_eq : splitChild? row18909Orientation.signs box18909_11_gram23_run0 0 0 5 9 (-37477212365257) true = box18909_11_gram23_right := by decide +kernel

private def box18909_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram23_left.bind (run row18909Orientation.signs 32 0x725391536571213032107296719593752153617295327691539193756193765392537253639253916390213032109253215390317296329571959375917592539532759153919351))).map Grid.toRows)
private def box18909_11_gram24_run0 : Option (Grid 12) := box18909_11_gram24_run0Rows.map Grid.ofRows
private theorem box18909_11_gram24_run0_eq : (box18909_11_gram23_left.bind (run row18909Orientation.signs 32 0x725391536571213032107296719593752153617295327691539193756193765392537253639253916390213032109253215390317296329571959375917592539532759153919351)) = box18909_11_gram24_run0 := by decide +kernel

private def box18909_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram24_run0.bind (run row18909Orientation.signs 4 0x7253915365712130))).map Grid.toRows)
private def box18909_11_gram24_run32 : Option (Grid 12) := box18909_11_gram24_run32Rows.map Grid.ofRows
private theorem box18909_11_gram24_run32_eq : (box18909_11_gram24_run0.bind (run row18909Orientation.signs 4 0x7253915365712130)) = box18909_11_gram24_run32 := by decide +kernel

private theorem box18909_11_gram24_run : box18909_11_gram23_left.bind (run row18909Orientation.signs 36 0x725391536571213032107296719593752153617295327691539193756193765392537253639253916390213032109253215390317296329571959375917592539532759153919351) = box18909_11_gram24_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x725391536571213032107296719593752153617295327691539193756193765392537253639253916390213032109253215390317296329571959375917592539532759153919351 box18909_11_gram24_run0_eq (box18909_11_gram24_run32_eq)

private def box18909_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram24_run32 0 0 1 9 (42381190586928) false).map Grid.toRows)
private def box18909_11_gram24_left : Option (Grid 12) := box18909_11_gram24_leftRows.map Grid.ofRows
private theorem box18909_11_gram24_left_eq : splitChild? row18909Orientation.signs box18909_11_gram24_run32 0 0 1 9 (42381190586928) false = box18909_11_gram24_left := by decide +kernel

private def box18909_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram24_run32 0 0 1 9 (42381190586928) true).map Grid.toRows)
private def box18909_11_gram24_right : Option (Grid 12) := box18909_11_gram24_rightRows.map Grid.ofRows
private theorem box18909_11_gram24_right_eq : splitChild? row18909Orientation.signs box18909_11_gram24_run32 0 0 1 9 (42381190586928) true = box18909_11_gram24_right := by decide +kernel

private def box18909_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram24_left.bind (run row18909Orientation.signs 27 0x965265323210659763972196219593759253617295327691539172913210729621962195937561949253617295327691759153913210))).map Grid.toRows)
private def box18909_11_gram25_run0 : Option (Grid 12) := box18909_11_gram25_run0Rows.map Grid.ofRows
private theorem box18909_11_gram25_run0_eq : (box18909_11_gram24_left.bind (run row18909Orientation.signs 27 0x965265323210659763972196219593759253617295327691539172913210729621962195937561949253617295327691759153913210)) = box18909_11_gram25_run0 := by decide +kernel

private theorem box18909_11_gram25_run : box18909_11_gram24_left.bind (run row18909Orientation.signs 27 0x965265323210659763972196219593759253617295327691539172913210729621962195937561949253617295327691759153913210) = box18909_11_gram25_run0 :=
  box18909_11_gram25_run0_eq

def box18909_11_gram25 : Tree 12 := .close 27 0x965265323210659763972196219593759253617295327691539172913210729621962195937561949253617295327691759153913210
private theorem box18909_11_gram25_checked : box18909_11_gram25.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram25_run (by decide +kernel)

private def box18909_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram24_right.bind (run row18909Orientation.signs 3 0x957353919351))).map Grid.toRows)
private def box18909_11_gram26_run0 : Option (Grid 12) := box18909_11_gram26_run0Rows.map Grid.ofRows
private theorem box18909_11_gram26_run0_eq : (box18909_11_gram24_right.bind (run row18909Orientation.signs 3 0x957353919351)) = box18909_11_gram26_run0 := by decide +kernel

private theorem box18909_11_gram26_run : box18909_11_gram24_right.bind (run row18909Orientation.signs 3 0x957353919351) = box18909_11_gram26_run0 :=
  box18909_11_gram26_run0_eq

def box18909_11_gram26 : Tree 12 := .close 3 0x957353919351
private theorem box18909_11_gram26_checked : box18909_11_gram26.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram26_run (by decide +kernel)

def box18909_11_gram24 : Tree 12 := .split 36 0x725391536571213032107296719593752153617295327691539193756193765392537253639253916390213032109253215390317296329571959375917592539532759153919351 1 9 (42381190586928) box18909_11_gram25 box18909_11_gram26
private theorem box18909_11_gram24_checked : box18909_11_gram24.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram24_run box18909_11_gram24_left_eq box18909_11_gram24_right_eq box18909_11_gram25_checked box18909_11_gram26_checked

private def box18909_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram23_right.bind (run row18909Orientation.signs 9 0xb5a9b2967253a97163203210b9a5a1952153))).map Grid.toRows)
private def box18909_11_gram27_run0 : Option (Grid 12) := box18909_11_gram27_run0Rows.map Grid.ofRows
private theorem box18909_11_gram27_run0_eq : (box18909_11_gram23_right.bind (run row18909Orientation.signs 9 0xb5a9b2967253a97163203210b9a5a1952153)) = box18909_11_gram27_run0 := by decide +kernel

private theorem box18909_11_gram27_run : box18909_11_gram23_right.bind (run row18909Orientation.signs 9 0xb5a9b2967253a97163203210b9a5a1952153) = box18909_11_gram27_run0 :=
  box18909_11_gram27_run0_eq

private def box18909_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram27_run0 0 0 3 9 (-68008332859731) false).map Grid.toRows)
private def box18909_11_gram27_left : Option (Grid 12) := box18909_11_gram27_leftRows.map Grid.ofRows
private theorem box18909_11_gram27_left_eq : splitChild? row18909Orientation.signs box18909_11_gram27_run0 0 0 3 9 (-68008332859731) false = box18909_11_gram27_left := by decide +kernel

private def box18909_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram27_run0 0 0 3 9 (-68008332859731) true).map Grid.toRows)
private def box18909_11_gram27_right : Option (Grid 12) := box18909_11_gram27_rightRows.map Grid.ofRows
private theorem box18909_11_gram27_right_eq : splitChild? row18909Orientation.signs box18909_11_gram27_run0 0 0 3 9 (-68008332859731) true = box18909_11_gram27_right := by decide +kernel

private def box18909_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram27_left.bind (run row18909Orientation.signs 2 0x63979253))).map Grid.toRows)
private def box18909_11_gram28_run0 : Option (Grid 12) := box18909_11_gram28_run0Rows.map Grid.ofRows
private theorem box18909_11_gram28_run0_eq : (box18909_11_gram27_left.bind (run row18909Orientation.signs 2 0x63979253)) = box18909_11_gram28_run0 := by decide +kernel

private theorem box18909_11_gram28_run : box18909_11_gram27_left.bind (run row18909Orientation.signs 2 0x63979253) = box18909_11_gram28_run0 :=
  box18909_11_gram28_run0_eq

private def box18909_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram28_run0 0 0 1 9 (44295222724504) false).map Grid.toRows)
private def box18909_11_gram28_left : Option (Grid 12) := box18909_11_gram28_leftRows.map Grid.ofRows
private theorem box18909_11_gram28_left_eq : splitChild? row18909Orientation.signs box18909_11_gram28_run0 0 0 1 9 (44295222724504) false = box18909_11_gram28_left := by decide +kernel

private def box18909_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram28_run0 0 0 1 9 (44295222724504) true).map Grid.toRows)
private def box18909_11_gram28_right : Option (Grid 12) := box18909_11_gram28_rightRows.map Grid.ofRows
private theorem box18909_11_gram28_right_eq : splitChild? row18909Orientation.signs box18909_11_gram28_run0 0 0 1 9 (44295222724504) true = box18909_11_gram28_right := by decide +kernel

private def box18909_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram28_left.bind (run row18909Orientation.signs 32 0x65838563853265328541812063b885b682b6b2962196b986639561959865b365b265985381434382b562653242518541823186402130321085b682b65496b29642962196b9a5649563956195b265b56260526532405186316031213032105496b2962196b9a564956395619564539253b562653221303210219663956195653265912130321021966172769121303210725321536172769121303210729676936193925372532153814363924351503163902130321061949253215360925491539143919031))).map Grid.toRows)
private def box18909_11_gram29_run0 : Option (Grid 12) := box18909_11_gram29_run0Rows.map Grid.ofRows
private theorem box18909_11_gram29_run0_eq : (box18909_11_gram28_left.bind (run row18909Orientation.signs 32 0x65838563853265328541812063b885b682b6b2962196b986639561959865b365b265985381434382b562653242518541823186402130321085b682b65496b29642962196b9a5649563956195b265b56260526532405186316031213032105496b2962196b9a564956395619564539253b562653221303210219663956195653265912130321021966172769121303210725321536172769121303210729676936193925372532153814363924351503163902130321061949253215360925491539143919031)) = box18909_11_gram29_run0 := by decide +kernel

private def box18909_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram29_run0.bind (run row18909Orientation.signs 32 0x65838563853265328541812063b885b682b6b2962196b986639561959865b365b265985381434382b562653242518541823186402130321085b682b65496b29642962196b9a5649563956195b265b56260526532405186316031213032105496b2962196b9a564956395619564539253b5626532213032102196639561956532659121303210))).map Grid.toRows)
private def box18909_11_gram29_run32 : Option (Grid 12) := box18909_11_gram29_run32Rows.map Grid.ofRows
private theorem box18909_11_gram29_run32_eq : (box18909_11_gram29_run0.bind (run row18909Orientation.signs 32 0x65838563853265328541812063b885b682b6b2962196b986639561959865b365b265985381434382b562653242518541823186402130321085b682b65496b29642962196b9a5649563956195b265b56260526532405186316031213032105496b2962196b9a564956395619564539253b5626532213032102196639561956532659121303210)) = box18909_11_gram29_run32 := by decide +kernel

private def box18909_11_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram29_run32.bind (run row18909Orientation.signs 32 0x65838563853265328541812063b885b682b6b2962196b986639561959865b365b265985381434382b562653242518541823186402130321085b682b65496b29642962196b9a5))).map Grid.toRows)
private def box18909_11_gram29_run64 : Option (Grid 12) := box18909_11_gram29_run64Rows.map Grid.ofRows
private theorem box18909_11_gram29_run64_eq : (box18909_11_gram29_run32.bind (run row18909Orientation.signs 32 0x65838563853265328541812063b885b682b6b2962196b986639561959865b365b265985381434382b562653242518541823186402130321085b682b65496b29642962196b9a5)) = box18909_11_gram29_run64 := by decide +kernel

private def box18909_11_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram29_run64.bind (run row18909Orientation.signs 3 0x658385638532))).map Grid.toRows)
private def box18909_11_gram29_run96 : Option (Grid 12) := box18909_11_gram29_run96Rows.map Grid.ofRows
private theorem box18909_11_gram29_run96_eq : (box18909_11_gram29_run64.bind (run row18909Orientation.signs 3 0x658385638532)) = box18909_11_gram29_run96 := by decide +kernel

private theorem box18909_11_gram29_run : box18909_11_gram28_left.bind (run row18909Orientation.signs 99 0x65838563853265328541812063b885b682b6b2962196b986639561959865b365b265985381434382b562653242518541823186402130321085b682b65496b29642962196b9a5649563956195b265b56260526532405186316031213032105496b2962196b9a564956395619564539253b562653221303210219663956195653265912130321021966172769121303210725321536172769121303210729676936193925372532153814363924351503163902130321061949253215360925491539143919031) = box18909_11_gram29_run96 :=
  run_from_eq row18909Orientation.signs 32 67 0x65838563853265328541812063b885b682b6b2962196b986639561959865b365b265985381434382b562653242518541823186402130321085b682b65496b29642962196b9a5649563956195b265b56260526532405186316031213032105496b2962196b9a564956395619564539253b562653221303210219663956195653265912130321021966172769121303210725321536172769121303210729676936193925372532153814363924351503163902130321061949253215360925491539143919031 box18909_11_gram29_run0_eq (run_from_eq row18909Orientation.signs 32 35 0x65838563853265328541812063b885b682b6b2962196b986639561959865b365b265985381434382b562653242518541823186402130321085b682b65496b29642962196b9a5649563956195b265b56260526532405186316031213032105496b2962196b9a564956395619564539253b5626532213032102196639561956532659121303210 box18909_11_gram29_run32_eq (run_from_eq row18909Orientation.signs 32 3 0x65838563853265328541812063b885b682b6b2962196b986639561959865b365b265985381434382b562653242518541823186402130321085b682b65496b29642962196b9a5 box18909_11_gram29_run64_eq (box18909_11_gram29_run96_eq)))

def box18909_11_gram29 : Tree 12 := .close 99 0x65838563853265328541812063b885b682b6b2962196b986639561959865b365b265985381434382b562653242518541823186402130321085b682b65496b29642962196b9a5649563956195b265b56260526532405186316031213032105496b2962196b9a564956395619564539253b562653221303210219663956195653265912130321021966172769121303210725321536172769121303210729676936193925372532153814363924351503163902130321061949253215360925491539143919031
private theorem box18909_11_gram29_checked : box18909_11_gram29.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram29_run (by decide +kernel)

private def box18909_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram28_right.bind (run row18909Orientation.signs 18 0x653265916391652061946493619363926092435150316390925390535491539193519051))).map Grid.toRows)
private def box18909_11_gram30_run0 : Option (Grid 12) := box18909_11_gram30_run0Rows.map Grid.ofRows
private theorem box18909_11_gram30_run0_eq : (box18909_11_gram28_right.bind (run row18909Orientation.signs 18 0x653265916391652061946493619363926092435150316390925390535491539193519051)) = box18909_11_gram30_run0 := by decide +kernel

private theorem box18909_11_gram30_run : box18909_11_gram28_right.bind (run row18909Orientation.signs 18 0x653265916391652061946493619363926092435150316390925390535491539193519051) = box18909_11_gram30_run0 :=
  box18909_11_gram30_run0_eq

def box18909_11_gram30 : Tree 12 := .close 18 0x653265916391652061946493619363926092435150316390925390535491539193519051
private theorem box18909_11_gram30_checked : box18909_11_gram30.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram30_run (by decide +kernel)

def box18909_11_gram28 : Tree 12 := .split 2 0x63979253 1 9 (44295222724504) box18909_11_gram29 box18909_11_gram30
private theorem box18909_11_gram28_checked : box18909_11_gram28.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram28_run box18909_11_gram28_left_eq box18909_11_gram28_right_eq box18909_11_gram29_checked box18909_11_gram30_checked

private def box18909_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram27_right.bind (run row18909Orientation.signs 12 0x617276916172769172967693639263906120609292539031))).map Grid.toRows)
private def box18909_11_gram31_run0 : Option (Grid 12) := box18909_11_gram31_run0Rows.map Grid.ofRows
private theorem box18909_11_gram31_run0_eq : (box18909_11_gram27_right.bind (run row18909Orientation.signs 12 0x617276916172769172967693639263906120609292539031)) = box18909_11_gram31_run0 := by decide +kernel

private theorem box18909_11_gram31_run : box18909_11_gram27_right.bind (run row18909Orientation.signs 12 0x617276916172769172967693639263906120609292539031) = box18909_11_gram31_run0 :=
  box18909_11_gram31_run0_eq

private def box18909_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram31_run0 0 0 1 9 (44295222724504) false).map Grid.toRows)
private def box18909_11_gram31_left : Option (Grid 12) := box18909_11_gram31_leftRows.map Grid.ofRows
private theorem box18909_11_gram31_left_eq : splitChild? row18909Orientation.signs box18909_11_gram31_run0 0 0 1 9 (44295222724504) false = box18909_11_gram31_left := by decide +kernel

private def box18909_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram31_run0 0 0 1 9 (44295222724504) true).map Grid.toRows)
private def box18909_11_gram31_right : Option (Grid 12) := box18909_11_gram31_rightRows.map Grid.ofRows
private theorem box18909_11_gram31_right_eq : splitChild? row18909Orientation.signs box18909_11_gram31_run0 0 0 1 9 (44295222724504) true = box18909_11_gram31_right := by decide +kernel

private def box18909_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram31_left.bind (run row18909Orientation.signs 3 0x854161945491))).map Grid.toRows)
private def box18909_11_gram32_run0 : Option (Grid 12) := box18909_11_gram32_run0Rows.map Grid.ofRows
private theorem box18909_11_gram32_run0_eq : (box18909_11_gram31_left.bind (run row18909Orientation.signs 3 0x854161945491)) = box18909_11_gram32_run0 := by decide +kernel

private theorem box18909_11_gram32_run : box18909_11_gram31_left.bind (run row18909Orientation.signs 3 0x854161945491) = box18909_11_gram32_run0 :=
  box18909_11_gram32_run0_eq

private def box18909_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram32_run0 0 0 5 9 (-20587328611034) false).map Grid.toRows)
private def box18909_11_gram32_left : Option (Grid 12) := box18909_11_gram32_leftRows.map Grid.ofRows
private theorem box18909_11_gram32_left_eq : splitChild? row18909Orientation.signs box18909_11_gram32_run0 0 0 5 9 (-20587328611034) false = box18909_11_gram32_left := by decide +kernel

private def box18909_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram32_run0 0 0 5 9 (-20587328611034) true).map Grid.toRows)
private def box18909_11_gram32_right : Option (Grid 12) := box18909_11_gram32_rightRows.map Grid.ofRows
private theorem box18909_11_gram32_right_eq : splitChild? row18909Orientation.signs box18909_11_gram32_run0 0 0 5 9 (-20587328611034) true = box18909_11_gram32_right := by decide +kernel

private def box18909_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram32_left.bind (run row18909Orientation.signs 32 0x72962196925372536172769121303210729621969253725361727691213032107296219692537253617276915031213032107296219692537253617221303210729621969253725361727691539121303210729621969375925372536172213032102196725361727691539121303210729621969375925372536172769153914351213032107296937592537253215361727691549153912130))).map Grid.toRows)
private def box18909_11_gram33_run0 : Option (Grid 12) := box18909_11_gram33_run0Rows.map Grid.ofRows
private theorem box18909_11_gram33_run0_eq : (box18909_11_gram32_left.bind (run row18909Orientation.signs 32 0x72962196925372536172769121303210729621969253725361727691213032107296219692537253617276915031213032107296219692537253617221303210729621969253725361727691539121303210729621969375925372536172213032102196725361727691539121303210729621969375925372536172769153914351213032107296937592537253215361727691549153912130)) = box18909_11_gram33_run0 := by decide +kernel

private def box18909_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram33_run0.bind (run row18909Orientation.signs 32 0x729621969253725361727691213032107296219692537253617276912130321072962196925372536172769150312130321072962196925372536172213032107296219692537253617276915391213032107296219693759253))).map Grid.toRows)
private def box18909_11_gram33_run32 : Option (Grid 12) := box18909_11_gram33_run32Rows.map Grid.ofRows
private theorem box18909_11_gram33_run32_eq : (box18909_11_gram33_run0.bind (run row18909Orientation.signs 32 0x729621969253725361727691213032107296219692537253617276912130321072962196925372536172769150312130321072962196925372536172213032107296219692537253617276915391213032107296219693759253)) = box18909_11_gram33_run32 := by decide +kernel

private def box18909_11_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram33_run32.bind (run row18909Orientation.signs 13 0x7296219692537253617276912130321072962196925372536172))).map Grid.toRows)
private def box18909_11_gram33_run64 : Option (Grid 12) := box18909_11_gram33_run64Rows.map Grid.ofRows
private theorem box18909_11_gram33_run64_eq : (box18909_11_gram33_run32.bind (run row18909Orientation.signs 13 0x7296219692537253617276912130321072962196925372536172)) = box18909_11_gram33_run64 := by decide +kernel

private theorem box18909_11_gram33_run : box18909_11_gram32_left.bind (run row18909Orientation.signs 77 0x72962196925372536172769121303210729621969253725361727691213032107296219692537253617276915031213032107296219692537253617221303210729621969253725361727691539121303210729621969375925372536172213032102196725361727691539121303210729621969375925372536172769153914351213032107296937592537253215361727691549153912130) = box18909_11_gram33_run64 :=
  run_from_eq row18909Orientation.signs 32 45 0x72962196925372536172769121303210729621969253725361727691213032107296219692537253617276915031213032107296219692537253617221303210729621969253725361727691539121303210729621969375925372536172213032102196725361727691539121303210729621969375925372536172769153914351213032107296937592537253215361727691549153912130 box18909_11_gram33_run0_eq (run_from_eq row18909Orientation.signs 32 13 0x729621969253725361727691213032107296219692537253617276912130321072962196925372536172769150312130321072962196925372536172213032107296219692537253617276915391213032107296219693759253 box18909_11_gram33_run32_eq (box18909_11_gram33_run64_eq))

private def box18909_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram33_run64 0 0 3 9 (-55840165523985) false).map Grid.toRows)
private def box18909_11_gram33_left : Option (Grid 12) := box18909_11_gram33_leftRows.map Grid.ofRows
private theorem box18909_11_gram33_left_eq : splitChild? row18909Orientation.signs box18909_11_gram33_run64 0 0 3 9 (-55840165523985) false = box18909_11_gram33_left := by decide +kernel

private def box18909_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram33_run64 0 0 3 9 (-55840165523985) true).map Grid.toRows)
private def box18909_11_gram33_right : Option (Grid 12) := box18909_11_gram33_rightRows.map Grid.ofRows
private theorem box18909_11_gram33_right_eq : splitChild? row18909Orientation.signs box18909_11_gram33_run64 0 0 3 9 (-55840165523985) true = box18909_11_gram33_right := by decide +kernel

private def box18909_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram33_left.bind (run row18909Orientation.signs 32 0x85328591983182319860856081302130321082962196619598658594819460849864806460526532405164808640213032105496219686956495619586756084986487938673605265328760984085402130321021967695649563956195605265326591503140313210639721968793759364937093617263527691659153914391903121303210))).map Grid.toRows)
private def box18909_11_gram34_run0 : Option (Grid 12) := box18909_11_gram34_run0Rows.map Grid.ofRows
private theorem box18909_11_gram34_run0_eq : (box18909_11_gram33_left.bind (run row18909Orientation.signs 32 0x85328591983182319860856081302130321082962196619598658594819460849864806460526532405164808640213032105496219686956495619586756084986487938673605265328760984085402130321021967695649563956195605265326591503140313210639721968793759364937093617263527691659153914391903121303210)) = box18909_11_gram34_run0 := by decide +kernel

private def box18909_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram34_run0.bind (run row18909Orientation.signs 32 0x853285919831823198608560813021303210829621966195986585948194608498648064605265324051648086402130321054962196869564956195867560849864879386736052))).map Grid.toRows)
private def box18909_11_gram34_run32 : Option (Grid 12) := box18909_11_gram34_run32Rows.map Grid.ofRows
private theorem box18909_11_gram34_run32_eq : (box18909_11_gram34_run0.bind (run row18909Orientation.signs 32 0x853285919831823198608560813021303210829621966195986585948194608498648064605265324051648086402130321054962196869564956195867560849864879386736052)) = box18909_11_gram34_run32 := by decide +kernel

private def box18909_11_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram34_run32.bind (run row18909Orientation.signs 4 0x8532859198318231))).map Grid.toRows)
private def box18909_11_gram34_run64 : Option (Grid 12) := box18909_11_gram34_run64Rows.map Grid.ofRows
private theorem box18909_11_gram34_run64_eq : (box18909_11_gram34_run32.bind (run row18909Orientation.signs 4 0x8532859198318231)) = box18909_11_gram34_run64 := by decide +kernel

private theorem box18909_11_gram34_run : box18909_11_gram33_left.bind (run row18909Orientation.signs 68 0x85328591983182319860856081302130321082962196619598658594819460849864806460526532405164808640213032105496219686956495619586756084986487938673605265328760984085402130321021967695649563956195605265326591503140313210639721968793759364937093617263527691659153914391903121303210) = box18909_11_gram34_run64 :=
  run_from_eq row18909Orientation.signs 32 36 0x85328591983182319860856081302130321082962196619598658594819460849864806460526532405164808640213032105496219686956495619586756084986487938673605265328760984085402130321021967695649563956195605265326591503140313210639721968793759364937093617263527691659153914391903121303210 box18909_11_gram34_run0_eq (run_from_eq row18909Orientation.signs 32 4 0x853285919831823198608560813021303210829621966195986585948194608498648064605265324051648086402130321054962196869564956195867560849864879386736052 box18909_11_gram34_run32_eq (box18909_11_gram34_run64_eq))

def box18909_11_gram34 : Tree 12 := .close 68 0x85328591983182319860856081302130321082962196619598658594819460849864806460526532405164808640213032105496219686956495619586756084986487938673605265328760984085402130321021967695649563956195605265326591503140313210639721968793759364937093617263527691659153914391903121303210
private theorem box18909_11_gram34_checked : box18909_11_gram34.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram34_run (by decide +kernel)

private def box18909_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram33_right.bind (run row18909Orientation.signs 14 0x65726172725321303210539775937293719321939253769165916491))).map Grid.toRows)
private def box18909_11_gram35_run0 : Option (Grid 12) := box18909_11_gram35_run0Rows.map Grid.ofRows
private theorem box18909_11_gram35_run0_eq : (box18909_11_gram33_right.bind (run row18909Orientation.signs 14 0x65726172725321303210539775937293719321939253769165916491)) = box18909_11_gram35_run0 := by decide +kernel

private theorem box18909_11_gram35_run : box18909_11_gram33_right.bind (run row18909Orientation.signs 14 0x65726172725321303210539775937293719321939253769165916491) = box18909_11_gram35_run0 :=
  box18909_11_gram35_run0_eq

private def box18909_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram35_run0 0 0 1 9 (34895596564801) false).map Grid.toRows)
private def box18909_11_gram35_left : Option (Grid 12) := box18909_11_gram35_leftRows.map Grid.ofRows
private theorem box18909_11_gram35_left_eq : splitChild? row18909Orientation.signs box18909_11_gram35_run0 0 0 1 9 (34895596564801) false = box18909_11_gram35_left := by decide +kernel

private def box18909_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram35_run0 0 0 1 9 (34895596564801) true).map Grid.toRows)
private def box18909_11_gram35_right : Option (Grid 12) := box18909_11_gram35_rightRows.map Grid.ofRows
private theorem box18909_11_gram35_right_eq : splitChild? row18909Orientation.signs box18909_11_gram35_run0 0 0 1 9 (34895596564801) true = box18909_11_gram35_right := by decide +kernel

private def box18909_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram35_left.bind (run row18909Orientation.signs 32 0x9862983282318640213032108296819664959875647575932193925361726052653276916591639153914091983186319031503186708760874085402130321063977296749593756194719321937093925372538143617260527691659154916391539143914091903121303210))).map Grid.toRows)
private def box18909_11_gram36_run0 : Option (Grid 12) := box18909_11_gram36_run0Rows.map Grid.ofRows
private theorem box18909_11_gram36_run0_eq : (box18909_11_gram35_left.bind (run row18909Orientation.signs 32 0x9862983282318640213032108296819664959875647575932193925361726052653276916591639153914091983186319031503186708760874085402130321063977296749593756194719321937093925372538143617260527691659154916391539143914091903121303210)) = box18909_11_gram36_run0 := by decide +kernel

private def box18909_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram36_run0.bind (run row18909Orientation.signs 23 0x98629832823186402130321082968196649598756475759321939253617260526532769165916391539140919831))).map Grid.toRows)
private def box18909_11_gram36_run32 : Option (Grid 12) := box18909_11_gram36_run32Rows.map Grid.ofRows
private theorem box18909_11_gram36_run32_eq : (box18909_11_gram36_run0.bind (run row18909Orientation.signs 23 0x98629832823186402130321082968196649598756475759321939253617260526532769165916391539140919831)) = box18909_11_gram36_run32 := by decide +kernel

private theorem box18909_11_gram36_run : box18909_11_gram35_left.bind (run row18909Orientation.signs 55 0x9862983282318640213032108296819664959875647575932193925361726052653276916591639153914091983186319031503186708760874085402130321063977296749593756194719321937093925372538143617260527691659154916391539143914091903121303210) = box18909_11_gram36_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0x9862983282318640213032108296819664959875647575932193925361726052653276916591639153914091983186319031503186708760874085402130321063977296749593756194719321937093925372538143617260527691659154916391539143914091903121303210 box18909_11_gram36_run0_eq (box18909_11_gram36_run32_eq)

def box18909_11_gram36 : Tree 12 := .close 55 0x9862983282318640213032108296819664959875647575932193925361726052653276916591639153914091983186319031503186708760874085402130321063977296749593756194719321937093925372538143617260527691659154916391539143914091903121303210
private theorem box18909_11_gram36_checked : box18909_11_gram36.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram36_run (by decide +kernel)

private def box18909_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram35_right.bind (run row18909Orientation.signs 3 0x312021966194))).map Grid.toRows)
private def box18909_11_gram37_run0 : Option (Grid 12) := box18909_11_gram37_run0Rows.map Grid.ofRows
private theorem box18909_11_gram37_run0_eq : (box18909_11_gram35_right.bind (run row18909Orientation.signs 3 0x312021966194)) = box18909_11_gram37_run0 := by decide +kernel

private theorem box18909_11_gram37_run : box18909_11_gram35_right.bind (run row18909Orientation.signs 3 0x312021966194) = box18909_11_gram37_run0 :=
  box18909_11_gram37_run0_eq

def box18909_11_gram37 : Tree 12 := .close 3 0x312021966194
private theorem box18909_11_gram37_checked : box18909_11_gram37.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram37_run (by decide +kernel)

def box18909_11_gram35 : Tree 12 := .split 14 0x65726172725321303210539775937293719321939253769165916491 1 9 (34895596564801) box18909_11_gram36 box18909_11_gram37
private theorem box18909_11_gram35_checked : box18909_11_gram35.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram35_run box18909_11_gram35_left_eq box18909_11_gram35_right_eq box18909_11_gram36_checked box18909_11_gram37_checked

def box18909_11_gram33 : Tree 12 := .split 77 0x72962196925372536172769121303210729621969253725361727691213032107296219692537253617276915031213032107296219692537253617221303210729621969253725361727691539121303210729621969375925372536172213032102196725361727691539121303210729621969375925372536172769153914351213032107296937592537253215361727691549153912130 3 9 (-55840165523985) box18909_11_gram34 box18909_11_gram35
private theorem box18909_11_gram33_checked : box18909_11_gram33.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram33_run box18909_11_gram33_left_eq box18909_11_gram33_right_eq box18909_11_gram34_checked box18909_11_gram35_checked

private def box18909_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram32_right.bind (run row18909Orientation.signs 1 0x4351))).map Grid.toRows)
private def box18909_11_gram38_run0 : Option (Grid 12) := box18909_11_gram38_run0Rows.map Grid.ofRows
private theorem box18909_11_gram38_run0_eq : (box18909_11_gram32_right.bind (run row18909Orientation.signs 1 0x4351)) = box18909_11_gram38_run0 := by decide +kernel

private theorem box18909_11_gram38_run : box18909_11_gram32_right.bind (run row18909Orientation.signs 1 0x4351) = box18909_11_gram38_run0 :=
  box18909_11_gram38_run0_eq

private def box18909_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram38_run0 0 0 3 9 (-51905396294658) false).map Grid.toRows)
private def box18909_11_gram38_left : Option (Grid 12) := box18909_11_gram38_leftRows.map Grid.ofRows
private theorem box18909_11_gram38_left_eq : splitChild? row18909Orientation.signs box18909_11_gram38_run0 0 0 3 9 (-51905396294658) false = box18909_11_gram38_left := by decide +kernel

private def box18909_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram38_run0 0 0 3 9 (-51905396294658) true).map Grid.toRows)
private def box18909_11_gram38_right : Option (Grid 12) := box18909_11_gram38_rightRows.map Grid.ofRows
private theorem box18909_11_gram38_right_eq : splitChild? row18909Orientation.signs box18909_11_gram38_run0 0 0 3 9 (-51905396294658) true = box18909_11_gram38_right := by decide +kernel

private def box18909_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram38_left.bind (run row18909Orientation.signs 32 0x72962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729672939253215361727691213032106397729671939253725321535391))).map Grid.toRows)
private def box18909_11_gram39_run0 : Option (Grid 12) := box18909_11_gram39_run0Rows.map Grid.ofRows
private theorem box18909_11_gram39_run0_eq : (box18909_11_gram38_left.bind (run row18909Orientation.signs 32 0x72962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729672939253215361727691213032106397729671939253725321535391)) = box18909_11_gram39_run0 := by decide +kernel

private def box18909_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram39_run0.bind (run row18909Orientation.signs 32 0x729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130))).map Grid.toRows)
private def box18909_11_gram39_run32 : Option (Grid 12) := box18909_11_gram39_run32Rows.map Grid.ofRows
private theorem box18909_11_gram39_run32_eq : (box18909_11_gram39_run0.bind (run row18909Orientation.signs 32 0x729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130)) = box18909_11_gram39_run32 := by decide +kernel

private def box18909_11_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram39_run32.bind (run row18909Orientation.signs 31 0x7296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130))).map Grid.toRows)
private def box18909_11_gram39_run64 : Option (Grid 12) := box18909_11_gram39_run64Rows.map Grid.ofRows
private theorem box18909_11_gram39_run64_eq : (box18909_11_gram39_run32.bind (run row18909Orientation.signs 31 0x7296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130)) = box18909_11_gram39_run64 := by decide +kernel

private theorem box18909_11_gram39_run : box18909_11_gram38_left.bind (run row18909Orientation.signs 95 0x72962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729672939253215361727691213032106397729671939253725321535391) = box18909_11_gram39_run64 :=
  run_from_eq row18909Orientation.signs 32 63 0x72962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729672939253215361727691213032106397729671939253725321535391 box18909_11_gram39_run0_eq (run_from_eq row18909Orientation.signs 32 31 0x729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130 box18909_11_gram39_run32_eq (box18909_11_gram39_run64_eq))

private def box18909_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram39_run64 0 0 1 9 (34895596564801) false).map Grid.toRows)
private def box18909_11_gram39_left : Option (Grid 12) := box18909_11_gram39_leftRows.map Grid.ofRows
private theorem box18909_11_gram39_left_eq : splitChild? row18909Orientation.signs box18909_11_gram39_run64 0 0 1 9 (34895596564801) false = box18909_11_gram39_left := by decide +kernel

private def box18909_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram39_run64 0 0 1 9 (34895596564801) true).map Grid.toRows)
private def box18909_11_gram39_right : Option (Grid 12) := box18909_11_gram39_rightRows.map Grid.ofRows
private theorem box18909_11_gram39_right_eq : splitChild? row18909Orientation.signs box18909_11_gram39_run64 0 0 1 9 (34895596564801) true = box18909_11_gram39_right := by decide +kernel

private def box18909_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram39_left.bind (run row18909Orientation.signs 32 0x918398628132823186402130321082962196869564956195869485949853925381436052653265914351405185419831503121303210219664956395859481946194985385436172653276916591649154915391439121303210))).map Grid.toRows)
private def box18909_11_gram40_run0 : Option (Grid 12) := box18909_11_gram40_run0Rows.map Grid.ofRows
private theorem box18909_11_gram40_run0_eq : (box18909_11_gram39_left.bind (run row18909Orientation.signs 32 0x918398628132823186402130321082962196869564956195869485949853925381436052653265914351405185419831503121303210219664956395859481946194985385436172653276916591649154915391439121303210)) = box18909_11_gram40_run0 := by decide +kernel

private def box18909_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram40_run0.bind (run row18909Orientation.signs 13 0x9183986281328231864021303210829621968695649561958694))).map Grid.toRows)
private def box18909_11_gram40_run32 : Option (Grid 12) := box18909_11_gram40_run32Rows.map Grid.ofRows
private theorem box18909_11_gram40_run32_eq : (box18909_11_gram40_run0.bind (run row18909Orientation.signs 13 0x9183986281328231864021303210829621968695649561958694)) = box18909_11_gram40_run32 := by decide +kernel

private theorem box18909_11_gram40_run : box18909_11_gram39_left.bind (run row18909Orientation.signs 45 0x918398628132823186402130321082962196869564956195869485949853925381436052653265914351405185419831503121303210219664956395859481946194985385436172653276916591649154915391439121303210) = box18909_11_gram40_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x918398628132823186402130321082962196869564956195869485949853925381436052653265914351405185419831503121303210219664956395859481946194985385436172653276916591649154915391439121303210 box18909_11_gram40_run0_eq (box18909_11_gram40_run32_eq)

def box18909_11_gram40 : Tree 12 := .close 45 0x918398628132823186402130321082962196869564956195869485949853925381436052653265914351405185419831503121303210219664956395859481946194985385436172653276916591649154915391439121303210
private theorem box18909_11_gram40_checked : box18909_11_gram40.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram40_run (by decide +kernel)

private def box18909_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram39_right.bind (run row18909Orientation.signs 4 0x3120219661946491))).map Grid.toRows)
private def box18909_11_gram41_run0 : Option (Grid 12) := box18909_11_gram41_run0Rows.map Grid.ofRows
private theorem box18909_11_gram41_run0_eq : (box18909_11_gram39_right.bind (run row18909Orientation.signs 4 0x3120219661946491)) = box18909_11_gram41_run0 := by decide +kernel

private theorem box18909_11_gram41_run : box18909_11_gram39_right.bind (run row18909Orientation.signs 4 0x3120219661946491) = box18909_11_gram41_run0 :=
  box18909_11_gram41_run0_eq

def box18909_11_gram41 : Tree 12 := .close 4 0x3120219661946491
private theorem box18909_11_gram41_checked : box18909_11_gram41.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram41_run (by decide +kernel)

def box18909_11_gram39 : Tree 12 := .split 95 0x72962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253617276912130321072962196729392536172769121303210729672939253215361727691213032106397729671939253725321535391 1 9 (34895596564801) box18909_11_gram40 box18909_11_gram41
private theorem box18909_11_gram39_checked : box18909_11_gram39.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram39_run box18909_11_gram39_left_eq box18909_11_gram39_right_eq box18909_11_gram40_checked box18909_11_gram41_checked

private def box18909_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram38_right.bind (run row18909Orientation.signs 24 0x729321939253617276912130321072932193925372536172769121303210729321939253503121303210719321935391))).map Grid.toRows)
private def box18909_11_gram42_run0 : Option (Grid 12) := box18909_11_gram42_run0Rows.map Grid.ofRows
private theorem box18909_11_gram42_run0_eq : (box18909_11_gram38_right.bind (run row18909Orientation.signs 24 0x729321939253617276912130321072932193925372536172769121303210729321939253503121303210719321935391)) = box18909_11_gram42_run0 := by decide +kernel

private theorem box18909_11_gram42_run : box18909_11_gram38_right.bind (run row18909Orientation.signs 24 0x729321939253617276912130321072932193925372536172769121303210729321939253503121303210719321935391) = box18909_11_gram42_run0 :=
  box18909_11_gram42_run0_eq

private def box18909_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram42_run0 0 0 1 9 (34895596564801) false).map Grid.toRows)
private def box18909_11_gram42_left : Option (Grid 12) := box18909_11_gram42_leftRows.map Grid.ofRows
private theorem box18909_11_gram42_left_eq : splitChild? row18909Orientation.signs box18909_11_gram42_run0 0 0 1 9 (34895596564801) false = box18909_11_gram42_left := by decide +kernel

private def box18909_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram42_run0 0 0 1 9 (34895596564801) true).map Grid.toRows)
private def box18909_11_gram42_right : Option (Grid 12) := box18909_11_gram42_rightRows.map Grid.ofRows
private theorem box18909_11_gram42_right_eq : splitChild? row18909Orientation.signs box18909_11_gram42_run0 0 0 1 9 (34895596564801) true = box18909_11_gram42_right := by decide +kernel

private def box18909_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram42_left.bind (run row18909Orientation.signs 32 0x329882969286937598658594986485738273985387537253659164808760864085403210829664958675759372937093985392532153617260527691659153917291405190315031502187408540213032109375619472937193709392532153617276917491649154915391729140919031502121303210))).map Grid.toRows)
private def box18909_11_gram43_run0 : Option (Grid 12) := box18909_11_gram43_run0Rows.map Grid.ofRows
private theorem box18909_11_gram43_run0_eq : (box18909_11_gram42_left.bind (run row18909Orientation.signs 32 0x329882969286937598658594986485738273985387537253659164808760864085403210829664958675759372937093985392532153617260527691659153917291405190315031502187408540213032109375619472937193709392532153617276917491649154915391729140919031502121303210)) = box18909_11_gram43_run0 := by decide +kernel

private def box18909_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram43_run0.bind (run row18909Orientation.signs 28 0x3298829692869375986585949864857382739853875372536591648087608640854032108296649586757593729370939853925321536172))).map Grid.toRows)
private def box18909_11_gram43_run32 : Option (Grid 12) := box18909_11_gram43_run32Rows.map Grid.ofRows
private theorem box18909_11_gram43_run32_eq : (box18909_11_gram43_run0.bind (run row18909Orientation.signs 28 0x3298829692869375986585949864857382739853875372536591648087608640854032108296649586757593729370939853925321536172)) = box18909_11_gram43_run32 := by decide +kernel

private theorem box18909_11_gram43_run : box18909_11_gram42_left.bind (run row18909Orientation.signs 60 0x329882969286937598658594986485738273985387537253659164808760864085403210829664958675759372937093985392532153617260527691659153917291405190315031502187408540213032109375619472937193709392532153617276917491649154915391729140919031502121303210) = box18909_11_gram43_run32 :=
  run_from_eq row18909Orientation.signs 32 28 0x329882969286937598658594986485738273985387537253659164808760864085403210829664958675759372937093985392532153617260527691659153917291405190315031502187408540213032109375619472937193709392532153617276917491649154915391729140919031502121303210 box18909_11_gram43_run0_eq (box18909_11_gram43_run32_eq)

def box18909_11_gram43 : Tree 12 := .close 60 0x329882969286937598658594986485738273985387537253659164808760864085403210829664958675759372937093985392532153617260527691659153917291405190315031502187408540213032109375619472937193709392532153617276917491649154915391729140919031502121303210
private theorem box18909_11_gram43_checked : box18909_11_gram43.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram43_run (by decide +kernel)

private def box18909_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram42_right.bind (run row18909Orientation.signs 4 0x3120219661946491))).map Grid.toRows)
private def box18909_11_gram44_run0 : Option (Grid 12) := box18909_11_gram44_run0Rows.map Grid.ofRows
private theorem box18909_11_gram44_run0_eq : (box18909_11_gram42_right.bind (run row18909Orientation.signs 4 0x3120219661946491)) = box18909_11_gram44_run0 := by decide +kernel

private theorem box18909_11_gram44_run : box18909_11_gram42_right.bind (run row18909Orientation.signs 4 0x3120219661946491) = box18909_11_gram44_run0 :=
  box18909_11_gram44_run0_eq

def box18909_11_gram44 : Tree 12 := .close 4 0x3120219661946491
private theorem box18909_11_gram44_checked : box18909_11_gram44.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram44_run (by decide +kernel)

def box18909_11_gram42 : Tree 12 := .split 24 0x729321939253617276912130321072932193925372536172769121303210729321939253503121303210719321935391 1 9 (34895596564801) box18909_11_gram43 box18909_11_gram44
private theorem box18909_11_gram42_checked : box18909_11_gram42.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram42_run box18909_11_gram42_left_eq box18909_11_gram42_right_eq box18909_11_gram43_checked box18909_11_gram44_checked

def box18909_11_gram38 : Tree 12 := .split 1 0x4351 3 9 (-51905396294658) box18909_11_gram39 box18909_11_gram42
private theorem box18909_11_gram38_checked : box18909_11_gram38.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram38_run box18909_11_gram38_left_eq box18909_11_gram38_right_eq box18909_11_gram39_checked box18909_11_gram42_checked

def box18909_11_gram32 : Tree 12 := .split 3 0x854161945491 5 9 (-20587328611034) box18909_11_gram33 box18909_11_gram38
private theorem box18909_11_gram32_checked : box18909_11_gram32.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram32_run box18909_11_gram32_left_eq box18909_11_gram32_right_eq box18909_11_gram33_checked box18909_11_gram38_checked

private def box18909_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram31_right.bind (run row18909Orientation.signs 27 0x762121303210729621966194649361939253725363527691659153916571213032102196439571959375619464936172769154915391))).map Grid.toRows)
private def box18909_11_gram45_run0 : Option (Grid 12) := box18909_11_gram45_run0Rows.map Grid.ofRows
private theorem box18909_11_gram45_run0_eq : (box18909_11_gram31_right.bind (run row18909Orientation.signs 27 0x762121303210729621966194649361939253725363527691659153916571213032102196439571959375619464936172769154915391)) = box18909_11_gram45_run0 := by decide +kernel

private theorem box18909_11_gram45_run : box18909_11_gram31_right.bind (run row18909Orientation.signs 27 0x762121303210729621966194649361939253725363527691659153916571213032102196439571959375619464936172769154915391) = box18909_11_gram45_run0 :=
  box18909_11_gram45_run0_eq

def box18909_11_gram45 : Tree 12 := .close 27 0x762121303210729621966194649361939253725363527691659153916571213032102196439571959375619464936172769154915391
private theorem box18909_11_gram45_checked : box18909_11_gram45.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram45_run (by decide +kernel)

def box18909_11_gram31 : Tree 12 := .split 12 0x617276916172769172967693639263906120609292539031 1 9 (44295222724504) box18909_11_gram32 box18909_11_gram45
private theorem box18909_11_gram31_checked : box18909_11_gram31.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram31_run box18909_11_gram31_left_eq box18909_11_gram31_right_eq box18909_11_gram32_checked box18909_11_gram45_checked

def box18909_11_gram27 : Tree 12 := .split 9 0xb5a9b2967253a97163203210b9a5a1952153 3 9 (-68008332859731) box18909_11_gram28 box18909_11_gram31
private theorem box18909_11_gram27_checked : box18909_11_gram27.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram27_run box18909_11_gram27_left_eq box18909_11_gram27_right_eq box18909_11_gram28_checked box18909_11_gram31_checked

def box18909_11_gram23 : Tree 12 := .split 3 0x937561945391 5 9 (-37477212365257) box18909_11_gram24 box18909_11_gram27
private theorem box18909_11_gram23_checked : box18909_11_gram23.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram23_run box18909_11_gram23_left_eq box18909_11_gram23_right_eq box18909_11_gram24_checked box18909_11_gram27_checked

private def box18909_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram22_right.bind (run row18909Orientation.signs 32 0x7631762163212130631032102196619464936092617276917690639061204395719593756194729372539153905370536092759154915391705195319031703121303210719593759175925321537591539193519531))).map Grid.toRows)
private def box18909_11_gram46_run0 : Option (Grid 12) := box18909_11_gram46_run0Rows.map Grid.ofRows
private theorem box18909_11_gram46_run0_eq : (box18909_11_gram22_right.bind (run row18909Orientation.signs 32 0x7631762163212130631032102196619464936092617276917690639061204395719593756194729372539153905370536092759154915391705195319031703121303210719593759175925321537591539193519531)) = box18909_11_gram46_run0 := by decide +kernel

private def box18909_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram46_run0.bind (run row18909Orientation.signs 11 0x76317621632121306310321021966194649360926172))).map Grid.toRows)
private def box18909_11_gram46_run32 : Option (Grid 12) := box18909_11_gram46_run32Rows.map Grid.ofRows
private theorem box18909_11_gram46_run32_eq : (box18909_11_gram46_run0.bind (run row18909Orientation.signs 11 0x76317621632121306310321021966194649360926172)) = box18909_11_gram46_run32 := by decide +kernel

private theorem box18909_11_gram46_run : box18909_11_gram22_right.bind (run row18909Orientation.signs 43 0x7631762163212130631032102196619464936092617276917690639061204395719593756194729372539153905370536092759154915391705195319031703121303210719593759175925321537591539193519531) = box18909_11_gram46_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x7631762163212130631032102196619464936092617276917690639061204395719593756194729372539153905370536092759154915391705195319031703121303210719593759175925321537591539193519531 box18909_11_gram46_run0_eq (box18909_11_gram46_run32_eq)

def box18909_11_gram46 : Tree 12 := .close 43 0x7631762163212130631032102196619464936092617276917690639061204395719593756194729372539153905370536092759154915391705195319031703121303210719593759175925321537591539193519531
private theorem box18909_11_gram46_checked : box18909_11_gram46.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram46_run (by decide +kernel)

def box18909_11_gram22 : Tree 12 := .split 8 0x91759062759191757591937592539153 1 9 (63094475043911) box18909_11_gram23 box18909_11_gram46
theorem box18909_11_gram22_checked : box18909_11_gram22.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram22_run box18909_11_gram22_left_eq box18909_11_gram22_right_eq box18909_11_gram23_checked box18909_11_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
