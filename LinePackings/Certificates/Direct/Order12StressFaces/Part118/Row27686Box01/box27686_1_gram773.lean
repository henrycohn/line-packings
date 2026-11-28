module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram757_right.bind (run row27686Orientation.signs 4 0x84909830807387a1))).map Grid.toRows)
private def box27686_1_gram773_run0 : Option (Grid 12) := box27686_1_gram773_run0Rows.map Grid.ofRows
private theorem box27686_1_gram773_run0_eq : (box27686_1_gram757_right.bind (run row27686Orientation.signs 4 0x84909830807387a1)) = box27686_1_gram773_run0 := by decide +kernel

private theorem box27686_1_gram773_run : box27686_1_gram757_right.bind (run row27686Orientation.signs 4 0x84909830807387a1) = box27686_1_gram773_run0 :=
  box27686_1_gram773_run0_eq

private def box27686_1_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram773_run0 0 0 1 7 (-33295872662927) false).map Grid.toRows)
private def box27686_1_gram773_left : Option (Grid 12) := box27686_1_gram773_leftRows.map Grid.ofRows
private theorem box27686_1_gram773_left_eq : splitChild? row27686Orientation.signs box27686_1_gram773_run0 0 0 1 7 (-33295872662927) false = box27686_1_gram773_left := by decide +kernel

private def box27686_1_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram773_run0 0 0 1 7 (-33295872662927) true).map Grid.toRows)
private def box27686_1_gram773_right : Option (Grid 12) := box27686_1_gram773_rightRows.map Grid.ofRows
private theorem box27686_1_gram773_right_eq : splitChild? row27686Orientation.signs box27686_1_gram773_run0 0 0 1 7 (-33295872662927) true = box27686_1_gram773_right := by decide +kernel

private def box27686_1_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram773_left.bind (run row27686Orientation.signs 32 0x87a1873171848174817387a1847184909840718481748173807387a14081847187418490984081938173807387a14081847187419174819397838173807387a18471874184909174819397838173807387a14081847187419174819397838173807387a18741849098409174819397839173807340818471874184909840917497838173807387a184a140818490984084a78173807387a1a47187317031))).map Grid.toRows)
private def box27686_1_gram774_run0 : Option (Grid 12) := box27686_1_gram774_run0Rows.map Grid.ofRows
private theorem box27686_1_gram774_run0_eq : (box27686_1_gram773_left.bind (run row27686Orientation.signs 32 0x87a1873171848174817387a1847184909840718481748173807387a14081847187418490984081938173807387a14081847187419174819397838173807387a18471874184909174819397838173807387a14081847187419174819397838173807387a18741849098409174819397839173807340818471874184909840917497838173807387a184a140818490984084a78173807387a1a47187317031)) = box27686_1_gram774_run0 := by decide +kernel

private def box27686_1_gram774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram774_run0.bind (run row27686Orientation.signs 32 0x87a1873171848174817387a1847184909840718481748173807387a14081847187418490984081938173807387a14081847187419174819397838173807387a18471874184909174819397838173807387a1408184718741917481939783))).map Grid.toRows)
private def box27686_1_gram774_run32 : Option (Grid 12) := box27686_1_gram774_run32Rows.map Grid.ofRows
private theorem box27686_1_gram774_run32_eq : (box27686_1_gram774_run0.bind (run row27686Orientation.signs 32 0x87a1873171848174817387a1847184909840718481748173807387a14081847187418490984081938173807387a14081847187419174819397838173807387a18471874184909174819397838173807387a1408184718741917481939783)) = box27686_1_gram774_run32 := by decide +kernel

private def box27686_1_gram774_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram774_run32.bind (run row27686Orientation.signs 15 0x87a1873171848174817387a1847184909840718481748173807387a14081))).map Grid.toRows)
private def box27686_1_gram774_run64 : Option (Grid 12) := box27686_1_gram774_run64Rows.map Grid.ofRows
private theorem box27686_1_gram774_run64_eq : (box27686_1_gram774_run32.bind (run row27686Orientation.signs 15 0x87a1873171848174817387a1847184909840718481748173807387a14081)) = box27686_1_gram774_run64 := by decide +kernel

private theorem box27686_1_gram774_run : box27686_1_gram773_left.bind (run row27686Orientation.signs 79 0x87a1873171848174817387a1847184909840718481748173807387a14081847187418490984081938173807387a14081847187419174819397838173807387a18471874184909174819397838173807387a14081847187419174819397838173807387a18741849098409174819397839173807340818471874184909840917497838173807387a184a140818490984084a78173807387a1a47187317031) = box27686_1_gram774_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x87a1873171848174817387a1847184909840718481748173807387a14081847187418490984081938173807387a14081847187419174819397838173807387a18471874184909174819397838173807387a14081847187419174819397838173807387a18741849098409174819397839173807340818471874184909840917497838173807387a184a140818490984084a78173807387a1a47187317031 box27686_1_gram774_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x87a1873171848174817387a1847184909840718481748173807387a14081847187418490984081938173807387a14081847187419174819397838173807387a18471874184909174819397838173807387a1408184718741917481939783 box27686_1_gram774_run32_eq (box27686_1_gram774_run64_eq))

def box27686_1_gram774 : Tree 12 := .close 79 0x87a1873171848174817387a1847184909840718481748173807387a14081847187418490984081938173807387a14081847187419174819397838173807387a18471874184909174819397838173807387a14081847187419174819397838173807387a18741849098409174819397839173807340818471874184909840917497838173807387a184a140818490984084a78173807387a1a47187317031
private theorem box27686_1_gram774_checked : box27686_1_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram773_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram774_run (by decide +kernel)

private def box27686_1_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram773_right.bind (run row27686Orientation.signs 4 0xa273327075a17031))).map Grid.toRows)
private def box27686_1_gram775_run0 : Option (Grid 12) := box27686_1_gram775_run0Rows.map Grid.ofRows
private theorem box27686_1_gram775_run0_eq : (box27686_1_gram773_right.bind (run row27686Orientation.signs 4 0xa273327075a17031)) = box27686_1_gram775_run0 := by decide +kernel

private theorem box27686_1_gram775_run : box27686_1_gram773_right.bind (run row27686Orientation.signs 4 0xa273327075a17031) = box27686_1_gram775_run0 :=
  box27686_1_gram775_run0_eq

private def box27686_1_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram775_run0 0 0 3 7 (119152671401082) false).map Grid.toRows)
private def box27686_1_gram775_left : Option (Grid 12) := box27686_1_gram775_leftRows.map Grid.ofRows
private theorem box27686_1_gram775_left_eq : splitChild? row27686Orientation.signs box27686_1_gram775_run0 0 0 3 7 (119152671401082) false = box27686_1_gram775_left := by decide +kernel

private def box27686_1_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram775_run0 0 0 3 7 (119152671401082) true).map Grid.toRows)
private def box27686_1_gram775_right : Option (Grid 12) := box27686_1_gram775_rightRows.map Grid.ofRows
private theorem box27686_1_gram775_right_eq : splitChild? row27686Orientation.signs box27686_1_gram775_run0 0 0 3 7 (119152671401082) true = box27686_1_gram775_right := by decide +kernel

private def box27686_1_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram775_left.bind (run row27686Orientation.signs 5 0xa2733270923021307031))).map Grid.toRows)
private def box27686_1_gram776_run0 : Option (Grid 12) := box27686_1_gram776_run0Rows.map Grid.ofRows
private theorem box27686_1_gram776_run0_eq : (box27686_1_gram775_left.bind (run row27686Orientation.signs 5 0xa2733270923021307031)) = box27686_1_gram776_run0 := by decide +kernel

private theorem box27686_1_gram776_run : box27686_1_gram775_left.bind (run row27686Orientation.signs 5 0xa2733270923021307031) = box27686_1_gram776_run0 :=
  box27686_1_gram776_run0_eq

private def box27686_1_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram776_run0 0 0 1 10 (97275425418955) false).map Grid.toRows)
private def box27686_1_gram776_left : Option (Grid 12) := box27686_1_gram776_leftRows.map Grid.ofRows
private theorem box27686_1_gram776_left_eq : splitChild? row27686Orientation.signs box27686_1_gram776_run0 0 0 1 10 (97275425418955) false = box27686_1_gram776_left := by decide +kernel

private def box27686_1_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram776_run0 0 0 1 10 (97275425418955) true).map Grid.toRows)
private def box27686_1_gram776_right : Option (Grid 12) := box27686_1_gram776_rightRows.map Grid.ofRows
private theorem box27686_1_gram776_right_eq : splitChild? row27686Orientation.signs box27686_1_gram776_run0 0 0 1 10 (97275425418955) true = box27686_1_gram776_right := by decide +kernel

private def box27686_1_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram776_left.bind (run row27686Orientation.signs 6 0x403143a7817387a1a471a371))).map Grid.toRows)
private def box27686_1_gram777_run0 : Option (Grid 12) := box27686_1_gram777_run0Rows.map Grid.ofRows
private theorem box27686_1_gram777_run0_eq : (box27686_1_gram776_left.bind (run row27686Orientation.signs 6 0x403143a7817387a1a471a371)) = box27686_1_gram777_run0 := by decide +kernel

private theorem box27686_1_gram777_run : box27686_1_gram776_left.bind (run row27686Orientation.signs 6 0x403143a7817387a1a471a371) = box27686_1_gram777_run0 :=
  box27686_1_gram777_run0_eq

private def box27686_1_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram777_run0 0 0 1 7 (-23720468186195) false).map Grid.toRows)
private def box27686_1_gram777_left : Option (Grid 12) := box27686_1_gram777_leftRows.map Grid.ofRows
private theorem box27686_1_gram777_left_eq : splitChild? row27686Orientation.signs box27686_1_gram777_run0 0 0 1 7 (-23720468186195) false = box27686_1_gram777_left := by decide +kernel

private def box27686_1_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram777_run0 0 0 1 7 (-23720468186195) true).map Grid.toRows)
private def box27686_1_gram777_right : Option (Grid 12) := box27686_1_gram777_rightRows.map Grid.ofRows
private theorem box27686_1_gram777_right_eq : splitChild? row27686Orientation.signs box27686_1_gram777_run0 0 0 1 7 (-23720468186195) true = box27686_1_gram777_right := by decide +kernel

private def box27686_1_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram777_left.bind (run row27686Orientation.signs 32 0x8160615086b960a996b861a5a685819391839672a05185419731503192a08490a980a94098408640917497838073645398436472607287a142a150a1408185718471547153714371a271765184a021a084909830632043a78173a07380735073a072607287a175a1a471a3716371a2717031))).map Grid.toRows)
private def box27686_1_gram778_run0 : Option (Grid 12) := box27686_1_gram778_run0Rows.map Grid.ofRows
private theorem box27686_1_gram778_run0_eq : (box27686_1_gram777_left.bind (run row27686Orientation.signs 32 0x8160615086b960a996b861a5a685819391839672a05185419731503192a08490a980a94098408640917497838073645398436472607287a142a150a1408185718471547153714371a271765184a021a084909830632043a78173a07380735073a072607287a175a1a471a3716371a2717031)) = box27686_1_gram778_run0 := by decide +kernel

private def box27686_1_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram778_run0.bind (run row27686Orientation.signs 25 0x8160615086b960a996b861a5a685819391839672a05185419731503192a08490a980a9409840864091749783807364539843))).map Grid.toRows)
private def box27686_1_gram778_run32 : Option (Grid 12) := box27686_1_gram778_run32Rows.map Grid.ofRows
private theorem box27686_1_gram778_run32_eq : (box27686_1_gram778_run0.bind (run row27686Orientation.signs 25 0x8160615086b960a996b861a5a685819391839672a05185419731503192a08490a980a9409840864091749783807364539843)) = box27686_1_gram778_run32 := by decide +kernel

private theorem box27686_1_gram778_run : box27686_1_gram777_left.bind (run row27686Orientation.signs 57 0x8160615086b960a996b861a5a685819391839672a05185419731503192a08490a980a94098408640917497838073645398436472607287a142a150a1408185718471547153714371a271765184a021a084909830632043a78173a07380735073a072607287a175a1a471a3716371a2717031) = box27686_1_gram778_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x8160615086b960a996b861a5a685819391839672a05185419731503192a08490a980a94098408640917497838073645398436472607287a142a150a1408185718471547153714371a271765184a021a084909830632043a78173a07380735073a072607287a175a1a471a3716371a2717031 box27686_1_gram778_run0_eq (box27686_1_gram778_run32_eq)

def box27686_1_gram778 : Tree 12 := .close 57 0x8160615086b960a996b861a5a685819391839672a05185419731503192a08490a980a94098408640917497838073645398436472607287a142a150a1408185718471547153714371a271765184a021a084909830632043a78173a07380735073a072607287a175a1a471a3716371a2717031
private theorem box27686_1_gram778_checked : box27686_1_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram777_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram778_run (by decide +kernel)

private def box27686_1_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram777_right.bind (run row27686Orientation.signs 27 0x8176617576212130321021a761a5a653635252a1a271527121306320321021a760725371a2717651213032a721a775a1a371a2717031))).map Grid.toRows)
private def box27686_1_gram779_run0 : Option (Grid 12) := box27686_1_gram779_run0Rows.map Grid.ofRows
private theorem box27686_1_gram779_run0_eq : (box27686_1_gram777_right.bind (run row27686Orientation.signs 27 0x8176617576212130321021a761a5a653635252a1a271527121306320321021a760725371a2717651213032a721a775a1a371a2717031)) = box27686_1_gram779_run0 := by decide +kernel

private theorem box27686_1_gram779_run : box27686_1_gram777_right.bind (run row27686Orientation.signs 27 0x8176617576212130321021a761a5a653635252a1a271527121306320321021a760725371a2717651213032a721a775a1a371a2717031) = box27686_1_gram779_run0 :=
  box27686_1_gram779_run0_eq

def box27686_1_gram779 : Tree 12 := .close 27 0x8176617576212130321021a761a5a653635252a1a271527121306320321021a760725371a2717651213032a721a775a1a371a2717031
private theorem box27686_1_gram779_checked : box27686_1_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram777_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram779_run (by decide +kernel)

def box27686_1_gram777 : Tree 12 := .split 6 0x403143a7817387a1a471a371 1 7 (-23720468186195) box27686_1_gram778 box27686_1_gram779
private theorem box27686_1_gram777_checked : box27686_1_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram776_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram777_run box27686_1_gram777_left_eq box27686_1_gram777_right_eq box27686_1_gram778_checked box27686_1_gram779_checked

private def box27686_1_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram776_right.bind (run row27686Orientation.signs 29 0x8176617587a3a3727621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a775a1a371))).map Grid.toRows)
private def box27686_1_gram780_run0 : Option (Grid 12) := box27686_1_gram780_run0Rows.map Grid.ofRows
private theorem box27686_1_gram780_run0_eq : (box27686_1_gram776_right.bind (run row27686Orientation.signs 29 0x8176617587a3a3727621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a775a1a371)) = box27686_1_gram780_run0 := by decide +kernel

private theorem box27686_1_gram780_run : box27686_1_gram776_right.bind (run row27686Orientation.signs 29 0x8176617587a3a3727621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a775a1a371) = box27686_1_gram780_run0 :=
  box27686_1_gram780_run0_eq

def box27686_1_gram780 : Tree 12 := .close 29 0x8176617587a3a3727621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a775a1a371
private theorem box27686_1_gram780_checked : box27686_1_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram776_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram780_run (by decide +kernel)

def box27686_1_gram776 : Tree 12 := .split 5 0xa2733270923021307031 1 10 (97275425418955) box27686_1_gram777 box27686_1_gram780
private theorem box27686_1_gram776_checked : box27686_1_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram775_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram776_run box27686_1_gram776_left_eq box27686_1_gram776_right_eq box27686_1_gram777_checked box27686_1_gram780_checked

private def box27686_1_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram775_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671957176212130321021a761a576a2a271a62121306120321021a797836072a2712130321021a7a271954198302130321021a780739143a271213032a7a3714371973187317031))).map Grid.toRows)
private def box27686_1_gram781_run0 : Option (Grid 12) := box27686_1_gram781_run0Rows.map Grid.ofRows
private theorem box27686_1_gram781_run0_eq : (box27686_1_gram775_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671957176212130321021a761a576a2a271a62121306120321021a797836072a2712130321021a7a271954198302130321021a780739143a271213032a7a3714371973187317031)) = box27686_1_gram781_run0 := by decide +kernel

private def box27686_1_gram781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram781_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758671957176212130))).map Grid.toRows)
private def box27686_1_gram781_run32 : Option (Grid 12) := box27686_1_gram781_run32Rows.map Grid.ofRows
private theorem box27686_1_gram781_run32_eq : (box27686_1_gram781_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758671957176212130)) = box27686_1_gram781_run32 := by decide +kernel

private theorem box27686_1_gram781_run : box27686_1_gram775_right.bind (run row27686Orientation.signs 40 0x86b996b898b696758671957176212130321021a761a576a2a271a62121306120321021a797836072a2712130321021a7a271954198302130321021a780739143a271213032a7a3714371973187317031) = box27686_1_gram781_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b696758671957176212130321021a761a576a2a271a62121306120321021a797836072a2712130321021a7a271954198302130321021a780739143a271213032a7a3714371973187317031 box27686_1_gram781_run0_eq (box27686_1_gram781_run32_eq)

def box27686_1_gram781 : Tree 12 := .close 40 0x86b996b898b696758671957176212130321021a761a576a2a271a62121306120321021a797836072a2712130321021a7a271954198302130321021a780739143a271213032a7a3714371973187317031
private theorem box27686_1_gram781_checked : box27686_1_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram775_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram781_run (by decide +kernel)

def box27686_1_gram775 : Tree 12 := .split 4 0xa273327075a17031 3 7 (119152671401082) box27686_1_gram776 box27686_1_gram781
private theorem box27686_1_gram775_checked : box27686_1_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram773_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram775_run box27686_1_gram775_left_eq box27686_1_gram775_right_eq box27686_1_gram776_checked box27686_1_gram781_checked

def box27686_1_gram773 : Tree 12 := .split 4 0x84909830807387a1 1 7 (-33295872662927) box27686_1_gram774 box27686_1_gram775
theorem box27686_1_gram773_checked : box27686_1_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram757_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram773_run box27686_1_gram773_left_eq box27686_1_gram773_right_eq box27686_1_gram774_checked box27686_1_gram775_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
