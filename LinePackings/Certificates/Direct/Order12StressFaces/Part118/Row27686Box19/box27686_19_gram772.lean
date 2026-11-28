module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram771_left.bind (run row27686Orientation.signs 2 0x43717031))).map Grid.toRows)
private def box27686_19_gram772_run0 : Option (Grid 12) := box27686_19_gram772_run0Rows.map Grid.ofRows
private theorem box27686_19_gram772_run0_eq : (box27686_19_gram771_left.bind (run row27686Orientation.signs 2 0x43717031)) = box27686_19_gram772_run0 := by decide +kernel

private theorem box27686_19_gram772_run : box27686_19_gram771_left.bind (run row27686Orientation.signs 2 0x43717031) = box27686_19_gram772_run0 :=
  box27686_19_gram772_run0_eq

private def box27686_19_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram772_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram772_left : Option (Grid 12) := box27686_19_gram772_leftRows.map Grid.ofRows
private theorem box27686_19_gram772_left_eq : splitChild? row27686Orientation.signs box27686_19_gram772_run0 0 0 1 10 (92719166090920) false = box27686_19_gram772_left := by decide +kernel

private def box27686_19_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram772_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram772_right : Option (Grid 12) := box27686_19_gram772_rightRows.map Grid.ofRows
private theorem box27686_19_gram772_right_eq : splitChild? row27686Orientation.signs box27686_19_gram772_run0 0 0 1 10 (92719166090920) true = box27686_19_gram772_right := by decide +kernel

private def box27686_19_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram772_left.bind (run row27686Orientation.signs 6 0x983043a7807387a1a471a371))).map Grid.toRows)
private def box27686_19_gram773_run0 : Option (Grid 12) := box27686_19_gram773_run0Rows.map Grid.ofRows
private theorem box27686_19_gram773_run0_eq : (box27686_19_gram772_left.bind (run row27686Orientation.signs 6 0x983043a7807387a1a471a371)) = box27686_19_gram773_run0 := by decide +kernel

private theorem box27686_19_gram773_run : box27686_19_gram772_left.bind (run row27686Orientation.signs 6 0x983043a7807387a1a471a371) = box27686_19_gram773_run0 :=
  box27686_19_gram773_run0_eq

private def box27686_19_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram773_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram773_left : Option (Grid 12) := box27686_19_gram773_leftRows.map Grid.ofRows
private theorem box27686_19_gram773_left_eq : splitChild? row27686Orientation.signs box27686_19_gram773_run0 0 0 3 7 (52854312531021) false = box27686_19_gram773_left := by decide +kernel

private def box27686_19_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram773_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram773_right : Option (Grid 12) := box27686_19_gram773_rightRows.map Grid.ofRows
private theorem box27686_19_gram773_right_eq : splitChild? row27686Orientation.signs box27686_19_gram773_run0 0 0 3 7 (52854312531021) true = box27686_19_gram773_right := by decide +kernel

private def box27686_19_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram773_left.bind (run row27686Orientation.signs 32 0x87a1879197317194917481939783917387a187919871973171949174819397839873917387a181939783917387a19731981091749783984084738173807387a14371403143a784938173a3717031))).map Grid.toRows)
private def box27686_19_gram774_run0 : Option (Grid 12) := box27686_19_gram774_run0Rows.map Grid.ofRows
private theorem box27686_19_gram774_run0_eq : (box27686_19_gram773_left.bind (run row27686Orientation.signs 32 0x87a1879197317194917481939783917387a187919871973171949174819397839873917387a181939783917387a19731981091749783984084738173807387a14371403143a784938173a3717031)) = box27686_19_gram774_run0 := by decide +kernel

private def box27686_19_gram774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram774_run0.bind (run row27686Orientation.signs 7 0x87a1879197317194917481939783))).map Grid.toRows)
private def box27686_19_gram774_run32 : Option (Grid 12) := box27686_19_gram774_run32Rows.map Grid.ofRows
private theorem box27686_19_gram774_run32_eq : (box27686_19_gram774_run0.bind (run row27686Orientation.signs 7 0x87a1879197317194917481939783)) = box27686_19_gram774_run32 := by decide +kernel

private theorem box27686_19_gram774_run : box27686_19_gram773_left.bind (run row27686Orientation.signs 39 0x87a1879197317194917481939783917387a187919871973171949174819397839873917387a181939783917387a19731981091749783984084738173807387a14371403143a784938173a3717031) = box27686_19_gram774_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x87a1879197317194917481939783917387a187919871973171949174819397839873917387a181939783917387a19731981091749783984084738173807387a14371403143a784938173a3717031 box27686_19_gram774_run0_eq (box27686_19_gram774_run32_eq)

def box27686_19_gram774 : Tree 12 := .close 39 0x87a1879197317194917481939783917387a187919871973171949174819397839873917387a181939783917387a19731981091749783984084738173807387a14371403143a784938173a3717031
private theorem box27686_19_gram774_checked : box27686_19_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram773_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram774_run (by decide +kernel)

private def box27686_19_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram773_right.bind (run row27686Orientation.signs 32 0x87a18791973171949174819397839873917387a197317194917481939783917387a198109174819397839173807387a19810917497838173807387a19830817380737031))).map Grid.toRows)
private def box27686_19_gram775_run0 : Option (Grid 12) := box27686_19_gram775_run0Rows.map Grid.ofRows
private theorem box27686_19_gram775_run0_eq : (box27686_19_gram773_right.bind (run row27686Orientation.signs 32 0x87a18791973171949174819397839873917387a197317194917481939783917387a198109174819397839173807387a19810917497838173807387a19830817380737031)) = box27686_19_gram775_run0 := by decide +kernel

private def box27686_19_gram775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram775_run0.bind (run row27686Orientation.signs 2 0x87a18791))).map Grid.toRows)
private def box27686_19_gram775_run32 : Option (Grid 12) := box27686_19_gram775_run32Rows.map Grid.ofRows
private theorem box27686_19_gram775_run32_eq : (box27686_19_gram775_run0.bind (run row27686Orientation.signs 2 0x87a18791)) = box27686_19_gram775_run32 := by decide +kernel

private theorem box27686_19_gram775_run : box27686_19_gram773_right.bind (run row27686Orientation.signs 34 0x87a18791973171949174819397839873917387a197317194917481939783917387a198109174819397839173807387a19810917497838173807387a19830817380737031) = box27686_19_gram775_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x87a18791973171949174819397839873917387a197317194917481939783917387a198109174819397839173807387a19810917497838173807387a19830817380737031 box27686_19_gram775_run0_eq (box27686_19_gram775_run32_eq)

def box27686_19_gram775 : Tree 12 := .close 34 0x87a18791973171949174819397839873917387a197317194917481939783917387a198109174819397839173807387a19810917497838173807387a19830817380737031
private theorem box27686_19_gram775_checked : box27686_19_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram773_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram775_run (by decide +kernel)

def box27686_19_gram773 : Tree 12 := .split 6 0x983043a7807387a1a471a371 3 7 (52854312531021) box27686_19_gram774 box27686_19_gram775
private theorem box27686_19_gram773_checked : box27686_19_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram772_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram773_run box27686_19_gram773_left_eq box27686_19_gram773_right_eq box27686_19_gram774_checked box27686_19_gram775_checked

private def box27686_19_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram772_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_19_gram776_run0 : Option (Grid 12) := box27686_19_gram776_run0Rows.map Grid.ofRows
private theorem box27686_19_gram776_run0_eq : (box27686_19_gram772_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_19_gram776_run0 := by decide +kernel

private theorem box27686_19_gram776_run : box27686_19_gram772_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_19_gram776_run0 :=
  box27686_19_gram776_run0_eq

private def box27686_19_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram776_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram776_left : Option (Grid 12) := box27686_19_gram776_leftRows.map Grid.ofRows
private theorem box27686_19_gram776_left_eq : splitChild? row27686Orientation.signs box27686_19_gram776_run0 0 0 3 7 (52854312531021) false = box27686_19_gram776_left := by decide +kernel

private def box27686_19_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram776_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram776_right : Option (Grid 12) := box27686_19_gram776_rightRows.map Grid.ofRows
private theorem box27686_19_gram776_right_eq : splitChild? row27686Orientation.signs box27686_19_gram776_run0 0 0 3 7 (52854312531021) true = box27686_19_gram776_right := by decide +kernel

private def box27686_19_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram776_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_19_gram777_run0 : Option (Grid 12) := box27686_19_gram777_run0Rows.map Grid.ofRows
private theorem box27686_19_gram777_run0_eq : (box27686_19_gram776_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_19_gram777_run0 := by decide +kernel

private theorem box27686_19_gram777_run : box27686_19_gram776_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_19_gram777_run0 :=
  box27686_19_gram777_run0_eq

private def box27686_19_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram777_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram777_left : Option (Grid 12) := box27686_19_gram777_leftRows.map Grid.ofRows
private theorem box27686_19_gram777_left_eq : splitChild? row27686Orientation.signs box27686_19_gram777_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram777_left := by decide +kernel

private def box27686_19_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram777_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram777_right : Option (Grid 12) := box27686_19_gram777_rightRows.map Grid.ofRows
private theorem box27686_19_gram777_right_eq : splitChild? row27686Orientation.signs box27686_19_gram777_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram777_right := by decide +kernel

private def box27686_19_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram777_left.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273b781b481847187413270b398b1987094b1849174b1938193b78397839873917387a197319031b39891749783817387a1874181939840807384718741423184a0914087a384932173a07353714031327098108073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_19_gram778_run0 : Option (Grid 12) := box27686_19_gram778_run0Rows.map Grid.ofRows
private theorem box27686_19_gram778_run0_eq : (box27686_19_gram777_left.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273b781b481847187413270b398b1987094b1849174b1938193b78397839873917387a197319031b39891749783817387a1874181939840807384718741423184a0914087a384932173a07353714031327098108073914387a175a1a471a37143717031)) = box27686_19_gram778_run0 := by decide +kernel

private def box27686_19_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram778_run0.bind (run row27686Orientation.signs 23 0x52b6b284b573b27382735273b781b481847187413270b398b1987094b1849174b1938193b78397839873917387a1))).map Grid.toRows)
private def box27686_19_gram778_run32 : Option (Grid 12) := box27686_19_gram778_run32Rows.map Grid.ofRows
private theorem box27686_19_gram778_run32_eq : (box27686_19_gram778_run0.bind (run row27686Orientation.signs 23 0x52b6b284b573b27382735273b781b481847187413270b398b1987094b1849174b1938193b78397839873917387a1)) = box27686_19_gram778_run32 := by decide +kernel

private theorem box27686_19_gram778_run : box27686_19_gram777_left.bind (run row27686Orientation.signs 55 0x52b6b284b573b27382735273b781b481847187413270b398b1987094b1849174b1938193b78397839873917387a197319031b39891749783817387a1874181939840807384718741423184a0914087a384932173a07353714031327098108073914387a175a1a471a37143717031) = box27686_19_gram778_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x52b6b284b573b27382735273b781b481847187413270b398b1987094b1849174b1938193b78397839873917387a197319031b39891749783817387a1874181939840807384718741423184a0914087a384932173a07353714031327098108073914387a175a1a471a37143717031 box27686_19_gram778_run0_eq (box27686_19_gram778_run32_eq)

def box27686_19_gram778 : Tree 12 := .close 55 0x52b6b284b573b27382735273b781b481847187413270b398b1987094b1849174b1938193b78397839873917387a197319031b39891749783817387a1874181939840807384718741423184a0914087a384932173a07353714031327098108073914387a175a1a471a37143717031
private theorem box27686_19_gram778_checked : box27686_19_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram777_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram778_run (by decide +kernel)

private def box27686_19_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram777_right.bind (run row27686Orientation.signs 32 0x8173217387a132108173217387a18473817387a18173321087a184938173217387a19840914032108493847381732173637287a15371403132709840849384738173807387a175a143717031))).map Grid.toRows)
private def box27686_19_gram779_run0 : Option (Grid 12) := box27686_19_gram779_run0Rows.map Grid.ofRows
private theorem box27686_19_gram779_run0_eq : (box27686_19_gram777_right.bind (run row27686Orientation.signs 32 0x8173217387a132108173217387a18473817387a18173321087a184938173217387a19840914032108493847381732173637287a15371403132709840849384738173807387a175a143717031)) = box27686_19_gram779_run0 := by decide +kernel

private def box27686_19_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram779_run0.bind (run row27686Orientation.signs 6 0x8173217387a1321081732173))).map Grid.toRows)
private def box27686_19_gram779_run32 : Option (Grid 12) := box27686_19_gram779_run32Rows.map Grid.ofRows
private theorem box27686_19_gram779_run32_eq : (box27686_19_gram779_run0.bind (run row27686Orientation.signs 6 0x8173217387a1321081732173)) = box27686_19_gram779_run32 := by decide +kernel

private theorem box27686_19_gram779_run : box27686_19_gram777_right.bind (run row27686Orientation.signs 38 0x8173217387a132108173217387a18473817387a18173321087a184938173217387a19840914032108493847381732173637287a15371403132709840849384738173807387a175a143717031) = box27686_19_gram779_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x8173217387a132108173217387a18473817387a18173321087a184938173217387a19840914032108493847381732173637287a15371403132709840849384738173807387a175a143717031 box27686_19_gram779_run0_eq (box27686_19_gram779_run32_eq)

private def box27686_19_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram779_run32 0 0 1 10 (104195473702612) false).map Grid.toRows)
private def box27686_19_gram779_left : Option (Grid 12) := box27686_19_gram779_leftRows.map Grid.ofRows
private theorem box27686_19_gram779_left_eq : splitChild? row27686Orientation.signs box27686_19_gram779_run32 0 0 1 10 (104195473702612) false = box27686_19_gram779_left := by decide +kernel

private def box27686_19_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram779_run32 0 0 1 10 (104195473702612) true).map Grid.toRows)
private def box27686_19_gram779_right : Option (Grid 12) := box27686_19_gram779_rightRows.map Grid.ofRows
private theorem box27686_19_gram779_right_eq : splitChild? row27686Orientation.signs box27686_19_gram779_run32 0 0 1 10 (104195473702612) true = box27686_19_gram779_right := by decide +kernel

private def box27686_19_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram779_left.bind (run row27686Orientation.signs 32 0x917676a561a5a695a68596756175a9749174a6939783763287a1967195719731762163b996b8b39886a561a5a97491748193978395738573a6537653635287a1857153718741973198409174a983978352738173807387a175a184a1a471a3713210))).map Grid.toRows)
private def box27686_19_gram780_run0 : Option (Grid 12) := box27686_19_gram780_run0Rows.map Grid.ofRows
private theorem box27686_19_gram780_run0_eq : (box27686_19_gram779_left.bind (run row27686Orientation.signs 32 0x917676a561a5a695a68596756175a9749174a6939783763287a1967195719731762163b996b8b39886a561a5a97491748193978395738573a6537653635287a1857153718741973198409174a983978352738173807387a175a184a1a471a3713210)) = box27686_19_gram780_run0 := by decide +kernel

private def box27686_19_gram780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram780_run0.bind (run row27686Orientation.signs 17 0x917676a561a5a695a68596756175a9749174a6939783763287a19671957197317621))).map Grid.toRows)
private def box27686_19_gram780_run32 : Option (Grid 12) := box27686_19_gram780_run32Rows.map Grid.ofRows
private theorem box27686_19_gram780_run32_eq : (box27686_19_gram780_run0.bind (run row27686Orientation.signs 17 0x917676a561a5a695a68596756175a9749174a6939783763287a19671957197317621)) = box27686_19_gram780_run32 := by decide +kernel

private theorem box27686_19_gram780_run : box27686_19_gram779_left.bind (run row27686Orientation.signs 49 0x917676a561a5a695a68596756175a9749174a6939783763287a1967195719731762163b996b8b39886a561a5a97491748193978395738573a6537653635287a1857153718741973198409174a983978352738173807387a175a184a1a471a3713210) = box27686_19_gram780_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x917676a561a5a695a68596756175a9749174a6939783763287a1967195719731762163b996b8b39886a561a5a97491748193978395738573a6537653635287a1857153718741973198409174a983978352738173807387a175a184a1a471a3713210 box27686_19_gram780_run0_eq (box27686_19_gram780_run32_eq)

def box27686_19_gram780 : Tree 12 := .close 49 0x917676a561a5a695a68596756175a9749174a6939783763287a1967195719731762163b996b8b39886a561a5a97491748193978395738573a6537653635287a1857153718741973198409174a983978352738173807387a175a184a1a471a3713210
private theorem box27686_19_gram780_checked : box27686_19_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram779_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram780_run (by decide +kernel)

private def box27686_19_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram779_right.bind (run row27686Orientation.signs 32 0x986363826372768196718261762186b963b996b8b39861a58193827387a196719731a6218621984061a591749783a2738273817321738073a6537653635287a184715371321052738173217387a175a1a3713210))).map Grid.toRows)
private def box27686_19_gram781_run0 : Option (Grid 12) := box27686_19_gram781_run0Rows.map Grid.ofRows
private theorem box27686_19_gram781_run0_eq : (box27686_19_gram779_right.bind (run row27686Orientation.signs 32 0x986363826372768196718261762186b963b996b8b39861a58193827387a196719731a6218621984061a591749783a2738273817321738073a6537653635287a184715371321052738173217387a175a1a3713210)) = box27686_19_gram781_run0 := by decide +kernel

private def box27686_19_gram781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram781_run0.bind (run row27686Orientation.signs 10 0x986363826372768196718261762186b963b996b8))).map Grid.toRows)
private def box27686_19_gram781_run32 : Option (Grid 12) := box27686_19_gram781_run32Rows.map Grid.ofRows
private theorem box27686_19_gram781_run32_eq : (box27686_19_gram781_run0.bind (run row27686Orientation.signs 10 0x986363826372768196718261762186b963b996b8)) = box27686_19_gram781_run32 := by decide +kernel

private theorem box27686_19_gram781_run : box27686_19_gram779_right.bind (run row27686Orientation.signs 42 0x986363826372768196718261762186b963b996b8b39861a58193827387a196719731a6218621984061a591749783a2738273817321738073a6537653635287a184715371321052738173217387a175a1a3713210) = box27686_19_gram781_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x986363826372768196718261762186b963b996b8b39861a58193827387a196719731a6218621984061a591749783a2738273817321738073a6537653635287a184715371321052738173217387a175a1a3713210 box27686_19_gram781_run0_eq (box27686_19_gram781_run32_eq)

def box27686_19_gram781 : Tree 12 := .close 42 0x986363826372768196718261762186b963b996b8b39861a58193827387a196719731a6218621984061a591749783a2738273817321738073a6537653635287a184715371321052738173217387a175a1a3713210
private theorem box27686_19_gram781_checked : box27686_19_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram779_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram781_run (by decide +kernel)

def box27686_19_gram779 : Tree 12 := .split 38 0x8173217387a132108173217387a18473817387a18173321087a184938173217387a19840914032108493847381732173637287a15371403132709840849384738173807387a175a143717031 1 10 (104195473702612) box27686_19_gram780 box27686_19_gram781
private theorem box27686_19_gram779_checked : box27686_19_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram777_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram779_run box27686_19_gram779_left_eq box27686_19_gram779_right_eq box27686_19_gram780_checked box27686_19_gram781_checked

def box27686_19_gram777 : Tree 12 := .split 2 0x87a3a371 1 7 (-58290243255845) box27686_19_gram778 box27686_19_gram779
private theorem box27686_19_gram777_checked : box27686_19_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram776_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram777_run box27686_19_gram777_left_eq box27686_19_gram777_right_eq box27686_19_gram778_checked box27686_19_gram779_checked

private def box27686_19_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram776_right.bind (run row27686Orientation.signs 6 0x4031923087a3a37143713270))).map Grid.toRows)
private def box27686_19_gram782_run0 : Option (Grid 12) := box27686_19_gram782_run0Rows.map Grid.ofRows
private theorem box27686_19_gram782_run0_eq : (box27686_19_gram776_right.bind (run row27686Orientation.signs 6 0x4031923087a3a37143713270)) = box27686_19_gram782_run0 := by decide +kernel

private theorem box27686_19_gram782_run : box27686_19_gram776_right.bind (run row27686Orientation.signs 6 0x4031923087a3a37143713270) = box27686_19_gram782_run0 :=
  box27686_19_gram782_run0_eq

private def box27686_19_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram782_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram782_left : Option (Grid 12) := box27686_19_gram782_leftRows.map Grid.ofRows
private theorem box27686_19_gram782_left_eq : splitChild? row27686Orientation.signs box27686_19_gram782_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram782_left := by decide +kernel

private def box27686_19_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram782_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram782_right : Option (Grid 12) := box27686_19_gram782_rightRows.map Grid.ofRows
private theorem box27686_19_gram782_right_eq : splitChild? row27686Orientation.signs box27686_19_gram782_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram782_right := by decide +kernel

private def box27686_19_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram782_left.bind (run row27686Orientation.signs 32 0x87a18791973171949174819397839873917387a187419731917481939783917387a19840917481939783807387a18741984091409174849381939783984384718741403184a0849098108493a0738073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_19_gram783_run0 : Option (Grid 12) := box27686_19_gram783_run0Rows.map Grid.ofRows
private theorem box27686_19_gram783_run0_eq : (box27686_19_gram782_left.bind (run row27686Orientation.signs 32 0x87a18791973171949174819397839873917387a187419731917481939783917387a19840917481939783807387a18741984091409174849381939783984384718741403184a0849098108493a0738073914387a1a471a37143717031)) = box27686_19_gram783_run0 := by decide +kernel

private def box27686_19_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram783_run0.bind (run row27686Orientation.signs 14 0x87a18791973171949174819397839873917387a18741973191748193))).map Grid.toRows)
private def box27686_19_gram783_run32 : Option (Grid 12) := box27686_19_gram783_run32Rows.map Grid.ofRows
private theorem box27686_19_gram783_run32_eq : (box27686_19_gram783_run0.bind (run row27686Orientation.signs 14 0x87a18791973171949174819397839873917387a18741973191748193)) = box27686_19_gram783_run32 := by decide +kernel

private theorem box27686_19_gram783_run : box27686_19_gram782_left.bind (run row27686Orientation.signs 46 0x87a18791973171949174819397839873917387a187419731917481939783917387a19840917481939783807387a18741984091409174849381939783984384718741403184a0849098108493a0738073914387a1a471a37143717031) = box27686_19_gram783_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x87a18791973171949174819397839873917387a187419731917481939783917387a19840917481939783807387a18741984091409174849381939783984384718741403184a0849098108493a0738073914387a1a471a37143717031 box27686_19_gram783_run0_eq (box27686_19_gram783_run32_eq)

def box27686_19_gram783 : Tree 12 := .close 46 0x87a18791973171949174819397839873917387a187419731917481939783917387a19840917481939783807387a18741984091409174849381939783984384718741403184a0849098108493a0738073914387a1a471a37143717031
private theorem box27686_19_gram783_checked : box27686_19_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram782_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram783_run (by decide +kernel)

private def box27686_19_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram782_right.bind (run row27686Orientation.signs 32 0x8193984084a0807387a181939840637284a0807387a181939840849384a098409140849321738073537140313270981087a38473a07380739143607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_19_gram784_run0 : Option (Grid 12) := box27686_19_gram784_run0Rows.map Grid.ofRows
private theorem box27686_19_gram784_run0_eq : (box27686_19_gram782_right.bind (run row27686Orientation.signs 32 0x8193984084a0807387a181939840637284a0807387a181939840849384a098409140849321738073537140313270981087a38473a07380739143607287a175a1a471a37143717031)) = box27686_19_gram784_run0 := by decide +kernel

private def box27686_19_gram784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram784_run0.bind (run row27686Orientation.signs 4 0x8193984084a08073))).map Grid.toRows)
private def box27686_19_gram784_run32 : Option (Grid 12) := box27686_19_gram784_run32Rows.map Grid.ofRows
private theorem box27686_19_gram784_run32_eq : (box27686_19_gram784_run0.bind (run row27686Orientation.signs 4 0x8193984084a08073)) = box27686_19_gram784_run32 := by decide +kernel

private theorem box27686_19_gram784_run : box27686_19_gram782_right.bind (run row27686Orientation.signs 36 0x8193984084a0807387a181939840637284a0807387a181939840849384a098409140849321738073537140313270981087a38473a07380739143607287a175a1a471a37143717031) = box27686_19_gram784_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x8193984084a0807387a181939840637284a0807387a181939840849384a098409140849321738073537140313270981087a38473a07380739143607287a175a1a471a37143717031 box27686_19_gram784_run0_eq (box27686_19_gram784_run32_eq)

private def box27686_19_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram784_run32 0 0 1 10 (104195473702612) false).map Grid.toRows)
private def box27686_19_gram784_left : Option (Grid 12) := box27686_19_gram784_leftRows.map Grid.ofRows
private theorem box27686_19_gram784_left_eq : splitChild? row27686Orientation.signs box27686_19_gram784_run32 0 0 1 10 (104195473702612) false = box27686_19_gram784_left := by decide +kernel

private def box27686_19_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram784_run32 0 0 1 10 (104195473702612) true).map Grid.toRows)
private def box27686_19_gram784_right : Option (Grid 12) := box27686_19_gram784_rightRows.map Grid.ofRows
private theorem box27686_19_gram784_right_eq : splitChild? row27686Orientation.signs box27686_19_gram784_run32 0 0 1 10 (104195473702612) true = box27686_19_gram784_right := by decide +kernel

private def box27686_19_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram784_left.bind (run row27686Orientation.signs 32 0x6041649096806480984086b961a960a996b896a5a685a97491749783957391738073a653635287a18091a48196719571857184718741973190318621984061a591748193978364738273527391738073a6537653635287a184a1537187419031984091748193a98397835273a0738073984387a175a184a1a471a371))).map Grid.toRows)
private def box27686_19_gram785_run0 : Option (Grid 12) := box27686_19_gram785_run0Rows.map Grid.ofRows
private theorem box27686_19_gram785_run0_eq : (box27686_19_gram784_left.bind (run row27686Orientation.signs 32 0x6041649096806480984086b961a960a996b896a5a685a97491749783957391738073a653635287a18091a48196719571857184718741973190318621984061a591748193978364738273527391738073a6537653635287a184a1537187419031984091748193a98397835273a0738073984387a175a184a1a471a371)) = box27686_19_gram785_run0 := by decide +kernel

private def box27686_19_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram785_run0.bind (run row27686Orientation.signs 30 0x6041649096806480984086b961a960a996b896a5a685a97491749783957391738073a653635287a18091a48196719571857184718741973190318621))).map Grid.toRows)
private def box27686_19_gram785_run32 : Option (Grid 12) := box27686_19_gram785_run32Rows.map Grid.ofRows
private theorem box27686_19_gram785_run32_eq : (box27686_19_gram785_run0.bind (run row27686Orientation.signs 30 0x6041649096806480984086b961a960a996b896a5a685a97491749783957391738073a653635287a18091a48196719571857184718741973190318621)) = box27686_19_gram785_run32 := by decide +kernel

private theorem box27686_19_gram785_run : box27686_19_gram784_left.bind (run row27686Orientation.signs 62 0x6041649096806480984086b961a960a996b896a5a685a97491749783957391738073a653635287a18091a48196719571857184718741973190318621984061a591748193978364738273527391738073a6537653635287a184a1537187419031984091748193a98397835273a0738073984387a175a184a1a471a371) = box27686_19_gram785_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x6041649096806480984086b961a960a996b896a5a685a97491749783957391738073a653635287a18091a48196719571857184718741973190318621984061a591748193978364738273527391738073a6537653635287a184a1537187419031984091748193a98397835273a0738073984387a175a184a1a471a371 box27686_19_gram785_run0_eq (box27686_19_gram785_run32_eq)

def box27686_19_gram785 : Tree 12 := .close 62 0x6041649096806480984086b961a960a996b896a5a685a97491749783957391738073a653635287a18091a48196719571857184718741973190318621984061a591748193978364738273527391738073a6537653635287a184a1537187419031984091748193a98397835273a0738073984387a175a184a1a471a371
private theorem box27686_19_gram785_checked : box27686_19_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram784_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram785_run (by decide +kernel)

private def box27686_19_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram784_right.bind (run row27686Orientation.signs 32 0x218661a5a695a6858675617582658273763287a186b963b996b8b39896719571857186219840917481939783827391738073769287a1967184719731903192a0a940984096b861a595749174819397839173a6537653635287a184a1a051862161a5917481939783827352735073a653635287a15341503198408193984384715471537184a087a3a983a27352738173a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram786_run0 : Option (Grid 12) := box27686_19_gram786_run0Rows.map Grid.ofRows
private theorem box27686_19_gram786_run0_eq : (box27686_19_gram784_right.bind (run row27686Orientation.signs 32 0x218661a5a695a6858675617582658273763287a186b963b996b8b39896719571857186219840917481939783827391738073769287a1967184719731903192a0a940984096b861a595749174819397839173a6537653635287a184a1a051862161a5917481939783827352735073a653635287a15341503198408193984384715471537184a087a3a983a27352738173a073807387a175a1a471a371)) = box27686_19_gram786_run0 := by decide +kernel

private def box27686_19_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram786_run0.bind (run row27686Orientation.signs 32 0x218661a5a695a6858675617582658273763287a186b963b996b8b39896719571857186219840917481939783827391738073769287a1967184719731903192a0a940984096b861a595749174819397839173a6537653635287a184a1))).map Grid.toRows)
private def box27686_19_gram786_run32 : Option (Grid 12) := box27686_19_gram786_run32Rows.map Grid.ofRows
private theorem box27686_19_gram786_run32_eq : (box27686_19_gram786_run0.bind (run row27686Orientation.signs 32 0x218661a5a695a6858675617582658273763287a186b963b996b8b39896719571857186219840917481939783827391738073769287a1967184719731903192a0a940984096b861a595749174819397839173a6537653635287a184a1)) = box27686_19_gram786_run32 := by decide +kernel

private def box27686_19_gram786_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram786_run32.bind (run row27686Orientation.signs 14 0x218661a5a695a6858675617582658273763287a186b963b996b8b398))).map Grid.toRows)
private def box27686_19_gram786_run64 : Option (Grid 12) := box27686_19_gram786_run64Rows.map Grid.ofRows
private theorem box27686_19_gram786_run64_eq : (box27686_19_gram786_run32.bind (run row27686Orientation.signs 14 0x218661a5a695a6858675617582658273763287a186b963b996b8b398)) = box27686_19_gram786_run64 := by decide +kernel

private theorem box27686_19_gram786_run : box27686_19_gram784_right.bind (run row27686Orientation.signs 78 0x218661a5a695a6858675617582658273763287a186b963b996b8b39896719571857186219840917481939783827391738073769287a1967184719731903192a0a940984096b861a595749174819397839173a6537653635287a184a1a051862161a5917481939783827352735073a653635287a15341503198408193984384715471537184a087a3a983a27352738173a073807387a175a1a471a371) = box27686_19_gram786_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x218661a5a695a6858675617582658273763287a186b963b996b8b39896719571857186219840917481939783827391738073769287a1967184719731903192a0a940984096b861a595749174819397839173a6537653635287a184a1a051862161a5917481939783827352735073a653635287a15341503198408193984384715471537184a087a3a983a27352738173a073807387a175a1a471a371 box27686_19_gram786_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x218661a5a695a6858675617582658273763287a186b963b996b8b39896719571857186219840917481939783827391738073769287a1967184719731903192a0a940984096b861a595749174819397839173a6537653635287a184a1 box27686_19_gram786_run32_eq (box27686_19_gram786_run64_eq))

def box27686_19_gram786 : Tree 12 := .close 78 0x218661a5a695a6858675617582658273763287a186b963b996b8b39896719571857186219840917481939783827391738073769287a1967184719731903192a0a940984096b861a595749174819397839173a6537653635287a184a1a051862161a5917481939783827352735073a653635287a15341503198408193984384715471537184a087a3a983a27352738173a073807387a175a1a471a371
private theorem box27686_19_gram786_checked : box27686_19_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram784_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram786_run (by decide +kernel)

def box27686_19_gram784 : Tree 12 := .split 36 0x8193984084a0807387a181939840637284a0807387a181939840849384a098409140849321738073537140313270981087a38473a07380739143607287a175a1a471a37143717031 1 10 (104195473702612) box27686_19_gram785 box27686_19_gram786
private theorem box27686_19_gram784_checked : box27686_19_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram782_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram784_run box27686_19_gram784_left_eq box27686_19_gram784_right_eq box27686_19_gram785_checked box27686_19_gram786_checked

def box27686_19_gram782 : Tree 12 := .split 6 0x4031923087a3a37143713270 1 7 (-58290243255845) box27686_19_gram783 box27686_19_gram784
private theorem box27686_19_gram782_checked : box27686_19_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram776_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram782_run box27686_19_gram782_left_eq box27686_19_gram782_right_eq box27686_19_gram783_checked box27686_19_gram784_checked

def box27686_19_gram776 : Tree 12 := .split 3 0x43a7a471a371 3 7 (52854312531021) box27686_19_gram777 box27686_19_gram782
private theorem box27686_19_gram776_checked : box27686_19_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram772_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram776_run box27686_19_gram776_left_eq box27686_19_gram776_right_eq box27686_19_gram777_checked box27686_19_gram782_checked

def box27686_19_gram772 : Tree 12 := .split 2 0x43717031 1 10 (92719166090920) box27686_19_gram773 box27686_19_gram776
theorem box27686_19_gram772_checked : box27686_19_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram771_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram772_run box27686_19_gram772_left_eq box27686_19_gram772_right_eq box27686_19_gram773_checked box27686_19_gram776_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
